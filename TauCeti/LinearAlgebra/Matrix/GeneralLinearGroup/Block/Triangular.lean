/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.TwoBlockLabel

/-!
# Block triangular, unitriangular, Levi, and parahoric subgroups of `GL n R`

Let `R` be a commutative ring and `n` a finite index type with decidable equality. For a level
function `lev : n → α` into a linear order `α`, or a labelling `τ : n → α`, we construct the
standard subgroups of `GL n R` cut out by entry conditions.

## Main definitions

* `TauCeti.agreeWithOneOn r R h_split`: the subgroup of invertible matrices agreeing with `1` at
  the entries `(i, j)` with `r i j`, for a relation `r` such that `r i j` implies `r i k` or
  `r k j`.
* `TauCeti.unitriangularSubgroup lev R`: the subgroup of `GL n R` of block upper unitriangular
  matrices for a level function `lev`, built from `Matrix.BlockUnitriangular`.
* `TauCeti.leviSubgroup τ R`: the block-diagonal matrices for a labelling `τ`.
* `TauCeti.parahoricSubgroup τ I`: the matrices whose entries `(i, j)` with `τ i < τ j` lie in an
  ideal `I`, i.e., that reduce modulo `I` to a block lower triangular matrix; for the ring of
  integers of a non-archimedean local field and its maximal ideal this is the standard parahoric
  subgroup attached to `τ`.

## Main results

* `TauCeti.unitriangularSubgroup_le_blockTriangularGroup`: block upper unitriangular matrices
  are block upper triangular.
* `TauCeti.conj_mem_unitriangularSubgroup`: block upper triangular matrices normalize the block
  upper unitriangular subgroup.
* `TauCeti.comap_generalLinearGroupMap_blockTriangularGroup` and
  `TauCeti.comap_generalLinearGroupMap_residue_blockTriangularGroup`: preimage of the block lower
  triangular subgroup under `GeneralLinearGroup.map f` (and under `IsLocalRing.residue R`) is the
  parahoric subgroup modulo `RingHom.ker f` (resp. `IsLocalRing.maximalIdeal R`).
* `TauCeti.leviSubgroup_le_parahoricSubgroup`: the Levi subgroup is contained in the parahoric
  subgroup for any ideal `I`.
* `TauCeti.parahoricSubgroup_le_of_lt_imp_lt`: monotonicity of `parahoricSubgroup` under
  refinements of the labelling.
* `TauCeti.leviSubgroup_le_blockTriangularGroup`: the Levi subgroup is contained in the block
  upper triangular subgroup.
* `TauCeti.blockTriangularGroup_inf_leviSubgroup_le`: a block-diagonal block triangular element
  stays block triangular for any ranking `b'` whose strict inequalities between indices with the
  same label are strict inequalities of `b`.
* `TauCeti.diagGL_mem_leviSubgroup`: every invertible diagonal matrix lies in the Levi subgroup.
* `TauCeti.leviSubgroup_const`, `TauCeti.parahoricSubgroup_const`: for a constant labelling the
  Levi and parahoric subgroups are all of `GL n R`.
* `TauCeti.mem_parahoricSubgroup_twoBlockLabel_iff_mem_stabilizer`: for the two-block labelling
  `τ_r`, the parahoric subgroup modulo `I` is the stabilizer of the module of vectors in `Rᵏ`
  whose coordinates below `r` lie in `I`.

## References

The definitions are adapted from the Lean project grh-lean, also called riemann-hypothesis
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Groups/BesselGroups.lean` (declarations `New.parabolic`, `New.agreeWithOneOn`,
`New.unitriangular`, `New.levi`, `New.parahoric`). Here the Levi and parahoric subgroups are
stated for any index type, commutative ring, and ideal.
`TauCeti.blockTriangularGroup_inf_leviSubgroup_le` is adapted from
`New.IsBorelMatrix.of_mem_blockDiagAlg` in `src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean`
of the same project (commit `72fead1`).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

/-! ### Block triangular and unitriangular subgroups -/

section Triangular

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [LinearOrder α] (lev : n → α)

open scoped Classical in
/-- For a relation `r` such that `r i j` implies `r i k` or `r k j` for every `k`, the subgroup
of invertible matrices that agree with the identity matrix at every entry `(i, j)` with
`r i j`. -/
def agreeWithOneOn (r : n → n → Prop) (R : Type*) [CommRing R]
    (h_split : ∀ i k j : n, r i j → r i k ∨ r k j) : Subgroup (GL n R) :=
  Subgroup.ofDiv {u : GL n R | ∀ i j : n, r i j → u i j = (1 : Matrix n n R) i j} ⟨1, by simp⟩ <| by
    -- Compare `(x * y⁻¹) i j` with `(y * y⁻¹) i j` term by term. If `r i k` then `x i k = y i k`;
    -- otherwise `y⁻¹ k j = 0`, as `y` is block triangular for the level function that is `0`
    -- where `r i ·` holds and `1` elsewhere.
    intro x hx y hy i j hij
    have hy_inv : ((y⁻¹ : GL n R) : Matrix n n R).BlockTriangular
        fun k : n ↦ if r i k then (0 : ℕ) else 1 := by
      refine mem_blockTriangularGroup_iff.1 ((blockTriangularGroup R
          (fun k : n ↦ if r i k then (0 : ℕ) else 1)).inv_mem
        (mem_blockTriangularGroup_iff.2 fun a b hab ↦ ?_))
      obtain ⟨hib, hia⟩ : r i b ∧ ¬ r i a := by grind
      have hab_ne : a ≠ b := fun h_eq ↦ hia (by rwa [h_eq])
      exact (hy a b ((h_split i a b hib).resolve_left hia)).trans (one_apply_ne hab_ne)
    have h_term : ∀ k : n, x.val i k * y⁻¹.val k j = y.val i k * y⁻¹.val k j := fun k ↦ by
      by_cases hik : r i k
      · rw [hx i k hik, hy i k hik]
      · have h_zero : y⁻¹.val k j = 0 := hy_inv (by simp [hik, hij])
        rw [h_zero, mul_zero, mul_zero]
    calc (x.val * y⁻¹.val) i j = ∑ k : n, y.val i k * y⁻¹.val k j :=
          Finset.sum_congr rfl fun k _ ↦ h_term k
      _ = (1 : Matrix n n R) i j := by rw [← Matrix.mul_apply, y.mul_inv]

@[simp] theorem mem_agreeWithOneOn {r : n → n → Prop} {h_split : ∀ i k j : n, r i j → r i k ∨ r k j}
    {x : GL n R} :
    x ∈ agreeWithOneOn r R h_split ↔ ∀ i j : n, r i j → x i j = (1 : Matrix n n R) i j :=
  .rfl

/-- The subgroup of `GL n R` of block upper unitriangular matrices for the level function `lev`. -/
def unitriangularSubgroup (R : Type*) [CommRing R] : Subgroup (GL n R) where
  carrier := {g | (g : Matrix n n R).BlockUnitriangular lev}
  one_mem' := blockUnitriangular_one
  mul_mem' hg hh := hg.mul hh
  inv_mem' {g} hg := by
    simpa [Matrix.coe_units_inv] using hg.inv

@[simp] theorem mem_unitriangularSubgroup {g : GL n R} :
    g ∈ unitriangularSubgroup lev R ↔ (g : Matrix n n R).BlockUnitriangular lev := .rfl

theorem unitriangularSubgroup_le_blockTriangularGroup :
    unitriangularSubgroup lev R ≤ blockTriangularGroup R lev :=
  fun _ h ↦ mem_blockTriangularGroup_iff.2 h.blockTriangular

variable {lev}

/-- If `d` is block upper triangular and `u` is block upper unitriangular for `lev`, then
`d⁻¹ * u * d` is block upper unitriangular for `lev`. -/
theorem conj_mem_unitriangularSubgroup {u d : GL n R} (hd : d ∈ blockTriangularGroup R lev)
    (hu : u ∈ unitriangularSubgroup lev R) : d⁻¹ * u * d ∈ unitriangularSubgroup lev R := by
  -- In a nonzero term `d⁻¹ i k * u k l * d l j` with `lev j ≤ lev i` we have
  -- `lev l ≤ lev j ≤ lev i ≤ lev k`, so `u k l` is the entry of `1`.
  refine blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ ?_
  have hd_bt : (d : Matrix n n R).BlockTriangular lev := mem_blockTriangularGroup_iff.1 hd
  have hd_inv : ((d⁻¹ : GL n R) : Matrix n n R).BlockTriangular lev :=
    mem_blockTriangularGroup_iff.1 ((blockTriangularGroup R lev).inv_mem hd)
  have hu_entry : ∀ k l : n, lev l ≤ lev k → u.val k l = (1 : Matrix n n R) k l :=
    blockUnitriangular_iff_forall_le.1 hu
  have h_term : ∀ k l : n, d⁻¹.val i k * u.val k l * d.val l j =
      d⁻¹.val i k * (1 : Matrix n n R) k l * d.val l j := fun k l ↦ by
    grind [@hd_inv i k, @hd_bt l j, hu_entry k l, not_le, not_lt]
  calc (d⁻¹ * u * d).val i j = (d⁻¹.val * (1 : Matrix n n R) * d.val) i j := by
        simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul, h_term]
    _ = (1 : Matrix n n R) i j := by simp

end Triangular

/-! ### Levi and parahoric subgroups -/

section Parahoric

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} (τ : n → α)

/-- The Levi subgroup of a labelling `τ`: the invertible matrices whose entry `(i, j)` vanishes
whenever `τ i ≠ τ j`. -/
def leviSubgroup (R : Type*) [CommRing R] : Subgroup (GL n R) :=
  (agreeWithOneOn (fun i j : n ↦ τ i ≠ τ j) R fun _ l _ hij ↦
      (hij.ne_or_ne (τ l)).imp_right Ne.symm).copy
    {g | ∀ i j : n, τ i ≠ τ j → (g : Matrix n n R) i j = 0} <| by
    ext g
    simp +contextual [ne_of_apply_ne τ]

@[simp] theorem mem_leviSubgroup {g : GL n R} :
    g ∈ leviSubgroup τ R ↔ ∀ i j : n, τ i ≠ τ j → (g : Matrix n n R) i j = 0 := .rfl

/-- The preimage modulo an ideal `I` of the block lower triangular subgroup for a labelling `τ`:
the invertible matrices whose entry `(i, j)` lies in `I` whenever `τ i < τ j`. For the ring of
integers of a non-archimedean local field and its maximal ideal this is the standard parahoric
subgroup attached to `τ`. -/
def parahoricSubgroup [LinearOrder α] (I : Ideal R) : Subgroup (GL n R) :=
  (blockTriangularGroup (R ⧸ I) (OrderDual.toDual ∘ τ)).comap
    (GeneralLinearGroup.map (Ideal.Quotient.mk I))

@[simp] theorem mem_parahoricSubgroup [LinearOrder α] (I : Ideal R) {g : GL n R} :
    g ∈ parahoricSubgroup τ I ↔ ∀ i j : n, τ i < τ j → (g : Matrix n n R) i j ∈ I := by
  simp [parahoricSubgroup, BlockTriangular, Ideal.Quotient.eq_zero_iff_mem]

/-- For any ring homomorphism `f : R →+* S`, the preimage of the block lower triangular subgroup
over `S` under `GeneralLinearGroup.map f` is the parahoric subgroup modulo `RingHom.ker f`. -/
theorem comap_generalLinearGroupMap_blockTriangularGroup {S : Type*} [CommRing S] [LinearOrder α]
    (f : R →+* S) :
    (blockTriangularGroup S (OrderDual.toDual ∘ τ)).comap (GeneralLinearGroup.map f) =
      parahoricSubgroup τ (RingHom.ker f) := by
  ext g
  simp [mem_parahoricSubgroup, mem_blockTriangularGroup_iff, Matrix.BlockTriangular,
    RingHom.mem_ker]

/-- Over a local ring `R`, the preimage of the block-triangular subgroup of `GL n` over
`IsLocalRing.ResidueField R` under the residue map is the parahoric subgroup modulo
`IsLocalRing.maximalIdeal R`. -/
theorem comap_generalLinearGroupMap_residue_blockTriangularGroup [IsLocalRing R] [LinearOrder α] :
    (blockTriangularGroup (IsLocalRing.ResidueField R) (OrderDual.toDual ∘ τ)).comap
        (GeneralLinearGroup.map (IsLocalRing.residue R)) =
      parahoricSubgroup τ (IsLocalRing.maximalIdeal R) := by
  rw [comap_generalLinearGroupMap_blockTriangularGroup, IsLocalRing.ker_residue]

/-- If every strict inequality `τ i < τ j` implies `τ' i < τ' j`, then
`parahoricSubgroup τ' I ≤ parahoricSubgroup τ I`. -/
theorem parahoricSubgroup_le_of_lt_imp_lt {β : Type*} [LinearOrder α] [LinearOrder β]
    {τ : n → α} {τ' : n → β} (h : ∀ i j : n, τ i < τ j → τ' i < τ' j) (I : Ideal R) :
    parahoricSubgroup τ' I ≤ parahoricSubgroup τ I :=
  fun _ hg ↦ (mem_parahoricSubgroup τ I).mpr fun i j hij ↦
    (mem_parahoricSubgroup τ' I).mp hg i j (h i j hij)

theorem leviSubgroup_le_parahoricSubgroup [LinearOrder α] (I : Ideal R) :
    leviSubgroup τ R ≤ parahoricSubgroup τ I := fun _ hg ↦
  (mem_parahoricSubgroup τ I).2 fun i j hij ↦ hg i j hij.ne ▸ I.zero_mem

variable {τ} in
/-- The Levi subgroup `leviSubgroup τ R` is contained in `blockTriangularGroup R τ`. -/
theorem leviSubgroup_le_blockTriangularGroup [LinearOrder α] :
    leviSubgroup τ R ≤ blockTriangularGroup R τ :=
  fun _ hg ↦ mem_blockTriangularGroup_iff.mpr fun _ _ hji ↦ (mem_leviSubgroup τ).mp hg _ _ hji.ne'

variable {τ} in
/-- A block-diagonal element of `blockTriangularGroup R b` for the labelling `τ` lies in
`blockTriangularGroup R b'` for every ranking `b'` whose strict inequalities between indices with
the same label are strict inequalities of `b`. -/
theorem blockTriangularGroup_inf_leviSubgroup_le {β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {b : n → β} {b' : n → γ} (h : ∀ i j, τ i = τ j → b' j < b' i → b j < b i) :
    blockTriangularGroup R b ⊓ leviSubgroup τ R ≤ blockTriangularGroup R b' := by
  rintro g ⟨hg, hl⟩
  refine mem_blockTriangularGroup_iff.mpr fun i j hij ↦ ?_
  by_cases hτ : τ i = τ j
  · exact mem_blockTriangularGroup_iff.mp hg (h i j hτ hij)
  · exact (mem_leviSubgroup τ).mp hl i j hτ

/-- Every invertible diagonal matrix lies in `leviSubgroup τ R`. -/
theorem diagGL_mem_leviSubgroup (t : n → Rˣ) :
    diagGL t ∈ leviSubgroup τ R :=
  (mem_leviSubgroup τ).mpr fun _ _ hij ↦ by simp [ne_of_apply_ne τ hij]

/-- For a constant labelling, the Levi subgroup is all of `GL n R`. -/
@[simp]
theorem leviSubgroup_const (c : α) (R : Type*) [CommRing R] :
    leviSubgroup (fun _ : n ↦ c) R = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ (mem_leviSubgroup _).2 fun _ _ h ↦ (h rfl).elim

/-- For a constant labelling, the parahoric subgroup is all of `GL n R`. -/
@[simp]
theorem parahoricSubgroup_const [LinearOrder α] (c : α) (I : Ideal R) :
    parahoricSubgroup (fun _ : n ↦ c) I = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ (mem_parahoricSubgroup _ I).2 fun _ _ h ↦ (lt_irrefl c h).elim

end Parahoric

/-! ### The two-block parahoric subgroup as a stabilizer -/

section TwoBlock

open scoped Pointwise
open GeneralLinear

variable (I : Ideal R) {k : ℕ} (r : ℕ)

/-- An element of the parahoric subgroup of `τ_r` modulo `I` maps the module of vectors whose
coordinates below `r` lie in `I` into itself. -/
theorem smul_pi_le_of_mem_parahoricSubgroup_twoBlockLabel {g : GL (Fin k) R}
    (hg : g ∈ parahoricSubgroup (twoBlockLabel r) I) :
    g • Submodule.pi {b : Fin k | (b : ℕ) < r} (fun _ ↦ (I : Submodule R R)) ≤
      Submodule.pi {b : Fin k | (b : ℕ) < r} (fun _ ↦ (I : Submodule R R)) := by
  rintro _ ⟨v, hv, rfl⟩ a (ha : (a : ℕ) < r)
  -- `(g v)_a = ∑_b g_{ab} v_b`: `v_b ∈ I` for `b < r`, and `g_{ab} ∈ I` for `a < r ≤ b`.
  change ((g : Matrix (Fin k) (Fin k) R) *ᵥ v) a ∈ I -- `g • v = g *ᵥ v` by definition
  simp only [mulVec, dotProduct]
  refine Submodule.sum_mem I fun b _ ↦ ?_
  by_cases hb : (b : ℕ) < r
  · exact I.mul_mem_left _ (hv b hb)
  · exact I.mul_mem_right _ ((mem_parahoricSubgroup _ I).mp hg a b
      ((twoBlockLabel_lt_iff r a b).mpr ⟨ha, not_lt.mp hb⟩))

/-- For the two-block labelling `τ_r`, the parahoric subgroup modulo `I` is the stabilizer in
`GL_k(R)` of the module of vectors whose coordinates below `r` lie in `I`. For the maximal ideal
of a local ring this is the lattice `{v : v_b ∈ 𝔪 for b < r}`. -/
theorem mem_parahoricSubgroup_twoBlockLabel_iff_mem_stabilizer {g : GL (Fin k) R} :
    g ∈ parahoricSubgroup (twoBlockLabel r) I ↔
      g ∈ MulAction.stabilizer (GL (Fin k) R)
        (Submodule.pi {b : Fin k | (b : ℕ) < r} (fun _ ↦ (I : Submodule R R))) := by
  set L := Submodule.pi {b : Fin k | (b : ℕ) < r} (fun _ ↦ (I : Submodule R R))
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    refine le_antisymm (smul_pi_le_of_mem_parahoricSubgroup_twoBlockLabel I r hg) fun x hx ↦ ?_
    have h := smul_pi_le_of_mem_parahoricSubgroup_twoBlockLabel I r
      ((parahoricSubgroup _ I).inv_mem hg)
    exact ⟨g⁻¹ • x, h (Submodule.smul_mem_pointwise_smul x g⁻¹ L hx), smul_inv_smul g x⟩
  · intro hg
    refine (mem_parahoricSubgroup _ I).mpr fun a b hab ↦ ?_
    obtain ⟨ha, hb⟩ := (twoBlockLabel_lt_iff r a b).mp hab
    -- The basis vector `e_b` lies in `L`, so `g e_b`, the column `b` of `g`, does too.
    have hmem : (Pi.single b 1 : Fin k → R) ∈ L := fun c (hc : (c : ℕ) < r) ↦ by
      have hcb : c ≠ b := by rintro rfl; exact hb.not_gt hc
      simp [hcb]
    have := (hg ▸ Submodule.smul_mem_pointwise_smul _ g _ hmem) a ha
    rw [Units.smul_def, smul_eq_mulVec, mulVec_single_one, col_apply] at this
    exact this

end TwoBlock

end TauCeti
