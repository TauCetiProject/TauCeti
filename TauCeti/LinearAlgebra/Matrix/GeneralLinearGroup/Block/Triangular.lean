/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.Data.Set.BoolIndicator
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.RaisesDegree.SpanFiltration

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

* `TauCeti.unitriangularSubgroup_eq_upperUnitriangularGroup`: for a strictly increasing level
  function, the block upper unitriangular matrices are the upper unitriangular ones.
* `TauCeti.comap_generalLinearGroupMap_unitriangularSubgroup`: along an injective ring
  homomorphism, a matrix is block upper unitriangular exactly when its image is.
* `TauCeti.transvection_mem_unitriangularSubgroup_iff`: a transvection is block upper unitriangular
  exactly when its off-diagonal entry lies in a strictly later block column or is zero.
* `TauCeti.unitriangularSubgroup_ne_bot_iff`: the block upper unitriangular subgroup is nontrivial
  exactly when the level function is not constant.
* `TauCeti.map_generalLinearGroupMap_unitriangularSubgroup`: along any ring homomorphism, a block
  upper unitriangular matrix in the image of `GL n R` is the image of a block upper unitriangular
  matrix.
* `TauCeti.map_generalLinearGroupMap_unitriangularSubgroup_of_surjective`: along a surjective ring
  homomorphism, the block upper unitriangular matrices map onto the block upper unitriangular
  matrices.
* `TauCeti.unitriangularSubgroup_eq_upperUnitriangularGroup_of_strictMono`: for a strictly
  increasing ranking the block upper unitriangular matrices are the upper unitriangular ones.
* `TauCeti.unitriangularSubgroup_le_ker_det`: block upper unitriangular matrices have determinant
  one.
* `TauCeti.unitriangularSubgroup_le_blockTriangularGroup`: block upper unitriangular matrices
  are block upper triangular.
* `TauCeti.mem_unitriangularSubgroup_fin_two_iff`: the entries of the block upper unitriangular
  matrices in `GL₂`.
* `TauCeti.conj_mem_unitriangularSubgroup`,
  `TauCeti.blockTriangularGroup_le_normalizer_unitriangularSubgroup`: block upper triangular
  matrices normalize the block upper unitriangular subgroup.
* `TauCeti.comap_generalLinearGroupMap_blockTriangularGroup` and
  `TauCeti.comap_generalLinearGroupMap_residue_blockTriangularGroup`: preimage of the block lower
  triangular subgroup under `GeneralLinearGroup.map f` (and under `IsLocalRing.residue R`) is the
  parahoric subgroup modulo `RingHom.ker f` (resp. `IsLocalRing.maximalIdeal R`).
* `TauCeti.leviSubgroup_le_parahoricSubgroup`: the Levi subgroup is contained in the parahoric
  subgroup for any ideal `I`.
* `TauCeti.parahoricSubgroup_le_of_lt_imp_lt`: monotonicity of `parahoricSubgroup` under
  refinements of the labelling.
* `TauCeti.blockTriangularGroup_le_of_lt_imp_lt`, `TauCeti.leviSubgroup_le_of_eq_imp_eq`:
  monotonicity of `blockTriangularGroup` and `leviSubgroup` under refinements of the ranking.
* `TauCeti.leviSubgroup_le_blockTriangularGroup`: the Levi subgroup is contained in the block
  upper triangular subgroup.
* `TauCeti.leviSubgroup_le_normalizer_unitriangularSubgroup`: the Levi subgroup normalizes the
  block upper unitriangular subgroup.
* `TauCeti.blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer`: inside a Levi subgroup,
  block upper triangular matrices normalize the block upper unitriangular ones.
* `TauCeti.leviSubgroup_comp_of_injective`, `TauCeti.leviSubgroup_toDual`: the Levi subgroup only
  depends on which indices have the same label, and not on the order of the labels.
* `TauCeti.map_mem_leviSubgroup`: a ring homomorphism maps block-diagonal matrices to block-diagonal
  matrices. `TauCeti.leviSubgroupMap` is the resulting homomorphism of Levi subgroups.
* `TauCeti.comap_generalLinearGroupMap_leviSubgroup`: along an injective ring homomorphism, a matrix
  is block diagonal exactly when its image is.
* `TauCeti.blockTriangularGroup_inf_leviSubgroup_le`: a block-diagonal block triangular element
  stays block triangular for any ranking `b'` whose strict inequalities between indices with the
  same label are strict inequalities of `b`.
* `TauCeti.diagGL_mem_leviSubgroup`: every invertible diagonal matrix lies in the Levi subgroup.
* `TauCeti.leviSubgroup_eq_range_diagonal_of_injective`,
  `TauCeti.leviSubgroup_eq_diagonalTorus_of_injective`,
  `TauCeti.isMulCommutative_leviSubgroup_of_injective`: the Levi subgroup is the group of
  invertible diagonal matrices if the labelling is injective, and so it is commutative.
* `TauCeti.eq_of_unitriangular_mul_levi_mul_unitriangular_eq`: the factors of a product of a block
  upper unitriangular, a block diagonal and a block lower unitriangular matrix are unique.
* `TauCeti.leviSubgroup_const`, `TauCeti.parahoricSubgroup_const`: for a constant labelling the
  Levi and parahoric subgroups are all of `GL n R`.
* `Matrix.GeneralLinearGroup.smul_pi_le_pi_iff`: `g ∈ GL n R` maps the vectors with coordinates
  in `I` on `s` into those with coordinates in `I` on `t` exactly when `g_{ab} ∈ I` for `a ∈ t`,
  `b ∉ s` (the case of `Matrix.map_mulVecLin_pi_le_pi_iff` for a square invertible matrix).
* `Matrix.GeneralLinearGroup.smul_spanSubset_le_spanSubset_iff`: `g ∈ GL n R` maps the span of the
  standard basis vectors in `s` into the span of those in `t` exactly when `g_{ij} = 0` for `i ∉ t`,
  `j ∈ s`.
* `TauCeti.exists_mem_unitriangularSubgroup_mul_map_apply_mem`: if `N - 1` is strictly block
  upper triangular and every `a : S` is moved into `A` by adding an element of the image of `f`,
  some block upper unitriangular `r` puts every entry of `N * r.map f` in `{0, 1} ∪ A`.
* `TauCeti.parahoricSubgroup_eq_stabilizer_pi`: the parahoric subgroup modulo `I` of the labelling
  `i ↦ decide (i ∉ s)` is the stabilizer of the vectors whose coordinates in `s` lie in `I`.
* `Matrix.GeneralLinearGroup.mem_stabilizer_pi_iff`: the same statement in matrix entries, for any
  set `s`: `g` stabilizes these vectors exactly when `g_{ab} ∈ I` for `a ∈ s`, `b ∉ s`.

## References

The definitions are adapted from the Lean project grh-lean, also called riemann-hypothesis
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Groups/BesselGroups.lean` (declarations `New.parabolic`, `New.agreeWithOneOn`,
`New.unitriangular`, `New.levi`, `New.parahoric`). Here the Levi and parahoric subgroups are
stated for any index type, commutative ring, and ideal.
`TauCeti.blockTriangularGroup_inf_leviSubgroup_le` is adapted from
`New.IsBorelMatrix.of_mem_blockDiagAlg` in `src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean`
of the same project (commit `72fead1`).
`TauCeti.exists_mem_unitriangularSubgroup_mul_map_apply_mem` is adapted from
`New.Grading.exists_unitriangular_mul_map_mem_matrix` in `src/Lib/Weil/Periods/BesselIntegral.lean`
of the same project, for any level, entry map fixing `0` and `1`, and target set.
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

/-- A matrix in `GL₂` is upper unitriangular exactly if its lower left entry is `0` and its diagonal
entries are `1`. -/
theorem mem_unitriangularSubgroup_fin_two_iff {g : GL (Fin 2) R} :
    g ∈ unitriangularSubgroup (id : Fin 2 → Fin 2) R ↔ g 1 0 = 0 ∧ g 0 0 = 1 ∧ g 1 1 = 1 := by
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff]
  simp [BlockTriangular, Fin.forall_fin_two]

/-- Strictly increasing rankings yield the upper-unitriangular group. -/
@[simp]
theorem unitriangularSubgroup_eq_upperUnitriangularGroup_of_strictMono {m β : Type*} [Fintype m]
    [LinearOrder m] [LinearOrder β] {b : m → β} (hb : StrictMono b) :
    unitriangularSubgroup b R = upperUnitriangularGroup m R := by
  ext g
  simp only [mem_unitriangularSubgroup, UpperUnitriangularGroup.mem_iff, blockUnitriangular_iff,
    isUpperUnitriangular_iff, BlockTriangular, hb.lt_iff_lt, hb.injective.eq_iff]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ by simpa using h (rfl : i = i), by
    rintro h i _ rfl
    simpa using h i⟩

/-- Block upper unitriangular matrices have determinant one. -/
theorem unitriangularSubgroup_le_ker_det :
    unitriangularSubgroup lev R ≤ (GeneralLinearGroup.det : GL n R →* Rˣ).ker := fun _ hg ↦
  MonoidHom.mem_ker.2 <| Units.ext ((mem_unitriangularSubgroup lev).1 hg).det_eq_one

theorem unitriangularSubgroup_le_blockTriangularGroup :
    unitriangularSubgroup lev R ≤ blockTriangularGroup R lev :=
  fun _ h ↦ mem_blockTriangularGroup_iff.2 h.blockTriangular

/-- For a strictly increasing level function on a linear order, the block upper unitriangular
subgroup is the upper unitriangular subgroup. -/
theorem unitriangularSubgroup_eq_upperUnitriangularGroup {m : Type*} [Fintype m] [LinearOrder m]
    {lev : m → α} (h : StrictMono lev) :
    unitriangularSubgroup lev R = upperUnitriangularGroup m R := by
  ext g
  rw [mem_unitriangularSubgroup, UpperUnitriangularGroup.mem_iff,
    blockUnitriangular_iff_isUpperUnitriangular h]

/-- Along an injective ring homomorphism `f`, an invertible matrix is block upper unitriangular
exactly when its image under `f` is: the preimage of the block upper unitriangular subgroup is the
block upper unitriangular subgroup. -/
theorem comap_generalLinearGroupMap_unitriangularSubgroup {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) :
    (unitriangularSubgroup lev S).comap (GeneralLinearGroup.map f) =
      unitriangularSubgroup lev R := by
  ext g
  simp only [Subgroup.mem_comap, mem_unitriangularSubgroup, GeneralLinearGroup.val_map_apply,
    blockUnitriangular_map_iff f hf]

/-- Along any ring homomorphism `f : R →+* S`, the images of the block upper unitriangular matrices
over `R` are the block upper unitriangular matrices over `S` that are images of invertible matrices
over `R`. -/
theorem map_generalLinearGroupMap_unitriangularSubgroup {S : Type*} [CommRing S] (f : R →+* S) :
    (unitriangularSubgroup lev R).map (GeneralLinearGroup.map f) =
      unitriangularSubgroup lev S ⊓ (GeneralLinearGroup.map f).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨by simpa using ((mem_unitriangularSubgroup lev).1 hu).map f, u, rfl⟩
  rintro _ ⟨hq, q, rfl⟩
  have hq' := blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup lev).1 hq)
  -- `q` need not be unitriangular, so replace its entries on and below the diagonal blocks by
  -- those of `1`; the image is unchanged, as there the image of `q` agrees with `1` already
  let U : Matrix n n R := of fun i j ↦ if lev i < lev j then q i j else (1 : Matrix n n R) i j
  have hU : U.BlockUnitriangular lev :=
    blockUnitriangular_iff_forall_le.2 fun i j hji ↦ by simp [U, not_lt.2 hji]
  refine ⟨GeneralLinearGroup.mk'' U hU.isUnit_det, (mem_unitriangularSubgroup lev).2 hU, ?_⟩
  ext i j
  by_cases hij : lev i < lev j
  · simp [U, hij]
  · simpa [U, hij, Matrix.one_apply, apply_ite f] using (hq' i j (not_lt.1 hij)).symm

/-- Along a surjective ring homomorphism, the block upper unitriangular subgroup maps onto the block
upper unitriangular subgroup. -/
theorem map_generalLinearGroupMap_unitriangularSubgroup_of_surjective {S : Type*} [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) :
    (unitriangularSubgroup lev R).map (GeneralLinearGroup.map f) = unitriangularSubgroup lev S := by
  refine le_antisymm
    ((map_generalLinearGroupMap_unitriangularSubgroup lev f).le.trans inf_le_left) fun g hg ↦ ?_
  rw [mem_unitriangularSubgroup] at hg
  -- Lift the entries above the diagonal blocks.
  choose q hq using hf
  let Z : Matrix n n R := unitDiagonalMatrixOfEntries (fun p ↦ lev p.1 < lev p.2)
    fun p ↦ q (g p.val.1 p.val.2)
  have hZ : Z.BlockUnitriangular lev :=
    blockUnitriangular_unitDiagonalMatrixOfEntries (fun _ h ↦ h) _
  refine ⟨GeneralLinearGroup.mk'' Z hZ.isUnit_det, ?_, GeneralLinearGroup.ext fun i j ↦ ?_⟩
  · rwa [SetLike.mem_coe, mem_unitriangularSubgroup, GeneralLinearGroup.val_mk'']
  rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_mk'']
  by_cases hij : lev i < lev j
  · have hZij : Z i j = q (g i j) := unitDiagonalMatrixOfEntries_apply_of_mem
      (fun p ↦ lev p.1 < lev p.2) _ (ne_of_apply_ne lev hij.ne) hij
    rw [Matrix.map_apply, hZij, hq]
  · rw [blockUnitriangular_iff_forall_le.mp (hZ.map f) i j (not_lt.mp hij),
      blockUnitriangular_iff_forall_le.mp hg i j (not_lt.mp hij)]

variable {lev}

/-- A transvection is block upper unitriangular exactly when its off-diagonal entry lies in a block
column strictly later than its block row or is zero. -/
theorem transvection_mem_unitriangularSubgroup_iff {p q : n} {h : p ≠ q} {t : R} :
    GeneralLinearGroup.transvection p q h t ∈ unitriangularSubgroup lev R ↔
      lev p < lev q ∨ t = 0 := by
  simp

/-- The block upper unitriangular subgroup is nontrivial exactly when the level function is not
constant. -/
theorem unitriangularSubgroup_ne_bot_iff [Nontrivial R] :
    unitriangularSubgroup lev R ≠ ⊥ ↔ ∃ i j, lev i < lev j := by
  refine ⟨fun h ↦ ?_, fun ⟨i, j, hij⟩ h ↦ ?_⟩
  · contrapose! h
    exact (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ Units.ext <| Matrix.ext fun i j ↦
      blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup lev).1 hg) i j (h i j)
  · have hne : i ≠ j := fun e ↦ hij.ne (congrArg lev e)
    have h1 := (Subgroup.eq_bot_iff_forall _).1 h _
      (transvection_mem_unitriangularSubgroup_iff (h := hne) (t := 1).2 (.inl hij))
    simpa [transvection, hne] using congrArg (fun g : GL n R ↦ (g : Matrix n n R) i j) h1

/-- A transported triangular basis change preserves block unitriangularity. -/
theorem _root_.RingHom.blockUnitriangular_map_conj {S : Type*} [Semiring S]
    (f : R →+* S) {d : GL n R} (hd : d ∈ blockTriangularGroup R lev)
    {A : Matrix n n S} (hA : A.BlockUnitriangular lev) :
    (d.val.map f * A * d⁻¹.val.map f).BlockUnitriangular lev := by
  refine Matrix.blockUnitriangular_iff.mpr ⟨f.blockTriangular_map_conj hd hA.blockTriangular, ?_⟩
  have h := (mem_blockTriangularGroup_iff.mp hd).map f
  have hi := (mem_blockTriangularGroup_iff.mp ((blockTriangularGroup R lev).inv_mem hd)).map f
  have he a : (d.val.map f * A * d⁻¹.val.map f).toSquareBlock lev a =
      (1 : Matrix n n S).toSquareBlock lev a := by
    rw [(h.mul hA.blockTriangular).toSquareBlock_mul hi, h.toSquareBlock_mul hA.blockTriangular,
      hA.toSquareBlock_eq_one, Matrix.mul_one, ← h.toSquareBlock_mul hi,
      ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero f) (map_one f)]
  exact fun _ _ hij ↦ Matrix.apply_eq_of_toSquareBlock_eq he hij

/-- If `d` is block upper triangular and `u` is block upper unitriangular for `lev`, then
`d⁻¹ * u * d` is block upper unitriangular for `lev`. -/
theorem conj_mem_unitriangularSubgroup {u d : GL n R} (hd : d ∈ blockTriangularGroup R lev)
    (hu : u ∈ unitriangularSubgroup lev R) : d⁻¹ * u * d ∈ unitriangularSubgroup lev R := by
  simpa [mem_unitriangularSubgroup, Matrix.map_id] using
    (RingHom.id R).blockUnitriangular_map_conj ((blockTriangularGroup R lev).inv_mem hd)
      (mem_unitriangularSubgroup _ |>.mp hu)

variable (R lev) in
/-- The block upper triangular matrices normalize the block upper unitriangular matrices. -/
theorem blockTriangularGroup_le_normalizer_unitriangularSubgroup :
    blockTriangularGroup R lev ≤ Subgroup.normalizer (unitriangularSubgroup lev R : Set (GL n R)) :=
  Subgroup.le_normalizer_iff.2 fun p hp u hu ↦ by
    simpa using conj_mem_unitriangularSubgroup (inv_mem hp) hu

/-- The block upper unitriangular subgroup is normal in the block upper triangular subgroup. -/
instance normal_unitriangularSubgroup_subgroupOf_blockTriangularGroup :
    ((unitriangularSubgroup lev R).subgroupOf (blockTriangularGroup R lev)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup R lev)

/-- **Unitriangular reduction.** Let `N - 1` be strictly block triangular for the level `lev`
(its entry `(i, l)` vanishes unless `lev i < lev l`), and let `q a` shift every `a : S` into `A`,
in the sense that `f (q a) + a ∈ A`. Then some block upper unitriangular matrix `r` over `R`
makes every entry of `N * r.map f` lie in `{0, 1} ∪ A`. -/
theorem exists_mem_unitriangularSubgroup_mul_map_apply_mem {S : Type*} [Ring S] (f : R → S)
    (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    {A : Set S} {q : S → R} (hq : ∀ a, f (q a) + a ∈ A) {N : Matrix n n S}
    (hN : (N - 1).StrictBlockTriangular lev) :
    ∃ r ∈ unitriangularSubgroup lev R, ∀ i k,
      (N * (r : Matrix n n R).map f) i k ∈ insert 0 (insert 1 A) := by
  -- On and below the diagonal blocks `Z` is `1`; above them `N * Z = Z + (N - 1) * Z` has entries
  -- `f (q a) + a ∈ A`.
  obtain ⟨Z, hZ⟩ := hN.exists_apply_eq_ite f q
  have hZ_le {i k : n} (h : lev k ≤ lev i) : Z i k = (1 : Matrix n n R) i k :=
    (hZ i k).trans (ite_eq_left h)
  have hZ_tri : Z.BlockUnitriangular lev := blockUnitriangular_iff_forall_le.2 fun _ _ ↦ hZ_le
  obtain ⟨r, hr⟩ : IsUnit Z := (isUnit_iff_isUnit_det Z).2 hZ_tri.isUnit_det
  rw [← hr] at hZ hZ_le hZ_tri
  refine ⟨r, hZ_tri, fun i k ↦ ?_⟩
  have h_entry : (N * (r : Matrix n n R).map f) i k =
      f ((r : Matrix n n R) i k) + ((N - 1) * (r : Matrix n n R).map f) i k := by
    simp [sub_mul]
  rw [h_entry, hZ i k]
  split_ifs with h
  · -- On and below the diagonal blocks `(N - 1) * r` vanishes and `r` agrees with `1`.
    have h_zero : ((N - 1) * (r : Matrix n n R).map f) i k = 0 :=
      hN.mul_blockTriangular (hZ_tri.blockTriangular.map (⟨f, h₀⟩ : ZeroHom R S)) h
    rw [h_zero, add_zero]
    by_cases hik : i = k
    · exact .inr (.inl (by rw [hik, one_apply_eq, h₁]))
    · exact .inl (by rw [one_apply_ne hik, h₀])
  · exact .inr (.inr (hq _))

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

/-- The block-diagonal part of an element of the Levi subgroup is its entire matrix. -/
theorem blockDiagonalPart_eq_of_mem_leviSubgroup [DecidableEq α] {C : GL n R}
    (hC : C ∈ leviSubgroup τ R) : C.val.blockDiagonalPart τ = C.val :=
  Matrix.blockDiagonalPart_eq_self ((mem_leviSubgroup τ).mp hC)

/-- A diagonal matrix constant on each block commutes with the Levi subgroup. -/
theorem commute_diagonal_of_mem_leviSubgroup {μ : n → α} {C : GL n R}
    (hC : C ∈ leviSubgroup μ R) (f : α → R) :
    Commute (diagonal fun i ↦ f (μ i)) C.val :=
  commute_diagonal_of_apply_eq_zero (t := fun i ↦ f (μ i)) fun i j hij ↦
    (mem_leviSubgroup μ).mp hC i j fun h ↦ hij (congrArg f h)

variable {τ} in
/-- The Levi subgroup is closed under transposition. -/
theorem transpose_mem_leviSubgroup {g : GL n R} (hg : g ∈ leviSubgroup τ R) :
    (Matrix.GeneralLinearGroup.transposeMulEquiv n g).unop ∈ leviSubgroup τ R :=
  (mem_leviSubgroup τ).mpr fun i j hij ↦ by
    simpa using (mem_leviSubgroup τ).mp hg j i (Ne.symm hij)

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

/-- Along an injective ring homomorphism `f`, an invertible matrix is block upper triangular exactly
when its image under `f` is. -/
theorem comap_generalLinearGroupMap_blockTriangularGroup_of_injective {S : Type*} [CommRing S]
    [LinearOrder α] {f : R →+* S} (hf : Function.Injective f) :
    (blockTriangularGroup S τ).comap (GeneralLinearGroup.map f) = blockTriangularGroup R τ := by
  ext g
  simp [mem_blockTriangularGroup_iff, BlockTriangular, map_eq_zero_iff f hf]

/-- If every strict inequality `τ i < τ j` implies `τ' i < τ' j`, then
`parahoricSubgroup τ' I ≤ parahoricSubgroup τ I`. -/
theorem parahoricSubgroup_le_of_lt_imp_lt {β : Type*} [LinearOrder α] [LinearOrder β]
    {τ : n → α} {τ' : n → β} (h : ∀ i j : n, τ i < τ j → τ' i < τ' j) (I : Ideal R) :
    parahoricSubgroup τ' I ≤ parahoricSubgroup τ I :=
  fun _ hg ↦ (mem_parahoricSubgroup τ I).mpr fun i j hij ↦
    (mem_parahoricSubgroup τ' I).mp hg i j (h i j hij)

/-- The block upper triangular subgroup of a finer ranking is contained in that of the coarser
one. -/
theorem blockTriangularGroup_le_of_lt_imp_lt {β : Type*} [LinearOrder α] [LinearOrder β]
    {τ : n → α} {τ' : n → β} (h : ∀ i j, τ i < τ j → τ' i < τ' j) :
    blockTriangularGroup R τ' ≤ blockTriangularGroup R τ := fun _ hg ↦
  mem_blockTriangularGroup_iff.2 fun _ _ hij ↦ mem_blockTriangularGroup_iff.1 hg (h _ _ hij)

/-- The block upper unitriangular subgroup of a finer ranking contains that of the coarser one. -/
theorem unitriangularSubgroup_le_of_lt_imp_lt {β : Type*} [LinearOrder α] [LinearOrder β]
    {τ : n → α} {τ' : n → β} (h : ∀ i j, τ i < τ j → τ' i < τ' j) :
    unitriangularSubgroup τ R ≤ unitriangularSubgroup τ' R := fun _ hg ↦
  blockUnitriangular_iff_forall_le.2 fun i j hij ↦
    blockUnitriangular_iff_forall_le.1 hg i j (not_lt.1 (mt (h i j) hij.not_gt))

/-- The Levi subgroup of a finer labelling is contained in that of the coarser one. -/
theorem leviSubgroup_le_of_eq_imp_eq {β : Type*} {τ : n → α} {τ' : n → β}
    (h : ∀ i j, τ' i = τ' j → τ i = τ j) : leviSubgroup τ' R ≤ leviSubgroup τ R := fun _ hg ↦
  (mem_leviSubgroup τ).2 fun i j hij ↦ (mem_leviSubgroup τ').1 hg i j (mt (h i j) hij)

theorem leviSubgroup_le_parahoricSubgroup [LinearOrder α] (I : Ideal R) :
    leviSubgroup τ R ≤ parahoricSubgroup τ I := fun _ hg ↦
  (mem_parahoricSubgroup τ I).2 fun i j hij ↦ hg i j hij.ne ▸ I.zero_mem

variable {τ} in
/-- The Levi subgroup `leviSubgroup τ R` is contained in `blockTriangularGroup R τ`. -/
theorem leviSubgroup_le_blockTriangularGroup [LinearOrder α] :
    leviSubgroup τ R ≤ blockTriangularGroup R τ :=
  fun _ hg ↦ mem_blockTriangularGroup_iff.mpr fun _ _ hji ↦ (mem_leviSubgroup τ).mp hg _ _ hji.ne'

variable (R) in
/-- The block diagonal matrices normalize the block upper unitriangular matrices. -/
theorem leviSubgroup_le_normalizer_unitriangularSubgroup [LinearOrder α] :
    leviSubgroup τ R ≤ Subgroup.normalizer (unitriangularSubgroup τ R : Set (GL n R)) :=
  leviSubgroup_le_blockTriangularGroup.trans
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup R τ)

/-- The block upper triangular matrices for `b` in the Levi subgroup of `τ` normalize the block
upper unitriangular matrices for `b` in that Levi subgroup. -/
theorem blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer {β : Type*} [LinearOrder β]
    (R : Type*) [CommRing R] (τ : n → α) (b : n → β) :
    (blockTriangularGroup R b).subgroupOf (leviSubgroup τ R) ≤ Subgroup.normalizer
      ((unitriangularSubgroup b R).subgroupOf (leviSubgroup τ R) : Set (leviSubgroup τ R)) :=
  (Subgroup.comap_mono (blockTriangularGroup_le_normalizer_unitriangularSubgroup R b)).trans
    (Subgroup.le_normalizer_comap (leviSubgroup τ R).subtype)

/-- The block upper unitriangular matrices for `b` in the Levi subgroup of `τ` form a normal
subgroup of the block upper triangular ones. -/
instance normal_unitriangularSubgroup_subgroupOf_leviSubgroup_subgroupOf {β : Type*}
    [LinearOrder β] (R : Type*) [CommRing R] (τ : n → α) (b : n → β) :
    (((unitriangularSubgroup b R).subgroupOf (leviSubgroup τ R)).subgroupOf
      ((blockTriangularGroup R b).subgroupOf (leviSubgroup τ R))).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer
    (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer R τ b)

/-- The underlying matrix of a Levi element is block triangular. -/
theorem blockTriangular_val_of_mem_leviSubgroup [LinearOrder α] {μ : n → α} {C : GL n R}
    (hC : C ∈ leviSubgroup μ R) : C.val.BlockTriangular μ :=
  mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)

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
    GeneralLinearGroup.diagonal t ∈ leviSubgroup τ R :=
  (mem_leviSubgroup τ).mpr fun _ _ hij ↦ by simp [ne_of_apply_ne τ hij]

variable {τ} in
/-- Conjugation by a diagonal matrix preserves the block unitriangular matrices. -/
theorem diagGL_mul_mul_inv_mem_unitriangularSubgroup [LinearOrder α] (t : n → Rˣ) {u : GL n R}
    (hu : u ∈ unitriangularSubgroup τ R) :
    GeneralLinearGroup.diagonal t * u * (GeneralLinearGroup.diagonal t)⁻¹ ∈
      unitriangularSubgroup τ R :=
  (Subgroup.mem_normalizer_iff.1 (leviSubgroup_le_normalizer_unitriangularSubgroup R τ
    (diagGL_mem_leviSubgroup τ t)) u).1 hu

/-- An injective relabelling does not change the Levi subgroup, which only depends on which indices
have the same label. -/
theorem leviSubgroup_comp_of_injective {β : Type*} {e : α → β} (he : Function.Injective e)
    (R : Type*) [CommRing R] : leviSubgroup (e ∘ τ) R = leviSubgroup τ R := by
  ext g
  simp [he.ne_iff]

/-- If the labelling is injective, then the Levi subgroup is the group of invertible diagonal
matrices. -/
theorem leviSubgroup_eq_range_diagonal_of_injective {τ : n → α} (hτ : Function.Injective τ)
    (R : Type*) [CommRing R] :
    leviSubgroup τ R = (GeneralLinearGroup.diagonal : (n → Rˣ) →* GL n R).range :=
  Subgroup.ext fun g ↦ by
    rw [MonoidHom.mem_range, ← Set.mem_range, mem_range_diagGL_iff]
    simp [IsDiag, Pairwise, hτ.ne_iff]

/-- If the labelling of `Fin n` is injective, then the Levi subgroup is the diagonal torus. -/
theorem leviSubgroup_eq_diagonalTorus_of_injective {n : ℕ} {τ : Fin n → α}
    (hτ : Function.Injective τ) (R : Type*) [CommRing R] : leviSubgroup τ R = diagonalTorus R n :=
  (leviSubgroup_eq_range_diagonal_of_injective hτ R).trans <| Subgroup.ext fun _ ↦
    MonoidHom.mem_range.trans mem_diagonalTorus_iff_exists_diagGL.symm

/-- If the labelling is injective, then the Levi subgroup is commutative. -/
theorem isMulCommutative_leviSubgroup_of_injective {τ : n → α} (hτ : Function.Injective τ)
    (R : Type*) [CommRing R] : IsMulCommutative (leviSubgroup τ R) := by
  rw [leviSubgroup_eq_range_diagonal_of_injective hτ]
  infer_instance

/-- The Levi subgroup for the labels in the opposite order is the same. -/
@[simp]
theorem leviSubgroup_toDual (R : Type*) [CommRing R] :
    leviSubgroup (OrderDual.toDual ∘ τ) R = leviSubgroup τ R :=
  leviSubgroup_comp_of_injective τ OrderDual.toDual.injective R

/-- Along an injective ring homomorphism `f`, an invertible matrix is block diagonal exactly when
its image under `f` is: the preimage of the Levi subgroup is the Levi subgroup. -/
theorem comap_generalLinearGroupMap_leviSubgroup {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) :
    (leviSubgroup τ S).comap (GeneralLinearGroup.map f) = leviSubgroup τ R := by
  ext g
  simp [map_eq_zero_iff f hf]

variable {τ} in
/-- A ring homomorphism maps block diagonal matrices to block diagonal matrices. -/
theorem map_mem_leviSubgroup {S : Type*} [CommRing S] (f : R →+* S) {g : GL n R}
    (hg : g ∈ leviSubgroup τ R) : GeneralLinearGroup.map f g ∈ leviSubgroup τ S :=
  (mem_leviSubgroup τ).2 fun i j hij ↦ by simp [(mem_leviSubgroup τ).1 hg i j hij]

/-- The homomorphism of Levi subgroups which applies a ring homomorphism to the entries. -/
def leviSubgroupMap {S : Type*} [CommRing S] (f : R →+* S) :
    leviSubgroup τ R →* leviSubgroup τ S :=
  ((GeneralLinearGroup.map f).comp (leviSubgroup τ R).subtype).codRestrict _ fun g ↦
    map_mem_leviSubgroup f g.property

/-- The homomorphism of Levi subgroups applies the ring homomorphism to the entries. -/
@[simp]
theorem coe_leviSubgroupMap {S : Type*} [CommRing S] (f : R →+* S) (g : leviSubgroup τ R) :
    (leviSubgroupMap τ f g : GL n S) = GeneralLinearGroup.map f g :=
  (rfl)

/-- The homomorphism of Levi subgroups is compatible with the inclusions in the general linear
groups. -/
theorem subtype_comp_leviSubgroupMap {S : Type*} [CommRing S] (f : R →+* S) :
    (leviSubgroup τ S).subtype.comp (leviSubgroupMap τ f) =
      (GeneralLinearGroup.map f).comp (leviSubgroup τ R).subtype :=
  (rfl)

/-- For a constant labelling, the Levi subgroup is all of `GL n R`. -/
@[simp]
theorem leviSubgroup_const (c : α) (R : Type*) [CommRing R] :
    leviSubgroup (fun _ : n ↦ c) R = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ (mem_leviSubgroup _).2 fun _ _ h ↦ (h rfl).elim

/-- For a constant ranking, the block upper unitriangular subgroup is trivial. -/
@[simp]
theorem unitriangularSubgroup_const [LinearOrder α] (c : α) (R : Type*) [CommRing R] :
    unitriangularSubgroup (fun _ : n ↦ c) R = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ hg ↦ Units.ext <| Matrix.ext fun i j ↦
    blockUnitriangular_iff_forall_le.1 hg i j le_rfl

/-- For a constant labelling, the parahoric subgroup is all of `GL n R`. -/
@[simp]
theorem parahoricSubgroup_const [LinearOrder α] (c : α) (I : Ideal R) :
    parahoricSubgroup (fun _ : n ↦ c) I = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ (mem_parahoricSubgroup _ I).2 fun _ _ h ↦ (lt_irrefl c h).elim

variable {τ} in
/-- **Uniqueness of the block `UDL` factorization.** An invertible matrix is in at most one way a
product of a block upper unitriangular, a block diagonal and a block lower unitriangular matrix. -/
theorem eq_of_unitriangular_mul_levi_mul_unitriangular_eq [LinearOrder α]
    {u u' d d' l l' : GL n R}
    (hu : u ∈ unitriangularSubgroup τ R) (hd : d ∈ leviSubgroup τ R)
    (hl : l ∈ unitriangularSubgroup (OrderDual.toDual ∘ τ) R)
    (hu' : u' ∈ unitriangularSubgroup τ R) (hd' : d' ∈ leviSubgroup τ R)
    (hl' : l' ∈ unitriangularSubgroup (OrderDual.toDual ∘ τ) R)
    (h : u * d * l = u' * d' * l') : u = u' ∧ d = d' ∧ l = l' := by
  -- The inverses of the two products are block `LDU` factorizations.
  have hD {g : GL n R} (hg : g ∈ leviSubgroup τ R) :
      (g : Matrix n n R).BlockTriangular (OrderDual.toDual ∘ τ) :=
    blockTriangular_val_of_mem_leviSubgroup (by rwa [leviSubgroup_toDual])
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_blockLDU_eq ((mem_unitriangularSubgroup _).1 (inv_mem hl))
    (blockTriangular_val_of_mem_leviSubgroup (inv_mem hd)) (hD (inv_mem hd))
    ((mem_unitriangularSubgroup _).1 (inv_mem hu)) ((mem_unitriangularSubgroup _).1 (inv_mem hl'))
    (blockTriangular_val_of_mem_leviSubgroup (inv_mem hd')) (hD (inv_mem hd'))
    ((mem_unitriangularSubgroup _).1 (inv_mem hu')) (isUnits_det_units d⁻¹)
    (by simpa only [_root_.mul_inv_rev, mul_assoc, Units.val_mul] using congrArg (Units.val ·⁻¹) h)
  exact ⟨inv_injective (Units.ext h₃), inv_injective (Units.ext h₂), inv_injective (Units.ext h₁)⟩

end Parahoric

end TauCeti

/-! ### Two-block parahoric subgroups as stabilizers

For a set `s` of indices and an ideal `I`, write `L_s(I) = Submodule.pi s (fun _ ↦ I)` for the
module of vectors in `Rⁿ` whose coordinates in `s` lie in `I`. The parahoric subgroup modulo `I`
of the labelling that is `false` on `s` and `true` off `s` is the stabilizer of `L_s(I)`; for
`s = {b | b < r}` and the maximal ideal `𝔪` of `W` this is the description of `P_{τ_r}(W)`
(`TauCeti.GeneralLinear.parahoricSubgroup_twoBlockLabel_eq_stabilizer`) as the stabilizer of
`{v ∈ Wᵏ : v_b ∈ 𝔪 for b < r}` in the docstring of `New.ParahoricCosets` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). An earlier
Tau Ceti proof over a discrete valuation ring, by reduction to the residue field, is
`mem_stabilizer_standardResidueSubspace_iff` in Tau Ceti PR #51046 by sqrt-of-2; the proof here
is direct, for any commutative ring and ideal. -/

namespace Matrix

variable {R n : Type*} [CommSemiring R] [Fintype n]

namespace GeneralLinearGroup

open scoped Pointwise

variable [DecidableEq n]

/-- `g • L_s(I) ≤ L_t(I)` exactly when `g_{ab} ∈ I` for `a ∈ t` and `b ∉ s`, where `L_s(I)` is the
module of vectors whose coordinates in `s` lie in `I`. -/
theorem smul_pi_le_pi_iff (g : GL n R) {s t : Set n} {I : Ideal R} :
    g • Submodule.pi s (fun _ ↦ (I : Submodule R R)) ≤
        Submodule.pi t (fun _ ↦ (I : Submodule R R)) ↔
      ∀ a ∈ t, ∀ b ∉ s, (g : Matrix n n R) a b ∈ I := by
  rw [← map_mulVecLin_pi_le_pi_iff]
  -- `g • N` is the image of `N` under `v ↦ g *ᵥ v`.
  convert Iff.rfl using 2
  ext x
  simp [Submodule.mem_smul_pointwise_iff_exists, Units.smul_def, Matrix.smul_eq_mulVec]

/-- An invertible matrix maps the coordinate subspace of `s` into that of `t` exactly when its
entries `g i j` with `j ∈ s` and `i ∉ t` vanish. -/
theorem smul_spanSubset_le_spanSubset_iff (g : GL n R) {s t : Set n} :
    g • Pi.spanSubset R s ≤ Pi.spanSubset R t ↔
      ∀ i j, j ∈ s → i ∉ t → (g : Matrix n n R) i j = 0 := by
  rw [← forall_mulVec_mem_spanSubset_iff (p := (· ∈ s)) (q := (· ∈ t))]
  simp [IsMemLE.le_iff_mem_imp_mem, Submodule.mem_smul_pointwise_iff_exists, Units.smul_def,
    Matrix.smul_eq_mulVec]

end GeneralLinearGroup

end Matrix

namespace TauCeti

open scoped Pointwise

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The parahoric subgroup modulo `I` of the labelling that is `false` on `s` and `true` off `s`
is the stabilizer of the module of vectors whose coordinates in `s` lie in `I`. -/
theorem parahoricSubgroup_eq_stabilizer_pi {s : Set n} [DecidablePred (· ∈ s)] {I : Ideal R} :
    parahoricSubgroup (fun i ↦ decide (i ∉ s)) I =
      MulAction.stabilizer (GL n R) (Submodule.pi s fun _ ↦ (I : Submodule R R)) := by
  have key (g : GL n R) : g ∈ parahoricSubgroup (fun i ↦ decide (i ∉ s)) I ↔
      g • Submodule.pi s (fun _ ↦ (I : Submodule R R)) ≤
        Submodule.pi s (fun _ ↦ (I : Submodule R R)) := by
    rw [mem_parahoricSubgroup, Matrix.GeneralLinearGroup.smul_pi_le_pi_iff]
    exact ⟨fun h a ha b hb ↦ h a b (decide_notMem_lt_decide_notMem_iff.mpr ⟨ha, hb⟩),
      fun h a b hab ↦ h a (decide_notMem_lt_decide_notMem_iff.mp hab).1 b
        (decide_notMem_lt_decide_notMem_iff.mp hab).2⟩
  ext g
  refine (key g).trans ⟨fun h ↦ Submodule.mem_stabilizer_iff_smul_le.mpr
    ⟨h, (key g⁻¹).mp (inv_mem ((key g).mpr h))⟩,
    fun h ↦ (Submodule.mem_stabilizer_iff_smul_le.mp h).1⟩

/-- An invertible matrix `g` stabilizes the module of vectors whose coordinates in `s` lie in `I`
exactly when `g_{ab} ∈ I` for `a ∈ s` and `b ∉ s`. For `I = 0` and `s` the complement of `{b}`,
this says that `g` stabilizes the line spanned by the basis vector `e_b` exactly when its `b`-th
column vanishes off the diagonal. -/
theorem _root_.Matrix.GeneralLinearGroup.mem_stabilizer_pi_iff {g : GL n R} {s : Set n}
    {I : Ideal R} :
    g ∈ MulAction.stabilizer (GL n R) (Submodule.pi s fun _ ↦ (I : Submodule R R)) ↔
      ∀ a ∈ s, ∀ b ∉ s, (g : Matrix n n R) a b ∈ I := by
  classical
  rw [← parahoricSubgroup_eq_stabilizer_pi, mem_parahoricSubgroup]
  simp only [decide_notMem_lt_decide_notMem_iff, and_imp]
  exact forall_congr' fun a ↦ forall_comm

end TauCeti
