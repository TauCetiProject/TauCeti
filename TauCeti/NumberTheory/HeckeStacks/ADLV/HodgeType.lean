/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Submodule
public import TauCeti.NumberTheory.HeckeStacks.ADLV.FrobeniusDivisibility
public import TauCeti.NumberTheory.NumericalSemigroup.ExtendedSemiModule
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Quotient.Pi
import TauCeti.NumberTheory.HeckeStacks.ADLV.Colength
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Valuation.AddValuation
import TauCeti.RingTheory.Valuation.Ideal.Length

/-!
# The extended semi-module of a superbasic lattice

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an
element `ϖ` of valuation `1`, let `σ` be a ring endomorphism of `K` preserving `v`, and let
`Φ = TauCeti.ADLV.superbasicFrobenius m σ ϖ` be the `σ`-semilinear map `x ↦ b σ(x)` of `K^h` for the
superbasic element `b e_i = e_{i+m}`. A lattice `M ⊆ K^h` has *Hodge type* `μ ∈ ℕ^h`
(`TauCeti.ADLV.HasHodgeType`) when it has bases `u` and `e` with `Φ (u i) = ϖ ^ μ i • e i`.

Viehmann attaches to `M` its set `A(M)` of leading indices (`TauCeti.ADLV.leadingIndices`) and the
function `φ_M` (`TauCeti.ADLV.frobeniusDivisibility`). This file proves that `A(M)` decomposes into
`h` sequences along which `φ_M` rises by one, with initial values `μ` up to order
(`TauCeti.ADLV.HasHodgeType.exists_isSequenceDecomposition`). With the properties of `φ_M` already
known this makes `(A(M), φ_M)` an extended semi-module for `μ` when `A(M)` is normalized
(`TauCeti.ADLV.HasHodgeType.extendedSemiModule`). These pairs label the strata of the affine
Deligne–Lusztig variety of `b` and `μ`, whose expected dimensions are the numbers of chart indices
`TauCeti.ExtendedSemiModule.chartIndices`.

The proof counts. The `a` with `n ≤ φ_M a` are the leading indices of the lattice `M_n` of the
`x ∈ M` with `ϖ^(-n) Φ(x) ∈ M`, so the number of `a ≥ c` with `φ_M a = n` is the length of the
quotient of `M_n` by `M_{n+1}`, cut down to the vectors of leading index at least `c`
(`TauCeti.ADLV.length_quotient_comap_subtype_eq_encard`). Without a bound `c` the Hodge type
computes this length as the number of `i` with `μ i ≤ n`. With one, multiplication by `ϖ` embeds the
quotient at `(n, c - h)` into the quotient at `(n + 1, c)`. These are the hypotheses of the
combinatorial criterion `TauCeti.exists_isSequenceDecomposition`.

## Main definitions

* `TauCeti.ADLV.HasHodgeType v m σ ϖ μ M`: the lattice `M` has Hodge type `μ`.
* `TauCeti.ADLV.HasHodgeType.extendedSemiModule`: the extended semi-module `(A(M), φ_M)`.

## Main results

* `TauCeti.ADLV.HasHodgeType.encard_setOf_frobeniusDivisibility_lt` and
  `TauCeti.ADLV.HasHodgeType.encard_setOf_frobeniusDivisibility_eq`: there are
  `∑ i, max (n - μ i) 0` leading indices with `φ_M a < n`, and as many integers with `φ_M a = n` as
  `i` with `μ i ≤ n`.
* `TauCeti.ADLV.HasHodgeType.exists_isSequenceDecomposition`: the decomposition into sequences.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Definition 3.4 and §4.
-/

public section

namespace TauCeti.ADLV

open Module Submodule

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {h : ℕ} [NeZero h] {m : ℕ}
  {σ : K →+* K} {ϖ : K} {μ : Fin h → ℕ}
  {M : Submodule (AddValuation.toValuation v).integer (Fin h → K)}

/-! ### Hodge types -/

variable (v) in
/-- The lattice `M ⊆ K^h` has *Hodge type* `μ` for the superbasic Frobenius `Φ = b σ`: it has two
bases `u` and `e` over the valuation ring with `Φ (u i) = ϖ ^ μ i • e i`. This says that `M` and the
lattice spanned by `Φ(M)` are in relative position `μ`, up to the order of the entries. -/
def HasHodgeType (m : ℕ) (σ : K →+* K) (ϖ : K) (μ : Fin h → ℕ)
    (M : Submodule (AddValuation.toValuation v).integer (Fin h → K)) : Prop :=
  ∃ u e : Basis (Fin h) K (Fin h → K),
    span (AddValuation.toValuation v).integer (Set.range u) = M ∧
    span (AddValuation.toValuation v).integer (Set.range e) = M ∧
    ∀ i, superbasicFrobenius m σ ϖ (u i) = ϖ ^ μ i • e i

/-- Unfolding of the Hodge type into a pair of bases. -/
theorem hasHodgeType_iff : HasHodgeType v m σ ϖ μ M ↔
    ∃ u e : Basis (Fin h) K (Fin h → K),
      span (AddValuation.toValuation v).integer (Set.range u) = M ∧
      span (AddValuation.toValuation v).integer (Set.range e) = M ∧
      ∀ i, superbasicFrobenius m σ ϖ (u i) = ϖ ^ μ i • e i :=
  Iff.rfl

/-- If `Φ (u i) = ϖ ^ μ i • e i`, the coordinates of `Φ x` in the basis `e` are the
`ϖ ^ μ i σ(xᵢ)`, for `xᵢ` the coordinates of `x` in the basis `u`. -/
private theorem repr_superbasicFrobenius {u e : Basis (Fin h) K (Fin h → K)}
    (hue : ∀ i, superbasicFrobenius m σ ϖ (u i) = ϖ ^ μ i • e i) (x : Fin h → K) (i : Fin h) :
    e.repr (superbasicFrobenius m σ ϖ x) i = σ (u.repr x i) * ϖ ^ μ i := by
  conv_lhs => rw [← u.sum_repr x]
  simp only [map_sum, LinearMap.map_smulₛₗ, hue, map_smul, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, smul_eq_mul, Basis.repr_self]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

namespace HasHodgeType

/-- A lattice with a Hodge type `μ ∈ ℕ^h` is stable under `Φ`. -/
theorem superbasicFrobenius_mem (hM : HasHodgeType v m σ ϖ μ M) (hσ : ∀ c, v (σ c) = v c)
    (hϖ : v ϖ = 1) {x : Fin h → K} (hx : x ∈ M) : superbasicFrobenius m σ ϖ x ∈ M := by
  obtain ⟨u, e, hu, he, hue⟩ := hM
  rw [← hu, Basis.mem_span_integer_iff] at hx
  rw [← he, Basis.mem_span_integer_iff]
  intro i
  rw [repr_superbasicFrobenius hue, v.map_mul, hσ, AddValuation.map_pow_of_map_eq_one hϖ]
  exact add_nonneg (hx i) (by exact_mod_cast (μ i).zero_le)

/-- The leading indices of a lattice with a Hodge type are bounded below. -/
theorem bddBelow_leadingIndices (hM : HasHodgeType v m σ ϖ μ M) :
    BddBelow (leadingIndices v (M : Set (Fin h → K))) := by
  obtain ⟨u, -, rfl, -⟩ := hM
  exact bddBelow_leadingIndices_span u

/-- A lattice with a Hodge type contains every vector of large enough leading index. -/
theorem exists_forall_le_leadingIndex_mem (hM : HasHodgeType v m σ ϖ μ M) :
    ∃ N : ℤ, ∀ y : Fin h → K, (N : WithTop ℤ) ≤ leadingIndex v y → y ∈ M := by
  obtain ⟨u, -, rfl, -⟩ := hM
  exact exists_forall_le_leadingIndex_mem_span
    (Matrix.linearIndependent_row_iff_isUnit.mp u.linearIndependent |>.map
      Matrix.detMonoidHom).ne_zero

end HasHodgeType

/-! ### The superlevel lattices of `φ_M` -/

/-- The lattice of the `x ∈ M` with `ϖ^(-n) Φ(x) ∈ M`. Its leading indices are the `a` with
`n ≤ φ_M a`. -/
private def superlevel (hσ : ∀ c, v (σ c) = v c) (m : ℕ) (ϖ : K)
    (M : Submodule (AddValuation.toValuation v).integer (Fin h → K)) (n : ℕ) :
    Submodule (AddValuation.toValuation v).integer (Fin h → K) where
  carrier := {x | x ∈ M ∧ (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M}
  add_mem' hx hy := ⟨M.add_mem hx.1 hy.1, by
    rw [map_add, smul_add]
    exact M.add_mem hx.2 hy.2⟩
  zero_mem' := by simp
  smul_mem' c x hx := ⟨M.smul_mem c hx.1, by
    rw [Subring.smul_def, LinearMap.map_smulₛₗ, smul_comm]
    refine AddValuation.smul_mem_of_nonneg ?_ hx.2
    rw [hσ]
    exact (AddValuation.mem_integer_toValuation_iff v).mp c.property⟩

section Superlevel

variable (hσ : ∀ c, v (σ c) = v c)

private theorem mem_superlevel {n : ℕ} {x : Fin h → K} :
    x ∈ superlevel hσ m ϖ M n ↔ x ∈ M ∧ (ϖ ^ n)⁻¹ • superbasicFrobenius m σ ϖ x ∈ M :=
  Iff.rfl

private theorem superlevel_le (n : ℕ) : superlevel hσ m ϖ M n ≤ M :=
  fun _ hx => hx.1

private theorem superlevel_succ_le (hϖ : v ϖ = 1) (n : ℕ) :
    superlevel hσ m ϖ M (n + 1) ≤ superlevel hσ m ϖ M n :=
  fun _ hx => ⟨hx.1, AddValuation.inv_pow_smul_mem_of_le (AddValuation.ne_zero_of_map_eq_one hϖ)
    (zero_le_one.trans_eq hϖ.symm) hx.2 n.le_succ⟩

/-- The leading indices of the `n`-th superlevel lattice are the `a` with `n ≤ φ_M a`. -/
private theorem leadingIndices_superlevel (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ ϖ x ∈ M) (n : ℕ) :
    leadingIndices v (superlevel hσ m ϖ M n : Set (Fin h → K)) =
      {a | (n : WithBot ℕ) ≤ frobeniusDivisibility v m σ ϖ M a} := by
  ext a
  simp only [Set.mem_ofPred_eq, coe_le_frobeniusDivisibility_iff hσ hϖ hbdd hΦ, mem_leadingIndices,
    SetLike.mem_coe, mem_superlevel]
  exact ⟨fun ⟨x, ⟨hx, hx'⟩, ha⟩ => ⟨x, hx, ha, hx'⟩, fun ⟨x, hx, ha, hx'⟩ => ⟨x, ⟨hx, hx'⟩, ha⟩⟩

/-- Every superlevel lattice contains the vectors of large enough leading index. -/
private theorem mem_superlevel_of_le_leadingIndex (hϖ : v ϖ = 1) {N : ℤ}
    (hN : ∀ y : Fin h → K, (N : WithTop ℤ) ≤ leadingIndex v y → y ∈ M) (n : ℕ) {y : Fin h → K}
    (hy : ((N + n * h : ℤ) : WithTop ℤ) ≤ leadingIndex v y) : y ∈ superlevel hσ m ϖ M n := by
  refine ⟨hN y ((WithTop.coe_le_coe.mpr (by linarith [show (0 : ℤ) ≤ n * h by positivity])).trans
    hy), hN _ ?_⟩
  rw [leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ]
  refine le_trans ?_ (add_le_add_left hy _)
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  linarith [show (0 : ℤ) ≤ m by positivity]

/-- Multiplication by `ϖ` carries the `n`-th superlevel lattice into the next one, and only the
vectors of `M` in the `n`-th superlevel lattice are carried there. -/
private theorem smul_mem_superlevel_succ_iff (hϖ : v ϖ = 1) {n : ℕ} {x : Fin h → K} (hx : x ∈ M) :
    ϖ • x ∈ superlevel hσ m ϖ M (n + 1) ↔ x ∈ superlevel hσ m ϖ M n := by
  have hϖ0 := AddValuation.ne_zero_of_map_eq_one hϖ
  have hv : v (σ ϖ / ϖ) = 0 := by simp [v.map_div, hσ, hϖ]
  have hv0 : σ ϖ / ϖ ≠ 0 := div_ne_zero ((map_ne_zero σ).mpr hϖ0) hϖ0
  rw [mem_superlevel, mem_superlevel, inv_pow_succ_smul_superbasicFrobenius_smul]
  refine ⟨fun ⟨_, h⟩ => ⟨hx, ?_⟩, fun ⟨_, h⟩ => ⟨AddValuation.smul_mem_of_nonneg
    (zero_le_one.trans_eq hϖ.symm) hx, AddValuation.smul_mem_of_nonneg hv.ge h⟩⟩
  have := AddValuation.smul_mem_of_nonneg (v.map_inv_of_map_eq_zero hv).ge h
  rwa [inv_smul_smul₀ hv0] at this

/-- The number of integers `a ≥ c` with `φ_M a = n` is the length of the quotient of two consecutive
superlevel lattices, cut down to the vectors of leading index at least `c`. -/
private theorem encard_setOf_eq_and_le (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ ϖ x ∈ M) {N : ℤ}
    (hN : ∀ y : Fin h → K, (N : WithTop ℤ) ≤ leadingIndex v y → y ∈ M) (n : ℕ) (c : ℤ) :
    {a | frobeniusDivisibility v m σ ϖ M a = n ∧ c ≤ a}.encard =
      Module.length (AddValuation.toValuation v).integer
        (↥(superlevel hσ m ϖ M n ⊓ leadingIndexSubmodule v h c) ⧸
          (superlevel hσ m ϖ M (n + 1)).comap (Submodule.subtype _)) := by
  set S := superlevel hσ m ϖ M n ⊓ leadingIndexSubmodule v h c
  set S' := superlevel hσ m ϖ M (n + 1) ⊓ leadingIndexSubmodule v h c
  have hcomap : (superlevel hσ m ϖ M (n + 1)).comap S.subtype = S'.comap S.subtype := by
    ext x
    exact ⟨fun hx => ⟨hx, x.property.2⟩, fun hx => hx.1⟩
  have hbdd' : BddBelow (leadingIndices v (S : Set (Fin h → K))) := by
    refine hbdd.mono fun a ha => ?_
    obtain ⟨x, hx, hxa⟩ := mem_leadingIndices.mp ha
    exact mem_leadingIndices.mpr ⟨x, hx.1.1, hxa⟩
  rw [hcomap, length_quotient_comap_subtype_eq_encard
    (inf_le_inf_right _ (superlevel_succ_le hσ hϖ n))
    (fun y hy hNy => ⟨mem_superlevel_of_le_leadingIndex hσ hϖ hN (n + 1) hNy, hy.2⟩) hbdd']
  congr 1
  ext a
  simp only [Submodule.coe_inf, leadingIndices_inter_leadingIndexSubmodule,
    leadingIndices_superlevel hσ hϖ hbdd hΦ, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_Ici]
  induction frobeniusDivisibility v m σ ϖ M a with
  | bot => simp
  | coe k =>
    simp only [Nat.cast_withBot, WithBot.coe_inj, WithBot.coe_le_coe]
    omega

include hσ in
/-- **The counting inequality.** For every `c`, at least as many integers `≥ c` have height `n + 1`
under `φ_M` as there are `a ≥ c - h` of height `n`, because multiplication by `ϖ` is injective from
the quotient counting the latter to the quotient counting the former. -/
private theorem encard_setOf_eq_and_le_add_le (hϖ : v ϖ = 1)
    (hbdd : BddBelow (leadingIndices v (M : Set (Fin h → K))))
    (hΦ : ∀ x ∈ M, superbasicFrobenius m σ ϖ x ∈ M) {N : ℤ}
    (hN : ∀ y : Fin h → K, (N : WithTop ℤ) ≤ leadingIndex v y → y ∈ M) (n : ℕ) (c : ℤ) :
    {a | frobeniusDivisibility v m σ ϖ M a = n ∧ c ≤ a + h}.encard ≤
      {a | frobeniusDivisibility v m σ ϖ M a = (n + 1 : ℕ) ∧ c ≤ a}.encard := by
  let ϖ' : (AddValuation.toValuation v).integer :=
    ⟨ϖ, (AddValuation.mem_integer_toValuation_iff v).mpr (zero_le_one.trans_eq hϖ.symm)⟩
  let f := LinearMap.lsmul (AddValuation.toValuation v).integer (Fin h → K) ϖ'
  have hf (x : Fin h → K) : f x = ϖ • x := Subring.smul_def ϖ' x
  have hfinj : Function.Injective f := fun x y hxy => by
    rw [hf, hf] at hxy
    exact smul_right_injective _ (AddValuation.ne_zero_of_map_eq_one hϖ) hxy
  simp only [← sub_le_iff_le_add]
  rw [encard_setOf_eq_and_le hσ hϖ hbdd hΦ hN, encard_setOf_eq_and_le hσ hϖ hbdd hΦ hN,
    ← TauCeti.length_quotient_comap_subtype_map hfinj]
  refine (TauCeti.length_quotient_anti ?_).trans
    (TauCeti.length_quotient_comap_subtype_mono (Submodule.map_le_iff_le_comap.mpr ?_) _)
  · rintro ⟨_, x, hx, rfl⟩ hx'
    exact ⟨x, (smul_mem_superlevel_succ_iff hσ hϖ hx.1.1).mp (hf x ▸ Submodule.mem_comap.mp hx'),
      rfl⟩
  · intro x hx
    rw [Submodule.mem_comap, hf]
    refine ⟨(smul_mem_superlevel_succ_iff hσ hϖ hx.1.1).mpr hx.1,
      mem_leadingIndexSubmodule.mpr ?_⟩
    rw [leadingIndex_smul (k := 1) hϖ]
    refine le_trans ?_ (add_le_add_left (mem_leadingIndexSubmodule.mp hx.2) _)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    linarith

end Superlevel

/-! ### Counting with the Hodge type -/

/-- For `x = ∑ xᵢ u i` in a lattice `M` of Hodge type `μ`, one has `ϖ^(-n) Φ(x) ∈ M` exactly when
`v(xᵢ) ≥ n - μ i` for every `i`. -/
private theorem mem_superlevel_iff (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    {u e : Basis (Fin h) K (Fin h → K)}
    (hu : span (AddValuation.toValuation v).integer (Set.range u) = M)
    (he : span (AddValuation.toValuation v).integer (Set.range e) = M)
    (hue : ∀ i, superbasicFrobenius m σ ϖ (u i) = ϖ ^ μ i • e i) {n : ℕ} {x : Fin h → K}
    (hx : x ∈ M) :
    x ∈ superlevel hσ m ϖ M n ↔ ∀ i, (((n - μ i : ℕ) : ℤ) : WithTop ℤ) ≤ v (u.repr x i) := by
  rw [mem_superlevel, and_iff_right hx]
  nth_rw 1 [← he]
  rw [Basis.mem_span_integer_iff]
  rw [← hu, Basis.mem_span_integer_iff] at hx
  refine forall_congr' fun i => ?_
  have hi := hx i
  rw [map_smul, smul_apply, smul_eq_mul, repr_superbasicFrobenius hue, v.map_mul,
    v.map_mul, v.map_inv, hσ, AddValuation.map_pow_of_map_eq_one hϖ,
    AddValuation.map_pow_of_map_eq_one hϖ]
  generalize v (u.repr x i) = w at hi ⊢
  induction w using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    norm_cast at hi ⊢
    omega

/-- The colength of the `n`-th superlevel lattice in a lattice of Hodge type `μ`. -/
private theorem length_quotient_superlevel (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hM : HasHodgeType v m σ ϖ μ M) (n : ℕ) :
    Module.length (AddValuation.toValuation v).integer
      (M ⧸ (superlevel hσ m ϖ M n).comap M.subtype) = ∑ i, ((n - μ i : ℕ) : ℕ∞) := by
  obtain ⟨u, e, hu, he, hue⟩ := hM
  let ϖ' : (AddValuation.toValuation v).integer :=
    ⟨ϖ, (AddValuation.mem_integer_toValuation_iff v).mpr (zero_le_one.trans_eq hϖ.symm)⟩
  subst hu
  -- In the coordinates of the basis `u`, the superlevel lattice is `∏ ϖ ^ (n - μ i) O`.
  let E := (u.restrictScalars (AddValuation.toValuation v).integer).equivFun
  have hmap : ((superlevel hσ m ϖ (span _ (Set.range u)) n).comap
      (Submodule.subtype _)).map E.toLinearMap =
      Submodule.pi Set.univ fun i => Ideal.span {ϖ' ^ (n - μ i)} := by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    rw [Submodule.mem_map_equiv, E.symm_apply_apply, Submodule.mem_comap, Submodule.subtype_apply,
      mem_superlevel_iff hσ hϖ rfl he hue x.property, Submodule.mem_pi]
    refine forall_congr' fun i => ?_
    have hpow : algebraMap (AddValuation.toValuation v).integer K (ϖ' ^ (n - μ i)) =
        ϖ ^ (n - μ i) := map_pow _ _ _
    rw [← u.restrictScalars_repr_apply (AddValuation.toValuation v).integer,
      imp_iff_right (Set.mem_univ i), Ideal.mem_span_singleton,
      (Valuation.integer.integers _).dvd_iff_le,
      AddValuation.toValuation_le_toValuation_iff, hpow, AddValuation.map_pow_of_map_eq_one hϖ,
      Basis.equivFun_apply]
  rw [(Submodule.Quotient.equiv _ _ E hmap).length_eq, (Submodule.quotientPi _).length_eq,
    Module.length_pi_of_fintype]
  exact Finset.sum_congr rfl fun i _ => AddValuation.length_quotient_span_singleton_pow hϖ _

namespace HasHodgeType

/-- **Heights and the Hodge type.** For a lattice `M` of Hodge type `μ`, the number of leading
indices `a` of `M` with `φ_M a < n` is `∑ i, max (n - μ i) 0`. -/
theorem encard_setOf_frobeniusDivisibility_lt (hM : HasHodgeType v m σ ϖ μ M)
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (n : ℕ) :
    {a | a ∈ leadingIndices v (M : Set (Fin h → K)) ∧
      frobeniusDivisibility v m σ ϖ M a < n}.encard = ∑ i, ((n - μ i : ℕ) : ℕ∞) := by
  obtain ⟨N, hN⟩ := hM.exists_forall_le_leadingIndex_mem
  rw [← length_quotient_superlevel hσ hϖ hM n, length_quotient_comap_subtype_eq_encard
    (superlevel_le hσ n) (fun y _ hy => mem_superlevel_of_le_leadingIndex hσ hϖ hN n hy)
    hM.bddBelow_leadingIndices, leadingIndices_superlevel hσ hϖ hM.bddBelow_leadingIndices
      (fun _ hx => hM.superbasicFrobenius_mem hσ hϖ hx)]
  congr 1
  ext a
  simp

/-- **Level sets and the Hodge type.** For a lattice `M` of Hodge type `μ`, the number of integers
`a` with `φ_M a = n` is the number of indices `i` with `μ i ≤ n`. -/
theorem encard_setOf_frobeniusDivisibility_eq (hM : HasHodgeType v m σ ϖ μ M)
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) (n : ℕ) :
    {a | frobeniusDivisibility v m σ ϖ M a = n}.encard = Finset.card {i | μ i ≤ n} := by
  have hlt := hM.encard_setOf_frobeniusDivisibility_lt hσ hϖ
  -- The level set is the difference of two consecutive sublevel sets.
  have hdiff : {a | frobeniusDivisibility v m σ ϖ M a = n} =
      {a | a ∈ leadingIndices v (M : Set (Fin h → K)) ∧
        frobeniusDivisibility v m σ ϖ M a < (n + 1 : ℕ)} \
      {a | a ∈ leadingIndices v (M : Set (Fin h → K)) ∧
        frobeniusDivisibility v m σ ϖ M a < n} := by
    ext a
    have hbot := frobeniusDivisibility_eq_bot_iff (v := v) (m := m) (σ := σ) (ϖ := ϖ) (M := M)
      (a := a)
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    generalize frobeniusDivisibility v m σ ϖ M a = w at hbot ⊢
    induction w with
    | bot => simp [hbot.mp rfl]
    | coe k =>
      have ha : a ∈ leadingIndices v (M : Set (Fin h → K)) := by simpa using hbot
      simp only [ha, true_and, Nat.cast_withBot, WithBot.coe_inj, WithBot.coe_lt_coe]
      omega
  have hsum : ∑ i, (n + 1 - μ i) = Finset.card {i | μ i ≤ n} + ∑ i, (n - μ i) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  have hadd := Set.encard_sdiff_add_encard_of_subset
    (s := {a | a ∈ leadingIndices v (M : Set (Fin h → K)) ∧
      frobeniusDivisibility v m σ ϖ M a < n})
    (t := {a | a ∈ leadingIndices v (M : Set (Fin h → K)) ∧
      frobeniusDivisibility v m σ ϖ M a < (n + 1 : ℕ)})
    fun a ha => ⟨ha.1, ha.2.trans (by norm_cast; omega)⟩
  rw [← hdiff, hlt, hlt, ← Nat.cast_sum, ← Nat.cast_sum, hsum, Nat.cast_add] at hadd
  exact WithTop.add_right_cancel (ENat.natCast_ne_top _) hadd

/-- **The decomposition into sequences** ([Vie06, §4]). For a lattice `M` of Hodge type `μ`, the set
`A(M)` of leading indices decomposes into `h` sequences for `φ_M` with initial values `μ`, up to
order. -/
theorem exists_isSequenceDecomposition (hM : HasHodgeType v m σ ϖ μ M)
    (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) :
    ∃ seq, IsSequenceDecomposition h μ (leadingIndices v (M : Set (Fin h → K)))
      (frobeniusDivisibility v m σ ϖ M) seq := by
  obtain ⟨N, hN⟩ := hM.exists_forall_le_leadingIndex_mem
  exact TauCeti.exists_isSequenceDecomposition (fun _ => frobeniusDivisibility_eq_bot_iff)
    (hM.encard_setOf_frobeniusDivisibility_eq hσ hϖ)
    (encard_setOf_eq_and_le_add_le hσ hϖ hM.bddBelow_leadingIndices
      (fun _ hx => hM.superbasicFrobenius_mem hσ hϖ hx) hN)

/-- **The extended semi-module of a lattice** ([Vie06, §4]). For a lattice `M` of Hodge type `μ`
whose semi-module `A(M)` is normalized, that is, which lies in the determinant-zero component
(`TauCeti.ADLV.isNormalizedSemiModule_leadingIndices_span_iff`), the pair `(A(M), φ_M)` is an
extended semi-module for `μ`. Viehmann's stratum of `M` is the set of lattices with the same
extended semi-module. -/
noncomputable def extendedSemiModule (hM : HasHodgeType v m σ ϖ μ M)
    (hσ : ∀ c, v (σ c) = v c) (hσs : Function.Surjective σ) (hϖ : v ϖ = 1)
    (hA : IsNormalizedSemiModule m h (leadingIndices v (M : Set (Fin h → K)))) :
    ExtendedSemiModule m h μ where
  A := leadingIndices v (M : Set (Fin h → K))
  isNormalizedSemiModule := hA
  φ := frobeniusDivisibility v m σ ϖ M
  φ_eq_bot_iff _ := frobeniusDivisibility_eq_bot_iff
  φ_add_h := frobeniusDivisibility_add_h hσ hϖ hM.bddBelow_leadingIndices
    fun _ hx => hM.superbasicFrobenius_mem hσ hϖ hx
  φ_le_semiModuleJump a _ := frobeniusDivisibility_le_semiModuleJump hσ hϖ
    hM.bddBelow_leadingIndices a
  φ_eq_semiModuleJump _ ha :=
    have ⟨_, hN⟩ := hM.exists_forall_le_leadingIndex_mem
    frobeniusDivisibility_eq_semiModuleJump hσ hσs hϖ hN ha
  exists_isSequenceDecomposition := hM.exists_isSequenceDecomposition hσ hϖ

section extendedSemiModule

variable (hM : HasHodgeType v m σ ϖ μ M) (hσ : ∀ c, v (σ c) = v c)
  (hσs : Function.Surjective σ) (hϖ : v ϖ = 1)
  (hA : IsNormalizedSemiModule m h (leadingIndices v (M : Set (Fin h → K))))

/-- The semi-module of the extended semi-module of `M` is the set of leading indices of `M`. -/
@[simp]
theorem extendedSemiModule_A :
    (hM.extendedSemiModule hσ hσs hϖ hA).A = leadingIndices v (M : Set (Fin h → K)) :=
  (rfl)

/-- The function of the extended semi-module of `M` is Viehmann's function `φ_M`. -/
@[simp]
theorem extendedSemiModule_φ :
    (hM.extendedSemiModule hσ hσs hϖ hA).φ = frobeniusDivisibility v m σ ϖ M :=
  (rfl)

end extendedSemiModule

end HasHodgeType

end TauCeti.ADLV
