/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Integers
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Valuation characterization and normaliser of pro-`p` Iwahori subgroups

The ordinary Iwahori contains a diagonal times permutation matrix exactly when the permutation
is trivial and the diagonal entries are valuation-ring units
(`TauCeti.diagGL_mul_permutationGL_mem_map_iwahori_iff`).

Let `K` be a field with a valuation subring `A`, and let `I₁ ⊆ GL_m(K)` be the image of the
pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m A` of `GL_m(A)`. Call a diagonal matrix
`GeneralLinearGroup.diagonal t`
*dominant* when its entries have weakly increasing multiplicative valuations
(`i ≤ j → A.valuation (t i) ≤ A.valuation (t j)`). This file characterizes membership in `I₁`
through the valuation of `A` and establishes diagonal conjugation, splitting, normaliser, and
transvection membership properties:

* `TauCeti.mem_map_iwahoriOne_iff`: membership in `I₁` via entrywise valuation bounds.
* `TauCeti.mem_map_iwahoriOne_of_mem_map_parahoricSubgroup_toDual`: an element of the
  `OrderDual.toDual`-parahoric subgroup with diagonal entries `≡ 1` mod `𝔪` lies in `I₁`.
* `TauCeti.diagGL_mem_map_iwahoriOne_iff`: membership of a diagonal matrix in `I₁`.
* `TauCeti.diagGL_mul_mul_inv_mem_map_iwahoriOne_of_isUpperTriangular`: for dominant
  `GeneralLinearGroup.diagonal t`
  and upper-triangular `u ∈ I₁`,
  `GeneralLinearGroup.diagonal t * u * (GeneralLinearGroup.diagonal t)⁻¹ ∈ I₁`.
* `TauCeti.diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular`: for dominant
  `GeneralLinearGroup.diagonal t`
  and lower-triangular `l ∈ I₁`,
  `(GeneralLinearGroup.diagonal t)⁻¹ * l * GeneralLinearGroup.diagonal t ∈ I₁`.
* `ValuationSubring.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul` and
  `ValuationSubring.exists_map_iwahoriOne_split`: Iwahori factorization and uniform dominant
  splitting of elements of `I₁`.
* `TauCeti.valuation_diag_eq_one_of_mem_map_iwahoriOne` and
  `TauCeti.valuation_eq_one_of_diagGL_mem_map_iwahoriOne`: every diagonal entry of `g ∈ I₁`
  (in particular each entry `t i` of `GeneralLinearGroup.diagonal t ∈ I₁`) has valuation `1`.
* `TauCeti.diagGL_mem_dominantDiagSubmonoid_of_mem_map_iwahoriOne`: every diagonal matrix in `I₁`
  lies in `A.valuation.dominantDiagSubmonoid m`.
* `Valuation.Integers.mem_map_iwahori_iff` and `TauCeti.mem_map_iwahori_iff`: membership in the
  Iwahori subgroup via entrywise valuation bounds, for the ring of integers of any valuation and for
  a valuation subring.
* `TauCeti.transvectionUnit_mem_map_iwahori_iff`: membership of a transvection in the Iwahori
  subgroup.
* `Valuation.map_iwahori_integer_eq`, `Valuation.mem_map_iwahori_integer_iff` and
  `Valuation.diagGL_mem_map_iwahori_integer_iff`: the Iwahori subgroup over the ring of integers
  `v.integer` of a valuation `v`.
* `Valuation.mem_map_iwahori_iff_le_exp` and
  `Valuation.transvectionUnit_mem_map_iwahori_iff_le_exp`: for a `ℤᵐ⁰`-valued
  valuation, membership in the Iwahori subgroup via the bounds `exp 0` and `exp (-1)`.
* `TauCeti.transvectionUnit_mem_map_iwahoriOne_or` and
  `TauCeti.conj_transvectionUnit_mem_map_iwahoriOne_or`: `I₁` contains one of the opposite
  transvections `x_{ij}(c)` and `x_{ji}(c⁻¹)`, also after conjugation by a monomial matrix.
* `TauCeti.transvectionUnit_mem_map_iwahoriOne_iff`: a transvection `1 + c E_{ij}`
  (`i ≠ j`) lies in `I₁` iff `v(c) ≤ 1` when `i < j`, and `v(c) < 1` when `j < i`.
* `TauCeti.transvectionUnit_mem_map_iwahoriOne`: the sufficient condition `v w < 1`, or
  `v w ≤ 1` with `i < j`, for a transvection `x_{ij}(w)` to lie in `I₁`.
* `TauCeti.monotone_valuation_of_diagGL_mem_normalizer_map_iwahoriOne` and
  `TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff`: a diagonal matrix
  `GeneralLinearGroup.diagonal t` normalising `I₁`
  has weakly increasing entry valuations, and in fact normalises `I₁` iff all of its diagonal
  entries share a common valuation.
* `ValuationSubring.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne`: for a uniformizer `ϖ` and
  `a : Fin N`, `permutationGL (Equiv.addRight a)⁻¹ * GeneralLinearGroup.diagonal s_a` conjugates
  `I₁` into `I₁`.
* `ValuationSubring.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne`: over a field `K` with a
  multiplicatively Archimedean valuation subring `A` and `s : m → Kˣ` with strictly increasing
  entry valuations, conjugating an upper-triangular `u : GL m K` with diagonal entries congruent
  to `1` modulo the maximal ideal by `GeneralLinearGroup.diagonal (s ^ k)` eventually lands in `I₁`.
* `TauCeti.diagGL_mulSingle_neg_inv_mul_mulSingle_mem_normalizer_map_iwahoriOne`: unit two-entry
  diagonal matrices `diag(-u⁻¹, u)` normalise `I₁`.
* `TauCeti.exists_iwahoriOne_factor_upper_diag_lower`: Iwahori factorisation of `g ∈ I₁` into an
  upper unitriangular matrix, a diagonal matrix in `I₁`, and a lower unitriangular matrix in `I₁`.

## References

* Adapted from `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.v_diag_eq_one_of_mem_proIwahori`, `New.diagGL_conj_mem_proIwahori_of_v_eq_one`, and
  `New.transvectionGL_mem_proIwahori`.
* `ValuationSubring.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne` is adapted from
  `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.conj_finCycle_inv_mul_diagGL_mem_proIwahori`.
* `ValuationSubring.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne` is adapted from the
  pro-`p` Iwahori contraction step of `New.IsExponent.eventually_apply_diagGL_pow_eq_zero` in
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized to
  `[MulArchimedean A.ValueGroupˣ]`.
-/

public section

namespace TauCeti

open Matrix
open WithZero (exp)
open scoped WithZero

/-- A diagonal times permutation matrix lies in the Iwahori subgroup over a valuation ring
exactly when its permutation is trivial and its diagonal entries are valuation-ring units. -/
theorem diagGL_mul_permutationGL_mem_map_iwahori_iff
    {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι] {A : ValuationSubring K}
    {d : ι → Kˣ} {σ : Equiv.Perm ι} :
    GeneralLinearGroup.diagonal d * permutationGL σ ∈
        (iwahori ι A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      σ = 1 ∧ ∀ i, d i ∈ A.unitGroup := by
  constructor
  · rintro ⟨g, hg, heq⟩
    have hunit (i : ι) := isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge hg i
    have hentry (i : ι) :
        ((g : Matrix ι ι A) i i : K) = if i = σ i then (d i : K) else 0 := by
      simpa [GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_diagonal_apply,
        Matrix.diagonal_apply] using congrArg (fun M : GL ι K ↦ (M : Matrix ι ι K) i i) heq
    have hσ (i : ι) : i = σ i := by
      by_contra hi
      exact (hunit i).ne_zero (Subtype.ext (by simpa [hi] using hentry i))
    refine ⟨Equiv.ext fun i ↦ (hσ i).symm, fun i ↦ ?_⟩
    have hd : (d i : K) = ((g : Matrix ι ι A) i i : K) := by
      have hi := hentry i
      rw [ite_eq_left (hσ i)] at hi
      exact hi.symm
    rw [A.mem_unitGroup_iff, hd, ← (hunit i).unit_spec]
    exact A.valuation_unit (hunit i).unit
  · rintro ⟨rfl, hd⟩
    let e (i : ι) : Aˣ := A.unitGroupMulEquiv ⟨d i, hd i⟩
    refine ⟨GeneralLinearGroup.diagonal e, diagGL_mem_upperTriangularCongruenceSubgroup e, ?_⟩
    ext i j
    by_cases hij : i = j <;> simp [hij, e]

/-- If left and right Iwahori factors relate two diagonal-times-permutation matrices as
`a m = m' b`, each pivot of `m` has valuation at most that of the pivot of `m'` in the same row.
The inequality is strict when the pivot column of `m` precedes that of `m'`. -/
theorem _root_.Valuation.monomial_pivot_le {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) {ι : Type*} [Fintype ι] [LinearOrder ι]
    {d e : ι → Kˣ} {σ τ : Equiv.Perm ι} {a b : GL ι w.valuationSubring}
    (ha : a ∈ iwahori ι w.valuationSubring) (hb : b ∈ iwahori ι w.valuationSubring)
    (h : GeneralLinearGroup.map (algebraMap w.valuationSubring K) a *
        (GeneralLinearGroup.diagonal d * permutationGL σ) =
      (GeneralLinearGroup.diagonal e * permutationGL τ) *
        GeneralLinearGroup.map (algebraMap w.valuationSubring K) b) (i : ι) :
    w (d i : K) ≤ w (e i : K) ∧
      (σ.symm i < τ.symm i → w (d i : K) < w (e i : K)) := by
  have hentry := congrArg (fun g : GL ι K ↦ g i (σ.symm i)) h
  rw [← mul_assoc, coe_mul_permutationGL_apply, Equiv.apply_symm_apply, mul_assoc] at hentry
  simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, mul_diagonal, diagonal_mul,
    permutationGL_coe, ← permMatrixHom_apply, permMatrixHom_mul_apply,
    GeneralLinearGroup.map_apply] at hentry
  have hdiag : w ((a i i : w.valuationSubring) : K) = 1 :=
    (Valuation.valuationSubring.integers w).one_of_isUnit
      (isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
        (IsLocalRing.ringJacobson_eq_maximalIdeal w.valuationSubring).ge ha i)
  have hval : w (d i : K) = w (e i : K) *
      w ((b (τ.symm i) (σ.symm i) : w.valuationSubring) : K) := by
    simpa [map_mul, hdiag, ValuationSubring.algebraMap_apply] using congrArg w hentry
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rw [hval]
    exact mul_le_of_le_one_right zero_le
      ((w.mem_valuationSubring_iff _).mp (b (τ.symm i) (σ.symm i)).property)
  · rw [hval]
    exact mul_lt_of_lt_one_right (w.pos_iff.mpr (e i).ne_zero)
      (w.mem_maximalIdeal_iff.mp (mem_upperTriangularCongruenceSubgroup_iff.mp hb hlt))

/-- **Valuation criterion for the Iwahori subgroup.** Let the local ring `O` be the ring of integers
of a valuation `v` of a field `K`. An invertible matrix over `K` comes from the Iwahori subgroup of
`GL_m(O)` exactly when its entries have valuation at most `1`, its entries below the diagonal have
valuation less than `1`, and its determinant has valuation `1`. -/
theorem _root_.Valuation.Integers.mem_map_iwahori_iff {K Γ₀ O m : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [CommRing O] [IsLocalRing O]
    [Algebra O K] [Fintype m] [LinearOrder m] (hv : v.Integers O) {g : GL m K} :
    g ∈ (iwahori m O).map (GeneralLinearGroup.map (algebraMap O K)) ↔
      (∀ i j, v (g i j) ≤ 1) ∧ (∀ ⦃i j⦄, j < i → v (g i j) < 1) ∧ v g.val.det = 1 := by
  rw [iwahori, ← parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup,
    hv.mem_map_parahoricSubgroup_iff]
  simp only [OrderDual.toDual_lt_toDual]

variable {K : Type*} [Field K] (A : ValuationSubring K) {m : Type*} [Fintype m] [LinearOrder m]

/-- **Membership in the Iwahori subgroup of `GL_m(K)`.** An invertible matrix over `K` comes from
the Iwahori subgroup of `GL_m(𝒪)` exactly when all its entries are integral, its entries below the
diagonal lie in the maximal ideal, and its determinant is a unit, all measured by the valuation of
`𝒪`. -/
theorem mem_map_iwahori_iff {g : GL m K} :
    g ∈ (iwahori m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      (∀ i j, A.valuation (g i j) ≤ 1) ∧ (∀ ⦃i j⦄, j < i → A.valuation (g i j) < 1) ∧
        A.valuation g.val.det = 1 :=
  (ValuationRing.integers A K).mem_map_iwahori_iff

/-- **Membership in the pro-`p` Iwahori subgroup of `GL_m(K)`.** An invertible matrix over `K`
comes from the pro-`p` Iwahori subgroup of `GL_m(𝒪)` exactly when all its entries are integral,
its entries below the diagonal lie in the maximal ideal, and its diagonal entries are congruent
to `1` modulo the maximal ideal, all measured by the valuation of `𝒪`. -/
theorem mem_map_iwahoriOne_iff {g : GL m K} :
    g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      (∀ i j, A.valuation (g i j) ≤ 1) ∧ (∀ ⦃i j⦄, j < i → A.valuation (g i j) < 1) ∧
        ∀ i, A.valuation (g i i - 1) < 1 := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hklow, hkdiag⟩ := mem_upperUnitriangularCongruenceSubgroup_iff.mp hk
    refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · rw [GeneralLinearGroup.map_apply, ValuationSubring.algebraMap_apply]
      exact A.valuation_le_one _
    · rw [GeneralLinearGroup.map_apply, ValuationSubring.algebraMap_apply]
      exact (A.valuation_lt_one_iff _).mp (hklow hji)
    · simpa [GeneralLinearGroup.map_apply] using
        (A.matrix_sub_one_apply_mem_maximalIdeal_iff (k : Matrix m m A) i i).mp (by
          simpa using hkdiag i)
  · rintro ⟨h1, hlow, hdiag⟩
    obtain ⟨M, hM_map⟩ := A.exists_map_matrix_eq_of_valuation_le_one h1
    have hM (i j : m) : ((M i j : A) : K) = g i j := by
      simpa using congr_fun₂ hM_map i j
    have hlowM : ∀ ⦃i j⦄, j < i → M i j ∈ IsLocalRing.maximalIdeal A := fun i j hji ↦
      (A.valuation_lt_one_iff _).mpr (by rw [hM]; exact hlow hji)
    have hdiagM : ∀ i, M i i - 1 ∈ IsLocalRing.maximalIdeal A := fun i ↦ by
      simpa using (A.matrix_sub_one_apply_mem_maximalIdeal_iff M i i).mpr (by
        simpa [hM] using hdiag i)
    obtain ⟨k, hk, hkM⟩ := exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge hlowM hdiagM
    refine ⟨k, hk, ?_⟩
    ext i j
    rw [GeneralLinearGroup.map_apply, ValuationSubring.algebraMap_apply, hkM, hM]

/-- Every element of `TauCeti.parahoricSubgroup OrderDual.toDual (IsLocalRing.maximalIdeal A)` in
`GL m K` whose diagonal entries satisfy `A.valuation (g i i - 1) < 1` lies in the pro-`p` Iwahori
subgroup `I₁`. -/
theorem mem_map_iwahoriOne_of_mem_map_parahoricSubgroup_toDual {g : GL m K}
    (hg : g ∈ (parahoricSubgroup (fun i : m ↦ OrderDual.toDual i)
      (IsLocalRing.maximalIdeal A)).map (GeneralLinearGroup.map (algebraMap A K)))
    (hdiag : ∀ i : m, A.valuation ((g : Matrix m m K) i i - 1) < 1) :
    g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨h1, hlow, _⟩ := (mem_map_parahoricSubgroup_iff A).mp hg
  exact (mem_map_iwahoriOne_iff A).mpr
    ⟨h1, fun i j hji ↦ hlow i j (OrderDual.toDual_lt_toDual.mpr hji), hdiag⟩

/-- A diagonal matrix lies in the pro-`p` Iwahori subgroup of `GL m K` exactly when every diagonal
entry satisfies `v (t i - 1) < 1`. -/
theorem diagGL_mem_map_iwahoriOne_iff {t : m → Kˣ} :
    GeneralLinearGroup.diagonal t ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      ∀ i : m, A.valuation ((t i : K) - 1) < 1 := by
  rw [mem_map_iwahoriOne_iff]
  constructor
  · rintro ⟨-, -, hdiag⟩
    simpa [GeneralLinearGroup.coe_diagonal_apply] using hdiag
  · intro hdiag
    refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦
        by simpa [GeneralLinearGroup.coe_diagonal_apply] using hdiag i⟩
    · by_cases hij : i = j
      · subst hij
        simpa [GeneralLinearGroup.coe_diagonal_apply,
            add_sub_cancel] using (A.valuation.map_one_add_of_lt (hdiag i)).le
      · simp [hij]
    · simp [hji.ne']

/-- Conjugating an upper-triangular element of `I₁` by a dominant diagonal matrix keeps it in
`I₁`. -/
theorem diagGL_mul_mul_inv_mem_map_iwahoriOne_of_isUpperTriangular {t : m → Kˣ}
    (ht : Monotone fun i ↦ A.valuation (t i : K)) {u : GL m K}
    (hu : u ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
    (hutri : (u : Matrix m m K).IsUpperTriangular) :
    GeneralLinearGroup.diagonal t * u * (GeneralLinearGroup.diagonal t)⁻¹ ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨h1, -, hdiag⟩ := (mem_map_iwahoriOne_iff A).mp hu
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [diagGL_mul_mul_inv_apply]
    rcases lt_or_ge j i with hji | hij
    · simp [hutri hji]
    · rw [Units.val_inv_eq_inv_val]
      exact (A.valuation.map_mul_mul_inv_le (ht hij)).trans (h1 i j)
  · rw [diagGL_mul_mul_inv_apply, hutri hji]
    simp
  · rw [diagGL_mul_mul_inv_apply_self]
    exact hdiag i

/-- Conjugating a lower-triangular element of `I₁` by the inverse of a dominant diagonal matrix
keeps it in `I₁`. -/
theorem diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular {t : m → Kˣ}
    (ht : Monotone fun i ↦ A.valuation (t i : K)) {l : GL m K}
    (hl : l ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
    (hltri : (l : Matrix m m K).IsLowerTriangular) :
    (GeneralLinearGroup.diagonal t)⁻¹ * l * GeneralLinearGroup.diagonal t ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨h1, hlow, hdiag⟩ := (mem_map_iwahoriOne_iff A).mp hl
  have hinv : (GeneralLinearGroup.diagonal t)⁻¹ = GeneralLinearGroup.diagonal t⁻¹ :=
      (map_inv GeneralLinearGroup.diagonal t).symm
  have hinv_inv : GeneralLinearGroup.diagonal t = (GeneralLinearGroup.diagonal t⁻¹)⁻¹ :=
      by rw [map_inv, inv_inv]
  rw [hinv, hinv_inv, mem_map_iwahoriOne_iff]
  have hstep (i j : m) (hji : j ≤ i) :
      A.valuation (((t⁻¹ i : Kˣ) : K) * l i j * ((t⁻¹ j)⁻¹ : Kˣ)) ≤ A.valuation (l i j) := by
    have heq : ((t⁻¹ i : Kˣ) : K) * l i j * ((t⁻¹ j)⁻¹ : Kˣ) = (t j : K) * l i j * (t i : K)⁻¹ := by
      simp [Pi.inv_apply, Units.val_inv_eq_inv_val]
      ring
    rw [heq]
    exact A.valuation.map_mul_mul_inv_le (ht hji)
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [diagGL_mul_mul_inv_apply]
    rcases lt_or_ge i j with hij | hji
    · simp [hltri hij]
    · exact (hstep i j hji).trans (h1 i j)
  · rw [diagGL_mul_mul_inv_apply]
    exact (hstep i j hji.le).trans_lt (hlow hji)
  · rw [diagGL_mul_mul_inv_apply_self]
    exact hdiag i

/-- **Iwahori factorization of `I₁` in `GL_m(K)`.** Every `g` in the image `I₁` of the pro-`p`
Iwahori subgroup of `GL_m(𝒪)` admits an upper-unitriangular factor `u ∈ I₁` such that `u⁻¹ * g`
is lower triangular (and lies in `I₁`). -/
theorem _root_.ValuationSubring.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul
    {g : GL m K} (hg : g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    ∃ u ∈ upperUnitriangularGroup m K,
      u ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ∧
      ((u⁻¹ * g : GL m K) : Matrix m m K).IsLowerTriangular := by
  obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨u', hu', hl⟩ := TauCeti.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge (iwahoriOne_le_iwahori hg')
  have hu'1 : u' ∈ iwahoriOne m A := by
    rw [← upperUnitriangularCongruenceSubgroup_bot] at hu'
    exact upperUnitriangularCongruenceSubgroup_mono bot_le hu'
  have hu : GeneralLinearGroup.map (algebraMap A K) u' ∈ upperUnitriangularGroup m K := by
    simpa only [UpperUnitriangularGroup.coe_map] using
      (UpperUnitriangularGroup.map (algebraMap A K) ⟨u', hu'⟩).property
  refine ⟨GeneralLinearGroup.map (algebraMap A K) u', hu, Subgroup.mem_map_of_mem _ hu'1, ?_⟩
  rw [← map_inv, ← map_mul]
  exact Matrix.BlockTriangular.map (algebraMap A K) hl

/-- The pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)` admits a uniform splitting along all dominant
diagonal matrices: every `c ∈ I₁` factors as `c = a * b` with
`GeneralLinearGroup.diagonal t * a * (GeneralLinearGroup.diagonal t)⁻¹ ∈ I₁`
and `(GeneralLinearGroup.diagonal t')⁻¹ * b * GeneralLinearGroup.diagonal t' ∈ I₁` for every
`t, t' : m → Kˣ` with weakly increasing
multiplicative valuations (`i ≤ j → A.valuation (t i) ≤ A.valuation (t j)`). -/
theorem _root_.ValuationSubring.exists_map_iwahoriOne_split {c : GL m K}
    (hc : c ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    ∃ a b : GL m K, c = a * b ∧
      (∀ t : m → Kˣ, (Monotone fun i ↦ A.valuation (t i : K)) →
        GeneralLinearGroup.diagonal t * a * (GeneralLinearGroup.diagonal t)⁻¹ ∈
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) ∧
      (∀ t' : m → Kˣ, (Monotone fun i ↦ A.valuation (t' i : K)) →
        (GeneralLinearGroup.diagonal t')⁻¹ * b * GeneralLinearGroup.diagonal t' ∈
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) := by
  obtain ⟨u, hu_ut, hu_mem, hlow⟩ :=
    A.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul hc
  have hu_tri : (u : Matrix m m K).IsUpperTriangular :=
    (UpperUnitriangularGroup.mem_iff.mp hu_ut).isUpperTriangular
  refine ⟨u, u⁻¹ * c, (mul_inv_cancel_left u c).symm,
    fun t ht ↦ diagGL_mul_mul_inv_mem_map_iwahoriOne_of_isUpperTriangular A ht hu_mem hu_tri,
    fun t' ht' ↦ diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular A ht'
      (mul_mem (inv_mem hu_mem) hc) hlow⟩

section

variable {A : ValuationSubring K}

/-- Every diagonal entry of an element of the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)` has
valuation `1`. -/
@[simp]
theorem valuation_diag_eq_one_of_mem_map_iwahoriOne {g : GL m K}
    (hg : g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) (i : m) :
    A.valuation (g i i) = 1 := by
  obtain ⟨-, -, hdiag⟩ := (mem_map_iwahoriOne_iff A).mp hg
  simpa [add_sub_cancel] using A.valuation.map_one_add_of_lt (hdiag i)

/-- Every entry `t i` of a diagonal matrix `GeneralLinearGroup.diagonal t` in the pro-`p` Iwahori
subgroup `I₁ ⊆ GL_m(K)`
has valuation `1`. -/
theorem valuation_eq_one_of_diagGL_mem_map_iwahoriOne {t : m → Kˣ}
    (ht : GeneralLinearGroup.diagonal t ∈ (iwahoriOne m A).map (GeneralLinearGroup.map
        (algebraMap A K))) (i : m) :
    A.valuation (t i : K) = 1 := by
  simpa [GeneralLinearGroup.coe_diagonal_apply] using valuation_diag_eq_one_of_mem_map_iwahoriOne
      ht i

/-- A diagonal matrix lying in the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)` is dominant, since all
its diagonal entries have valuation `1`. -/
theorem diagGL_mem_dominantDiagSubmonoid_of_mem_map_iwahoriOne {t : m → Kˣ}
    (ht : GeneralLinearGroup.diagonal t ∈ (iwahoriOne m A).map (GeneralLinearGroup.map
        (algebraMap A K))) :
    GeneralLinearGroup.diagonal t ∈ A.valuation.dominantDiagSubmonoid m :=
  (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun i j _ ↦
    ((valuation_eq_one_of_diagGL_mem_map_iwahoriOne ht i).trans
      (valuation_eq_one_of_diagGL_mem_map_iwahoriOne ht j).symm).le

/-- A transvection `1 + c E_{ij}` (`i ≠ j`) lies in the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)`
iff `A.valuation c ≤ 1` when `i < j` and `A.valuation c < 1` when `j < i`. -/
theorem transvectionUnit_mem_map_iwahoriOne_iff {i j : m} (hij : i ≠ j)
    (c : K) :
    transvectionUnit hij c ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      (i < j ∧ A.valuation c ≤ 1) ∨ (j < i ∧ A.valuation c < 1) := by
  constructor
  · intro hg
    obtain ⟨h1, hlow, -⟩ := (mem_map_iwahoriOne_iff A).mp hg
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl ⟨hlt, by simpa [coe_transvectionUnit_apply_same] using h1 i j⟩
    · exact Or.inr ⟨hgt, by simpa [coe_transvectionUnit_apply_same] using hlow hgt⟩
  · intro h
    have hc_le : A.valuation c ≤ 1 := h.elim (fun ⟨_, hle⟩ ↦ hle) (fun ⟨_, hlt⟩ ↦ hlt.le)
    let a : A := ⟨c, (A.valuation_le_one_iff c).mp hc_le⟩
    have ha_coe : (a : K) = c := rfl
    have ha_alg : algebraMap A K a = c := by rw [ValuationSubring.algebraMap_apply, ha_coe]
    rw [Subgroup.mem_map]
    refine ⟨transvectionUnit hij a, ?_, by rw [map_transvectionUnit, ha_alg]⟩
    rw [iwahoriOne, transvectionUnit_mem_upperUnitriangularCongruenceSubgroup_iff]
    rcases h with ⟨hlt, -⟩ | ⟨-, hlt⟩
    · exact Or.inl hlt
    · exact Or.inr ((A.valuation_lt_one_iff a).mpr (by rw [ha_coe]; exact hlt))

/-- A transvection `x_{ij}(w)` lies in the image of the pro-`p` Iwahori subgroup `iwahoriOne m A`
inside `GL_m(K)` whenever either `A.valuation w < 1`, or `A.valuation w ≤ 1` and `i < j`. -/
theorem transvectionUnit_mem_map_iwahoriOne {i j : m} (hij : i ≠ j) {w : K}
    (hw : A.valuation w < 1 ∨ (A.valuation w ≤ 1 ∧ i < j)) :
    transvectionUnit hij w ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [transvectionUnit_mem_map_iwahoriOne_iff]
  rcases hw with hw | ⟨hw, hlt⟩
  · exact (lt_or_gt_of_ne hij).imp (⟨·, hw.le⟩) (⟨·, hw⟩)
  · exact .inl ⟨hlt, hw⟩

/-- A transvection `x_{ij}(c)` (`i ≠ j`) lies in the Iwahori subgroup of `GL_m(K)` under the same
condition as in the pro-`p` Iwahori subgroup: `A.valuation c ≤ 1` when `i < j`, and
`A.valuation c < 1` when `j < i`. -/
theorem transvectionUnit_mem_map_iwahori_iff {i j : m} (hij : i ≠ j) (c : K) :
    transvectionUnit hij c ∈ (iwahori m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      (i < j ∧ A.valuation c ≤ 1) ∨ (j < i ∧ A.valuation c < 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subgroup.map_mono iwahoriOne_le_iwahori
    ((transvectionUnit_mem_map_iwahoriOne_iff hij c).2 h)⟩
  obtain ⟨hle, hlt, -⟩ := (mem_map_iwahori_iff A).1 h
  exact hij.lt_or_gt.imp (⟨·, by simpa using hle i j⟩) fun hji ↦ ⟨hji, by simpa using hlt hji⟩

/-- **One of two opposite transvections lies in the pro-`p` Iwahori subgroup.** For `i ≠ j` the
pro-`p` Iwahori subgroup contains `x_{ij}(c)` or `x_{ji}(c⁻¹)`. -/
theorem transvectionUnit_mem_map_iwahoriOne_or {i j : m} (hij : i ≠ j) (c : K) :
    transvectionUnit hij c ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ∨
      transvectionUnit hij.symm c⁻¹ ∈
        (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  have hc := A.valuation.pos_iff.2 hc
  simp only [transvectionUnit_mem_map_iwahoriOne_iff, map_inv₀, inv_le_one₀ hc, inv_lt_one₀ hc]
  have := lt_or_gt_of_ne hij
  have := le_or_gt (A.valuation c) 1
  have := lt_or_ge (A.valuation c) 1
  tauto

/-- Let `i ≠ j`, and let `w` be the monomial matrix with diagonal part `d` and
permutation part `σ`. The conjugates `w⁻¹ x_{ij}(c) w` and `w⁻¹ x_{ji}(c⁻¹) w` are again opposite
transvections of this form, so the pro-`p` Iwahori subgroup contains one of them. -/
theorem conj_transvectionUnit_mem_map_iwahoriOne_or (d : m → Kˣ) (σ : Equiv.Perm m) {i j : m}
    (hij : i ≠ j) (c : K) :
    (GeneralLinearGroup.diagonal d * permutationGL σ)⁻¹ * transvectionUnit hij c *
          (GeneralLinearGroup.diagonal d * permutationGL σ) ∈
        (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ∨
      (GeneralLinearGroup.diagonal d * permutationGL σ)⁻¹ * transvectionUnit hij.symm c⁻¹ *
          (GeneralLinearGroup.diagonal d * permutationGL σ) ∈
        (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  have hinv : ((d j)⁻¹ * c⁻¹ * d i : K) = ((d i)⁻¹ * c * d j : K)⁻¹ := by
    simp [mul_assoc]
  rw [diagGL_mul_permutationGL_inv_mul_transvectionUnit_mul,
    diagGL_mul_permutationGL_inv_mul_transvectionUnit_mul, hinv]
  exact transvectionUnit_mem_map_iwahoriOne_or _ _

/-- If a diagonal matrix `GeneralLinearGroup.diagonal t` normalises the pro-`p` Iwahori subgroup
`I₁ ⊆ GL_m(K)`,
then its diagonal entries have weakly increasing multiplicative valuations. -/
theorem monotone_valuation_of_diagGL_mem_normalizer_map_iwahoriOne {t : m → Kˣ}
    (ht : GeneralLinearGroup.diagonal t ∈ Subgroup.normalizer
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) : Set (GL m K))) :
    Monotone fun i ↦ A.valuation (t i : K) := by
  refine monotone_iff_forall_lt.mpr fun a b hab ↦ ?_
  have hx : transvectionUnit hab.ne (1 : K) ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
    rw [transvectionUnit_mem_map_iwahoriOne_iff]
    exact Or.inl ⟨hab, by simp⟩
  have hconj := (Subgroup.mem_normalizer_iff.mp ht _).mp hx
  rw [diagGL_mul_transvectionUnit_mul_inv, transvectionUnit_mem_map_iwahoriOne_iff] at hconj
  have hval : A.valuation ((t a : K) * 1 * ((t b)⁻¹ : Kˣ)) ≤ 1 :=
    hconj.elim (fun ⟨_, hle⟩ ↦ hle) (fun ⟨hba, _⟩ ↦ absurd hba hab.asymm)
  have hpos : 0 < A.valuation (t b : K) := pos_iff_ne_zero.mpr (by simp)
  simpa [Units.val_inv_eq_inv_val, mul_inv_le_iff₀ hpos] using hval

/-- A diagonal matrix normalises the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)` iff all of its
diagonal entries have the same valuation. -/
theorem diagGL_mem_normalizer_map_iwahoriOne_iff {t : m → Kˣ} :
    GeneralLinearGroup.diagonal t ∈ Subgroup.normalizer
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) : Set (GL m K)) ↔
      ∀ i j : m, A.valuation (t i : K) = A.valuation (t j : K) := by
  have hpos (x : Kˣ) : 0 < A.valuation (x : K) := pos_iff_ne_zero.mpr (by simp)
  constructor
  · intro h
    have hmono := monotone_valuation_of_diagGL_mem_normalizer_map_iwahoriOne h
    have hinv : GeneralLinearGroup.diagonal t⁻¹ ∈ Subgroup.normalizer
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) : Set (GL m K)) := by
      rw [map_inv]
      exact inv_mem h
    have hanti : Antitone fun i ↦ A.valuation (t i : K) := fun a b hab ↦ by
      have h2 := monotone_valuation_of_diagGL_mem_normalizer_map_iwahoriOne hinv hab
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀] at h2
      exact (inv_le_inv₀ (hpos (t a)) (hpos (t b))).mp h2
    exact constant_of_monotone_antitone hmono hanti
  · intro ht
    rw [Subgroup.mem_normalizer_iff]
    intro g
    have hval (i j : m) :
        A.valuation (((GeneralLinearGroup.diagonal t * g *
            (GeneralLinearGroup.diagonal t)⁻¹ : GL m K) : Matrix m m K) i j) =
          A.valuation (g i j) := by
      rw [diagGL_mul_mul_inv_apply]
      simp [Units.val_inv_eq_inv_val, ht i j, mul_right_comm, (hpos (t j)).ne']
    simp only [mem_map_iwahoriOne_iff, hval, diagGL_mul_mul_inv_apply_self]

end

section Integer

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- The Iwahori subgroup of `GL_m(K)` over the ring of integers `v.integer` of a valuation is the
one over its valuation subring, which has the same elements. -/
theorem _root_.Valuation.map_iwahori_integer_eq :
    (iwahori m v.integer).map (GeneralLinearGroup.map (algebraMap v.integer K)) =
      (iwahori m v.valuationSubring).map
        (GeneralLinearGroup.map (algebraMap v.valuationSubring K)) :=
  (rfl)

/-- **Membership in the Iwahori subgroup over the ring of integers of a valuation.** An invertible
matrix lies in the Iwahori subgroup if and only if its entries have valuation at most `1`, and less
than `1` below the diagonal, and its determinant has valuation `1`. -/
theorem _root_.Valuation.mem_map_iwahori_integer_iff {g : GL m K} :
    g ∈ (iwahori m v.integer).map (GeneralLinearGroup.map (algebraMap v.integer K)) ↔
      (∀ i j, v (g i j) ≤ 1) ∧ (∀ ⦃i j⦄, j < i → v (g i j) < 1) ∧ v g.val.det = 1 := by
  have h := v.isEquiv_valuation_valuationSubring
  rw [v.map_iwahori_integer_eq, mem_map_iwahori_iff]
  simp only [← h.le_one_iff_le_one, ← h.lt_one_iff_lt_one, ← h.eq_one_iff_eq_one]

/-- A diagonal matrix lies in the Iwahori subgroup over the ring of integers of a valuation exactly
when its diagonal entries have valuation `1`. -/
theorem _root_.Valuation.diagGL_mem_map_iwahori_integer_iff {t : m → Kˣ} :
    GeneralLinearGroup.diagonal t ∈
        (iwahori m v.integer).map (GeneralLinearGroup.map (algebraMap v.integer K)) ↔
      ∀ i, v (t i : K) = 1 := by
  rw [v.map_iwahori_integer_eq, ← mul_one (GeneralLinearGroup.diagonal t), ← map_one permutationGL,
    diagGL_mul_permutationGL_mem_map_iwahori_iff]
  simp [v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one]

end Integer

section WithZeroInt

variable (v : Valuation K ℤᵐ⁰)

/-- **Membership in the Iwahori subgroup for a `ℤᵐ⁰`-valued valuation.** An invertible matrix lies
in the Iwahori subgroup if and only if its entries have valuation at most `1`, and at most
`exp (-1)` below the diagonal, and its determinant has valuation `1`. -/
theorem _root_.Valuation.mem_map_iwahori_iff_le_exp {g : GL m K} :
    g ∈ (iwahori m v.valuationSubring).map
      (GeneralLinearGroup.map (algebraMap v.valuationSubring K)) ↔
      (∀ i j, v (g i j) ≤ exp (if j < i then -1 else 0 : ℤ)) ∧ v g.val.det = 1 := by
  have h := v.isEquiv_valuation_valuationSubring
  simp only [mem_map_iwahori_iff, ← Valuation.isEquiv_iff_val_le_one.1 h,
    ← Valuation.isEquiv_iff_val_lt_one.1 h,
    ← h.eq_one_iff_eq_one, lt_one_iff_le_exp_neg_one, ← and_assoc]
  refine and_congr_left fun _ ↦ ⟨fun h i j ↦ ?_, fun h ↦ ⟨fun i j ↦ (h i j).trans ?_,
    fun i j hij ↦ by simpa [hij] using h i j⟩⟩
  · split_ifs with hij
    exacts [h.2 hij, by simpa using h.1 i j]
  · split_ifs <;> simp

/-- The transvection `x_{ij}(c)` lies in the Iwahori subgroup if and only if `v c ≤ exp (-1)` for a
position `(i, j)` below the diagonal, and `v c ≤ 1` for a position above the diagonal. -/
theorem _root_.Valuation.transvectionUnit_mem_map_iwahori_iff_le_exp {i j : m} (hij : i ≠ j)
    {c : K} :
    transvectionUnit hij c ∈ (iwahori m v.valuationSubring).map
      (GeneralLinearGroup.map (algebraMap v.valuationSubring K)) ↔
      v c ≤ exp (if j < i then -1 else 0 : ℤ) := by
  have h := v.isEquiv_valuation_valuationSubring
  rw [transvectionUnit_mem_map_iwahori_iff, ← Valuation.isEquiv_iff_val_le_one.1 h,
    ← Valuation.isEquiv_iff_val_lt_one.1 h, lt_one_iff_le_exp_neg_one]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simp [hlt, hlt.not_gt]
  · simp [hgt, hgt.not_gt]

end WithZeroInt

/-- For a uniformizer `ϖ : Kˣ` of a valuation subring `A` and any `a : Fin N`, the monomial matrix
`n = permutationGL (Equiv.addRight a)⁻¹ * GeneralLinearGroup.diagonal d`, where
`d i = if a ≤ i then ϖ⁻¹ else 1`, conjugates the pro-`p` Iwahori subgroup `I₁` into itself. -/
theorem _root_.ValuationSubring.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne
    {K : Type*} [Field K] (A : ValuationSubring K) {N : ℕ} [NeZero N] {ϖ : Kˣ}
    (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K))
    (a : Fin N) {k : GL (Fin N) K}
    (hk : k ∈ (iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K))) :
    (permutationGL (Equiv.addRight a)⁻¹ *
        GeneralLinearGroup.diagonal (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ * k *
      (permutationGL (Equiv.addRight a)⁻¹ *
        GeneralLinearGroup.diagonal (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1)) ∈
      (iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  let s : Fin N → Kˣ := fun i ↦ if a ≤ i then ϖ⁻¹ else 1
  let π : Equiv.Perm (Fin N) := Equiv.addRight a
  let n : GL (Fin N) K := permutationGL π⁻¹ * GeneralLinearGroup.diagonal s
  have hpos : 0 < A.valuation (ϖ : K) := pos_iff_ne_zero.mpr (by simp)
  have hsub (x : Fin N) : (x - a).val = if a ≤ x then x.val - a.val else N + x.val - a.val := by
    by_cases h : a ≤ x
    · simpa [h] using Fin.coe_sub_iff_le.mpr h
    · simpa [h] using Fin.coe_sub_iff_lt.mpr (not_le.mp h)
  obtain ⟨hk1, hklow, hkdiag⟩ := (mem_map_iwahoriOne_iff (A := A)).mp hk
  have hentry (i j : Fin N) :
      ((n⁻¹ * k * n : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j =
        ((s i)⁻¹ : Kˣ) * (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) * (s j : Kˣ) := by
    simpa [n, π, sub_eq_add_neg] using
      TauCeti.coe_permutationGL_mul_diagGL_inv_mul_mul_apply π⁻¹ s k i j
  have hsame {i j : Fin N} (h : a ≤ i ↔ a ≤ j) :
      ((n⁻¹ * k * n : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j =
        (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) := by
    have hs : s i = s j := by simp only [s, if_congr h rfl rfl]
    rw [hentry, hs]; simp [mul_comm]
  have hsub_lt {i j : Fin N} (h : (¬ a ≤ i ∧ a ≤ j) ∨ ((a ≤ i ↔ a ≤ j) ∧ j < i)) :
      j - a < i - a := by
    rw [Fin.lt_def, hsub, hsub]
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j <;> simp [hi, hj] at h ⊢ <;> omega
  have hhi_nhj {i j : Fin N} (hi : a ≤ i) (hj : ¬ a ≤ j) :
      A.valuation (((n⁻¹ * k * n : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j) < 1 := by
    rw [hentry]; simp only [s, hi, hj, ↓reduceIte, inv_inv, Units.val_one, mul_one, map_mul]
    exact (mul_le_of_le_one_right hpos.le (hk1 _ _)).trans_lt hϖ
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ by rw [hsame .rfl]; exact hkdiag _⟩
  · by_cases h : a ≤ i ↔ a ≤ j
    · rw [hsame h]; exact hk1 _ _
    · by_cases hi : a ≤ i
      · exact (hhi_nhj hi (fun hj ↦ h ⟨fun _ ↦ hj, fun _ ↦ hi⟩)).le
      · have hj : a ≤ j := by tauto
        rw [hentry]; simp only [s, hi, hj, ↓reduceIte, inv_one, Units.val_one, one_mul, map_mul,
          Units.val_inv_eq_inv_val, map_inv₀]
        rw [mul_inv_le_iff₀ hpos, one_mul]; exact hϖ_max _ (hklow (hsub_lt (.inl ⟨hi, hj⟩)))
  · by_cases h : a ≤ i ↔ a ≤ j
    · rw [hsame h]; exact hklow (hsub_lt (.inr ⟨h, hji⟩))
    · have hi : a ≤ i := by by_contra hi; exact hji.not_gt ((not_le.mp hi).trans_le (by tauto))
      exact hhi_nhj hi (fun hj ↦ h ⟨fun _ ↦ hj, fun _ ↦ hi⟩)

/-- Conjugating an upper-triangular `u : GL m K` whose diagonal entries are congruent to `1` modulo
the maximal ideal of a valuation subring `A` with `[MulArchimedean A.ValueGroupˣ]` by powers
`GeneralLinearGroup.diagonal (s ^ k)` of a strictly dominant diagonal matrix eventually lands in the
pro-`p` Iwahori
subgroup `I₁`. -/
theorem _root_.ValuationSubring.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne
    [MulArchimedean A.ValueGroupˣ] {s : m → Kˣ}
    (hs : StrictMono fun i ↦ A.valuation (s i : K)) {u : GL m K}
    (hu_tri : (u : Matrix m m K).IsUpperTriangular)
    (hu_diag : ∀ i, A.valuation (u i i - 1) < 1) :
    ∀ᶠ k : ℕ in Filter.atTop,
      GeneralLinearGroup.diagonal (s ^ k) * u * (GeneralLinearGroup.diagonal (s ^ k))⁻¹ ∈
        (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  filter_upwards [A.valuation.eventually_map_mul_pow_le_one hs fun i j ↦ u i j] with k hk
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · rw [diagGL_mul_mul_inv_apply]
      simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val, inv_pow, Units.val_inv_eq_inv_val] using
        hk hij
    · rw [diagGL_mul_mul_inv_apply_self]
      simpa only [add_sub_cancel] using (A.valuation.map_one_add_of_lt (hu_diag i)).le
    · rw [diagGL_mul_mul_inv_apply, hu_tri hji, mul_zero, zero_mul, map_zero]
      exact zero_le_one
  · rw [diagGL_mul_mul_inv_apply, hu_tri hji, mul_zero, zero_mul, map_zero]
    exact zero_lt_one
  · rw [diagGL_mul_mul_inv_apply_self]
    exact hu_diag i


/-- A unit diagonal matrix `GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)`
with
`A.valuation u = 1` normalises the pro-`p` Iwahori subgroup `I₁`. -/
theorem diagGL_mulSingle_neg_inv_mul_mulSingle_mem_normalizer_map_iwahoriOne
    {A : ValuationSubring K} {a b : m} {u : Kˣ} (hu : A.valuation (u : K) = 1) :
    GeneralLinearGroup.diagonal (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) ∈
      Subgroup.normalizer (((iwahoriOne m A).map
        (GeneralLinearGroup.map (algebraMap A K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  rw [diagGL_mem_normalizer_map_iwahoriOne_iff]
  intro p q
  rw [A.valuation_mulSingle_neg_inv_mul_mulSingle_eq_one a b hu p,
    A.valuation_mulSingle_neg_inv_mul_mulSingle_eq_one a b hu q]

/-- Every integral unit diagonal matrix `A.unitDiag d` normalises the pro-`p` Iwahori subgroup
`I₁ ⊆ GL_m(K)`. -/
theorem _root_.ValuationSubring.unitDiag_mem_normalizer_map_iwahoriOne (d : m → Aˣ) :
    (A.unitDiag d : GL m K) ∈ Subgroup.normalizer
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) : Set (GL m K)) := by
  rw [ValuationSubring.unitDiag_coe, diagGL_mem_normalizer_map_iwahoriOne_iff]
  intro i j
  simp

/-- Every element `g` of the Iwahori subgroup of `GL_m(K)` is the product of the integral unit
diagonal matrix `A.unitDiag d` with the same diagonal as `g` and an element of the pro-`p` Iwahori
subgroup `I₁`. -/
theorem exists_eq_unitDiag_mul_of_mem_map_iwahori {A : ValuationSubring K} {g : GL m K}
    (hg : g ∈ (iwahori m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    ∃ d : m → Aˣ, (∀ i, ((d i : A) : K) = (g : Matrix m m K) i i) ∧
      ∃ u ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)),
        g = (A.unitDiag d : GL m K) * u := by
  obtain ⟨g, hg, rfl⟩ := hg
  have hunit := isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge hg
  refine ⟨fun i ↦ (hunit i).unit, fun i ↦ by simp [GeneralLinearGroup.map_apply], _,
    ⟨(GeneralLinearGroup.diagonal fun i ↦ (hunit i).unit)⁻¹ * g,
      (inv_diagGL_mul_mem_upperUnitriangularCongruenceSubgroup_iff hg).2 fun i ↦ by simp, rfl⟩, ?_⟩
  rw [ValuationSubring.unitDiag_coe, ← map_diagGL (algebraMap A K), ← map_mul, mul_inv_cancel_left]

/-- Iwahori factorization of an element `c ∈ I₁` into upper-unitriangular, diagonal, and
lower-unitriangular factors all lying in `I₁`. -/
theorem exists_iwahoriOne_factor_upper_diag_lower {A : ValuationSubring K} {c : GL m K}
    (hc : c ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    ∃ (u : GL m K) (δ : m → Kˣ) (l₀ : GL m K),
      u ∈ upperUnitriangularGroup m K ∧
      u ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ∧
      GeneralLinearGroup.diagonal δ ∈ (iwahoriOne m A).map
          (GeneralLinearGroup.map (algebraMap A K)) ∧
      l₀ ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ∧
      (l₀ : Matrix m m K).IsLowerTriangular ∧ (∀ i, l₀ i i = 1) ∧
      c = u * GeneralLinearGroup.diagonal δ * l₀ := by
  let I₁ := (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))
  obtain ⟨u, hu_ut, hu_mem, hlow⟩ :=
    A.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul hc
  let l : GL m K := u⁻¹ * c
  have hl_mem : l ∈ I₁ := mul_mem (inv_mem hu_mem) hc
  have hdiag_ne (i : m) : (l : Matrix m m K) i i ≠ 0 := fun h0 ↦ by
    have := valuation_diag_eq_one_of_mem_map_iwahoriOne hl_mem i
    simp [h0] at this
  let δ : m → Kˣ := fun i ↦ Units.mk0 ((l : Matrix m m K) i i) (hdiag_ne i)
  have hδ_mem : GeneralLinearGroup.diagonal δ ∈ I₁ := by
    rw [diagGL_mem_map_iwahoriOne_iff]
    exact fun i ↦ ((mem_map_iwahoriOne_iff A).mp hl_mem).2.2 i
  let l₀ : GL m K := (GeneralLinearGroup.diagonal δ)⁻¹ * l
  refine ⟨u, δ, l₀, hu_ut, hu_mem, hδ_mem, mul_mem (inv_mem hδ_mem) hl_mem, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [l₀, Units.val_mul, Matrix.mul_apply, ← map_inv,
        GeneralLinearGroup.coe_diagonal_apply_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hl0 : (l : Matrix m m K) i j = 0 := hlow hij
    rw [hl0, mul_zero]
  · intro i
    simp only [l₀, δ, Units.val_mul, Matrix.mul_apply, ← map_inv,
        GeneralLinearGroup.coe_diagonal_apply_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.inv_apply, Units.val_inv_eq_inv_val]
    exact inv_mul_cancel₀ (hdiag_ne i)
  · simp [l₀, l, mul_assoc]

end TauCeti
