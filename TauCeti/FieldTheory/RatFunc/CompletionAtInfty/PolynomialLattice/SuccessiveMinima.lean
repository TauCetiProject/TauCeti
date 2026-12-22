/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.CompletionAtInfty.PolynomialLattice.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Successive minima, strict-ball point counts, and adjoint minima for polynomial lattices

Over a field `k`, let `A = k[T]` and `K_∞ = RatFunc.CompletionAtInfty k`. Building on the vector
norms and orthogonal factorization `M = U · diag(T^e) · γ` from
`TauCeti.FieldTheory.RatFunc.CompletionAtInfty.PolynomialLattice.Basic`, this file establishes:

* **Successive minima and orthogonal bases.** The `i`-th successive minimum
  `TauCeti.successiveMinimum Λ_M i` equals `exp (e i)`, satisfies `∏_i R̂_i = |det M|`
  (`TauCeti.prod_successiveMinimum_eq_valuation_det`), and is attained by an orthogonal `k[T]`-basis
  of `Λ_M` (`TauCeti.exists_orthogonal_basis`).
* **Finiteness and exact strict-ball point counts.** Over a finite field `𝔽_q`, every ball meets
  a polynomial lattice `Λ_M` in a finite set (`TauCeti.finite_coefficientLattice_inftyVecVal_lt`),
  and for every integer `s`,
  `#{v ∈ Λ_M : |v| < exp (-s)} = ∏ i, q ^ (-s - log R̂_i).toNat`
  (`TauCeti.card_coefficientLattice_inftyVecVal_lt_exp_neg`).
* **Adjoint minima reciprocity.** The successive minima of the dual lattice `Λ_M* = M⁻ᵀ · A^N`
  satisfy `R̂_i(Λ_M*) = R̂_{N - 1 - i}(Λ_M)⁻¹`
  (`TauCeti.successiveMinimum_adjointCoefficientLattice`).

## Main definitions

* `TauCeti.HasLinearIndependentInBall`: existence of `m` linearly independent lattice vectors in
  the closed ball of radius `r`.
* `TauCeti.successiveMinimum`: the `i`-th successive minimum `R̂_i` of a polynomial lattice.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. (2) 191
  (2020), 893–948, §6, Lemma 6.4 and its proof (pp. 937–938), and Lemma 3.3.5 of Lee's thesis
  cited therein.
-/

public section

open Matrix Matrix.GeneralLinearGroup RatFunc.CompletionAtInfty
open scoped Polynomial WithZero

namespace TauCeti

section SuccessiveMinima

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {N : ℕ}

/-- There exist `m` vectors in `Λ` that are linearly independent over `RatFunc.CompletionAtInfty k`
and lie in the closed ball `{v | inftyVecVal v ≤ r}`. -/
def HasLinearIndependentInBall (Λ : Submodule k[X] (Fin N → RatFunc.CompletionAtInfty k))
    (m : ℕ) (r : ℤᵐ⁰) : Prop :=
  ∃ u : Fin m → (Fin N → RatFunc.CompletionAtInfty k),
    LinearIndependent (RatFunc.CompletionAtInfty k) u ∧
      ∀ j, u j ∈ Λ ∧ inftyVecVal (u j) ≤ r

/-- The `i`-th successive minimum `R̂_i` of a polynomial lattice `Λ ⊂ k((T⁻¹))^N`: the least
radius `r ∈ exp ℤ` such that `{v ∈ Λ | inftyVecVal v ≤ r}` contains `i + 1` vectors linearly
independent over `k((T⁻¹))`, or the junk value `0` when no such least radius exists (for instance
when the rank of `Λ` is strictly less than `i + 1`). For `Λ = coefficientLattice M` with
`M : GL (Fin N) (RatFunc.CompletionAtInfty k)`, the least radius always exists and is attained
(`TauCeti.isLeast_hasLinearIndependentInBall_successiveMinimum`). -/
noncomputable def successiveMinimum (Λ : Submodule k[X] (Fin N → RatFunc.CompletionAtInfty k))
    (i : Fin N) : ℤᵐ⁰ := by
  classical
  exact if h : ∃ d : ℤ,
      IsLeast {r | HasLinearIndependentInBall Λ (i.val + 1) r} (WithZero.exp d) then
    WithZero.exp h.choose
  else 0

theorem inftyVecVal_map_mulVec_of_factorization
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} (c : Fin N → k[X]) :
    inftyVecVal (((GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) :
          GL (Fin N) (RatFunc.CompletionAtInfty k)) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ (algebraMap k[X] _ ∘ c)) =
      Finset.univ.sup fun j =>
        WithZero.exp (e j) * Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (c j)) := by
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, inftyVecVal,
    Valuation.supVec_map_valuationSubring_mulVec]
  change inftyVecVal _ = _
  rw [inftyVecVal_diagGL_unitX_zpow_mulVec]
  simp only [Function.comp_apply]

private theorem finrank_span_cols_lt_le
    (D : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    let cols : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
      fun j r' => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j
    Module.finrank (RatFunc.CompletionAtInfty k)
        (Submodule.span (RatFunc.CompletionAtInfty k) (cols '' {j : Fin N | j.val < i.val})) ≤
      i.val := by
  classical
  intro cols
  let S := cols '' {j : Fin N | j.val < i.val}
  refine (finrank_span_le_card S).trans ?_
  have hcard_S : S.toFinset.card ≤ (Finset.univ.filter (fun j : Fin N => j.val < i.val)).card := by
    simpa [S, Set.toFinset_image] using Finset.card_image_le
  have hbij : Finset.univ.filter (fun j : Fin N => j.val < i.val) =
      Finset.univ.image (fun t : Fin i.val => (⟨t.val, by omega⟩ : Fin N)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.isLt⟩
  have hfilt : (Finset.univ.filter (fun j : Fin N => j.val < i.val)).card = i.val := by
    rw [hbij]
    exact (Finset.card_image_of_injective Finset.univ
      fun a b h => Fin.ext (Fin.mk.inj h)).trans (Finset.card_fin i.val)
  exact hcard_S.trans hfilt.le

private theorem mem_span_cols_lt_of_val_le
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} (he : Monotone e) {i : Fin N} {r : ℤᵐ⁰} (hlt : r < WithZero.exp (e i))
    {v : Fin N → RatFunc.CompletionAtInfty k}
    (hv_mem : v ∈ (coefficientLattice (R := k[X])
      (GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j)) :
      Submodule k[X] _))
    (hv_val : inftyVecVal v ≤ r) :
    v ∈ Submodule.span (RatFunc.CompletionAtInfty k)
      ((fun j r' => ((GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) : GL (Fin N) _) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j) ''
        {j : Fin N | j.val < i.val}) := by
  let D := GeneralLinearGroup.map (algebraMap _ _) U *
    GeneralLinearGroup.diagonal (fun j => unitX k ^ e j)
  let cols : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
    fun j r' => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j
  obtain ⟨c, hc⟩ := (mem_coefficientLattice_iff D).mp hv_mem
  have hcz (j : Fin N) (hj : i.val ≤ j.val) : c j = 0 := by
    by_contra hc0
    have h1 : WithZero.exp (e i) ≤ WithZero.exp (e j) :=
      WithZero.exp_le_exp.mpr (he (Fin.mk_le_mk.mpr hj))
    have h2 : WithZero.exp (e j) ≤ inftyVecVal v := by
      rw [← hc, inftyVecVal_map_mulVec_of_factorization]
      have hval : 1 ≤ Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (c j)) :=
        not_lt.mp fun hlt1 => hc0 (valuation_algebraMap_polynomial_lt_one_iff.mp hlt1)
      have hmul : WithZero.exp (e j) * 1 ≤
          WithZero.exp (e j) * Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (c j)) :=
        mul_le_mul_of_nonneg_left hval zero_le
      exact le_trans (by simpa using hmul) (Finset.le_sup (Finset.mem_univ j))
    exact hlt.not_ge (h1.trans (h2.trans hv_val))
  have hv_eq : v = ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < i.val),
      algebraMap k[X] (RatFunc.CompletionAtInfty k) (c j) • cols j := by
    rw [← hc]; ext r'
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, cols]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j.val < i.val)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬j.val < i.val),
        (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j *
          algebraMap k[X] _ (c j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hcz j (by simp only [Finset.mem_filter, not_lt] at hj; exact hj.2), map_zero, mul_zero]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hv_eq]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simpa using hj, rfl⟩)

private theorem coefficientLattice_eq_of_factorization
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]}
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ) :
    (coefficientLattice (R := k[X]) M : Submodule k[X] _) =
      coefficientLattice (R := k[X])
        (GeneralLinearGroup.map (algebraMap _ _) U *
          GeneralLinearGroup.diagonal (fun j => unitX k ^ e j)) := by
  rw [hM]
  exact coefficientLattice_mul _ γ

private theorem exp_le_of_hasLinearIndependentInBall
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ)
    {i : Fin N} {r : ℤᵐ⁰}
    (h : HasLinearIndependentInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r) :
    WithZero.exp (e i) ≤ r := by
  let D := GeneralLinearGroup.map (algebraMap _ _) U *
    GeneralLinearGroup.diagonal (fun j => unitX k ^ e j)
  have hΛ : (coefficientLattice (R := k[X]) M : Submodule k[X] _) =
      coefficientLattice (R := k[X]) D :=
    coefficientLattice_eq_of_factorization hM
  rcases h with ⟨u, hli, hu⟩
  by_contra hlt
  rw [not_le] at hlt
  let cols : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
    fun j r' => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' j
  have hsub (t : Fin (i.val + 1)) :
      u t ∈ Submodule.span (RatFunc.CompletionAtInfty k) (cols '' {j : Fin N | j.val < i.val}) :=
    mem_span_cols_lt_of_val_le he hlt (hΛ ▸ (hu t).1) (hu t).2
  have hcard : i.val + 1 = Module.finrank (RatFunc.CompletionAtInfty k)
      (Submodule.span (RatFunc.CompletionAtInfty k) (Set.range u)) :=
    (Fintype.card_fin _).symm.trans (finrank_span_eq_card hli).symm
  have hle_fin : Module.finrank (RatFunc.CompletionAtInfty k)
      (Submodule.span (RatFunc.CompletionAtInfty k) (Set.range u)) ≤
      Module.finrank (RatFunc.CompletionAtInfty k)
        (Submodule.span (RatFunc.CompletionAtInfty k)
          (cols '' {j : Fin N | j.val < i.val})) :=
    Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub))
  have hle_i := hcard.le.trans (hle_fin.trans (finrank_span_cols_lt_le D i))
  omega

private theorem hasLinearIndependentInBall_of_exp_le
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ)
    {i : Fin N} {r : ℤᵐ⁰} (hr : WithZero.exp (e i) ≤ r) :
    HasLinearIndependentInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r := by
  let D := GeneralLinearGroup.map (algebraMap _ _) U *
    GeneralLinearGroup.diagonal (fun j => unitX k ^ e j)
  have hΛ : (coefficientLattice (R := k[X]) M : Submodule k[X] _) =
      coefficientLattice (R := k[X]) D :=
    coefficientLattice_eq_of_factorization hM
  let incl (t : Fin (i.val + 1)) : Fin N := ⟨t.val, by omega⟩
  have hincl : Function.Injective incl := fun _ _ h =>
    Fin.ext (by simpa [incl] using congrArg Fin.val h)
  let u : Fin (i.val + 1) → (Fin N → RatFunc.CompletionAtInfty k) :=
    fun t r' => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) r' (incl t)
  refine ⟨u, (Matrix.linearIndependent_col_iff_isUnit.mpr D.isUnit).comp incl hincl,
    fun t => ⟨?_, ?_⟩⟩
  · rw [hΛ, mem_coefficientLattice_iff]
    exact ⟨Pi.single (incl t) 1, Matrix.mulVec_comp_single_one _ _ _⟩
  · have hcol : u t = (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ Pi.single (incl t) (1 : k[X])) :=
      (Matrix.mulVec_comp_single_one _ _ _).symm
    rw [hcol, inftyVecVal_map_mulVec_of_factorization]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = incl t
    · subst hj; simp only [Pi.single_eq_same, map_one, mul_one]
      exact (WithZero.exp_le_exp.mpr (he (Fin.mk_le_mk.mpr (by omega)))).trans hr
    · simp [Pi.single_eq_of_ne hj]

theorem hasLinearIndependentInBall_iff_exp_le
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (i : Fin N) (r : ℤᵐ⁰) :
    HasLinearIndependentInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r ↔
      WithZero.exp (e i) ≤ r :=
  ⟨exp_le_of_hasLinearIndependentInBall he hM, hasLinearIndependentInBall_of_exp_le he hM⟩

theorem isLeast_hasLinearIndependentInBall_of_factorization
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (i : Fin N) :
    IsLeast {r | HasLinearIndependentInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r}
      (WithZero.exp (e i)) := by
  refine ⟨(hasLinearIndependentInBall_iff_exp_le he hM i _).mpr le_rfl, fun r hr => ?_⟩
  exact (hasLinearIndependentInBall_iff_exp_le he hM i r).mp hr

/-- In any monotone orthogonal factorization `M = U · diag(T^e) · γ`, the `i`-th successive
minimum of `Λ_M` is `exp (e i)`. -/
theorem successiveMinimum_eq_exp_of_factorization
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]} (he : Monotone e)
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X]) M) i = WithZero.exp (e i) := by
  classical
  have hleast := isLeast_hasLinearIndependentInBall_of_factorization he hM i
  have hex : ∃ d : ℤ,
      IsLeast {r | HasLinearIndependentInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r}
        (WithZero.exp d) := ⟨e i, hleast⟩
  simp only [successiveMinimum, hex, ↓reduceDIte]
  exact hex.choose_spec.unique hleast

theorem isLeast_hasLinearIndependentInBall_successiveMinimum
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    IsLeast {r | HasLinearIndependentInBall (coefficientLattice (R := k[X]) M) (i.val + 1) r}
      (successiveMinimum (coefficientLattice (R := k[X]) M) i) := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  rw [successiveMinimum_eq_exp_of_factorization he hM i]
  exact isLeast_hasLinearIndependentInBall_of_factorization he hM i

theorem successiveMinimum_ne_zero (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X]) M) i ≠ 0 := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  rw [successiveMinimum_eq_exp_of_factorization he hM i]
  simp

theorem exists_successiveMinimum_eq_exp (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∃ e : Fin N → ℤ, Monotone e ∧
      ∀ i, successiveMinimum (coefficientLattice (R := k[X]) M) i = WithZero.exp (e i) := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  exact ⟨e, he, fun i => successiveMinimum_eq_exp_of_factorization he hM i⟩

theorem successiveMinimum_mono (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    Monotone (successiveMinimum (coefficientLattice (R := k[X]) M)) := by
  obtain ⟨e, he, h⟩ := exists_successiveMinimum_eq_exp M
  intro i j hij
  rw [h i, h j, WithZero.exp_le_exp]
  exact he hij

/-- **Determinant product identity.** The product of the successive minima of `Λ_M` equals
`|det M|`. -/
theorem prod_successiveMinimum_eq_valuation_det (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∏ i : Fin N, successiveMinimum (coefficientLattice (R := k[X]) M) i =
      Valued.v (M : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  have hdetU : Valued.v (GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U :
      Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det = 1 :=
    (Valuation.isEquiv_valuation_valuationSubring
      (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰)).eq_one_iff_eq_one.mpr
      (ValuationSubring.valuation_det_map_eq_one _ U)
  have hdet_diag : Valued.v (GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) :
      Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)).det =
      ∏ j : Fin N, WithZero.exp (e j) := by
    simp [GeneralLinearGroup.coe_diagonal_apply, val_unitX]
  simp_rw [successiveMinimum_eq_exp_of_factorization he hM]
  conv_rhs =>
    rw [hM, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
      hdetU, one_mul, valuation_det_map_polynomial_eq_one, mul_one, hdet_diag]

/-- Left multiplication by `GL_N(𝒪_∞)` preserves the successive minima of `Λ_M`. -/
theorem successiveMinimum_map_valuationSubring_mul
    (U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring)
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X])
        (GeneralLinearGroup.map (algebraMap _ _) U * M)) i =
      successiveMinimum (coefficientLattice (R := k[X]) M) i := by
  obtain ⟨V, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  have hUM : GeneralLinearGroup.map (algebraMap _ _) U * M =
      GeneralLinearGroup.map (algebraMap _ _) (U * V) *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ := by
    rw [map_mul, hM]
    simp [mul_assoc]
  rw [successiveMinimum_eq_exp_of_factorization he hUM i,
    successiveMinimum_eq_exp_of_factorization he hM i]

/-- Scaling `M` by `T^j` multiplies every successive minimum by `exp j`. -/
theorem successiveMinimum_scalar_unitX_zpow_mul (j : ℤ)
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X])
        (GeneralLinearGroup.scalar (Fin N) (unitX k ^ j) * M)) i =
      WithZero.exp j * successiveMinimum (coefficientLattice (R := k[X]) M) i := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  have hscal : GeneralLinearGroup.scalar (Fin N) (unitX k ^ j) * M =
      GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun r => unitX k ^ (j + e r)) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ := by
    rw [hM, ← mul_assoc, ← mul_assoc,
      GeneralLinearGroup.scalar_commute _ (GeneralLinearGroup.map _ U)]
    congr 1
    rw [mul_assoc (GeneralLinearGroup.map _ U)]
    congr 1
    apply Units.ext
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply,
      GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.coe_diagonal_apply]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [_root_.zpow_add]
    · simp [hab]
  have he' : Monotone (fun r => j + e r) := fun a b hab => add_le_add_right (he hab) j
  rw [successiveMinimum_eq_exp_of_factorization he' hscal i,
    successiveMinimum_eq_exp_of_factorization he hM i, WithZero.exp_add]

private theorem span_cols_eq_coefficientLattice
    (D : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    Submodule.span k[X]
        (Set.range fun j : Fin N => fun i =>
          (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j) =
      coefficientLattice (R := k[X]) D := by
  let v : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
    fun j i => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact SetLike.mem_coe.mpr
      ((mem_coefficientLattice_iff D).mpr ⟨Pi.single j 1, Matrix.mulVec_comp_single_one _ _ _⟩)
  · intro w hw
    obtain ⟨c, rfl⟩ := (mem_coefficientLattice_iff D).mp hw
    have hsum : (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ c) = ∑ j : Fin N, c j • v j := by
      ext i
      simp [v, Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Existence of an orthogonal `k[T]`-basis.** Every polynomial lattice `Λ_M` admits a
`k[T]`-basis `v₀, …, v_{N-1}` that is orthogonal (`|∑ c_j v_j| = max_j |c_j| |v_j|`) and
attains the successive minima (`|v_j| = R̂_j`). -/
theorem exists_orthogonal_basis (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) :
    ∃ v : Fin N → (Fin N → RatFunc.CompletionAtInfty k),
      LinearIndependent k[X] v ∧
      Submodule.span k[X] (Set.range v) = coefficientLattice (R := k[X]) M ∧
      (∀ c : Fin N → RatFunc.CompletionAtInfty k,
        inftyVecVal (∑ j : Fin N, c j • v j) =
          Finset.univ.sup fun j => Valued.v (c j) * inftyVecVal (v j)) ∧
      (∀ j : Fin N, inftyVecVal (v j) =
        successiveMinimum (coefficientLattice (R := k[X]) M) j) := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  let D := GeneralLinearGroup.map (algebraMap _ _) U *
    GeneralLinearGroup.diagonal (fun j => unitX k ^ e j)
  let v : Fin N → (Fin N → RatFunc.CompletionAtInfty k) :=
    fun j i => (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) i j
  have hv_norm (j : Fin N) : inftyVecVal (v j) = WithZero.exp (e j) := by
    have hcol : v j = (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
        (algebraMap k[X] _ ∘ Pi.single j (1 : k[X])) :=
      (Matrix.mulVec_comp_single_one _ _ _).symm
    rw [hcol, inftyVecVal_map_mulVec_of_factorization]
    refine le_antisymm (Finset.sup_le fun r _ => ?_) ?_
    · by_cases hr : r = j
      · subst hr; simp
      · simp [Pi.single_eq_of_ne hr]
    · exact le_trans (by simp) (Finset.le_sup
        (f := fun r => WithZero.exp (e r) *
          Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k)
            ((Pi.single j (1 : k[X]) : Fin N → k[X]) r)))
        (Finset.mem_univ j))
  have hli_A : LinearIndependent k[X] v := by
    rw [Fintype.linearIndependent_iff]
    intro p hp j
    have hpK : ∑ r : Fin N, algebraMap k[X] (RatFunc.CompletionAtInfty k) (p r) • v r = 0 := by
      ext i
      have := congrFun hp i
      simpa [Algebra.smul_def] using this
    exact algebraMap_polynomial_injective
      (by simpa using (Fintype.linearIndependent_iff.mp
        (Matrix.linearIndependent_col_iff_isUnit.mpr D.isUnit)) _ hpK j)
  refine ⟨v, hli_A, ?_, fun c => ?_, fun j => ?_⟩
  · rw [span_cols_eq_coefficientLattice D, ← coefficientLattice_eq_of_factorization hM]
  · have hsum : ∑ j : Fin N, c j • v j =
        (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ c := by
      ext i; simp [v, Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum, Units.val_mul, ← Matrix.mulVec_mulVec, inftyVecVal,
      Valuation.supVec_map_valuationSubring_mulVec]
    change inftyVecVal _ = _
    rw [inftyVecVal_diagGL_unitX_zpow_mulVec]
    exact Finset.sup_congr rfl fun j _ => by rw [hv_norm j, mul_comm]
  · rw [hv_norm j, successiveMinimum_eq_exp_of_factorization he hM j]

end SuccessiveMinima

section BallCounts

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {N : ℕ}

private noncomputable def polyBallEquivFin (m : ℕ) :
    {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp (m : ℤ)} ≃
      (Fin m → k) :=
  (Equiv.subtypeEquivRight fun p => by
    rw [valuation_algebraMap_polynomial_lt_exp_iff, ← Polynomial.mem_degreeLT]).trans
    (Polynomial.degreeLTEquiv k m).toEquiv

private theorem card_polynomial_valuation_lt_exp (m : ℤ) :
    Nat.card {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp m} =
      Nat.card k ^ m.toNat := by
  classical
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Int.toNat_natCast, Nat.card_congr (polyBallEquivFin n), Nat.card_fun, Nat.card_fin]
  · rw [Int.toNat_of_nonpos (le_of_not_ge hm), pow_zero]
    have huniv : Subsingleton {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp m} :=
      ⟨fun a b => Subtype.ext <|
        (eq_zero_of_valuation_algebraMap_polynomial_lt_exp (le_of_not_ge hm) a.property).trans
          (eq_zero_of_valuation_algebraMap_polynomial_lt_exp (le_of_not_ge hm) b.property).symm⟩
    exact @Nat.card_unique _ ⟨⟨(0 : k[X]), by simp [WithZero.exp_pos]⟩⟩ huniv

private theorem finite_polynomial_valuation_lt_exp [Finite k] (m : ℤ) :
    Finite {p : k[X] //
      Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp m} := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_polynomial_valuation_lt_exp]
  exact pow_ne_zero _ Nat.card_pos.ne'

private theorem factorization_mulVec_ball_iff
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} (c : Fin N → k[X]) (s : ℤ) :
    inftyVecVal (((GeneralLinearGroup.map (algebraMap _ (RatFunc.CompletionAtInfty k)) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) :
          GL (Fin N) (RatFunc.CompletionAtInfty k)) :
        Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ (algebraMap k[X] _ ∘ c)) <
      WithZero.exp (-s) ↔
      ∀ i, Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) (c i)) <
        WithZero.exp (-s - e i) := by
  rw [inftyVecVal_map_mulVec_of_factorization, Finset.sup_lt_iff (α := ℤᵐ⁰) WithZero.exp_pos]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · rw [WithZero.exp_sub]
    exact (lt_div_iff₀' (WithZero.exp_pos (a := e i))).mpr (h i (Finset.mem_univ i))
  · have hi := h i
    rwa [WithZero.exp_sub, lt_div_iff₀' (WithZero.exp_pos (a := e i))] at hi

private noncomputable def latticeBallEquivProd
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]}
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (s : ℤ) :
    (∀ i : Fin N, {p : k[X] //
        Valued.v (algebraMap k[X] (RatFunc.CompletionAtInfty k) p) < WithZero.exp (-s - e i)}) ≃
      {v : Fin N → RatFunc.CompletionAtInfty k //
        v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧
        inftyVecVal v < WithZero.exp (-s)} :=
  let D : GL (Fin N) (RatFunc.CompletionAtInfty k) :=
    GeneralLinearGroup.map (algebraMap _ _) U *
      GeneralLinearGroup.diagonal (fun j => unitX k ^ e j)
  have hΛ : (coefficientLattice (R := k[X]) M : Submodule k[X] _) =
      coefficientLattice (R := k[X]) D :=
    coefficientLattice_eq_of_factorization hM
  have hmem (v : Fin N → RatFunc.CompletionAtInfty k) :
      v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ↔
        ∃ c : Fin N → k[X],
          (D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
            (algebraMap k[X] _ ∘ c) = v := by
    rw [hΛ, mem_coefficientLattice_iff]
  { toFun := fun c =>
      ⟨(D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
          (algebraMap k[X] _ ∘ fun i => (c i).val),
        ⟨(hmem _).mpr ⟨fun i => (c i).val, rfl⟩,
          (factorization_mulVec_ball_iff (fun i => (c i).val) s).mpr fun i => (c i).property⟩⟩
    invFun := fun v => fun i =>
      ⟨((hmem v.val).mp v.property.1).choose i, by
        have hv_lt : inftyVecVal
            ((D : Matrix (Fin N) (Fin N) (RatFunc.CompletionAtInfty k)) *ᵥ
              (algebraMap k[X] _ ∘ ((hmem v.val).mp v.property.1).choose)) <
            WithZero.exp (-s) := by
          rw [((hmem v.val).mp v.property.1).choose_spec]
          exact v.property.2
        exact (factorization_mulVec_ball_iff _ s).mp hv_lt i⟩
    left_inv := fun c => funext fun i => Subtype.ext <| by
      have hmem_c := (hmem _).mpr ⟨fun j => (c j).val, rfl⟩
      exact congrFun
        (D.mulVec_algebraMap_injective algebraMap_polynomial_injective
          ((hmem _).mp hmem_c).choose_spec) i
    right_inv := fun v => Subtype.ext
      ((hmem v.val).mp v.property.1).choose_spec }

/-- Over a finite field, every open ball `{v | inftyVecVal v < r}` meets `Λ_M` in a finite
set. -/
theorem finite_coefficientLattice_inftyVecVal_lt [Finite k]
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (r : ℤᵐ⁰) :
    Set.Finite {v : Fin N → RatFunc.CompletionAtInfty k |
      v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧ inftyVecVal v < r} := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr_eq : r = WithZero.exp (-(-WithZero.log r)) := by
      rw [neg_neg, WithZero.exp_log hr]
    rw [hr_eq]
    obtain ⟨U, e, γ, _, hM⟩ := exists_orthogonal_factorization M
    exact Set.finite_coe_iff.mp (@Finite.of_equiv _ _
      (@Pi.finite _ _ _ (fun i => finite_polynomial_valuation_lt_exp (-(-WithZero.log r) - e i)))
      (latticeBallEquivProd hM (-WithZero.log r)))

/-- **Strict-ball point count from a factorization.** For any factorization
`M = U · diag(T^e) · γ` and integer `s`,
`Nat.card {v ∈ Λ_M | |v| < exp (-s)} = ∏ i, Nat.card k ^ (-s - e i).toNat`. -/
theorem card_coefficientLattice_inftyVecVal_lt_exp_neg_of_factorization
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]}
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ)
    (s : ℤ) :
    Nat.card {v : Fin N → RatFunc.CompletionAtInfty k //
        v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧
        inftyVecVal v < WithZero.exp (-s)} =
      ∏ i : Fin N, Nat.card k ^ (-s - e i).toNat := by
  rw [Nat.card_congr (latticeBallEquivProd hM s).symm, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_polynomial_valuation_lt_exp (-s - e i)

/-- **Strict-ball point count (Lee's thesis, Lemma 3.3.5; Browning–Sawin, Lemma 6.4).**
For every integer `s`,
`Nat.card {v ∈ Λ_M | |v| < exp (-s)} = ∏ i, Nat.card k ^ (-s - log R̂_i(Λ_M)).toNat`. -/
theorem card_coefficientLattice_inftyVecVal_lt_exp_neg
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (s : ℤ) :
    Nat.card {v : Fin N → RatFunc.CompletionAtInfty k //
        v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧
        inftyVecVal v < WithZero.exp (-s)} =
      ∏ i : Fin N, Nat.card k ^
        (-s - WithZero.log (successiveMinimum (coefficientLattice (R := k[X]) M) i)).toNat := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  rw [card_coefficientLattice_inftyVecVal_lt_exp_neg_of_factorization hM s]
  exact Finset.prod_congr rfl fun i _ => by
    rw [successiveMinimum_eq_exp_of_factorization he hM i, WithZero.log_exp]

end BallCounts

section AdjointMinima

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)] {N : ℕ}

private theorem inverseTranspose_factorization
    {M : GL (Fin N) (RatFunc.CompletionAtInfty k)}
    {U : GL (Fin N) (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring}
    {e : Fin N → ℤ} {γ : GL (Fin N) k[X]}
    (hM : M = GeneralLinearGroup.map (algebraMap _ _) U *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
        GeneralLinearGroup.map (algebraMap k[X] _) γ) :
    M.inverseTranspose =
      GeneralLinearGroup.map (algebraMap _ _) (U.inverseTranspose * permutationGL Fin.revPerm) *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ (-e (Fin.rev j))) *
        GeneralLinearGroup.map (algebraMap k[X] _)
          ((permutationGL Fin.revPerm)⁻¹ * γ.inverseTranspose) := by
  have hconj : GeneralLinearGroup.diagonal (fun j => (unitX k ^ e j)⁻¹) =
      permutationGL Fin.revPerm *
        GeneralLinearGroup.diagonal (fun j => unitX k ^ (-e (Fin.rev j))) *
        (permutationGL Fin.revPerm)⁻¹ := by
    rw [permutationGL_mul_diagGL_mul_inv]
    congr 1
    funext j
    simp [Fin.revPerm_symm, Fin.revPerm_apply, _root_.zpow_neg]
  calc M.inverseTranspose
      = GeneralLinearGroup.map (algebraMap _ _) U.inverseTranspose *
          GeneralLinearGroup.diagonal (fun j => (unitX k ^ e j)⁻¹) *
          GeneralLinearGroup.map (algebraMap k[X] _) γ.inverseTranspose := by
        rw [hM, map_mul, map_mul, inverseTranspose_diagGL]
        exact congrArg₂ (· * ·)
          (congrArg₂ (· * ·) (Matrix.GeneralLinearGroup.map_inverseTranspose _ U).symm rfl)
          (Matrix.GeneralLinearGroup.map_inverseTranspose _ γ).symm
    _ = GeneralLinearGroup.map (algebraMap _ _) U.inverseTranspose *
          (permutationGL Fin.revPerm *
            GeneralLinearGroup.diagonal (fun j => unitX k ^ (-e (Fin.rev j))) *
            (permutationGL Fin.revPerm)⁻¹) *
          GeneralLinearGroup.map (algebraMap k[X] _) γ.inverseTranspose := by
        rw [hconj]
    _ = GeneralLinearGroup.map (algebraMap _ _) (U.inverseTranspose * permutationGL Fin.revPerm) *
          GeneralLinearGroup.diagonal (fun j => unitX k ^ (-e (Fin.rev j))) *
          GeneralLinearGroup.map (algebraMap k[X] _)
            ((permutationGL Fin.revPerm)⁻¹ * γ.inverseTranspose) := by
        rw [map_mul, map_mul, map_inv, map_permutationGL, map_permutationGL]
        simp only [mul_assoc]

/-- **Adjoint minima reciprocity.** The `i`-th successive minimum of the adjoint lattice
`Λ_M* = M⁻ᵀ · A^N` equals `R̂_{N - 1 - i}(Λ_M)⁻¹`. -/
theorem successiveMinimum_adjointCoefficientLattice
    (M : GL (Fin N) (RatFunc.CompletionAtInfty k)) (i : Fin N) :
    successiveMinimum (adjointCoefficientLattice (R := k[X]) M) i =
      (successiveMinimum (coefficientLattice (R := k[X]) M) (Fin.rev i))⁻¹ := by
  obtain ⟨U, e, γ, he, hM⟩ := exists_orthogonal_factorization M
  have he' : Monotone (fun j => -e (Fin.rev j)) :=
    fun a b hab => neg_le_neg (he (Fin.rev_le_rev.mpr hab))
  rw [← coefficientLattice_inverseTranspose,
    successiveMinimum_eq_exp_of_factorization he' (inverseTranspose_factorization hM) i,
    successiveMinimum_eq_exp_of_factorization he hM (Fin.rev i), WithZero.exp_neg]

end AdjointMinima

section Checks

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)]

example {N : ℕ} (i : Fin N) :
    successiveMinimum (coefficientLattice (R := k[X])
      (1 : GL (Fin N) (RatFunc.CompletionAtInfty k))) i = 1 := by
  have h1 : (1 : GL (Fin N) (RatFunc.CompletionAtInfty k)) =
      GeneralLinearGroup.map
          (algebraMap (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
            (RatFunc.CompletionAtInfty k)) 1 *
        GeneralLinearGroup.diagonal (fun _ => unitX k ^ (0 : ℤ)) *
        GeneralLinearGroup.map (algebraMap k[X] _) 1 := by
    apply Units.ext; ext a b; simp [Matrix.one_apply]
  simpa using successiveMinimum_eq_exp_of_factorization monotone_const h1 i

example :
    let M : GL (Fin 2) (RatFunc.CompletionAtInfty k) :=
      GeneralLinearGroup.diagonal ![unitX k ^ (-2 : ℤ), unitX k ^ (1 : ℤ)]
    successiveMinimum (coefficientLattice (R := k[X]) M) 0 = WithZero.exp (-2) ∧
    successiveMinimum (coefficientLattice (R := k[X]) M) 1 = WithZero.exp 1 ∧
    successiveMinimum (adjointCoefficientLattice (R := k[X]) M) 0 = WithZero.exp (-1) ∧
    successiveMinimum (adjointCoefficientLattice (R := k[X]) M) 1 = WithZero.exp 2 ∧
    (Finite k →
      Nat.card {v : Fin 2 → RatFunc.CompletionAtInfty k //
          v ∈ (coefficientLattice (R := k[X]) M : Submodule k[X] _) ∧
          inftyVecVal v < WithZero.exp (-(-1 : ℤ))} =
        Nat.card k ^ 3) := by
  intro M
  let e : Fin 2 → ℤ := ![-2, 1]
  have he : Monotone e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have hM : M = GeneralLinearGroup.map
      (algebraMap (Valued.v : Valuation (RatFunc.CompletionAtInfty k) ℤᵐ⁰).valuationSubring
        (RatFunc.CompletionAtInfty k)) 1 *
      GeneralLinearGroup.diagonal (fun j => unitX k ^ e j) *
      GeneralLinearGroup.map (algebraMap k[X] _) 1 := by
    apply Units.ext; ext a b
    fin_cases a <;> fin_cases b <;> simp [M, e]
  refine ⟨successiveMinimum_eq_exp_of_factorization he hM 0,
    successiveMinimum_eq_exp_of_factorization he hM 1, ?_, ?_, fun _ => ?_⟩
  · simp [successiveMinimum_adjointCoefficientLattice,
      successiveMinimum_eq_exp_of_factorization he hM 1, e]
  · simp [successiveMinimum_adjointCoefficientLattice,
      successiveMinimum_eq_exp_of_factorization he hM 0, e]
  · rw [card_coefficientLattice_inftyVecVal_lt_exp_neg_of_factorization hM (-1), Fin.prod_univ_two]
    simp [e]

end Checks

end TauCeti
