/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Algebra.MvPolynomial.Variables
import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.DiagTorus
import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
import TauCeti.Analysis.MvPolynomial.CircleAverage
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.HaarAverage

/-!
# Circle means of functionals invariant under a compact unitary group

For a finite type `T` of places, let `U(R)^T × U(ε')^T` act on the Fock space of `R × C` matrices by
`TauCeti.Fock.piPairWeil`, with rows of positive sign, columns of signs `ε'`, and weights
`γ_τ = #{i | ε' i = -1} - d_τ` on `U(R)` and `0` on `U(ε')`. Choose a square block of positive
columns `c : R → C`. For `z` on the unit circle take the scalar `z⁻¹` in `U(R)` and the diagonal
point of `U(ε')` with entries `z⁻¹` on the columns in the range of `c`, `z⁻²` on the other positive
columns and `1` on the negative columns.

The circle mean of the action of this pair, normalized by `z⁻¹ ^ (card R * ∑ τ, d_τ)`, keeps the
variables of the block and removes all others. A functional `ℓ` invariant under `U(R)^T` then sees
only the powers of the determinants of the block. So for every vector `y` the mean of `ℓ` along the
circle is a multiple of its value at the single vector `∏ τ, det (X_τ in the columns c) ^ d_τ`,
and the factor does not depend on `ℓ`.

## Main results

* `TauCeti.Fock.exists_forall_mul_map_polyVector_eq_circle_mean`: the circle mean of an invariant
  functional is `κ` times its value at the product of powers of minors, with `κ` independent of the
  functional.

## Attribution

Adapted from `New.Rows.exists_mul_eq_circle_mean` and its helper lemmas in
`src/New/Determinant/Exchange/ExplicitMatching.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean>.
The source takes signs in block form, the infinite places of a number field and the exponents
`d τ = card (ι τ)`, and writes the minor as a stacked determinant for the standard frame `(1 0)`.
-/

public section

open Matrix MvPolynomial Function
open scoped MatrixGroups Real

namespace TauCeti.Fock

variable {T R C : Type*} [Fintype T] [DecidableEq T] [Fintype R] [DecidableEq R]
  [Fintype C] [DecidableEq C]

/-- For a polynomial `P` in the variables of the positive columns `c`, there is `κ` such that every
functional `ℓ` invariant under `U(R)^T` takes at the Fock vector of `P` the value `κ` times its
value at the Fock vector of the product of the powers `d τ` of the minors in the columns `c`. -/
private theorem exists_forall_map_polyVector_rename_eq_mul (ε' : C → ℤˣ) (c : R → C)
    (hc : ∀ i, ε' (c i) = 1) (d : T → ℕ) {γ : T → ℤ}
    (hγ : ∀ τ, γ τ = Fintype.card {i // ε' i = -1} - d τ) (P : MvPolynomial (T × R × R) ℂ) :
    ∃ κ : ℂ, ∀ ℓ : FockSpace (blockSign T (pairSigns (1 : R → ℤˣ) ε')) →L[ℂ] ℂ,
      (∀ u w, ℓ (piPairWeil 1 ε' T γ 0 (u, 1) w) = ℓ w) →
      ℓ (polyVector _ (rename (Prod.map id (Prod.map id c)) P)) =
        κ * ℓ (polyVector _ (∏ τ, variableMinor τ id c ^ d τ)) := by
  obtain ⟨κ, hκ⟩ := exists_forall_eq_mul_map_det_pow d P
  refine ⟨κ, fun ℓ hℓ ↦ ?_⟩
  let place : MvPolynomial (T × R × R) ℂ →ₐ[ℂ] MvPolynomial (T × R × C) ℂ :=
    rename (Prod.map id (Prod.map id c))
  have h_minor : place (∏ τ, (Matrix.of fun i i' ↦ X (R := ℂ) (τ, i, i')).det ^ d τ) =
      ∏ τ, variableMinor τ id c ^ d τ := by
    simp only [map_prod, map_pow, variableMinor_def, mvPolynomialMinor_eq_rename, AlgHom.map_det]
    refine Finset.prod_congr rfl fun τ _ ↦
      congrArg (fun M : Matrix R R (MvPolynomial (T × R × C) ℂ) ↦ M.det ^ d τ) ?_
    ext i i'
    simp [place, mvPolynomialX_apply]
  rw [← h_minor]
  refine hκ (ℓ.toLinearMap ∘ₗ polyVector _ ∘ₗ place.toLinearMap) _ fun u ↦ ?_
  let u' (τ : T) : unitaryGroup (1 : R → ℤˣ) :=
    (unitaryEquivOfEq (unitaryGroup_one (ι := R))).symm (u τ)
  have hu' (τ : T) : ((u' τ : GL R ℂ) : Matrix R R ℂ) = u τ :=
    coe_unitaryEquivOfEq_symm _ _
  have h_act : piPairWeil 1 ε' T γ 0 (u', 1) (polyVector _ (place P)) =
      (∏ τ, (u τ : Matrix R R ℂ).det ^ d τ)⁻¹ • polyVector _ (place (aeval (fun y : T × R × R ↦
        ∑ i, (u y.1 : Matrix R R ℂ) i y.2.1 • X (y.1, i, y.2.2)) P)) := by
    rw [piPairWeil_polyVector_of_signBlocks]
    · congr 1
      · rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun τ _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        refine (congrArg₂ (· * ·) (prod_det_toSquareBlock_zpow_of_forall_eq _ (ε := 1) (fun _ ↦ rfl)
          fun σ ↦ γ τ - Fintype.card {i // ε' i = -σ})
          (Finset.prod_eq_one fun σ _ ↦ by simp)).trans ?_
        simp [hu', hγ]
      · congr 1
        rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
        refine AlgHom.congr_fun (algHom_ext fun ⟨τ, i, i'⟩ ↦ ?_) P
        simp only [AlgHom.comp_apply, place, rename_X, linearSubst_X, Prod.map, id, aeval_X]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single τ (fun τ' _ h ↦ by simp [h.symm]) (by simp)]
        simp [Fintype.sum_prod_type, hc, hu', Matrix.one_apply, smul_eq_C_mul,
          apply_ite MvPolynomial.C]
    · intro τ i i' h
      exact absurd rfl h
    · intro τ i i' h
      simp [Matrix.one_apply_ne fun h' ↦ h (congrArg ε' h')]
  have h_det : ∏ τ, (u τ : Matrix R R ℂ).det ^ d τ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero _ (hu' τ ▸ GeneralLinearGroup.det_ne_zero _)
  have h := hℓ u' (polyVector _ (place P))
  rw [h_act, map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ h_det, mul_comm] at h
  exact h

/-- The normalized action of the point `z` of the circle on the Fock vector of `P` multiplies the
variables in the columns outside the range of `c` by `z` and keeps the others. -/
private theorem circle_smul_piPairWeil_polyVector (ε' : C → ℤˣ) (c : R → C)
    (hc : ∀ i, ε' (c i) = 1) (d : T → ℕ) {γ : T → ℤ}
    (hγ : ∀ τ, γ τ = Fintype.card {i // ε' i = -1} - d τ) (P : MvPolynomial (T × R × C) ℂ)
    (z : Circle) :
    (z⁻¹ : ℂ) ^ (Fintype.card R * ∑ τ, d τ) • piPairWeil 1 ε' T γ 0
        (fun _ ↦ diagTorus 1 fun _ ↦ z⁻¹,
          fun _ ↦ diagTorus ε' (extend c (fun _ ↦ z⁻¹) fun i ↦ if ε' i = 1 then z⁻¹ ^ 2 else 1))
        (polyVector _ P) =
      polyVector _ (aeval (fun x : T × R × C ↦
        (z : ℂ) ^ (extend c 0 1 x.2.2 : ℕ) • X (R := ℂ) x) P) := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  set t : C → Circle := extend c (fun _ ↦ z⁻¹) fun i ↦ if ε' i = 1 then z⁻¹ ^ 2 else 1 with ht_def
  have ht (i : C) (hi : ε' i ≠ 1) : t i = 1 := by
    rw [ht_def, extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hi (hk ▸ hc k), ite_eq_right hi]
  have h_col (i : C) : (t i : ℂ) ^ (Fintype.card {r : R // (1 : R → ℤˣ) r = -ε' i} : ℤ) = 1 := by
    by_cases hi : ε' i = 1
    · have : IsEmpty {r : R // (1 : R → ℤˣ) r = -ε' i} :=
        ⟨fun r ↦ (show (1 : ℤˣ) ≠ -1 by decide) (r.property.trans (congrArg Neg.neg hi))⟩
      simp
    · simp [ht i hi]
  have h_scalar : (z⁻¹ : ℂ) ^ (Fintype.card R * ∑ τ, d τ) *
      ∏ τ, (∏ r : R, ((z⁻¹ : Circle) : ℂ) ^
        (γ τ - Fintype.card {i // ε' i = -(1 : R → ℤˣ) r})) *
          ∏ i, (t i : ℂ) ^ ((0 : T → ℤ) τ + Fintype.card {r // (1 : R → ℤˣ) r = -ε' i}) = 1 := by
    have h_row (τ : T) (r : R) : ((z⁻¹ : Circle) : ℂ) ^
        (γ τ - Fintype.card {i // ε' i = -(1 : R → ℤˣ) r}) = (z : ℂ) ^ d τ := by
      simp [hγ]
    simp only [h_row, Pi.zero_apply, zero_add, h_col, Finset.prod_const, Finset.card_univ, one_pow,
      mul_one, ← pow_mul']
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz)]
  rw [piPairWeil_diagTorus_polyVector, smul_smul, h_scalar, one_smul]
  congr 3
  funext x
  congr 1
  rw [ht_def]
  by_cases hx : ∃ k, c k = x.2.2
  · obtain ⟨k, hk⟩ := hx
    rw [← hk, FactorsThrough.extend_apply (fun _ _ _ ↦ rfl),
      FactorsThrough.extend_apply (fun _ _ _ ↦ rfl)]
    simp [hc]
  · rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ hx]
    by_cases hi : ε' x.2.2 = 1
    · simp [hi, sq]
    · simp [hi, Ne.symm hi]

/-- The mean over the circle in `TauCeti.Fock.exists_forall_mul_map_polyVector_eq_circle_mean`
depends continuously on the Fock vector `y`. -/
private theorem continuous_circle_mean_piPairWeil (ε' : C → ℤˣ) (c : R → C) (γ : T → ℤ) (N : ℕ)
    (ℓ : FockSpace (blockSign T (pairSigns (1 : R → ℤˣ) ε')) →L[ℂ] ℂ) :
    Continuous fun y ↦ (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, ((Circle.exp θ)⁻¹ : ℂ) ^ N *
      ℓ (piPairWeil 1 ε' T γ 0 (fun _ ↦ diagTorus 1 fun _ ↦ (Circle.exp θ)⁻¹,
        fun _ ↦ diagTorus ε' (extend c (fun _ ↦ (Circle.exp θ)⁻¹)
          fun i ↦ if ε' i = 1 then (Circle.exp θ)⁻¹ ^ 2 else 1)) y) := by
  let V := FockSpace (blockSign T (pairSigns (1 : R → ℤˣ) ε'))
  let orbit (y : V) (z : Circle) : V := piPairWeil 1 ε' T γ 0
    (fun _ ↦ diagTorus 1 fun _ ↦ z⁻¹,
      fun _ ↦ diagTorus ε' (extend c (fun _ ↦ z⁻¹) fun i ↦ if ε' i = 1 then z⁻¹ ^ 2 else 1)) y
  have h_torus : Continuous fun z : Circle ↦
      extend c (fun _ ↦ z⁻¹) fun i ↦ if ε' i = 1 then z⁻¹ ^ 2 else 1 := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : ∃ k, c k = i
    · obtain ⟨k, rfl⟩ := hi
      simpa only [FactorsThrough.extend_apply (f := c) (g := fun _ ↦ (_ : Circle)) fun _ _ _ ↦ rfl]
        using continuous_inv
    · simp only [extend_apply' _ _ _ hi]
      split_ifs <;> fun_prop
  have h_orbit : Continuous fun q : V × Circle ↦ orbit q.1 q.2 := by
    have h_pair : Continuous fun q : V × Circle ↦
        ((fun _ : T ↦ diagTorus (1 : R → ℤˣ) fun _ ↦ q.2⁻¹, fun _ : T ↦ diagTorus ε'
          (extend c (fun _ ↦ q.2⁻¹) fun i ↦ if ε' i = 1 then q.2⁻¹ ^ 2 else 1)) :
            (T → unitaryGroup (1 : R → ℤˣ)) × (T → unitaryGroup ε')) :=
      (continuous_pi fun _ ↦ (continuous_diagTorus _).comp (by fun_prop)).prodMk
        (continuous_pi fun _ ↦ (continuous_diagTorus _).comp (h_torus.comp continuous_snd))
    exact (continuous_piPairWeil 1 ε' T γ 0).comp (h_pair.prodMk continuous_fst)
  have h_exp : Continuous fun q : V × ℝ ↦ (Circle.exp q.2 : ℂ) := by fun_prop
  have h_integrand : Continuous fun q : V × ℝ ↦
      ((Circle.exp q.2)⁻¹ : ℂ) ^ N *
        ℓ (orbit q.1 (Circle.exp q.2)) :=
    ((h_exp.inv₀ fun q ↦ Circle.coe_ne_zero _).pow _).mul
      (ℓ.continuous.comp (h_orbit.comp (by fun_prop : Continuous fun q : V × ℝ ↦
        (q.1, Circle.exp q.2))))
  have h_int := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (f := fun y θ ↦
      ((Circle.exp θ)⁻¹ : ℂ) ^ N * ℓ (orbit y (Circle.exp θ)))
    h_integrand 0 (2 * π)
  exact h_int.fun_const_smul (2 * π)⁻¹

/-- **Circle means of invariant functionals.** Let `c : R → C` select positive columns and let
`γ τ = #{i | ε' i = -1} - d τ`. For `z` on the unit circle let `ω(z)` be the action
`TauCeti.Fock.piPairWeil`, with weights `γ` and `0`, of the scalar `z⁻¹` in `U(R)` and the diagonal
point of `U(ε')` with entries `z⁻¹` on the range of `c`, `z⁻²` on the other positive columns and `1`
on the negative columns, the same at every place.

For every Fock vector `y` there is `κ` such that, for all continuous functionals `ℓ` invariant under
`U(R)^T`, the mean over the circle of `z⁻¹ ^ (card R * ∑ τ, d τ) * ℓ (ω(z) y)` is `κ` times the
value of `ℓ` at the Fock vector of `∏ τ, det (X_τ in the columns c) ^ d τ`. -/
theorem exists_forall_mul_map_polyVector_eq_circle_mean (ε' : C → ℤˣ) (c : R → C)
    (hc : ∀ i, ε' (c i) = 1) (d : T → ℕ) {γ : T → ℤ}
    (hγ : ∀ τ, γ τ = Fintype.card {i // ε' i = -1} - d τ)
    (y : FockSpace (blockSign T (pairSigns (1 : R → ℤˣ) ε'))) :
    ∃ κ : ℂ, ∀ ℓ : FockSpace (blockSign T (pairSigns (1 : R → ℤˣ) ε')) →L[ℂ] ℂ,
      (∀ u w, ℓ (piPairWeil 1 ε' T γ 0 (u, 1) w) = ℓ w) →
      κ * ℓ (polyVector _ (∏ τ, variableMinor τ id c ^ d τ)) =
        (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π,
          ((Circle.exp θ)⁻¹ : ℂ) ^ (Fintype.card R * ∑ τ, d τ) *
            ℓ (piPairWeil 1 ε' T γ 0
              (fun _ ↦ diagTorus 1 fun _ ↦ (Circle.exp θ)⁻¹,
                fun _ ↦ diagTorus ε' (extend c (fun _ ↦ (Circle.exp θ)⁻¹)
                  fun i ↦ if ε' i = 1 then (Circle.exp θ)⁻¹ ^ 2 else 1)) y) := by
  let V := FockSpace (blockSign T (pairSigns (1 : R → ℤˣ) ε'))
  let mean (y : V) (ℓ : {ℓ : V →L[ℂ] ℂ // ∀ u w, ℓ (piPairWeil 1 ε' T γ 0 (u, 1) w) = ℓ w}) : ℂ :=
    (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, ((Circle.exp θ)⁻¹ : ℂ) ^ (Fintype.card R * ∑ τ, d τ) *
      ℓ.val (piPairWeil 1 ε' T γ 0 (fun _ ↦ diagTorus 1 fun _ ↦ (Circle.exp θ)⁻¹,
        fun _ ↦ diagTorus ε' (extend c (fun _ ↦ (Circle.exp θ)⁻¹)
          fun i ↦ if ε' i = 1 then (Circle.exp θ)⁻¹ ^ 2 else 1)) y)
  suffices h_mem : mean y ∈ Set.range fun κ : ℂ ↦
      κ • fun ℓ ↦ ℓ.val (polyVector _ (∏ τ, variableMinor τ id c ^ d τ)) by
    exact h_mem.imp fun κ hκ ℓ hℓ ↦ congrFun hκ ⟨ℓ, hℓ⟩
  -- Both sides are continuous in `y`, and a line of functions of `ℓ` is closed, so it is enough to
  -- treat the Fock vectors of polynomials.
  have h_cont : Continuous mean := continuous_pi fun ℓ ↦
    continuous_circle_mean_piPairWeil ε' c γ (Fintype.card R * ∑ τ, d τ) ℓ.val
  refine isClosed_property denseRange_polyVector
    ((isClosedMap_smul_left _).isClosed_range.preimage h_cont) (fun P ↦ ?_) y
  -- Setting the variables outside the columns `c` to zero leaves a polynomial in the others.
  obtain ⟨P₀, h_place⟩ := exists_rename_eq_of_vars_subset_range'
    (aeval (fun x : T × R × C ↦ (0 : ℂ) ^ (extend c 0 1 x.2.2 : ℕ) • X (R := ℂ) x) P)
    (Prod.map id (Prod.map id c)) fun x hx ↦ by
      obtain ⟨y, -, hy⟩ := mem_vars_aeval _ _ hx
      by_cases hi : ∃ k, c k = y.2.2
      · obtain ⟨k, hk⟩ := hi
        rw [← hk, FactorsThrough.extend_apply (fun _ _ _ ↦ rfl), Pi.zero_apply, pow_zero, one_smul,
          vars_X, Finset.mem_singleton] at hy
        exact ⟨(x.1, x.2.1, k), by simp [hk, hy]⟩
      · simp [extend_apply' _ _ _ hi] at hy
  obtain ⟨κ, hκ⟩ := exists_forall_map_polyVector_rename_eq_mul ε' c hc d hγ P₀
  refine ⟨κ, funext fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
  have h_mean := circleAverage_map_aeval_pow_smul_X P (ℓ.toLinearMap ∘ₗ polyVector _)
    (fun x : T × R × C ↦ (extend c 0 1 x.2.2 : ℕ)) 1
  rw [← h_place, Real.circleAverage_def] at h_mean
  refine (hκ ℓ hℓ).symm.trans (h_mean.symm.trans ?_)
  refine congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  simp only [circleMap_zero, Complex.ofReal_one, one_mul, ← Circle.coe_exp]
  simpa using congrArg ℓ
    (circle_smul_piPairWeil_polyVector ε' c hc d hγ P (Circle.exp θ)).symm

end TauCeti.Fock
