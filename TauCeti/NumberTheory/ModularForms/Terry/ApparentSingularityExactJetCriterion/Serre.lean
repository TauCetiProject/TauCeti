/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ApparentSingularityExactJetCriterion.Analytic

/-!
# Normalized and changing-weight Serre forms of the exact jet criterion

This module gives the full triangular conversion from ordinary derivatives to normalized
derivatives and changing-weight Serre jets, retaining every constant and analytic `E₂` term.
-/

open scoped BigOperators Manifold

namespace ModularForm
namespace ApparentSingularity

@[expose] public noncomputable section

/-- Ordinary derivative coefficients after replacing `d/dz` by `2πi D`. -/
noncomputable def normalizedCoefficient {s : ℕ} (a : Fin (s + 1) → ℂ → ℂ)
    (j : Fin (s + 1)) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I) ^ (j : ℕ) * a j z

/-- The triangular Serre correction in one step, retaining the exact `E₂` constant. -/
noncomputable def serreCorrection (k : ℤ) (z : UpperHalfPlane) : ℂ :=
  (k : ℂ) / 12 * EisensteinSeries.E2 z

theorem normalizedCoefficient_zero {s : ℕ} (a : Fin (s + 1) → ℂ → ℂ) (z : ℂ) :
    normalizedCoefficient a 0 z = a 0 z := by
  simp [normalizedCoefficient]

/-- The nonzero conversion constant `2πi` between the ordinary derivative and `D`. -/
noncomputable def normalizedDerivativeScale : ℂ := 2 * Real.pi * Complex.I

theorem normalizedDerivativeScale_ne_zero : normalizedDerivativeScale ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

/-- The normalized order-`n` jet at a complex point. -/
noncomputable def normalizedJet (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv n f z / normalizedDerivativeScale ^ n

/-- Monic coefficient conversion from ordinary derivatives to normalized `D`-jets.  Division by
the transformed leading coefficient is included, so the order-`s` coefficient remains one. -/
noncomputable def ordinaryToNormalizedMonicCoefficient {s : ℕ}
    (a : Fin s → ℂ → ℂ) (j : Fin s) (z : ℂ) : ℂ :=
  a j z * normalizedDerivativeScale ^ (j : ℕ) / normalizedDerivativeScale ^ s

/-- Exact conversion of a monic ordinary scalar equation to normalized jets. -/
theorem ordinaryEquation_div_scale_eq_normalizedEquation {s : ℕ}
    (a : Fin s → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    (iteratedDeriv s f z + ∑ j, a j z * iteratedDeriv (j : ℕ) f z) /
        normalizedDerivativeScale ^ s =
      normalizedJet f s z +
        ∑ j, ordinaryToNormalizedMonicCoefficient a j z *
          normalizedJet f (j : ℕ) z := by
  rw [add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  rw [ordinaryToNormalizedMonicCoefficient, normalizedJet]
  field_simp [normalizedDerivativeScale_ne_zero]

theorem ordinaryEquation_iff_normalizedEquation {s : ℕ}
    (a : Fin s → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    iteratedDeriv s f z + ∑ j, a j z * iteratedDeriv (j : ℕ) f z = 0 ↔
      normalizedJet f s z +
        ∑ j, ordinaryToNormalizedMonicCoefficient a j z *
          normalizedJet f (j : ℕ) z = 0 := by
  rw [← ordinaryEquation_div_scale_eq_normalizedEquation]
  simp [pow_ne_zero s normalizedDerivativeScale_ne_zero]

/-- Multiplication by the exact nonzero normalization constants preserves coefficient
removability at every interior point. -/
theorem ordinaryToNormalizedMonicCoefficient_analyticAt_iff {s : ℕ}
    (a : Fin s → ℂ → ℂ) (j : Fin s) (z₀ : ℂ) :
    AnalyticAt ℂ (ordinaryToNormalizedMonicCoefficient a j) z₀ ↔
      AnalyticAt ℂ (a j) z₀ := by
  constructor
  · intro h
    have hscale : AnalyticAt ℂ (fun _ : ℂ ↦
        normalizedDerivativeScale ^ s / normalizedDerivativeScale ^ (j : ℕ)) z₀ :=
      analyticAt_const
    apply (hscale.mul h).congr
    exact Filter.Eventually.of_forall fun z ↦ by
      change (normalizedDerivativeScale ^ s / normalizedDerivativeScale ^ (j : ℕ)) *
        (a j z * normalizedDerivativeScale ^ (j : ℕ) /
          normalizedDerivativeScale ^ s) = a j z
      field_simp [normalizedDerivativeScale_ne_zero]
  · intro h
    have h' := (h.mul (analyticAt_const : AnalyticAt ℂ
      (fun _ : ℂ ↦ normalizedDerivativeScale ^ (j : ℕ)) z₀)).div
        (analyticAt_const : AnalyticAt ℂ
          (fun _ : ℂ ↦ normalizedDerivativeScale ^ s) z₀)
        (pow_ne_zero s normalizedDerivativeScale_ne_zero)
    exact h'.congr (Filter.Eventually.of_forall fun z ↦ rfl)

/-- The ordinary-to-`D` normalization preserves meromorphicity, not merely removability. -/
theorem ordinaryToNormalizedMonicCoefficient_meromorphicAt_iff {s : ℕ}
    (a : Fin s → ℂ → ℂ) (j : Fin s) (z₀ : ℂ) :
    MeromorphicAt (ordinaryToNormalizedMonicCoefficient a j) z₀ ↔
      MeromorphicAt (a j) z₀ := by
  let c := normalizedDerivativeScale ^ (j : ℕ) / normalizedDerivativeScale ^ s
  have hc : c ≠ 0 := div_ne_zero
    (pow_ne_zero _ normalizedDerivativeScale_ne_zero)
    (pow_ne_zero _ normalizedDerivativeScale_ne_zero)
  have hfun : ordinaryToNormalizedMonicCoefficient a j = c • a j := by
    funext z
    simp only [ordinaryToNormalizedMonicCoefficient, c, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact meromorphicAt_fun_const_smul_iff_meromorphicAt hc

/-- Hence a genuine coefficient pole survives the exact ordinary-to-`D` rescaling. -/
theorem ordinaryToNormalizedMonicCoefficient_pole_iff {s : ℕ}
    (a : Fin s → ℂ → ℂ) (j : Fin s) (z₀ : ℂ) :
    (MeromorphicAt (ordinaryToNormalizedMonicCoefficient a j) z₀ ∧
        meromorphicOrderAt (ordinaryToNormalizedMonicCoefficient a j) z₀ < 0) ↔
      (MeromorphicAt (a j) z₀ ∧ meromorphicOrderAt (a j) z₀ < 0) := by
  exact and_congr (ordinaryToNormalizedMonicCoefficient_meromorphicAt_iff a j z₀)
    (by
      let c := normalizedDerivativeScale ^ (j : ℕ) / normalizedDerivativeScale ^ s
      have hc : c ≠ 0 := div_ne_zero
        (pow_ne_zero _ normalizedDerivativeScale_ne_zero)
        (pow_ne_zero _ normalizedDerivativeScale_ne_zero)
      have hfun : ordinaryToNormalizedMonicCoefficient a j = c • a j := by
        funext z
        simp only [ordinaryToNormalizedMonicCoefficient, c, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfun, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc])

/-- One native changing-weight Serre step, carrying the current weight together with the
current function. Arbitrary jets use `Function.iterate` of this state transition directly. -/
noncomputable def changingWeightSerreStep :
    ℂ × (UpperHalfPlane → ℂ) → ℂ × (UpperHalfPlane → ℂ) :=
  fun state ↦ (state.1 + 2, Derivative.serreDerivative state.1 state.2)

@[simp] theorem changingWeightSerreStep_iterate_fst
    (k : ℂ) (F : UpperHalfPlane → ℂ) (n : ℕ) :
    ((changingWeightSerreStep^[n]) (k, F)).1 = k + 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [changingWeightSerreStep, ih]
      push_cast
      ring

@[simp] theorem changingWeightSerreStep_iterate_succ_snd
    (k : ℂ) (F : UpperHalfPlane → ℂ) (n : ℕ) :
    ((changingWeightSerreStep^[n]) (changingWeightSerreStep (k, F))).2 =
      Derivative.serreDerivative (k + 2 * n)
        (((changingWeightSerreStep^[n]) (k, F)).2) := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  simp [changingWeightSerreStep]

/-- Every changing-weight Serre jet remains analytic on the upper half-plane. -/
theorem changingWeightSerreIterate_mdifferentiable (k : ℂ) {F : UpperHalfPlane → ℂ}
    (hF : MDiff F) (n : ℕ) :
    MDiff (((changingWeightSerreStep^[n]) (k, F)).2) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
      rw [Function.iterate_succ_apply, changingWeightSerreStep_iterate_succ_snd]
      exact Derivative.serreDerivative_mdifferentiable (k + 2 * n) ih

/-- One inverse triangular step, with the exact `E₂` constant retained. -/
theorem normalizedDeriv_eq_serre_add (k : ℂ) (F : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    Derivative.normalizedDerivOfComplex F z =
      ((changingWeightSerreStep^[1]) (k, F)).2 z +
        k * 12⁻¹ * EisensteinSeries.E2 z * F z := by
  simp [changingWeightSerreStep]

@[simp] theorem normalizedDerivOfComplex_zero :
    Derivative.normalizedDerivOfComplex (0 : UpperHalfPlane → ℂ) = 0 := by
  change Derivative.normalizedDerivOfComplex (fun _ : UpperHalfPlane ↦ (0 : ℂ)) =
    (fun _ : UpperHalfPlane ↦ (0 : ℂ))
  exact Derivative.normalizedDerivOfComplex_const 0

/-- The analytic diagonal correction occurring when `D` acts on the `j`th changing-weight
Serre jet. -/
noncomputable def serreJetCorrection (k : ℂ) (j : ℕ) : UpperHalfPlane → ℂ :=
  fun z ↦ (k + 2 * j) * 12⁻¹ * EisensteinSeries.E2 z

theorem serreJetCorrection_mdifferentiable (k : ℂ) (j : ℕ) :
    MDiff (serreJetCorrection k j) := by
  change MDiff (fun z ↦ ((k + 2 * (j : ℂ)) * 12⁻¹) * EisensteinSeries.E2 z)
  exact MDifferentiable.mul mdifferentiable_const E2_mdifferentiable

/-- Exact one-step relation used at every level of the triangular conversion. -/
theorem normalizedDeriv_changingWeightSerreIterate (k : ℂ)
    (F : UpperHalfPlane → ℂ) (j : ℕ) (z : UpperHalfPlane) :
    Derivative.normalizedDerivOfComplex (((changingWeightSerreStep^[j]) (k, F)).2) z =
      ((changingWeightSerreStep^[j + 1]) (k, F)).2 z +
        serreJetCorrection k j z * ((changingWeightSerreStep^[j]) (k, F)).2 z := by
  rw [Function.iterate_succ_apply, changingWeightSerreStep_iterate_succ_snd]
  simp [serreJetCorrection, Derivative.serreDerivative, mul_assoc]

/-- Coefficients of the unit-triangular conversion from changing-weight Serre jets to iterated
normalized derivatives.  The recursion is the product rule together with
`D S_j = S_(j+1) + ((k+2j)E₂/12) S_j`. -/
noncomputable def serreToNormalizedCoefficient (k : ℂ) :
    ℕ → ℕ → UpperHalfPlane → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 =>
      Derivative.normalizedDerivOfComplex (serreToNormalizedCoefficient k n 0) +
        serreJetCorrection k 0 * serreToNormalizedCoefficient k n 0
  | n + 1, j + 1 =>
      Derivative.normalizedDerivOfComplex (serreToNormalizedCoefficient k n (j + 1)) +
        serreJetCorrection k (j + 1) * serreToNormalizedCoefficient k n (j + 1) +
          serreToNormalizedCoefficient k n j

/-- Every conversion coefficient is analytic on the upper half-plane. -/
theorem serreToNormalizedCoefficient_mdifferentiable (k : ℂ) (n j : ℕ) :
    MDiff (serreToNormalizedCoefficient k n j) := by
  induction n generalizing j with
  | zero =>
      cases j
      · change MDiff (fun _ : UpperHalfPlane ↦ (1 : ℂ))
        exact mdifferentiable_const
      · change MDiff (fun _ : UpperHalfPlane ↦ (0 : ℂ))
        exact mdifferentiable_const
  | succ n ih =>
      cases j with
      | zero =>
          exact (Derivative.normalizedDerivOfComplex_mdifferentiable (ih 0)).add
            ((serreJetCorrection_mdifferentiable k 0).mul (ih 0))
      | succ j =>
          exact ((Derivative.normalizedDerivOfComplex_mdifferentiable (ih (j + 1))).add
            ((serreJetCorrection_mdifferentiable k (j + 1)).mul (ih (j + 1)))).add (ih j)

/-- The conversion is lower triangular: coefficients above order `n` vanish identically. -/
theorem serreToNormalizedCoefficient_eq_zero_of_lt (k : ℂ) {n j : ℕ} (h : n < j) :
    serreToNormalizedCoefficient k n j = 0 := by
  induction n generalizing j with
  | zero =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rfl
  | succ n ih =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hj : n < j := by omega
      rw [serreToNormalizedCoefficient]
      rw [ih (j := j + 1) (by omega), ih (j := j) hj]
      simp

/-- Its diagonal coefficients are exactly one, so the triangular change of jets is invertible. -/
theorem serreToNormalizedCoefficient_diag (k : ℂ) (n : ℕ) :
    serreToNormalizedCoefficient k n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [serreToNormalizedCoefficient]
      rw [serreToNormalizedCoefficient_eq_zero_of_lt k (Nat.lt_succ_self n), ih]
      simp

/-- Iteration of the native normalized derivative. -/
noncomputable def normalizedDerivativeIterate (F : UpperHalfPlane → ℂ) :
    ℕ → UpperHalfPlane → ℂ
  | 0 => F
  | n + 1 => Derivative.normalizedDerivOfComplex (normalizedDerivativeIterate F n)

/-- Every ordinary normalized jet equals the corresponding native normalized-derivative
iterate.  Locality and the exact constant-scaling rule also cover nondifferentiable functions. -/
theorem normalizedJet_eq_normalizedDerivativeIterate (F : UpperHalfPlane → ℂ)
    (n : ℕ) (z : UpperHalfPlane) :
    normalizedJet (F ∘ UpperHalfPlane.ofComplex) n z =
      normalizedDerivativeIterate F n z := by
  induction n generalizing z with
  | zero =>
      simp [normalizedJet, normalizedDerivativeIterate, iteratedDeriv_zero,
        Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
  | succ n ih =>
      have heq : (normalizedDerivativeIterate F n ∘ UpperHalfPlane.ofComplex)
          =ᶠ[nhds (z : ℂ)]
          (fun w ↦ iteratedDeriv n (F ∘ UpperHalfPlane.ofComplex) w /
            normalizedDerivativeScale ^ n) := by
        filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
        have h := ih (⟨w, hw⟩ : UpperHalfPlane)
        simpa only [normalizedJet, Function.comp_apply,
          UpperHalfPlane.ofComplex_apply_of_im_pos hw] using h.symm
      change iteratedDeriv (n + 1) (F ∘ UpperHalfPlane.ofComplex) z /
          normalizedDerivativeScale ^ (n + 1) =
        normalizedDerivativeScale⁻¹ *
          deriv (normalizedDerivativeIterate F n ∘ UpperHalfPlane.ofComplex) z
      rw [iteratedDeriv_succ, heq.deriv_eq, deriv_div_const, pow_succ]
      field_simp [normalizedDerivativeScale_ne_zero]

theorem normalizedDerivativeIterate_mdifferentiable {F : UpperHalfPlane → ℂ}
    (hF : MDiff F) (n : ℕ) : MDiff (normalizedDerivativeIterate F n) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact Derivative.normalizedDerivOfComplex_mdifferentiable ih

/-- The finite Serre-jet expression determined by the triangular coefficients. -/
noncomputable def serreJetExpansion (k : ℂ) (F : UpperHalfPlane → ℂ) (n : ℕ) :
    UpperHalfPlane → ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    serreToNormalizedCoefficient k n j * ((changingWeightSerreStep^[j]) (k, F)).2

/-- Normalized differentiation commutes with a finite sum of analytic functions. -/
theorem normalizedDerivOfComplex_sum {ι : Type*} (s : Finset ι)
    (f : ι → UpperHalfPlane → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) :
    Derivative.normalizedDerivOfComplex (∑ i ∈ s, f i) =
      ∑ i ∈ s, Derivative.normalizedDerivOfComplex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [Derivative.normalizedDerivOfComplex_add]
      · exact congrArg₂ (· + ·) rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      · exact hf a (Finset.mem_insert_self a s)
      · exact MDifferentiable.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

theorem serreJetExpansion_mdifferentiable (k : ℂ) {F : UpperHalfPlane → ℂ}
    (hF : MDiff F) (n : ℕ) : MDiff (serreJetExpansion k F n) := by
  rw [serreJetExpansion]
  apply MDifferentiable.sum
  intro j _hj
  exact (serreToNormalizedCoefficient_mdifferentiable k n j).mul
    (changingWeightSerreIterate_mdifferentiable k hF j)

theorem serreToNormalizedCoefficient_succ (k : ℂ) (n j : ℕ) :
    serreToNormalizedCoefficient k (n + 1) j =
      Derivative.normalizedDerivOfComplex (serreToNormalizedCoefficient k n j) +
        serreJetCorrection k j * serreToNormalizedCoefficient k n j +
          if j = 0 then 0 else serreToNormalizedCoefficient k n (j - 1) := by
  cases j <;> simp [serreToNormalizedCoefficient]

/-- Algebraic reindexing behind one unit-lower-triangular row update. -/
theorem sum_range_add_shift (A C S : ℕ → ℂ) (n : ℕ) (hA : A (n + 1) = 0) :
    (∑ j ∈ Finset.range (n + 1), A j * S j) +
        ∑ j ∈ Finset.range (n + 1), C j * S (j + 1) =
      ∑ j ∈ Finset.range (n + 2),
        (A j + if j = 0 then 0 else C (j - 1)) * S j := by
  calc
    _ = (∑ j ∈ Finset.range (n + 2), A j * S j) +
        ∑ j ∈ Finset.range (n + 2), (if j = 0 then 0 else C (j - 1)) * S j := by
      have hAextend : (∑ j ∈ Finset.range (n + 1), A j * S j) =
          ∑ j ∈ Finset.range (n + 2), A j * S j := by
        symm
        calc
          _ = (∑ j ∈ Finset.range (n + 1), A j * S j) + A (n + 1) * S (n + 1) := by
            rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
          _ = _ := by rw [hA, zero_mul, add_zero]
      have hCshift : (∑ j ∈ Finset.range (n + 1), C j * S (j + 1)) =
          ∑ j ∈ Finset.range (n + 2),
            (if j = 0 then 0 else C (j - 1)) * S j := by
        symm
        calc
          _ = (if 0 = 0 then 0 else C (0 - 1)) * S 0 +
              ∑ j ∈ Finset.range (n + 1),
                (if j + 1 = 0 then 0 else C (j + 1 - 1)) * S (j + 1) := by
            rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ']
            ac_rfl
          _ = _ := by simp
      exact congrArg₂ (· + ·) hAextend hCshift
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _hj
      ring

/-- One normalized derivative advances the full finite Serre expansion by one row of the
triangular coefficient recursion. -/
theorem normalizedDeriv_serreJetExpansion (k : ℂ) {F : UpperHalfPlane → ℂ}
    (hF : MDiff F) (n : ℕ) :
    Derivative.normalizedDerivOfComplex (serreJetExpansion k F n) =
      serreJetExpansion k F (n + 1) := by
  rw [serreJetExpansion]
  rw [normalizedDerivOfComplex_sum]
  · rw [serreJetExpansion]
    ext z
    simp only [Finset.sum_apply, Pi.mul_apply]
    simp_rw [Derivative.normalizedDerivOfComplex_mul _ _
      (serreToNormalizedCoefficient_mdifferentiable k n _)
      (changingWeightSerreIterate_mdifferentiable k hF _)]
    simp only [Pi.add_apply, Pi.mul_apply]
    simp_rw [normalizedDeriv_changingWeightSerreIterate k F]
    let A : ℕ → ℂ := fun j ↦
      Derivative.normalizedDerivOfComplex (serreToNormalizedCoefficient k n j) z +
        serreJetCorrection k j z * serreToNormalizedCoefficient k n j z
    let C : ℕ → ℂ := fun j ↦ serreToNormalizedCoefficient k n j z
    let S : ℕ → ℂ := fun j ↦ ((changingWeightSerreStep^[j]) (k, F)).2 z
    have hleft :
        (∑ j ∈ Finset.range (n + 1),
          (Derivative.normalizedDerivOfComplex (serreToNormalizedCoefficient k n j) z *
              ((changingWeightSerreStep^[j]) (k, F)).2 z +
            serreToNormalizedCoefficient k n j z *
              (((changingWeightSerreStep^[j + 1]) (k, F)).2 z +
                serreJetCorrection k j z * ((changingWeightSerreStep^[j]) (k, F)).2 z))) =
          (∑ j ∈ Finset.range (n + 1), A j * S j) +
            ∑ j ∈ Finset.range (n + 1), C j * S (j + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _hj
      dsimp only [A, C, S]
      ring
    rw [hleft, sum_range_add_shift A C S n]
    · apply Finset.sum_congr rfl
      intro j _hj
      have hrec := congrFun (serreToNormalizedCoefficient_succ k n j) z
      dsimp only [A, C, S]
      rw [hrec]
      by_cases hj0 : j = 0 <;> simp [hj0]
    · dsimp only [A, C]
      rw [serreToNormalizedCoefficient_eq_zero_of_lt k (Nat.lt_succ_self n)]
      simp
  · intro j _hj
    exact (serreToNormalizedCoefficient_mdifferentiable k n j).mul
      (changingWeightSerreIterate_mdifferentiable k hF j)

/-- Full arbitrary-order changing-weight Serre conversion, with every analytic `E₂` correction
retained in the recursively defined unit-triangular coefficients. -/
theorem normalizedDerivativeIterate_eq_serreJetExpansion (k : ℂ)
    {F : UpperHalfPlane → ℂ} (hF : MDiff F) (n : ℕ) :
    normalizedDerivativeIterate F n = serreJetExpansion k F n := by
  induction n with
  | zero =>
      ext z
      simp [normalizedDerivativeIterate, serreJetExpansion, serreToNormalizedCoefficient]
  | succ n ih =>
      rw [normalizedDerivativeIterate, ih, normalizedDeriv_serreJetExpansion k hF]

/-- Coefficient of the `j`th changing-weight Serre jet after substituting the full triangular
conversion into a normalized monic equation of order `s`.  The definition also includes `j = s`,
whose coefficient is proved to remain one below. -/
noncomputable def normalizedToSerreEquationCoefficient {s : ℕ} (k : ℂ)
    (a : Fin s → UpperHalfPlane → ℂ) (j : ℕ) : UpperHalfPlane → ℂ :=
  serreToNormalizedCoefficient k s j +
    ∑ n : Fin s, a n * serreToNormalizedCoefficient k (n : ℕ) j

/-- Every transformed scalar-equation coefficient is analytic when the original normalized
coefficients are analytic. -/
theorem normalizedToSerreEquationCoefficient_mdifferentiable {s : ℕ} (k : ℂ)
    {a : Fin s → UpperHalfPlane → ℂ} (ha : ∀ n, MDiff (a n)) (j : ℕ) :
    MDiff (normalizedToSerreEquationCoefficient k a j) := by
  apply (serreToNormalizedCoefficient_mdifferentiable k s j).add
  apply MDifferentiable.sum
  intro n _hn
  exact (ha n).mul (serreToNormalizedCoefficient_mdifferentiable k (n : ℕ) j)

/-- The transformed coefficient of the highest Serre jet is exactly one. -/
theorem normalizedToSerreEquationCoefficient_top {s : ℕ} (k : ℂ)
    (a : Fin s → UpperHalfPlane → ℂ) :
    normalizedToSerreEquationCoefficient k a s = 1 := by
  rw [normalizedToSerreEquationCoefficient, serreToNormalizedCoefficient_diag]
  have hzero : (∑ n : Fin s,
      a n * serreToNormalizedCoefficient k (n : ℕ) s) = 0 := by
    apply Finset.sum_eq_zero
    intro n _hn
    rw [serreToNormalizedCoefficient_eq_zero_of_lt k n.isLt]
    simp
  rw [hzero, add_zero]

/-- A row-`n` Serre expansion may be padded to any larger row because all coefficients above the
diagonal vanish. -/
theorem serreJetExpansion_eq_sum_range_of_le (k : ℂ) (F : UpperHalfPlane → ℂ)
    {n s : ℕ} (hns : n ≤ s) (z : UpperHalfPlane) :
    serreJetExpansion k F n z =
      ∑ j ∈ Finset.range (s + 1),
        serreToNormalizedCoefficient k n j z *
          ((changingWeightSerreStep^[j]) (k, F)).2 z := by
  rw [serreJetExpansion]
  simp only [Finset.sum_apply, Pi.mul_apply]
  apply Finset.sum_subset
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j hj hnot
    rw [Finset.mem_range] at hj
    have hnj : n < j := by
      by_contra h
      apply hnot
      rw [Finset.mem_range]
      omega
    rw [serreToNormalizedCoefficient_eq_zero_of_lt k hnj]
    simp only [Pi.zero_apply, zero_mul]

/-- Exact coefficient conversion for a full normalized monic scalar equation. -/
theorem normalizedMonicExpression_eq_serreExpression {s : ℕ} (k : ℂ)
    (a : Fin s → UpperHalfPlane → ℂ) {F : UpperHalfPlane → ℂ} (hF : MDiff F)
    (z : UpperHalfPlane) :
    normalizedDerivativeIterate F s z +
        ∑ n : Fin s, a n z * normalizedDerivativeIterate F (n : ℕ) z =
      ∑ j ∈ Finset.range (s + 1),
        normalizedToSerreEquationCoefficient k a j z *
          ((changingWeightSerreStep^[j]) (k, F)).2 z := by
  rw [congrFun (normalizedDerivativeIterate_eq_serreJetExpansion k hF s) z]
  rw [serreJetExpansion_eq_sum_range_of_le k F (le_refl s) z]
  simp_rw [congrFun (normalizedDerivativeIterate_eq_serreJetExpansion k hF _) z]
  have hpad : ∀ n : Fin s, serreJetExpansion k F (n : ℕ) z =
      ∑ j ∈ Finset.range (s + 1),
        serreToNormalizedCoefficient k (n : ℕ) j z *
          ((changingWeightSerreStep^[j]) (k, F)).2 z := fun n ↦
    serreJetExpansion_eq_sum_range_of_le k F (Nat.le_of_lt n.isLt) z
  simp_rw [hpad]
  simp only [normalizedToSerreEquationCoefficient, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _hn
  ring

/-- The ordinary equation and the changing-weight Serre expression are connected at every
order, through the same native normalized-derivative iterate. -/
theorem ordinaryMonicExpression_div_scale_eq_serreExpression {s : ℕ} (k : ℂ)
    (a : Fin s → ℂ → ℂ) {F : UpperHalfPlane → ℂ} (hF : MDiff F)
    (z : UpperHalfPlane) :
    (iteratedDeriv s (F ∘ UpperHalfPlane.ofComplex) z +
      ∑ n : Fin s, a n z * iteratedDeriv (n : ℕ) (F ∘ UpperHalfPlane.ofComplex) z) /
        normalizedDerivativeScale ^ s =
      ∑ j ∈ Finset.range (s + 1),
        normalizedToSerreEquationCoefficient k
          (fun n w ↦ ordinaryToNormalizedMonicCoefficient a n w) j z *
            ((changingWeightSerreStep^[j]) (k, F)).2 z := by
  rw [ordinaryEquation_div_scale_eq_normalizedEquation]
  simp_rw [normalizedJet_eq_normalizedDerivativeIterate]
  exact normalizedMonicExpression_eq_serreExpression k
    (fun n w ↦ ordinaryToNormalizedMonicCoefficient a n w) hF z

/-- Adding an analytic lower-order correction preserves pointwise analyticity. -/
theorem analyticAt_add_analytic_iff_left (a q : ℂ → ℂ) (z₀ : ℂ)
    (hq : AnalyticAt ℂ q z₀) :
    AnalyticAt ℂ (a + q) z₀ ↔ AnalyticAt ℂ a z₀ := by
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using h.sub hq
  · exact fun h ↦ h.add hq

/-- An analytic lower-order triangular correction also preserves meromorphicity. -/
theorem meromorphicAt_add_analytic_iff_left (a q : ℂ → ℂ) (z₀ : ℂ)
    (hq : AnalyticAt ℂ q z₀) :
    MeromorphicAt (a + q) z₀ ↔ MeromorphicAt a z₀ := by
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using h.sub hq.meromorphicAt
  · exact fun h ↦ h.add hq.meromorphicAt

/-- Thus analytic triangular Serre corrections preserve a genuine pole in both directions. -/
theorem pole_add_analytic_iff_left (a q : ℂ → ℂ) (z₀ : ℂ)
    (hq : AnalyticAt ℂ q z₀) :
    (MeromorphicAt (a + q) z₀ ∧ meromorphicOrderAt (a + q) z₀ < 0) ↔
      (MeromorphicAt a z₀ ∧ meromorphicOrderAt a z₀ < 0) := by
  constructor
  · rintro ⟨hm, ho⟩
    refine ⟨(meromorphicAt_add_analytic_iff_left a q z₀ hq).mp hm, ?_⟩
    have heq := meromorphicOrderAt_add_eq_left_of_lt hq.neg.meromorphicAt
      (ho.trans_le hq.neg.meromorphicOrderAt_nonneg)
    have hneg : meromorphicOrderAt ((a + q) + -q) z₀ < 0 := by
      rw [heq]
      exact ho
    simpa only [add_neg_cancel_right] using hneg
  · rintro ⟨hm, ho⟩
    refine ⟨(meromorphicAt_add_analytic_iff_left a q z₀ hq).mpr hm, ?_⟩
    rw [meromorphicOrderAt_add_eq_left_of_lt hq.meromorphicAt
      (ho.trans_le hq.meromorphicOrderAt_nonneg)]
    exact ho

end
end ApparentSingularity
end ModularForm
