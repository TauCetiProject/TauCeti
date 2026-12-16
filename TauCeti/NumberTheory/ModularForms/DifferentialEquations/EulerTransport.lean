/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.EulerOperator
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2Cusp
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Changing-weight Serre transport, triangular Euler coefficients and cusp indicial identities.

These identities implement the triangular identity in roadmap
ModularCovariantDifferentialEquations §2.1, "Iterates with their exact weights",
and the θ-form/regular-singular adapter in §3.5, "Full-group cusp indicial polynomial".
The leading-exponent assertion I_L(α) = 0 is not proved by these coordinate identities.
-/

public noncomputable section
open scoped BigOperators
open UpperHalfPlane Derivative EisensteinSeries ModularForm

namespace TauCeti.ModularCovariantDifferentialEquations

/-- The cusp-coordinate version of changing-weight Serre iteration. -/
def eulerSerreIter (k : ℤ) (e : ℂ → ℂ) : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, y => y
  | j + 1, y => fun q =>
      eulerDeriv (eulerSerreIter k e j y) q -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q * eulerSerreIter k e j y q

/-- The zeroth changing-weight Euler–Serre iterate is the input function. -/
@[simp] theorem eulerSerreIter_zero (k : ℤ) (e y : ℂ → ℂ) :
    eulerSerreIter k e 0 y = y := (rfl)

/-- One changing-weight Euler–Serre step raises the weight by two. -/
@[simp] theorem eulerSerreIter_succ (k : ℤ) (e y : ℂ → ℂ) (j : ℕ) (q : ℂ) :
    eulerSerreIter k e (j + 1) y q = eulerDeriv (eulerSerreIter k e j y) q -
      ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q * eulerSerreIter k e j y q := (rfl)

private lemma comp_eventuallyEq_of_eqOn_log {U : Set ℂ} (hU : IsOpen U)
    {q : ℂ} (hq : q ∈ U) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U) (F : ℍ → ℂ) :
    (τ q : ℂ) = Complex.log q / (2 * Real.pi * Complex.I) ∧
      (F ∘ τ) =ᶠ[nhds q] fun z =>
      (F ∘ UpperHalfPlane.ofComplex) (Complex.log z / (2 * Real.pi * Complex.I)) := by
  refine ⟨hτ hq, ?_⟩
  apply Filter.eventuallyEq_of_mem (hU.mem_nhds hq)
  intro z hz
  -- Expose composition and the upper-half-plane coercion before rewriting the chart.
  change F (τ z) = F (UpperHalfPlane.ofComplex
    (Complex.log z / (2 * Real.pi * Complex.I)))
  rw [← show (τ z : ℂ) = Complex.log z / (2 * Real.pi * Complex.I) from hτ hz]
  simp

/-- At a differentiable point of the lifted principal-log chart, the normalized derivative on
the upper half-plane is the Euler derivative in the width-one cusp coordinate. -/
theorem eulerDeriv_comp_eq_D_of_eqOn_log {U : Set ℂ} (hU : IsOpen U) {q : ℂ} (hq : q ∈ U)
    (hqslit : q ∈ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    {F : ℍ → ℂ} (hF : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ q : ℂ)) :
    eulerDeriv (F ∘ τ) q = D F (τ q) := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := Complex.two_pi_I_ne_zero
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hqslit
  obtain ⟨hτq, hlocal⟩ := comp_eventuallyEq_of_eqOn_log hU hq hτ F
  have houter := hF.hasDerivAt
  have houter' : HasDerivAt (F ∘ UpperHalfPlane.ofComplex)
      (deriv (F ∘ UpperHalfPlane.ofComplex) (τ q : ℂ)) (Complex.log q / c) := by
    simpa [c, hτq] using houter
  have hinner : HasDerivAt (fun z => Complex.log z / c) (q⁻¹ / c) q :=
    (Complex.hasDerivAt_log hqslit).div_const c
  rw [eulerDeriv_apply]
  rw [hlocal.deriv_eq]
  -- Fold the local function composition; both lambda bodies have identical values.
  change q * deriv ((F ∘ UpperHalfPlane.ofComplex) ∘ fun z => Complex.log z / c) q = _
  rw [(houter'.comp q hinner).deriv]
  simp only [Derivative.normalizedDerivOfComplex, c]
  field_simp [hq0, hc]

/-- Analyticity at the lifted point is preserved by the chosen principal-log cusp chart. -/
theorem analyticAt_comp_of_eqOn_log {U : Set ℂ} (hU : IsOpen U) {q : ℂ} (hq : q ∈ U)
    (hqslit : q ∈ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    {F : ℍ → ℂ} (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ q : ℂ)) :
    AnalyticAt ℂ (F ∘ τ) q := by
  let c : ℂ := 2 * Real.pi * Complex.I
  obtain ⟨hτq, hlocal⟩ := comp_eventuallyEq_of_eqOn_log hU hq hτ F
  have houter : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ q : ℂ) := hF
  have hlogDiff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun z hz =>
    (Complex.differentiableAt_log hz).differentiableWithinAt
  have hlog : AnalyticAt ℂ Complex.log q :=
    hlogDiff.analyticAt (Complex.isOpen_slitPlane.mem_nhds hqslit)
  have hinner : AnalyticAt ℂ (fun z => Complex.log z / c) q := hlog.div_const
  exact (houter.comp_of_eq hinner (by simpa [c] using hτq.symm)).congr hlocal.symm

private theorem serreJets_comp_eqOn_eulerSerreIter_of_eqOn_log_le
    {U : Set ℂ} (hU : IsOpen U) (hslit : U ⊆ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    (k : ℤ) (f : ℍ → ℂ) (J : ℕ → ℍ → ℂ) (s : ℕ)
    (hJ : ∀ j < s, ∀ q ∈ U,
      DifferentiableAt ℂ (J j ∘ UpperHalfPlane.ofComplex) (τ q : ℂ))
    (hJ0 : J 0 = f) (hJstep : ∀ j < s,
      J (j + 1) = serreDerivative (k + 2 * (j : ℤ)) (J j)) :
    ∀ j ≤ s, Set.EqOn (J j ∘ τ)
      (eulerSerreIter k e2CuspExtension j (f ∘ τ)) U := by
  have he2 := e2CuspExtension_eqOn_of_eqOn_log hτ
  intro j
  induction j with
  | zero =>
      intro _ q _
      simp [hJ0]
  | succ j ih =>
      intro hjs q hq
      have hj : j < s := Nat.lt_of_succ_le hjs
      have ihj := ih (Nat.le_of_lt hj)
      rw [hJstep j hj]
      simp only [Function.comp_apply, serreDerivative_apply, eulerSerreIter_succ]
      rw [← eulerDeriv_comp_eq_D_of_eqOn_log hU hq (hslit hq) hτ (hJ j hj q hq)]
      have hev := Filter.eventuallyEq_of_mem (hU.mem_nhds hq) ihj
      simp only [eulerDeriv_apply]
      rw [hev.deriv_eq]
      have hiq : J j (τ q) = eulerSerreIter k e2CuspExtension j (f ∘ τ) q := by
        simpa only [Function.comp_apply] using ihj hq
      have he2q : E2 (τ q) = e2CuspExtension q := by
        simpa only [Function.comp_apply] using (he2 hq).symm
      rw [hiq, he2q]
      push_cast
      ring

/-- Actual changing-weight Serre jets transport to the corresponding Euler--Serre iterates on
the chosen principal-log cusp chart. -/
theorem serreJets_comp_eqOn_eulerSerreIter_of_eqOn_log {U : Set ℂ} (hU : IsOpen U)
    (hslit : U ⊆ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    (k : ℤ) (f : ℍ → ℂ) (J : ℕ → ℍ → ℂ)
    (hJ : ∀ j, DifferentiableOn ℂ (J j ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im})
    (hJ0 : J 0 = f) (hJstep : ∀ j,
      J (j + 1) = serreDerivative (k + 2 * (j : ℤ)) (J j)) :
    ∀ j, Set.EqOn (J j ∘ τ)
      (eulerSerreIter k e2CuspExtension j (f ∘ τ)) U := by
  intro j
  exact serreJets_comp_eqOn_eulerSerreIter_of_eqOn_log_le hU hslit hτ k f J j
    (fun l _ q _ => (hJ l).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (τ q).im_pos))
    hJ0 (fun l _ => hJstep l) j le_rfl

/-- Coefficients of the triangular expansion of a cusp-coordinate Serre iterate in Euler
derivatives. -/
def eulerSerreCoeff (k : ℤ) (e : ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => fun q =>
      eulerDeriv (eulerSerreCoeff k e j 0) q -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q * eulerSerreCoeff k e j 0 q
  | j + 1, l + 1 => fun q =>
      eulerDeriv (eulerSerreCoeff k e j (l + 1)) q + eulerSerreCoeff k e j l q -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q * eulerSerreCoeff k e j (l + 1) q

/-- The zeroth iterate has constant coefficient one. -/
theorem eulerSerreCoeff_zero_zero (k : ℤ) (e : ℂ → ℂ) :
    eulerSerreCoeff k e 0 0 = 1 := (rfl)

/-- The zeroth iterate has no positive-order coefficient. -/
@[simp] theorem eulerSerreCoeff_zero_succ (k : ℤ) (e : ℂ → ℂ) (l : ℕ) :
    eulerSerreCoeff k e 0 (l + 1) = 0 := (rfl)

/-- The constant coefficient follows the Euler–Serre recurrence. -/
@[simp] theorem eulerSerreCoeff_succ_zero (k : ℤ) (e : ℂ → ℂ) (j : ℕ) (q : ℂ) :
    eulerSerreCoeff k e (j + 1) 0 q = eulerDeriv (eulerSerreCoeff k e j 0) q -
      ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q * eulerSerreCoeff k e j 0 q := (rfl)

/-- The positive-order coefficients follow the triangular recurrence. -/
@[simp] theorem eulerSerreCoeff_succ_succ (k : ℤ) (e : ℂ → ℂ) (j l : ℕ) (q : ℂ) :
    eulerSerreCoeff k e (j + 1) (l + 1) q =
      eulerDeriv (eulerSerreCoeff k e j (l + 1)) q + eulerSerreCoeff k e j l q -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q *
          eulerSerreCoeff k e j (l + 1) q := (rfl)

/-- Coefficients above the triangular diagonal vanish. -/
theorem eulerSerreCoeff_of_lt (k : ℤ) (e : ℂ → ℂ) {j l : ℕ} (h : j < l) :
    eulerSerreCoeff k e j l = 0 := by
  induction j generalizing l with
  | zero => cases l <;> simp_all
  | succ j ih =>
      cases l with
      | zero => omega
      | succ l =>
          ext q
          rw [eulerSerreCoeff_succ_succ, ih (by omega), ih (by omega)]
          simp [eulerDeriv_apply]

/-- The coefficient of the top Euler derivative is one. -/
@[simp] theorem eulerSerreCoeff_diag (k : ℤ) (e : ℂ → ℂ) (j : ℕ) :
    eulerSerreCoeff k e j j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      ext q
      rw [eulerSerreCoeff_succ_succ,
        eulerSerreCoeff_of_lt k e (Nat.lt_succ_self j), ih]
      simp [eulerDeriv_apply]

/-- The coefficient functions are analytic wherever the cusp Eisenstein function is analytic. -/
theorem eulerSerreCoeff_analyticAt (k : ℤ) {e : ℂ → ℂ} {q : ℂ}
    (he : AnalyticAt ℂ e q) (j l : ℕ) : AnalyticAt ℂ (eulerSerreCoeff k e j l) q := by
  induction j generalizing l with
  | zero => cases l <;> exact analyticAt_const
  | succ j ih =>
      cases l with
      | zero =>
          have hfun : eulerSerreCoeff k e (j + 1) 0 = fun z =>
              eulerDeriv (eulerSerreCoeff k e j 0) z -
                ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e z *
                  eulerSerreCoeff k e j 0 z := by
            funext z
            exact eulerSerreCoeff_succ_zero k e j z
          rw [hfun]
          exact (eulerDeriv_analyticAt (ih 0)).sub
            ((analyticAt_const.mul he).mul (ih 0))
      | succ l =>
          have hfun : eulerSerreCoeff k e (j + 1) (l + 1) = fun z =>
              eulerDeriv (eulerSerreCoeff k e j (l + 1)) z +
                eulerSerreCoeff k e j l z -
                  ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e z *
                    eulerSerreCoeff k e j (l + 1) z := by
            funext z
            exact eulerSerreCoeff_succ_succ k e j l z
          rw [hfun]
          exact ((eulerDeriv_analyticAt (ih (l + 1))).add (ih l)).sub
            ((analyticAt_const.mul he).mul (ih (l + 1)))

private lemma triangular_step_sum (a d t : ℕ → ℂ) (j : ℕ) (hd : d (j + 1) = 0) :
    (∑ l ∈ Finset.range (j + 1), (d l * t l + a l * t (l + 1))) =
      d 0 * t 0 + ∑ l ∈ Finset.range (j + 1),
        (d (l + 1) + a l) * t (l + 1) := by
  rw [Finset.sum_add_distrib]
  have hfirst : (∑ l ∈ Finset.range (j + 1), d l * t l) =
      d 0 * t 0 + ∑ l ∈ Finset.range (j + 1), d (l + 1) * t (l + 1) := by
    rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ, hd]
    simp only [zero_mul, add_zero]
    ring
  rw [hfirst, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

private lemma eulerDeriv_sum_coeff (k : ℤ) {e y : ℂ → ℂ} {q : ℂ}
    (he : AnalyticAt ℂ e q) (hy : AnalyticAt ℂ y q) (j : ℕ) :
    eulerDeriv (fun z => ∑ l ∈ Finset.range (j + 1),
      eulerSerreCoeff k e j l z * (eulerDeriv^[l]) y z) q =
      ∑ l ∈ Finset.range (j + 1),
        (eulerDeriv (eulerSerreCoeff k e j l) q * (eulerDeriv^[l]) y q +
          eulerSerreCoeff k e j l q * (eulerDeriv^[l + 1]) y q) := by
  have hterm (l : ℕ) :
      eulerDeriv (fun z => eulerSerreCoeff k e j l z * (eulerDeriv^[l]) y z) q =
        eulerDeriv (eulerSerreCoeff k e j l) q * (eulerDeriv^[l]) y q +
          eulerSerreCoeff k e j l q * (eulerDeriv^[l + 1]) y q := by
    rw [eulerDeriv_apply]
    -- Expose the Pi product so the native derivative product rule applies.
    change q * deriv (eulerSerreCoeff k e j l * (eulerDeriv^[l]) y) q = _
    rw [deriv_mul (eulerSerreCoeff_analyticAt k he j l).differentiableAt
      (eulerDeriv_iterate_analyticAt hy l).differentiableAt]
    have hsucc : q * deriv ((eulerDeriv^[l]) y) q = (eulerDeriv^[l + 1]) y q := by
      rw [← eulerDeriv_apply]
      rw [show l + 1 = Nat.succ l by omega, Function.iterate_succ_apply']
    calc
      q * (deriv (eulerSerreCoeff k e j l) q * (eulerDeriv^[l]) y q +
          eulerSerreCoeff k e j l q * deriv ((eulerDeriv^[l]) y) q) =
          (q * deriv (eulerSerreCoeff k e j l) q) * (eulerDeriv^[l]) y q +
            eulerSerreCoeff k e j l q *
              (q * deriv ((eulerDeriv^[l]) y) q) := by ring
      _ = _ := by rw [hsucc, eulerDeriv_apply]
  rw [eulerDeriv_apply]
  rw [deriv_fun_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simpa only [eulerDeriv_apply] using hterm l
  · intro l _
    exact ((eulerSerreCoeff_analyticAt k he j l).mul
      (eulerDeriv_iterate_analyticAt hy l)).differentiableAt

/-- The two coefficient recurrence equations assemble the next triangular row. -/
private theorem eulerSerreCoeff_step_sum (k : ℤ) (e : ℂ → ℂ) (j : ℕ) (q : ℂ)
    (t : ℕ → ℂ) :
    (eulerDeriv (eulerSerreCoeff k e j 0) q -
      ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q * eulerSerreCoeff k e j 0 q) * t 0 +
      ∑ l ∈ Finset.range (j + 1),
        (eulerDeriv (eulerSerreCoeff k e j (l + 1)) q -
          ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q *
            eulerSerreCoeff k e j (l + 1) q + eulerSerreCoeff k e j l q) * t (l + 1) =
        ∑ l ∈ Finset.range (j + 2), eulerSerreCoeff k e (j + 1) l q * t l := by
  conv_rhs => rw [Finset.sum_range_succ']
  rw [eulerSerreCoeff_succ_zero]
  have hterms : (∑ l ∈ Finset.range (j + 1),
      (eulerDeriv (eulerSerreCoeff k e j (l + 1)) q -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q *
          eulerSerreCoeff k e j (l + 1) q + eulerSerreCoeff k e j l q) * t (l + 1)) =
      ∑ l ∈ Finset.range (j + 1), eulerSerreCoeff k e (j + 1) (l + 1) q * t (l + 1) := by
    apply Finset.sum_congr rfl
    intro l _
    rw [eulerSerreCoeff_succ_succ]
    ring
  rw [hterms]
  ring

/-- The unitriangular Euler expansion on an open domain of analyticity. -/
theorem eulerSerreIter_eq_sum_on {U : Set ℂ} (hU : IsOpen U) (k : ℤ) {e y : ℂ → ℂ}
    (he : ∀ q ∈ U, AnalyticAt ℂ e q) (hy : ∀ q ∈ U, AnalyticAt ℂ y q) : ∀ j,
    Set.EqOn (eulerSerreIter k e j y) (fun q => ∑ l ∈ Finset.range (j + 1),
      eulerSerreCoeff k e j l q * (eulerDeriv^[l]) y q) U := by
  intro j
  induction j with
  | zero =>
      intro q _
      simp
  | succ j ih =>
      intro q hq
      simp only [eulerSerreIter_succ]
      have hev := Filter.eventuallyEq_of_mem (hU.mem_nhds hq) ih
      rw [eulerDeriv_apply]
      rw [hev.deriv_eq]
      rw [← eulerDeriv_apply]
      rw [eulerDeriv_sum_coeff k (he q hq) (hy q hq)]
      rw [ih hq]
      let c : ℂ := ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q
      let a : ℕ → ℂ := fun l => eulerSerreCoeff k e j l q
      let d : ℕ → ℂ := fun l => eulerDeriv (eulerSerreCoeff k e j l) q - c * a l
      let t : ℕ → ℂ := fun l => (eulerDeriv^[l]) y q
      have hd : d (j + 1) = 0 := by
        dsimp [d, a]
        rw [eulerSerreCoeff_of_lt k e (Nat.lt_succ_self j)]
        simp [eulerDeriv_apply]
      have htri := triangular_step_sum a d t j hd
      simp_rw [Function.iterate_succ_apply]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hleft' :
          (∑ l ∈ Finset.range (j + 1), (eulerDeriv (eulerSerreCoeff k e j l) q *
            (eulerDeriv^[l]) y q + eulerSerreCoeff k e j l q * (eulerDeriv^[l]) (eulerDeriv y) q -
              ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q *
                (eulerSerreCoeff k e j l q * (eulerDeriv^[l]) y q))) =
            ∑ l ∈ Finset.range (j + 1), (d l * t l + a l * t (l + 1)) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [← Function.iterate_succ_apply]
        dsimp only [d, a, t, c]
        ring
      rw [hleft', htri]
      dsimp only [d, a, t, c]
      exact eulerSerreCoeff_step_sum k e j q (fun l => (eulerDeriv^[l]) y q)

/-- The indicial factor associated to `j` changing-weight Serre steps. -/
def serreIndicialFactor (k : ℤ) (j : ℕ) (X : ℂ) : ℂ :=
  ∏ t ∈ Finset.range j, (X - ((k + 2 * (t : ℤ) : ℤ) : ℂ) * 12⁻¹)

/-- The empty indicial product is one. -/
@[simp] theorem serreIndicialFactor_zero (k : ℤ) (X : ℂ) :
    serreIndicialFactor k 0 X = 1 := by simp [serreIndicialFactor]

/-- The next indicial factor appends the next changing weight. -/
theorem serreIndicialFactor_succ (k : ℤ) (j : ℕ) (X : ℂ) :
    serreIndicialFactor k (j + 1) X = serreIndicialFactor k j X *
      (X - ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹) := by
  simp only [serreIndicialFactor, Finset.prod_range_succ]

private lemma sum_shifted_coeff (a : ℕ → ℂ) (j : ℕ) (X : ℂ) (ha : a (j + 1) = 0) :
    (∑ l ∈ Finset.range (j + 1), a (l + 1) * X ^ (l + 1)) =
      (∑ l ∈ Finset.range (j + 1), a l * X ^ l) - a 0 := by
  calc
    (∑ l ∈ Finset.range (j + 1), a (l + 1) * X ^ (l + 1)) =
        ∑ l ∈ Finset.range j, a (l + 1) * X ^ (l + 1) := by
          rw [Finset.sum_range_succ, ha]
          simp
    _ = (∑ l ∈ Finset.range (j + 1), a l * X ^ l) - a 0 := by
      rw [Finset.sum_range_succ']
      ring

private lemma sum_coeff_step (a : ℕ → ℂ) (j : ℕ) (c X : ℂ) (ha : a (j + 1) = 0) :
    -c * a 0 + ∑ l ∈ Finset.range (j + 1), (a l - c * a (l + 1)) * X ^ (l + 1) =
      (∑ l ∈ Finset.range (j + 1), a l * X ^ l) * (X - c) := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  rw [sum_shifted_coeff a j X ha]
  have hfirst : (∑ x ∈ Finset.range (j + 1), a x * X ^ (x + 1)) =
      (∑ x ∈ Finset.range (j + 1), a x * X ^ x) * X := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [pow_succ]
    ring
  rw [hfirst]
  ring

/-- Algebraically, if an abstract coefficient function has value one at zero, its constant
triangular coefficients assemble to the product of the changing-weight indicial factors. -/
theorem eulerSerreCoeff_indicial (k : ℤ) {e : ℂ → ℂ} (he0 : e 0 = 1)
    (j : ℕ) (X : ℂ) :
    (∑ l ∈ Finset.range (j + 1), eulerSerreCoeff k e j l 0 * X ^ l) =
      serreIndicialFactor k j X := by
  induction j with
  | zero => simp [serreIndicialFactor]
  | succ j ih =>
      rw [serreIndicialFactor, Finset.prod_range_succ]
      rw [Finset.sum_range_succ']
      simp only [eulerSerreCoeff_succ_zero, eulerSerreCoeff_succ_succ,
        eulerDeriv_apply, zero_mul, zero_add, he0, mul_one, pow_zero]
      rw [add_comm]
      simp only [zero_sub]
      rw [show -( ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ *
          eulerSerreCoeff k e j 0 0) =
        -(((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹) *
          eulerSerreCoeff k e j 0 0 by ring]
      rw [sum_coeff_step (fun l => eulerSerreCoeff k e j l 0) j
        (((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹) X]
      · rw [ih, serreIndicialFactor]
      · exact congrFun (eulerSerreCoeff_of_lt k e (Nat.lt_succ_self j)) 0

/-- Coefficients of the monic Euler equation obtained after expanding a native
changing-weight Serre equation. -/
def eulerEquationCoeff (k : ℤ) (e : ℂ → ℂ) (b : ℕ → ℂ → ℂ)
    (s l : ℕ) (q : ℂ) : ℂ :=
  eulerSerreCoeff k e s l q +
    ∑ j ∈ Finset.range s, b j q * eulerSerreCoeff k e j l q

/-- The monic equation coefficient combines the top and lower iterates. -/
theorem eulerEquationCoeff_def (k : ℤ) (e : ℂ → ℂ) (b : ℕ → ℂ → ℂ)
    (s l : ℕ) (q : ℂ) : eulerEquationCoeff k e b s l q = eulerSerreCoeff k e s l q +
      ∑ j ∈ Finset.range s, b j q * eulerSerreCoeff k e j l q := (rfl)

/-- The transported Euler-equation coefficients are analytic wherever the native lower
coefficients and the cusp Eisenstein function are analytic. -/
theorem eulerEquationCoeff_analyticAt (k : ℤ) {e : ℂ → ℂ} {b : ℕ → ℂ → ℂ}
    {s l : ℕ} {q : ℂ} (he : AnalyticAt ℂ e q)
    (hb : ∀ j < s, AnalyticAt ℂ (b j) q) :
    AnalyticAt ℂ (eulerEquationCoeff k e b s l) q := by
  -- View the pointwise coefficient formula as a function before applying analyticity.
  change AnalyticAt ℂ (fun z => eulerSerreCoeff k e s l z +
    ∑ j ∈ Finset.range s, b j z * eulerSerreCoeff k e j l z) q
  exact (eulerSerreCoeff_analyticAt k he s l).add
    ((Finset.range s).analyticAt_fun_sum fun j hj =>
      (hb j (by simpa using hj)).mul (eulerSerreCoeff_analyticAt k he j l))

/-- The transported coefficient of the top Euler derivative is one. -/
@[simp] theorem eulerEquationCoeff_top (k : ℤ) (e : ℂ → ℂ) (b : ℕ → ℂ → ℂ) (s : ℕ) (q : ℂ) :
    eulerEquationCoeff k e b s s q = 1 := by
  rw [eulerEquationCoeff_def, congrFun (eulerSerreCoeff_diag k e s) q]
  simp only [Pi.one_apply]
  have hzero : (∑ j ∈ Finset.range s,
      b j q * eulerSerreCoeff k e j s q) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [eulerSerreCoeff_of_lt k e]
    · simp
    · simpa using hj
  rw [hzero, add_zero]

private lemma sum_eulerSerreCoeff_extend (k : ℤ) (e : ℂ → ℂ) {j s : ℕ}
    (hjs : j ≤ s) (q : ℂ) (t : ℕ → ℂ) :
    (∑ l ∈ Finset.range (s + 1), eulerSerreCoeff k e j l q * t l) =
      ∑ l ∈ Finset.range (j + 1), eulerSerreCoeff k e j l q * t l := by
  apply (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hjs 1)) ?_).symm
  intro l hls hlj
  rw [eulerSerreCoeff_of_lt k e]
  · simp
  · simp only [Finset.mem_range] at hls hlj
    omega

/-- Expanding the equation coefficients commutes with any finite weighted column sum. -/
private theorem sum_eulerEquationCoeff_mul (k : ℤ) (e : ℂ → ℂ) (b : ℕ → ℂ → ℂ)
    (s : ℕ) (q : ℂ) (t : ℕ → ℂ) :
    (∑ l ∈ Finset.range (s + 1), eulerEquationCoeff k e b s l q * t l) =
      (∑ l ∈ Finset.range (s + 1), eulerSerreCoeff k e s l q * t l) +
        ∑ j ∈ Finset.range s, b j q * ∑ l ∈ Finset.range (j + 1),
          eulerSerreCoeff k e j l q * t l := by
  simp only [eulerEquationCoeff_def, add_mul, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  rw [sum_eulerSerreCoeff_extend k e (Nat.le_of_lt (Finset.mem_range.mp hj)) q t]

/-- The exact monic Euler equation on an open domain of analyticity. -/
theorem eulerEquation_eq_sum_on {U : Set ℂ} (hU : IsOpen U) (k : ℤ) {e y : ℂ → ℂ}
    (b : ℕ → ℂ → ℂ) (he : ∀ q ∈ U, AnalyticAt ℂ e q)
    (hy : ∀ q ∈ U, AnalyticAt ℂ y q) (s : ℕ) :
    Set.EqOn (fun q => eulerSerreIter k e s y q +
      ∑ j ∈ Finset.range s, b j q * eulerSerreIter k e j y q)
      (fun q => ∑ l ∈ Finset.range (s + 1),
        eulerEquationCoeff k e b s l q * (eulerDeriv^[l]) y q) U := by
  intro q hq
  have hexpand := eulerSerreIter_eq_sum_on hU k he hy
  have hpoint (j : ℕ) : eulerSerreIter k e j y q =
      ∑ l ∈ Finset.range (j + 1),
        eulerSerreCoeff k e j l q * (eulerDeriv^[l]) y q := hexpand j hq
  change eulerSerreIter k e s y q +
    ∑ j ∈ Finset.range s, b j q * eulerSerreIter k e j y q =
      ∑ l ∈ Finset.range (s + 1),
        eulerEquationCoeff k e b s l q * (eulerDeriv^[l]) y q
  rw [sum_eulerEquationCoeff_mul k e b s q (fun l => (eulerDeriv^[l]) y q)]
  rw [← hpoint s]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← hpoint j]

/-- A native monic changing-weight equation transports to the corresponding monic Euler
equation on the cusp chart. -/
theorem eqOn_zero_sum_eulerEquationCoeff_of_eqOn_zero {U : Set ℂ} (hU : IsOpen U)
    (k : ℤ) {e y : ℂ → ℂ}
    (b : ℕ → ℂ → ℂ) (he : ∀ q ∈ U, AnalyticAt ℂ e q)
    (hy : ∀ q ∈ U, AnalyticAt ℂ y q) (s : ℕ)
    (hEq : Set.EqOn (fun q => eulerSerreIter k e s y q +
      ∑ j ∈ Finset.range s, b j q * eulerSerreIter k e j y q) 0 U) :
    Set.EqOn (fun q => ∑ l ∈ Finset.range (s + 1),
      eulerEquationCoeff k e b s l q * (eulerDeriv^[l]) y q) 0 U := by
  intro q hq
  rw [← eulerEquation_eq_sum_on hU k b he hy s hq]
  exact hEq hq

/-- A fixed-order monic equation for changing-weight Serre jets transports through the
principal-log lift. Only jets through the equation order and preceding steps are required. -/
theorem eqOn_zero_sum_eulerEquationCoeff_of_eqOn_log {U : Set ℂ} (hU : IsOpen U)
    (hslit : U ⊆ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    (k : ℤ) (f : ℍ → ℂ) (J : ℕ → ℍ → ℂ) (s : ℕ)
    (hJ : ∀ j ≤ s, ∀ q ∈ U,
      AnalyticAt ℂ (J j ∘ UpperHalfPlane.ofComplex) (τ q : ℂ))
    (hJ0 : J 0 = f) (hJstep : ∀ j < s,
      J (j + 1) = serreDerivative (k + 2 * (j : ℤ)) (J j))
    (b : ℕ → ℂ → ℂ)
    (hEq : Set.EqOn (fun q => J s (τ q) +
      ∑ j ∈ Finset.range s, b j q * J j (τ q)) 0 U) :
    Set.EqOn (fun q => ∑ l ∈ Finset.range (s + 1),
      eulerEquationCoeff k e2CuspExtension b s l q *
        (eulerDeriv^[l]) (f ∘ τ) q) 0 U := by
  have hjets := serreJets_comp_eqOn_eulerSerreIter_of_eqOn_log_le hU hslit hτ k f J s
    (fun j hj q hq => (hJ j (Nat.le_of_lt hj) q hq).differentiableAt) hJ0 hJstep
  have he2 := e2CuspExtension_eqOn_of_eqOn_log hτ
  have he : ∀ q ∈ U, AnalyticAt ℂ e2CuspExtension q := fun q hq =>
    (analyticAt_comp_of_eqOn_log hU hq (hslit hq) hτ
      ((UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).analyticAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (τ q).im_pos))).congr
          (Filter.eventuallyEq_of_mem (hU.mem_nhds hq) he2).symm
  have hy : ∀ q ∈ U, AnalyticAt ℂ (f ∘ τ) q := by
    intro q hq
    apply analyticAt_comp_of_eqOn_log hU hq (hslit hq) hτ
    simpa [hJ0] using hJ 0 (Nat.zero_le s) q hq
  apply eqOn_zero_sum_eulerEquationCoeff_of_eqOn_zero hU k b he hy s
  intro q hq
  change eulerSerreIter k e2CuspExtension s (f ∘ τ) q +
    ∑ j ∈ Finset.range s, b j q * eulerSerreIter k e2CuspExtension j (f ∘ τ) q = 0
  rw [← hjets s le_rfl hq]
  have hsum : (∑ j ∈ Finset.range s, b j q * eulerSerreIter k e2CuspExtension j (f ∘ τ) q) =
      ∑ j ∈ Finset.range s, b j q * J j (τ q) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hjets j (Nat.le_of_lt (Finset.mem_range.mp hj)) hq]
    simp only [Function.comp_apply]
  rw [hsum]
  exact hEq hq

/-- Algebraic identity for the Euler-form indicial polynomial of an abstract normalized
coefficient function. -/
theorem eulerEquationCoeff_indicial (k : ℤ) {e : ℂ → ℂ} (he0 : e 0 = 1)
    (b : ℕ → ℂ → ℂ) (s : ℕ) (X : ℂ) :
    (∑ l ∈ Finset.range (s + 1), eulerEquationCoeff k e b s l 0 * X ^ l) =
      serreIndicialFactor k s X +
        ∑ j ∈ Finset.range s, b j 0 * serreIndicialFactor k j X := by
  rw [sum_eulerEquationCoeff_mul k e b s 0 (fun l => X ^ l)]
  rw [eulerSerreCoeff_indicial k he0]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [eulerSerreCoeff_indicial k he0]

/-- The order-three, weight-zero changing-weight indicial factor. -/
theorem serreIndicialFactor_zero_three (X : ℂ) :
    serreIndicialFactor 0 3 X = X * (X - 6⁻¹) * (X - 3⁻¹) := by
  norm_num [serreIndicialFactor, Finset.prod_range_succ]

/-- For weight zero, order three and vanishing lower coefficients, the Euler-form indicial
polynomial has roots `0`, `1/6`, and `1/3`. -/
theorem eulerEquationCoeff_indicial_zero_three (X : ℂ) :
    (∑ l ∈ Finset.range 4,
      eulerEquationCoeff 0 e2CuspExtension (fun _ _ => 0) 3 l 0 * X ^ l) =
      X * (X - 6⁻¹) * (X - 3⁻¹) := by
  simpa [serreIndicialFactor_zero_three] using
    (eulerEquationCoeff_indicial (k := 0) e2CuspExtension_zero (fun _ _ => 0) 3 X)

end TauCeti.ModularCovariantDifferentialEquations
