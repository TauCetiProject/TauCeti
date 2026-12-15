/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

/-!
# Higher-order Euler transport for modular differential equations

This file transports changing-weight Serre iterates through the principal logarithm at the
width-one cusp.  It records the triangular Euler coefficients, their constant indicial
polynomials, and the conversion from Euler iterates to ordinary derivatives.

The results are coordinate identities for actual functions.  They do not assert existence of
formal or convergent Frobenius solutions and do not impose a global modular transformation law.
-/

public section
noncomputable section

open scoped BigOperators
open UpperHalfPlane Derivative EisensteinSeries ModularForm

namespace TauCeti.ModularCovariantDifferentialEquations

/-- The Euler derivative `q d/dq` of an actual complex function. -/
@[expose] public def eulerDeriv (f : ℂ → ℂ) : ℂ → ℂ := fun q => q * deriv f q

/-- The cusp-coordinate version of changing-weight Serre iteration. -/
@[expose] public def eulerSerreIter (k : ℤ) (e : ℂ → ℂ) : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, y => y
  | j + 1, y => fun q =>
      eulerDeriv (eulerSerreIter k e j y) q -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q * eulerSerreIter k e j y q

private lemma eventuallyEq_of_eqOn_open {U : Set ℂ} (hU : IsOpen U) {q : ℂ} (hq : q ∈ U)
    {f g : ℂ → ℂ} (hfg : Set.EqOn f g U) : f =ᶠ[nhds q] g := by
  filter_upwards [hU.mem_nhds hq] with z hz
  exact hfg hz

private lemma comp_principalLogLift_eventuallyEq {U : Set ℂ} (hU : IsOpen U)
    {q : ℂ} (hq : q ∈ U) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U) (F : ℍ → ℂ) :
    (F ∘ τ) =ᶠ[nhds q] fun z =>
      (F ∘ UpperHalfPlane.ofComplex) (Complex.log z / (2 * Real.pi * Complex.I)) := by
  apply eventuallyEq_of_eqOn_open hU hq
  intro z hz
  change F (τ z) = F (UpperHalfPlane.ofComplex
    (Complex.log z / (2 * Real.pi * Complex.I)))
  rw [← show (τ z : ℂ) = Complex.log z / (2 * Real.pi * Complex.I) from hτ hz]
  simp

/-- The genuine width-one cusp extension of the normalized weight-two Eisenstein series. -/
@[expose] public def e2CuspExtension : ℂ → ℂ :=
  Function.Periodic.cuspFunction 1 (E2 ∘ UpperHalfPlane.ofComplex)

/-- The genuine cusp extension of `E₂` is analytic at the cusp. -/
theorem e2CuspExtension_analyticAt : AnalyticAt ℂ e2CuspExtension 0 := by
  simpa [e2CuspExtension, UpperHalfPlane.cuspFunction] using
    (_root_.UpperHalfPlane.analyticAt_cuspFunction_zero (f := E2) one_pos
      E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2)

/-- The value of the genuine cusp extension of `E₂` at the cusp is its constant term, one. -/
@[simp]
theorem e2CuspExtension_zero : e2CuspExtension 0 = 1 := by
  have hvalue : UpperHalfPlane.valueAtInfty E2 = 1 :=
    tendsto_E2_atImInfty.limUnder_eq
  calc
    e2CuspExtension 0 = UpperHalfPlane.valueAtInfty E2 := by
      simpa [e2CuspExtension, UpperHalfPlane.cuspFunction] using
        (_root_.UpperHalfPlane.cuspFunction_apply_zero (f := E2) one_pos
          e2CuspExtension_analyticAt E2_periodic)
    _ = 1 := hvalue

/-- On a principal-log cusp chart, the genuine cusp extension of `E₂` agrees with the
upper-half-plane Eisenstein series. -/
theorem e2CuspExtension_eqOn_principalLogLift {U : Set ℂ}
    (hslit : U ⊆ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U) :
    Set.EqOn e2CuspExtension (E2 ∘ τ) U := by
  intro q hq
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero (hslit hq)
  rw [e2CuspExtension, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0]
  have hinv : Function.Periodic.invQParam 1 q = (τ q : ℂ) := by
    calc
      Function.Periodic.invQParam 1 q =
          Complex.log q / (2 * Real.pi * Complex.I) := by
        simp [Function.Periodic.invQParam, div_eq_mul_inv]
        ring
      _ = (τ q : ℂ) := (hτ hq).symm
  change E2 (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = E2 (τ q)
  rw [hinv]
  simp

/-- On the chosen principal-log branch, the normalized derivative on the upper half-plane is
the Euler derivative in the width-one cusp coordinate. -/
theorem eulerDeriv_comp_principalLogLift {U : Set ℂ} (hU : IsOpen U) {q : ℂ} (hq : q ∈ U)
    (hqslit : q ∈ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    {F : ℍ → ℂ} (hF : DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im}) :
    eulerDeriv (F ∘ τ) q = D F (τ q) := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hqslit
  have hτq : (τ q : ℂ) = Complex.log q / c := by simpa [c] using hτ hq
  have hlocal : (F ∘ τ) =ᶠ[nhds q]
      fun z => (F ∘ UpperHalfPlane.ofComplex) (Complex.log z / c) := by
    simpa [c] using comp_principalLogLift_eventuallyEq hU hq hτ F
  have houter := (hF.differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (τ q).im_pos)).hasDerivAt
  have houter' : HasDerivAt (F ∘ UpperHalfPlane.ofComplex)
      (deriv (F ∘ UpperHalfPlane.ofComplex) (τ q : ℂ)) (Complex.log q / c) := by
    simpa [hτq] using houter
  have hinner : HasDerivAt (fun z => Complex.log z / c) (q⁻¹ / c) q :=
    (Complex.hasDerivAt_log hqslit).div_const c
  change q * deriv (F ∘ τ) q = D F (τ q)
  rw [hlocal.deriv_eq]
  change q * deriv ((F ∘ UpperHalfPlane.ofComplex) ∘ fun z => Complex.log z / c) q = _
  rw [(houter'.comp q hinner).deriv]
  change q * (deriv (F ∘ UpperHalfPlane.ofComplex) (τ q : ℂ) * (q⁻¹ / c)) =
    c⁻¹ * deriv (F ∘ UpperHalfPlane.ofComplex) (τ q : ℂ)
  field_simp [hq0, hc]

/-- Holomorphic functions on the upper half-plane remain analytic after composition with the
chosen principal-log cusp chart. -/
theorem analyticAt_comp_principalLogLift {U : Set ℂ} (hU : IsOpen U) {q : ℂ} (hq : q ∈ U)
    (hqslit : q ∈ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    {F : ℍ → ℂ} (hF : DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im}) :
    AnalyticAt ℂ (F ∘ τ) q := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hτq : (τ q : ℂ) = Complex.log q / c := by simpa [c] using hτ hq
  have hlocal : (F ∘ τ) =ᶠ[nhds q]
      fun z => (F ∘ UpperHalfPlane.ofComplex) (Complex.log z / c) := by
    simpa [c] using comp_principalLogLift_eventuallyEq hU hq hτ F
  have houter : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ q : ℂ) :=
    hF.analyticAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (τ q).im_pos)
  have hlogDiff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun z hz =>
    (Complex.differentiableAt_log hz).differentiableWithinAt
  have hlog : AnalyticAt ℂ Complex.log q :=
    hlogDiff.analyticAt (Complex.isOpen_slitPlane.mem_nhds hqslit)
  have hinner : AnalyticAt ℂ (fun z => Complex.log z / c) q := hlog.div_const
  exact (houter.comp_of_eq hinner hτq.symm).congr hlocal.symm

/-- Actual changing-weight Serre jets transport to the corresponding Euler--Serre iterates on
the chosen principal-log cusp chart. -/
theorem serreJets_comp_principalLogLift {U : Set ℂ} (hU : IsOpen U)
    (hslit : U ⊆ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    (k : ℤ) (f : ℍ → ℂ) (J : ℕ → ℍ → ℂ)
    (hJ : ∀ j, DifferentiableOn ℂ (J j ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im})
    (hJ0 : J 0 = f) (hJstep : ∀ j,
      J (j + 1) = serreDerivative (k + 2 * (j : ℤ)) (J j)) :
    ∀ j, Set.EqOn (J j ∘ τ)
      (eulerSerreIter k e2CuspExtension j (f ∘ τ)) U := by
  have he2 := e2CuspExtension_eqOn_principalLogLift hslit hτ
  intro j
  induction j with
  | zero =>
      intro q _
      simp [eulerSerreIter, hJ0]
  | succ j ih =>
      intro q hq
      rw [hJstep j]
      simp only [Function.comp_apply, serreDerivative_apply, eulerSerreIter]
      rw [← eulerDeriv_comp_principalLogLift hU hq (hslit hq) hτ (hJ j)]
      have hev := eventuallyEq_of_eqOn_open hU hq ih
      unfold eulerDeriv
      rw [hev.deriv_eq]
      have hiq : J j (τ q) = eulerSerreIter k e2CuspExtension j (f ∘ τ) q := by
        simpa only [Function.comp_apply] using ih hq
      have he2q : E2 (τ q) = e2CuspExtension q := by
        simpa only [Function.comp_apply] using (he2 hq).symm
      rw [hiq, he2q]
      push_cast
      ring

/-- Coefficients of the triangular expansion of a cusp-coordinate Serre iterate in Euler
derivatives. -/
@[expose] public def eulerSerreCoeff (k : ℤ) (e : ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => fun q =>
      eulerDeriv (eulerSerreCoeff k e j 0) q -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q * eulerSerreCoeff k e j 0 q
  | j + 1, l + 1 => fun q =>
      eulerDeriv (eulerSerreCoeff k e j (l + 1)) q + eulerSerreCoeff k e j l q -
        ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q * eulerSerreCoeff k e j (l + 1) q

private theorem eulerSerreCoeff_of_lt (k : ℤ) (e : ℂ → ℂ) {j l : ℕ} (h : j < l) :
    eulerSerreCoeff k e j l = 0 := by
  induction j generalizing l with
  | zero => cases l <;> simp_all [eulerSerreCoeff]
  | succ j ih =>
      cases l with
      | zero => omega
      | succ l =>
          simp only [eulerSerreCoeff]
          rw [ih (by omega), ih (by omega)]
          ext q
          simp [eulerDeriv]

/-- The coefficient of the top Euler derivative is one. -/
theorem eulerSerreCoeff_diag (k : ℤ) (e : ℂ → ℂ) (j : ℕ) :
    eulerSerreCoeff k e j j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [eulerSerreCoeff]
      rw [eulerSerreCoeff_of_lt k e (Nat.lt_succ_self j), ih]
      ext q
      simp [eulerDeriv]

/-- The coefficient functions are analytic wherever the cusp Eisenstein function is analytic. -/
theorem eulerSerreCoeff_analyticAt (k : ℤ) {e : ℂ → ℂ} {q : ℂ}
    (he : AnalyticAt ℂ e q) (j l : ℕ) : AnalyticAt ℂ (eulerSerreCoeff k e j l) q := by
  induction j generalizing l with
  | zero => cases l <;> exact analyticAt_const
  | succ j ih =>
      cases l with
      | zero =>
          exact ((analyticAt_id.mul (ih 0).deriv).sub
            ((analyticAt_const.mul he).mul (ih 0)))
      | succ l =>
          exact (((analyticAt_id.mul (ih (l + 1)).deriv).add (ih l)).sub
            ((analyticAt_const.mul he).mul (ih (l + 1))))

private theorem eulerDeriv_analyticAt {f : ℂ → ℂ} {q : ℂ} (hf : AnalyticAt ℂ f q) :
    AnalyticAt ℂ (eulerDeriv f) q :=
  analyticAt_id.mul hf.deriv

private theorem eulerDeriv_iterate_analyticAt {f : ℂ → ℂ} {q : ℂ}
    (hf : AnalyticAt ℂ f q) (j : ℕ) : AnalyticAt ℂ ((eulerDeriv^[j]) f) q := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact eulerDeriv_analyticAt ih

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
    change q * deriv (eulerSerreCoeff k e j l * (eulerDeriv^[l]) y) q = _
    rw [deriv_mul (eulerSerreCoeff_analyticAt k he j l).differentiableAt
      (eulerDeriv_iterate_analyticAt hy l).differentiableAt]
    have hsucc : q * deriv ((eulerDeriv^[l]) y) q = (eulerDeriv^[l + 1]) y q := by
      change eulerDeriv ((eulerDeriv^[l]) y) q = _
      rw [show l + 1 = Nat.succ l by omega, Function.iterate_succ_apply']
    calc
      q * (deriv (eulerSerreCoeff k e j l) q * (eulerDeriv^[l]) y q +
          eulerSerreCoeff k e j l q * deriv ((eulerDeriv^[l]) y) q) =
          (q * deriv (eulerSerreCoeff k e j l) q) * (eulerDeriv^[l]) y q +
            eulerSerreCoeff k e j l q *
              (q * deriv ((eulerDeriv^[l]) y) q) := by ring
      _ = _ := by rw [hsucc]; rfl
  unfold eulerDeriv
  rw [deriv_fun_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact hterm l
  · intro l _
    exact ((eulerSerreCoeff_analyticAt k he j l).mul
      (eulerDeriv_iterate_analyticAt hy l)).differentiableAt

/-- The unitriangular Euler expansion on an open domain of analyticity. -/
theorem eulerSerreIter_eq_sum_on {U : Set ℂ} (hU : IsOpen U) (k : ℤ) {e y : ℂ → ℂ}
    (he : ∀ q ∈ U, AnalyticAt ℂ e q) (hy : ∀ q ∈ U, AnalyticAt ℂ y q) : ∀ j,
    Set.EqOn (eulerSerreIter k e j y) (fun q => ∑ l ∈ Finset.range (j + 1),
      eulerSerreCoeff k e j l q * (eulerDeriv^[l]) y q) U := by
  intro j
  induction j with
  | zero =>
      intro q _
      simp [eulerSerreIter, eulerSerreCoeff]
  | succ j ih =>
      intro q hq
      simp only [eulerSerreIter]
      have hev := eventuallyEq_of_eqOn_open hU hq ih
      change q * deriv (eulerSerreIter k e j y) q - _ = _
      rw [hev.deriv_eq]
      change eulerDeriv (fun z => ∑ l ∈ Finset.range (j + 1),
          eulerSerreCoeff k e j l z * (eulerDeriv^[l]) y z) q - _ = _
      rw [eulerDeriv_sum_coeff k (he q hq) (hy q hq)]
      rw [ih hq]
      let c : ℂ := ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q
      let a : ℕ → ℂ := fun l => eulerSerreCoeff k e j l q
      let d : ℕ → ℂ := fun l => eulerDeriv (eulerSerreCoeff k e j l) q - c * a l
      let t : ℕ → ℂ := fun l => (eulerDeriv^[l]) y q
      have hd : d (j + 1) = 0 := by
        dsimp [d, a]
        rw [eulerSerreCoeff_of_lt k e (Nat.lt_succ_self j)]
        simp [eulerDeriv]
      have htri := triangular_step_sum a d t j hd
      simp_rw [Function.iterate_succ_apply]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hleft :
          (∑ l ∈ Finset.range (j + 1), (eulerDeriv (eulerSerreCoeff k e j l) q * t l +
            a l * t (l + 1) - c * (a l * t l))) = ∑ l ∈ Finset.range (j + 1),
              (d l * t l + a l * t (l + 1)) := by
        apply Finset.sum_congr rfl
        intro l _
        dsimp [d]
        ring
      have hleft' :
          (∑ l ∈ Finset.range (j + 1), (eulerDeriv (eulerSerreCoeff k e j l) q *
            (eulerDeriv^[l]) y q + eulerSerreCoeff k e j l q * (eulerDeriv^[l]) (eulerDeriv y) q -
              ((k + 2 * (j : ℤ) : ℤ) : ℂ) * 12⁻¹ * e q *
                (eulerSerreCoeff k e j l q * (eulerDeriv^[l]) y q))) =
            ∑ l ∈ Finset.range (j + 1), (d l * t l + a l * t (l + 1)) := by
        simpa only [a, t, c, Function.iterate_succ_apply] using hleft
      rw [hleft', htri]
      simp [a, d, t, c, eulerSerreCoeff, Finset.sum_range_succ']; ring_nf

/-- The cusp-coordinate changing-weight iterate has a unitriangular expansion in Euler
derivatives. -/
theorem eulerSerreIter_eq_sum (k : ℤ) {e y : ℂ → ℂ}
    (he : ∀ q, AnalyticAt ℂ e q) (hy : ∀ q, AnalyticAt ℂ y q) :
    ∀ j, eulerSerreIter k e j y = fun q =>
      ∑ l ∈ Finset.range (j + 1),
        eulerSerreCoeff k e j l q * (eulerDeriv^[l]) y q := by
  intro j
  funext q
  exact eulerSerreIter_eq_sum_on isOpen_univ k (fun z _ => he z) (fun z _ => hy z) j
    (Set.mem_univ q)

/-- The indicial factor associated to `j` changing-weight Serre steps. -/
@[expose] public def serreIndicialFactor (k : ℤ) (j : ℕ) (X : ℂ) : ℂ :=
  ∏ t ∈ Finset.range j, (X - ((k + 2 * (t : ℤ) : ℤ) : ℂ) * 12⁻¹)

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
  | zero => simp [eulerSerreCoeff, serreIndicialFactor]
  | succ j ih =>
      rw [serreIndicialFactor, Finset.prod_range_succ]
      rw [Finset.sum_range_succ']
      simp only [eulerSerreCoeff, eulerDeriv, zero_mul, zero_add, he0, mul_one, pow_zero]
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
@[expose] public def eulerEquationCoeff (k : ℤ) (e : ℂ → ℂ) (b : ℕ → ℂ → ℂ)
    (s l : ℕ) (q : ℂ) : ℂ :=
  eulerSerreCoeff k e s l q +
    ∑ j ∈ Finset.range s, b j q * eulerSerreCoeff k e j l q

/-- The transported Euler-equation coefficients are analytic wherever the native lower
coefficients and the cusp Eisenstein function are analytic. -/
theorem eulerEquationCoeff_analyticAt (k : ℤ) {e : ℂ → ℂ} {b : ℕ → ℂ → ℂ}
    {s l : ℕ} {q : ℂ} (he : AnalyticAt ℂ e q)
    (hb : ∀ j < s, AnalyticAt ℂ (b j) q) :
    AnalyticAt ℂ (eulerEquationCoeff k e b s l) q := by
  change AnalyticAt ℂ (fun z => eulerSerreCoeff k e s l z +
    ∑ j ∈ Finset.range s, b j z * eulerSerreCoeff k e j l z) q
  exact (eulerSerreCoeff_analyticAt k he s l).add
    ((Finset.range s).analyticAt_fun_sum fun j hj =>
      (hb j (by simpa using hj)).mul (eulerSerreCoeff_analyticAt k he j l))

/-- The transported coefficient of the top Euler derivative is one. -/
theorem eulerEquationCoeff_top (k : ℤ) (e : ℂ → ℂ) (b : ℕ → ℂ → ℂ) (s : ℕ) (q : ℂ) :
    eulerEquationCoeff k e b s s q = 1 := by
  rw [eulerEquationCoeff, congrFun (eulerSerreCoeff_diag k e s) q]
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

/-- The exact monic Euler equation on an open domain of analyticity. -/
theorem eulerEquation_eq_sum_on {U : Set ℂ} (hU : IsOpen U) (k : ℤ) {e y : ℂ → ℂ}
    (b : ℕ → ℂ → ℂ) (he : ∀ q ∈ U, AnalyticAt ℂ e q)
    (hy : ∀ q ∈ U, AnalyticAt ℂ y q) (s : ℕ) :
    Set.EqOn (fun q => eulerSerreIter k e s y q +
      ∑ j ∈ Finset.range s, b j q * eulerSerreIter k e j y q)
      (fun q => ∑ l ∈ Finset.range (s + 1),
        eulerEquationCoeff k e b s l q * (eulerDeriv^[l]) y q) U := by
  intro q hq
  change eulerSerreIter k e s y q +
    ∑ j ∈ Finset.range s, b j q * eulerSerreIter k e j y q = _
  have hexpand := eulerSerreIter_eq_sum_on hU k he hy
  rw [hexpand s hq]
  simp_rw [hexpand _ hq]
  simp only [eulerEquationCoeff, add_mul, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  rw [sum_eulerSerreCoeff_extend k e (Nat.le_of_lt (Finset.mem_range.mp hj)) q
    (fun l => (eulerDeriv^[l]) y q)]

/-- A native monic changing-weight equation transports to the corresponding monic Euler
equation on the cusp chart. -/
theorem nativeEquation_transport_on {U : Set ℂ} (hU : IsOpen U) (k : ℤ) {e y : ℂ → ℂ}
    (b : ℕ → ℂ → ℂ) (he : ∀ q ∈ U, AnalyticAt ℂ e q)
    (hy : ∀ q ∈ U, AnalyticAt ℂ y q) (s : ℕ)
    (hEq : Set.EqOn (fun q => eulerSerreIter k e s y q +
      ∑ j ∈ Finset.range s, b j q * eulerSerreIter k e j y q) 0 U) :
    Set.EqOn (fun q => ∑ l ∈ Finset.range (s + 1),
      eulerEquationCoeff k e b s l q * (eulerDeriv^[l]) y q) 0 U := by
  intro q hq
  rw [← eulerEquation_eq_sum_on hU k b he hy s hq]
  exact hEq hq

/-- An actual monic equation for changing-weight Serre jets transports through the chosen
principal-log lift to its monic Euler equation. -/
theorem serreJetEquation_comp_principalLogLift {U : Set ℂ} (hU : IsOpen U)
    (hslit : U ⊆ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    (k : ℤ) (f : ℍ → ℂ) (J : ℕ → ℍ → ℂ)
    (hJ : ∀ j, DifferentiableOn ℂ (J j ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im})
    (hJ0 : J 0 = f) (hJstep : ∀ j,
      J (j + 1) = serreDerivative (k + 2 * (j : ℤ)) (J j))
    (b : ℕ → ℂ → ℂ) (s : ℕ)
    (hEq : Set.EqOn (fun q => J s (τ q) +
      ∑ j ∈ Finset.range s, b j q * J j (τ q)) 0 U) :
    Set.EqOn (fun q => ∑ l ∈ Finset.range (s + 1),
      eulerEquationCoeff k e2CuspExtension b s l q *
        (eulerDeriv^[l]) (f ∘ τ) q) 0 U := by
  have hjets := serreJets_comp_principalLogLift hU hslit hτ k f J hJ hJ0 hJstep
  have he2 := e2CuspExtension_eqOn_principalLogLift hslit hτ
  have he : ∀ q ∈ U, AnalyticAt ℂ e2CuspExtension q := fun q hq =>
    (analyticAt_comp_principalLogLift hU hq (hslit hq) hτ
      (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable)).congr
        (eventuallyEq_of_eqOn_open hU hq he2).symm
  have hf : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im} := by
    simpa [hJ0] using hJ 0
  have hy : ∀ q ∈ U, AnalyticAt ℂ (f ∘ τ) q := fun q hq =>
    analyticAt_comp_principalLogLift hU hq (hslit hq) hτ hf
  apply nativeEquation_transport_on hU k b he hy s
  intro q hq
  change eulerSerreIter k e2CuspExtension s (f ∘ τ) q +
    ∑ j ∈ Finset.range s, b j q * eulerSerreIter k e2CuspExtension j (f ∘ τ) q = 0
  rw [← hjets s hq]
  simp_rw [← hjets _ hq]
  exact hEq hq

/-- Expanding every native changing-weight term gives the exact monic Euler equation with
coefficients `eulerEquationCoeff`. -/
theorem eulerEquation_eq_sum (k : ℤ) {e y : ℂ → ℂ} (b : ℕ → ℂ → ℂ)
    (he : ∀ q, AnalyticAt ℂ e q) (hy : ∀ q, AnalyticAt ℂ y q) (s : ℕ) :
    (fun q => eulerSerreIter k e s y q +
      ∑ j ∈ Finset.range s, b j q * eulerSerreIter k e j y q) =
      fun q => ∑ l ∈ Finset.range (s + 1),
        eulerEquationCoeff k e b s l q * (eulerDeriv^[l]) y q := by
  funext q
  exact eulerEquation_eq_sum_on isOpen_univ k b (fun z _ => he z) (fun z _ => hy z) s
    (Set.mem_univ q)

/-- Algebraic identity for the Euler-form indicial polynomial of an abstract normalized
coefficient function. -/
theorem eulerEquationCoeff_indicial (k : ℤ) {e : ℂ → ℂ} (he0 : e 0 = 1)
    (b : ℕ → ℂ → ℂ) (s : ℕ) (X : ℂ) :
    (∑ l ∈ Finset.range (s + 1), eulerEquationCoeff k e b s l 0 * X ^ l) =
      serreIndicialFactor k s X +
        ∑ j ∈ Finset.range s, b j 0 * serreIndicialFactor k j X := by
  simp only [eulerEquationCoeff, add_mul, Finset.sum_add_distrib]
  rw [eulerSerreCoeff_indicial k he0]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  rw [sum_eulerSerreCoeff_extend k e (Nat.le_of_lt (Finset.mem_range.mp hj))
    0 (fun l => X ^ l)]
  rw [eulerSerreCoeff_indicial k he0]

/-- The coefficients transported using the genuine `E₂` cusp extension are analytic at the
cusp, and their Euler-form indicial polynomial is the native changing-weight polynomial with
the actual cusp values of the lower coefficients. -/
theorem e2Cusp_eulerEquationCoeff_analyticAt_and_indicial (k : ℤ)
    (b : ℕ → ℂ → ℂ) (s : ℕ) (hb : ∀ j < s, AnalyticAt ℂ (b j) 0) :
    (∀ l, AnalyticAt ℂ (eulerEquationCoeff k e2CuspExtension b s l) 0) ∧
      ∀ X, (∑ l ∈ Finset.range (s + 1),
        eulerEquationCoeff k e2CuspExtension b s l 0 * X ^ l) =
          serreIndicialFactor k s X +
            ∑ j ∈ Finset.range s, b j 0 * serreIndicialFactor k j X := by
  constructor
  · intro l
    exact eulerEquationCoeff_analyticAt k e2CuspExtension_analyticAt
      (fun j hj => hb j hj)
  · intro X
    exact eulerEquationCoeff_indicial k e2CuspExtension_zero b s X

/-- An actual monic changing-weight equation on the principal-log chart transports using the
genuine `E₂` cusp extension. If its lower coefficients extend analytically to the cusp, the same
transported coefficients are analytic there and give the native changing-weight indicial
polynomial with their actual cusp values. -/
theorem serreJetEquation_comp_principalLogLift_indicial {U : Set ℂ} (hU : IsOpen U)
    (hslit : U ⊆ Complex.slitPlane) {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U)
    (k : ℤ) (f : ℍ → ℂ) (J : ℕ → ℍ → ℂ)
    (hJ : ∀ j, DifferentiableOn ℂ (J j ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im})
    (hJ0 : J 0 = f) (hJstep : ∀ j,
      J (j + 1) = serreDerivative (k + 2 * (j : ℤ)) (J j))
    (b : ℕ → ℂ → ℂ) (s : ℕ) (hb : ∀ j < s, AnalyticAt ℂ (b j) 0)
    (hEq : Set.EqOn (fun q => J s (τ q) +
      ∑ j ∈ Finset.range s, b j q * J j (τ q)) 0 U) :
    Set.EqOn (fun q => ∑ l ∈ Finset.range (s + 1),
      eulerEquationCoeff k e2CuspExtension b s l q *
        (eulerDeriv^[l]) (f ∘ τ) q) 0 U ∧
      (∀ l, AnalyticAt ℂ (eulerEquationCoeff k e2CuspExtension b s l) 0) ∧
        ∀ X, (∑ l ∈ Finset.range (s + 1),
          eulerEquationCoeff k e2CuspExtension b s l 0 * X ^ l) =
            serreIndicialFactor k s X +
              ∑ j ∈ Finset.range s, b j 0 * serreIndicialFactor k j X := by
  refine ⟨serreJetEquation_comp_principalLogLift hU hslit hτ k f J hJ hJ0 hJstep b s hEq, ?_⟩
  exact e2Cusp_eulerEquationCoeff_analyticAt_and_indicial k b s hb

private lemma stirling_step_sum (g : ℕ → ℂ) (j : ℕ) :
    (∑ l ∈ Finset.range (j + 1), (Nat.stirlingSecond j l : ℂ) *
      ((l : ℂ) * g l + g (l + 1))) =
      ∑ l ∈ Finset.range (j + 2), (Nat.stirlingSecond (j + 1) l : ℂ) * g l := by
  have hshift :
      (∑ l ∈ Finset.range (j + 1), (Nat.stirlingSecond j l : ℂ) * (l : ℂ) * g l) =
        ∑ l ∈ Finset.range (j + 1),
          ((l + 1 : ℕ) : ℂ) * (Nat.stirlingSecond j (l + 1) : ℂ) * g (l + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero,
      Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self j)]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hrhs :
      (∑ l ∈ Finset.range (j + 2), (Nat.stirlingSecond (j + 1) l : ℂ) * g l) =
        ∑ l ∈ Finset.range (j + 1),
          (Nat.stirlingSecond (j + 1) (l + 1) : ℂ) * g (l + 1) := by
    rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  rw [hrhs]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hfirst :
      (∑ x ∈ Finset.range (j + 1),
        (Nat.stirlingSecond j x : ℂ) * ((x : ℂ) * g x)) =
        ∑ x ∈ Finset.range (j + 1),
          ((x + 1 : ℕ) : ℂ) * (Nat.stirlingSecond j (x + 1) : ℂ) * g (x + 1) := by
    rw [← hshift]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hfirst]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [Nat.stirlingSecond_succ_succ]
  push_cast
  ring

private lemma deriv_stirling_term {f : ℂ → ℂ} {q : ℂ} (hf : AnalyticAt ℂ f q)
    (j l : ℕ) :
    deriv (fun z => (Nat.stirlingSecond j l : ℂ) * z ^ l * iteratedDeriv l f z) q =
      (Nat.stirlingSecond j l : ℂ) *
        ((l : ℂ) * q ^ (l - 1) * iteratedDeriv l f q +
          q ^ l * iteratedDeriv (l + 1) f q) := by
  have hp := (hasDerivAt_id q).pow l
  have hd : HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l + 1) f q) q := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
    rw [Function.iterate_succ_apply']
    exact (hf.iterated_deriv l).differentiableAt.hasDerivAt
  have hfun :
      (fun z => (Nat.stirlingSecond j l : ℂ) * z ^ l * iteratedDeriv l f z) =
        (fun z => (Nat.stirlingSecond j l : ℂ) * z ^ l) * iteratedDeriv l f := by
    funext z
    rfl
  rw [hfun]
  convert ((hp.const_mul (Nat.stirlingSecond j l : ℂ)).mul hd).deriv using 1 <;>
    simp only [id_eq, Pi.pow_apply]
  ring

/-- Euler iterates are linear combinations of ordinary derivatives with Stirling coefficients. -/
theorem eulerDeriv_iterate_eq_stirling {f : ℂ → ℂ} {q : ℂ} (hf : AnalyticAt ℂ f q) :
    ∀ j, (eulerDeriv^[j]) f q =
      ∑ l ∈ Finset.range (j + 1), (Nat.stirlingSecond j l : ℂ) * q ^ l * iteratedDeriv l f q := by
  intro j
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      change q * deriv ((eulerDeriv^[j]) f) q = _
      have hev : (eulerDeriv^[j]) f =ᶠ[nhds q] fun z =>
          ∑ l ∈ Finset.range (j + 1),
            (Nat.stirlingSecond j l : ℂ) * z ^ l * iteratedDeriv l f z := by
        filter_upwards [hf.eventually_analyticAt] with z hz
        exact ih hz
      rw [hev.deriv_eq]
      rw [deriv_fun_sum]
      · simp_rw [deriv_stirling_term hf j]
        rw [Finset.mul_sum]
        have hmul (l : ℕ) :
            q * ((Nat.stirlingSecond j l : ℂ) *
              ((l : ℂ) * q ^ (l - 1) * iteratedDeriv l f q +
                q ^ l * iteratedDeriv (l + 1) f q)) =
              (Nat.stirlingSecond j l : ℂ) *
                ((l : ℂ) * (q ^ l * iteratedDeriv l f q) +
                  q ^ (l + 1) * iteratedDeriv (l + 1) f q) := by
          cases l <;> simp [pow_succ] <;> ring
        simp_rw [hmul]
        simpa [mul_assoc] using
          stirling_step_sum (fun l => q ^ l * iteratedDeriv l f q) j
      · intro l _
        rw [iteratedDeriv_eq_iterate]
        have hc : AnalyticAt ℂ (fun _ : ℂ => (Nat.stirlingSecond j l : ℂ)) q :=
          analyticAt_const
        have ha := ((hc.mul (analyticAt_id.pow l)).mul
          (hf.iterated_deriv l)).differentiableAt
        convert ha using 1
        funext z
        simp only [Pi.mul_apply, Pi.pow_apply, id_eq]

/-- The order-three, weight-zero changing-weight indicial factor. -/
theorem serreIndicialFactor_zero_three (X : ℂ) :
    serreIndicialFactor 0 3 X = X * (X - 6⁻¹) * (X - 3⁻¹) := by
  norm_num [serreIndicialFactor, Finset.prod_range_succ]

/-- A concrete third-order consumer: with the genuine `E₂` cusp extension and vanishing lower
coefficients, the Euler-form indicial polynomial has roots `0`, `1/6`, and `1/3`. -/
theorem eulerEquationCoeff_indicial_zero_three (X : ℂ) :
    (∑ l ∈ Finset.range 4,
      eulerEquationCoeff 0 e2CuspExtension (fun _ _ => 0) 3 l 0 * X ^ l) =
      X * (X - 6⁻¹) * (X - 3⁻¹) := by
  simpa [serreIndicialFactor_zero_three] using
    (eulerEquationCoeff_indicial (k := 0) e2CuspExtension_zero (fun _ _ => 0) 3 X)

/-- Ramanujan's identities give the second changing-weight jet of `E₄`. -/
theorem serreJet_E4_two :
    serreDerivative 6 (serreDerivative 4 E₄) = (6⁻¹ : ℂ) • E₄ ^ 2 := by
  calc
    _ = serreDerivative 6 ((-3⁻¹ : ℂ) • (E₆ : ℍ → ℂ)) := by
      rw [Derivative.serreDerivative_E₄]
    _ = (-3⁻¹ : ℂ) • serreDerivative 6 (E₆ : ℍ → ℂ) :=
      Derivative.serreDerivative_smul 6 (-3⁻¹) E₆.holo'
    _ = _ := by
      rw [Derivative.serreDerivative_E₆]
      ext τ
      simp [Pi.smul_apply]
      ring

/-- Ramanujan's identities give the third changing-weight jet of `E₄`. -/
theorem serreJet_E4_three :
    serreDerivative 8 (serreDerivative 6 (serreDerivative 4 E₄)) =
      (-9⁻¹ : ℂ) • (E₄ * E₆) := by
  rw [serreJet_E4_two]
  calc
    serreDerivative 8 ((6⁻¹ : ℂ) • ((E₄ : ℍ → ℂ) ^ 2)) =
        (6⁻¹ : ℂ) • serreDerivative 8 ((E₄ : ℍ → ℂ) ^ 2) :=
      Derivative.serreDerivative_smul 8 6⁻¹ (E₄.holo'.pow 2)
    _ = (6⁻¹ : ℂ) •
        (serreDerivative 4 (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ) +
          (E₄ : ℍ → ℂ) * serreDerivative 4 (E₄ : ℍ → ℂ)) := by
      congr 1
      rw [pow_two]
      have hm := Derivative.serreDerivative_mul 4 4 E₄.holo' E₄.holo'
      convert hm using 1
      norm_num
    _ = _ := by
      rw [Derivative.serreDerivative_E₄]
      ext τ
      simp [Pi.smul_apply]
      ring

end TauCeti.ModularCovariantDifferentialEquations
