/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.AllOrderFrobenius.Basis
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Serre coordinate adapters and logarithmic-cover monodromy

This file proves coordinate derivative adapters for Mathlib's changing-weight Serre derivative
and states exact operator-transport contracts on analytic test functions. An independently
supplied transport identity sends the analytic Frobenius branches to solutions of the Serre
MLDE on the upper half-plane cusp region.

The branches live on the native exponential cover of the punctured plane. Positive deck
translation by `2πi` acts by `exp (2πi a)`; this local deck law supplies no global modular S-law.
-/

public noncomputable section

open Complex Filter Finset FormalMultilinearSeries Topology UpperHalfPlane
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-- The width-one cusp coordinate on the ambient complex plane. -/
@[expose] def cuspQComplex (τ : ℂ) : ℂ := Complex.exp (2 * Real.pi * I * τ)

/-- The strict width-one cusp coordinate on the upper half-plane. -/
@[expose] def cuspQ (τ : ℍ) : ℂ := cuspQComplex τ

/-- The canonical logarithmic covering coordinate of the upper half-plane. -/
@[expose] def cuspLogCoordinate (τ : ℍ) : ℂ := 2 * Real.pi * I * (τ : ℂ)

@[simp]
theorem exp_cuspLogCoordinate (τ : ℍ) :
    Complex.exp (cuspLogCoordinate τ) = cuspQ τ := rfl

/-- Mathlib's normalized derivative becomes the Euler derivative after the width-one cusp
coordinate change. -/
theorem normalizedDerivOfComplex_comp_cuspQ {f : ℂ → ℂ} {τ : ℍ}
    (hf : DifferentiableAt ℂ f (cuspQ τ)) :
    Derivative.normalizedDerivOfComplex (fun z : ℍ ↦ f (cuspQ z)) τ =
      cuspQ τ * deriv f (cuspQ τ) := by
  have hlocal : ((fun z : ℍ ↦ f (cuspQ z)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      f ∘ cuspQComplex := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [cuspQ, cuspQComplex, ofComplex_apply_of_im_pos hz]
  have hq : HasDerivAt cuspQComplex (2 * Real.pi * I * cuspQComplex τ) τ := by
    convert (Complex.hasDerivAt_exp (2 * Real.pi * I * (τ : ℂ))).comp (τ : ℂ)
      ((hasDerivAt_id (τ : ℂ)).const_mul (2 * Real.pi * I)) using 1
    · funext z
      apply congrArg Complex.exp
      ring
    · simp [cuspQComplex]
      ring
  rw [Derivative.normalizedDerivOfComplex, hlocal.deriv_eq,
    (hf.hasDerivAt.comp (τ : ℂ) hq).deriv]
  field_simp
  change deriv f (cuspQ τ) * cuspQComplex τ = deriv f (cuspQ τ) * cuspQ τ
  rw [show cuspQComplex τ = cuspQ τ by rfl]

/-- In the canonical logarithmic coordinate, Mathlib's normalized derivative is the ordinary
complex derivative. -/
theorem normalizedDerivOfComplex_comp_cuspLogCoordinate {g : ℂ → ℂ} {τ : ℍ}
    (hg : DifferentiableAt ℂ g (cuspLogCoordinate τ)) :
    Derivative.normalizedDerivOfComplex (fun z : ℍ ↦ g (cuspLogCoordinate z)) τ =
      deriv g (cuspLogCoordinate τ) := by
  have hlocal : ((fun z : ℍ ↦ g (cuspLogCoordinate z)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      g ∘ fun z : ℂ ↦ 2 * Real.pi * I * z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [cuspLogCoordinate, ofComplex_apply_of_im_pos hz]
  have hc : HasDerivAt (fun z : ℂ ↦ 2 * Real.pi * I * z) (2 * Real.pi * I) τ := by
    convert (hasDerivAt_id (τ : ℂ)).const_mul (2 * Real.pi * I) using 1 <;> simp
  rw [Derivative.normalizedDerivOfComplex, hlocal.deriv_eq,
    (hg.hasDerivAt.comp (τ : ℂ) hc).deriv]
  field_simp

/-- Changing-weight Serre iteration using Mathlib's native derivative, actual Eisenstein series
`E₂`, and an integral initial weight. -/
@[expose] def cuspSerreIter (k : ℤ) : ℕ → (ℍ → ℂ) → ℍ → ℂ
  | 0, f => f
  | n + 1, f => Derivative.serreDerivative ((k + 2 * (n : ℤ) : ℤ) : ℂ)
      (cuspSerreIter k n f)

@[simp]
theorem cuspSerreIter_zero (k : ℤ) (f : ℍ → ℂ) : cuspSerreIter k 0 f = f := rfl

theorem cuspSerreIter_succ (k : ℤ) (n : ℕ) (f : ℍ → ℂ) :
    cuspSerreIter k (n + 1) f =
      Derivative.serreDerivative ((k + 2 * (n : ℤ) : ℤ) : ℂ) (cuspSerreIter k n f) := rfl

/-- A monic changing-weight Serre MLDE built from Mathlib's native Serre derivative. -/
def monicSerreMLDE (s : ℕ) (k : ℤ) (b : Fin s → ℍ → ℂ)
    (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  cuspSerreIter k s f τ + ∑ j : Fin s, b j τ * cuspSerreIter k j f τ

/-- An independently supplied exact transport from the native changing-weight Serre MLDE to the
scalar Euler operator, tested on functions analytic at the evaluation point. This records an
operator identity on analytic germs at Mathlib's derivative convention. -/
@[expose] def IsExactSerreEulerTransport (s : ℕ) (k : ℤ) (b : Fin s → ℍ → ℂ)
    (U : Fin s → ℂ → ℂ) : Prop :=
  ∀ (f : ℂ → ℂ) (τ : ℍ), AnalyticAt ℂ f (cuspQ τ) →
    monicSerreMLDE s k b (fun z ↦ f (cuspQ z)) τ =
      scalarEulerOperator s U f (cuspQ τ)

/-- Exact transport of the native changing-weight Serre MLDE to the canonical logarithmic
covering coordinate, tested on functions analytic at the evaluation point. The identity is
supplied independently of the desired Frobenius family. -/
@[expose] def IsExactSerreLogCoverTransport (s : ℕ) (k : ℤ) (b : Fin s → ℍ → ℂ)
    (U : Fin s → ℂ → ℂ) : Prop :=
  ∀ (g : ℂ → ℂ) (τ : ℍ), AnalyticAt ℂ g (cuspLogCoordinate τ) →
    monicSerreMLDE s k b (fun z ↦ g (cuspLogCoordinate z)) τ =
      iteratedDeriv s g (cuspLogCoordinate τ) +
        ∑ j : Fin s, U j (cuspQ τ) * iteratedDeriv j g (cuspLogCoordinate τ)

/-- The actual upper-half-plane lift of a slit-plane Frobenius solution. -/
@[expose] def frobeniusCuspSolution (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) (τ : ℍ) : ℂ :=
  Complex.exp (cuspLogCoordinate τ * a) *
    frobeniusHolomorphicFactor s u a (cuspQ τ)

/-- A normalized width-one principal cutoff consists of the exponent `a`, unit leading
coefficient, and no powers below it. -/
def HasNormalizedPrincipalCutoff (a : ℂ) (c : ℕ → ℂ) (f : ℍ → ℂ) : Prop :=
  c 0 = 1 ∧ ∀ τ, f τ = Complex.exp (cuspLogCoordinate τ * a) *
    ∑' n : ℕ, c n * (cuspQ τ) ^ n

/-- Every lifted Frobenius solution has its asserted normalized principal cutoff. -/
theorem frobeniusCuspSolution_hasNormalizedPrincipalCutoff
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) :
    HasNormalizedPrincipalCutoff a (normalizedFrobeniusCoeff s u a)
      (frobeniusCuspSolution s u a) := by
  refine ⟨normalizedFrobeniusCoeff_zero s u a, fun τ ↦ ?_⟩
  rfl

/-- A Frobenius solution pulled back to the logarithmic plane along the native exponential
covering `Complex.isCoveringMap_exp`. -/
@[expose] def frobeniusLogCoverSolution (s : ℕ) (u : Fin s → ℕ → ℂ) (a z : ℂ) : ℂ :=
  Complex.exp (z * a) * frobeniusHolomorphicFactor s u a (Complex.exp z)

/-- The upper-half-plane solution is the restriction of the analytic logarithmic-cover branch,
including on vertical lines whose cusp coordinate lies on the principal `cpow` cut. -/
theorem frobeniusCuspSolution_eq_logCoverSolution
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a : ℂ) (τ : ℍ) :
    frobeniusCuspSolution s u a τ =
      frobeniusLogCoverSolution s u a (cuspLogCoordinate τ) := by
  rfl

/-- On the logarithmic cover, ordinary derivatives are the shifted Euler derivatives of the
holomorphic Frobenius factor. -/
theorem iteratedDeriv_frobeniusLogCoverSolution {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) (d : ℕ) :
    iteratedDeriv d (frobeniusLogCoverSolution s u (a i)) z =
      Complex.exp (z * a i) * shiftedIteratedEulerDeriv (a i) d
        (frobeniusHolomorphicFactor s u (a i)) (Complex.exp z) := by
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (hU i).r_pos
    (fun j ↦ (hU j).r_le) (a i)
  have hshift (e : ℕ) := HasFPowerSeriesOnBall.shiftedIteratedEulerDeriv_ofScalars hf (a i) e
  induction d generalizing z with
  | zero => simp [iteratedDeriv, frobeniusLogCoverSolution, shiftedIteratedEulerDeriv]
  | succ d ih =>
      have hopen : IsOpen (Complex.exp ⁻¹' Metric.eball (0 : ℂ) r) :=
        Metric.isOpen_eball.preimage Complex.continuous_exp
      have hzopen : z ∈ Complex.exp ⁻¹' Metric.eball (0 : ℂ) r :=
        mem_eball_zero_iff.mpr hz
      have hlocal : iteratedDeriv d (frobeniusLogCoverSolution s u (a i)) =ᶠ[𝓝 z]
          fun w ↦ Complex.exp (w * a i) * shiftedIteratedEulerDeriv (a i) d
            (frobeniusHolomorphicFactor s u (a i)) (Complex.exp w) :=
        Filter.eventually_of_mem (hopen.mem_nhds hzopen) fun w hw ↦
          ih (mem_eball_zero_iff.mp hw)
      rw [iteratedDeriv_succ, hlocal.deriv_eq]
      have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * a i))
          (a i * Complex.exp (z * a i)) z := by
        convert (Complex.hasDerivAt_exp (z * a i)).comp z
          ((hasDerivAt_id z).mul_const (a i)) using 1
        · funext w
          apply congrArg Complex.exp
          simp only [id_eq]
        · ring
      have hg := (hshift d).differentiableOn.differentiableAt
        (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hz)) |>.hasDerivAt
      have hcomp := hg.comp z (Complex.hasDerivAt_exp z)
      have hcomp' : HasDerivAt (fun w : ℂ ↦ shiftedIteratedEulerDeriv (a i) d
          (frobeniusHolomorphicFactor s u (a i)) (Complex.exp w))
          (deriv (shiftedIteratedEulerDeriv (a i) d
              (frobeniusHolomorphicFactor s u (a i))) (Complex.exp z) * Complex.exp z) z := by
        convert hcomp using 1
        funext w
        rfl
      rw [show deriv (fun w : ℂ ↦ Complex.exp (w * a i) *
          shiftedIteratedEulerDeriv (a i) d
            (frobeniusHolomorphicFactor s u (a i)) (Complex.exp w)) z =
          a i * Complex.exp (z * a i) *
              shiftedIteratedEulerDeriv (a i) d
                (frobeniusHolomorphicFactor s u (a i)) (Complex.exp z) +
            Complex.exp (z * a i) *
              (deriv (shiftedIteratedEulerDeriv (a i) d
                  (frobeniusHolomorphicFactor s u (a i))) (Complex.exp z) *
                Complex.exp z) by
        exact (he.mul hcomp').deriv]
      simp only [shiftedIteratedEulerDeriv]
      ring

/-- The scalar Euler operator pulled back to the logarithmic covering coordinate. -/
@[expose]
def scalarLogCoverOperator (s : ℕ) (U : Fin s → ℂ → ℂ)
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedDeriv s f z + ∑ j : Fin s, U j (Complex.exp z) * iteratedDeriv j f z

/-- Every logarithmic-cover Frobenius branch is analytic on the full lifted coefficient domain. -/
theorem analyticAt_frobeniusLogCoverSolution {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) :
    AnalyticAt ℂ (frobeniusLogCoverSolution s u (a i)) z := by
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (hU i).r_pos
    (fun j ↦ (hU j).r_le) (a i)
  exact ((analyticAt_id.mul analyticAt_const).cexp.mul
    ((hf.analyticAt_of_mem (mem_eball_zero_iff.mpr hz)).comp
      analyticAt_cexp))

/-- The logarithmic-cover branches satisfy the pulled-back order-`s` equation. -/
theorem scalarLogCoverOperator_frobeniusLogCoverSolution_eq_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {z : ℂ} (hz : ‖Complex.exp z‖ₑ < r) :
    scalarLogCoverOperator s U (frobeniusLogCoverSolution s u (a i)) z = 0 := by
  rw [scalarLogCoverOperator,
    iteratedDeriv_frobeniusLogCoverSolution hU i hz]
  simp_rw [iteratedDeriv_frobeniusLogCoverSolution hU i hz]
  calc
    _ = Complex.exp (z * a i) *
        (shiftedIteratedEulerDeriv (a i) s
            (frobeniusHolomorphicFactor s u (a i)) (Complex.exp z) +
          ∑ j : Fin s, U j (Complex.exp z) *
            shiftedIteratedEulerDeriv (a i) j
              (frobeniusHolomorphicFactor s u (a i)) (Complex.exp z)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by
      rw [shiftedEulerOperator_frobeniusHolomorphicFactor_eq_zero
        hroots hnr hU i hz, mul_zero]

/-- Exact native Serre-to-log-cover transport sends every convergent Frobenius branch to an
actual solution on the entire small-`q` upper-half-plane cusp region.  No slit-plane condition is
needed: the upper-half-plane itself supplies the analytic logarithmic branch. -/
theorem monicSerreMLDE_frobeniusCuspSolution_eq_zero {s : ℕ}
    {k : ℤ} {b : Fin s → ℍ → ℂ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (htransport : IsExactSerreLogCoverTransport s k b U)
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    (i : Fin s) {τ : ℍ} (hqr : ‖cuspQ τ‖ₑ < r) :
    monicSerreMLDE s k b (frobeniusCuspSolution s u (a i)) τ = 0 := by
  change monicSerreMLDE s k b
    (fun z ↦ frobeniusLogCoverSolution s u (a i) (cuspLogCoordinate z)) τ = 0
  rw [htransport _ τ (analyticAt_frobeniusLogCoverSolution hU i hqr)]
  change scalarLogCoverOperator s U (frobeniusLogCoverSolution s u (a i))
    (cuspLogCoordinate τ) = 0
  exact scalarLogCoverOperator_frobeniusLogCoverSolution_eq_zero
    hroots hnr hU i hqr

/-- The deck translation by one positive period multiplies a logarithmic-cover Frobenius solution
by `exp (2πi a)`.  Since `Complex.exp` is the native covering of `ℂ \ {0}`, this is actual
one-turn analytic continuation, not merely a formal logarithm substitution. -/
theorem frobeniusLogCoverSolution_add_two_pi_mul_I
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a z : ℂ) :
    frobeniusLogCoverSolution s u a (z + 2 * Real.pi * I) =
      Complex.exp (2 * Real.pi * I * a) * frobeniusLogCoverSolution s u a z := by
  rw [frobeniusLogCoverSolution, frobeniusLogCoverSolution]
  rw [show (z + 2 * Real.pi * I) * a = 2 * Real.pi * I * a + z * a by ring,
    Complex.exp_add, Complex.exp_periodic]
  ring

/-- Continuation once around the cusp is diagonal in the indexed Frobenius basis.  This is only a
local monodromy statement and supplies no global modular `S`-matrix. -/
theorem frobeniusLogCoverFamily_monodromy_diagonal
    (s : ℕ) (u : Fin s → ℕ → ℂ) (a : Fin s → ℂ) (z : ℂ) (i : Fin s) :
    frobeniusLogCoverSolution s u (a i) (z + 2 * Real.pi * I) =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * I * a j)) i i *
        frobeniusLogCoverSolution s u (a i) z := by
  rw [Matrix.diagonal_apply_eq]
  exact frobeniusLogCoverSolution_add_two_pi_mul_I s u (a i) z

end TauCeti
