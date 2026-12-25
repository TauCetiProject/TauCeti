/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import TauCeti.NumberTheory.ModularForms.MultisolutionCrumFactors.SerreCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.Complex.LinearSystem
import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.OrdinaryEquation

/-!
# Companion systems and local lifting for finite Serre operators

The companion matrix and forcing vector turn a monic Serre equation into a complex linear
system. Solutions of that system give local solutions of the forced equation `R y = q` with any
prescribed initial Serre jet, on open subsets of `ℍ` where `R` is monic and its lower
coefficients and forcing term are holomorphic. For two holomorphic solutions of the same
forced equation on an open preconnected domain with holomorphic lower coefficients, agreement
of their initial jets at one point implies equality. This uniqueness is deduced from the
ordinary equation `TauCeti.covariantOrdinaryEquation`.
-/

open Matrix UpperHalfPlane TauCeti.UpperHalfPlane
open _root_.Derivative
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti
public noncomputable section
namespace MultisolutionCrum
namespace SerreOperator

/-- The final companion row eliminates the highest Serre derivative using the monic equation. -/
private def companionLastRow {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ) (z : ℂ) :
    (Fin (r + 1) → ℂ) →L[ℂ] ℂ :=
  let C : ℂ := 2 * Real.pi * Complex.I
  let w : ℍ := UpperHalfPlane.ofComplex z
  (∑ j : Fin (r + 1),
      (-C * R.coeff j.castSucc w) •
        (ContinuousLinearMap.proj j : (Fin (r + 1) → ℂ) →L[ℂ] ℂ)) +
    (C * (((k : ℂ) + 2 * r) * 12⁻¹) * EisensteinSeries.E2 w) •
      (ContinuousLinearMap.proj (Fin.last r) : (Fin (r + 1) → ℂ) →L[ℂ] ℂ)

/-- Each companion row converts a changing-weight Serre derivative to an ordinary derivative. -/
private def companionRow {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ) (z : ℂ) :
    Fin (r + 1) → (Fin (r + 1) → ℂ) →L[ℂ] ℂ :=
  let C : ℂ := 2 * Real.pi * Complex.I
  let w : ℍ := UpperHalfPlane.ofComplex z
  Fin.lastCases (companionLastRow R k z) (fun j ↦
    C • (ContinuousLinearMap.proj j.succ : (Fin (r + 1) → ℂ) →L[ℂ] ℂ) +
      (C * (((k : ℂ) + 2 * (j : ℕ)) * 12⁻¹) * EisensteinSeries.E2 w) •
        (ContinuousLinearMap.proj j.castSucc : (Fin (r + 1) → ℂ) →L[ℂ] ℂ))

/-- The companion matrix for a monic Serre equation of positive order.  The state has entries
`y, ∂ₖy, ..., ∂ₖ^[r]y`; the last row eliminates `∂ₖ^[r+1]y` using the equation, while every
other row records the relation between ordinary and Serre derivatives.  It is a function of
the complex variable, evaluated at `UpperHalfPlane.ofComplex z`. -/
def companionMatrix {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ) (z : ℂ) :
    (Fin (r + 1) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ) :=
  ContinuousLinearMap.pi (companionRow R k z)

/-- The forcing vector for `R y = q` in the companion system: only the last coordinate can be
nonzero, and the factor `2πi` converts normalized differentiation to ordinary differentiation. -/
def companionForcing {r : ℕ} (q : ℍ → ℂ) (z : ℂ) : Fin (r + 1) → ℂ :=
  Fin.lastCases ((2 * Real.pi * Complex.I) * q (UpperHalfPlane.ofComplex z)) (fun _ ↦ 0)

@[simp]
theorem companionForcing_castSucc {r : ℕ} (q : ℍ → ℂ) (z : ℂ) (j : Fin r) :
    companionForcing q z j.castSucc = 0 := by
  simp [companionForcing]

@[simp]
theorem companionForcing_last {r : ℕ} (q : ℍ → ℂ) (z : ℂ) :
    companionForcing (r := r) q z (Fin.last r) =
      (2 * Real.pi * Complex.I) * q (UpperHalfPlane.ofComplex z) := by
  simp [companionForcing]

@[simp]
theorem companionMatrix_castSucc {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (z : ℂ) (v : Fin (r + 1) → ℂ) (j : Fin r) :
    companionMatrix R k z v j.castSucc =
      (2 * Real.pi * Complex.I) * v j.succ +
        ((2 * Real.pi * Complex.I) *
          (((k : ℂ) + 2 * (j : ℕ)) * 12⁻¹) *
            EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) * v j.castSucc := by
  simp [companionMatrix, companionRow, companionLastRow]

@[simp]
theorem companionMatrix_last {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (z : ℂ) (v : Fin (r + 1) → ℂ) :
    companionMatrix R k z v (Fin.last r) =
      (∑ j : Fin (r + 1),
        (-(2 * Real.pi * Complex.I) *
          R.coeff j.castSucc (UpperHalfPlane.ofComplex z)) * v j) +
        ((2 * Real.pi * Complex.I) *
          (((k : ℂ) + 2 * r) * 12⁻¹) *
            EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) * v (Fin.last r) := by
  simp [companionMatrix, companionRow, companionLastRow]

/-- Holomorphic scalar coefficients make the finite companion matrix holomorphic. -/
theorem companionMatrix_differentiableOn {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    {V : Set ℂ}
    (hR : ∀ j : Fin (r + 1),
      DifferentiableOn ℂ (R.coeff j.castSucc ∘ UpperHalfPlane.ofComplex) V)
    (hE : DifferentiableOn ℂ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) V) :
    DifferentiableOn ℂ (companionMatrix R k) V := by
  let e := ContinuousLinearMap.piEquivL ℂ (Fin (r + 1) → ℂ)
    (fun _ : Fin (r + 1) ↦ ℂ)
  apply e.symm.comp_differentiableOn_iff.mp
  rw [differentiableOn_pi]
  intro i
  -- The inverse Pi equivalence reads the rows assembled by ContinuousLinearMap.pi.
  change DifferentiableOn ℂ (fun z ↦ companionRow R k z i) V
  apply Fin.lastCases
    (motive := fun i ↦ DifferentiableOn ℂ (fun z ↦ companionRow R k z i) V)
  · simp only [companionRow, Fin.lastCases_last]
    unfold companionLastRow
    dsimp only
    fun_prop
  · intro j
    simp only [companionRow, Fin.lastCases_castSucc]
    fun_prop

/-- A holomorphic forcing term gives a holomorphic companion forcing vector. -/
theorem companionForcing_differentiableOn {r : ℕ} (q : ℍ → ℂ) {V : Set ℂ}
    (hq : DifferentiableOn ℂ (q ∘ UpperHalfPlane.ofComplex) V) :
    DifferentiableOn ℂ (companionForcing (r := r) q) V := by
  rw [differentiableOn_pi]
  intro i
  apply Fin.lastCases
    (motive := fun i ↦ DifferentiableOn ℂ (fun z ↦ companionForcing q z i) V)
  · simp only [companionForcing, Fin.lastCases_last]
    simpa [Function.comp_def] using hq.const_mul (2 * Real.pi * Complex.I)
  · intro j
    simp only [companionForcing, Fin.lastCases_castSucc]
    exact differentiableOn_const (c := (0 : ℂ))

/-- Convert the derivative of a germ representative to its Serre derivative. -/
private theorem serreDerivative_eq_of_eventuallyEq_of_hasDerivAt (c : ℂ) {F : ℍ → ℂ}
    {g : ℂ → ℂ} {g' : ℂ} {w : ℍ} (heq : F =ᶠ[𝓝 w] (fun u ↦ g u))
    (hg : HasDerivAt g g' (w : ℂ)) :
    serreDerivative c F w = (2 * Real.pi * Complex.I)⁻¹ * g' -
      c * 12⁻¹ * EisensteinSeries.E2 w * g w := by
  rw [serreDerivative_apply, normalizedDerivOfComplex_eq_of_eventuallyEq heq,
    heq.self_of_nhds, normalizedDerivOfComplex_restrict_of_hasDerivAt w hg]

/-- One nonfinal row of the companion system says exactly that the next state coordinate is the
next changing-weight Serre derivative of the preceding coordinate. -/
theorem companionSolution_serreDerivative_eqOn {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (q : ℍ → ℂ) {S : Set ℂ} (hS : IsOpen S) (v : ℂ → (Fin (r + 1) → ℂ))
    (hv : ∀ z ∈ S,
      HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z)
    (j : Fin r) {F : ℍ → ℂ}
    (hF : Set.EqOn F (fun w : ℍ ↦ v w j.castSucc) (((↑) : ℍ → ℂ) ⁻¹' S)) :
    Set.EqOn (serreDerivative ((k + 2 * (j : ℕ) : ℤ) : ℂ) F)
      (fun w : ℍ ↦ v w j.succ) (((↑) : ℍ → ℂ) ⁻¹' S) := by
  intro w hw
  have hcoord : HasDerivAt (fun z : ℂ ↦ v z j.castSucc)
      (companionMatrix R k (w : ℂ) (v w) j.castSucc +
        companionForcing q w j.castSucc) (w : ℂ) := by
    simpa [Pi.add_apply] using (hasDerivAt_pi.mp (hv w hw)) j.castSucc
  have heq : F =ᶠ[𝓝 w] (fun u : ℍ ↦ v u j.castSucc) :=
    hF.eventuallyEq_of_mem
      ((hS.preimage UpperHalfPlane.continuous_coe).mem_nhds hw)
  rw [serreDerivative_eq_of_eventuallyEq_of_hasDerivAt _ heq hcoord]
  simp only [companionMatrix_castSucc, companionForcing_castSucc, add_zero]
  rw [UpperHalfPlane.ofComplex_apply]
  have hC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    Complex.two_pi_I_ne_zero
  push_cast
  field_simp [hC]
  ring

/-- All coordinates of a companion-system solution are the changing-weight Serre jet of its
zeroth coordinate on the upper-half-plane part of the system domain. -/
theorem companionSolution_jet_eqOn {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (q : ℍ → ℂ) {S : Set ℂ} (hS : IsOpen S) (v : ℂ → (Fin (r + 1) → ℂ))
    (hv : ∀ z ∈ S,
      HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z) :
    Set.EqOn (fun w : ℍ ↦ jet (r + 1) k (fun u : ℍ ↦ v u 0) w)
      (fun w : ℍ ↦ v w) (((↑) : ℍ → ℂ) ⁻¹' S) := by
  have hcoord : ∀ j : Fin (r + 1),
      Set.EqOn (serreIter k j (fun u : ℍ ↦ v u 0)) (fun w : ℍ ↦ v w j)
        (((↑) : ℍ → ℂ) ⁻¹' S) := by
    refine Fin.induction ?_ (fun j ih ↦ ?_)
    · intro w _hw
      simp only [Fin.val_zero, serreIter_zero]
    · have ih' : Set.EqOn (serreIter k (j : ℕ) (fun u : ℍ ↦ v u 0))
          (fun w : ℍ ↦ v w j.castSucc) (((↑) : ℍ → ℂ) ⁻¹' S) := by
        simpa only [Fin.val_castSucc] using ih
      simpa only [Fin.val_succ, serreIter_succ] using
        companionSolution_serreDerivative_eqOn R k q hS v hv j ih'
  intro w hw
  funext j
  simpa only [jet_apply] using hcoord j hw

/-- For a monic operator, its equation is equivalent to the recurrence for the highest jet. -/
theorem apply_eq_iff_serreIter_top {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (y : ℍ → ℂ) (w : ℍ) (q : ℂ) (hmonic : R.coeff (Fin.last (r + 1)) w = 1) :
    R.apply k y w = q ↔ serreIter k (r + 1) y w =
      q - ∑ j : Fin (r + 1), R.coeff j.castSucc w * serreIter k j y w := by
  rw [apply_apply, Fin.sum_univ_castSucc, hmonic, one_mul]
  simp only [Fin.val_castSucc, Fin.val_last]
  constructor <;> intro h <;> linear_combination h

/-- The zeroth coordinate of a companion-system solution is a genuine solution of the forced
monic Serre equation. -/
theorem companionSolution_apply_eqOn {r : ℕ} (R : SerreOperator (r + 1))
    (k : ℤ) (q : ℍ → ℂ) {S : Set ℂ} (hS : IsOpen S)
    (hR : ∀ w, w ∈ ((↑) : ℍ → ℂ) ⁻¹' S → R.coeff (Fin.last (r + 1)) w = 1)
    (v : ℂ → (Fin (r + 1) → ℂ))
    (hv : ∀ z ∈ S,
      HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z) :
    Set.EqOn (fun w : ℍ ↦ R.apply k (fun u : ℍ ↦ v u 0) w) q
      (((↑) : ℍ → ℂ) ⁻¹' S) := by
  let y : ℍ → ℂ := fun u ↦ v u 0
  have hjet := companionSolution_jet_eqOn R k q hS v hv
  intro w hw
  have hlast : HasDerivAt (fun z : ℂ ↦ v z (Fin.last r))
      (companionMatrix R k (w : ℂ) (v w) (Fin.last r) +
        companionForcing q w (Fin.last r)) (w : ℂ) := by
    simpa [Pi.add_apply] using (hasDerivAt_pi.mp (hv w hw)) (Fin.last r)
  have heq : serreIter k r y =ᶠ[𝓝 w] (fun u : ℍ ↦ v u (Fin.last r)) := by
    have heqOn : Set.EqOn (serreIter k r y) (fun u : ℍ ↦ v u (Fin.last r))
        (((↑) : ℍ → ℂ) ⁻¹' S) := by
      intro u hu
      simpa only [jet_apply, Fin.val_last] using congrFun (hjet hu) (Fin.last r)
    exact heqOn.eventuallyEq_of_mem
      ((hS.preimage UpperHalfPlane.continuous_coe).mem_nhds hw)
  have htop : serreIter k (r + 1) y w =
      q w - ∑ j : Fin (r + 1), R.coeff j.castSucc w * v w j := by
    rw [serreIter_succ, serreDerivative_eq_of_eventuallyEq_of_hasDerivAt _ heq hlast]
    simp only [companionMatrix_last, companionForcing_last]
    rw [UpperHalfPlane.ofComplex_apply]
    rw [show (∑ j : Fin (r + 1),
        (-(2 * Real.pi * Complex.I) * R.coeff j.castSucc w) * v w j) =
        -(2 * Real.pi * Complex.I) *
          ∑ j : Fin (r + 1), R.coeff j.castSucc w * v w j by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      ring]
    have hC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      Complex.two_pi_I_ne_zero
    push_cast
    field_simp [hC]
    ring
  apply (apply_eq_iff_serreIter_top R k y w (q w) (hR w hw)).mpr
  rw [htop]
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  congr 1
  simpa only [jet_apply] using (congrFun (hjet hw) j).symm

/-- Let `R` be a positive-order Serre operator that is monic on an open set `U`, with lower
coefficients and forcing term `q` holomorphic on `U`. Near each point `z₀ ∈ U` there is a
holomorphic solution of `R y = q` with an arbitrary prescribed initial Serre jet at `z₀`. -/
theorem exists_jet_eq_and_apply_eqOn {r : ℕ} (R : SerreOperator (r + 1))
    (k : ℤ) (q : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hmonic : ∀ z, z ∈ U → R.coeff (Fin.last (r + 1)) z = 1)
    (hR : ∀ j : Fin (r + 1), MDiff[U] (R.coeff j.castSucc)) (hq : MDiff[U] q)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) (v₀ : Fin (r + 1) → ℂ) :
    ∃ ρ : ENNReal, 0 < ρ ∧
      Metric.eball (z₀ : ℂ) ρ ⊆ ((↑) : ℍ → ℂ) '' U ∧
      ∃ y : ℍ → ℂ,
        MDiff[((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ] y ∧
        SerreOperator.jet (r + 1) k y z₀ = v₀ ∧
        Set.EqOn (fun z ↦ R.apply k y z) q
          (((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ) := by
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' U
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hzV : (z₀ : ℂ) ∈ V := ⟨z₀, hz₀, rfl⟩
  obtain ⟨ρ, hρ, hball⟩ := EMetric.isOpen_iff.mp hV (z₀ : ℂ) hzV
  have hA : DifferentiableOn ℂ (companionMatrix R k) (Metric.eball (z₀ : ℂ) ρ) := by
    apply companionMatrix_differentiableOn
    · intro j
      exact (differentiableOn_comp_ofComplex_image (hR j)).mono hball
    · exact (differentiableOn_comp_ofComplex_image
        E2_mdifferentiable.mdifferentiableOn).mono hball
  have hb : DifferentiableOn ℂ (companionForcing (r := r) q)
      (Metric.eball (z₀ : ℂ) ρ) :=
    companionForcing_differentiableOn q
      ((differentiableOn_comp_ofComplex_image hq).mono hball)
  obtain ⟨v, hvps, hv₀, hv, _⟩ :=
    TauCeti.exists_hasFPowerSeriesOnBall_hasDerivAt_clm_apply_add hρ hA hb v₀
  let y : ℍ → ℂ := fun z ↦ v z 0
  have hy : MDiff[((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ] y := by
    have hcoord : DifferentiableOn ℂ (fun z ↦ v z 0) (Metric.eball (z₀ : ℂ) ρ) := by
      have hcoord' := (ContinuousLinearMap.proj (0 : Fin (r + 1))).differentiable
        |>.comp_differentiableOn hvps.differentiableOn
      simpa [Function.comp_def] using hcoord'
    simpa only [y, Function.comp_def] using
      hcoord.mdifferentiableOn.comp UpperHalfPlane.mdifferentiable_coe.mdifferentiableOn
        (Set.Subset.refl _)
  have hjet := companionSolution_jet_eqOn R k q Metric.isOpen_eball v hv
  have hzball : z₀ ∈ ((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ :=
    Metric.mem_eball_self hρ
  have hjet₀ : jet (r + 1) k y z₀ = v₀ := (hjet hzball).trans hv₀
  refine ⟨ρ, hρ, hball, y, hy, hjet₀, ?_⟩
  apply companionSolution_apply_eqOn R k q Metric.isOpen_eball
  · intro w hw
    obtain ⟨u, hu, huw⟩ := hball hw
    have huw' : u = w := UpperHalfPlane.coe_injective huw
    subst u
    exact hmonic w hu
  · exact hv

/-- A monic positive-order Serre operator with holomorphic lower coefficients on an open
domain is locally surjective on holomorphic inputs, with an arbitrary initial jet. -/
theorem exists_jet_eq_and_apply_eqOn_of_isMonic {r : ℕ}
    (R : SerreOperator (r + 1)) (hmonic : R.IsMonic)
    (k : ℤ) (q : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hR : ∀ j : Fin (r + 1), MDiff[U] (R.coeff j.castSucc)) (hq : MDiff[U] q)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) (v₀ : Fin (r + 1) → ℂ) :
    ∃ ρ : ENNReal, 0 < ρ ∧
      Metric.eball (z₀ : ℂ) ρ ⊆ ((↑) : ℍ → ℂ) '' U ∧
      ∃ y : ℍ → ℂ,
        MDiff[((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ] y ∧
        SerreOperator.jet (r + 1) k y z₀ = v₀ ∧
        Set.EqOn (fun z ↦ R.apply k y z) q
          (((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ) := by
  exact exists_jet_eq_and_apply_eqOn R k q hU
    (fun z _ ↦ congrFun ((isMonic_iff R).mp hmonic) z) hR hq hz₀ v₀

/-- Two solutions of a locally monic Serre equation `R y = q`, holomorphic on an open
preconnected set `U` with holomorphic lower coefficients, are equal on `U` when their initial
Serre jets agree at one point of `U`. -/
theorem eqOn_of_jet_eq {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ) (q : ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    (hR : ∀ j : Fin (r + 1), MDiff[U] (R.coeff j.castSucc))
    (hmonic : ∀ z, z ∈ U → R.coeff (Fin.last (r + 1)) z = 1)
    {y₁ y₂ : ℍ → ℂ} (hy₁ : MDiff[U] y₁) (hy₂ : MDiff[U] y₂)
    (hsol₁ : ∀ z, z ∈ U → R.apply k y₁ z = q z)
    (hsol₂ : ∀ z, z ∈ U → R.apply k y₂ z = q z)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) (hjet : jet (r + 1) k y₁ z₀ = jet (r + 1) k y₂ z₀) :
    Set.EqOn y₁ y₂ U := by
  let y : ℍ → ℂ := y₁ - y₂
  have hy : MDiff[U] y := hy₁.sub hy₂
  let V : TopologicalSpace.Opens ℂ :=
    ⟨((↑) : ℍ → ℂ) '' U, UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU⟩
  have hVim : (V : Set ℂ) ⊆ {z | 0 < z.im} := by
    rintro _ ⟨w, _, rfl⟩
    exact w.im_pos
  have hVconn : IsPreconnected (V : Set ℂ) :=
    hUconn.image _ UpperHalfPlane.continuous_coe.continuousOn
  have hb : ∀ j : Fin (r + 1),
      DifferentiableOn ℂ ((fun j : Fin (r + 1) ↦ R.coeff j.castSucc) j ∘ ofComplex) V :=
    fun j ↦ differentiableOn_comp_ofComplex_image (hR j)
  let E := covariantOrdinaryEquation (Nat.succ_pos r) hVim k
    (fun j : Fin (r + 1) ↦ R.coeff j.castSucc) hb
  let Y : ℂ → ℂ := y ∘ ofComplex
  have hYy : (fun τ : ℍ ↦ Y τ) = y := funext fun τ ↦ by
    simp only [Y, Function.comp_apply, ofComplex_apply]
  have hYan : AnalyticOnNhd ℂ Y V :=
    (differentiableOn_comp_ofComplex_image hy).analyticOnNhd V.isOpen
  have hYsol : E.IsSolution Y := by
    refine (isSolution_covariantOrdinaryEquation_iff _ _ _ _ _ Y).mpr ⟨hYan, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h0 : R.apply k y w = 0 := by
      have h := apply_sub_eqOn R k hU hy₁ hy₂ hw
      simp only [hsol₁ w hw, hsol₂ w hw, sub_self] at h
      exact h
    rw [apply_apply, Fin.sum_univ_castSucc, hmonic w hw, one_mul] at h0
    simpa only [hYy, ofComplex_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
      Fin.val_castSucc, Fin.val_last, add_comm] using h0
  have hjet₀ : covariantJetEquiv k (r + 1) (ofComplex (z₀ : ℂ))
      (fun m ↦ iteratedDeriv m Y (z₀ : ℂ)) = 0 := by
    rw [covariantJetEquiv_apply_ofComplex k (r + 1) Y z₀.im_pos (hYan _ ⟨z₀, hz₀, rfl⟩),
      hYy, ofComplex_apply]
    have h := jet_sub_eqOn (r + 1) k hU hy₁ hy₂ hz₀
    rw [Pi.sub_apply, hjet, sub_self, jet_eq] at h
    exact h
  have hderiv : ∀ m : Fin (r + 1),
      iteratedDeriv m Y (z₀ : ℂ) = iteratedDeriv m (0 : ℂ → ℂ) (z₀ : ℂ) := by
    intro m
    rw [show iteratedDeriv (m : ℕ) (0 : ℂ → ℂ) (z₀ : ℂ) = 0 by simp]
    simpa using congrFun ((map_eq_zero_iff _ (LinearEquiv.injective _)).mp hjet₀) m
  have hYzero := hYsol.eqOn_of_isPreconnected_of_iteratedDeriv_eq hVconn
    E.isSolution_zero ⟨z₀, hz₀, rfl⟩ hderiv
  intro w hw
  have h := hYzero ⟨w, hw, rfl⟩
  simp only [Y, y, Function.comp_apply, ofComplex_apply, Pi.zero_apply, Pi.sub_apply] at h
  exact sub_eq_zero.mp h

end SerreOperator
end MultisolutionCrum
end
end TauCeti
