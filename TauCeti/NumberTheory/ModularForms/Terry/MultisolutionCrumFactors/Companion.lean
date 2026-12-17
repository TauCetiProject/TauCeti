/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import TauCeti.NumberTheory.ModularForms.Terry.MultisolutionCrumFactors.SerreCalculus
public import TauCeti.Analysis.ODE.Complex.LinearSystem

/-!
# Companion systems and local lifting for finite Serre operators

The companion matrix and forcing vector turn a monic Serre equation into a complex linear
system. Local lifting and uniqueness retain the original open-domain hypotheses.
-/

open Matrix UpperHalfPlane Derivative TauCeti.UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti
public noncomputable section
namespace MultisolutionCrum
namespace SerreOperator

/-- The companion matrix for a monic Serre equation of positive order.  The state has entries
`y, ∂ₖy, ..., ∂ₖ^[r]y`; the last row eliminates `∂ₖ^[r+1]y` using the equation, while every
other row records the relation between ordinary and Serre derivatives.  It is defined on `ℂ`
so that it can be fed directly to the native complex linear-system existence theorem. -/
def companionMatrix {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ) (z : ℂ) :
    (Fin (r + 1) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ) :=
  let C : ℂ := 2 * Real.pi * Complex.I
  let w : ℍ := UpperHalfPlane.ofComplex z
  ContinuousLinearMap.pi <| Fin.lastCases
    ((∑ j : Fin (r + 1),
        (-C * R.coeff j.castSucc w) •
          (ContinuousLinearMap.proj j : (Fin (r + 1) → ℂ) →L[ℂ] ℂ)) +
      (C * (((k : ℂ) + 2 * r) * 12⁻¹) * EisensteinSeries.E2 w) •
        (ContinuousLinearMap.proj (Fin.last r) : (Fin (r + 1) → ℂ) →L[ℂ] ℂ))
    (fun j ↦
      C • (ContinuousLinearMap.proj j.succ : (Fin (r + 1) → ℂ) →L[ℂ] ℂ) +
        (C * (((k : ℂ) + 2 * (j : ℕ)) * 12⁻¹) * EisensteinSeries.E2 w) •
          (ContinuousLinearMap.proj j.castSucc : (Fin (r + 1) → ℂ) →L[ℂ] ℂ))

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
  simp [companionMatrix]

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
  simp [companionMatrix]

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
  apply Fin.lastCases
    (motive := fun i ↦ DifferentiableOn ℂ
      (fun z ↦ (e.symm (companionMatrix R k z)) i) V)
  · suffices DifferentiableOn ℂ
        (fun z ↦
          (∑ j : Fin (r + 1),
              (-(2 * Real.pi * Complex.I) *
                  R.coeff j.castSucc (UpperHalfPlane.ofComplex z)) •
                (ContinuousLinearMap.proj j :
                  (Fin (r + 1) → ℂ) →L[ℂ] ℂ)) +
            ((2 * Real.pi * Complex.I) *
                (((k : ℂ) + 2 * r) * 12⁻¹) *
                  EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) •
              (ContinuousLinearMap.proj (Fin.last r) :
                (Fin (r + 1) → ℂ) →L[ℂ] ℂ)) V by
      simpa [e, companionMatrix]
    fun_prop
  · intro j
    suffices DifferentiableOn ℂ
        (fun z ↦
          (2 * Real.pi * Complex.I) •
              (ContinuousLinearMap.proj j.succ :
                (Fin (r + 1) → ℂ) →L[ℂ] ℂ) +
            ((2 * Real.pi * Complex.I) *
                (((k : ℂ) + 2 * (j : ℕ)) * 12⁻¹) *
                  EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) •
              (ContinuousLinearMap.proj j.castSucc :
                (Fin (r + 1) → ℂ) →L[ℂ] ℂ)) V by
      simpa [e, companionMatrix]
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

/-- Native analytic existence and uniqueness for the explicit Serre companion system, with every
entry of the prescribed vector `v₀` serving as an initial system state. At upper-half-plane
points, `companionSolution_jet_eqOn` identifies the state with the Serre jet. -/
theorem exists_companionSolution {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (q : ℍ → ℂ) {z₀ : ℂ} {ρ : ENNReal} (hρ : 0 < ρ)
    (hA : DifferentiableOn ℂ (companionMatrix R k) (Metric.eball z₀ ρ))
    (hb : DifferentiableOn ℂ (companionForcing (r := r) q) (Metric.eball z₀ ρ))
    (v₀ : Fin (r + 1) → ℂ) :
    ∃ v : ℂ → (Fin (r + 1) → ℂ),
      DifferentiableOn ℂ v (Metric.eball z₀ ρ) ∧
      v z₀ = v₀ ∧
      (∀ z ∈ Metric.eball z₀ ρ,
        HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z) ∧
      ∀ u : ℂ → (Fin (r + 1) → ℂ),
        (∀ z ∈ Metric.eball z₀ ρ,
          HasDerivAt u (companionMatrix R k z (u z) + companionForcing q z) z) →
        u z₀ = v₀ → Set.EqOn u v (Metric.eball z₀ ρ) := by
  obtain ⟨v, hvps, hv₀, hv, huniq⟩ :=
    TauCeti.exists_hasFPowerSeriesOnBall_hasDerivAt_clm_apply_add hρ hA hb v₀
  exact ⟨v, hvps.differentiableOn, hv₀, hv, huniq⟩

/-- One nonfinal row of the companion system says exactly that the next state coordinate is the
next changing-weight Serre derivative of the preceding coordinate. -/
theorem companionSolution_serre_succ {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (q : ℍ → ℂ) {S : Set ℂ} (hS : IsOpen S) (v : ℂ → (Fin (r + 1) → ℂ))
    (hv : ∀ z ∈ S,
      HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z)
    (j : Fin r) {F : ℍ → ℂ}
    (hF : Set.EqOn F (fun w : ℍ ↦ v w j.castSucc) (((↑) : ℍ → ℂ) ⁻¹' S)) :
    Set.EqOn (Derivative.serreDerivative ((k : ℂ) + 2 * (j : ℕ)) F)
      (fun w : ℍ ↦ v w j.succ) (((↑) : ℍ → ℂ) ⁻¹' S) := by
  intro w hw
  have hcoord : HasDerivAt (fun z : ℂ ↦ v z j.castSucc)
      (companionMatrix R k (w : ℂ) (v w) j.castSucc +
        companionForcing q w j.castSucc) (w : ℂ) := by
    simpa [Pi.add_apply] using (hasDerivAt_pi.mp (hv w hw)) j.castSucc
  have heq : F =ᶠ[𝓝 w] (fun u : ℍ ↦ v u j.castSucc) :=
    hF.eventuallyEq_of_mem
      ((hS.preimage UpperHalfPlane.continuous_coe).mem_nhds hw)
  rw [Derivative.serreDerivative_apply,
    normalizedDerivOfComplex_eq_of_eventuallyEq heq, heq.self_of_nhds,
    normalizedDerivOfComplex_restrict_of_hasDerivAt w hcoord]
  simp only [companionMatrix_castSucc, companionForcing_castSucc, add_zero]
  rw [UpperHalfPlane.ofComplex_apply]
  have hC : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    Complex.two_pi_I_ne_zero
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
      Set.EqOn (serreIterate k j (fun u : ℍ ↦ v u 0)) (fun w : ℍ ↦ v w j)
        (((↑) : ℍ → ℂ) ⁻¹' S) := by
    refine Fin.induction ?_ (fun j ih ↦ ?_)
    · intro w _hw
      rfl
    · have ih' : Set.EqOn (serreIterate k (j : ℕ) (fun u : ℍ ↦ v u 0))
          (fun w : ℍ ↦ v w j.castSucc) (((↑) : ℍ → ℂ) ⁻¹' S) := by
        simpa only [Fin.val_castSucc] using ih
      change Set.EqOn (serreIterate k ((j : ℕ) + 1) (fun u : ℍ ↦ v u 0))
          (fun w : ℍ ↦ v w j.succ) (((↑) : ℍ → ℂ) ⁻¹' S)
      simpa only [serreIterate_succ] using
        companionSolution_serre_succ R k q hS v hv j ih'
  intro w hw
  funext j
  exact hcoord j hw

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
  have heq : serreIterate k r y =ᶠ[𝓝 w] (fun u : ℍ ↦ v u (Fin.last r)) := by
    have heqOn : Set.EqOn (serreIterate k r y) (fun u : ℍ ↦ v u (Fin.last r))
        (((↑) : ℍ → ℂ) ⁻¹' S) := by
      intro u hu
      exact congrFun (hjet hu) (Fin.last r)
    exact heqOn.eventuallyEq_of_mem
      ((hS.preimage UpperHalfPlane.continuous_coe).mem_nhds hw)
  have htop : serreIterate k (r + 1) y w =
      q w - ∑ j : Fin (r + 1), R.coeff j.castSucc w * v w j := by
    rw [serreIterate_succ, Derivative.serreDerivative_apply,
      normalizedDerivOfComplex_eq_of_eventuallyEq heq, heq.self_of_nhds,
      normalizedDerivOfComplex_restrict_of_hasDerivAt w hlast]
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
    field_simp [hC]
    ring
  change R.apply k y w = q w
  rw [apply_apply]
  change (∑ j : Fin (r + 2), R.coeff j w * serreIterate k j y w) = q w
  rw [Fin.sum_univ_castSucc, hR w hw, one_mul]
  change (∑ j : Fin (r + 1), R.coeff j.castSucc w * serreIterate k j y w) +
      serreIterate k (r + 1) y w = q w
  rw [htop]
  have hsum : (∑ j : Fin (r + 1), R.coeff j.castSucc w * serreIterate k j y w) =
      ∑ j : Fin (r + 1), R.coeff j.castSucc w * v w j := by
    apply Finset.sum_congr rfl
    intro j _hj
    have hjv : serreIterate k j y w = v w j := by
      change jet (r + 1) k (fun u : ℍ ↦ v u 0) w j = v w j
      exact congrFun (hjet hw) j
    rw [hjv]
  rw [hsum]
  ring

/-- Global monicity specializes the localized companion-system equation. -/
theorem companionSolution_apply_eqOn_of_isMonic {r : ℕ} (R : SerreOperator (r + 1)) (hR : R.IsMonic)
    (k : ℤ) (q : ℍ → ℂ) {S : Set ℂ} (hS : IsOpen S)
    (v : ℂ → (Fin (r + 1) → ℂ))
    (hv : ∀ z ∈ S,
      HasDerivAt v (companionMatrix R k z (v z) + companionForcing q z) z) :
    Set.EqOn (fun w : ℍ ↦ R.apply k (fun u : ℍ ↦ v u 0) w) q
      (((↑) : ℍ → ℂ) ⁻¹' S) := by
  exact companionSolution_apply_eqOn R k q hS
    (fun w _ ↦ congrFun ((isMonic_iff R).mp hR) w) v hv

/-- Local monicity is sufficient for the local lifting theorem; no behavior of the leading
coefficient outside the regular domain is needed. -/
theorem exists_local_monic_lift_on {r : ℕ} (R : SerreOperator (r + 1))
    (k : ℤ) (q : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hmonic : ∀ z, z ∈ U → R.coeff (Fin.last (r + 1)) z = 1)
    (hR : ∀ j, MDiff[U] (R.coeff j)) (hq : MDiff[U] q)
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
      exact (differentiableOn_comp_ofComplex_image (hR j.castSucc)).mono hball
    · exact (differentiableOn_comp_ofComplex_image
        E2_mdifferentiable.mdifferentiableOn).mono hball
  have hb : DifferentiableOn ℂ (companionForcing (r := r) q)
      (Metric.eball (z₀ : ℂ) ρ) :=
    companionForcing_differentiableOn q
      ((differentiableOn_comp_ofComplex_image hq).mono hball)
  obtain ⟨v, hvdiff, hv₀, hv, _⟩ := exists_companionSolution R k q hρ hA hb v₀
  let y : ℍ → ℂ := fun z ↦ v z 0
  have hy : MDiff[((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ] y := by
    have hcoord : DifferentiableOn ℂ (fun z ↦ v z 0) (Metric.eball (z₀ : ℂ) ρ) := by
      have hcoord' := (ContinuousLinearMap.proj (0 : Fin (r + 1))).differentiable
        |>.comp_differentiableOn hvdiff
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

/-- A monic positive-order Serre operator is locally surjective on holomorphic functions, with
an arbitrary prescribed initial Serre jet at the center. -/
theorem exists_local_monic_lift {r : ℕ} (R : SerreOperator (r + 1)) (hmonic : R.IsMonic)
    (k : ℤ) (q : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hR : ∀ j, MDiff[U] (R.coeff j)) (hq : MDiff[U] q)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) (v₀ : Fin (r + 1) → ℂ) :
    ∃ ρ : ENNReal, 0 < ρ ∧
      Metric.eball (z₀ : ℂ) ρ ⊆ ((↑) : ℍ → ℂ) '' U ∧
      ∃ y : ℍ → ℂ,
        MDiff[((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ] y ∧
        SerreOperator.jet (r + 1) k y z₀ = v₀ ∧
        Set.EqOn (fun z ↦ R.apply k y z) q
          (((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ) := by
  exact exists_local_monic_lift_on R k q hU
    (fun z _ ↦ congrFun ((isMonic_iff R).mp hmonic) z) hR hq hz₀ v₀

/-- The Serre jet of a holomorphic solution of a locally monic homogeneous equation satisfies
the associated first-order companion system. -/
theorem jet_hasDerivAt_companion {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    (y : ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U) (hy : MDiff[U] y)
    (hmonic : ∀ z, z ∈ U → R.coeff (Fin.last (r + 1)) z = 1)
    (hsol : ∀ z, z ∈ U → R.apply k y z = 0) {w : ℍ} (hw : w ∈ U) :
    HasDerivAt (fun z : ℂ ↦ jet (r + 1) k y (UpperHalfPlane.ofComplex z))
      (companionMatrix R k (w : ℂ) (jet (r + 1) k y w)) (w : ℂ) := by
  rw [hasDerivAt_pi]
  intro i
  apply Fin.lastCases (motive := fun i ↦
    HasDerivAt (fun z : ℂ ↦ jet (r + 1) k y (UpperHalfPlane.ofComplex z) i)
      (companionMatrix R k (w : ℂ) (jet (r + 1) k y w) i) (w : ℂ))
  · have hdiff := hasDerivAt_comp_ofComplex_normalizedDeriv
      ((serreIterate_mdifferentiableOn k hU hy r).mdifferentiableAt (hU.mem_nhds hw))
    simp_rw [jet_apply, Fin.val_last]
    rw [companionMatrix_last, UpperHalfPlane.ofComplex_apply]
    convert hdiff using 1 <;> try rfl
    have happ := hsol w hw
    rw [ apply_apply, Fin.sum_univ_castSucc, hmonic w hw, one_mul] at happ
    simp only [Fin.val_castSucc, Fin.val_last] at happ
    simp only [jet_apply, Fin.val_last]
    have htop : serreIterate k (r + 1) y w =
        -(∑ j : Fin (r + 1), R.coeff j.castSucc w * serreIterate k j y w) := by
      exact eq_neg_of_add_eq_zero_right happ
    have hrec := congrFun (serreIterate_succ k r y) w
    rw [Derivative.serreDerivative_apply] at hrec
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    linear_combination
      (2 * Real.pi * Complex.I) * hrec - (2 * Real.pi * Complex.I) * htop
  · intro j
    have hdiff := hasDerivAt_comp_ofComplex_normalizedDeriv
      ((serreIterate_mdifferentiableOn k hU hy j).mdifferentiableAt (hU.mem_nhds hw))
    simp_rw [jet_apply, Fin.val_castSucc]
    rw [companionMatrix_castSucc, UpperHalfPlane.ofComplex_apply]
    convert hdiff using 1 <;> try rfl
    simp only [jet_apply, Fin.val_succ, Fin.val_castSucc]
    rw [serreIterate_succ, Derivative.serreDerivative_apply]
    ring

/-- Two holomorphic solutions of a locally monic Serre equation on an open preconnected domain
are equal when their full initial Serre jets agree. -/
theorem eqOn_of_solution_eq_jet {r : ℕ} (R : SerreOperator (r + 1)) (k : ℤ)
    {U : Set ℍ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    (hR : ∀ j, MDiff[U] (R.coeff j))
    (hmonic : ∀ z, z ∈ U → R.coeff (Fin.last (r + 1)) z = 1)
    {y₁ y₂ : ℍ → ℂ} (hy₁ : MDiff[U] y₁) (hy₂ : MDiff[U] y₂)
    (hsol₁ : ∀ z, z ∈ U → R.apply k y₁ z = 0)
    (hsol₂ : ∀ z, z ∈ U → R.apply k y₂ z = 0)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) (hjet : jet (r + 1) k y₁ z₀ = jet (r + 1) k y₂ z₀) :
    Set.EqOn y₁ y₂ U := by
  let V : Set ℂ := ((↑) : ℍ → ℂ) '' U
  let v₁ : ℂ → Fin (r + 1) → ℂ := fun z ↦ jet (r + 1) k y₁ (UpperHalfPlane.ofComplex z)
  let v₂ : ℂ → Fin (r + 1) → ℂ := fun z ↦ jet (r + 1) k y₂ (UpperHalfPlane.ofComplex z)
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hVconn : IsPreconnected V :=
    hUconn.image _ UpperHalfPlane.continuous_coe.continuousOn
  have hv₁diff : DifferentiableOn ℂ v₁ V := by
    rw [differentiableOn_pi]
    intro j
    exact differentiableOn_comp_ofComplex_image
      (serreIterate_mdifferentiableOn k hU hy₁ j)
  have hv₂diff : DifferentiableOn ℂ v₂ V := by
    rw [differentiableOn_pi]
    intro j
    exact differentiableOn_comp_ofComplex_image
      (serreIterate_mdifferentiableOn k hU hy₂ j)
  have hA : DifferentiableOn ℂ (companionMatrix R k) V := by
    apply companionMatrix_differentiableOn
    · intro j
      exact differentiableOn_comp_ofComplex_image (hR j.castSucc)
    · exact differentiableOn_comp_ofComplex_image E2_mdifferentiable.mdifferentiableOn
  have hv₁ode : ∀ z ∈ V, HasDerivAt v₁ (companionMatrix R k z (v₁ z)) z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    simpa [v₁, UpperHalfPlane.ofComplex_apply] using
      jet_hasDerivAt_companion R k y₁ hU hy₁ hmonic hsol₁ hw
  have hv₂ode : ∀ z ∈ V, HasDerivAt v₂ (companionMatrix R k z (v₂ z)) z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    simpa [v₂, UpperHalfPlane.ofComplex_apply] using
      jet_hasDerivAt_companion R k y₂ hU hy₂ hmonic hsol₂ hw
  have hzV : (z₀ : ℂ) ∈ V := ⟨z₀, hz₀, rfl⟩
  have hvEq : Set.EqOn v₁ v₂ V := by
    apply TauCeti.eqOn_of_hasDerivAt_clm_apply_add
      (A := companionMatrix R k) (b := fun _ ↦ 0)
      hV hVconn hzV (hA.analyticOnNhd hV (z₀ : ℂ) hzV) hv₁diff hv₂diff
    · filter_upwards [hV.mem_nhds hzV] with z hz
      simpa only [Pi.zero_apply, add_zero] using (hv₁ode z hz)
    · filter_upwards [hV.mem_nhds hzV] with z hz
      simpa only [Pi.zero_apply, add_zero] using (hv₂ode z hz)
    · simpa [v₁, v₂, UpperHalfPlane.ofComplex_apply] using hjet
  intro z hz
  have hzEq := congrFun (hvEq ⟨z, hz, rfl⟩) (0 : Fin (r + 1))
  simpa [v₁, v₂, jet_apply, UpperHalfPlane.ofComplex_apply] using hzEq

end SerreOperator
end MultisolutionCrum
end
end TauCeti
