/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Propagator
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LinearizedFlow
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder

/-!
# The index of a propagator carried by a frame

Let `(M, σ)` be a symplectic manifold, `γ` a loop in `M`, `Φ_t : T_(γ 0) M ≃ T_(γ t) M` a family of
linear symplectic maps, such as the linearized flow along a Hamiltonian orbit, and `ρ` a symplectic
frame along `γ` modelled on a complex inner product space `F` with the form `Im ⟪·, ·⟫`. At a
cylindrical end asymptotic to `γ`, a Cauchy–Riemann operator read in a frame converging to `ρ`
approaches a stationary operator `∂s + i (∂t - S_t)`, and the frame carries the propagator of `S` to
`Φ`. This file reads off the two inputs of the index theory of cylindrical ends: the return map of
`S` has no eigenvalue `1` when `Φ_1` fixes no nonzero vector, and the Conley–Zehnder index of the
propagator of `S` is the index of `Φ` read in the frame `ρ`.

The case of interest is that of a contractible one-periodic orbit `x` of a Hamiltonian, with a
unitary frame near it (`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). There `Φ_t` is the linearized
flow `dφ_{0,t}(x(0))`, the frame `ρ_t = Φ_t ∘ Ψ_t` is the value of the unitary frame on the orbit
(see `TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.ConleyZehnder`), and
`S_t = -Ψ_t⁻¹ Ψ'_t`.

## Main results

* `TauCeti.Floer.not_hasEigenvalue_dysonSeriesLeft_of_forall_apply_eq`: nondegeneracy of the return
  map.
* `TauCeti.Floer.not_hasEigenvalue_dysonSeriesLeft_of_forall_apply_symm_eq`: nondegeneracy of the
  return map at an output end, where the end chart runs backwards along the loop.
* `TauCeti.Floer.conleyZehnderIndex_propagatorPath_eq_frameConleyZehnderIndex`: the index of the
  propagator.
* `TauCeti.Floer.conleyZehnderIndex_propagatorPath_eq_neg_frameConleyZehnderIndex`: the index of the
  propagator at an output end.
* `TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.apply_dysonSeriesLeft_eq_orbitLinearizedFlow`: the
  frame along an orbit given by a unitary frame near it carries the propagator of the coefficient of
  the orbit to the linearized flow.
* `TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.exists_loop_trivializedCoeff`: the coefficient of a
  nondegenerate orbit as a loop with nondegenerate return map.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold InnerProductSpace

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {x : M} {γ : Path x x} {ρ : ∀ t, F ≃L[ℝ] TangentSpace I (γ t)}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)} {S : ℝ → F →L[ℝ] F}

/-- If a periodic frame carries the propagator of `S` to a family `Φ` along the loop and `Φ(1)`
fixes no nonzero vector, the return map of `S` does not have the eigenvalue `1`. -/
theorem not_hasEigenvalue_dysonSeriesLeft_of_forall_apply_eq (hρp : ∀ v, (ρ 0 v : E) = ρ 1 v)
    (hS : ∀ (t : 𝕀) v, ρ t (dysonSeriesLeft S t v) = Φ t (ρ 0 v)) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv₁ : dysonSeriesLeft S ((1 : 𝕀) : ℝ) v = v := by simpa using hv.apply_eq_smul
  refine hv.2 ((ρ 0).map_eq_zero_iff.1 (hΦ₁ _ ?_))
  have h₁ := hS 1 v
  rw [hv₁] at h₁
  exact h₁.symm.trans (hρp v).symm

/-- **Nondegeneracy at an output end.** At an output the positive end chart runs backwards along the
loop. If a periodic frame, read backwards along the loop, carries the propagator of `S` to the
reversal of a family `Φ` which starts at the identity, and `Φ(1)` fixes no nonzero vector, the
return map of `S` does not have the eigenvalue `1`. -/
theorem not_hasEigenvalue_dysonSeriesLeft_of_forall_apply_symm_eq (hρp : ∀ v, (ρ 0 v : E) = ρ 1 v)
    (hS : ∀ (t : 𝕀) v w, ρ 1 v = Φ 1 w →
      ρ (unitInterval.symm t) (dysonSeriesLeft S t v) = Φ (unitInterval.symm t) w)
    (hΦ₀ : ∀ v, Φ 0 v = v) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv₁ : dysonSeriesLeft S ((1 : 𝕀) : ℝ) v = v := by simpa using hv.apply_eq_smul
  let w := (Φ 1).symm (ρ 1 v)
  have hw : ρ 1 v = Φ 1 w := ((Φ 1).apply_symm_apply _).symm
  have h₁ := hS 1 v w hw
  rw [hv₁, unitInterval.symm_one, hΦ₀] at h₁
  refine hv.2 ((ρ 0).map_eq_zero_iff.1 (h₁.trans (hΦ₁ w ?_)))
  exact (hw.symm.trans (hρp v).symm).trans h₁

/-- If a symplectic frame carries the propagator of `S` to a family `Φ` along the loop, the
propagator of `S` has the index of `Φ` in the frame. -/
theorem conleyZehnderIndex_propagatorPath_eq_frameConleyZehnderIndex [FiniteDimensional ℂ F]
    [FiniteDimensional ℝ E] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
    (hρ : IsSymplecticFrame σ (imInnerSymplecticForm F) γ ρ)
    (hΦ : Continuous fun p : 𝕀 × TangentSpace I (γ 0) ↦ (⟨γ p.1, Φ p.1 p.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hSc : Continuous S)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hS : ∀ (t : 𝕀) v, ρ t (dysonSeriesLeft S t v) = Φ t (ρ 0 v)) :
    (imInnerSymplecticForm F).conleyZehnderIndex (propagatorPath hSc)
        (imInnerSymplecticForm_propagatorPath_apply hSc hSω) =
      frameConleyZehnderIndex (imInnerSymplecticForm F) hρ hΦ hΦσ := by
  rw [frameConleyZehnderIndex_def]
  refine (imInnerSymplecticForm F).conleyZehnderIndex_congr _ _ _ fun t ↦ ?_
  ext v
  rw [framePath_apply, ← hS t v, ContinuousLinearEquiv.symm_apply_apply, propagatorPath_apply]

/-- **The index of the propagator at an output end.** At an output the positive end chart runs
backwards along the loop. If a symplectic frame, read backwards along the loop, carries the
propagator of `S` to the reversal of a family `Φ` which starts at the identity, the propagator of
`S` has minus the index of `Φ` in the frame. -/
theorem conleyZehnderIndex_propagatorPath_eq_neg_frameConleyZehnderIndex [FiniteDimensional ℂ F]
    [FiniteDimensional ℝ E] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
    (hρ : IsSymplecticFrame σ (imInnerSymplecticForm F) γ ρ)
    (hΦ : Continuous fun p : 𝕀 × TangentSpace I (γ 0) ↦ (⟨γ p.1, Φ p.1 p.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hSc : Continuous S)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hS : ∀ (t : 𝕀) v w, ρ 1 v = Φ 1 w →
      ρ (unitInterval.symm t) (dysonSeriesLeft S t v) = Φ (unitInterval.symm t) w)
    (hΦ₀ : ∀ v, Φ 0 v = v) :
    (imInnerSymplecticForm F).conleyZehnderIndex (propagatorPath hSc)
        (imInnerSymplecticForm_propagatorPath_apply hSc hSω) =
      -frameConleyZehnderIndex (imInnerSymplecticForm F) hρ hΦ hΦσ := by
  rw [frameConleyZehnderIndex_def]
  refine (imInnerSymplecticForm F).conleyZehnderIndex_eq_neg_of_apply_apply_eq _ _ _ _ ?_
    fun t v ↦ ?_
  · ext v
    simp [hΦ₀]
  · rw [framePath_apply, propagatorPath_apply]
    refine ((ρ (unitInterval.symm t)).symm_apply_eq.2 ?_).symm
    exact (hS t _ (ρ 0 v) ((ρ 1).apply_symm_apply _)).symm

end TauCeti.Floer

/-! ### The frame along an orbit -/

namespace TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame

open TauCeti.Manifold

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}

variable [BoundarylessManifold I M] {hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M))}
  {ρ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x t)}

/-- The frame `ρ_t = dφ_{0,t}(x(0)) ∘ Ψ_t` along an orbit carries the propagator of the coefficient
`S_t = -Ψ_t⁻¹ Ψ'_t` of the orbit to the linearized flow. Here `φ` is the flow of `H`, and the family
`Ψ` may come from a unitary frame for another Hamiltonian `G`, such as the end Hamiltonian of a
surface with `H` at the end. -/
theorem apply_dysonSeriesLeft_eq_orbitLinearizedFlow [FiniteDimensional ℂ F] {G : ℝ → M → ℝ}
    (hΘ : σ.IsUnitaryOrbitFrame J G (x.val 0) Θ Ψ)
    (hρ : ∀ t v, ρ t v = orbitLinearizedFlow hX x t (Ψ t v)) (t : 𝕀) (v : F) :
    ρ t (dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v) =
      orbitLinearizedFlow hX x t (ρ 0 v) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have h₀ : (ρ 0 v : E) = Ψ 0 v :=
    (hρ 0 v).trans ((orbitLinearizedFlow_zero hX x _).trans (by rw [Set.Icc.coe_zero]))
  exact (hρ t _).trans (congrArg (orbitLinearizedFlow hX x t)
    ((hΘ.apply_dysonSeriesLeft t v).trans h₀.symm))

/-- The frame `ρ_t = dφ_{0,t}(x(0)) ∘ Ψ_t` along a one-periodic orbit closes up. -/
theorem apply_zero_eq_apply_one (hΘ : σ.IsUnitaryOrbitFrame J H (x.val 0) Θ Ψ)
    (hρ : ∀ t v, ρ t v = orbitLinearizedFlow hX x t (Ψ t v)) (v : F) : (ρ 0 v : E) = ρ 1 v := by
  have h (t : 𝕀) := (hρ t v).trans (orbitLinearizedFlow_apply hX x t _)
  have h₁ := hΘ.mfderiv_add_one 0 v
  rw [zero_add] at h₁
  refine (h 0).trans (Eq.trans ?_ (h 1).symm)
  rw [Set.Icc.coe_zero, Set.Icc.coe_one]
  exact h₁.symm

/-- **The coefficient of a nondegenerate orbit as a loop.** Let `σ` be a nondegenerate two-form, not
necessarily closed. For a unitary frame near a nondegenerate contractible one-periodic orbit `x` of
a periodic Hamiltonian `H` with `C¹` Hamiltonian vector field, with the family `Ψ`, the coefficient
`S_t = -Ψ_t⁻¹ Ψ'_t` of the orbit is a loop `S` on the circle which is infinitesimally symplectic for
`Im ⟪·, ·⟫` and whose return map has no eigenvalue `1`. -/
theorem exists_loop_trivializedCoeff [FiniteDimensional ℂ F]
    (hΘ : σ.IsUnitaryOrbitFrame J H (x.val 0) Θ Ψ) (hσ : σ.IsNondegenerate)
    (hHp : Function.Periodic H 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hx : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x.val 0)) :
    ∃ S : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      (fun t : ℝ ↦ S t) = trivializedCoeff Ψ (fun _ ↦ 0) ∧
      (∀ θ v w, (⟪S θ v, w⟫_ℂ).im + (⟪v, S θ w⟫_ℂ).im = 0) ∧
      ¬ Module.End.HasEigenvalue
        ((dysonSeriesLeft (fun r : ℝ ↦ S r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hγ := (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1
  have hfix : Function.IsFixedPt
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 (0 + 1)) (x.val 0) :=
    (timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ 0 (0 + 1)).trans
      ((mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).2 0)
  have hper := hΘ.periodic_trivializedCoeff hX hHp
    (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 (0 + 1)) hfix
  let S : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
    ⟨hper.lift, hΘ.contDiff_trivializedCoeff.continuous.quotient_liftOn' _⟩
  have hS : (fun t : ℝ ↦ S t) = trivializedCoeff Ψ (fun _ ↦ 0) :=
    funext fun t ↦ hper.lift_coe t
  refine ⟨S, hS, fun θ v w ↦ ?_, ?_⟩
  · induction θ using QuotientAddGroup.induction_on with
    | H t => exact hΘ.im_inner_trivializedCoeff_add_eq_zero hσ t v w
  · choose e he using hΘ.isInvertible
    let ρ (t : 𝕀) : F ≃L[ℝ] TangentSpace I (orbitLoop x t) :=
      (e t : F ≃L[ℝ] TangentSpace I (orbitLoop x 0)).trans (orbitLinearizedFlow hX x t)
    have hρ (t : 𝕀) (v : F) : ρ t v = orbitLinearizedFlow hX x t (Ψ t v) :=
      congrArg (orbitLinearizedFlow hX x t) (DFunLike.congr_fun (he t) v)
    rw [hS]
    exact Floer.not_hasEigenvalue_dysonSeriesLeft_of_forall_apply_eq
      (hΘ.apply_zero_eq_apply_one hρ) (hΘ.apply_dysonSeriesLeft_eq_orbitLinearizedFlow hρ)
      ((isNondegenerateFixedPt_iff_orbitLinearizedFlow hX x).1 hx)

end TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame
