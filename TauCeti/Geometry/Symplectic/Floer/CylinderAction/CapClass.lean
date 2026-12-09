/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Area
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The energy of a Floer cylinder at cap classes of its asymptotic loops

Let `u : ℝ × ℝ → M` be a smooth map of period one in its second coordinate into a closed manifold,
whose loops `t ↦ u(s, t)` converge to loops `γ₀` as `s → -∞` and `γ₁` as `s → ∞`, in `C¹` through
charts as the loops of a finite-energy Floer cylinder converge at nondegenerate orbits. Its loops
sweep out a free homotopy of loops from `γ₁` to `γ₀` (`TauCeti.cylinderLoopHomotopy`), along which
cap classes `κ₁` of `γ₁` lift to cap classes of `γ₀`
(`TauCeti.Floer.SphericalCapClass.transportAlong`). The differentials and continuation maps of
capped Floer theory count Floer cylinders in the class `κ₁ ⊔_u -ᵥ κ₀` of the period group relative
to cap classes `κ₁`, `κ₀` of the two ends, where `κ₁ ⊔_u` is the lift of `κ₁` along `u`. This file
computes the area of the lifted cap class and writes the energy identity of a Floer cylinder in
these terms.

* **The area of the lifted cap class.** For a closed `C¹` two-form `σ` and a homomorphism `ω` on
  `H₂(M; ℤ)` agreeing with the integral of `σ` on spheres, the integrals of `u^* σ` over the
  rectangles `[-T, T] × [0, 1]` converge to `area (κ₁ ⊔_u) - area κ₁`
  (`TauCeti.Floer.SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area`), so
  that, if `u^* σ` is integrable over the cylinder, `area (κ₁ ⊔_u) = area κ₁ + ∫ u^* σ`
  (`TauCeti.Floer.SphericalCapClass.area_transportAlong_cylinderLoopHomotopy_eq_add_setIntegral`):
  gluing the cylinder to a cap adds its symplectic area.
* **The energy identity at cap classes.** For a perturbation `K = K_s ds + K_t dt` which is `H₀ dt`
  on `s ≤ -c` and `H₁ dt` on `s ≥ c`, with curvature `R_K` integrable along `u`, the energies of `u`
  over the rectangles `[-T, T] × [0, 1]` converge to

  `A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + ω(κ₁ ⊔_u -ᵥ κ₀) - ∫ R_K(u)`,

  where `A_H(γ, κ)` is the capped action `TauCeti.Floer.SphericalCapClass.action`. So when the
  energy density is integrable this is the energy of `u`
  (`integral_floerEnergyDensity_eq_action_sub_action` in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`). For a Floer cylinder, `K = H dt` and `R_K = 0`; for a
  continuation cylinder, `K = H_s dt` and `R_K = ∂_s H`. No integrability of `u^* σ` is needed.
* **The energy cutoff and the lower area bound.** When `u` solves the Floer equation for almost
  complex structures tamed by `ω`, its energy density is nonnegative, and so integrable, and if
  `∫ R_K(u) ≥ -C`, its energy over every region of the cylinder is at most
  `A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + ω(κ₁ ⊔_u -ᵥ κ₀) + C`
  (`integrableOn_floerEnergyDensity_and_setIntegral_le_action_sub_action_add`), and this
  combination is at least `-C` (`neg_le_action_sub_action_of_isComplexLinearMap`). This is the
  lower bound on the area of the classes of Floer cylinders between given capped orbits behind the
  support of the matrices of the Floer differential and of continuation maps over the Novikov
  ring.

**Orientations.** The torsor `TauCeti.Floer.SphericalCapClass` orients caps from the loop to their
centre, so recapping by a class `B` lowers the capped action by the area of `B`
(`TauCeti.Floer.SphericalCapClass.action_vadd`), and the class `κ₁ ⊔_u -ᵥ κ₀` enters the identity
with a plus sign. For the lifted cap class `κ₀ = κ₁ ⊔_u` the area term vanishes, and the identity
is the drop `E = A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₁ ⊔_u)` of the capped action, from the input at
`s → ∞` to the output at `s → -∞`.

**The proof.** Cut `u` at the height `0`, whose loop is `γ`: lifting along `u` is lifting along its
upper half and then along its lower half
(`TauCeti.Floer.SphericalCapClass.transportAlong_cylinderLoopHomotopy_min_transportAlong_max`).
Reversed, the upper half is the free homotopy traced by `u` along `[0, ∞)`, and the lower half is
the one traced by the reflected cylinder `(s, t) ↦ u(-s, t)` along `[0, ∞)`. For each, the integrals
of `σ` over the rectangles `[0, T] × [0, 1]` converge to the change of area of a lifted cap
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`), and reflecting
the cylinder reverses the orientation of the rectangles
(`TauCeti.rectangleIntegral_comp_prodMap_neg_id`). The energy identity then follows from the
identity on the rectangles `[-T, T] × [0, 1]`
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`), whose Hamiltonian
terms converge to those of the asymptotic loops by dominated convergence.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1, on capped orbits and the energy of Floer
  cylinders.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits and the action filtration.
-/

public section

open Set Real Function MeasureTheory Filter CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {u : ℝ × ℝ → M}

/-- **The Hamiltonian terms along converging loops of a cylinder.** If the loops `t ↦ u(s, t)` of
a cylinder in a compact space converge in `C(I, M)` to a loop `γ'`, then for a continuous
time-dependent Hamiltonian `H` the terms `∫₀¹ H(t, u(s, t)) dt` converge to `∫₀¹ H(t, γ'(t)) dt`. -/
theorem tendsto_intervalIntegral_of_tendsto_cylinderLoops {H : ℝ → M → ℝ}
    (hH : Continuous (uncurry H)) (hu : Continuous u) {l : Filter ℝ} [l.IsCountablyGenerated]
    {x : M} {γ' : Path x x} (h : Tendsto (cylinderLoops u hu) l (𝓝 γ'.toContinuousMap)) :
    Tendsto (fun s ↦ ∫ t in (0 : ℝ)..1, H t (u (s, t))) l
      (𝓝 (∫ t in (0 : ℝ)..1, H t (γ'.extend t))) :=
  tendsto_intervalIntegral_comp_of_tendsto (Φ := uncurry H) (y := fun s t ↦ u (s, t))
    (x := fun t ↦ γ'.extend t) hH isCompact_univ
    (fun s ↦ (by fun_prop : Continuous fun t : ℝ ↦ u (s, t)).continuousOn)
    (fun _ _ _ ↦ mem_univ _) fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      rw [show γ'.extend t = γ' ⟨t, ht⟩ from Path.extend_extends' γ' ⟨t, ht⟩]
      have h' := ((continuous_eval_const (⟨t, ht⟩ : unitInterval)).tendsto _).comp h
      simpa only [comp_def, cylinderLoops_apply, Path.coe_toContinuousMap] using h'

end TauCeti

namespace TauCeti.Floer.SphericalCapClass

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M}
  {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
  {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
  {x₀ x₁ y : M} {γ₀ : Path x₀ x₀} {γ₁ : Path x₁ x₁} {γ : Path y y}

/-- The logit `log (r / (1 - r))` of a point `r` of the open unit interval is the height at which
the sigmoid takes the value `r`. -/
private theorem sigmoid_log_div_one_sub_eq {r : unitInterval} (hr : (r : ℝ) ∈ Ioo 0 1) :
    unitInterval.sigmoid (Real.log (r / (1 - r))) = r :=
  Subtype.ext <| by rw [unitInterval.coe_sigmoid, sigmoid_log_div_one_sub hr.1 hr.2]

/-- **The area of a cap lifted along a cylinder, from two half-cylinders.** Let `F₁` be a free
homotopy of loops from `γ₁` to the loop `γ` of `u` at height `0` whose reverse is traced by `u`
along `[0, ∞)`, and `F₀` one from `γ` to `γ₀` traced by the reflected cylinder `(s, t) ↦ u(-s, t)`
along `[0, ∞)`. Then the integrals of `σ` over `u` on `[-T, T] × [0, 1]` converge to the area of a
raw cap of `γ₁` lifted along `F₁` and then `F₀`, minus its own area. -/
private theorem tendsto_rectangleIntegral_area_transportAlong_transportAlong_sub
    (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (F₁ : ContinuousMap.HomotopyWith γ₁.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1)
    (hF₁ : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F₁.symm (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (F₀ : ContinuousMap.HomotopyWith γ.toContinuousMap γ₀.toContinuousMap fun g ↦ g 0 = g 1)
    (hF₀ : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F₀ (r, t) = u (-max (Real.log (r / (1 - r))) 0, t))
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (hc : ∃ v, IsSmoothBasedCap I γ v) (D : RawCap γ₁) :
    Tendsto (fun T ↦ rectangleIntegral σ u (-T, 0) (T, 1)) atTop
      (𝓝 (RawCap.area σ hc₀ (RawCap.transportAlong F₀ (RawCap.transportAlong F₁ D)) -
        RawCap.area σ hc₁ D)) := by
  -- The upper half: lifting back along the reverse of `F₁` returns `D`.
  have h₁ := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong hσ hdσ hu hup hξ₁ hξp₁
    hξΦ₁ hsrc₁ hconv₁ F₁.symm hF₁ hc hc₁ (RawCap.transportAlong F₁ D)
  rw [RawCap.transportAlong_symm_transportAlong] at h₁
  -- The lower half, traced by the reflected cylinder.
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ Prod.map Neg.neg id) :=
    hu.comp (contDiff_neg.prodMap contDiff_id).contMDiff
  have h₀ := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong hσ hdσ hv
    (fun z ↦ hup (-z.1, z.2)) hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ F₀ hF₀ hc hc₀
    (RawCap.transportAlong F₁ D)
  -- Reflecting the lower half reverses its rectangles, and the two halves add up.
  have h := h₁.sub h₀
  rw [sub_sub_sub_cancel_left] at h
  refine h.congr' (Eventually.of_forall fun T ↦ ?_)
  have hrefl := rectangleIntegral_comp_prodMap_neg_id σ (hu.mdifferentiable (by simp)) (0, 0) (T, 1)
  have hadd := rectangleIntegral_add_adjacent_fst (hσ.of_le (by norm_num)) (hu.of_le (by simp))
    (-T, 0) (T, 1) 0
  dsimp only at hrefl hadd ⊢
  rw [neg_zero] at hrefl
  rw [hrefl, ← hadd]
  simp only [rectangleIntegral_def]
  rw [intervalIntegral.integral_symm (a := -T) (b := 0)]
  abel

/-- **The area of a cap class lifted along a cylinder, as a limit.** Let `u` be a smooth map of
the plane of period one in its second coordinate into a compact manifold, whose loops converge in
`C(I, M)` to `γ₀` as `s → -∞` and `γ₁` as `s → ∞`, and in `C¹` through charts: beyond some height
`Φ₁ ∘ u` converges to the stationary cylinder of the loop `ξ₁` with its first derivative, and so
does the reflected cylinder `(s, t) ↦ Φ₀ (u(-s, t))` to that of `ξ₀`, as for a Floer cylinder at
nondegenerate orbits. Let `σ` be a closed `C¹` two-form and `ω` a homomorphism on `H₂(M; ℤ)`
which is the integral of `σ` on spherical classes based at the base points of `γ₀` and `γ₁`. If
`γ₀`, `γ₁` and the loop `γ` of `u` at height `0` have smooth based caps, then for every cap class
`q` of `γ₁` the integrals of `σ` over `u` on `[-T, T] × [0, 1]` converge to the area of the cap
class of `γ₀` lifted from `q` along `u` minus the area of `q`. -/
theorem tendsto_rectangleIntegral_area_transportAlong_sub_area
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hγ : ∀ t : unitInterval, γ t = u (0, t))
    (hω₀ : ∀ a, ω (hurewiczIntHom M x₀ 1 a) = sphereIntegralHom x₀ hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M x₁ 1 a) = sphereIntegralHom x₁ hσ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (hc : ∃ v, IsSmoothBasedCap I γ v) (q : SphericalCapClass ω c γ₁) :
    Tendsto (fun T ↦ rectangleIntegral σ u (-T, 0) (T, 1)) atTop
      (𝓝 (area hσ hdσ hω₀ hc₀ (transportAlong (cylinderLoopHomotopy hu.continuous
          (fun s ↦ by simpa using (hup (s, 0)).symm) h₀ h₁) q) - area hσ hdσ hω₁ hc₁ q)) := by
  have hper (s : ℝ) : u (s, 0) = u (s, 1) := by simpa using (hup (s, 0)).symm
  induction q using induction_on with | h D => ?_
  -- Cut the cylinder at the height `0`.
  rw [← transportAlong_cylinderLoopHomotopy_min_transportAlong_max hu.continuous hper h₀ h₁ 0 hγ,
    transportAlong_mk, transportAlong_mk, area_mk, area_mk]
  refine tendsto_rectangleIntegral_area_transportAlong_transportAlong_sub hσ hdσ hu hup hξ₀ hξp₀
    hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ _ (fun r t hr ↦ ?_) _ (fun r t hr ↦ ?_) hc₀ hc₁ hc
    D
  · -- The reversed upper half is traced by `u` along `[0, ∞)`.
    rw [ContinuousMap.HomotopyWith.symm_apply]
    conv_lhs => rw [← sigmoid_log_div_one_sub_eq hr]
    rw [cylinderLoopHomotopy_apply_symm_sigmoid]
  · -- The lower half is traced by the reflected cylinder along `[0, ∞)`.
    have hr' : r = unitInterval.symm (unitInterval.sigmoid (-Real.log (r / (1 - r)))) := by
      rw [unitInterval.sigmoid_neg, unitInterval.symm_symm, sigmoid_log_div_one_sub_eq hr]
    conv_lhs => rw [hr']
    rw [cylinderLoopHomotopy_apply_symm_sigmoid]
    simp only [← min_neg_neg, neg_zero]

/-- **The area of a cap class lifted along a cylinder.** Under the hypotheses of
`TauCeti.Floer.SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area`, if
the pullback `u^* σ` is integrable over the cylinder `ℝ × [0, 1]`, then lifting a cap class `q` of
`γ₁` along `u` adds the integral of `σ` over the cylinder to its area: gluing the cylinder to a
cap adds its symplectic area. -/
theorem area_transportAlong_cylinderLoopHomotopy_eq_add_setIntegral
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hγ : ∀ t : unitInterval, γ t = u (0, t))
    (hω₀ : ∀ a, ω (hurewiczIntHom M x₀ 1 a) = sphereIntegralHom x₀ hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M x₁ 1 a) = sphereIntegralHom x₁ hσ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (hc : ∃ v, IsSmoothBasedCap I γ v)
    (hint : IntegrableOn (fun z ↦ σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (univ ×ˢ Icc 0 1))
    (q : SphericalCapClass ω c γ₁) :
    area hσ hdσ hω₀ hc₀ (transportAlong (cylinderLoopHomotopy hu.continuous
        (fun s ↦ by simpa using (hup (s, 0)).symm) h₀ h₁) q) =
      area hσ hdσ hω₁ hc₁ q + ∫ z in univ ×ˢ Icc 0 1, σ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have e := tendsto_nhds_unique ((tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id
    measurableSet_Icc hint).congr' ?_)
    (tendsto_rectangleIntegral_area_transportAlong_sub_area hu hup h₀ h₁ hξ₀ hξp₀ hξΦ₀ hsrc₀
      hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hγ hω₀ hω₁ hc₀ hc₁ hc q)
  · rw [e]
    abel
  · filter_upwards [eventually_ge_atTop 0] with T hT
    rw [id, Icc_prod_Icc]
    exact (hσ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
      (Prod.mk_le_mk.2 ⟨by linarith, zero_le_one⟩)

end TauCeti.Floer.SphericalCapClass

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Ks Kt : ℝ × ℝ → M → ℝ} {H₀ H₁ : ℝ → M → ℝ} {c₀ : ℝ} {u : ℝ × ℝ → M}
  {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
  {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
  {x₀ x₁ y : M} {γ₀ : Path x₀ x₀} {γ₁ : Path x₁ x₁} {γ : Path y y}

/-- **The energies over growing rectangles.** Under the hypotheses of
`integral_floerEnergyDensity_eq_action_sub_action`, without integrability of the energy density,
the energies of `u` over the rectangles `[-T, T] × [0, 1]` converge to
`A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀) - ∫ R_K(u)`. -/
private theorem tendsto_setIntegral_floerEnergyDensity_Icc_prod (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hγ : ∀ t : unitInterval, γ t = u (0, t))
    (ha₀ : ∀ b, a (hurewiczIntHom M x₀ 1 b) = sphereIntegralHom x₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M x₁ 1 b) = sphereIntegralHom x₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (hc : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) :
    Tendsto (fun T ↦ ∫ z in Icc (-T) T ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z) atTop
      (𝓝 (SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
          (fun s ↦ by simpa using (hup (s, 0)).symm) h₀ h₁) κ₁ -ᵥ κ₀) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z))) := by
  -- The end Hamiltonians are restrictions of `K_t`, hence continuous.
  have hH₀c : Continuous (uncurry H₀) :=
    (hKt.continuous.comp (by fun_prop : Continuous fun p : ℝ × M ↦ ((-c₀, p.1), p.2))).congr
      fun p ↦ by simp [hK₀ (-c₀, p.1) le_rfl, uncurry_def]
  have hH₁c : Continuous (uncurry H₁) :=
    (hKt.continuous.comp (by fun_prop : Continuous fun p : ℝ × M ↦ ((c₀, p.1), p.2))).congr
      fun p ↦ by simp [hK₁ (c₀, p.1) le_rfl, uncurry_def]
  -- The symplectic area over `[-T, T] × [0, 1]` converges to the change of area along `u`.
  have hA := SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area hu hup h₀ h₁
    hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hγ ha₀ ha₁ hc₀ hc₁ hc κ₁
  -- The Hamiltonian terms at the two ends converge to those of the asymptotic loops.
  have hh₁ := tendsto_intervalIntegral_of_tendsto_cylinderLoops hH₁c hu.continuous h₁
  have hh₀ := (tendsto_intervalIntegral_of_tendsto_cylinderLoops hH₀c hu.continuous h₀).comp
    tendsto_neg_atTop_atBot
  have hRT := tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hR
  have hT := (((hA.add hh₁).sub hh₀).sub hRT).congr'
    (f₂ := fun T ↦ ∫ z in Icc (-T) T ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z) ?_
  · -- The limit is the combination of capped actions and the area of the class.
    convert hT using 2
    rw [SphericalCapClass.action_eq_neg_area_add, SphericalCapClass.action_eq_neg_area_add,
      ← SphericalCapClass.area_sub_area ha₀ hc₀]
    ring
  · -- Far out on the ends, the energy identity holds on the rectangle `[-T, T] × [0, 1]`.
    filter_upwards [eventually_ge_atTop |c₀|] with T hT
    have hT₀ : 0 ≤ T := (abs_nonneg c₀).trans hT
    rw [hω.integral_floerEnergyDensity_Icc_prod hKs hKt hK₀ hK₁ (hu.of_le (by simp))
      (fun s _ ↦ hKsu s) (by linarith) (by linarith [le_abs_self c₀])
      (by linarith [le_abs_self c₀])]
    simp only [eval₂_mfderiv_stdComplexLine ω, id, comp_apply]
    rw [← (hσ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
      (Prod.mk_le_mk.2 ⟨by linarith, zero_le_one⟩), ← Icc_prod_Icc]

/-- **The energy identity of a Floer cylinder at cap classes of its asymptotic loops.** Let `ω` be
a closed nondegenerate two-form on a compact manifold `M`, and `a` a homomorphism on `H₂(M; ℤ)`
which is the integral of `ω` on spherical classes based at the base points of the loops `γ₀` and
`γ₁` below. Let `K = K_s ds + K_t dt` be a `C¹` perturbation with `K_t = H₀` for `s ≤ -c₀` and
`K_t = H₁` for `s ≥ c₀`, whose `ds` components agree along the two edges of `u`, such as `H dt`
for a Floer cylinder or `H_s dt` for a continuation cylinder. Let `u` be a smooth map of period one
in its second coordinate whose energy density and curvature term are integrable over the cylinder
`ℝ × [0, 1]`, and whose loops converge to `γ₀` as `s → -∞` and `γ₁` as `s → ∞`, in `C¹` through
charts as for a Floer solution at nondegenerate orbits. Then for cap classes `κ₀`, `κ₁` of these
loops

`∫ E = A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀) - ∫ R_K(u)`,

where `A_H` is the capped action `TauCeti.Floer.SphericalCapClass.action`, `κ₁ ⊔_u` the cap class
of `γ₀` lifted from `κ₁` along `u`, and `a(κ₁ ⊔_u -ᵥ κ₀)` the area `TauCeti.Floer.PeriodGroup.area`
of the class of `u` relative to the two cap classes. The smooth based cap `hc` of the loop `γ` of
`u` at height `0` enters the lift, and `hc₀`, `hc₁` those of the asymptotic loops define their
actions. -/
theorem integral_floerEnergyDensity_eq_action_sub_action (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hγ : ∀ t : unitInterval, γ t = u (0, t))
    (ha₀ : ∀ b, a (hurewiczIntHom M x₀ 1 b) = sphereIntegralHom x₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M x₁ 1 b) = sphereIntegralHom x₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (hc : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
          (fun s ↦ by simpa using (hup (s, 0)).symm) h₀ h₁) κ₁ -ᵥ κ₀) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) :=
  tendsto_nhds_unique
    (tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hE)
    (tendsto_setIntegral_floerEnergyDensity_Icc_prod hω hKs hKt hK₀ hK₁ hu hup hKsu hR h₀ h₁ hξ₀
      hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hγ ha₀ ha₁ hc₀ hc₁ hc κ₀ κ₁)

/-- **The energy cutoff of a Floer cylinder at cap classes of its asymptotic loops.** Under the
hypotheses of `integral_floerEnergyDensity_eq_action_sub_action`, without integrability of the
energy density, let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on the cylinder for almost
complex structures `J z` on the tangent spaces `T_{u(z)} M` tamed by `ω`, with integrated curvature
at least `-C`. Then the energy density of `u` is integrable over the cylinder, and its energy over
every region `Ω` of the cylinder is at most
`A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀) + C`: bounding the actions and the area of the
class of `u` bounds its energy. -/
theorem integrableOn_floerEnergyDensity_and_setIntegral_le_action_sub_action_add
    (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hγ : ∀ t : unitInterval, γ t = u (0, t))
    (ha₀ : ∀ b, a (hurewiczIntHom M x₀ 1 b) = sphereIntegralHom x₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M x₁ 1 b) = sphereIntegralHom x₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (hc : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁)
    {C : ℝ} (hC : -C ≤ ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ univ ×ˢ Icc 0 1) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1) ∧
      ∫ z in Ω, ω.floerEnergyDensity Ks Kt u z ≤
        SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
          SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
          PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
            (fun s ↦ by simpa using (hup (s, 0)).symm) h₀ h₁) κ₁ -ᵥ κ₀) + C := by
  have hnn : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, 0 ≤ ω.floerEnergyDensity Ks Kt u z :=
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have hlim := tendsto_setIntegral_floerEnergyDensity_Icc_prod hω hKs hKt hK₀ hK₁ hu hup hKsu hR h₀
    h₁ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hγ ha₀ ha₁ hc₀ hc₁ hc κ₀ κ₁
  -- The energies over `[-n, n] × [0, 1]` converge, so they are bounded, and the energy density is
  -- integrable.
  have hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1) :=
    integrableOn_univ_prod_of_setIntegral_Icc_prod_le measurableSet_Icc hnn
      (fun n ↦ hω.integrableOn_floerEnergyDensity isOpen_univ (hu.of_le (by simp)).contMDiffOn
        hKs.contMDiffOn hKt.contMDiffOn (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
        (hR.mono_set (prod_mono (subset_univ _) le_rfl)))
      ((hlim.comp tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds (lt_add_one _)))
  refine ⟨hE, ?_⟩
  have hmono : ∫ z in Ω, ω.floerEnergyDensity Ks Kt u z ≤
      ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z :=
    setIntegral_mono_set hE
      ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)).2 (ae_of_all _ hnn))
      (Eventually.of_forall hΩ)
  rw [integral_floerEnergyDensity_eq_action_sub_action hω hKs hKt hK₀ hK₁ hu hup hKsu hE hR h₀ h₁
    hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hγ ha₀ ha₁ hc₀ hc₁ hc κ₀ κ₁] at hmono
  linarith

/-- **The capped actions of a Floer cylinder are bounded below.** Under the hypotheses of
`integrableOn_floerEnergyDensity_and_setIntegral_le_action_sub_action_add`, the capped action of
the input minus that of the output plus the area of the class of `u` is at least `-C`:

`-C ≤ A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀)`.

This is the lower bound on the area of the classes of Floer cylinders between given capped orbits
behind the support of the matrices of the Floer differential (`C = 0`) and of continuation maps
over the Novikov ring. -/
theorem neg_le_action_sub_action_of_isComplexLinearMap (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hγ : ∀ t : unitInterval, γ t = u (0, t))
    (ha₀ : ∀ b, a (hurewiczIntHom M x₀ 1 b) = sphereIntegralHom x₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M x₁ 1 b) = sphereIntegralHom x₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (hc : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁)
    {C : ℝ} (hC : -C ≤ ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    -C ≤ SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
          (fun s ↦ by simpa using (hup (s, 0)).symm) h₀ h₁) κ₁ -ᵥ κ₀) := by
  have h := (integrableOn_floerEnergyDensity_and_setIntegral_le_action_sub_action_add hω hKs hKt
    hK₀ hK₁ hu hup hKsu hR h₀ h₁ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hγ ha₀ ha₁
    hc₀ hc₁ hc κ₀ κ₁ hC hJ hfloer (empty_subset _)).2
  rw [Measure.restrict_empty, integral_zero_measure] at h
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
