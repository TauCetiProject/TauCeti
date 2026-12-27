/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Area
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Basic
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The area of a cap class lifted along a cylinder

Let `u : ℝ × ℝ → M` be a smooth map of period one in its second coordinate into a closed manifold,
whose loops `t ↦ u(s, t)` converge to loops `γ₀` as `s → -∞` and `γ₁` as `s → ∞`, in `C¹` through
charts as the loops of a finite-energy Floer cylinder converge at nondegenerate orbits. Its loops
sweep out a free homotopy of loops from `γ₁` to `γ₀` (`TauCeti.cylinderLoopHomotopy`), along which
cap classes `κ₁` of `γ₁` lift to cap classes `κ₁ ⊔_u` of `γ₀`
(`TauCeti.Floer.SphericalCapClass.transportAlong`). This file computes the area of the lifted cap
class, the whole-cylinder counterpart of the area of a cap lifted along one convergent end
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`).

* For a closed `C¹` two-form `σ` and a homomorphism `ω` on `H₂(M; ℤ)` agreeing with the integral
  of `σ` on spheres, the integrals of `u^* σ` over the rectangles `[-T, T] × [0, 1]` converge to
  `area (κ₁ ⊔_u) - area κ₁`
  (`TauCeti.Floer.SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area`).
* If `u^* σ` is integrable over the cylinder, then `area (κ₁ ⊔_u) = area κ₁ + ∫ u^* σ`
  (`TauCeti.Floer.SphericalCapClass.area_transportAlong_cylinderLoopHomotopy_eq_add_setIntegral`):
  gluing the cylinder to a cap adds its symplectic area.

**The proof.** Cut `u` at the height `0`, whose loop is `γ`: lifting along `u` is lifting along its
upper half and then along its lower half
(`TauCeti.Floer.SphericalCapClass.transportAlong_cylinderLoopHomotopy_min_transportAlong_max`).
Reversed, the upper half is the free homotopy traced by `u` along `[0, ∞)`, and the lower half is
the one traced by the reflected cylinder `(s, t) ↦ u(-s, t)` along `[0, ∞)`. For each, the integrals
of `σ` over the rectangles `[0, T] × [0, 1]` converge to the change of area of a lifted cap
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`), and reflecting
the cylinder reverses the orientation of the rectangles
(`TauCeti.rectangleIntegral_comp_prodMap_neg_id`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1, on capped orbits and the energy of Floer
  cylinders.
-/

public section

open Set Real Function MeasureTheory Filter CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.Floer.SphericalCapClass

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M}
  {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
  {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
  {x₀ x₁ y : M} {γ₀ : Path x₀ x₀} {γ₁ : Path x₁ x₁} {γ : Path y y}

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
    (hγ : ∀ t : unitInterval, γ t = u (0, t))
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₁) :
    Tendsto (fun T ↦ rectangleIntegral σ u (-T, 0) (T, 1)) atTop
      (𝓝 (RawCap.area σ hc₀ (RawCap.transportAlong F₀ (RawCap.transportAlong F₁ D)) -
        RawCap.area σ hc₁ D)) := by
  -- The loop `γ` is smooth, and capped by `D` lifted along `F₁`, so it has a smooth based cap.
  have hc : ∃ v, IsSmoothBasedCap I γ v :=
    exists_isSmoothBasedCap_iff.2 ⟨RawCap.nonempty_iff.1 ⟨RawCap.transportAlong F₁ D⟩,
      fun t ↦ u (0, t), hu.comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun t ↦ hup (0, t), fun t ↦ (hγ t).symm⟩
  -- The upper half: lifting back along the reverse of `F₁` returns `D`.
  have h₁ := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong hσ hdσ hu hup
    (.of_partialDiffeomorph (a := 0) (hu.of_le (by simp)).contMDiffOn hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁)
    F₁.symm hF₁ hc hc₁ (RawCap.transportAlong F₁ D)
  rw [RawCap.transportAlong_symm_transportAlong] at h₁
  -- The lower half, traced by the reflected cylinder.
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ Prod.map Neg.neg id) :=
    hu.comp (contDiff_neg.prodMap contDiff_id).contMDiff
  have h₀ := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong hσ hdσ hv
    (fun z ↦ hup (-z.1, z.2))
    (.of_partialDiffeomorph (a := 0) (hv.of_le (by simp)).contMDiffOn hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀)
    F₀ hF₀ hc hc₀ (RawCap.transportAlong F₁ D)
  -- Reflecting the lower half reverses its rectangles, and the two halves add up.
  have h := h₁.sub h₀
  rw [sub_sub_sub_cancel_left] at h
  refine h.congr' (Eventually.of_forall fun T ↦ ?_)
  have hrefl := rectangleIntegral_comp_prodMap_neg_id σ (hu.mdifferentiable (by simp)) (0, 0) (T, 1)
  have hadd := rectangleIntegral_add_adjacent_fst (hσ.of_le (by norm_num)) (hu.of_le (by simp))
    (-T, 0) (T, 1) 0
  dsimp only at hrefl hadd ⊢
  rw [neg_zero] at hrefl
  rw [hrefl, ← hadd, rectangleIntegral_symm_fst σ u (-T) 0 0 1]
  abel

/-- **The area of a cap class lifted along a cylinder, as a limit.** Let `u` be a smooth map of
the plane of period one in its second coordinate into a compact manifold, whose loops converge in
`C(I, M)` to `γ₀` as `s → -∞` and `γ₁` as `s → ∞`, and in `C¹` through charts: beyond some height
`Φ₁ ∘ u` converges to the stationary cylinder of the loop `ξ₁` with its first derivative, and so
does the reflected cylinder `(s, t) ↦ Φ₀ (u(-s, t))` to that of `ξ₀`, as for a Floer cylinder at
nondegenerate orbits. Let `σ` be a closed `C¹` two-form and `ω` a homomorphism on `H₂(M; ℤ)`
which is the integral of `σ` on spherical classes based at the base points of `γ₀` and `γ₁`. If
`γ₀` and `γ₁` have smooth based caps, then for every cap class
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
    (hω₀ : ∀ a, ω (hurewiczIntHom M x₀ 1 a) = sphereIntegralHom x₀ hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M x₁ 1 a) = sphereIntegralHom x₁ hσ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (q : SphericalCapClass ω c γ₁) :
    Tendsto (fun T ↦ rectangleIntegral σ u (-T, 0) (T, 1)) atTop
      (𝓝 (area hσ hdσ hω₀ hc₀ (transportAlong (cylinderLoopHomotopy hu.continuous
          (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) q) - area hσ hdσ hω₁ hc₁ q)) := by
  induction q using induction_on with | h D => ?_
  -- Cut the cylinder at the height `0`, whose loop is `γ`.
  obtain ⟨γ, hγ⟩ : ∃ γ : Path (u (0, 0)) (u (0, 0)), ∀ t : unitInterval, γ t = u (0, t) :=
    ⟨⟨⟨fun t ↦ u (0, t), hu.continuous.comp (by fun_prop)⟩, by simp,
      by simp [apply_mk_zero_eq_apply_mk_one hup]⟩, fun _ ↦ rfl⟩
  rw [← transportAlong_cylinderLoopHomotopy_min_transportAlong_max hu.continuous
      (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁ 0 hγ,
    transportAlong_mk, transportAlong_mk, area_mk, area_mk]
  refine tendsto_rectangleIntegral_area_transportAlong_transportAlong_sub hσ hdσ hu hup hξ₀ hξp₀
    hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ _ (fun r t hr ↦ ?_) _ (fun r t hr ↦ ?_) hγ hc₀ hc₁
    D
  · -- The reversed upper half is traced by `u` along `[0, ∞)`.
    rw [ContinuousMap.HomotopyWith.symm_apply]
    conv_lhs => rw [← unitInterval.sigmoid_log_div_one_sub hr.1 hr.2]
    rw [cylinderLoopHomotopy_apply_symm_sigmoid]
  · -- The lower half is traced by the reflected cylinder along `[0, ∞)`.
    have hr' : r = unitInterval.symm (unitInterval.sigmoid (-Real.log (r / (1 - r)))) := by
      rw [unitInterval.sigmoid_neg, unitInterval.symm_symm,
        unitInterval.sigmoid_log_div_one_sub hr.1 hr.2]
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
    (hω₀ : ∀ a, ω (hurewiczIntHom M x₀ 1 a) = sphereIntegralHom x₀ hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M x₁ 1 a) = sphereIntegralHom x₁ hσ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (hint : IntegrableOn (fun z ↦ σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (univ ×ˢ Icc 0 1))
    (q : SphericalCapClass ω c γ₁) :
    area hσ hdσ hω₀ hc₀ (transportAlong (cylinderLoopHomotopy hu.continuous
        (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) q) =
      area hσ hdσ hω₁ hc₁ q + ∫ z in univ ×ˢ Icc 0 1, σ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have e := tendsto_nhds_unique ((tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id
    measurableSet_Icc hint).congr' ?_)
    (tendsto_rectangleIntegral_area_transportAlong_sub_area hu hup h₀ h₁ hξ₀ hξp₀ hξΦ₀ hsrc₀
      hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hω₀ hω₁ hc₀ hc₁ q)
  · rw [e]
    abel
  · filter_upwards [eventually_ge_atTop 0] with T hT
    rw [id, Icc_prod_Icc]
    exact (hσ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
      (Prod.mk_le_mk.2 ⟨by linarith, zero_le_one⟩)

end TauCeti.Floer.SphericalCapClass
