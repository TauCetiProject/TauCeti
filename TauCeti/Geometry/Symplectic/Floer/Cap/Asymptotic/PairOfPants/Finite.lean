/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere.Finite
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing

/-!
# Pairs of pants with bounded integrals of closed two-forms represent finitely many cap classes

Let `u_i` be maps of the pair of pants `S = ℂ ∖ {0, 1}` into a closed manifold `M`, smooth on `S`,
all with the same asymptotic loops `γ₀`, `γ₁` at the input ends and `γ` at the output end, to which
their ends converge in `C¹` through charts of `M`. Gluing cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁`
along `u_i` gives a cap class `κ₀ ⊔_{u_i} κ₁` of `γ`. This file shows that only finitely many cap
classes arise in this way once the integrals of `u_i^* φ` over the truncations of `S` are bounded
uniformly in `i`, for every closed two-form `φ` on `M`. No equation for `u_i` is assumed, so this
applies both to Floer solutions and to maps obtained from them by a change of the domain.

The integrals of `u_i^* φ` over the truncations converge to the difference of the `φ`-areas of the
glued cap and of the caps of the inputs
(`TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom`).
Hence the sphere by which the glued cap differs from a fixed cap of `γ` has bounded integrals of all
closed two-forms, and only finitely many Hurewicz classes have such integrals
(`TauCeti.finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le`). The periods of the
homomorphism defining the cap classes may be dense in `ℝ`.

## Main results

* `TauCeti.Floer.SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le`: pairs of
  pants with bounded integrals of all closed two-forms represent finitely many glued cap classes.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy).
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere CategoryTheory
  AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.Floer.SphericalCapClass

section Limit

variable {E HM V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {u : ℝ × ℝ → M} {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- **Bounded integrals bound the glued sphere.** If the integrals of `u^* φ` over the truncations
of a pair of pants `u` with `C¹` ends are at most `C`, then the integral of the closed two-form `φ`
over the sphere by which the glued cap `D₀ ⊔_u D₁` differs from a cap `D` of the output loop is at
most `C` plus the `φ`-areas of the three caps, in absolute value. -/
private theorem abs_sphereIntegral_pantsGlue_vsub_le {φ : RoughForm I M ℝ 2}
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∀ q : Puncture, ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞))
      (ξ : ℝ → V), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u (endChart q (q.endSign * s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart q (q.endSign * s, t))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart q (q.endSign * z.1, z.2)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (D₀ : RawCap γ₀) (D₁ : RawCap γ₁) (D : RawCap γ) {C : ℝ}
    (hC : ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
      φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C) :
    |sphereIntegral φ y (RawCap.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
        (RawCap.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) D₀)
        (RawCap.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) D₁) -ᵥ D).toMul| ≤
      C + |RawCap.area φ hc₀ D₀| + |RawCap.area φ hc₁ D₁| + |RawCap.area φ h D| := by
  obtain ⟨P, hP⟩ := exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom hφ hdφ
  obtain ⟨Φ₀, ξ₀, hξ₀, hp₀, ht₀, hs₀, hv₀⟩ := hend .zero
  obtain ⟨Φ₁, ξ₁, hξ₁, hp₁, ht₁, hs₁, hv₁⟩ := hend .one
  obtain ⟨Φ, ξ, hξ, hp, ht, hs, hv⟩ := hend .inf
  simp only [Puncture.endSign_zero, Puncture.endSign_one, Puncture.endSign_inf, one_mul,
    neg_one_mul, Prod.mk.eta] at hs₀ hv₀ hs₁ hv₁ hs hv
  have h₀ := exists_isSmoothBasedCap_pairOfPantsInputLoop hu (q := .zero) (by decide) hγ₀
    (exists_isSmoothBasedCap_iff.1 hc₀).1
  have h₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop hu (q := .one) (by decide) hγ₁
    (exists_isSmoothBasedCap_iff.1 hc₁).1
  -- The truncated integrals converge to the area of the glued cap minus those of `D₀` and `D₁`.
  have hlim := tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom
    (hσ := hφ) (hdσ := hdφ) (c := 0) hu hγ₀ hγ₁ hγ hξ₀ hp₀ ht₀ hs₀ hv₀ hξ₁ hp₁ ht₁ hs₁ hv₁ hξ hp
    ht hs hv (hP y₀) (hP y₁) (hP y) hc₀ hc₁ (IsSmoothBasedCap.exists_collaredTrans h₀ h₁) h₀ h₁ h
    (.mk P 0 D₀) (.mk P 0 D₁)
  rw [transport_mk, transport_mk,
    pantsGlue_mk, area_mk, area_mk,
    area_mk] at hlim
  have hle := le_of_tendsto hlim.norm (Eventually.of_forall hC)
  rw [← sphereIntegralHom_apply hφ hdφ, ← RawCap.area_sub_area hφ hdφ h]
  rw [Real.norm_eq_abs, abs_le] at hle
  rw [abs_le]
  constructor <;>
    linarith [hle.1, hle.2, neg_abs_le (RawCap.area φ hc₀ D₀), le_abs_self (RawCap.area φ hc₀ D₀),
      neg_abs_le (RawCap.area φ hc₁ D₁), le_abs_self (RawCap.area φ hc₁ D₁),
      neg_abs_le (RawCap.area φ h D), le_abs_self (RawCap.area φ h D)]

end Limit

section Bounded

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ι → ℝ × ℝ → M} {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- **Pairs of pants with bounded integrals of all closed two-forms represent finitely many cap
classes.** Let `u_i` be maps of the pair of pants `S` into a closed manifold `M`, smooth on `S`,
whose ends converge to contractible loops `γ₀`, `γ₁` and `γ`, in `C¹` through charts of `M`. Suppose
that for every closed two-form `φ` on `M` the integrals of `u_i^* φ` over the truncations of `S` are
at most `C φ` in absolute value, for all `i`. Then for all cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁`
only finitely many cap classes of `γ` are of the form `κ₀ ⊔_{u_i} κ₁`.

The homomorphisms `a` and `c` on `H₂(M; ℤ)` that define the cap classes are arbitrary; in
particular the periods of `a` may be dense. No equation for `u_i` is assumed. -/
theorem finite_range_pantsGlue_of_forall_norm_setIntegral_le
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hγ₀ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ i, ∀ t : unitInterval,
      Tendsto (u i ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ i, ∀ t : unitInterval, Tendsto (u i ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hend : ∀ i, ∀ q : Puncture,
      ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)) (ξ : ℝ → V),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧ (∀ t, ξ t ∈ Φ.target) ∧
        (∀ᶠ s in atTop, ∀ t, u i (endChart q (q.endSign * s, t)) ∈ Φ.source) ∧
        ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u i (endChart q (q.endSign * s, t))) - ξ t‖ +
          ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u i (endChart q (q.endSign * z.1, z.2)))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (C : closedForms I M 2 → ℝ)
    (hC : ∀ (φ : closedForms I M 2) i R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
      (φ.val : RoughForm I M ℝ 2) (u i z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)]‖ ≤ C φ)
    (κ₀ : SphericalCapClass a c γ₀) (κ₁ : SphericalCapClass a c γ₁) :
    (range fun i ↦ pantsGlue (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
      (transport (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) κ₀)
      (transport (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁)).Finite := by
  induction κ₀ using induction_on with | h D₀ =>
  induction κ₁ using induction_on with | h D₁ =>
  obtain ⟨D⟩ := RawCap.nonempty_iff.2 (exists_isSmoothBasedCap_iff.1 h).1
  simp only [transport_mk, pantsGlue_mk]
  set D' : ι → RawCap γ := fun i ↦ RawCap.pantsGlue
    (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
    (RawCap.transport (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) D₀)
    (RawCap.transport (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) D₁)
  have hsm (φ : closedForms I M 2) : IsSmoothForm I 1 (φ.val : RoughForm I M ℝ 2) :=
    φ.val.isSmoothForm.of_le (by simp)
  have hcl (φ : closedForms I M 2) : mextDeriv (φ.val : RoughForm I M ℝ 2) = 0 :=
    (mem_closedForms I _).mp φ.property
  -- The spheres `D' i -ᵥ D` have finitely many Hurewicz classes.
  have hfin : (range fun i ↦ hurewiczIntHom M y 1 (D' i -ᵥ D)).Finite := by
    refine (finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le (I := I) (M := M)
      fun φ ↦ C φ + |RawCap.area φ.val hc₀ D₀| + |RawCap.area φ.val hc₁ D₁| +
        |RawCap.area φ.val h D|).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨y, D' i -ᵥ D, rfl, fun φ ↦ abs_sphereIntegral_pantsGlue_vsub_le (hsm φ) (hcl φ) (hu i)
      (hγ₀ i) (hγ₁ i) (hγ i) (hend i) hc₀ hc₁ h D₀ D₁ D
      (hC φ i)⟩
  -- The Hurewicz class of `D' i -ᵥ D` determines the cap class of `D' i`.
  have hfac : (fun i ↦ mk a c (D' i)).FactorsThrough
      fun i ↦ hurewiczIntHom M y 1 (D' i -ᵥ D) := fun i j hij ↦ by
    have hij' : hurewiczIntHom M y 1 (D' i -ᵥ D' j) = 0 := by
      have : Nonempty (RawCap γ) := ⟨D⟩
      rw [← vsub_sub_vsub_cancel_right _ _ D, map_sub, sub_eq_zero]
      exact hij
    rw [mk_eq_mk_iff, hij', map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  refine (hfin.image (extend (fun i ↦ hurewiczIntHom M y 1 (D' i -ᵥ D))
    (fun i ↦ mk a c (D' i))
    fun _ ↦ mk a c D)).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨_, mem_range_self i, hfac.extend_apply _ i⟩

end Bounded

end TauCeti.Floer.SphericalCapClass
