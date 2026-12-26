/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere.Finite
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.FormIntegral

/-!
# Finitely many classes of Floer pairs of pants below every area level

Let `u_i` be solutions of the Floer equation `(du - X_K)^{0,1} = 0` on the pair of pants
`S = ℂ ∖ {0, 1}` in a closed manifold `M`, all with the same asymptotic loops `γ₀`, `γ₁` at the
input ends and `γ` at the output end. Gluing cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁` along `u_i`
gives a cap class `κ₀ ⊔_{u_i} κ₁` of `γ`, and for a cap class `κ` of `γ` the difference
`A_i = (κ₀ ⊔_{u_i} κ₁) -ᵥ κ` is the class of `u_i` relative to the three caps, an element of the
spherical period group. The coefficients of the pair-of-pants product count solutions by this class.

This file proves the support property of these coefficients.

* Solutions of bounded energy represent only finitely many glued cap classes
  (`TauCeti.SmoothTwoForm.IsNondegenerate.finite_range_pantsGlue_of_floer`).
* When the symplectic form is closed and the curvature integrals of the solutions are bounded below,
  only finitely many classes of area less than `L` are represented, for every `L`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.finite_setOf_pantsGlue_vsub_area_lt_of_floer`).
  So a coefficient function that vanishes on the classes without a solution has finite support
  below every area level.

The period group is not assumed to be discrete. If the areas of the spherical classes are dense in
`ℝ`, infinitely many classes have area in a bounded interval, and bounds on the area and the Chern
number of a class need not restrict it to a finite set. The proof uses the integrals of all closed
two-forms `φ` on `M`, not only that of `ω`. The integrals of `u_i^* φ` over the truncations of `S`
are bounded in terms of the energy
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer`),
and they converge to the difference of the `φ`-areas of the glued cap and of the caps of the inputs.
Hence the sphere by which the glued cap differs from a fixed cap of `γ` has bounded integrals of all
closed two-forms, and only finitely many Hurewicz classes have such integrals
(`TauCeti.finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le`). This last step needs no
equation for `u_i`, only the bounds for the integrals
(`TauCeti.Floer.SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le`), so it also
applies to maps obtained from Floer solutions by a change of the domain.

The solutions are assumed to converge along their ends in `C¹`, in charts which may depend on the
solution; for nondegenerate asymptotic orbits this is a consequence of finite energy. The smooth
caps of the loops of `u_i` at height `0`, which enter the area of a glued cap, exist as soon as the
asymptotic loops are contractible (`TauCeti.Floer.exists_isSmoothBasedCap_pairOfPantsInputLoop`).

## Main results

* `TauCeti.Floer.SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le`: pairs of
  pants with bounded integrals of all closed two-forms represent finitely many glued cap classes.
* `TauCeti.SmoothTwoForm.IsNondegenerate.finite_range_pantsGlue_of_floer`: solutions of bounded
  energy represent finitely many glued cap classes.
* `TauCeti.SmoothTwoForm.IsNondegenerate.finite_setOf_pantsGlue_vsub_area_lt_of_floer`:
  finitely many classes of area below a given level are represented.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy) and Section 12.4 (the
  pair-of-pants product).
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

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

section Finite

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} {V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ι → ℝ × ℝ → M} {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- **Floer pairs of pants of bounded energy represent finitely many cap classes.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, and let `K` and `J` be Floer data on the pair of
pants `S`: `K` is `C¹` on `S × M`, the structures `J(z, x)` are tamed by `ω` and `C²` in the charts
of `M`, and beyond the height `T₀` of every end `q` they are `H_q(t) dt` and `J_q(t)`, for `C³`
Hamiltonians `H_q` of period one with isolated one-periodic orbits. Let `u_i` be smooth solutions of
the Floer equation `(du - X_K)^{0,1} = 0` on `S` of energy at most `E₀`, whose ends converge to
contractible loops `γ₀`, `γ₁` and `γ`, in `C¹` through charts of `M`. Then for all cap classes `κ₀`
of `γ₀` and `κ₁` of `γ₁` only finitely many cap classes of `γ` are of the form `κ₀ ⊔_{u_i} κ₁`.

The homomorphisms `a` and `c` on `H₂(M; ℤ)` that define the cap classes are arbitrary; in
particular the periods of `a` may be dense, and `ω` need not be closed. -/
theorem finite_range_pantsGlue_of_floer (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u i z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z).toLinearMap)
    {E₀ : ℝ} (hE : ∀ i, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z) ≤ ENNReal.ofReal E₀)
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
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) :
    (range fun i ↦ SphericalCapClass.pantsGlue
      (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
      (SphericalCapClass.transport
        (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) κ₀)
      (SphericalCapClass.transport
        (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁)).Finite := by
  -- Every closed two-form has bounded integrals over the solutions.
  choose C hC using fun φ : closedForms I M 2 ↦
    hω.exists_forall_norm_setIntegral_truncation_le_of_floer (φ.val.isSmoothForm.of_le (by simp))
      ((mem_closedForms I _).mp φ.property) hK hJ hJt hKH hH hHs hJe hiso E₀
  exact SphericalCapClass.finite_range_pantsGlue_of_forall_norm_setIntegral_le hu hγ₀ hγ₁ hγ hend
    hc₀ hc₁ h C (fun φ i ↦ hC φ ((hu i).of_le (by simp)) (hfloer i) (hE i)) κ₀ κ₁

/-- **Finitely many classes of Floer pairs of pants below every area level.** Let `ω` be a closed
nondegenerate two-form on a closed manifold `M`, and `a` a homomorphism on `H₂(M; ℤ)` which is the
integral of `ω` on spherical classes at the base points of `γ₀`, `γ₁` and `γ`. Let `K` and `J` be
Floer data on the pair of pants `S` as in `finite_range_pantsGlue_of_floer`, and `u_i` smooth
solutions of the Floer equation whose ends converge to the contractible loops `γ₀`, `γ₁` and `γ` in
`C¹` through charts of `M`, with integrable area densities and with integrable curvature terms of
integral at least `-C`. Let `κ₀`, `κ₁` and `κ` be cap classes of the three loops. Then for every `L`
only finitely many classes `A` of area less than `L` in the spherical period group are represented
by a solution, that is, of the form `A = (κ₀ ⊔_{u_i} κ₁) -ᵥ κ`.

No bound on the energy is assumed, and the areas of the spherical classes may be dense in `ℝ`. For
coefficients `n(A)` that count solutions in the class `A` this says that only finitely many `A` of
area less than `L` have `n(A) ≠ 0`. -/
theorem finite_setOf_pantsGlue_vsub_area_lt_of_floer
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) thricePuncturedSphereReal)
    (hfloer : ∀ i, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u i z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z).toLinearMap)
    (hA : ∀ i, IntegrableOn (fun z ↦ ω.val (u i z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z (0, 1)])
      thricePuncturedSphereReal)
    (hR : ∀ i, IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u i z))
      thricePuncturedSphereReal)
    {C : ℝ} (hC : ∀ i, -C ≤ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u i z))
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
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) (κ : SphericalCapClass a c γ) (L : ℝ) :
    {A : SphericalPeriodGroup a c | (∃ i, SphericalCapClass.pantsGlue
        (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) κ₀)
        (SphericalCapClass.transport
          (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁) -ᵥ κ = A) ∧
      PeriodGroup.area _ _ A < L}.Finite := by
  have hHc (q : Puncture) : Continuous (uncurry (H q)) := (hHs q).continuous
  set A : ι → SphericalPeriodGroup a c := fun i ↦ SphericalCapClass.pantsGlue
    (pairOfPantsHom (hu i).continuousOn (hγ₀ i) (hγ₁ i) (hγ i))
    (SphericalCapClass.transport
      (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₀ i) (hγ i)) κ₀)
    (SphericalCapClass.transport
      (pairOfPantsSeam (hu i).continuousOn (by decide) (hγ₁ i) (hγ i)) κ₁) -ᵥ κ
  -- A solution of area less than `L` has energy at most a constant.
  have hE (i : {i // PeriodGroup.area _ _ (A i) < L}) :
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u i) z) ≤
      ENNReal.ofReal (SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ + L + C) := by
    obtain ⟨i, hi⟩ := i
    have hJi (z) (hz : z ∈ thricePuncturedSphereReal) := hJt z hz (u i z)
    obtain ⟨Φ₀, ξ₀, hξ₀, hp₀, ht₀, hs₀, hv₀⟩ := hend i .zero
    obtain ⟨Φ₁, ξ₁, hξ₁, hp₁, ht₁, hs₁, hv₁⟩ := hend i .one
    obtain ⟨Φ, ξ, hξ, hp, ht, hs, hv⟩ := hend i .inf
    simp only [Puncture.endSign_zero, Puncture.endSign_one, Puncture.endSign_inf, one_mul,
      neg_one_mul, Prod.mk.eta] at hs₀ hv₀ hs₁ hv₁ hs hv
    have h₀ := exists_isSmoothBasedCap_pairOfPantsInputLoop (hu i) (q := .zero) (by decide)
      (hγ₀ i) (exists_isSmoothBasedCap_iff.1 hc₀).1
    have h₁ := exists_isSmoothBasedCap_pairOfPantsInputLoop (hu i) (q := .one) (by decide)
      (hγ₁ i) (exists_isSmoothBasedCap_iff.1 hc₁).1
    have hint := hω.integrableOn_floerEnergyDensity_of_isComplexLinearMap hK hKH hH
      ((hu i).of_le (by simp)) (by simpa only [eval₂_mfderiv_stdComplexLine ω] using hA i) (hR i)
      (tendsto_intervalIntegral_endChart_puncture_rec (hu i).continuousOn hHc (hγ₀ i) (hγ₁ i)
        (hγ i)) hJi (hfloer i)
    have hle := hω.setIntegral_floerEnergyDensity_le_action_add_action_sub_action_add hK hKH hH hHc
      (hu i) (hA i) (hR i) (hγ₀ i) (hγ₁ i) (hγ i) hξ₀ hp₀ ht₀ hs₀ hv₀ hξ₁ hp₁ ht₁ hs₁ hv₁ hξ hp ht
      hs hv ha₀ ha₁ ha hc₀ hc₁ (IsSmoothBasedCap.exists_collaredTrans h₀ h₁) h₀ h₁ h κ₀ κ₁ κ (hC i)
      hJi (hfloer i) subset_rfl
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff'
      isOpen_thricePuncturedSphereReal.measurableSet).2 (.of_forall fun z hz ↦
        floerEnergyDensity_nonneg hω (hJi z hz) (hfloer i z hz)))]
    exact ENNReal.ofReal_le_ofReal (hle.trans (by gcongr))
  -- So the solutions of area less than `L` glue to finitely many cap classes.
  have hfin := (hω.finite_range_pantsGlue_of_floer (V := V)
    (u := fun i : {i // PeriodGroup.area _ _ (A i) < L} ↦ u i) hK hJ hJt hKH hH hHs hJe hiso
    (fun i ↦ hu i) (fun i ↦ hfloer i) hE (fun i ↦ hγ₀ i) (fun i ↦ hγ₁ i)
    (fun i ↦ hγ i) (fun i ↦ hend i) hc₀ hc₁ h κ₀ κ₁).image (· -ᵥ κ)
  refine hfin.subset ?_
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩

end Finite

end TauCeti.SmoothTwoForm.IsNondegenerate
