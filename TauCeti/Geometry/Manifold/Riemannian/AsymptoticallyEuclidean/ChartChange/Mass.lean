/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ChartChange.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Mass
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Perturbation
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Rotation
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Translation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The ADM mass does not depend on the coordinates of the end

The ADM mass of an asymptotically Euclidean end `φ` of a Riemannian manifold `M` is the limit as
`r → ∞` of the normalized flux `TauCeti.normalizedCoordinateFlux` of its metric coefficients
through the coordinate sphere of radius `r`. This file proves that it depends only on the end and
not on `φ`: if `φ₁` and `φ₂` are asymptotically Euclidean parametrizations of the same end, both of
order greater than `(n - 2) / 2`, and the scalar curvature of `M` is integrable on the end, then
the flux of `φ₁` tends to `m` exactly when that of `φ₂` does
(`TauCeti.IsAsymptoticallyEuclideanEnd.tendsto_normalizedCoordinateFlux_iff_of_eventually_mem_image`).
That `φ₁` and `φ₂` parametrize the same end is expressed by requiring `φ₁ x` to lie in the image of
`φ₂` for all `x` of large norm; this relation is symmetric
(`TauCeti.IsAsymptoticallyEuclideanEnd.eventually_mem_image_comm`).

## The argument

By the rigidity of asymptotically Euclidean coordinates
(`TauCeti.IsAsymptoticallyEuclideanEnd.exists_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp`),
the transition map `ψ = φ₂⁻¹ ∘ φ₁` is a rigid motion `x ↦ A x + c` up to an error of order
`1 - t + ε` with two derivatives, for every `ε > 0`, where `t` is the smaller of the two orders. So
`ψ x = A (ψ' x) + c` with `ψ' x - x` of the same order, and `φ₁` is obtained from `φ₂` by
translating, rotating and then composing with `ψ'`. None of the three steps changes the mass: the
translation because the linearized scalar curvature is integrable, the rotation because the flux
density is invariant, and `ψ'` because its first-order effect has zero flux and the rest decays
fast enough when `2 t + 2 > n` and `ε` is small.

## Main results

In namespace `TauCeti.IsAsymptoticallyEuclideanEnd`:

* `tendsto_normalizedCoordinateFlux_comp_iff_of_isSymbolAtInfinity_sub_sub`: a change of coordinates
  close to a rigid motion does not change the mass of an end.
* `tendsto_normalizedCoordinateFlux_iff_of_eventually_mem_image`: two parametrizations of the same
  end have the same mass.
* `exists_forall_tendsto_normalizedCoordinateFlux`: an end has a mass which is the limit of the flux
  in all of its asymptotically Euclidean coordinates of order greater than `(n - 2) / 2`.
* `tendsto_normalizedCoordinateFlux_zero_of_euclideanSpace`: Euclidean space has mass zero in all
  such coordinates.

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §4 (coordinate invariance of the mass).
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), Theorems 9.5
  and 9.6.

The form of the main statement follows https://github.com/TauCetiProject/TauCeti/pull/59837.
-/

public section

noncomputable section

open Bornology Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsAsymptoticallyEuclideanEnd

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section RigidMotion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {t R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → M}

/-- **The mass of an end under a change of coordinates close to a rigid motion.** Let `φ` be an
asymptotically Euclidean end of order `t > (n - 2) / 2` with integrable scalar curvature on its
image, and let `ψ` be a change of coordinates that differs from a rigid motion `x ↦ A x + c` by
`O₂(‖x‖ ^ σ)`, where `n + σ < t + 3` and `n + 2 σ < 4`. Then the normalized ADM flux of the
reparametrization `φ ∘ ψ` converges to `m` exactly when that of `φ` does. -/
theorem tendsto_normalizedCoordinateFlux_comp_iff_of_isSymbolAtInfinity_sub_sub
    (h : IsAsymptoticallyEuclideanEnd I t R φ) (htn : (n : ℝ) < 2 * t + 2)
    (hint : IntegrableOn (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
      (φ '' (closedBall 0 R)ᶜ) (riemannianVolume I M))
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n))
    {σ : ℝ} (hψ : IsSymbolAtInfinity 2 σ fun x ↦ ψ x - A x - c)
    (hσt : (n : ℝ) + σ < t + 3) (hσ : (n : ℝ) + 2 * σ < 4) {m : ℝ} :
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I (φ ∘ ψ))) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ)) atTop (𝓝 m) := by
  -- Write `ψ x = A (ψ' x) + c`, where `ψ' x = x + A⁻¹ (ψ x - A x - c)` is close to the identity.
  have hψ' : IsSymbolAtInfinity 2 σ fun x ↦ A.symm (ψ x - c) - x := by
    refine IsSymbolAtInfinity.congr (hψ.continuousLinearMap_comp
      (A.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (.of_forall fun x ↦ ?_)
    simp [sub_right_comm _ (A x) c]
  have hcomp : φ ∘ ψ = ((fun y ↦ φ (y + c)) ∘ A) ∘ fun x ↦ A.symm (ψ x - c) := by
    ext x; simp
  rw [hcomp, ((h.comp_add_right c).comp_linearIsometryEquiv A
      ).tendsto_normalizedCoordinateFlux_comp_iff_of_isSymbolAtInfinity_sub hψ' hσt hσ,
    (h.comp_add_right c).tendsto_normalizedCoordinateFlux_comp_linearIsometryEquiv_iff A,
    h.tendsto_normalizedCoordinateFlux_comp_add_right_iff htn hint c]

end RigidMotion

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **The ADM mass of an end does not depend on its coordinates** (Bartnik; Lee–Parker,
Theorem 9.6). Let `φ₁` and `φ₂` be asymptotically Euclidean ends of orders greater than
`(n - 2) / 2` that parametrize the same end of `M`, in the sense that `φ₁ x` lies in the image of
`φ₂` for all `x` of large norm, and suppose that the scalar curvature of `M` is integrable on the
image of `φ₂`. Then the normalized ADM flux of `φ₁` converges to `m` exactly when that of `φ₂`
does. The roles of `φ₁` and `φ₂` can be exchanged by
`TauCeti.IsAsymptoticallyEuclideanEnd.eventually_mem_image_comm`. -/
theorem tendsto_normalizedCoordinateFlux_iff_of_eventually_mem_image {t₁ t₂ R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁)
    (ht₁ : (n : ℝ) < 2 * t₁ + 2) (ht₂ : (n : ℝ) < 2 * t₂ + 2)
    (hint : IntegrableOn (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
      (φ₂ '' (closedBall 0 R₂)ᶜ) (riemannianVolume I M))
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ)
    {m : ℝ} :
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ₁)) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ₂)) atTop (𝓝 m) := by
  -- In dimension at most one both fluxes vanish.
  rcases le_or_gt n 1 with hn | hn
  · exact tendsto_congr fun r ↦ (normalizedCoordinateFlux_eq_zero_of_le_one hn _ r).trans
      (normalizedCoordinateFlux_eq_zero_of_le_one hn _ r).symm
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- Both ends have order `t = min t₁ t₂ > (n - 2) / 2`.
  set t := min t₁ t₂
  have ht : (n : ℝ) < 2 * t + 2 := by
    have : ((n : ℝ) - 2) / 2 < t := lt_min (by linarith) (by linarith)
    linarith
  replace h₁ := h₁.mono_order (min_le_left t₁ t₂)
  replace h₂ := h₂.mono_order (min_le_right t₁ t₂)
  -- The transition map `ψ` is a rigid motion up to an error of order `1 - t + ε`, where
  -- `ε = (2 t + 2 - n) / 4`.
  obtain ⟨A, hA⟩ := h₂.exists_isSymbolAtInfinity_sub_toPartialDiffeomorph_symm_comp h₁ hn
    (by linarith) hsub
  obtain ⟨c, hc⟩ := hA ((2 * t + 2 - n) / 4) (by linarith)
  rw [← h₂.tendsto_normalizedCoordinateFlux_comp_iff_of_isSymbolAtInfinity_sub_sub ht hint A c
    (ψ := h₂.toPartialDiffeomorph.symm ∘ φ₁) hc (by linarith) (by linarith)]
  -- Far out, `φ₁ = φ₂ ∘ ψ`, so the two have the same coefficients and the same flux.
  have hev : ∀ᶠ x in cobounded _, pullbackMetricCoeff I φ₁ x =
      pullbackMetricCoeff I (φ₂ ∘ h₂.toPartialDiffeomorph.symm ∘ φ₁) x :=
    (Metric.eventually_cobounded_eventually_nhds.2 hsub).mono fun x hx ↦
      pullbackMetricCoeff_congr_of_eventuallyEq
        (hx.mono fun _ hy ↦ (h₂.apply_toPartialDiffeomorph_symm_apply hy).symm)
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 hev
  exact tendsto_congr' (normalizedCoordinateFlux_eventuallyEq_of_eqOn (R := R)
    fun x (hx : R < ‖x‖) ↦ hR hx.le)

/-- **The ADM mass of an end is well defined.** Let `φ` be an asymptotically Euclidean end of order
`t > (n - 2) / 2` such that the scalar curvature of `M` is integrable on its image. Then there
is a number `m`, the mass of the end, such that the normalized ADM flux of every asymptotically
Euclidean parametrization `φ'` of the same end, of any order greater than `(n - 2) / 2`, converges
to `m`. -/
theorem exists_forall_tendsto_normalizedCoordinateFlux {t R : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → M} (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (htn : (n : ℝ) < 2 * t + 2)
    (hint : IntegrableOn (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
      (φ '' (closedBall 0 R)ᶜ) (riemannianVolume I M)) :
    ∃ m, ∀ (t' R' : ℝ) (φ' : EuclideanSpace ℝ (Fin n) → M),
      IsAsymptoticallyEuclideanEnd I t' R' φ' → (n : ℝ) < 2 * t' + 2 →
      (∀ᶠ x in cobounded _, φ' x ∈ φ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ) →
      Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ')) atTop (𝓝 m) := by
  -- In dimension at most one all fluxes vanish.
  rcases le_or_gt n 1 with hn | hn
  · exact ⟨0, fun _ _ _ _ _ _ ↦ tendsto_const_nhds.congr fun r ↦
      (normalizedCoordinateFlux_eq_zero_of_le_one hn _ r).symm⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m, hm⟩ := h.exists_tendsto_normalizedCoordinateFlux (by linarith) htn hint
  exact ⟨m, fun t' R' φ' h' ht' hsub ↦
    (h.tendsto_normalizedCoordinateFlux_iff_of_eventually_mem_image h' ht' htn hint hsub).2 hm⟩

end Metric

/-- **Euclidean space has mass zero in all asymptotically Euclidean coordinates.** For every
asymptotically Euclidean end `φ` of `ℝⁿ` itself, of order greater than `(n - 2) / 2`, the normalized
ADM flux converges to `0`. -/
theorem tendsto_normalizedCoordinateFlux_zero_of_euclideanSpace {t R : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsAsymptoticallyEuclideanEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) t R φ)
    (htn : (n : ℝ) < 2 * t + 2) :
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ))
      atTop (𝓝 0) := by
  rcases le_or_gt n 1 with hn | hn
  · exact tendsto_const_nhds.congr fun r ↦
      (normalizedCoordinateFlux_eq_zero_of_le_one hn _ r).symm
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := ∞) (F := EuclideanSpace ℝ (Fin n))
    (V := fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
  have hid := isAsymptoticallyEuclideanEnd_id h.dim_pos t one_pos
  refine (hid.tendsto_normalizedCoordinateFlux_iff_of_eventually_mem_image h htn htn ?_ ?_).2 ?_
  · rw [funext Manifold.scalarCurvature_leviCivitaConnection_model_space]
    exact integrableOn_zero
  · rw [image_id]
    exact h.tendsto_cobounded (by linarith) (isBounded_def.1 isBounded_closedBall)
  · rw [funext pullbackMetricCoeff_id]
    exact tendsto_const_nhds.congr fun r ↦ (normalizedCoordinateFlux_const _ r).symm

end IsAsymptoticallyEuclideanEnd

end TauCeti
