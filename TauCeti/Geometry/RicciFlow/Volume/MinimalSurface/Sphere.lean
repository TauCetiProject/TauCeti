/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Volume.MinimalSurface.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere

/-!
# Area decay of a smooth minimal sphere under Ricci flow

At an interior time, the area derivative of a smooth minimal immersion of a two-sphere
is at most `-4π - (ρ / 2) A`, where `ρ` is a lower bound on ambient scalar curvature
along the sphere. If this map achieves the infimum of a fixed family of `C¹` immersed
spheres, then for every `ε > 0` the forward slopes of the family infimum are eventually
below `-4π - (ρ / 2) W(t) + ε`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 18.11.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.IsRicciFlowOn

/-- For a manifold homeomorphic to the two-sphere, the Gauss–Bonnet contribution
to minimal area variation is `-4π`. -/
private theorem eulerTerm_eq_neg_four_pi {M : Type} [TopologicalSpace M] [FiniteCWType M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    -(2 * Real.pi * (eulerChar M : ℝ)) = -4 * Real.pi := by
  rw [e.eulerChar_eq.trans (eulerChar_sphere (n := 2) (by simp))]
  norm_num
  ring

variable {E M : Type} {F K N : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {G : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {S : Set ℝ} {t : ℝ}

/-- At an interior time of Ricci flow, a smooth minimal immersion of a two-sphere has
area derivative at most `-4π - (ρ / 2) A`. The source may be any manifold homeomorphic
to the unit two-sphere. -/
theorem exists_hasDerivAt_immersionVolume_le_of_homeomorph_sphere
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) J ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) J f x))
    (hflow : IsRicciFlowOn G S) (ht : t ∈ interior S)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2))
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hF : Module.finrank ℝ F = 3)
    (hmin : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t).toRiemannianMetric⟩
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
        ⟨((G t).pullback f (by simpa using hf) hinj).toRiemannianMetric⟩
      ∀ x, immersionMeanCurvatureVector (I := 𝓘(ℝ, E)) (leviCivitaConnection J N) f x = 0)
    {ρ : ℝ} (hρ : ∀ x, ρ ≤ (G t).scalarCurvature (f x)) :
    let _ := e.symm.compactSpace
    let A (τ : ℝ) := immersionVolume (G τ) f (hf.of_le (by simp)) hinj o
    ∃ d : ℝ, HasDerivAt A d t ∧ d ≤ -4 * Real.pi - ρ / 2 * A t := by
  intro compact A
  let : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  have h :=
    exists_hasDerivAt_immersionVolume_le_of_forall_immersionMeanCurvatureVector_eq_zero
      hf hinj hflow ht o hF hmin hρ
  simpa only [A, eulerTerm_eq_neg_four_pi e] using h

/-- When a smooth minimal sphere attains the area infimum `W` of a fixed `C¹` family at
an interior time `t`, the forward slopes of `W` are eventually less than
`-4π - (ρ / 2) W(t) + ε` for every `ε > 0`. -/
theorem eventually_slope_iInf_immersionVolume_lt_of_homeomorph_sphere
    {ι : Type*} (f : ι → M → N) (hf : ∀ i, ContMDiff 𝓘(ℝ, E) J 1 (f i))
    (hinj : ∀ i x, Function.Injective (mfderiv 𝓘(ℝ, E) J (f i) x))
    (hflow : IsRicciFlowOn G S) (ht : t ∈ interior S)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2))
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hF : Module.finrank ℝ F = 3)
    (i : ι) (hfi : ContMDiff 𝓘(ℝ, E) J ∞ (f i))
    (hmin : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t).toRiemannianMetric⟩
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
        ⟨((G t).pullback (f i) (by simpa using hfi) (hinj i)).toRiemannianMetric⟩
      ∀ x, immersionMeanCurvatureVector (I := 𝓘(ℝ, E)) (leviCivitaConnection J N) (f i) x = 0)
    {ρ : ℝ} (hρ : ∀ x, ρ ≤ (G t).scalarCurvature (f i x)) :
    let _ := e.symm.compactSpace
    let A (j : ι) (τ : ℝ) := immersionVolume (G τ) (f j) (hf j) (hinj j) o
    (∀ j, A i t ≤ A j t) →
      let W (τ : ℝ) := ⨅ j, A j τ
      ∀ ε > 0, ∀ᶠ τ in 𝓝[>] t, slope W t τ < -4 * Real.pi - ρ / 2 * W t + ε := by
  intro compact A hleast W ε hε
  let : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  have h :=
    eventually_slope_iInf_immersionVolume_lt_of_forall_immersionMeanCurvatureVector_eq_zero
      f hf hinj hflow ht o hF i hfi hmin hρ hleast ε hε
  simpa only [A, W, eulerTerm_eq_neg_four_pi e] using h

end TauCeti.IsRicciFlowOn
