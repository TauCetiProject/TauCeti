/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of the integrated curvature of Hamiltonian data

The energy of a Floer solution `u` differs from its symplectic area by the integral of the curvature
`R_K(z, u(z))` of its Hamiltonian datum `K` along `u`. For data whose curvature is supported in a
compact subset of the domain, this file shows that the integral converges when the datum varies in a
jointly `C¹` family over converging parameters and the maps converge at almost every point
(`TauCeti.SmoothTwoForm.IsNondegenerate.tendsto_integral_hamiltonianCurvature_of_eq_zero`). This
includes data which are themselves supported in a compact subset
(`TauCeti.SmoothTwoForm.IsNondegenerate.tendsto_integral_hamiltonianCurvature_of_isCompact`), and
data which are `H(t) dt` on cylindrical ends.

No derivative of the maps enters the curvature term, so it is insensitive to bubbling: a sequence of
solutions which converges off finitely many points, whatever energy concentrates at them, has a
convergent curvature term. All the energy lost in the limit is symplectic area.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 8.1.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {ω : SmoothTwoForm I M}

/-- **The integrated curvature converges, whether or not energy concentrates.** Let `ω` be a
nondegenerate two-form on a manifold `M`, and let `Ks p ds + Kt p dt` be a jointly `C¹` family of
Hamiltonian one-forms whose curvature, for the parameters `p` in a compact set `C`, vanishes outside
a compact set `D` of the domain. If the parameters `p i ∈ C` converge to `p₀` and the continuous
maps `u i`, with values in a compact subset `Q` of `M`, converge to `v` at almost every point, then
the integrals of the curvature along the `u i` converge to the integral of the curvature at `p₀`
along `v`. -/
theorem IsNondegenerate.tendsto_integral_hamiltonianCurvature_of_eq_zero
    (hω : ω.IsNondegenerate) {Ks Kt : N → ℝ × ℝ → M → ℝ}
    (hKs : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ Ks q.1.1 q.1.2 q.2))
    (hKt : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ Kt q.1.1 q.1.2 q.2))
    {C : Set N} (hC : IsCompact C) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hR : ∀ p ∈ C, ∀ z ∉ D, ∀ x, ω.hamiltonianCurvature (Ks p) (Kt p) z x = 0) {Q : Set M}
    (hQ : IsCompact Q) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → N} {p₀ : N}
    (hpC : ∀ i, p i ∈ C) (hp : Tendsto p l (𝓝 p₀)) {u : ι → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ i, Continuous (u i)) (huQ : ∀ i z, u i z ∈ Q)
    (hlim : ∀ᵐ z, Tendsto (fun i ↦ u i z) l (𝓝 (v z))) :
    Tendsto (fun i ↦ ∫ z, ω.hamiltonianCurvature (Ks (p i)) (Kt (p i)) z (u i z)) l
      (𝓝 (∫ z, ω.hamiltonianCurvature (Ks p₀) (Kt p₀) z (v z))) := by
  have hc := (hω.contMDiff_hamiltonianCurvature_family (n := 0) (by simp)
    (by simpa using hKs) (by simpa using hKt)).continuous
  obtain ⟨B, hB⟩ := ((hC.prod hD).prod hQ).exists_bound_of_continuousOn hc.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (D.indicator fun _ ↦ B)
    (.of_forall fun i ↦ ?_) (.of_forall fun i ↦ .of_forall fun z ↦ ?_)
    ((integrable_indicator_iff hD.measurableSet).2 (integrableOn_const hD.measure_ne_top)) ?_
  · exact (hc.comp ((continuous_const.prodMk continuous_id).prodMk (hu i))).aestronglyMeasurable
  · by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      exact hB ((p i, z), u i z) ⟨⟨hpC i, hz⟩, huQ i z⟩
    · rw [indicator_of_notMem hz, hR _ (hpC i) z hz, norm_zero]
  · filter_upwards [hlim] with z hz
    exact (hc.tendsto ((p₀, z), v z)).comp ((hp.prodMk_nhds tendsto_const_nhds).prodMk_nhds hz)

/-- **The integrated curvature of compactly supported data converges, whether or not energy
concentrates.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let
`Ks p ds + Kt p dt` be a jointly `C¹` family of Hamiltonian one-forms which, for the parameters `p`
in a compact set `C`, vanishes outside a compact set `D` of the domain. If the parameters `p i ∈ C`
converge to `p₀` and the continuous maps `u i` into `M` converge to `v` at almost every point, then
the integrals of the curvature along the `u i` converge to the integral of the curvature at `p₀`
along `v`. -/
theorem IsNondegenerate.tendsto_integral_hamiltonianCurvature_of_isCompact [CompactSpace M]
    (hω : ω.IsNondegenerate) {Ks Kt : N → ℝ × ℝ → M → ℝ}
    (hKs : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ Ks q.1.1 q.1.2 q.2))
    (hKt : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ Kt q.1.1 q.1.2 q.2))
    {C : Set N} (hC : IsCompact C) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hs : ∀ p ∈ C, ∀ z ∉ D, Ks p z = 0) (ht : ∀ p ∈ C, ∀ z ∉ D, Kt p z = 0)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → N} {p₀ : N}
    (hpC : ∀ i, p i ∈ C) (hp : Tendsto p l (𝓝 p₀)) {u : ι → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ i, Continuous (u i)) (hlim : ∀ᵐ z, Tendsto (fun i ↦ u i z) l (𝓝 (v z))) :
    Tendsto (fun i ↦ ∫ z, ω.hamiltonianCurvature (Ks (p i)) (Kt (p i)) z (u i z)) l
      (𝓝 (∫ z, ω.hamiltonianCurvature (Ks p₀) (Kt p₀) z (v z))) :=
  hω.tendsto_integral_hamiltonianCurvature_of_eq_zero hKs hKt hC hD
    (fun p hp _ hz ↦ ω.hamiltonianCurvature_eq_zero_of_notMem hD.isClosed (hs p hp) (ht p hp) hz)
    isCompact_univ hpC hp hu (fun _ _ ↦ mem_univ _) hlim

end TauCeti.SmoothTwoForm
