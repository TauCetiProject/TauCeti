/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
import TauCeti.Geometry.Manifold.DeRham.OrientationCover
import TauCeti.Geometry.Manifold.Orientation.Cover.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
import TauCeti.Geometry.Manifold.Riemannian.OneForm.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.CoulombGauge.Disconnected
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

/-!
# Bochner vanishing in degree one

For a closed and coclosed one-form, the scalar Bochner formula on a local harmonic primitive
is the degree-one Bochner formula. The maximum principle applied to the norm of its metric
dual proves vanishing under positive Ricci curvature. The global Coulomb decomposition
supplies the closed and coclosed representative of each degree-one de Rham class.

See L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, Theorem 12.2.5(b).
-/

public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Pointwise Bochner vanishing.** If a smooth function is harmonic near an interior point `x`,
the squared norm of its gradient has a local maximum at `x`, and the Ricci tensor at `x` is
positive on nonzero vectors, then its gradient vanishes at `x`. -/
theorem mgradient_eq_zero_of_isLocalMax_of_ricciTensor_pos {f : M → ℝ} {x : M}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hx : I.IsInteriorPoint x)
    (hΔ : laplaceBeltrami I f =ᶠ[𝓝 x] 0)
    (hmax : IsLocalMax (fun y ↦ ‖mgradient I f y‖ ^ 2) x)
    (hRic : ∀ v : TangentSpace I x, v ≠ 0 →
      0 < (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    mgradient I f x = 0 := by
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I f y‖ ^ 2) := by
    have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    exact contMDiff_norm_sq_mgradient (n := ∞) (hf.of_le (by simp))
  have hle := laplaceBeltrami_nonpos_of_isLocalMax ((hs.of_le (by simp)).contMDiffAt) hx hmax
  have hderiv : mvfderiv I (laplaceBeltrami I f) x = 0 := by
    rw [hΔ.mvfderiv_eq]
    exact mvfderiv_const (c := 0)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb := laplaceBeltrami_norm_sq_mgradient hf x b
  by_contra hn
  have hpos := hRic _ hn
  rw [hderiv, zero_apply] at hb
  have hnon : 0 ≤ ∑ i, ∑ j, (hessian I f x (b i) (b j)) ^ 2 := by positivity
  linarith only [hle, hb, hpos, hnon]

end TauCeti.Manifold

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 1 + l = m)

/-- A closed and coclosed real one-form vanishes on a compact boundaryless Riemannian manifold
with positive Ricci curvature. -/
theorem eq_zero_of_closed_coclosed_of_ricciTensor_pos [I.Boundaryless] [CompactSpace M]
    (hRic : ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v)
    (a : SmoothForm I M ℝ 1) (ha : mextDerivₗ I 1 a = 0)
    (hδ : codifferential o hkl a = 0) : a = 0 := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    exact Subtype.ext (funext fun x ↦ isEmptyElim x)
  | inr hM =>
    let α : RoughForm I M ℝ 1 := a
    have h0 : (0 : ℕ∞ω) ≤ ∞ := by simp
    have hc : Continuous (fun y ↦ ‖α.metricDual y‖) :=
      (a.isSmoothForm.of_le h0).continuous_norm_metricDual
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    obtain ⟨g, U, hxU, hp, hΔ⟩ := exists_local_harmonic_primitive o hkl a ha hδ x
    have hv : Manifold.mgradient I g x = α.metricDual x := (hp.metricDual_eq_mgradient hxU).symm
    have hmax : IsLocalMax (fun y ↦ ‖Manifold.mgradient I g y‖ ^ 2) x := by
      filter_upwards [hp.isOpen.mem_nhds hxU] with y hy
      have hyx : ‖Manifold.mgradient I g y‖ ≤ ‖Manifold.mgradient I g x‖ := by
        rw [← hp.metricDual_eq_mgradient hy, hv]
        exact hx (mem_univ y)
      exact pow_le_pow_left₀ (norm_nonneg _) hyx 2
    have hz : α.metricDual x = 0 := by
      rw [← hv]
      exact Manifold.mgradient_eq_zero_of_isLocalMax_of_ricciTensor_pos g.contMDiff
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (hp.isOpen.mem_nhds hxU) hΔ) hmax (hRic x)
    apply Subtype.ext
    funext y
    rw [Submodule.coe_zero, Pi.zero_apply]
    apply (RoughForm.metricDual_eq_zero_iff (α := α)).1
    have hmax' : ‖α.metricDual y‖ ≤ ‖α.metricDual x‖ := hx (mem_univ y)
    rw [hz, norm_zero] at hmax'
    exact norm_eq_zero.1 (le_antisymm hmax' (norm_nonneg _))

end TauCeti.SmoothForm

namespace TauCeti
open TauCeti.Manifold

open SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [CompactSpace M]

/-- Positive Ricci curvature forces degree-one de Rham cohomology to vanish on a compact
boundaryless oriented manifold. This form takes the witness for positive dimension explicitly. -/
theorem subsingleton_deRhamCohomology_one_of_ricciTensor_pos_of_orientation
    {m l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 1 + l = m)
    (hRic : ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    Subsingleton (deRhamCohomology I M 1) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨a, rfl⟩ := deRhamCohomology.mk_surjective I 1 c
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ]
  obtain ⟨g, hδ⟩ := exists_codifferential_sub_mextDerivₗ_eq_zero_of_compactSpace o hkl a.val
  have ha := (mem_closedForms_iff_mextDerivₗ_eq_zero I a.val).1 a.property
  have hclosed : mextDerivₗ I 1 (a.val - mextDerivₗ I 0 g) = 0 := by
    rw [map_sub, ha, ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ,
      LinearMap.zero_apply, sub_zero]
  have hz := eq_zero_of_closed_coclosed_of_ricciTensor_pos o hkl hRic _ hclosed hδ
  exact ⟨g, (sub_eq_zero.1 hz).symm⟩


/-- **Bochner vanishing in degree one.** A compact boundaryless Riemannian manifold with
positive Ricci curvature has trivial first de Rham cohomology. -/
theorem subsingleton_deRhamCohomology_one_of_ricciTensor_pos
    (hRic : ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    Subsingleton (deRhamCohomology I M 1) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · exact subsingleton_deRhamCohomology_of_finrank_lt I M (by omega)
  let proj : OrientationCover I M → M := VectorBundleOrientationCover.proj
  have hproj : ContMDiff I I (∞ + 1) proj := OrientationCover.contMDiff_proj
  have hinv (x : OrientationCover I M) : (mfderiv I I proj x).IsInvertible :=
    (OrientationCover.isLocalDiffeomorph_proj (n := 1)).isInvertible_mfderiv one_ne_zero x
  let : RiemannianBundle (fun x : OrientationCover I M ↦ TangentSpace I x) :=
    ⟨((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)).pullback proj hproj
        fun x ↦ (hinv x).injective).toRiemannianMetric⟩
  have hRic' (x : OrientationCover I M) (v : TangentSpace I x) (hv : v ≠ 0) :
      0 < (CovariantDerivative.leviCivitaConnection I
        (OrientationCover I M)).ricciTensor x v v := by
    rw [ContMDiffRiemannianMetric.ricciTensor_pullback_ofIsContMDiffRiemannianBundle_of_isInvertible
      hproj hinv]
    exact hRic (proj x) _ (fun h ↦ hv ((hinv x).injective (h.trans (map_zero _).symm)))
  let : Subsingleton (deRhamCohomology I (OrientationCover I M) 1) :=
    subsingleton_deRhamCohomology_one_of_ricciTensor_pos_of_orientation I
      OrientationCover.canonicalOrientation
      (l := Module.finrank ℝ E - 1) (by omega) hRic'
  exact (OrientationCover.deRhamCohomology_map_proj_injective (I := I) (M := M) 1).subsingleton

end TauCeti
