/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
import TauCeti.Geometry.Manifold.DeRham.OrientationCover
import TauCeti.Geometry.Manifold.Orientation.Cover.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
import TauCeti.Geometry.Manifold.Riemannian.CoulombGauge.Disconnected
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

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

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 1 + l = m)

/-- A closed and coclosed real one-form is locally the differential of a smooth harmonic
function. The scalar Laplacian is div grad. -/
theorem exists_local_harmonic_primitive (a : SmoothForm I M ℝ 1)
    (ha : mextDerivₗ I 1 a = 0) (hδ : codifferential o hkl a = 0) (x : M) :
    ∃ g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, ∃ U : Set M, x ∈ U ∧
      IsPrimitiveOn (a : RoughForm I M ℝ 1) g U ∧
      EqOn (Manifold.laplaceBeltrami I g) 0 U := by
  have hd : mextDeriv (a : RoughForm I M ℝ 1) = 0 := by
    simpa only [mextDerivₗ_apply, Submodule.coe_zero] using congrArg Subtype.val ha
  obtain ⟨g, hg, U, hx, hp⟩ :=
    exists_contMDiff_isPrimitiveOn (r := ⊤) le_top a.isSmoothForm hd x
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨g, hg⟩
  let dg := mextDerivₗ I 0 (ofFunction f)
  have hgd : dg.val = mextDeriv (RoughForm.ofFunction I g) := by
    rw [mextDerivₗ_apply, coe_ofFunction]
    rfl
  refine ⟨f, U, hx, hp, fun y hy ↦ ?_⟩
  have heq : ∀ᶠ z in 𝓝 y, dg.val z = a.val z := by
    filter_upwards [hp.isOpen.mem_nhds hy] with z hz
    rw [hgd, hp.mextDeriv_eq z hz]
  have hcod := codifferential_congr_of_eventuallyEq o hkl heq
  rw [hδ] at hcod
  have hΔ := hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o
    (show 0 + (l + 1) = m by omega) (ofFunction f)
  rw [hodgeLaplacian_zero_add_one o _ hkl] at hΔ
  have hz := DFunLike.congr_fun ((congrFun hΔ y).symm.trans hcod) 0
  simpa only [RoughForm.ofFunction_apply, ofFunction_apply_zero, Pi.neg_apply,
    Submodule.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    neg_eq_zero] using hz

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
    have hc : Continuous (fun y ↦ ‖α.metricDual y‖) :=
      (a.isSmoothForm.of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)).continuous_norm_metricDual
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    obtain ⟨g, U, hxU, hp, hΔ⟩ := exists_local_harmonic_primitive o hkl a ha hδ x
    let s : M → ℝ := fun y ↦ ‖Manifold.mgradient I g y‖ ^ 2
    have hv : Manifold.mgradient I g x = α.metricDual x := (hp.metricDual_eq_mgradient hxU).symm
    have hmax : IsLocalMax s x := by
      filter_upwards [hp.isOpen.mem_nhds hxU] with y hy
      change ‖Manifold.mgradient I g y‖ ^ 2 ≤ ‖Manifold.mgradient I g x‖ ^ 2
      rw [← hp.metricDual_eq_mgradient hy, hv]
      gcongr
      exact hx (mem_univ y)
    have hs : ContMDiff I 𝓘(ℝ) ∞ s := by
      have : IsManifold I ((∞ : ℕ∞ω) + 1) M := ‹IsManifold I ∞ M›
      exact Manifold.contMDiff_norm_sq_mgradient (n := ∞) g.contMDiff
    have hle := Manifold.laplaceBeltrami_nonpos_of_isLocalMax
      ((hs.of_le (by simp)).contMDiffAt) BoundarylessManifold.isInteriorPoint hmax
    have hΔ' : Manifold.laplaceBeltrami I g =ᶠ[𝓝 x] (0 : M → ℝ) :=
      Filter.eventually_of_mem (hp.isOpen.mem_nhds hxU) hΔ
    have hderiv : mvfderiv I (Manifold.laplaceBeltrami I g) x = 0 := by
      rw [hΔ'.mvfderiv_eq]
      exact mvfderiv_const (c := 0)
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hb := Manifold.laplaceBeltrami_norm_sq_mgradient g.contMDiff x b
    have hz : α.metricDual x = 0 := by
      by_contra hn
      have hpos := hRic x _ hn
      rw [hderiv, zero_apply, hv] at hb
      have hnon : 0 ≤ ∑ i, ∑ j, (Manifold.hessian I g x (b i) (b j)) ^ 2 := by positivity
      change Manifold.laplaceBeltrami I s x = _ at hb
      linarith
    apply Subtype.ext
    funext y
    apply (RoughForm.metricDual_eq_zero_iff (α := α)).1
    exact norm_eq_zero.1 (le_antisymm ((hx (mem_univ y)).trans_eq (by
      change ‖α.metricDual x‖ = 0
      rw [hz, norm_zero]))
      (norm_nonneg _))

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
  · refine subsingleton_of_forall_eq 0 fun c ↦ ?_
    obtain ⟨a, rfl⟩ := deRhamCohomology.mk_surjective I 1 c
    rw [deRhamCohomology.mk_eq_zero_iff]
    rw [a.val.eq_zero_of_finrank_lt (by omega)]
    exact Submodule.zero_mem _
  let proj : OrientationCover I M → M := VectorBundleOrientationCover.proj
  have hproj : ContMDiff I I (∞ + 1) proj := OrientationCover.contMDiff_proj
  have hinv (x : OrientationCover I M) : (mfderiv I I proj x).IsInvertible :=
    (OrientationCover.isLocalDiffeomorph_proj (n := 1)).isInvertible_mfderiv one_ne_zero x
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let coverMetric := g.pullback proj hproj fun x ↦ (hinv x).injective
  let : RiemannianBundle (fun x : OrientationCover I M ↦ TangentSpace I x) :=
    ⟨coverMetric.toRiemannianMetric⟩
  have hIso : IsLocalRiemannianIsometry I I proj := by
    refine ⟨hproj.of_le le_self_add, hinv, fun x v w ↦ ?_⟩
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle coverMetric]
    exact ((g.pullback_inner proj hproj _ x v w).trans
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner _ _ _)).symm
  have hRic' (x : OrientationCover I M) (v : TangentSpace I x) (hv : v ≠ 0) :
      0 < (CovariantDerivative.leviCivitaConnection I
        (OrientationCover I M)).ricciTensor x v v := by
    rw [← hIso.ricciTensor_mfderiv]
    exact hRic (proj x) _ (fun h ↦ hv ((hinv x).injective (h.trans (map_zero _).symm)))
  let : Subsingleton (deRhamCohomology I (OrientationCover I M) 1) :=
    subsingleton_deRhamCohomology_one_of_ricciTensor_pos_of_orientation I
      OrientationCover.canonicalOrientation
      (l := Module.finrank ℝ E - 1) (by omega) hRic'
  exact (OrientationCover.deRhamCohomology_map_proj_injective (I := I) (M := M) 1).subsingleton

end TauCeti
