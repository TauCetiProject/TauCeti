/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.Immersion
public import TauCeti.Geometry.Manifold.Riemannian.Cone.SphericalCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Cone.TangentBasis
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal

/-!
# Mean curvature of a spherical cone

For any supplied link metric `g`, the radial direction contributes zero to the trace of the
second fundamental form with respect to `g.cone`. The remaining orthonormal directions
contribute the trace with respect to `g` divided by the radius. The averaged traces therefore
differ by the factor `m / ((m + 1) * r)`, where `m` is the link dimension.

These traces are geometric mean curvature vectors when `g` is the pullback of the round
sphere metric along the link immersion. The final theorem installs this pullback metric,
verifies that the cone metric is induced by its parametrization, and proves equivalence of
geometric minimality using `TauCeti.IsMinimalImmersion`. For an arbitrary `g`, vanishing of
the traces alone does not assert geometric minimality.

Adapted from Yangyang Li's formalization, ported by Riccardo Brasca.
-/

public noncomputable section

open Bundle CovariantDerivative Metric Module
open scoped ContDiff InnerProductSpace Manifold TauCeti

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} [Fact (finrank ℝ F = n + 1)] {k : ℕ∞ω}
  {f : M → sphere (0 : F) 1}

local notation "incl" => (Subtype.val : sphere (0 : F) 1 → F)
local notation "C" => parametrization (incl ∘ f)
local notation "D" => radiusDomain × M
local notation "Icone" => (ModelWithCorners.prod (𝓘(ℝ)) I)
local notation "∇E" => leviCivitaConnection 𝓘(ℝ, F) F
local notation "∇S" => leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)

/-- The averaged trace with respect to `g.cone` is the included averaged trace with respect
to `g`, multiplied by the link dimension over the product of the cone dimension and the
radius. These are geometric mean curvature vectors when `g` is induced by `f`. -/
theorem immersionMeanCurvatureVector_parametrization_sphere
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : D) (hf : ContMDiffAt I (𝓡 n) 2 f p.2) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
    NormedSpace.fromTangentSpace (C p)
        (immersionMeanCurvatureVector (I := Icone) ∇E C p) =
      ((finrank ℝ E : ℝ) / (((finrank ℝ E : ℝ) + 1) * (p.1 : ℝ))) •
        mvfderiv (𝓡 n) incl (f p.2) (immersionMeanCurvatureVector (I := I) ∇S f p.2) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I p.2)
  obtain ⟨c, hradial, hlink⟩ := exists_orthonormalBasis_cone g p b
  have hf' : ContMDiffAt I 𝓘(ℝ, F) 2 (incl ∘ f) p.2 :=
    (contMDiff_coe_sphere (m := 2) (n := n)).contMDiffAt.comp p.2 hf
  rw [immersionMeanCurvatureVector_eq_sum c, immersionMeanCurvatureVector_eq_sum b,
    Fintype.sum_sum_type]
  simp only [hradial, hlink, immersionSecondFundamentalFormAt_parametrization_radial hf',
    immersionSecondFundamentalFormAt_parametrization_sphere_inv_smul_link hf,
    Finset.sum_const_zero, zero_add]
  simp only [← Finset.smul_sum, ← map_sum]
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rw [Module.finrank_prod, Module.finrank_self, Nat.cast_add, Nat.cast_one]
  simp only [smul_smul]
  by_cases hm : finrank ℝ E = 0
  · have hb (i : Fin (finrank ℝ (TangentSpace I p.2))) : b i = 0 :=
      finrank_zero_iff_forall_zero.mp hm (b i)
    simp only [hb, map_zero, Finset.sum_const_zero, smul_zero]
  · congr 1
    have hm' : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hr := (coe_radiusDomain_pos p.1).ne'
    have hdim : (1 : ℝ) + finrank ℝ E ≠ 0 := by positivity
    field_simp
    ring

/-- The averaged trace with respect to `g.cone` vanishes at a positive-radius point exactly
when the averaged trace with respect to `g` vanishes at the link point. This characterizes
geometric minimality at these points when `g` is induced by the spherical link immersion. -/
theorem immersionMeanCurvatureVector_parametrization_sphere_eq_zero_iff
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : D) (hf : ContMDiffAt I (𝓡 n) 2 f p.2) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
    immersionMeanCurvatureVector (I := Icone) ∇E C p = 0 ↔
      immersionMeanCurvatureVector (I := I) ∇S f p.2 = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
  have h := immersionMeanCurvatureVector_parametrization_sphere g p hf
  constructor
  · intro hC
    by_cases hm : finrank ℝ E = 0
    · rw [immersionMeanCurvatureVector_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I p.2)), hm]
      simp
    · have hd : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have ha : 0 < (finrank ℝ E : ℝ) + 1 := by positivity
      have hr := coe_radiusDomain_pos p.1
      rw [hC, map_zero] at h
      apply injective_mvfderiv_subtypeVal_sphere (f p.2)
      rw [map_zero]
      exact (smul_eq_zero.mp h.symm).resolve_left (div_ne_zero hd (mul_ne_zero ha.ne' hr.ne'))
  · intro hS
    apply (NormedSpace.fromTangentSpace (C p)).injective
    simpa only [hS, map_zero, smul_zero] using h

/-- The averaged trace with respect to `g` vanishes everywhere exactly when the averaged
trace with respect to `g.cone` vanishes everywhere. No induced-metric condition is assumed. -/
theorem forall_immersionMeanCurvatureVector_parametrization_sphere_eq_zero_iff
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hf : ContMDiff I (𝓡 n) 2 f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
    (∀ p : D, immersionMeanCurvatureVector (I := Icone) ∇E C p = 0) ↔
      ∀ x : M, immersionMeanCurvatureVector (I := I) ∇S f x = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
  constructor
  · intro h x
    let r : radiusDomain := ⟨1, by simp⟩
    exact (immersionMeanCurvatureVector_parametrization_sphere_eq_zero_iff g (r, x) (hf x)).1
      (h (r, x))
  · intro h p
    exact (immersionMeanCurvatureVector_parametrization_sphere_eq_zero_iff g p (hf p.2)).2 (h p.2)

/-- With the spherical pullback metric on the link and its cone metric on the positive-radius
domain, the cone is a minimal immersion exactly when the spherical link is. The cone metric
is induced by the Euclidean parametrization, including for zero-dimensional links. -/
theorem isMinimalImmersion_parametrization_sphere_iff
    (hf : ContMDiff I (𝓡 n) 2 f)
    (hinj : ∀ x, Function.Injective (mfderiv I (𝓡 n) f x)) :
    let g := ((sphereRoundMetric (E := F)).ofLE (m := 1) le_top).pullback f
      (by simpa only [one_add_one_eq_two] using hf) hinj
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
    IsMinimalImmersion Icone ∇E C ↔ IsMinimalImmersion I ∇S f := by
  let g := ((sphereRoundMetric (E := F)).ofLE (m := 1) le_top).pullback f
    (by simpa only [one_add_one_eq_two] using hf) hinj
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
  have hf' : ContMDiff I 𝓘(ℝ, F) 2 (incl ∘ f) := contMDiff_coe_sphere.comp hf
  have hlink (x : M) (v w : TangentSpace I x) :
      g.inner x v w = ⟪mvfderiv I (incl ∘ f) x v, mvfderiv I (incl ∘ f) x w⟫_ℝ := by
    dsimp only [g]
    rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.ofLE_inner,
      sphereRoundMetric_inner, mvfderiv_comp x
        (contMDiff_coe_sphere.mdifferentiableAt two_ne_zero) (hf.mdifferentiableAt two_ne_zero)]
    rfl
  have hcone (p : D) (v w : TangentSpace Icone p) :
      ⟪mfderiv Icone 𝓘(ℝ, F) C p v, mfderiv Icone 𝓘(ℝ, F) C p w⟫_ℝ = ⟪v, w⟫_ℝ := by
    rw [g.cone.inner_eq]
    rw [cone_inner_eq_inner_mvfderiv_parametrization (hf'.mdifferentiableAt two_ne_zero)
      (Filter.Eventually.of_forall fun x ↦ norm_eq_of_mem_sphere (f x)) (hlink p.2)]
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
    rfl
  have hzero := forall_immersionMeanCurvatureVector_parametrization_sphere_eq_zero_iff g hf
  constructor
  · intro h
    refine ⟨isLeviCivitaConnection_leviCivitaConnection (𝓡 n), hf, ?_,
      hzero.mp h.meanCurvatureVector_eq_zero⟩
    intro x v w
    rw [g.inner_eq]
    dsimp only [g]
    rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.ofLE_inner]
    rfl
  · intro h
    exact ⟨isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, F),
      contMDiff_parametrization hf', hcone, hzero.mpr h.meanCurvatureVector_eq_zero⟩

end TauCeti.Manifold.Cone
