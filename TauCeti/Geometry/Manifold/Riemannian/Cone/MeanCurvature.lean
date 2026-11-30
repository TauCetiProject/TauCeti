/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.SphericalCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Cone.TangentBasis
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature

/-!
# Mean curvature of a spherical cone

The radial direction contributes zero to the trace of the second fundamental form of a
regular cone. The remaining orthonormal directions contribute the spherical link trace
divided by the radius. The averaged mean curvature of the cone is therefore the included
mean curvature of the link multiplied by `m / ((m + 1) * r)`, where `m` is the link dimension.

Adapted from Yangyang Li's formalization, ported by Riccardo Brasca.
-/

public noncomputable section

open Bundle CovariantDerivative Metric Module
open scoped ContDiff Manifold TauCeti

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

/-- The averaged mean curvature of the regular cone over `f` is the included mean curvature of
the spherical link, multiplied by the link dimension over the product of the cone dimension
and the radius. -/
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

/-- The regular cone is minimal at a positive-radius point exactly when the spherical link
is minimal at the corresponding point. -/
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

/-- A spherical link has vanishing mean curvature everywhere exactly when its regular cone
has vanishing mean curvature everywhere. -/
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

end TauCeti.Manifold.Cone
