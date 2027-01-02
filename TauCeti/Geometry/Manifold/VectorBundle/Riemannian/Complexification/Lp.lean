/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric.Lp.Basic

/-!
# Real `Lᵖ` sections as complex `Lᵖ` sections of the complexification

Let `E` be a real `C^n` vector bundle with a `C^n` Riemannian metric `g`, and `ℂ ⊗ E` its
complexification with the Hermitian metric of `g`
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`), whose norm is
`‖s + i t‖² = g(s, s) + g(t, t)`. A real section `u` of `E` is the complex section
`x ↦ 1 ⊗ u x` of `ℂ ⊗ E`, of the same pointwise norm
(`Bundle.ContMDiffRiemannianMetric.complexificationNormedAddCommGroup_norm_one_tmul`). This file
shows that this is a real-linear isometry

`ι : Lᵖ(E, μ) → Lᵖ(ℂ ⊗ E, μ)`, `(ι u)(x) = 1 ⊗ u(x)`

from the real `Lᵖ` space of `E` with the metric `g` (the sections of `TauCeti.WithFiberMetric g`)
to the complex `Lᵖ` space of `ℂ ⊗ E` (`Bundle.ContMDiffRiemannianMetric.oneTmulLp`). In the
complexified trivializations the coordinates of `1 ⊗ v` are the real coordinates of `v`, so `ι`
preserves measurability (`Bundle.ContMDiffRiemannianMetric.aestronglyMeasurableSection_one_tmul`).
For `p = 2` the Hermitian inner product of two real sections is their real inner product,
`⟪ι u, ι v⟫_ℂ = ⟪u, v⟫_ℝ` (`Bundle.ContMDiffRiemannianMetric.inner_oneTmulLp`), and on a compact
manifold `ι` sends the class of a smooth section `s` to the class of the smooth section `1 ⊗ s`
(`Bundle.ContMDiffRiemannianMetric.oneTmulLp_toLp`). Conversely, a smooth section `v` of `ℂ ⊗ E`
whose class is `ι f` for a real `f` has `f` as the class of its real part
(`Bundle.ContMDiffRiemannianMetric.toLp_realPartLinearMap_eq_of_toLp_eq_oneTmulLp`).

This is how a real operator on the `L²` sections of `E`, such as an operator built from real
differential forms, is compared with a complex-linear operator on the `L²` sections of `ℂ ⊗ E`,
such as the realization of the complexification of a real elliptic operator.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.oneTmulLp`: the real-linear isometry `u ↦ 1 ⊗ u` from the real
  `Lᵖ` sections of `E` to the complex `Lᵖ` sections of `ℂ ⊗ E`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.coeFn_oneTmulLp`: `(ι u)(x) = 1 ⊗ u(x)` almost everywhere.
* `Bundle.ContMDiffRiemannianMetric.inner_oneTmulLp`: `⟪ι u, ι v⟫_ℂ = ⟪u, v⟫_ℝ`.
* `Bundle.ContMDiffRiemannianMetric.oneTmulLp_eq_I_smul_oneTmulLp_iff`: `ι u = i ι v` only for
  `u = v = 0`.
* `Bundle.ContMDiffRiemannianMetric.oneTmulLp_toLp`: `ι` sends the class of a smooth section `s`
  to the class of `1 ⊗ s`.
* `Bundle.ContMDiffRiemannianMetric.toLp_realPartLinearMap_eq_of_toLp_eq_oneTmulLp`: a smooth
  section of `ℂ ⊗ E` whose class is `ι f` has `f` as the class of its real part.
-/

public noncomputable section

open Bundle MeasureTheory TauCeti
open scoped Manifold ContDiff TensorProduct InnerProductSpace ENNReal

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]

namespace Bundle.ContMDiffRiemannianMetric

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]
  (g : ContMDiffRiemannianMetric IB n F E)

/-- The norm of a real vector `1 ⊗ v` of the complexification is the norm of `v` for `g`. -/
theorem complexificationNormedAddCommGroup_norm_one_tmul (x : B) (v : E x) :
    letI := g.complexificationNormedAddCommGroup x
    ‖(1 : ℂ) ⊗ₜ[ℝ] v‖ =
      ‖WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x v‖ := by
  let := g.complexificationNormedAddCommGroup x
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [complexificationNormedAddCommGroup_norm_sq, ← real_inner_self_eq_norm_sq,
    WithFiberMetric.inner_toWithFiberMetric]
  simp

variable [MeasurableSpace B] [OpensMeasurableSpace B] {μ : Measure B}

/-- **Real sections are measurable as complex sections.** If a section `u` of `E` is
a.e.-strongly measurable, so is the section `x ↦ 1 ⊗ u x` of the complexification: in the
complexified trivializations its coordinates are the real coordinates of `u`. -/
theorem aestronglyMeasurableSection_one_tmul
    {u : ∀ x, WithFiberMetric g.toContinuousRiemannianMetric x}
    (hu : AEStronglyMeasurableSection ℝ F μ u) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    AEStronglyMeasurableSection ℂ (Complexification F) μ
      (fun x ↦ (1 : ℂ) ⊗ₜ[ℝ]
        (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x).symm (u x)) := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  refine .mk fun e' he' ↦ ?_
  obtain ⟨e, he, rfl⟩ := mem_trivializationAtlas_complexification_iff.1 he'
  have : MemTrivializationAtlas e := he
  -- The bundle carrying `g` has the trivializations of `E`.
  have hu' := hu.aestronglyMeasurable_continuousLinearMapAt
    (e.withFiberMetric g.toContinuousRiemannianMetric)
  rw [Trivialization.baseSet_withFiberMetric] at hu'
  rw [Trivialization.baseSet_complexification]
  refine ((Complexification.ofRealLI F).continuous.comp_aestronglyMeasurable hu').congr ?_
  filter_upwards [ae_restrict_mem e.open_baseSet.measurableSet] with x hx
  rw [Complexification.ofRealLI_apply, e.continuousLinearMapAt_complexification ℂ hx]
  ext
  · rw [Complexification.ofReal_re, realPart_one_tmul,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
        ((Trivialization.baseSet_withFiberMetric _ e).symm ▸ hx),
      ← ContinuousLinearEquiv.apply_symm_apply
        (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x) (u x),
      Trivialization.withFiberMetric_apply, ContinuousLinearEquiv.symm_apply_apply]
  · simp

variable [SecondCountableTopology B] {p : ℝ≥0∞}

/-- The section `x ↦ 1 ⊗ u x` of the complexification has the pointwise norm of `u`, so it is
`p`-integrable with `u`. -/
private theorem memLp_norm_one_tmul
    (u : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) p μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    MemLp (fun x ↦ ‖(1 : ℂ) ⊗ₜ[ℝ]
      (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x).symm (u x)‖) p μ := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  simpa only [complexificationNormedAddCommGroup_norm_one_tmul,
    ContinuousLinearEquiv.apply_symm_apply] using u.memLp_norm

variable [Fact (1 ≤ p)]

variable (μ p) in
/-- **Real sections as complex sections of the complexification.** The real-linear isometry
`u ↦ (x ↦ 1 ⊗ u x)` from the real `Lᵖ` sections of a real bundle `E` with the metric `g` to the
complex `Lᵖ` sections of its complexification `ℂ ⊗ E` with the Hermitian metric of `g`. -/
def oneTmulLp :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) p μ →ₗᵢ[ℝ]
      LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) p μ :=
  letI := fun x ↦ g.complexificationNormedAddCommGroup x
  letI := fun x ↦ g.complexificationInnerProductSpace x
  letI := g.continuousFiberNorm_complexification
  { toFun u := LpSection.mk (fun x ↦ (1 : ℂ) ⊗ₜ[ℝ]
        (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x).symm (u x))
      (g.aestronglyMeasurableSection_one_tmul u.aestronglyMeasurableSection)
      (g.memLp_norm_one_tmul u)
    map_add' u v := by
      rw [LpSection.mk_add, LpSection.mk_eq_mk_iff]
      filter_upwards [LpSection.coeFn_add u v] with x hx
      rw [hx, map_add, TensorProduct.tmul_add]
    map_smul' c u := by
      rw [RingHom.id_apply, ← Complex.coe_smul, LpSection.mk_smul, LpSection.mk_eq_mk_iff]
      filter_upwards [LpSection.coeFn_smul u c] with x hx
      rw [hx, map_smul, TensorProduct.tmul_smul, Complex.coe_smul]
      -- The real scalar action of the tensor product and the restriction to `ℝ` of its complex
      -- scalar action agree definitionally.
      rfl
    norm_map' u := by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LpSection.norm_mk, LpSection.norm_def]
      simp only [complexificationNormedAddCommGroup_norm_one_tmul,
        ContinuousLinearEquiv.apply_symm_apply] }

/-- The section `ι u` is `x ↦ 1 ⊗ u x` almost everywhere. -/
theorem coeFn_oneTmulLp
    (u : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) p μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∀ᵐ x ∂μ, g.oneTmulLp μ p u x =
      (1 : ℂ) ⊗ₜ[ℝ]
        (WithFiberMetric.toWithFiberMetric g.toContinuousRiemannianMetric x).symm (u x) :=
  letI := fun x ↦ g.complexificationNormedAddCommGroup x
  letI := fun x ↦ g.complexificationInnerProductSpace x
  letI := g.continuousFiberNorm_complexification
  LpSection.coeFn_mk _ _

/-- **The inclusion of real sections preserves inner products.** The Hermitian `L²` inner
product of the complex sections `1 ⊗ u` and `1 ⊗ v` is the real `L²` inner product of `u` and
`v`. -/
@[simp]
theorem inner_oneTmulLp
    (u v : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ⟪g.oneTmulLp μ 2 u, g.oneTmulLp μ 2 v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  let := g.continuousFiberNorm_complexification
  rw [LpSection.inner_def, LpSection.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_oneTmulLp u, g.coeFn_oneTmulLp v] with x hu hv
  rw [hu, hv, complexificationInnerProductSpace_inner_tmul_tmul, WithFiberMetric.inner_eq]
  simp only [map_one, one_mul, WithFiberMetric.toWithFiberMetric_symm_apply,
    ContMDiffRiemannianMetric.toContinuousRiemannianMetric_inner]

/-- **Real and imaginary sections meet only in `0`.** The complex sections `1 ⊗ u` and `i (1 ⊗ v)`
of `ℂ ⊗ E`, for real `L²` sections `u` and `v`, agree only when `u` and `v` vanish: `1 ⊗ u` is
orthogonal to `i (1 ⊗ v)` for the real part of the Hermitian inner product. -/
theorem oneTmulLp_eq_I_smul_oneTmulLp_iff
    {u v : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    g.oneTmulLp μ 2 u = Complex.I • g.oneTmulLp μ 2 v ↔ u = 0 ∧ v = 0 := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  let := g.continuousFiberNorm_complexification
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by simp [hu, hv]⟩
  -- The real part of `⟪1 ⊗ u, 1 ⊗ u⟫ = ⟪1 ⊗ u, i (1 ⊗ v)⟫ = i ⟪u, v⟫` is `‖u‖² = 0`.
  have hre := congrArg (fun w ↦ RCLike.re ⟪g.oneTmulLp μ 2 u, w⟫_ℂ) h
  simp only [inner_smul_right, inner_oneTmulLp, RCLike.re_to_complex, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    sub_zero] at hre
  have hu : u = 0 := inner_self_eq_zero.1 hre
  subst hu
  rw [map_zero, eq_comm, smul_eq_zero] at h
  exact ⟨rfl,
    (map_eq_zero_iff _ (g.oneTmulLp μ 2).injective).1 (h.resolve_left Complex.I_ne_zero)⟩

/-- **Smooth sections.** On a compact manifold, the inclusion sends the class of a smooth section
`s` of `E` to the class of the smooth section `1 ⊗ s` of the complexification. -/
@[simp]
theorem oneTmulLp_toLp [T2Space B] [CompactSpace B] [BorelSpace B] [IsFiniteMeasure μ]
    (s : Cₛ^∞⟮IB; F, E⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : B) : Module ℝ (ℂ ⊗[ℝ] E x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] E x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
      instVectorBundleRealComplexification F E
    g.oneTmulLp μ p (WithFiberMetric.toLp μ p g.toContinuousRiemannianMetric s) =
      ContMDiffSection.toLp p μ (ContMDiffSection.oneTmulLinearMap IB F ∞ E s) := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  let := g.continuousFiberNorm_complexification
  let : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
  let (x : B) : Module ℝ (ℂ ⊗[ℝ] E x) :=
    (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] E x)).toModule
  have : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
    instVectorBundleRealComplexification F E
  apply LpSection.ext
  filter_upwards [g.coeFn_oneTmulLp (WithFiberMetric.toLp μ p g.toContinuousRiemannianMetric s),
    WithFiberMetric.coeFn_toLp μ p g.toContinuousRiemannianMetric s,
    ContMDiffSection.coeFn_toLp (I := IB) (F := Complexification F)
      (E := fun x ↦ ℂ ⊗[ℝ] E x) p μ (ContMDiffSection.oneTmulLinearMap IB F ∞ E s)]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContMDiffSection.oneTmulLinearMap_apply,
    ContinuousLinearEquiv.symm_apply_apply]

open ContMDiffSection in
/-- **Real classes of smooth complex sections are classes of their real parts.** On a compact
manifold, if the class in `L²(ℂ ⊗ E, μ)` of a smooth section `v` of the complexification is
`1 ⊗ f` for a real section `f ∈ L²(E, μ)`, then `f` is the class of the real part of `v`. -/
theorem toLp_realPartLinearMap_eq_of_toLp_eq_oneTmulLp [T2Space B] [CompactSpace B]
    [BorelSpace B] [IsFiniteMeasure μ] {v : Cₛ^∞⟮IB; Complexification F, fun x ↦ ℂ ⊗[ℝ] E x⟯}
    {f : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : B) : Module ℝ (ℂ ⊗[ℝ] E x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] E x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
      instVectorBundleRealComplexification F E
    ContMDiffSection.toLp 2 μ v = g.oneTmulLp μ 2 f →
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric
        (realPartLinearMap IB F ∞ E v) = f := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  let := g.continuousFiberNorm_complexification
  let : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
  let (x : B) : Module ℝ (ℂ ⊗[ℝ] E x) :=
    (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] E x)).toModule
  have : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) :=
    instVectorBundleRealComplexification F E
  intro h
  -- Writing `v = 1 ⊗ u + i (1 ⊗ w)` for its real and imaginary parts, `1 ⊗ (f - u) = i (1 ⊗ w)`,
  -- which forces `f = u` by `oneTmulLp_eq_I_smul_oneTmulLp_iff`.
  rw [← oneTmulLinearMap_realPartLinearMap_add_ITmulLinearMap_imaginaryPartLinearMap v,
    ← I_smul_oneTmulLinearMap, map_add, map_smul, ← g.oneTmulLp_toLp, ← g.oneTmulLp_toLp,
    ← eq_sub_iff_add_eq', ← map_sub] at h
  exact (sub_eq_zero.1 (g.oneTmulLp_eq_I_smul_oneTmulLp_iff.1 h.symm).1).symm

end Bundle.ContMDiffRiemannianMetric
