/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Hypersurface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Hyperquadrics have constant curvature

Let `F` be a finite-dimensional vector space with a nondegenerate symmetric bilinear form `b` of any
signature, taken as a constant metric on `F`, and let `f : M → F` be an immersion of codimension
one into the hyperquadric `{p | b (p, p) = ε}`, where `ε = ± 1`. The position vector `f` is then a
unit normal of sign `ε`. Its covariant derivative along `f` is `df`, so the scalar second
fundamental form is the induced form, `k = f^* b`, and the Gauss equation gives

`gM (R^M(u, v) w, z) = ε (gM (u, z) gM (v, w) - gM (u, w) gM (v, z))`,

that is, `M` has constant curvature `ε`. The three classical cases in dimension two are

* the unit sphere in Euclidean `ℝ³`, with `ε = 1` and curvature `1`;
* the hyperboloid `{b = -1}` in Minkowski space `ℝ^{1,2}`, a spacelike surface with `ε = -1` and
  curvature `-1`;
* the de Sitter surface `{b = 1}` in `ℝ^{1,2}`, a timelike surface with `ε = 1` and curvature `1`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsLeviCivitaConnection.alongMap_self_of_forall_apply_eq`: the covariant derivative of the
  position vector along a map into a vector space is the differential of the map.
* `IsLeviCivitaConnection.alongMap_const_of_forall_apply_eq`: constant fields along such a map are
  parallel.
* `IsLeviCivitaConnection.scalarSecondFundamentalForm_self_of_forall_apply_eq`: with the position
  vector as normal, `k` is the induced form.
* `mem_normalSpace_of_eventually_apply_self_eq`: the position vector is normal to a hyperquadric.
* `isInvertible_inducedFormL_of_eventually_apply_self_eq`: hyperquadrics with `ε ≠ 0` are
  nondegenerate hypersurfaces.
* `IsLeviCivitaConnection.apply_curvatureTensor_of_eventually_apply_self_eq`: hyperquadrics have
  constant curvature; `IsLeviCivitaConnection.curvatureTensor_eq_of_eventually_apply_self_eq` is the
  same as an identity of vectors.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (hyperquadrics).
-/

public section

open Bundle Filter CovariantDerivative Module
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {k l : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F) k}
  {cov : CovariantDerivative 𝓘(ℝ, F) F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)}
  {b : F →L[ℝ] F →L[ℝ] ℝ} {f : M → F} {x : M}

/-- The position vector along a map `f : M → F` into a vector space, as a tangent field along `f`,
has covariant derivative `df`, for a constant nondegenerate metric on `F` and a
Levi-Civita connection of it. -/
theorem IsLeviCivitaConnection.alongMap_self_of_forall_apply_eq
    (hcov : g.IsLeviCivitaConnection cov)
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    cov.alongMap I f
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) (f y)).symm (f y)) x = mfderiv I 𝓘(ℝ, F) f x := by
  -- The position field on `F`.
  let P : Π p : F, TangentSpace 𝓘(ℝ, F) p := fun p ↦
    (tangentSpaceCastModel 𝓘(ℝ, F) p).symm p
  have hP : DifferentiableAt ℝ P (f x) := differentiableAt_id
  have hP' : fderiv ℝ P (f x) = ContinuousLinearMap.id ℝ F := fderiv_id
  ext v
  have h := cov.alongMap_pullback f hf (mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hP)
  refine (congrArg (· v) h).trans ?_
  rw [ContinuousLinearMap.comp_apply,
    hcov.isMetricCompatible.eq_fderiv_of_forall_apply_eq hcov.isTorsionFree hb hP, hP']
  rfl

/-- A constant field along a map `f : M → F` into a vector space is parallel, for a constant
nondegenerate metric on `F` and a Levi-Civita connection of it. -/
theorem IsLeviCivitaConnection.alongMap_const_of_forall_apply_eq
    (hcov : g.IsLeviCivitaConnection cov)
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (c : F) :
    cov.alongMap I f (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) (f y)).symm c) x = 0 := by
  -- The constant field on `F`.
  let C : Π p : F, TangentSpace 𝓘(ℝ, F) p := fun p ↦ (tangentSpaceCastModel 𝓘(ℝ, F) p).symm c
  have hC : DifferentiableAt ℝ C (f x) := differentiableAt_const c
  have hC' : fderiv ℝ C (f x) = 0 := fderiv_const_apply c
  ext v
  have h := cov.alongMap_pullback f hf (mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hC)
  refine (congrArg (· v) h).trans ?_
  rw [ContinuousLinearMap.comp_apply,
    hcov.isMetricCompatible.eq_fderiv_of_forall_apply_eq hcov.isTorsionFree hb hC, hC']
  rfl

/-- The scalar second fundamental form of a map into a vector space with a constant nondegenerate
metric, with respect to the position vector, is the induced form. -/
theorem IsLeviCivitaConnection.scalarSecondFundamentalForm_self_of_forall_apply_eq
    (hcov : g.IsLeviCivitaConnection cov)
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    g.scalarSecondFundamentalForm I cov f
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) (f y)).symm (f y)) x =
      g.inducedFormL I f x := by
  ext v w
  rw [scalarSecondFundamentalForm_apply, hcov.alongMap_self_of_forall_apply_eq hb hf,
    inducedFormL_apply]

omit [FiniteDimensional ℝ F] in
/-- **The position vector is normal to hyperquadrics.** If `b (f, f)` is constant near `x`, then the
position vector `f x` is orthogonal to the range of `df_x` for the constant metric `b`. -/
theorem mem_normalSpace_of_eventually_apply_self_eq
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) {c : ℝ} (hfc : ∀ᶠ y in 𝓝 x, b (f y) (f y) = c) :
    (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (f x) ∈ g.normalSpace I f x := by
  rw [mem_normalSpace_iff]
  intro v
  -- The differential of `p ↦ b (p, p)` at `p` is `v ↦ b (p, v) + b (v, p)`.
  have hq : HasFDerivAt (fun p : F ↦ b p p) (b (f x) + b.flip (f x)) (f x) := by
    refine (b.hasFDerivAt_of_bilinear (hasFDerivAt_id (f x)) (hasFDerivAt_id (f x))).congr_fderiv ?_
    ext w
    simp
  have h0 : (fun p : F ↦ b p p) ∘ f =ᶠ[𝓝 x] fun _ ↦ c := hfc
  have h1 := congrArg (· v) (mvfderiv_comp x hq.differentiableAt.mdifferentiableAt hf)
  rw [h0.mvfderiv_eq, mvfderiv_const] at h1
  have h2 : (0 : ℝ) = b (f x) (mfderiv I 𝓘(ℝ, F) f x v) + b (mfderiv I 𝓘(ℝ, F) f x v) (f x) := by
    refine h1.trans ((mvfderiv_eq_fderiv_apply _ _ _).trans ?_)
    rw [hq.fderiv]
    rfl
  have h3 := g.apply_comm (f x) (mfderiv I 𝓘(ℝ, F) f x v)
    ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (f x))
  rw [hb, hb] at h3
  rw [hb]
  -- `tangentSpaceCastModel` is the identity of the model space.
  change b (f x) (mfderiv I 𝓘(ℝ, F) f x v) = 0
  change b (mfderiv I 𝓘(ℝ, F) f x v) (f x) = b (f x) (mfderiv I 𝓘(ℝ, F) f x v) at h3
  linarith

/-- **Hyperquadrics have constant curvature.** Let `g` be a constant nondegenerate metric on the
vector space `F`, with value `b`, and let `f : M → F` be `C³` at `x`, of codimension one, with
values near `x` in the hyperquadric `{p | b (p, p) = ε}`, `ε ^ 2 = 1`. If `gM` is a nondegenerate
metric on `M` induced by `f` near `x`, and `∇^M` a smooth Levi-Civita connection of `gM`,
then its curvature at `x` is
`gM (R^M(u, v) w, z) = ε (gM (u, z) gM (v, w) - gM (u, w) gM (v, z))`. -/
theorem IsLeviCivitaConnection.apply_curvatureTensor_of_eventually_apply_self_eq
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
    {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative covM ∞] [ContMDiffCovariantDerivative cov ∞]
    (hM : gM.IsLeviCivitaConnection covM)
    (hcov : g.IsLeviCivitaConnection cov) (hk : k ≠ 0)
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hdim : finrank ℝ E + 1 = finrank ℝ F) (hf : ContMDiffAt I 𝓘(ℝ, F) 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hfε : ∀ᶠ y in 𝓝 x, b (f y) (f y) = ε) (u v w z : TangentSpace I x) :
    gM x (covM.curvatureTensor x u v w) z =
      ε * (gM x u z * gM x v w - gM x u w * gM x v z) := by
  let ν : Π y : M, TangentSpace 𝓘(ℝ, F) (f y) := fun y ↦
    (tangentSpaceCastModel 𝓘(ℝ, F) (f y)).symm (f y)
  have hf1 : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, F) f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by norm_num))).mono
      fun y hy ↦ hy.mdifferentiableAt one_ne_zero
  have hνd {y : M} (hy : MDifferentiableAt I 𝓘(ℝ, F) f y) :
      MDifferentiableAt I 𝓘(ℝ, F).tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) y := by
    have hP : MDiffAt (T% (fun p : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) p).symm p)) (f y) :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 differentiableAt_id
    exact hP.comp y hy
  have hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.normalSpace I f y := by
    filter_upwards [hf1, eventually_eventually_nhds.2 hfε] with y hy hyε
    exact mem_normalSpace_of_eventually_apply_self_eq hb hy hyε
  rw [hM.apply_curvatureTensor_eq_add_scalarSecondFundamentalForm hdim hcov hk hf hgM
    (hνd hf1.self_of_nhds) hνn hε ((hb _ _ _).trans hfε.self_of_nhds),
    hcov.curvatureTensor_eq_zero_of_forall_apply_eq hb,
    hcov.scalarSecondFundamentalForm_self_of_forall_apply_eq hb hf1.self_of_nhds,
    ← hgM.self_of_nhds]
  simp

/-- **Hyperquadrics have constant curvature**, as an identity of vectors:
`R^M(u, v) w = ε (gM (v, w) u - gM (u, w) v)`, under the assumptions of
`IsLeviCivitaConnection.apply_curvatureTensor_of_eventually_apply_self_eq`. -/
theorem IsLeviCivitaConnection.curvatureTensor_eq_of_eventually_apply_self_eq
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
    {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative covM ∞] [ContMDiffCovariantDerivative cov ∞]
    (hM : gM.IsLeviCivitaConnection covM)
    (hcov : g.IsLeviCivitaConnection cov) (hk : k ≠ 0)
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hdim : finrank ℝ E + 1 = finrank ℝ F) (hf : ContMDiffAt I 𝓘(ℝ, F) 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hfε : ∀ᶠ y in 𝓝 x, b (f y) (f y) = ε) (u v w : TangentSpace I x) :
    covM.curvatureTensor x u v w = ε • (gM x v w • u - gM x u w • v) := by
  refine sub_eq_zero.1 ((gM.nondegenerate x).1 _ fun z ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply,
    hM.apply_curvatureTensor_of_eventually_apply_self_eq hcov hk hb hdim hf hgM hε hfε]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  ring

/-- **Hyperquadrics are nondegenerate hypersurfaces.** If `f : M → F` has codimension one and
injective differential at `x` and takes values near `x` in the hyperquadric `{p | b (p, p) = ε}`
with `ε ≠ 0`, the form induced at `x` from the constant metric `b` is strong. -/
theorem isInvertible_inducedFormL_of_eventually_apply_self_eq
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hdim : finrank ℝ E + 1 = finrank ℝ F) (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) {ε : ℝ} (hε : ε ≠ 0)
    (hfε : ∀ᶠ y in 𝓝 x, b (f y) (f y) = ε) : (g.inducedFormL I f x).IsInvertible :=
  isInvertible_inducedFormL_of_normal hdim hinj
    (mem_normalSpace_of_eventually_apply_self_eq hb hf hfε)
    ((hb _ _ _).trans_ne (hfε.self_of_nhds.trans_ne hε))

end TauCeti.Manifold.ContMDiffNondegenerateMetric
