/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SourceIsometry
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Immersions into a Euclidean space under a homothety

Let `f : M → F` be a map into a finite-dimensional inner product space `F` with its flat
Levi-Civita connection. The second fundamental form of `c • f` is `c` times that of `f`
(`TauCeti.immersionSecondFundamentalFormAt_const_smul`): the derivative of `df` scales by `c`, and
for `c ≠ 0` the map `c • f` has the same normal spaces as `f`
(`TauCeti.orthogonalNormalSpace_const_smul`). For `c = 0` both sides vanish.

For the same metric on `M`, the mean curvature vector of `c • f` is `c H`
(`TauCeti.immersionMeanCurvatureVector_const_smul`). Rescaling the metric `g` of `M` by a smooth
function `u > 0` multiplies the mean curvature vector at `x` by `(u x)⁻¹`
(`TauCeti.immersionMeanCurvatureVector_rescale`): an orthonormal basis of `T_x M` for `u g` is
`(√(u x))⁻¹` times one for `g`. For `c ≠ 0`, the metric that `c • f` induces from
a metric `g` induced by `f` is `c² g`, so on the copy `TauCeti.WithMetric` of `M` carrying `c² g`
the map `c • f` has mean curvature vector `c⁻¹ H`
(`TauCeti.immersionMeanCurvatureVector_const_smul_rescale`).

For `r > 0`, the sphere of radius `r` in a Euclidean space `E`, `dim E = n + 1`, is the image of
the unit sphere `Sⁿ` under `x ↦ r x`, which induces the round metric of radius `r`,
`TauCeti.sphereRoundMetricOfRadius`, that is `r² g` for the round metric `g` of `Sⁿ`. With the
unit sphere's `H = -x`, its mean curvature vector at `r x` is `-x / r`
(`TauCeti.immersionMeanCurvatureVector_const_smul_sphere`): the mean curvature of a round sphere is
the inverse of its radius.

## Main results

* `TauCeti.orthogonalNormalSpace_const_smul`: `ν_{c • f} = ν_f`.
* `TauCeti.immersionSecondFundamentalFormAt_const_smul`: `B^{c • f} = c B^f`.
* `TauCeti.immersionMeanCurvatureVector_const_smul`: `H^{c • f} = c H^f` for the same metric.
* `TauCeti.immersionMeanCurvatureVector_rescale`: `H_x = (u x)⁻¹ H^g_x` for the metric `u g`.
* `TauCeti.immersionMeanCurvatureVector_const_smul_rescale`: `H^{c • f} = c⁻¹ H^f` for the
  induced metrics `c² g` and `g`.
* `TauCeti.immersionMeanCurvatureVector_const_smul_sphere`: `H = -x / r` on the sphere of radius
  `r`.
-/

public section

noncomputable section

open Bundle Manifold Module
open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti

open TauCeti.Manifold CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Normal spaces under a homothety**: for `c ≠ 0`, the map `c • f` has the normal spaces of
`f`. -/
theorem orthogonalNormalSpace_const_smul {f : M → F} {x : M} {c : ℝ} (hc : c ≠ 0) :
    orthogonalNormalSpace I 𝓘(ℝ, F) (fun y ↦ c • f y) x = orthogonalNormalSpace I 𝓘(ℝ, F) f x := by
  rw [orthogonalNormalSpace_def, orthogonalNormalSpace_def, mfderiv_fun_const_smul_field,
    ContinuousLinearMap.toLinearMap_smul]
  exact congrArg Submodule.orthogonal (LinearMap.range_smul _ _ hc)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 2 M]

/-- For `f` of class `C²` at `x`, `B^f_x(v, w)` is the normal part of the derivative at `x`, in the
direction `v`, of the map `U y = df_y (W y)`, where `W` is a vector field extending `w`. The tangent
spaces of `F` are `F` by definition, and `U` is `F`-valued. -/
private theorem immersionSecondFundamentalFormAt_model_space {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (v w : TangentSpace I x) {U : M → F}
    (hU : ∀ y, mfderiv I 𝓘(ℝ, F) f y (FiberBundle.extend E w y) = U y) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x v w =
      (orthogonalNormalSpace I 𝓘(ℝ, F) f x).starProjection (mfderiv I 𝓘(ℝ, F) U x v) := by
  obtain rfl : (fun y ↦ (mfderiv I 𝓘(ℝ, F) f y (FiberBundle.extend E w y) : F)) = U := funext hU
  have hV := FiberBundle.mdifferentiableAt_extend I E v
  have hW := FiberBundle.mdifferentiableAt_extend I E w
  have hdW : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y ↦ (mfderiv I 𝓘(ℝ, F) f y (FiberBundle.extend E w y) : F)) x := by
    simpa only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply] using mdifferentiableAt_mvfderiv_apply hf le_rfl hW
  have h := immersionSecondFundamentalFormAt_apply (cov := leviCivitaConnection 𝓘(ℝ, F) F) hf hV hW
  rw [immersionSecondFundamentalForm_model_space (hf.mdifferentiableAt two_ne_zero) hdW] at h
  simpa only [FiberBundle.extend_apply_self] using h

/-- The second fundamental form of a constant map vanishes. The map is given by an equation because
the type of the form depends on it, so that a map cannot be rewritten to a constant one inside the
form. -/
private theorem immersionSecondFundamentalFormAt_eq_zero_of_eq_const {f : M → F} {a : F}
    (h : f = fun _ ↦ a) (x : M) (v w : TangentSpace I x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x v w = 0 := by
  subst h
  rw [immersionSecondFundamentalFormAt_model_space contMDiffAt_const v w (U := fun _ ↦ 0)
    fun _ ↦ DFunLike.congr_fun mfderiv_const _]
  -- The derivative of the zero map lies in the tangent space of `F` at `0`, not at `a`; both are
  -- `F` by definition, so the last steps are applied by `exact`.
  exact (congrArg _ (DFunLike.congr_fun mfderiv_const v)).trans (map_zero _)

/-- The case of `TauCeti.immersionSecondFundamentalFormAt_const_smul` where `f` is `C²` at `x` and
`c ≠ 0`. -/
private theorem immersionSecondFundamentalFormAt_const_smul_of_contMDiffAt {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) {c : ℝ} (hc : c ≠ 0) (v w : TangentSpace I x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) (fun y ↦ c • f y) x v
        w =
      c • immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x v w := by
  have hcf : ContMDiffAt I 𝓘(ℝ, F) 2 (fun y ↦ c • f y) x :=
    (contDiff_const_smul c).contMDiff.contMDiffAt.comp x hf
  -- The field `y ↦ df_y (W y)`, as an `F`-valued map. That of `c • f` is `c • U`.
  let U : M → F := fun y ↦ mfderiv I 𝓘(ℝ, F) f y (FiberBundle.extend E w y)
  rw [immersionSecondFundamentalFormAt_model_space hf v w (U := U) fun _ ↦ rfl,
    immersionSecondFundamentalFormAt_model_space hcf v w (U := fun y ↦ c • U y)
      fun _ ↦ DFunLike.congr_fun (mfderiv_fun_const_smul_field c) _]
  simp only [orthogonalNormalSpace_const_smul hc]
  -- The two sides lie in the tangent spaces of `F` at `c • f x` and `f x`. Both are `F` by
  -- definition, but not syntactically, so the last steps are applied by `exact`.
  exact (congrArg _ (DFunLike.congr_fun (mfderiv_fun_const_smul_field c) v)).trans (map_smul _ c _)

/-- **The second fundamental form under a homothety**: `B^{c • f}_x(v, w) = c B^f_x(v, w)`. For
`c = 0` both sides vanish. -/
theorem immersionSecondFundamentalFormAt_const_smul (f : M → F) (x : M) (c : ℝ)
    (v w : TangentSpace I x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) (fun y ↦ c • f y) x v
        w =
      c • immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x v w := by
  -- The two sides lie in the tangent spaces of `F` at `c • f x` and `f x`. Both are `F` by
  -- definition, but not syntactically, so the zero cases are closed by `exact`.
  rcases eq_or_ne c 0 with rfl | hc
  · exact (immersionSecondFundamentalFormAt_eq_zero_of_eq_const (a := 0)
      (funext fun y ↦ zero_smul ℝ (f y)) x v w).trans (zero_smul ℝ _).symm
  by_cases hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x
  · exact immersionSecondFundamentalFormAt_const_smul_of_contMDiffAt hf hc v w
  · -- Both forms vanish, as `c • f` is not `C²` either.
    rw [immersionSecondFundamentalFormAt_of_not_contMDiffAt hf,
      immersionSecondFundamentalFormAt_of_not_contMDiffAt
        ((contMDiffAt_const_smul_iff₀ hc).not.2 hf)]
    exact (smul_zero c).symm

/-! ### The mean curvature vector for the induced metric -/

section MeanCurvature

variable [RiemannianBundle (fun y : M ↦ TangentSpace I y)]

/-- **The mean curvature vector under a homothety of the target**: `H^{c • f}_x = c H^f_x` for the
same metric on `M`. -/
theorem immersionMeanCurvatureVector_const_smul (f : M → F) (x : M) (c : ℝ) :
    immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) (fun y ↦ c • f y) x =
      c • immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [immersionMeanCurvatureVector_eq_sum b, immersionMeanCurvatureVector_eq_sum b]
  simp only [immersionSecondFundamentalFormAt_const_smul]
  -- The two sides lie in the tangent spaces of `F` at `c • f x` and `f x`, which are `F` by
  -- definition but carry different instance terms, so the last steps are applied by `exact`.
  exact (congrArg (_ • ·) Finset.smul_sum.symm).trans (smul_comm _ _ _)

variable {k : ℕ∞ω} {g : ContMDiffRiemannianMetric I k E (fun y : M ↦ TangentSpace I y)}

/-- **The mean curvature vector under a conformal rescaling of the metric.** Let `g` be the
metric of `M` and `u > 0` a smooth function. On the copy of `M` carrying `u g`, the map `f` has
mean curvature vector `(u x)⁻¹ H` at `x`, where `H` is the mean curvature vector of `f` for `g`. -/
theorem immersionMeanCurvatureVector_rescale
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = ⟪v, w⟫_ℝ) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) k u) (hu_pos : ∀ y, 0 < u y) {f : M → F}
    (p : WithMetric (g.rescale u hu hu_pos)) :
    immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
        (fun q : WithMetric (g.rescale u hu hu_pos) ↦ f q.ofWithMetric) p =
      (u p.ofWithMetric)⁻¹ • immersionMeanCurvatureVector (I := I)
        (leviCivitaConnection 𝓘(ℝ, F) F) f p.ofWithMetric := by
  obtain ⟨x⟩ := p
  -- An orthonormal basis `b` of `T_x M` for `g`, read on the copy carrying `g`, on `M`, and
  -- rescaled on the copy carrying `u g`.
  set b := stdOrthonormalBasis ℝ (TangentSpace I (WithMetric.toWithMetric g x))
  obtain ⟨e, he⟩ := WithMetric.exists_linearIsometryEquiv_eq_mfderiv_ofWithMetric g
    (fun y v w ↦ (hg y v w).symm) x
  obtain ⟨b', hb'⟩ := exists_orthonormalBasis_rescale_immersionSecondFundamentalFormAt
    (cov := leviCivitaConnection 𝓘(ℝ, F) F) (hu := hu) (hu_pos := hu_pos) f b
  have hterm (i) : immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F)
      (fun q : WithMetric (g.rescale u hu hu_pos) ↦ f q.ofWithMetric)
        (WithMetric.toWithMetric _ x) (b' i) (b' i) =
      (u x)⁻¹ • immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x
        (b.map e i) (b.map e i) := by
    refine (hb' i i).trans ?_
    rw [immersionSecondFundamentalFormAt_comp_ofWithMetric, OrthonormalBasis.map_apply, he]
  rw [immersionMeanCurvatureVector_eq_sum b', immersionMeanCurvatureVector_eq_sum (b.map e)]
  simp only [hterm, ← Finset.smul_sum, smul_comm (u x)⁻¹]

/-- **The mean curvature vector under a homothety.** Let `g` be the metric of `M` and `c ≠ 0`. On
the copy of `M` carrying `c² g`, the metric induced by `c • f` when `f` induces `g`, the map
`c • f` has mean curvature vector `c⁻¹ H`, where `H` is the mean curvature vector of `f`. -/
theorem immersionMeanCurvatureVector_const_smul_rescale
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = ⟪v, w⟫_ℝ) {c : ℝ} (hc : c ≠ 0)
    {f : M → F} (p : WithMetric (g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ by positivity)) :
    immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
        (fun q : WithMetric (g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ by positivity) ↦
          c • f q.ofWithMetric) p =
      c⁻¹ • immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f
        p.ofWithMetric := by
  have hc' : (c ^ 2)⁻¹ * c = c⁻¹ := by field_simp
  rw [immersionMeanCurvatureVector_rescale hg _ _ (f := fun y ↦ c • f y) p,
    immersionMeanCurvatureVector_const_smul]
  -- `H^{c • f}` and `c H^f` lie in the tangent spaces of `F` at `c • f x` and `f x`, which are
  -- both `F`, so `smul_smul` is applied by `exact` rather than by `rw`.
  exact (smul_smul _ _ _).trans (congrArg (· • _) hc')

end MeanCurvature

/-! ### Round spheres of any radius -/

section Sphere

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- **The mean curvature vector of a round sphere**: for `r > 0`, the unit sphere `Sⁿ`, `n > 0`,
carrying the round metric of radius `r`, induced by `x ↦ r x`, has mean curvature vector
`H = -x / r` at `r x`. -/
theorem immersionMeanCurvatureVector_const_smul_sphere (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    (p : WithMetric (sphereRoundMetricOfRadius (E := E) (n := n) r hr)) :
    (immersionMeanCurvatureVector (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
        (fun q : WithMetric (sphereRoundMetricOfRadius (E := E) (n := n) r hr) ↦
          r • (q.ofWithMetric : E)) p : E) =
      -r⁻¹ • (p.ofWithMetric : E) := by
  -- Unfold `sphereRoundMetricOfRadius r hr`, the rescaling by `r ^ 2` of the round metric, in the
  -- type of `p` and of the immersion together.
  revert p
  rw [sphereRoundMetricOfRadius_def]
  intro p
  rw [immersionMeanCurvatureVector_const_smul_rescale (fun y v w ↦ by
      rw [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner,
        inner_tangentSpace_sphere]) hr.ne' p,
    immersionMeanCurvatureVector_subtypeVal_sphere hn]
  -- The left side is a vector of the tangent space of `E` at `x`, which is `E` by definition but
  -- carries a different instance term, so the sign is moved by `exact` rather than by `rw`.
  exact (smul_neg _ _).trans (neg_smul _ _).symm

end Sphere

end TauCeti
