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
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Rescale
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
open scoped InnerProductSpace Manifold ContDiff Topology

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

/-- The second fundamental form of a constant map vanishes. The map is given by an equation because
the type of the form depends on it, so that a map cannot be rewritten to a constant one inside the
form. -/
private theorem immersionSecondFundamentalFormAt_eq_zero_of_eq_const {f : M → F} {a : F}
    (h : f = fun _ ↦ a) (x : M) (v w : TangentSpace I x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x v w = 0 := by
  subst h
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  have hWx : W x = w := FiberBundle.extend_apply_self E w
  -- The field `y ↦ df_y (W y)`, as an `F`-valued map, is zero.
  set U : M → F := fun y ↦ mfderiv I 𝓘(ℝ, F) (fun _ : M ↦ a) y (W y)
  have hU : U = fun _ ↦ 0 := funext fun y ↦
    DFunLike.congr_fun (mfderiv_const (I := I) (I' := 𝓘(ℝ, F)) (c := a) (x := y)) (W y)
  have hdU : mfderiv I 𝓘(ℝ, F) U x = 0 := by
    rw [hU]
    exact mfderiv_const
  have hUx : MDifferentiableAt I 𝓘(ℝ, F) U x := hU ▸ mdifferentiableAt_const
  rw [← hVx, ← hWx, immersionSecondFundamentalFormAt_apply contMDiffAt_const hV hW,
    immersionSecondFundamentalForm_model_space mdifferentiableAt_const hUx]
  -- As in the next proof, `change` restates the goal with the `F`-valued map `U`.
  change (orthogonalNormalSpace I 𝓘(ℝ, F) (fun _ : M ↦ a) x).starProjection
    (mfderiv I 𝓘(ℝ, F) U x (V x)) = 0
  rw [hdU]
  exact map_zero _

/-- The case of `TauCeti.immersionSecondFundamentalFormAt_const_smul` where `f` is `C²` at `x` and
`c ≠ 0`. -/
private theorem immersionSecondFundamentalFormAt_const_smul_of_contMDiffAt {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) {c : ℝ} (hc : c ≠ 0) (v w : TangentSpace I x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) (fun y ↦ c • f y) x v
        w =
      c • immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x v w := by
  have hcf : ContMDiffAt I 𝓘(ℝ, F) 2 (fun y ↦ c • f y) x :=
    (contDiff_const_smul c).contMDiff.contMDiffAt.comp x hf
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  have hWx : W x = w := FiberBundle.extend_apply_self E w
  -- The field `y ↦ df_y (W y)` along `f`, and its version for `c • f`.
  have hdW : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ (mfderiv I 𝓘(ℝ, F) f y (W y) : F)) x := by
    simpa only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply] using mdifferentiableAt_mvfderiv_apply hf le_rfl hW
  have heq : (fun y ↦ (mfderiv I 𝓘(ℝ, F) (fun y ↦ c • f y) y (W y) : F)) =ᶠ[𝓝 x]
      fun y ↦ c • (mfderiv I 𝓘(ℝ, F) f y (W y) : F) :=
    Filter.Eventually.of_forall fun y ↦
      congrArg (fun L ↦ (L (W y) : F)) (mfderiv_fun_const_smul_field (g := f) (x := y) c)
  have hdcW : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y ↦ (mfderiv I 𝓘(ℝ, F) (fun y ↦ c • f y) y (W y) : F)) x :=
    (hdW.const_smul c).congr_of_eventuallyEq heq
  -- The fields `y ↦ d(c • f)_y (W y)` and `y ↦ df_y (W y)`, as `F`-valued maps.
  set U₁ : M → F := fun y ↦ mfderiv I 𝓘(ℝ, F) (fun y ↦ c • f y) y (W y)
  set U₂ : M → F := fun y ↦ mfderiv I 𝓘(ℝ, F) f y (W y)
  have hD : mfderiv I 𝓘(ℝ, F) U₁ x = c • mfderiv I 𝓘(ℝ, F) U₂ x := by
    rw [heq.mfderiv_eq]
    exact (hdW.hasMFDerivAt.const_smul c).mfderiv
  rw [← hVx, ← hWx, immersionSecondFundamentalFormAt_apply hcf hV hW,
    immersionSecondFundamentalFormAt_apply hf hV hW,
    immersionSecondFundamentalForm_model_space (hcf.mdifferentiableAt two_ne_zero) hdcW,
    immersionSecondFundamentalForm_model_space (hf.mdifferentiableAt two_ne_zero) hdW]
  -- The rewrites leave the fields as `F`-valued maps whose values are typed in the tangent spaces
  -- of `F` at `c • f y` and `f y`; these are `F` by definition, so `set` does not recognise `U₁`
  -- and `U₂` there, and `change` restates the goal with them.
  change (orthogonalNormalSpace I 𝓘(ℝ, F) (fun y ↦ c • f y) x).starProjection
      (mfderiv I 𝓘(ℝ, F) U₁ x (V x)) =
    c • (orthogonalNormalSpace I 𝓘(ℝ, F) f x).starProjection (mfderiv I 𝓘(ℝ, F) U₂ x (V x))
  rw [hD]
  simp only [orthogonalNormalSpace_const_smul hc]
  exact map_smul _ c _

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
  -- rescaled by `(√(u x))⁻¹` on the copy carrying `u g`.
  set b := stdOrthonormalBasis ℝ (TangentSpace I (WithMetric.toWithMetric g x))
  obtain ⟨e, he⟩ := WithMetric.exists_linearIsometryEquiv_eq_mfderiv_ofWithMetric g
    (fun y v w ↦ (hg y v w).symm) x
  obtain ⟨b', hb'⟩ := WithMetric.exists_orthonormalBasis_rescale (hf := hu) (hf_pos := hu_pos) b
  have hs : (√(u x))⁻¹ * (√(u x))⁻¹ = (u x)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hu_pos x).le]
  -- Each term of the trace: `B^f(s bᵢ, s bᵢ) = s² B^f(bᵢ, bᵢ)` for `s = (√(u x))⁻¹`.
  have hterm (i) : immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F)
      (fun q : WithMetric (g.rescale u hu hu_pos) ↦ f q.ofWithMetric)
        (WithMetric.toWithMetric _ x) (b' i) (b' i) =
      (u x)⁻¹ • immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x
        (b.map e i) (b.map e i) := by
    refine (immersionSecondFundamentalFormAt_comp_ofWithMetric f x _ _).trans ?_
    rw [hb', OrthonormalBasis.map_apply, he]
    simp only [map_smul, smul_apply, smul_smul, hs]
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
