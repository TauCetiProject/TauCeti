/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SourceIsometry
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Immersions into a Euclidean space under a homothety

Let `f : M → F` be a map into a finite-dimensional inner product space `F` with its flat
Levi-Civita connection, and let `c ≠ 0`. The map `c • f` has the same normal spaces as `f`
(`TauCeti.orthogonalNormalSpace_const_smul`), and its second fundamental form is `c` times that of
`f` (`TauCeti.immersionSecondFundamentalFormAt_const_smul`): the derivative of `df` scales by `c`.

For the same metric on `M`, the mean curvature vector of `c • f` is `c H`
(`TauCeti.immersionMeanCurvatureVector_const_smul`). Rescaling the metric `g` of `M` by a constant
`a > 0` multiplies the mean curvature vector by `a⁻¹`
(`TauCeti.immersionMeanCurvatureVector_rescale_const`): an orthonormal basis for `a g` is `(√a)⁻¹`
times one for `g`. The metric that `c • f` induces from a metric `g` induced by `f` is `c² g`, so
on the copy `TauCeti.WithMetric` of `M` carrying `c² g` the map `c • f` has mean curvature vector
`c⁻¹ H` (`TauCeti.immersionMeanCurvatureVector_const_smul_rescale`).

## Main results

* `TauCeti.orthogonalNormalSpace_const_smul`: `ν_{c • f} = ν_f`.
* `TauCeti.immersionSecondFundamentalFormAt_const_smul`: `B^{c • f} = c B^f`.
* `TauCeti.immersionMeanCurvatureVector_const_smul`: `H^{c • f} = c H^f` for the same metric.
* `TauCeti.immersionMeanCurvatureVector_rescale_const`: `H = a⁻¹ H^g` for the metric `a g`.
* `TauCeti.immersionMeanCurvatureVector_const_smul_rescale`: `H^{c • f} = c⁻¹ H^f` for the
  induced metrics `c² g` and `g`.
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
theorem orthogonalNormalSpace_const_smul {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) {c : ℝ} (hc : c ≠ 0) :
    orthogonalNormalSpace I 𝓘(ℝ, F) (fun y ↦ c • f y) x = orthogonalNormalSpace I 𝓘(ℝ, F) f x := by
  have hd : mfderiv I 𝓘(ℝ, F) (fun y ↦ c • f y) x = c • mfderiv I 𝓘(ℝ, F) f x :=
    (hf.hasMFDerivAt.const_smul c).mfderiv
  rw [orthogonalNormalSpace_def, orthogonalNormalSpace_def, hd,
    ContinuousLinearMap.toLinearMap_smul]
  exact congrArg Submodule.orthogonal (LinearMap.range_smul _ _ hc)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 2 M]

/-- **The second fundamental form under a homothety**: for `c ≠ 0` and `f` of class `C²` at `x`,
`B^{c • f}_x(v, w) = c B^f_x(v, w)`. -/
theorem immersionSecondFundamentalFormAt_const_smul {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) {c : ℝ} (hc : c ≠ 0) (v w : TangentSpace I x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) (fun y ↦ c • f y) x v
        w =
      c • immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x v w := by
  have hcf : ContMDiffAt I 𝓘(ℝ, F) 2 (fun y ↦ c • f y) x :=
    (contMDiffAt_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hf
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  have hWx : W x = w := FiberBundle.extend_apply_self E w
  -- The field `y ↦ df_y (W y)` along `f`, and its version for `c • f`.
  have hdW : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ (mfderiv I 𝓘(ℝ, F) f y (W y) : F)) x := by
    simpa only [mvfderiv_apply_eq_mfderiv_apply] using
      mdifferentiableAt_mvfderiv_apply hf le_rfl hW
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hf
  have heq : (fun y ↦ (mfderiv I 𝓘(ℝ, F) (fun y ↦ c • f y) y (W y) : F)) =ᶠ[𝓝 x]
      fun y ↦ c • (mfderiv I 𝓘(ℝ, F) f y (W y) : F) := by
    filter_upwards [hfn] with y hy
    exact congrArg (fun L ↦ (L (W y) : F))
      ((hy.mdifferentiableAt two_ne_zero).hasMFDerivAt.const_smul c).mfderiv
  have hdcW : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y ↦ (mfderiv I 𝓘(ℝ, F) (fun y ↦ c • f y) y (W y) : F)) x :=
    (hdW.const_smul c).congr_of_eventuallyEq heq
  -- The fields `y ↦ d(c • f)_y (W y)` and `y ↦ df_y (W y)`, as `F`-valued maps.
  set U₁ : M → F := fun y ↦ mfderiv I 𝓘(ℝ, F) (fun y ↦ c • f y) y (W y)
  set U₂ : M → F := fun y ↦ mfderiv I 𝓘(ℝ, F) f y (W y)
  have hD : mfderiv I 𝓘(ℝ, F) U₁ x = c • mfderiv I 𝓘(ℝ, F) U₂ x := by
    rw [heq.mfderiv_eq]
    exact (hdW.hasMFDerivAt.const_smul c).mfderiv
  have hN := orthogonalNormalSpace_const_smul (hf.mdifferentiableAt two_ne_zero) hc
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
  simp only [hD, hN]
  exact map_smul _ c _

/-! ### The mean curvature vector for the induced metric -/

section MeanCurvature

variable [RiemannianBundle (fun y : M ↦ TangentSpace I y)]

/-- **The mean curvature vector under a homothety of the target**: for `c ≠ 0` and `f` of class
`C²` at `x`, `H^{c • f}_x = c H^f_x` for the same metric on `M`. -/
theorem immersionMeanCurvatureVector_const_smul {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) {c : ℝ} (hc : c ≠ 0) :
    immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) (fun y ↦ c • f y) x =
      c • immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [immersionMeanCurvatureVector_eq_sum b, immersionMeanCurvatureVector_eq_sum b]
  simp only [immersionSecondFundamentalFormAt_const_smul hf hc]
  -- The two sides lie in the tangent spaces of `F` at `c • f x` and `f x`, which are `F` by
  -- definition but carry different instance terms, so the last steps are applied by `exact`.
  exact (congrArg (_ • ·) Finset.smul_sum.symm).trans (smul_comm _ _ _)

variable {k : ℕ∞ω} {g : ContMDiffRiemannianMetric I k E (fun y : M ↦ TangentSpace I y)}

/-- **The mean curvature vector under a constant rescaling of the metric.** Let `g` be the metric
of `M` and `a > 0`. On the copy of `M` carrying `a g`, the map `f` has mean curvature vector
`a⁻¹ H`, where `H` is the mean curvature vector of `f` for `g`: an orthonormal basis for `a g` is
`(√a)⁻¹` times one for `g`. -/
theorem immersionMeanCurvatureVector_rescale_const
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = ⟪v, w⟫_ℝ) {a : ℝ} (ha : 0 < a)
    {f : M → F} (p : WithMetric (g.rescale (fun _ ↦ a) contMDiff_const fun _ ↦ ha))
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p.ofWithMetric) :
    immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
        (fun q : WithMetric (g.rescale (fun _ ↦ a) contMDiff_const fun _ ↦ ha) ↦
          f q.ofWithMetric) p =
      a⁻¹ • immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f
        p.ofWithMetric := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I p.ofWithMetric)
  set s := (√a)⁻¹
  have hs : s * s = a⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt ha.le]
  -- The vectors `(√a)⁻¹ bᵢ`, read in the tangent space of the copy carrying `a g`.
  let e : Fin (finrank ℝ (TangentSpace I p.ofWithMetric)) → TangentSpace I p := fun i ↦ s • b i
  have hon : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply, Bundle.ContMDiffRiemannianMetric.rescale_inner]
    simp only [map_smul, smul_apply, smul_eq_mul, hg, ← orthonormal_iff_ite.1 b.orthonormal i j]
    rw [← mul_assoc s, hs, mul_inv_cancel_left₀ ha.ne']
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range e) :=
    (Basis.units_smul_span_eq_top (w := fun _ ↦ Units.mk0 s (inv_ne_zero (Real.sqrt_pos.2 ha).ne'))
      b.toBasis.span_eq).ge
  let b' := OrthonormalBasis.mk hon hsp
  -- Each term of the trace: `B^{f}(s bᵢ, s bᵢ) = s² B^f(bᵢ, bᵢ)` read through `ofWithMetric`.
  have hterm (i) : immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F)
      (fun q : WithMetric (g.rescale (fun _ ↦ a) contMDiff_const fun _ ↦ ha) ↦
        f q.ofWithMetric) p (e i) (e i) =
      a⁻¹ • immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f p.ofWithMetric
        (b i) (b i) := by
    have h := immersionSecondFundamentalFormAt_comp (cov := leviCivitaConnection 𝓘(ℝ, F) F)
      (f := f) (ψ := WithMetric.ofWithMetric) (x' := p) hf
      WithMetric.contMDiff_ofWithMetric.contMDiffAt
      (Filter.Eventually.of_forall fun y ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
      (e i) (e i)
    have h2 : mfderiv I I WithMetric.ofWithMetric p (e i) =
        (s • b i : TangentSpace I p.ofWithMetric) :=
      WithMetric.mfderiv_ofWithMetric_apply p (e i)
    refine h.trans ?_
    rw [h2]
    simp only [map_smul, smul_apply, smul_smul, hs]
  rw [immersionMeanCurvatureVector_eq_sum b', immersionMeanCurvatureVector_eq_sum b]
  simp only [b', OrthonormalBasis.coe_mk, hterm, ← Finset.smul_sum, smul_comm a⁻¹]

/-- **The mean curvature vector under a homothety.** Let `g` be the metric of `M` and `c ≠ 0`. On
the copy of `M` carrying `c² g`, the metric induced by `c • f` when `f` induces `g`, the map
`c • f` has mean curvature vector `c⁻¹ H`, where `H` is the mean curvature vector of `f`. -/
theorem immersionMeanCurvatureVector_const_smul_rescale
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = ⟪v, w⟫_ℝ) {c : ℝ} (hc : c ≠ 0)
    {f : M → F} (p : WithMetric (g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ by positivity))
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p.ofWithMetric) :
    immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F)
        (fun q : WithMetric (g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ by positivity) ↦
          c • f q.ofWithMetric) p =
      c⁻¹ • immersionMeanCurvatureVector (I := I) (leviCivitaConnection 𝓘(ℝ, F) F) f
        p.ofWithMetric := by
  have hcf : ContMDiffAt I 𝓘(ℝ, F) 2 (fun y ↦ c • f y) p.ofWithMetric :=
    (contMDiffAt_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hf
  have hc' : (c ^ 2)⁻¹ * c = c⁻¹ := by field_simp
  rw [immersionMeanCurvatureVector_rescale_const hg _ p hcf,
    immersionMeanCurvatureVector_const_smul hf hc]
  -- `H^{c • f}` and `c H^f` lie in the tangent spaces of `F` at `c • f x` and `f x`, which are
  -- both `F`, so `smul_smul` is applied by `exact` rather than by `rw`.
  exact (smul_smul _ _ _).trans (congrArg (· • _) hc')

end MeanCurvature

end TauCeti
