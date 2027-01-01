/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Sectional
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Hypersurface
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Flat
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Flat
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Flat
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Hyperquadrics have constant curvature

Let `F` be a finite-dimensional vector space with a nondegenerate symmetric bilinear form `b` of any
signature, taken as a constant metric on `F`, and let `f : M → F` be an immersion of codimension
one in `F` with values in the hyperquadric `{p | b (p, p) = c}`, where `c ≠ 0`. The position vector
`f` is then a normal field with `b (f, f) = c`. Its covariant derivative along `f` is `df`, so the
scalar second fundamental form is the induced form, `k = f^* b`, and the Gauss equation gives

`R^M(u, v) w = c⁻¹ (gM (v, w) u - gM (u, w) v)`,

that is, `M` has constant curvature `c⁻¹`. For instance the sphere of radius `r`, with `c = r²`, has
curvature `1 / r²`. For the unit hyperquadrics `c = ε = ± 1` the curvature is the sign `ε` of the
unit normal; the three classical cases in dimension two are

* the unit sphere in Euclidean `ℝ³`, with `ε = 1` and curvature `1`;
* the hyperboloid `{b = -1}` in Minkowski space `ℝ^{1,2}`, a spacelike surface with `ε = -1` and
  curvature `-1`;
* the de Sitter surface `{b = 1}` in `ℝ^{1,2}`, a timelike surface with `ε = 1` and curvature `1`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `scalarSecondFundamentalForm_self_of_eq_fderiv`: with the position vector as normal field and the
  flat connection, `k` is the induced form.
* `scalarSecondFundamentalForm_const_of_eq_fderiv`: for a constant field and the flat connection,
  `k` vanishes.
* `mem_orthogonalNormalSpace_of_eventually_apply_self_eq`: the position vector is normal to a
  hyperquadric.
* `isInvertible_inducedFormL_of_eventually_apply_self_eq`: hyperquadrics with `c ≠ 0` are
  nondegenerate hypersurfaces.
* `IsLeviCivitaConnection.curvatureTensor_eq_of_eventually_apply_self_eq`: hyperquadrics have
  constant curvature; `IsLeviCivitaConnection.hasSectionalCurvatureAt_of_eventually_apply_self_eq`
  states it for the sectional curvature.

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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k l : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F) k}
  {b : F →L[ℝ] F →L[ℝ] ℝ} {f : M → F} {x : M}

/-- The scalar second fundamental form of a map into a normed space with respect to the position
vector, for the flat connection, is the induced form. -/
theorem scalarSecondFundamentalForm_self_of_eq_fderiv [FiniteDimensional ℝ F]
    {cov : CovariantDerivative 𝓘(ℝ, F) F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)}
    (hcov : ∀ (V : Π p : F, TangentSpace 𝓘(ℝ, F) p) (p : F) (v : TangentSpace 𝓘(ℝ, F) p),
      DifferentiableAt ℝ V p → cov V p v = fderiv ℝ V p v) (x : M) :
    g.scalarSecondFundamentalForm I cov f
      (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)).symm (f y)) x =
      g.inducedFormL I f x := by
  ext v w
  rw [scalarSecondFundamentalForm_apply, cov.alongMap_self_of_eq_fderiv hcov, inducedFormL_apply]

/-- The scalar second fundamental form of a map into a normed space with respect to a constant field
vanishes, for the flat connection. -/
theorem scalarSecondFundamentalForm_const_of_eq_fderiv [FiniteDimensional ℝ F]
    {cov : CovariantDerivative 𝓘(ℝ, F) F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)}
    (hcov : ∀ (V : Π p : F, TangentSpace 𝓘(ℝ, F) p) (p : F) (v : TangentSpace 𝓘(ℝ, F) p),
      DifferentiableAt ℝ V p → cov V p v = fderiv ℝ V p v) (f : M → F) (a : F) (x : M) :
    g.scalarSecondFundamentalForm I cov f
      (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)).symm a) x = 0 := by
  ext v w
  rw [scalarSecondFundamentalForm_apply, cov.alongMap_const_of_eq_fderiv hcov]
  simp only [zero_apply, map_zero]

/-- **The position vector is normal to hyperquadrics.** If `g` has the value `b` at `f x` and
`b (f, f)` is constant near `x`, then the position vector `f x` is orthogonal to the range of
`df_x`. -/
theorem mem_orthogonalNormalSpace_of_eventually_apply_self_eq
    (hb : ∀ v w : TangentSpace 𝓘(ℝ, F) (f x), g (f x) v w = b v w) {c : ℝ}
    (hfc : ∀ᶠ y in 𝓝 x, b (f y) (f y) = c) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (f x) ∈ g.orthogonalNormalSpace I f x := by
  rw [mem_orthogonalNormalSpace_iff]
  intro v
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, F) f x
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf, zero_apply, map_zero]
  have hq : HasFDerivAt (fun p : F ↦ b p p) (b (f x) + b.flip (f x)) (f x) := by
    refine (b.hasFDerivAt_of_bilinear (hasFDerivAt_id (f x)) (hasFDerivAt_id (f x))).congr_fderiv ?_
    ext w
    simp
  have h0 : (fun p : F ↦ b p p) ∘ f =ᶠ[𝓝 x] fun _ ↦ c := hfc
  have h1 := mvfderiv_comp_apply_of_differentiableAt hq.differentiableAt hf v
  rw [h0.mvfderiv_eq, mvfderiv_const, hq.fderiv] at h1
  have h2 := g.apply_comm (f x) (mfderiv I 𝓘(ℝ, F) f x v)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (f x))
  rw [hb, hb] at h2
  rw [hb]
  -- The identification `NormedSpace.fromTangentSpace` is the identity of `F`.
  change b (f x) (mvfderiv I f x v) = 0
  change b (mvfderiv I f x v) (f x) = b (f x) (mvfderiv I f x v) at h2
  simp only [zero_apply, add_apply, ContinuousLinearMap.flip_apply] at h1
  linarith

/-- **Hyperquadrics are nondegenerate hypersurfaces.** Let `f : M → F` have codimension one and
injective differential at `x`, and take values near `x` in the hyperquadric `{p | b (p, p) = c}`
with `c ≠ 0`. If `g` has the value `b` at `f x`, the form induced at `x` is strong. -/
theorem isInvertible_inducedFormL_of_eventually_apply_self_eq [FiniteDimensional ℝ F]
    (hb : ∀ v w : TangentSpace 𝓘(ℝ, F) (f x), g (f x) v w = b v w)
    (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) {c : ℝ} (hc : c ≠ 0)
    (hfc : ∀ᶠ y in 𝓝 x, b (f y) (f y) = c) : (g.inducedFormL I f x).IsInvertible :=
  isInvertible_inducedFormL_of_normal hdim hinj
    (mem_orthogonalNormalSpace_of_eventually_apply_self_eq hb hfc)
    ((hb _ _).trans_ne (hfc.self_of_nhds.trans_ne hc))

section Curvature

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative covM ∞]

/-- **Hyperquadrics have constant curvature.** Let `g` be a constant nondegenerate metric on the
vector space `F`, with value `b`, and let `f : M → F` be `C³` at `x`, of codimension one, with
values near `x` in the hyperquadric `{p | b (p, p) = c}`, `c ≠ 0`. If `gM` is a nondegenerate
metric on `M` induced by `f` near `x`, and `∇^M` a smooth Levi-Civita connection of `gM`, then its
curvature at `x` is `R^M(u, v) w = c⁻¹ (gM (v, w) u - gM (u, w) v)`. -/
theorem IsLeviCivitaConnection.curvatureTensor_eq_of_eventually_apply_self_eq
    (hM : gM.IsLeviCivitaConnection covM)
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hdim : finrank ℝ E + 1 = finrank ℝ F) (hf : ContMDiffAt I 𝓘(ℝ, F) 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y) {c : ℝ} (hc : c ≠ 0)
    (hfc : ∀ᶠ y in 𝓝 x, b (f y) (f y) = c) (u v w : TangentSpace I x) :
    covM.curvatureTensor x u v w = c⁻¹ • (gM x v w • u - gM x u w • v) := by
  -- The constant metric `b` as a smooth metric, with its flat Levi-Civita connection.
  let g' : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F) ∞ := .const b
    ⟨fun v w ↦ (hb 0 v w).symm.trans ((g.apply_comm 0 v w).trans (hb 0 w v))⟩
    ⟨fun v hv ↦ (g.nondegenerate 0).1 v fun w ↦ (hb 0 v w).trans (hv w),
      fun v hv ↦ (g.nondegenerate 0).2 v fun w ↦ (hb 0 w v).trans (hv w)⟩
  have hb' (p : F) (v w : TangentSpace 𝓘(ℝ, F) p) : g' p v w = b v w := const_apply ..
  have hgM' : ∀ᶠ y in 𝓝 x, gM y = g'.inducedFormL I f y := hgM.mono fun y hy ↦ by
    ext v w
    rw [hy, inducedFormL_apply, inducedFormL_apply, hb, hb']
  have hcov := g'.isLeviCivitaConnection_leviCivitaConnection
  have hflat (V : Π p : F, TangentSpace 𝓘(ℝ, F) p) (p : F) (v : TangentSpace 𝓘(ℝ, F) p)
      (hV : DifferentiableAt ℝ V p) : g'.leviCivitaConnection V p v = fderiv ℝ V p v :=
    hcov.isMetricCompatible.eq_fderiv_of_forall_apply_eq hcov.isTorsionFree hb' hV v
  have := contMDiffCovariantDerivative_of_eq_fderiv hflat ∞
  -- The position vector is a normal field with square `c`.
  have hν : MDifferentiableAt I 𝓘(ℝ, F).tangent (fun y ↦ TotalSpace.mk' F (f y)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)).symm (f y))) x := by
    have hP : MDiffAt (T% (fun p : F ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm p)) (f x) :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 differentiableAt_id
    exact hP.comp x (hf.mdifferentiableAt (by norm_num))
  have hνn : ∀ᶠ y in 𝓝 x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)).symm (f y) ∈
      g'.orthogonalNormalSpace I f y := (eventually_eventually_nhds.2 hfc).mono fun y hy ↦
    mem_orthogonalNormalSpace_of_eventually_apply_self_eq (hb' (f y)) hy
  refine sub_eq_zero.1 ((gM.nondegenerate x).1 _ fun z ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply,
    hM.apply_curvatureTensor_eq_add_inv_mul_scalarSecondFundamentalForm hdim hcov (by simp) hf hgM'
      hν hνn hc ((hb' _ _ _).trans hfc.self_of_nhds),
    curvatureTensor_eq_zero_of_eq_fderiv hflat, scalarSecondFundamentalForm_self_of_eq_fderiv hflat,
    ← hgM'.self_of_nhds]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, LinearMap.zero_apply, map_zero,
    zero_apply]
  ring

/-- **Hyperquadrics have constant sectional curvature** `c⁻¹`: under the assumptions of
`IsLeviCivitaConnection.curvatureTensor_eq_of_eventually_apply_self_eq`, every nondegenerate plane
at `x` has sectional curvature `c⁻¹`. -/
theorem IsLeviCivitaConnection.hasSectionalCurvatureAt_of_eventually_apply_self_eq
    (hM : gM.IsLeviCivitaConnection covM)
    (hb : ∀ (p : F) (v w : TangentSpace 𝓘(ℝ, F) p), g p v w = b v w)
    (hdim : finrank ℝ E + 1 = finrank ℝ F) (hf : ContMDiffAt I 𝓘(ℝ, F) 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y) {c : ℝ} (hc : c ≠ 0)
    (hfc : ∀ᶠ y in 𝓝 x, b (f y) (f y) = c) : gM.HasSectionalCurvatureAt covM x c⁻¹ :=
  hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_apply_sub
    (hM.curvatureTensor_eq_of_eventually_apply_self_eq hb hdim hf hgM hc hfc)

end Curvature

end TauCeti.Manifold.ContMDiffNondegenerateMetric
