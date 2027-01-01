/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Expansion
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.WarpedProd
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.WarpedProd
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The fibres of a semi-Riemannian warped product

Let `g₁ + f² g₂` be a warped product on `M × N`, of semi-Riemannian manifolds `(M, g₁)` and
`(N, g₂)` with a warping function `f` on `M`. The fibre over `x` is the map `y ↦ (x, y)` from `N`.
The form it induces on `N` is `f(x)² g₂`, and its normal vectors are the horizontal vectors
`(u, 0)`. The fibres are totally umbilic: for the Levi-Civita connection and `n = dim N`, the
expansion in the direction of `(u, 0)` is

`θ(u, 0) = n df_x(u) / f(x)`,

and the trace of the second fundamental form is the horizontal vector `-(n / f(x)) grad f(x)`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `inducedForm_warpedProdTangentSpace_prodMk`: the induced form.
* `mem_orthogonalNormalSpace_warpedProdTangentSpace_prodMk_iff`: the normal vectors.
* `normalExpansion_warpedProdTangentSpace_prodMk`: the expansion.
* `traceSecondFundamentalForm_warpedProdTangentSpace_prodMk`: the trace of the second fundamental
  form.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 7 (warped products).
-/

public section

noncomputable section

open Bundle FiberBundle Module Manifold VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {k : ℕ∞ω}
  (g₁ : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k)
  {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f) (hf₀ : ∀ x, f x ≠ 0) (x : M) (y : N)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The differential of the inclusion of a fibre is `v ↦ (0, v)`. -/
private theorem tangentSpaceProdEquiv_mfderiv_prodMk (v : TangentSpace J y) :
    tangentSpaceProdEquiv (x, y) (mfderiv J (I.prod J) (fun z ↦ (x, z)) y v) =
      ((0 : TangentSpace I x), v) := by
  rw [tangentSpaceProdEquiv_apply, mfderiv_prod_right_apply]

/-- The form induced on the fibre over `x` is `f(x)² g₂`. -/
theorem inducedForm_warpedProdTangentSpace_prodMk :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).inducedForm J (fun z ↦ (x, z)) y =
      f x ^ 2 • (g₂ y).toBilinForm := by
  ext v w
  rw [inducedForm_apply, warpedProdTangentSpace_apply, tangentSpaceProdEquiv_mfderiv_prodMk,
    tangentSpaceProdEquiv_mfderiv_prodMk]
  simp

/-- The form induced on a fibre is nondegenerate. -/
theorem nondegenerate_inducedForm_warpedProdTangentSpace_prodMk :
    ((g₁.warpedProdTangentSpace f hf hf₀ g₂).inducedForm J (fun z ↦ (x, z)) y).Nondegenerate := by
  rw [inducedForm_warpedProdTangentSpace_prodMk]
  exact (TauCeti.BilinForm.nondegenerate_smul_iff
    (IsRegular.of_ne_zero (pow_ne_zero 2 (hf₀ x)))).2 (g₂.nondegenerate y)

variable {x y} in
/-- The normal vectors of a fibre are the horizontal vectors. -/
theorem mem_orthogonalNormalSpace_warpedProdTangentSpace_prodMk_iff
    {n : TangentSpace (I.prod J) (x, y)} :
    n ∈ (g₁.warpedProdTangentSpace f hf hf₀ g₂).orthogonalNormalSpace J (fun z ↦ (x, z)) y ↔
      (tangentSpaceProdEquiv (x, y) n).2 = 0 := by
  have key (v : TangentSpace J y) : g₁.warpedProdTangentSpace f hf hf₀ g₂ (x, y) n
      (mfderiv J (I.prod J) (fun z ↦ (x, z)) y v) =
        f x ^ 2 * g₂ y (tangentSpaceProdEquiv (x, y) n).2 v := by
    rw [warpedProdTangentSpace_apply, tangentSpaceProdEquiv_mfderiv_prodMk, map_zero, zero_add]
  rw [mem_orthogonalNormalSpace_iff]
  refine ⟨fun h ↦ (g₂.nondegenerate y).1 _ fun v ↦ ?_, fun h v ↦ ?_⟩
  · exact (mul_eq_zero.1 ((key v).symm.trans (h v))).resolve_left (pow_ne_zero 2 (hf₀ x))
  · rw [key, h, map_zero, zero_apply, mul_zero]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {cov : CovariantDerivative (I.prod J) (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)}
  (hcov : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov) (hk : k ≠ 0)
include hcov hk

/-- For a vector field `X` on the base, `g(∇_(0, v) (X, 0), (0, w)) = f(x) df_x(X) g₂(v, w)`. -/
private theorem apply_cov_prodVectorField_zero {X : Π z : M, TangentSpace I z}
    (hX : MDiffAt (T% X) x) (v w : TangentSpace J y) :
    g₁.warpedProdTangentSpace f hf hf₀ g₂ (x, y)
        (cov (prodVectorField X 0) (x, y) (mfderiv J (I.prod J) (fun z ↦ (x, z)) y v))
        (mfderiv J (I.prod J) (fun z ↦ (x, z)) y w) =
      f x * mvfderiv I f x (X x) * g₂ y v w := by
  have h0 : MDiffAt (T% (0 : Π z : M, TangentSpace I z)) x := mdifferentiableAt_zeroSection ..
  have h0' : MDiffAt (T% (0 : Π z : N, TangentSpace J z)) y := mdifferentiableAt_zeroSection ..
  have hd (u : TangentSpace J y) := mdifferentiableAt_extend J F (V := TangentSpace J) u
  have hval (u : TangentSpace J y) : mfderiv J (I.prod J) (fun z ↦ (x, z)) y u =
      prodVectorField (0 : Π z : M, TangentSpace I z)
        (extend F u : Π z : N, TangentSpace J z) (x, y) := by
    apply (tangentSpaceProdEquiv (x, y)).injective
    rw [tangentSpaceProdEquiv_mfderiv_prodMk, tangentSpaceProdEquiv_prodVectorField,
      extend_apply_self, Pi.zero_apply]
  have hK := hcov.two_apply_eq_koszul (x := (x, y)) (mdifferentiableAt_prodVectorField h0 (hd v))
    (mdifferentiableAt_prodVectorField hX h0') (mdifferentiableAt_prodVectorField h0 (hd w))
  rw [koszul_warpedProdTangentSpace_prodVectorField hk h0 hX h0 (hd v) h0' (hd w), ← hval, ← hval]
    at hK
  simp only [koszul_apply, extend_apply_self, Pi.zero_apply, map_zero, zero_apply, mvfderiv_const,
    mlieBracket_zero_left, mlieBracket_zero_right, mul_zero, add_zero, zero_add, sub_zero] at hK
  rw [g₂.apply_comm y w v] at hK
  linarith

/-- **The fibres of a warped product are umbilic**: the expansion of the fibre over `x` in the
direction of a horizontal vector `(u, 0)` is `dim N df_x(u) / f(x)`. -/
theorem normalExpansion_warpedProdTangentSpace_prodMk {n : TangentSpace (I.prod J) (x, y)}
    (hn : (tangentSpaceProdEquiv (x, y) n).2 = 0) :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).normalExpansion J cov (fun z ↦ (x, z)) y n =
      mvfderiv I f x (tangentSpaceProdEquiv (x, y) n).1 / f x * finrank ℝ F := by
  set u := (tangentSpaceProdEquiv (x, y) n).1
  have hX := mdifferentiableAt_extend I E (V := TangentSpace I) u
  have hX' : MDiffAt (T% (prodVectorField (extend E u : Π z : M, TangentSpace I z)
      (0 : Π z : N, TangentSpace J z))) (x, y) :=
    mdifferentiableAt_prodVectorField hX (mdifferentiableAt_zeroSection ..)
  have hi : ContMDiff J (I.prod J) 2 (fun z : N ↦ (x, z)) := contMDiff_const.prodMk contMDiff_id
  have hi1 := hi.contMDiffAt.mdifferentiableAt (x := y) two_ne_zero
  have hnval : n = prodVectorField (extend E u : Π z : M, TangentSpace I z)
      (0 : Π z : N, TangentSpace J z) (x, y) := by
    apply (tangentSpaceProdEquiv (x, y)).injective
    rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, Pi.zero_apply, ← hn]
  have h := normalExpansion_eq_mul_finrank (c := mvfderiv I f x u / f x) hcov.isMetricCompatible hk
    (f := fun z : N ↦ (x, z)) (x := y) hi.contMDiffAt
    (g₁.nondegenerate_inducedForm_warpedProdTangentSpace_prodMk g₂ hf hf₀ x y)
    (ν := fun z ↦ prodVectorField (extend E u : Π z : M, TangentSpace I z)
      (0 : Π z : N, TangentSpace J z) (x, z)) (hX'.comp y hi1)
    (.of_forall fun z ↦ (g₁.mem_orthogonalNormalSpace_warpedProdTangentSpace_prodMk_iff g₂ hf
      hf₀).2 (by rw [tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply])) fun v w ↦ by
      rw [cov.alongMap_pullback (fun z : N ↦ (x, z)) hi1 hX', ContinuousLinearMap.comp_apply,
        g₁.apply_cov_prodVectorField_zero g₂ hf hf₀ x y hcov hk hX,
        inducedForm_warpedProdTangentSpace_prodMk, extend_apply_self]
      have := hf₀ x
      simp
      field_simp
  rwa [← hnval] at h

/-- The trace of the second fundamental form of the fibre over `x` is the horizontal vector
`-(dim N / f(x)) grad f(x)`. -/
theorem traceSecondFundamentalForm_warpedProdTangentSpace_prodMk :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).traceSecondFundamentalForm J cov (fun z ↦ (x, z)) y =
      (tangentSpaceProdEquiv (x, y)).symm
        (-(finrank ℝ F / f x) • g₁.gradient f x, (0 : TangentSpace J y)) := by
  set T := (g₁.warpedProdTangentSpace f hf hf₀ g₂).traceSecondFundamentalForm J cov
    (fun z ↦ (x, z)) y with hT
  have hT0 : (tangentSpaceProdEquiv (x, y) T).2 = 0 :=
    (g₁.mem_orthogonalNormalSpace_warpedProdTangentSpace_prodMk_iff g₂ hf hf₀).1
      (traceSecondFundamentalForm_mem ..)
  refine (ContinuousLinearEquiv.eq_symm_apply _).2 (Prod.ext ?_ hT0)
  refine sub_eq_zero.1 ((g₁.nondegenerate x).1 _ fun u ↦ ?_)
  have h := g₁.normalExpansion_warpedProdTangentSpace_prodMk g₂ hf hf₀ x y hcov hk
    (n := (tangentSpaceProdEquiv (x, y)).symm (u, 0)) (by simp)
  rw [normalExpansion_apply, ← hT, warpedProdTangentSpace_apply, hT0,
    ContinuousLinearEquiv.apply_symm_apply] at h
  simp only [map_zero, mul_zero, add_zero] at h
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, map_smul, smul_apply,
    apply_gradient_left, smul_eq_mul]
  linear_combination -h

end TauCeti.Manifold.ContMDiffNondegenerateMetric
