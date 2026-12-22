/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Immersion
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Gauss.Manifold
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# The Gauss equation for the boundary of a regular domain

Let `j : M → N` be a local Riemannian isometry from a smooth Riemannian manifold with boundary
`M`, modelled on `𝓡∂ (n + 1)`, into a smooth Riemannian manifold `N`, and let `ρ : N → ℝ` be such
that `ρ ∘ j` is a boundary defining function of `M` near `q ∈ ∂M`. Write `ι : ∂M → M` for the
inclusion of the boundary, `g = j ∘ ι : ∂M → N` and `II` for the second fundamental form of the
boundary. If `∂M` carries a metric which is the induced metric `h` on a neighbourhood of `q`, with
Levi-Civita connection `∇^{∂M}` and curvature tensor `R^{∂M}`, then for tangent vectors
`X, Y, Z, W` at `q`,

`⟪R^{∂M}(X, Y) Z, W⟫ = ⟪R^N(dg X, dg Y) dg Z, dg W⟫ + II(X, W) II(Y, Z) - II(X, Z) II(Y, W)`

(`TauCeti.IsBoundaryDefiningFunctionOn.inner_curvatureTensor_eq_inner_curvatureTensor_add`),
with Lee's sign convention `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` for both curvature
tensors. Only the values of `R^N` at `j q ∈ j(M)` enter. Its sectional contraction is
`K^{∂M}(X, Y) = K^N(dg X, dg Y) + (II(X, X) II(Y, Y) - II(X, Y)²) / det Gram(X, Y)`
(`TauCeti.IsBoundaryDefiningFunctionOn.sectionalCurvature_eq_sectionalCurvature_add`).

This is the Gauss equation of the immersion `g`
(`TauCeti.inner_curvatureTensor_eq_inner_curvatureTensor_add`), rewritten with the second
fundamental form `B = II • dj(ν_in)` of `g`
(`TauCeti.IsBoundaryDefiningFunctionOn.immersionSecondFundamentalFormAt_comp_subtypeVal`) and
`|dj(ν_in)| = 1`.

When `N = F` is a flat inner product space, the ambient term vanishes and
`K^{∂M}(X, Y) = (II(X, X) II(Y, Y) - II(X, Y)²) / det Gram(X, Y)`
(`TauCeti.IsBoundaryDefiningFunctionOn.sectionalCurvature_eq_of_flat`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

attribute [local instance] isManifold_boundary

section Ambient

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : (𝓡∂ (n + 1)).boundary M ↦
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  {covM : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)}
  [ContMDiffCovariantDerivative covM ∞]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {j : M → N} {ρ : N → ℝ} {U : Set M} {q : (𝓡∂ (n + 1)).boundary M}
  {V : Set ((𝓡∂ (n + 1)).boundary M)}

omit [T2Space M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  [FiniteDimensional ℝ F] [T2Space N] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- If the metric of `∂M` is the induced metric at `y`, then the differential of `j ∘ ι` at `y`
preserves inner products. -/
private theorem inner_mfderiv_comp_subtypeVal (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j)
    (y : (𝓡∂ (n + 1)).boundary M)
    (hh : ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y,
      ⟪u, w⟫_ℝ = boundaryInducedForm y u w)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y) :
    ⟪u, w⟫_ℝ = ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
        (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) y u,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
        (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) y w⟫_ℝ := by
  have hj1 : MDifferentiableAt (𝓡∂ (n + 1)) J j y := hj.mdifferentiableAt y
  have hι : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) y :=
    ((isImmersion_subtypeVal_boundary (n := n) (k := 1) M).contMDiff y).mdifferentiableAt
      one_ne_zero
  rw [mfderiv_comp_apply y hj1 hι, mfderiv_comp_apply y hj1 hι, hj.inner_mfderiv, hh,
    boundaryInducedForm_apply]

/-- **The Gauss equation for the boundary of a regular domain.** Let `j : M → N` be a local
Riemannian isometry, `ρ` be `C²` at `j q` with `ρ ∘ j` a boundary defining function of `M` near
`q ∈ ∂M`, and let the metric of `∂M` be the induced metric `h` on an open set `V ∋ q`. For the
Levi-Civita connections of `∂M` and `N` and tangent vectors `X, Y, Z, W` at `q`,
`⟪R^{∂M}(X, Y) Z, W⟫ = ⟪R^N(dg X, dg Y) dg Z, dg W⟫ + II(X, W) II(Y, Z) - II(X, Z) II(Y, W)`,
where `g = j ∘ ι : ∂M → N` and `II` is the second fundamental form of the boundary. -/
theorem IsBoundaryDefiningFunctionOn.inner_curvatureTensor_eq_inner_curvatureTensor_add
    (h : covM.IsLeviCivitaConnection) (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) (hV : IsOpen V) (hqV : q ∈ V)
    (hh : ∀ y ∈ V, ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y,
      ⟪u, w⟫_ℝ = boundaryInducedForm y u w)
    (u v w z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    ⟪covM.curvatureTensor q u v w, z⟫_ℝ =
      ⟪(leviCivitaConnection J N).curvatureTensor (j q)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
            (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
            (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
            (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q w),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
          (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q z⟫_ℝ +
        boundarySecondFundamentalForm q u z * boundarySecondFundamentalForm q v w -
        boundarySecondFundamentalForm q u w * boundarySecondFundamentalForm q v z := by
  have ht : (leviCivitaConnection J N).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2
      (isLeviCivitaConnection_leviCivitaConnection J (M := N)).torsion
  have hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J 3
      (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) V :=
    hj.contMDiff.comp_subtypeVal_boundary.contMDiffOn.of_le (by norm_num)
  rw [TauCeti.inner_curvatureTensor_eq_inner_curvatureTensor_add h
    (isMetricCompatible_leviCivitaConnection J) ht hV hqV hf
    (fun y hy ↦ inner_mfderiv_comp_subtypeVal hj y (hh y hy))]
  simp only [hρU.immersionSecondFundamentalFormAt_comp_subtypeVal hj hqU hρ,
    real_inner_smul_left, real_inner_smul_right, hj.inner_mfderiv, real_inner_self_eq_norm_sq,
    norm_inwardUnitNormal, one_pow, mul_one, Function.comp_apply]
  ring

/-- **The sectional curvature of the boundary of a regular domain.** In the setting of
`TauCeti.IsBoundaryDefiningFunctionOn.inner_curvatureTensor_eq_inner_curvatureTensor_add`, for
tangent vectors `X, Y` at `q`, the sectional curvature of `∂M` is
`K^{∂M}(X, Y) = K^N(dg X, dg Y) + (II(X, X) II(Y, Y) - II(X, Y)²) / det Gram(X, Y)`. -/
theorem IsBoundaryDefiningFunctionOn.sectionalCurvature_eq_sectionalCurvature_add
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 (EuclideanSpace ℝ (Fin n))
      (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
    (h : covM.IsLeviCivitaConnection) (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) (hV : IsOpen V) (hqV : q ∈ V)
    (hh : ∀ y ∈ V, ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y,
      ⟪u, w⟫_ℝ = boundaryInducedForm y u w)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    covM.sectionalCurvature h.isMetricCompatible q u v =
      (leviCivitaConnection J N).sectionalCurvature (isMetricCompatible_leviCivitaConnection J)
          (j q)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
            (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
            (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q v) +
        (boundarySecondFundamentalForm q u u * boundarySecondFundamentalForm q v v -
          boundarySecondFundamentalForm q u v ^ 2) / (Matrix.gram ℝ ![u, v]).det := by
  have ht : (leviCivitaConnection J N).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2
      (isLeviCivitaConnection_leviCivitaConnection J (M := N)).torsion
  have hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J 3
      (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) V :=
    hj.contMDiff.comp_subtypeVal_boundary.contMDiffOn.of_le (by norm_num)
  rw [TauCeti.sectionalCurvature_eq_sectionalCurvature_add h
    (isMetricCompatible_leviCivitaConnection J) ht hV hqV hf
    (fun y hy ↦ inner_mfderiv_comp_subtypeVal hj y (hh y hy))]
  simp only [hρU.immersionSecondFundamentalFormAt_comp_subtypeVal hj hqU hρ,
    real_inner_smul_left, real_inner_smul_right, hj.inner_mfderiv, real_inner_self_eq_norm_sq,
    norm_smul, hj.norm_mfderiv, norm_inwardUnitNormal, one_pow, mul_one,
    Real.norm_eq_abs, sq_abs, Function.comp_apply]
  ring

end Ambient

/-! ### Flat ambient space -/

section Flat

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : (𝓡∂ (n + 1)).boundary M ↦
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
  {covM : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
    (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)}
  [ContMDiffCovariantDerivative covM ∞]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {j : M → F} {ρ : F → ℝ} {U : Set M} {q : (𝓡∂ (n + 1)).boundary M}
  {V : Set ((𝓡∂ (n + 1)).boundary M)}

/-- **The Gauss equation in a flat ambient space.** Let `j : M → F` be a local Riemannian
isometry into a flat inner product space, `ρ` be `C²` at `j q` with `ρ ∘ j` a boundary defining
function of `M` near `q ∈ ∂M`, and let the metric of `∂M` be the induced metric on an open set
`V ∋ q`. Then the sectional curvature of `∂M` at `q` is
`K(X, Y) = (II(X, X) II(Y, Y) - II(X, Y)²) / det Gram(X, Y)`. -/
theorem IsBoundaryDefiningFunctionOn.sectionalCurvature_eq_of_flat
    (h : covM.IsLeviCivitaConnection) (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) 𝓘(ℝ, F) j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 ρ (j q)) (hV : IsOpen V) (hqV : q ∈ V)
    (hh : ∀ y ∈ V, ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y,
      ⟪u, w⟫_ℝ = boundaryInducedForm y u w)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    covM.sectionalCurvature h.isMetricCompatible q u v =
      (boundarySecondFundamentalForm q u u * boundarySecondFundamentalForm q v v -
        boundarySecondFundamentalForm q u v ^ 2) / (Matrix.gram ℝ ![u, v]).det := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1
      (EuclideanSpace ℝ (Fin n))
      (fun y : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y) :=
    IsContMDiffRiemannianBundle.of_le one_le_two
  rw [hρU.sectionalCurvature_eq_sectionalCurvature_add h hj hqU hρ hV hqV hh u v,
    sectionalCurvature_apply, curvatureTensor_leviCivitaConnection_model_space]
  simp

end Flat

end TauCeti
