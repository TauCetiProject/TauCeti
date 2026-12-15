/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Orientation
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Vertical
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.EulerClass
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus
public import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Orientation.Transverse

/-!
# The Euler class of the vertical bundle of a mapping torus

Let `φ` be a diffeomorphism of a smooth manifold `M` preserving an orientation `o` of `M`, and let
`Y_φ` be its smooth mapping torus, with projection `p : Y_φ → ℝ / ℤ` and suspension vector field
`T = ∂_t`. The vertical tangent spaces `V = ker dp` form a vector bundle over `Y_φ`, the tangent
bundle of the fibres of `p` (`TauCeti.SmoothMappingTorus.isContMDiffDistribution_ker_mfderiv_proj`).
This file orients it and computes its Euler number on a fibre.

**The orientation.** The mapping torus is oriented by `dt` followed by `o`
(`TauCeti.SmoothMappingTorus.orientation`), and `T` is transverse to `V`. So `V` is oriented by
declaring a basis `v₁, …, vₘ` of `V_y` positive exactly when `T y, v₁, …, vₘ` is a positive basis
of `T_y Y_φ` (`TauCeti.SmoothMappingTorus.verticalOrientation`). The differential of each fibre
inclusion `ι_t : x ↦ [t, x]` carries `o` to this orientation
(`TauCeti.SmoothMappingTorus.verticalOrientation_mk`), because the quotient map
`(t, x) ↦ [t, x]` carries the product orientation of `ℝ × M` to that of `Y_φ`, and sends `∂_t` to
`T` and the tangent spaces of `{t} × M` onto `V`.

**The Euler class.** Consequently the pull-back of the vertical bundle along `ι_t` is the tangent
bundle of `M` with its orientation `o`, and the Euler class of `V` pulls back to the Euler class of
`TM` (`TauCeti.SmoothMappingTorus.singularCohomologyMap_mk_eulerClass_verticalOrientation`). For
`M` compact, boundaryless and of positive dimension, evaluating on the fundamental class of `M` and
using `e(TM)[M] = χ(M)` gives

`⟨e(V), (ι_t)_*[M]⟩ = χ(M)`

(`TauCeti.SmoothMappingTorus.evalFundamentalClass_mk_eulerClass_verticalOrientation`).

For a closed oriented surface `F` of genus `g` this is `⟨e(V), [F]⟩ = 2 - 2g`. For an almost
complex structure on the symplectic suspension `(ℝ / ℤ) × Y_φ` preserving `V` and sending `∂_s` to
`T`, the anticanonical line is `V` with its complex orientation, so the canonical class is `-e(V)`
pulled back from `Y_φ`, which pairs to `2g - 2` with the fibre class. When `b₁(Y_φ) = 1`, so that
`H²(Y_φ)` is `ℤ` modulo torsion, detected on the fibre class, this evaluation determines `e(V)`,
and hence the canonical class, modulo torsion. That identification of the canonical class is not
made here.

## Main definitions

* `TauCeti.SmoothMappingTorus.verticalOrientation φ o hφ`: the orientation of the vertical bundle
  of `Y_φ` induced by `o` and the suspension vector field.

## Main results

* `TauCeti.SmoothMappingTorus.verticalOrientation_apply`: on each vertical tangent space it is the
  orientation induced by the orientation of `Y_φ` and the transverse vector `T`.
* `TauCeti.SmoothMappingTorus.verticalOrientation_mk`: the differential of every fibre
  inclusion carries `o` to the vertical orientation.
* `TauCeti.SmoothMappingTorus.singularCohomologyMap_mk_eulerClass_verticalOrientation`: the Euler
  class of the vertical bundle restricts to the Euler class of `TM` on every fibre.
* `TauCeti.SmoothMappingTorus.evalFundamentalClass_mk_eulerClass_verticalOrientation`: the Euler
  number of the vertical bundle on a fibre is the Euler characteristic of `M`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Proposition
  15.21 (the orientation of a hypersurface induced by a transverse vector field).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (naturality of the Euler class) and Corollary 11.12.
-/

public section

noncomputable section

open Bundle Function Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

open Manifold.Orientation

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {m : ℕ} {o : Manifold.Orientation I M (Fin m)}

omit [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] in
private theorem finrank_fin_fun_eq (o : Manifold.Orientation I M (Fin m)) :
    finrank ℝ (Fin (finrank ℝ E) → ℝ) = m := by
  rw [finrank_fin_fun, ← o.card_eq, Fintype.card_fin]

variable (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
include hφ

/-- **The orientation of the vertical bundle of a mapping torus.** For a diffeomorphism `φ`
preserving an orientation `o` of `M`, the vertical bundle `V = ker dp` of the mapping torus `Y_φ` is
oriented by declaring a basis `v₁, …, vₘ` of `V_y` positive exactly when `T y, v₁, …, vₘ` is a
positive basis of `T_y Y_φ`, for the orientation of `Y_φ` by `dt` followed by `o` and the
suspension vector field `T`. On each fibre it is the orientation `o`
(`TauCeti.SmoothMappingTorus.verticalOrientation_mk`). -/
def verticalOrientation :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    VectorBundleOrientation (Fin (finrank ℝ E) → ℝ)
      (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker) (Fin m) :=
  letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  VectorBundleOrientation.transverse ((finrank_prod_eq o).trans (Nat.add_comm 1 m))
    (finrank_fin_fun_eq o)
    (isEmbedding_totalSpace_subbundle (ℝ × E) (Fin (finrank ℝ E) → ℝ)
      fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker).continuous
    (((orientation φ o hφ).reindex (finCongr (Nat.add_comm 1 m))).toVectorBundleOrientation)
    (contMDiff_timeVectorField φ (n := ∞)).continuous
    (timeVectorField_notMem_ker_mfderiv_proj φ)

/-- On each vertical tangent space, the vertical orientation is the orientation induced by the
orientation of the mapping torus and the transverse vector `T y`: a basis `v₁, …, vₘ` of `V_y` is
positive exactly when `T y, v₁, …, vₘ` is a positive basis of `T_y Y_φ`. -/
theorem verticalOrientation_apply (y : SmoothMappingTorus φ)
    (hy : finrank ℝ (TangentSpace (𝓘(ℝ).prod I) y) = m + 1)
    (hV : finrank ℝ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker = m) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    verticalOrientation hφ y =
      (((orientation φ o hφ).reindex (finCongr (Nat.add_comm 1 m))).orientationAt y).transverse
        hy hV (timeVectorField_notMem_ker_mfderiv_proj φ y) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  rw [verticalOrientation, VectorBundleOrientation.transverse_apply _ _ _ _ _ _ y hy hV,
    toVectorBundleOrientation_apply]

/-- **The fibre inclusions carry `o` to the vertical orientation.** The differential of the
inclusion `x ↦ [t, x]` of `M` as a fibre of the mapping torus, a linear isomorphism of `T_x M`
onto the vertical tangent space at `[t, x]`, carries the orientation `o` of `M` to the vertical
orientation. -/
theorem verticalOrientation_mk (t : ℝ) (x : M) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    verticalOrientation hφ (mk φ t x) =
      Orientation.map (Fin m) (mfderivMkEquiv φ t x) (o.orientationAt x) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  have hm : finrank ℝ (TangentSpace I x) = m := o.card_eq.symm.trans (Fintype.card_fin m)
  have hy : finrank ℝ (TangentSpace (𝓘(ℝ).prod I) (mk φ t x)) = m + 1 :=
    (finrank_prod_eq o).trans (Nat.add_comm 1 m)
  have hV : finrank ℝ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)).ker = m := by
    rw [← (mfderivMkEquiv φ t x).finrank_eq, hm]
  -- The differential `L` of `(t, x) ↦ [t, x]` carries the product orientation of `ℝ × M` to the
  -- orientation of `Y_φ`.
  obtain ⟨L, hL, hLo⟩ : ∃ L : (ℝ × TangentSpace I x) ≃ₗ[ℝ] TangentSpace (𝓘(ℝ).prod I) (mk φ t x),
      (∀ w, L w = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x) w) ∧
      Orientation.map (Fin (1 + m)) L
          (Orientation.prod (Module.Basis.singleton (Fin 1) ℝ).orientation (o.orientationAt x)
            (finrank_self ℝ) hm) =
        (orientation φ o hφ).orientationAt (mk φ t x) := by
    obtain ⟨L, hL, hLo⟩ := (isOrientationPreservingAt_iff _ _ _ _).1
      (isOrientationPreservingAt_uncurry_mk φ o hφ (t, x))
    -- The tangent space of `ℝ × M` at `(t, x)` is `ℝ × T_x M`.
    let L' : (ℝ × TangentSpace I x) ≃ₗ[ℝ] TangentSpace (𝓘(ℝ).prod I) (mk φ t x) := L.toLinearEquiv
    refine ⟨L', fun w ↦ DFunLike.congr_fun hL w, ?_⟩
    rw [orientationAt_prod, orientationAt_real] at hLo
    exact hLo
  -- It sends `(1, 0)` to `T` and `(0, v)` to the vertical vector `dι_t v`.
  have hT : timeVectorField φ (mk φ t x) = L (1, 0) := by
    rw [timeVectorField_mk, Manifold.tangentSpaceProdEquiv_symm_apply, hL]
    -- The two sides differ only in reading `(1, 0)` in `T_t ℝ × T_x M` or in `ℝ × T_x M`.
    rfl
  have hv : L (1, 0) ∉ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)).ker :=
    hT ▸ timeVectorField_notMem_ker_mfderiv_proj φ _
  rw [verticalOrientation_apply hφ _ hy hV, orientationAt_reindex, ← hLo,
    Orientation.transverse_congr _ hy hV hv _ (by rw [hT, sub_self]; exact zero_mem _)]
  refine Orientation.transverse_reindex_map_prod_singleton L _ (fun u ↦ ?_) _ hm hy hV hv
  rw [coe_mfderivMkEquiv_apply, mfderiv_mk_apply φ (by simp),
    Manifold.tangentSpaceProdEquiv_symm_apply, hL]
  -- The two sides differ only in reading `(0, u)` in `T_t ℝ × T_x M` or in `ℝ × T_x M`.
  rfl

end Orientation

section EulerClass

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M] {φ : M ≃ₘ⟮I, I⟯ M}
  {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
  (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hE : finrank ℝ E = n + 1)

include hφ

/-- **The Euler class of the vertical bundle restricts to that of `TM`.** For a diffeomorphism `φ`
preserving an orientation `o` of a manifold `M` of dimension `n + 1`, the Euler class of the
vertical bundle of the mapping torus, with its vertical orientation, pulls back along each fibre
inclusion `x ↦ [t, x]` to the Euler class of the tangent bundle of `M` oriented by `o`. -/
theorem singularCohomologyMap_mk_eulerClass_verticalOrientation (t : ℝ) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨mk φ t, (contMDiff_mk φ t).continuous⟩) (n + 1)
        ((verticalOrientation hφ).eulerClass (by rw [finrank_fin_fun, hE])) =
      o.toVectorBundleOrientation.eulerClass hE := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  -- The differentials of the fibre inclusion form a continuous bundle map `TM → V` over it.
  have hcont := (contMDiff_totalSpace_mfderivMkEquiv φ).continuous.comp
    ((continuous_const (y := t)).prodMk continuous_id)
  refine ((verticalOrientation hφ).eulerClass_eq_singularCohomologyMap_of_fiberwise _
    o.toVectorBundleOrientation hE (φ := fun x ↦ (mfderivMkEquiv φ t x).toContinuousLinearEquiv)
    hcont fun x ↦ ?_).symm
  rw [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, toVectorBundleOrientation_apply]
  exact (verticalOrientation_mk hφ t x).symm

end EulerClass

section EulerChar

variable {X M : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace M] [ChartedSpace X M] [T2Space M] [LocallyCompactSpace M]
  [IsManifold 𝓘(ℝ, X) ∞ M] {φ : M ≃ₘ⟮𝓘(ℝ, X), 𝓘(ℝ, X)⟯ M} {n : ℕ}
  {o : Manifold.Orientation 𝓘(ℝ, X) M (Fin (n + 1))}
  (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hX : finrank ℝ X = n + 1)

include hφ

/-- **The Euler number of the vertical bundle on a fibre.** For a diffeomorphism `φ` preserving an
orientation `o` of a compact boundaryless manifold `M` of dimension `n + 1`, the Euler class of the
vertical bundle of the mapping torus, with its vertical orientation, evaluates on the image
`(ι_t)_*[M]` of the fundamental class of `M` under a fibre inclusion `ι_t : x ↦ [t, x]` to the
Euler characteristic of `M`. For a closed oriented surface of genus `g` this is `2 - 2g`. -/
theorem evalFundamentalClass_mk_eulerClass_verticalOrientation [CompactSpace M] (t : ℝ) :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) M
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ((o.toHomologicalOrientation hX).evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨mk φ t, (contMDiff_mk φ t).continuous⟩
        ((verticalOrientation hφ).eulerClass (by rw [finrank_fin_fun, hX]))).down =
      eulerChar M := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  rw [← HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap,
    singularCohomologyMap_mk_eulerClass_verticalOrientation hφ hX,
    Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar]

end EulerChar

end SmoothMappingTorus

end TauCeti
