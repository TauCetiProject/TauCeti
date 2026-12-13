/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.EulerClass
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Isotopy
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
This file orients it, computes its Euler number on a fibre, and shows that its Euler class is
natural under maps of mapping tori induced by orientation-preserving families.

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

**Naturality.** Let `ψ` be a diffeomorphism of a second manifold `N` preserving an orientation
`o'`, and let `g t : M → N` be a family with `ψ ∘ g (t + 1) = g t ∘ φ`, jointly `C¹` in `(t, x)`,
each member preserving orientation from `o` to `o'`. The induced map
`G = TauCeti.SmoothMappingTorus.mapFamily φ ψ g h : Y_φ → Y_ψ`, `[t, x] ↦ [t, g t x]`, lies over
the circle, so its differential carries vertical vectors to vertical vectors
(`TauCeti.SmoothMappingTorus.mfderiv_mapFamily_apply_mem_ker_mfderiv_proj`). On the vertical
tangent space at `[t, x]` it is the differential of `g t` read through the fibre inclusions,
`dG (dι_t v) = dι_t (d(g t) v)` (`TauCeti.SmoothMappingTorus.mfderiv_mapFamily_mfderiv_mk`). So
these restrictions are linear isomorphisms
(`TauCeti.SmoothMappingTorus.bijective_verticalMfderivMapFamily`) carrying the vertical
orientation of `Y_φ` to that of `Y_ψ`
(`TauCeti.SmoothMappingTorus.map_verticalOrientation_verticalMfderivMapFamily`). By the
naturality of the Euler class of an oriented distribution under such maps
(`TauCeti.IsContMDiffDistribution.eulerClass_eq_singularCohomologyMap_of_mfderiv`), `G` pulls the
Euler class of `V_ψ` back to the Euler class of `V_φ`, with integral coefficients and every torsion
class kept
(`TauCeti.SmoothMappingTorus.eulerClass_verticalOrientation_eq_singularCohomologyMap_mapFamily`).
This applies to the conjugacies `TauCeti.SmoothMappingTorus.congr` and to the diffeomorphism
`TauCeti.SmoothMappingTorus.congrDiffeotopy` induced by a diffeotopy `Φ` with `ψ ∘ Φ₁ = φ`
(`TauCeti.SmoothMappingTorus.`
`eulerClass_verticalOrientation_eq_singularCohomologyMap_congrDiffeotopy`): a perturbation of the
monodromy within its isotopy class keeps the vertical Euler class.

## Main definitions

* `TauCeti.SmoothMappingTorus.verticalOrientation φ o hφ`: the orientation of the vertical bundle
  of `Y_φ` induced by `o` and the suspension vector field.
* `TauCeti.SmoothMappingTorus.verticalMfderivMapFamily h hg z`: the differential at `z` of the
  map `[t, x] ↦ [t, g t x]` induced by a family, restricted to the vertical tangent spaces.

## Main results

* `TauCeti.SmoothMappingTorus.verticalOrientation_apply`: on each vertical tangent space it is the
  orientation induced by the orientation of `Y_φ` and the transverse vector `T`.
* `TauCeti.SmoothMappingTorus.verticalOrientation_mk`: the differential of every fibre
  inclusion carries `o` to the vertical orientation.
* `TauCeti.SmoothMappingTorus.singularCohomologyMap_mk_eulerClass_verticalOrientation`: the Euler
  class of the vertical bundle restricts to the Euler class of `TM` on every fibre.
* `TauCeti.SmoothMappingTorus.evalFundamentalClass_mk_eulerClass_verticalOrientation`: the Euler
  number of the vertical bundle on a fibre is the Euler characteristic of `M`.
* `TauCeti.SmoothMappingTorus.map_verticalOrientation_verticalMfderivMapFamily`: the vertical
  differentials of a map induced by an orientation-preserving family preserve the vertical
  orientations.
* `TauCeti.SmoothMappingTorus.eulerClass_verticalOrientation_eq_singularCohomologyMap_mapFamily`,
  `TauCeti.SmoothMappingTorus.`
  `eulerClass_verticalOrientation_eq_singularCohomologyMap_congrDiffeotopy`: such a map, for
  instance the diffeomorphism induced by a diffeotopy, pulls the vertical Euler class back to the
  vertical Euler class.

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
    (by rw [finrank_fin_fun, ← o.card_eq, Fintype.card_fin])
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

section Naturality

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M]
  {E' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
  [ChartedSpace H' N] [T2Space N] [LocallyCompactSpace N] [IsManifold J ∞ N]
  {φ : M ≃ₘ⟮I, I⟯ M} {ψ : N ≃ₘ⟮J, J⟯ N} {g : ℝ → M → N}
  {h : ∀ t x, ψ (g (t + 1) x) = g t (φ x)}
  (hg : ContMDiff (𝓘(ℝ).prod I) J 1 fun p : ℝ × M ↦ g p.1 p.2)

include hg

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The differential of a map of mapping tori over the circle is vertical on vertical vectors.**
The map `[t, x] ↦ [t, g t x]` induced by a jointly `C¹` family lies over the circle, so its
differential carries the vertical tangent space `ker dp` of `Y_φ` at `z` into that of `Y_ψ` at the
image of `z`. -/
theorem mfderiv_mapFamily_apply_mem_ker_mfderiv_proj (z : SmoothMappingTorus φ)
    {v : TangentSpace (𝓘(ℝ).prod I) z}
    (hv : v ∈ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) z).ker) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (mapFamily φ ψ g h) z v ∈
      (mfderiv (𝓘(ℝ).prod J) 𝓘(ℝ) (proj ψ) (mapFamily φ ψ g h z)).ker := by
  have hcomp := mfderiv_comp_apply (x := z) ((contMDiff_proj ψ).mdifferentiableAt (by simp))
    ((contMDiff_mapFamily_of_le φ ψ g h (by simp) hg).mdifferentiableAt one_ne_zero) v
  -- The composite `p_ψ ∘ G` is `p_φ`; both differentials take values in `ℝ`.
  have hproj : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj ψ ∘ mapFamily φ ψ g h) z v : ℝ) =
      mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) z v := by
    rw [proj_comp_mapFamily]
  rw [LinearMap.mem_ker] at hv ⊢
  exact hcomp.symm.trans (hproj.trans hv)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The differential of a map of mapping tori on a fibre.** Since the map
`G : [t, x] ↦ [t, g t x]` induced by a family satisfies `G ∘ ι_t = ι_t ∘ g t` for the fibre
inclusions `ι_t : x ↦ [t, x]`, its differential sends `dι_t v` to `dι_t (d(g t) v)`. -/
theorem mfderiv_mapFamily_mfderiv_mk (t : ℝ) (x : M) (v : TangentSpace I x) :
    (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (mapFamily φ ψ g h) (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v) : ℝ × E') =
      mfderiv J (𝓘(ℝ).prod J) (mk ψ t) (g t x) (mfderiv I J (g t) x v) := by
  have hgt : ContMDiff I J 1 (g t) := hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hG := mfderiv_comp_apply (x := x)
    ((contMDiff_mapFamily_of_le φ ψ g h (by simp) hg).mdifferentiableAt one_ne_zero
      (x := mk φ t x))
    ((contMDiff_mk φ t).mdifferentiableAt (by simp)) v
  have hψ := mfderiv_comp_apply (x := x)
    ((contMDiff_mk ψ t).mdifferentiableAt (by simp) (x := g t x))
    (hgt.mdifferentiableAt one_ne_zero) v
  -- Both composites are the same map `x ↦ [t, g t x]`; their differentials take values in
  -- `ℝ × E'`.
  have hcomp : (mfderiv I (𝓘(ℝ).prod J) (mapFamily φ ψ g h ∘ mk φ t) x v : ℝ × E') =
      mfderiv I (𝓘(ℝ).prod J) (mk ψ t ∘ g t) x v := by
    rw [show mapFamily φ ψ g h ∘ mk φ t = mk ψ t ∘ g t from funext (mapFamily_mk φ ψ g h t)]
  rw [hG, hψ] at hcomp
  exact hcomp

variable (h) in
/-- **The vertical differential of a map of mapping tori.** The differential at `z` of the map
`[t, x] ↦ [t, g t x]` induced by a jointly `C¹` family, restricted to the vertical tangent spaces:
a linear map from the vertical tangent space of `Y_φ` at `z` to that of `Y_ψ` at the image of `z`
(`TauCeti.SmoothMappingTorus.mfderiv_mapFamily_apply_mem_ker_mfderiv_proj`). -/
noncomputable def verticalMfderivMapFamily (z : SmoothMappingTorus φ) :
    (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) z).ker →ₗ[ℝ]
      (mfderiv (𝓘(ℝ).prod J) 𝓘(ℝ) (proj ψ) (mapFamily φ ψ g h z)).ker :=
  (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (mapFamily φ ψ g h) z).toLinearMap.restrict
    fun _ hv ↦ mfderiv_mapFamily_apply_mem_ker_mfderiv_proj hg z hv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
@[simp]
theorem coe_verticalMfderivMapFamily_apply (z : SmoothMappingTorus φ)
    (v : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) z).ker) :
    (verticalMfderivMapFamily h hg z v : TangentSpace (𝓘(ℝ).prod J) (mapFamily φ ψ g h z)) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (mapFamily φ ψ g h) z v :=
  (rfl)

variable {m : ℕ} {o : Manifold.Orientation I M (Fin m)} {o' : Manifold.Orientation J N (Fin m)}

/-- **The vertical differential is a linear isomorphism** when every member of the family has an
invertible differential, as an orientation-preserving map does: on the vertical tangent space at
`[t, x]` it is `dι_t ∘ d(g t) ∘ dι_t⁻¹`
(`TauCeti.SmoothMappingTorus.mfderiv_mapFamily_mfderiv_mk`). -/
theorem bijective_verticalMfderivMapFamily (hgo : ∀ t x, IsOrientationPreservingAt o o' (g t) x)
    (z : SmoothMappingTorus φ) : Bijective (verticalMfderivMapFamily h hg z) := by
  have hfin : finrank ℝ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) z).ker =
      finrank ℝ (mfderiv (𝓘(ℝ).prod J) 𝓘(ℝ) (proj ψ) (mapFamily φ ψ g h z)).ker := by
    rw [finrank_ker_mfderiv_proj, finrank_ker_mfderiv_proj, ← o.card_eq, ← o'.card_eq]
  have hinj : Injective (verticalMfderivMapFamily h hg z) := by
    obtain ⟨⟨t, x⟩, hz⟩ := uncurry_mk_surjective φ z
    rw [uncurry_apply_pair] at hz
    subst hz
    obtain ⟨D, hD, -⟩ := (isOrientationPreservingAt_iff _ _ _ _).1 (hgo t x)
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨v, rfl⟩ := (mfderivMkEquiv φ t x).surjective w
    -- The image of `dι_t v` is `dι_t (d(g t) v)`, which vanishes only for `v = 0`.
    have h0 := congrArg Subtype.val hw
    simp only [coe_verticalMfderivMapFamily_apply, coe_mfderivMkEquiv_apply] at h0
    rw [mfderiv_mapFamily_mfderiv_mk hg, ← hD] at h0
    have h1 := injective_mfderiv_mk ψ (by simp) t (g t x) (h0.trans (map_zero _).symm)
    rw [ContinuousLinearEquiv.coe_coe, D.map_eq_zero_iff] at h1
    rw [h1, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩

/-- **The vertical differential preserves the vertical orientations.** If `φ`, `ψ` and every member
`g t` of the family preserve the orientations `o` of `M` and `o'` of `N`, then the vertical
differential of the induced map `[t, x] ↦ [t, g t x]` carries the vertical orientation of `Y_φ` at
`z` to the vertical orientation of `Y_ψ` at the image of `z`. -/
theorem map_verticalOrientation_verticalMfderivMapFamily
    (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hψ : ∀ y, IsOrientationPreservingAt o' o' ψ y)
    (hgo : ∀ t x, IsOrientationPreservingAt o o' (g t) x) (z : SmoothMappingTorus φ) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    letI := (isContMDiffDistribution_ker_mfderiv_proj ψ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj ψ (m := ∞) (by simp)).vectorBundle
    Orientation.map (Fin m)
        (LinearEquiv.ofBijective _ (bijective_verticalMfderivMapFamily hg hgo z))
        (verticalOrientation hφ z) =
      verticalOrientation hψ (mapFamily φ ψ g h z) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  let := (isContMDiffDistribution_ker_mfderiv_proj ψ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj ψ (m := ∞) (by simp)).vectorBundle
  obtain ⟨⟨t, x⟩, hz⟩ := uncurry_mk_surjective φ z
  rw [uncurry_apply_pair] at hz
  subst hz
  -- Generalize the image point, which is `[t, g t x]`, so that the vertical orientation of `Y_ψ`
  -- there can be read through the fibre inclusion of `Y_ψ` at time `t`.
  suffices key : ∀ (w : SmoothMappingTorus ψ) (_ : mapFamily φ ψ g h (mk φ t x) = w)
      (L : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)).ker ≃ₗ[ℝ]
        (mfderiv (𝓘(ℝ).prod J) 𝓘(ℝ) (proj ψ) w).ker),
      (∀ v, (L v : TangentSpace (𝓘(ℝ).prod J) w) =
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (mapFamily φ ψ g h) (mk φ t x) v : ℝ × E')) →
      Orientation.map (Fin m) L (verticalOrientation hφ (mk φ t x)) = verticalOrientation hψ w from
    key _ rfl _ fun v ↦ by
      rw [LinearEquiv.ofBijective_apply, coe_verticalMfderivMapFamily_apply]
  intro w hw L hL
  obtain rfl : w = mk ψ t (g t x) := hw.symm.trans (mapFamily_mk φ ψ g h t x)
  obtain ⟨D, hD, hDo⟩ := (isOrientationPreservingAt_iff _ _ _ _).1 (hgo t x)
  -- Read through the fibre inclusions, `L` is the differential `D` of `g t`.
  have hL' : (mfderivMkEquiv φ t x).trans L =
      D.toLinearEquiv.trans (mfderivMkEquiv ψ t (g t x)) := by
    refine LinearEquiv.ext fun v ↦ Subtype.ext ?_
    rw [LinearEquiv.trans_apply, hL, coe_mfderivMkEquiv_apply, mfderiv_mapFamily_mfderiv_mk hg,
      LinearEquiv.trans_apply, coe_mfderivMkEquiv_apply, ← hD,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_coe]
  rw [verticalOrientation_mk hφ t x, verticalOrientation_mk hψ t (g t x), ← hDo,
    ← Orientation.map_trans, ← Orientation.map_trans, hL']

/-- **Naturality of the vertical Euler class.** Let `φ` and `ψ` be diffeomorphisms preserving
orientations `o` of `M` and `o'` of `N`, of dimension `n + 1`, and let `g t : M → N` be a family,
jointly `C¹` in `(t, x)`, with `ψ ∘ g (t + 1) = g t ∘ φ` and every `g t` preserving orientation.
Then the induced map `[t, x] ↦ [t, g t x]` of mapping tori pulls the Euler class of the vertical
bundle of `Y_ψ` back to the Euler class of the vertical bundle of `Y_φ`, both with their vertical
orientations. -/
theorem eulerClass_verticalOrientation_eq_singularCohomologyMap_mapFamily {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation J N (Fin (n + 1))}
    (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hψ : ∀ y, IsOrientationPreservingAt o' o' ψ y)
    (hgo : ∀ t x, IsOrientationPreservingAt o o' (g t) x) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    letI := (isContMDiffDistribution_ker_mfderiv_proj ψ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj ψ (m := ∞) (by simp)).vectorBundle
    (verticalOrientation hφ).eulerClass (by rw [finrank_fin_fun, ← o.card_eq, Fintype.card_fin]) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨mapFamily φ ψ g h, continuous_mapFamily φ ψ g h hg.continuous⟩) (n + 1)
        ((verticalOrientation hψ).eulerClass
          (by rw [finrank_fin_fun, ← o'.card_eq, Fintype.card_fin])) := by
  -- The vertical differentials are restrictions of the differential of the induced map, and they
  -- carry the vertical orientation of `Y_φ` to that of `Y_ψ`.
  exact IsContMDiffDistribution.eulerClass_eq_singularCohomologyMap_of_mfderiv
    (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp))
    (isContMDiffDistribution_ker_mfderiv_proj ψ (m := ∞) (by simp))
    (contMDiff_mapFamily_of_le φ ψ g h (by simp) hg)
    (fun z ↦ LinearEquiv.ofBijective _ (bijective_verticalMfderivMapFamily hg hgo z))
    (fun z v ↦ by rw [LinearEquiv.ofBijective_apply, coe_verticalMfderivMapFamily_apply])
    (verticalOrientation hφ) (verticalOrientation hψ) _ _
    (map_verticalOrientation_verticalMfderivMapFamily hg hφ hψ hgo)

end Naturality

section Diffeotopy

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M]
  {φ ψ : M ≃ₘ⟮I, I⟯ M} {Φ : Diffeotopy I ∞ M} {n : ℕ}
  {o : Manifold.Orientation I M (Fin (n + 1))}

/-- **Isotopic monodromies have the same vertical Euler class.** For a diffeotopy `Φ` of `M` with
`ψ ∘ Φ₁ = φ`, where `φ` and `ψ` preserve an orientation `o` of `M`, the diffeomorphism
`G : Y_φ ≃ Y_ψ`, `[t, x] ↦ [t, g t x]`, induced by `Φ`
(`TauCeti.SmoothMappingTorus.congrDiffeotopy`) pulls the Euler class of the vertical bundle of
`Y_ψ` back to the Euler class of the vertical bundle of `Y_φ`, both with their vertical
orientations, in integral cohomology with every torsion class kept. -/
theorem eulerClass_verticalOrientation_eq_singularCohomologyMap_congrDiffeotopy
    (hΦ : ψ * Φ.final = φ) (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
    (hψ : ∀ x, IsOrientationPreservingAt o o ψ x) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    letI := (isContMDiffDistribution_ker_mfderiv_proj ψ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj ψ (m := ∞) (by simp)).vectorBundle
    (verticalOrientation hφ).eulerClass (by rw [finrank_fin_fun, ← o.card_eq, Fintype.card_fin]) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨congrDiffeotopy Φ hΦ le_rfl, (congrDiffeotopy Φ hΦ le_rfl).continuous⟩)
        (n + 1) ((verticalOrientation hψ).eulerClass
          (by rw [finrank_fin_fun, ← o.card_eq, Fintype.card_fin])) := by
  -- The diffeomorphism is the map induced by the family built from `Φ`.
  have hG : (⟨congrDiffeotopy Φ hΦ le_rfl, (congrDiffeotopy Φ hΦ le_rfl).continuous⟩ :
      C(SmoothMappingTorus φ, SmoothMappingTorus ψ)) =
      ⟨mapFamily φ ψ (fun t ↦ diffeotopyFamily φ ψ Φ t) apply_diffeotopyFamily_add_one,
        continuous_mapFamily φ ψ _ _ (contMDiff_diffeotopyFamily hΦ le_rfl).continuous⟩ :=
    ContinuousMap.coe_injective (coe_congrDiffeotopy hΦ le_rfl)
  rw [hG]
  exact eulerClass_verticalOrientation_eq_singularCohomologyMap_mapFamily
    (g := fun t ↦ diffeotopyFamily φ ψ Φ t) ((contMDiff_diffeotopyFamily hΦ le_rfl).of_le (by simp))
    hφ hψ (isOrientationPreservingAt_diffeotopyFamily (Φ := Φ) (o := o) (by simp) hφ hψ)

end Diffeotopy

end SmoothMappingTorus

end TauCeti
