/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Normed.Module.Prod
import TauCeti.Geometry.Manifold.Boundary.LocalModels
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Comp
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Chart

/-!
# Parametrized intersections are manifolds, with endpoints at transverse edge points

Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a
compact boundaryless manifold `M`, and `Φ : ℝ → M → M` a family of maps with `(λ, y) ↦ Φ λ y` of
class `C¹`, forming a Morse–Smale family
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`). The parametrized intersection
from `a` to `b` (`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) is the set of pairs
`(λ, y)` with `λ ∈ [0, 1]`, `y ∈ W^u_{X₀}(a)` and `Φ λ y ∈ W^s_{X₁}(b)`. This file shows that it is
a manifold of dimension `ind a - ind b + 1` away from its edges `λ = 0` and `λ = 1`, and that, when
it is one-dimensional, its points on the edges at which the pair at that parameter is transverse
are endpoints.

* **The tangent space.** At a point `z = (λ, y)` the vectors `(μ, v)` with `v` tangent to
  `W^u_{X₀}(a)` and carried by the derivative of `(λ, y) ↦ Φ λ y` into the tangent space of
  `W^s_{X₁}(b)` (`TauCeti.IsAdaptedPseudoGradient.parametrizedPairTangent`) form a space of
  dimension `ind a - ind b + 1` wherever the family is transverse
  (`finrank_parametrizedPairTangent_add_manifoldMorseIndex`), spanned there by the tangent cone of
  the parametrized set (`span_mtangentConeAt_univ_prod_unstableSet_inter_preimage_stableSet`).
* **Slice charts.** Near each point `z` of the parametrized intersection at which the family is
  transverse, the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(a)` and `Φ λ y ∈ W^s_{X₁}(b)`, with `λ`
  unrestricted, is flattened onto this tangent space by a chart of the maximal atlas of `ℝ × M`
  (the slice-chart theorem listed below). It is the cut of `ℝ × W^u_{X₀}(a)` by the zero set of
  the normal coordinates of `W^s_{X₁}(b)` read along `(λ, y) ↦ Φ λ y`, and transversality of the
  family at `z` makes this cut transverse
  (`TauCeti.exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top`).
* **Away from the edges** the points with `0 < λ < 1` of a Morse–Smale family therefore form a
  `C¹` manifold of dimension `ind a - ind b + 1`
  (`IsParametrizedMorseSmalePair.exists_parametrizedPairSlice_fst_mem_Ioo_isManifold`).
* **The edges.** When `ind a = ind b` the intersection is one-dimensional. At a point `z` with
  `λ = 0` or `λ = 1` at which the pair `(X₀, Φ λ)` is transverse, the tangent line meets the slice
  `λ = const` only in `0`, so along it `λ` moves at a nonzero rate and is a coordinate of the
  intersection near `z`. Cutting by `0 ≤ λ ≤ 1` leaves a half-open arc: `z` has a neighbourhood in
  the parametrized intersection homeomorphic to `[0, δ)`, with `z` corresponding to `0`
  (`exists_homeomorph_Ico_of_edge`).
* **Rigid points.** When `ind b = ind a + 1` and `(λ, y) ↦ Φ λ y` is smooth, the derivative of the
  normal coordinates of `W^s_{X₁}(b)` along the family is onto and injective on
  `ℝ × T W^u_{X₀}(a)`, so it does not vanish in the parameter direction. By the implicit function
  theorem, near a point `z = (λ₀, y₀)` the pairs `(λ, y)` with `Φ λ y ∈ W^s_{X₁}(b)` are then the
  graph of a function `Λ` of the point, over a set `Z ∋ y₀` of `M` flattened by a chart, of
  dimension `n - ind a` and transverse to `W^u_{X₀}(a)`
  (`IsParametrizedMorseSmalePair.exists_isSliceChart_graph`). This reduces gluing at the
  configurations broken at the source to gluing into a transverse set of `M`.

For the transition maps of a family of continuations, the one-dimensional parametrized
intersections are the spaces of digon trajectories between critical points of equal index, and
their edge points are the continuation trajectories of the two edges of the digon. These are two of
the four kinds of ends of these spaces counted by the digon identity
`∂₁ ∘ K + K ∘ ∂₀ = F⁰ + F¹`; the other two, the trajectories broken at the source and at the
target, are the limits described by
`IsParametrizedMorseSmalePair.closure_parametrizedPairSlice_subset`.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `parametrizedPairTangent`: the tangent space of a parametrized intersection.
* `finrank_parametrizedPairTangent_add_manifoldMorseIndex`: its dimension at transverse points.
* `exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet`: slice charts of the
  unrestricted parametrized set at transverse points.
* `span_mtangentConeAt_univ_prod_unstableSet_inter_preimage_stableSet`: the tangent cone of the
  unrestricted parametrized set spans `parametrizedPairTangent` at transverse points.
* `IsParametrizedMorseSmalePair.exists_parametrizedPairSlice_fst_mem_Ioo_isManifold`: the points
  of the parametrized intersection with `0 < λ < 1` form a manifold.
* `exists_homeomorph_Ico_of_edge`: transverse edge points of a one-dimensional parametrized
  intersection are endpoints.
* `IsParametrizedMorseSmalePair.exists_isSliceChart_graph`: near a rigid point the parameter is a
  function of the point, over a flattened set transverse to `W^u_{X₀}(a)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopic continuations: the one-parameter family of
  continuation trajectories is a one-manifold whose ends give the chain homotopy).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
* V. Guillemin and A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 1, §5
  (transverse preimages are submanifolds).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M} {a b : M}
  {z : ℝ × M}

namespace IsAdaptedPseudoGradient

/-- **The tangent space of a parametrized intersection** at a point `z = (λ, y)`: the vectors
`(μ, v)` of `ℝ × T_y M` with `v` tangent to `W^u_{X₀}(a)` whose image under the derivative of
`(λ, y) ↦ Φ λ y` is tangent to `W^s_{X₁}(b)`. At the points of the parametrized intersection from
`a` to `b` where the family is transverse it is the tangent space of the intersection, onto which
the slice charts of `exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet` flatten
it. -/
noncomputable def parametrizedPairTangent (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (Φ : ℝ → M → M) (a b : M) (z : ℝ × M) :
    Submodule ℝ (ℝ × E) :=
  (⊤ : Submodule ℝ ℝ).prod
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2)) ⊓
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))).comap
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : ℝ × E →ₗ[ℝ] E)

/-- The tangent space of a parametrized intersection is the intersection of `ℝ × T W^u_{X₀}(a)`
with the preimage of `T W^s_{X₁}(b)` under the derivative of `(λ, y) ↦ Φ λ y`. -/
theorem parametrizedPairTangent_def (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (Φ : ℝ → M → M) (a b : M) (z : ℝ × M) :
    hX₀.parametrizedPairTangent hX₁ Φ a b z = (⊤ : Submodule ℝ ℝ).prod
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2)) ⊓
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))).comap
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : ℝ × E →ₗ[ℝ] E) :=
  (rfl)

/-- Membership in the tangent space of a parametrized intersection. -/
@[simp]
theorem mem_parametrizedPairTangent {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {v : ℝ × E} :
    v ∈ hX₀.parametrizedPairTangent hX₁ Φ a b z ↔
      v.2 ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2) ∧
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z v ∈
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) := by
  rw [parametrizedPairTangent_def, Submodule.mem_inf, Submodule.mem_prod]
  exact ⟨fun hv ↦ ⟨hv.1.2, hv.2⟩, fun hv ↦ ⟨⟨trivial, hv.1⟩, hv.2⟩⟩

/-- **The dimension of a parametrized intersection.** At a point of the parametrized intersection
from `a` to `b` at which the family is transverse (the derivative of `(λ, y) ↦ Φ λ y` carries
`ℝ × T W^u_{X₀}(a)` onto a subspace which, with `T W^s_{X₁}(b)`, spans the tangent space of `M`),
its tangent space has dimension `ind a - ind b + 1`, one more than for a single pair. -/
theorem finrank_parametrizedPairTangent_add_manifoldMorseIndex
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    (htr : (((⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤) :
    Module.finrank ℝ (hX₀.parametrizedPairTangent hX₁ Φ a b z) +
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  set W := (⊤ : Submodule ℝ ℝ).prod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))
  set S := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap
  -- The tangent space is the kernel of the onto map `W → E ⧸ S` induced by the derivative.
  set g : W →ₗ[ℝ] E ⧸ S := S.mkQ ∘ₗ d ∘ₗ W.subtype
  have hg : LinearMap.range g = ⊤ := LinearMap.range_eq_top.2
    (Submodule.surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top htr)
  have hker : (LinearMap.ker g).map W.subtype = hX₀.parametrizedPairTangent hX₁ Φ a b z := by
    have hkerg : LinearMap.ker g = (S.comap d).comap W.subtype := by
      ext v
      simp [g, Submodule.Quotient.mk_eq_zero]
    rw [hkerg, Submodule.map_comap_subtype, parametrizedPairTangent_def]
    -- `W`, `S` and `d` are the local names of the pieces of `parametrizedPairTangent_def`.
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hg, finrank_top, ← Submodule.finrank_map_subtype_eq, hker,
    hX₁.finrank_quotient_span_mtangentConeAt_stableSet hzs,
    hX₀.finrank_prod_span_mtangentConeAt_unstableSet hf₀ hzu] at hrn
  omega

/-! ### Slice charts -/

/-- The product of `ℝ` with a set flattened by slice charts, here an unstable manifold, is
flattened near each of its points by a chart of the maximal atlas of `ℝ × M`. -/
private theorem exists_isSliceChart_univ_prod_unstableSet (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hz : z.2 ∈ hX₀.flow.unstableSet a) :
    ∃ (L : Submodule ℝ E) (q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)), z ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (((⊤ : Submodule ℝ ℝ).prod L : Submodule ℝ (ℝ × E)) : Set (ℝ × E))
        (univ ×ˢ hX₀.flow.unstableSet a) := by
  obtain ⟨L, φ, -, hzφ, hφ, hs⟩ :=
    hX₀.exists_isSliceChart_unstableSet hf₀ (hX₀.mfderiv_eq_zero_of_mem_unstableSet hz) hz
  refine ⟨L, (OpenPartialHomeomorph.refl ℝ).prod φ, ⟨mem_univ _, hzφ⟩,
    IsManifold.maximalAtlas_subset_of_le (by simp) (IsManifold.mem_maximalAtlas_prod ?_ hφ), ?_⟩
  · simpa using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ)) (n := ∞) (0 : ℝ)
  · rw [Submodule.prod_coe, Submodule.top_coe]
    exact (isSliceChart_univ_iff.2 (subset_univ _)).prod hs

/-- The tangent space of `ℝ × W^u_{X₀}(a)` at `z` is `ℝ × T W^u_{X₀}(a)`. -/
private theorem span_mtangentConeAt_univ_prod_unstableSet (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hz : z.2 ∈ hX₀.flow.unstableSet a) :
    Submodule.span ℝ
        (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E)) (univ ×ˢ hX₀.flow.unstableSet a) z) =
      (⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2)) := by
  rw [span_mtangentConeAt_prod (by simp) (subset_closure hz), mtangentConeAt_eq_tangentConeAt,
    tangentConeAt_univ, Submodule.span_univ]

/-- **The cut is transverse.** Let `ψ` be a slice chart of `W^s_{X₁}(b)` at `Φ z` and `P` a
surjection whose kernel is its model subspace, so that `W^s_{X₁}(b)` is the zero set of `P ∘ ψ`
near `Φ z`. If the family is transverse at `z`, the derivative `P ∘ dψ ∘ dΦ` of `P ∘ ψ ∘ Φ` at `z`
is onto, its kernel is the preimage of the tangent space of `W^s_{X₁}(b)`, and with
`ℝ × T W^u_{X₀}(a)` it spans `ℝ × E`. -/
private theorem range_eq_top_and_sup_ker_eq_top_of_isSliceChart
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    (htr : (((⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤)
    {ψ : OpenPartialHomeomorph M E} {L : Submodule ℝ E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hzψ : Φ z.1 z.2 ∈ ψ.source)
    (hs : IsSliceChart ψ (L : Set E) (hX₁.flow.stableSet b)) {C : Type*} [AddCommGroup C]
    [Module ℝ C] {P : E →ₗ[ℝ] C} (hP : Surjective P) (hPL : LinearMap.ker P = L) :
    LinearMap.range ((P ∘ₗ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (Φ z.1 z.2)).toLinearMap) ∘ₗ
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap) = ⊤ ∧
      (⊤ : Submodule ℝ ℝ).prod
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2)) ⊔
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))).comap
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap) = ⊤ ∧
      LinearMap.ker ((P ∘ₗ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (Φ z.1 z.2)).toLinearMap) ∘ₗ
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap) =
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))).comap
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap) := by
  obtain ⟨-, -, hzs⟩ := mem_parametrizedPairSlice.1 hz
  -- Name the derivatives as linear maps of the model spaces, which their tangent spaces are.
  set W := (⊤ : Submodule ℝ ℝ).prod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap
  set dψ : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (Φ z.1 z.2)).toLinearMap
  -- `dψ` is invertible, and the kernel of `P ∘ dψ` is the tangent space of `W^s(b)`.
  have hp : LinearMap.range (P ∘ₗ dψ) = ⊤ := LinearMap.range_eq_top.2
    (hP.comp (isInvertible_mfderiv_chart hψ hzψ).surjective)
  have hker : LinearMap.ker (P ∘ₗ dψ) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) := by
    rw [LinearMap.ker_comp, hPL,
      hs.span_mtangentConeAt_eq_comap one_ne_zero hψ L.isClosed_of_finiteDimensional hzψ hzs]
    -- `dψ` is this derivative, read as a linear map of the model space.
    rfl
  -- Transversality moves through the surjection `P ∘ dψ` (`LinearMap.map_eq_top_iff`).
  have hW : W.map ((P ∘ₗ dψ) ∘ₗ d) = ⊤ := by
    rw [Submodule.map_comp, LinearMap.map_eq_top_iff hp, hker]
    exact htr
  have hrange : LinearMap.range ((P ∘ₗ dψ) ∘ₗ d) = ⊤ := eq_top_iff.2 (hW ▸ LinearMap.map_le_range)
  have hsup := (LinearMap.map_eq_top_iff hrange).1 hW
  have hker₂ : LinearMap.ker ((P ∘ₗ dψ) ∘ₗ d) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))).comap d := by
    rw [LinearMap.ker_comp, hker]
  rw [hker₂] at hsup
  exact ⟨hrange, hsup, hker₂⟩

/-- **Slice charts of the unrestricted parametrized set.** For `(λ, y) ↦ Φ λ y` of class `C¹`,
near a point `z` of the parametrized intersection from `a` to `b` at which the family is transverse,
a chart of the maximal atlas of `ℝ × M` flattens the set of pairs `(λ, y)` with
`y ∈ W^u_{X₀}(a)` and `Φ λ y ∈ W^s_{X₁}(b)`, the parameter `λ` being unrestricted, onto its
tangent space `hX₀.parametrizedPairTangent hX₁ Φ a b z`.

The set is the transverse cut of `ℝ × W^u_{X₀}(a)` by the zero set of the normal coordinates of
`W^s_{X₁}(b)` along `(λ, y) ↦ Φ λ y`. -/
theorem exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    (htr : (((⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤) :
    ∃ q : OpenPartialHomeomorph (ℝ × M) (ℝ × E), z ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (hX₀.parametrizedPairTangent hX₁ Φ a b z : Set (ℝ × E))
        (univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b) := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  -- Read `ℝ × M` as a manifold modelled on the vector space `ℝ × E`, as the cutting lemma
  -- `exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top` needs.
  let _ : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  have : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := by
    rw [modelWithCornersSelf_prod]; exact (inferInstance : IsManifold (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M))
  obtain ⟨L₁, q₁, hzq₁, hq₁, hs₁⟩ := exists_isSliceChart_univ_prod_unstableSet hX₀ hf₀ hzu
  rw [← modelWithCornersSelf_prod] at hq₁
  -- Near `Φ z`, `W^s(b)` is the zero set of the normal coordinates `P ∘ ψ` of a slice chart `ψ`.
  obtain ⟨L₂, ψ, -, hyψ, hψ, hs₂⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hzs) hzs
  have hψ₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (n := ∞) (by simp) hψ
  obtain ⟨C, hC⟩ := L₂.exists_isCompl
  set P : E →ₗ[ℝ] C := C.projectionOnto L₂ hC.symm
  have hU : IsOpen (uncurry Φ ⁻¹' ψ.source) := ψ.open_source.preimage hΦ.continuous
  obtain ⟨hgs, hg⟩ :=
    contMDiffOn_and_hasMFDerivAt_chart_comp le_rfl hΦ hψ₁ hyψ P.toContinuousLinearMap
  rw [← modelWithCornersSelf_prod] at hgs hg
  obtain ⟨hrange, hsup, hker⟩ := range_eq_top_and_sup_ker_eq_top_of_isSliceChart hz htr hψ₁ hyψ hs₂
    (Submodule.projectionOnto_surjective hC.symm) (Submodule.ker_projectionOnto hC.symm)
  -- Cut `ℝ × W^u(a)` by the zero set of `g = P ∘ ψ ∘ Φ`, whose derivative is `P ∘ dψ ∘ dΦ`.
  set g : ℝ × M → C := fun w ↦ P.toContinuousLinearMap (ψ (uncurry Φ w))
  have hlin : (mvfderiv 𝓘(ℝ, ℝ × E) g z).toLinearMap =
      (P ∘ₗ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (Φ z.1 z.2)).toLinearMap) ∘ₗ
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap :=
    LinearMap.ext fun v ↦ by
      rw [ContinuousLinearMap.coe_coe, mvfderiv_apply_eq_mfderiv_apply, hg.mfderiv]
      -- Both sides apply `P` to `dψ (dΦ v)`. The composites typecheck only through the
      -- identification of the tangent spaces of `E` with `E`, which blocks rewriting with
      -- `comp_apply`, so `exact` applies them.
      exact congrFun (LinearMap.coe_toContinuousLinearMap' P) _
  have hkerg : (mvfderiv 𝓘(ℝ, ℝ × E) g z).ker =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))).comap
        ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap) :=
    (congrArg LinearMap.ker hlin).trans hker
  have hW := span_mtangentConeAt_univ_prod_unstableSet hX₀ hzu
  rw [← modelWithCornersSelf_prod] at hW
  have hgz : g z = 0 := by
    simp only [g, LinearMap.coe_toContinuousLinearMap']
    rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
    exact (hs₂.mem_iff hyψ).1 hzs
  have hc (K : Submodule ℝ (ℝ × E)) : K.ClosedComplemented :=
    .of_finiteDimensional_quotient (Submodule.isClosed_of_finiteDimensional _)
  obtain ⟨q, hzq, hq, hsq⟩ :=
    exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top one_ne_zero hq₁ hs₁
      hzq₁ hU hyψ hgs hgz (by rw [hlin]; exact hrange) (by rw [hW, hkerg]; exact hsup) (hc _)
      (hc _) (hc _)
  rw [hW, hkerg] at hsq
  -- Where `Φ` lands in the source of `ψ`, the cut is the parametrized set.
  refine ⟨q.restr (uncurry Φ ⁻¹' ψ.source), by rw [q.restr_source' _ hU]; exact ⟨hzq, hyψ⟩, ?_,
    isSliceChart_iff.2 fun w hw ↦ ?_⟩
  · have hmem := restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℝ, ℝ × E)) hq hU
    rwa [modelWithCornersSelf_prod] at hmem
  rw [q.restr_source' _ hU] at hw
  refine (and_congr_right fun _ ↦ (hs₂.mem_iff hw.2).trans ?_).trans (hsq.mem_iff hw.1)
  rw [← Submodule.ker_projectionOnto hC.symm, SetLike.mem_coe, LinearMap.mem_ker, mem_preimage,
    mem_singleton_iff]
  simp only [g, P, LinearMap.coe_toContinuousLinearMap']

/-- **The tangent space of the unrestricted parametrized set.** For `(λ, y) ↦ Φ λ y` of class
`C¹`, at a point `z` of the parametrized intersection from `a` to `b` at which the family is
transverse, the tangent cone of the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(a)` and
`Φ λ y ∈ W^s_{X₁}(b)` spans the tangent space `hX₀.parametrizedPairTangent hX₁ Φ a b z`. -/
theorem span_mtangentConeAt_univ_prod_unstableSet_inter_preimage_stableSet
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    (htr : (((⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤) :
    Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
        (univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b) z) =
      hX₀.parametrizedPairTangent hX₁ Φ a b z := by
  set A := univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hzA : z ∈ A := ⟨⟨mem_univ _, hzu⟩, hzs⟩
  -- The projection to `M` and the family carry tangent vectors of `A` into the tangent spaces of
  -- `W^u_{X₀}(a)` and of `W^s_{X₁}(b)`.
  have hle : Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E)) A z) ≤
      hX₀.parametrizedPairTangent hX₁ Φ a b z := by
    refine Submodule.span_le.2 fun v hv ↦ mem_parametrizedPairTangent.2 ⟨?_, ?_⟩
    · refine Submodule.subset_span (mtangentConeAt_mono ?_ _
        ((hasMFDerivAt_snd z).hasMFDerivWithinAt.mapsTo_mtangentConeAt hv))
      rintro _ ⟨w, hw, rfl⟩
      exact hw.1.2
    · have hd := ((hΦ z).mdifferentiableAt one_ne_zero).hasMFDerivAt.hasMFDerivWithinAt (s := A)
      refine Submodule.subset_span (mtangentConeAt_mono ?_ _ (hd.mapsTo_mtangentConeAt hv))
      rintro _ ⟨w, hw, rfl⟩
      exact hw.2
  -- A slice chart flattens `A` onto the tangent space, so both have the same dimension.
  obtain ⟨q, hzq, hq, hs⟩ :=
    exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet hX₀ hf₀ hΦ hz htr
  -- Read `ℝ × M` as a manifold modelled on the vector space `ℝ × E`, as
  -- `IsSliceChart.finrank_span_mtangentConeAt` needs.
  let _ : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  have : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := by
    rw [modelWithCornersSelf_prod]; exact (inferInstance : IsManifold (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M))
  rw [← modelWithCornersSelf_prod] at hq
  have hdim := hs.finrank_span_mtangentConeAt one_ne_zero hq
    (Submodule.isClosed_of_finiteDimensional _) hzq hzA
  rw [modelWithCornersSelf_prod] at hdim
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

namespace IsParametrizedMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- **The parametrized intersection away from its edges is a manifold.** For a Morse–Smale family
with `(λ, y) ↦ Φ λ y` of class `C¹`, the points of the parametrized intersection from `a` to `b`
with `0 < λ < 1` form, if there are any, a `C¹` manifold modelled on a subspace of dimension
`ind a - ind b + 1`, with a `C¹` inclusion into `ℝ × M`. -/
theorem exists_parametrizedPairSlice_fst_mem_Ioo_isManifold
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hne : {z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b | z.1 ∈ Ioo 0 1}.Nonempty) :
    ∃ L : Submodule ℝ (ℝ × E),
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
      ∃ C : ChartedSpace L ↥{z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b | z.1 ∈ Ioo 0 1}, letI := C
        IsManifold 𝓘(ℝ, L) 1 ↥{z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b | z.1 ∈ Ioo 0 1} ∧
        ContMDiff 𝓘(ℝ, L) (𝓘(ℝ).prod 𝓘(ℝ, E)) 1
          (Subtype.val : ↥{z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b | z.1 ∈ Ioo 0 1} → ℝ × M) := by
  obtain ⟨z₀, hz₀, -⟩ := hne
  refine ⟨_, hX₀.finrank_parametrizedPairTangent_add_manifoldMorseIndex hf₀ hz₀
    (h.map_sup_span_mtangentConeAt_eq_top hz₀),
    exists_isManifold_of_finrankSubspaceCharts fun z hz ↦ ?_⟩
  -- Restrict a slice chart of the unrestricted parametrized set to the open slab `0 < λ < 1`.
  obtain ⟨q, hzq, hq, hs⟩ :=
    hX₀.exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet hf₀ hΦ hz.1
      (h.map_sup_span_mtangentConeAt_eq_top hz.1)
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set M)) := isOpen_Ioo.prod isOpen_univ
  have hq' := restr_mem_maximalAtlas (contDiffGroupoid 1 (𝓘(ℝ).prod 𝓘(ℝ, E))) hq hO
  refine ⟨q.restr (Ioo 0 1 ×ˢ univ), hX₀.parametrizedPairTangent hX₁ Φ a b z, ?_,
    fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, ?_⟩
  · rw [q.restr_source' _ hO]
    exact ⟨hzq, hz.2, mem_univ _⟩
  · have := contMDiffAt_of_mem_maximalAtlas hq' hw
    rwa [← modelWithCornersSelf_prod] at this
  · have := contMDiffAt_symm_of_mem_maximalAtlas hq' hw
    rwa [← modelWithCornersSelf_prod] at this
  · rw [q.restr_source' _ hO] at hw
    rw [OpenPartialHomeomorph.restr_apply, ← SetLike.mem_coe, ← hs.mem_iff hw.1]
    simp only [mem_ofPred_eq, mem_parametrizedPairSlice, mem_inter_iff, mem_prod, mem_univ,
      true_and, mem_preimage]
    exact ⟨fun hw' ↦ hw'.1.2, fun hw' ↦ ⟨⟨Ioo_subset_Icc_self hw.2.1, hw'⟩, hw.2.1⟩⟩
  · have h₀ := hX₀.finrank_parametrizedPairTangent_add_manifoldMorseIndex hf₀ hz₀
      (h.map_sup_span_mtangentConeAt_eq_top hz₀)
    have h₁ := hX₀.finrank_parametrizedPairTangent_add_manifoldMorseIndex hf₀ hz.1
      (h.map_sup_span_mtangentConeAt_eq_top hz.1)
    omega

end IsParametrizedMorseSmalePair

/-- At an edge point where the slice pair is transverse, the tangent space of a one-dimensional
parametrized intersection meets the slice `λ = const` only in `0`: the derivative of
`y ↦ Φ λ y`, followed by the quotient by `T W^s(b)`, is onto from `T W^u(a)`, between spaces of
the same dimension, hence injective. -/
private theorem eq_zero_of_mem_parametrizedPairTangent_of_fst_eq_zero
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    (hslice : (((⊥ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤)
    {v : ℝ × E} (hv : v ∈ hX₀.parametrizedPairTangent hX₁ Φ a b z) (hv₁ : v.1 = 0) : v = 0 := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  set W := (⊥ : Submodule ℝ ℝ).prod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))
  set S := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (E ⧸ S) := by
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_bot, zero_add,
      hX₀.finrank_span_mtangentConeAt_unstableSet hf₀ hzu,
      hX₁.finrank_quotient_span_mtangentConeAt_stableSet hzs, hind]
  rw [mem_parametrizedPairTangent] at hv
  exact Submodule.eq_zero_of_map_sup_eq_top_of_finrank_eq (d := d) hslice hdim
    (Submodule.mem_prod.2 ⟨(Submodule.mem_bot ℝ).2 hv₁, hv.1⟩) hv.2

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The inverse of a chart `q` of the maximal atlas of `ℝ × M`, read on the model vector space
`ℝ × E`, is `C¹` on the target of `q`, with injective derivative. These are
`contMDiffAt_symm_of_mem_maximalAtlas` and `TauCeti.isInvertible_mfderiv_chart_symm`, read across
`𝓘(ℝ, ℝ × E) = 𝓘(ℝ).prod 𝓘(ℝ, E)`. -/
private theorem contMDiffAt_and_injective_mfderiv_symm {q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)}
    (hq : q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M)) {x : ℝ × E}
    (hx : x ∈ q.target) :
    ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 q.symm x ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm x) := by
  have h₁ : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 q.symm x := by
    have h := contMDiffAt_symm_of_mem_maximalAtlas hq hx
    -- Only the source model is rewritten: `q⁻¹` is read on the vector space `ℝ × E`.
    nth_rw 1 [← modelWithCornersSelf_prod] at h
    exact h
  refine ⟨h₁, ?_⟩
  -- Read `ℝ × M` as a manifold modelled on the vector space `ℝ × E`, where
  -- `isInvertible_mfderiv_chart_symm` applies.
  let _ : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  rw [← modelWithCornersSelf_prod] at hq ⊢
  exact (isInvertible_mfderiv_chart_symm hq hx).injective

/-- The derivative of the inverse of a slice chart of the unrestricted parametrized set carries
the model slice into the tangent space of the parametrized intersection: the second component of
`q⁻¹` stays in `W^u_{X₀}(a)` and its image under `Φ` in `W^s_{X₁}(b)`. -/
private theorem mfderiv_symm_mem_parametrizedPairTangent {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    {q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)}
    (hq : q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M)) (hzq : z ∈ q.source)
    (hzA : z ∈ univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b)
    (hs : IsSliceChart q (hX₀.parametrizedPairTangent hX₁ Φ a b z : Set (ℝ × E))
      (univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b)) {v : ℝ × E}
    (hv : v ∈ hX₀.parametrizedPairTangent hX₁ Φ a b z) :
    mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm (q z) v ∈
      hX₀.parametrizedPairTangent hX₁ Φ a b z := by
  set K := hX₀.parametrizedPairTangent hX₁ Φ a b z
  have hx₀t : q z ∈ q.target := q.map_source hzq
  have hzx : q.symm (q z) = z := q.left_inv hzq
  have hD := ((contMDiffAt_and_injective_mfderiv_symm hq hx₀t).1.mdifferentiableAt
    one_ne_zero).hasMFDerivAt
  -- `v` is tangent to the slice `K ∩ q.target`, which `q⁻¹` maps into the parametrized set.
  have hcone : v ∈ mtangentConeAt 𝓘(ℝ, ℝ × E) ((K : Set (ℝ × E)) ∩ q.target) (q z) := by
    rw [mtangentConeAt_eq_tangentConeAt, tangentConeAt_inter_nhds (q.open_target.mem_nhds hx₀t),
      K.tangentConeAt_eq K.isClosed_of_finiteDimensional ((hs.mem_iff hzq).1 hzA)]
    exact hv
  have hA : q.symm '' ((K : Set (ℝ × E)) ∩ q.target) ⊆
      univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b := by
    rintro _ ⟨x, ⟨hxK, hxt⟩, rfl⟩
    exact (hs.mem_iff (q.map_target hxt)).2 (by rwa [q.right_inv hxt])
  -- A map `f` sending the parametrized set into `T` carries `d(q⁻¹) v` into the tangent space of
  -- `T`.
  have key (f : ℝ × M → M) (f' : ℝ × E →L[ℝ] E)
      (hf : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) f z f') {T : Set M}
      (hT : ∀ w ∈ univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b, f w ∈ T) :
      f' (mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm (q z) v) ∈
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) T (f z)) := by
    rw [← hzx] at hf
    have h₁ := ((hf.comp (q z) hD).hasMFDerivWithinAt
      (s := (K : Set (ℝ × E)) ∩ q.target)).mapsTo_mtangentConeAt hcone
    simp only [comp_apply, hzx] at h₁
    refine Submodule.subset_span (mtangentConeAt_mono ?_ _ h₁)
    rintro _ ⟨x, hx, rfl⟩
    exact hT _ (hA ⟨x, hx, rfl⟩)
  exact mem_parametrizedPairTangent.2 ⟨key Prod.snd _ (hasMFDerivAt_snd z) fun w hw ↦ hw.1.2,
    key (uncurry Φ) _ (hΦ.mdifferentiableAt one_ne_zero).hasMFDerivAt fun w hw ↦ hw.2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Along a line `t ↦ x + t • w` of the model space, read through the inverse of a chart `q` of
`ℝ × M`, the parameter `λ`, rescaled to `g t = κ (λ(t) - λ(0))` with `g'(0) = 1`, is on a small
interval `(-ε, ε)` nonnegative exactly for `t ≥ 0`, and below `1`. -/
private theorem exists_pos_forall_nonneg_iff {q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)}
    (hq : q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M)) {x w : ℝ × E}
    (hx : x ∈ q.target) {κ : ℝ}
    (hκ : κ * (mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm x w).1 = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (-ε) ε, x + t • w ∈ q.target ∧
      (0 ≤ κ * ((q.symm (x + t • w)).1 - (q.symm x).1) ↔ 0 ≤ t) ∧
        κ * ((q.symm (x + t • w)).1 - (q.symm x).1) < 1 := by
  set J := (fun t : ℝ ↦ x + t • w) ⁻¹' q.target
  set g : ℝ → ℝ := fun t ↦ κ * ((q.symm (x + t • w)).1 - (q.symm x).1)
  have hJ : IsOpen J := q.open_target.preimage (by fun_prop)
  have h0J : (0 : ℝ) ∈ J := by simpa [J] using hx
  -- The derivative of `g` at `0` is `κ (d(q⁻¹) w).1 = 1`.
  have hg0 : HasDerivAt g 1 0 := by
    have hℓ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × E) (fun t : ℝ ↦ x + t • w) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
      hasMFDerivAt_iff_hasFDerivAt.2 (((1 : ℝ →L[ℝ] ℝ).smulRight w).hasFDerivAt.const_add x)
    have hD : HasMFDerivAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm (x + (0 : ℝ) • w)
        (mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm x) := by
      rw [zero_smul, add_zero]
      exact ((contMDiffAt_and_injective_mfderiv_symm hq hx).1.mdifferentiableAt
        one_ne_zero).hasMFDerivAt
    -- The derivative of `q⁻¹`, as a linear map of the model space `ℝ × E`.
    set D : (ℝ × E) →L[ℝ] (ℝ × E) := mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm x
    have h₂ : HasFDerivAt (fun t : ℝ ↦ (q.symm (x + t • w)).1)
        ((ContinuousLinearMap.fst ℝ ℝ E).comp (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight w))) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((hasMFDerivAt_fst _).comp 0 (hD.comp 0 hℓ))
    refine ((h₂.hasDerivAt.sub_const _).const_mul κ).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul, ContinuousLinearMap.coe_fst']
    exact hκ
  have hg00 : g 0 = 0 := by simp [g]
  -- So `g` has the sign of `t` near `0`, and is below `1` there.
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ J ∧ SignType.sign (g t) = SignType.sign (t - 0) ∧ g t < 1 :=
    (hJ.eventually_mem h0J).and
      ((eventually_nhdsWithin_sign_eq_of_deriv_pos (by rw [hg0.deriv]; exact one_pos) hg00).and
        (hg0.continuousAt.eventually (gt_mem_nhds (by rw [hg00]; exact one_pos))))
  obtain ⟨ε, hε, hεJ⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  obtain ⟨htJ, hsign, hg1⟩ := hεJ t (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
  rw [sub_zero] at hsign
  exact ⟨htJ, by rw [← sign_nonneg_iff, hsign, sign_nonneg_iff], hg1⟩

/-- **The edges of a one-dimensional parametrized intersection are endpoints.** Let
`(λ, y) ↦ Φ λ y` be of class `C¹` and `ind a = ind b`, so that the parametrized intersection from
`a` to `b` is one-dimensional at its transverse points. Let `z = (λ, y)` be one of its points on an
edge, `λ = 0` or `λ = 1`, at which the pair at the parameter `λ` is transverse: the derivative of
`y ↦ Φ λ y` carries `T_y W^u_{X₀}(a)` onto a subspace which, with `T W^s_{X₁}(b)`, spans the
tangent space of `M`. Then `z` has a neighbourhood in the parametrized intersection homeomorphic to
a half-open interval `[0, δ)`, with `z` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_edge (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) (hedge : z.1 = 0 ∨ z.1 = 1)
    (hslice : (((⊥ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤) :
    ∃ (N : Set (ℝ × M)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : ℝ × M) = z ∧ N ⊆ hX₀.parametrizedPairSlice hX₁ Φ a b ∧
        N ∈ 𝓝[hX₀.parametrizedPairSlice hX₁ Φ a b] z := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  -- Transversality of the pair at the parameter `λ` gives transversality of the family at `z`.
  have htr := top_unique (hslice.symm.le.trans (sup_le_sup_right
    (Submodule.map_mono (Submodule.prod_mono (bot_le : ⊥ ≤ (⊤ : Submodule ℝ ℝ)) le_rfl)) _))
  set K := hX₀.parametrizedPairTangent hX₁ Φ a b z
  have hK : Module.finrank ℝ K = 1 := Nat.add_right_cancel <|
    (hX₀.finrank_parametrizedPairTangent_add_manifoldMorseIndex hf₀ hz htr).trans
      (by rw [hind, add_comm])
  -- A chart `q` flattens the unrestricted parametrized set onto the line `K` near `z`.
  obtain ⟨q, hzq, hq, hs⟩ :=
    hX₀.exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet hf₀ hΦ hz htr
  have hzA : z ∈ univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b :=
    ⟨⟨mem_univ _, hzu⟩, hzs⟩
  have hx₀K : q z ∈ K := (hs.mem_iff hzq).1 hzA
  -- `d(q⁻¹)` is injective and carries `K` into `K`, which meets the slice `λ = const` only in `0`;
  -- so `K` has a vector `w` along which `λ` moves at the rate `κ = 1 - 2 λ`, which is `±1`.
  set D : (ℝ × E) →L[ℝ] (ℝ × E) := mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm (q z)
  have hD := (contMDiffAt_and_injective_mfderiv_symm hq (q.map_source hzq)).2
  obtain ⟨w₀, hw₀K, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K) fun hb ↦
    one_ne_zero (hK.symm.trans (Submodule.finrank_eq_zero.2 hb))
  have hDw₀ : (D w₀).1 ≠ 0 := fun h0 ↦ hw₀ (hD
    ((eq_zero_of_mem_parametrizedPairTangent_of_fst_eq_zero hf₀ hind hz hslice
      (mfderiv_symm_mem_parametrizedPairTangent hΦ hq hzq hzA hs hw₀K) h0).trans
        (map_zero D).symm))
  set κ : ℝ := 1 - 2 * z.1
  have hκ : κ * κ = 1 := by rcases hedge with h0 | h0 <;> norm_num [κ, h0]
  set w := (κ / (D w₀).1) • w₀
  have hwK : w ∈ K := K.smul_mem _ hw₀K
  have hDw : κ * (D w).1 = 1 := by
    rw [map_smul, Prod.smul_fst, smul_eq_mul, div_mul_cancel₀ _ hDw₀, hκ]
  have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hDw
  obtain ⟨ε, hε, hεt⟩ := exists_pos_forall_nonneg_iff hq (q.map_source hzq) hDw
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw
  refine exists_homeomorph_Ico_of_line hzq hφ hε (fun t ht ↦ ⟨(hεt t ht).1, ?_⟩) fun y hyP hys ↦ ?_
  · -- On the line the parametrized set is the unrestricted one, cut by `0 ≤ λ ≤ 1`.
    have hA := (hs.mem_iff (q.map_target (hεt t ht).1)).2
      (by rw [q.right_inv (hεt t ht).1]; exact K.add_mem hx₀K (K.smul_mem t hwK))
    have h₁ := (hεt t ht).2.2
    rw [← (hεt t ht).2.1, q.left_inv hzq, mem_parametrizedPairSlice, mem_Icc]
    rw [q.left_inv hzq] at h₁
    set l := (q.symm (q z + t • w)).1
    have key : κ * (l - z.1) = l ∨ κ * (l - z.1) = 1 - l := by
      rcases hedge with h0 | h0 <;> simp only [κ, h0] <;> [left; right] <;> ring
    constructor
    · rintro ⟨⟨hl0, hl1⟩, -⟩
      rcases key with k | k <;> rw [k] <;> linarith
    · intro h₂
      refine ⟨⟨?_, ?_⟩, hA.1.2, hA.2⟩ <;> rcases key with k | k <;> rw [k] at h₁ h₂ <;> linarith
  · -- A point of the parametrized set in the source of `q` lies on the line `q z + K = q z + ℝ w`.
    obtain ⟨-, hyu, hys'⟩ := mem_parametrizedPairSlice.1 hyP
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨w, hwK⟩ : K) (by simpa using hw)).1 hK
        ⟨q y - q z, K.sub_mem ((hs.mem_iff hys).1 ⟨⟨mem_univ _, hyu⟩, hys'⟩) hx₀K⟩
    have ht' : t • w = q y - q z := by simpa using congrArg Subtype.val ht
    exact ⟨t, by rw [ht', add_sub_cancel]⟩

/-! ### Rigid points: the parameter as a function of the point -/

namespace IsParametrizedMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- **The derivative at a rigid point.** Let `ψ` be a slice chart of `W^s_{X₁}(b)` at `Φ z` and
`P` a surjection whose kernel is its model subspace. At a point `z` of the parametrized
intersection from `a` to `b` of a Morse–Smale family, with `ind b = ind a + 1`, the derivative
`P ∘ dψ ∘ dΦ` of the normal coordinates `P ∘ ψ ∘ Φ` is onto, and injective on `ℝ × T W^u(a)`. -/
private theorem surjective_and_eq_zero_of_rigid (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    {ψ : OpenPartialHomeomorph M E} {L : Submodule ℝ E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hzψ : Φ z.1 z.2 ∈ ψ.source)
    (hs : IsSliceChart ψ (L : Set E) (hX₁.flow.stableSet b)) {C : Type*} [AddCommGroup C]
    [Module ℝ C] {P : E →ₗ[ℝ] C} (hP : Surjective P) (hPL : LinearMap.ker P = L) :
    Surjective ((P ∘ₗ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (Φ z.1 z.2)).toLinearMap) ∘ₗ
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap) ∧
      ∀ v ∈ (⊤ : Submodule ℝ ℝ).prod
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2)),
        ((P ∘ₗ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (Φ z.1 z.2)).toLinearMap) ∘ₗ
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap) v = 0 → v = 0 := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  set W := (⊤ : Submodule ℝ ℝ).prod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))
  set S := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap
  obtain ⟨hrange, -, hker⟩ :=
    range_eq_top_and_sup_ker_eq_top_of_isSliceChart hz (h.map_sup_span_mtangentConeAt_eq_top hz)
      hψ hzψ hs hP hPL
  refine ⟨LinearMap.range_eq_top.1 hrange, fun v hvW hv ↦ ?_⟩
  -- The derivative followed by the quotient by `T W^s(b)` is onto from `ℝ × T W^u(a)`, between
  -- spaces of the same dimension `1 + ind a = ind b`.
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (E ⧸ S) := by
    rw [hX₀.finrank_prod_span_mtangentConeAt_unstableSet hf₀ hzu,
      hX₁.finrank_quotient_span_mtangentConeAt_stableSet hzs, hab, add_comm]
  have hv' : v ∈ S.comap d := hker ▸ hv
  exact Submodule.eq_zero_of_map_sup_eq_top_of_finrank_eq (d := d)
    (h.map_sup_span_mtangentConeAt_eq_top hz) hdim hvW hv'

/-- **Normal coordinates of `W^s(b)` along the family at a rigid point.** At a point `(s₀, y₀)` of
the parametrized intersection from `a` to `b` of a Morse–Smale family, with `ind b = ind a + 1`,
there are a space `C` of dimension `ind b`, an open set `O ∋ (s₀, χ y₀)` of `ℝ × E`, for `χ` the
extended chart at `y₀`, and a smooth map `H : O → C` such that for `w ∈ O`, `H w = 0` exactly when
`Φ w.1 (χ⁻¹ w.2) ∈ W^s_{X₁}(b)`. Its derivative `A` at `(s₀, χ y₀)` is onto, and injective on
`ℝ × T W^u_{X₀}(a)`. -/
private theorem exists_normalCoord_of_rigid (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1) {s₀ : ℝ}
    {y₀ : M} (hz : (s₀, y₀) ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) :
    ∃ (C : Submodule ℝ E) (H : ℝ × E → C) (O : Set (ℝ × E)) (A : ℝ × E →L[ℝ] C),
      IsOpen O ∧ (s₀, extChartAt 𝓘(ℝ, E) y₀ y₀) ∈ O ∧ ContDiffOn ℝ ∞ H O ∧
      HasFDerivAt H A (s₀, extChartAt 𝓘(ℝ, E) y₀ y₀) ∧ Surjective A ∧
      (∀ v ∈ (⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y₀)), A v = 0 → v = 0) ∧
      Module.finrank ℝ C = manifoldMorseIndex 𝓘(ℝ, E) f₁ b ∧
      ∀ w ∈ O, w.2 ∈ (extChartAt 𝓘(ℝ, E) y₀).target ∧
        (H w = 0 ↔ Φ w.1 ((extChartAt 𝓘(ℝ, E) y₀).symm w.2) ∈ hX₁.flow.stableSet b) := by
  obtain ⟨-, -, hys⟩ := mem_parametrizedPairSlice.1 hz
  -- Near `Φ s₀ y₀`, `W^s(b)` is the zero set of the normal coordinates `P ∘ ψ` of a slice chart.
  obtain ⟨L₂, ψ, hL₂, hyψ, hψ, hs₂⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hys) hys
  obtain ⟨C, hC⟩ := L₂.exists_isCompl
  set P : E →ₗ[ℝ] C := C.projectionOnto L₂ hC.symm
  obtain ⟨hOH, hH, hHd⟩ :=
    isOpen_and_contDiffOn_and_hasFDerivAt_chart_comp_extChartAt_symm (by simp) hΦ hψ hyψ
      P.toContinuousLinearMap
  obtain ⟨hAs, hAi⟩ := surjective_and_eq_zero_of_rigid h hf₀ hab hz
    (IsManifold.maximalAtlas_subset_of_le (by simp) hψ) hyψ hs₂
    (Submodule.projectionOnto_surjective hC.symm) (Submodule.ker_projectionOnto hC.symm)
  refine ⟨C, _, _, _, hOH, ⟨mem_extChartAt_target y₀, by simpa using hyψ⟩, hH, hHd, hAs, hAi,
    by have := Submodule.finrank_add_eq_of_isCompl hC; omega, fun w hw ↦ ⟨hw.1, ?_⟩⟩
  rw [hs₂.mem_iff hw.2, ← Submodule.ker_projectionOnto hC.symm, SetLike.mem_coe, LinearMap.mem_ker]
  simp [P]

/-- **Near a rigid point, the parameter is a function of the point.** Let the family be
Morse–Smale with `(λ, y) ↦ Φ λ y` smooth, and `z = (λ₀, y₀)` a point of the parametrized
intersection from `a` to `b` with `ind b = ind a + 1`, so that the intersection is rigid there.
Then near `z` the pairs `(λ, y)` with `Φ λ y ∈ W^s_{X₁}(b)` form the graph of a function `Λ` over
a set `Z ∋ y₀` of `M` which a chart of the maximal atlas flattens onto a subspace of dimension
`n - ind a`, transverse to `W^u_{X₀}(a)` at `y₀`; `Λ` is continuous on `Z`, with `Λ y₀ = λ₀` and
values in any prescribed neighbourhood `O` of `λ₀`.

So `Z` is the set swept near `y₀` by the preimages `(Φ λ)⁻¹ (W^s_{X₁}(b))`, `λ` near `λ₀`: it has
one dimension more than each of them, and transversality of the family at `z` is transversality
of `Z` to `W^u_{X₀}(a)`. -/
theorem exists_isSliceChart_graph (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) {O : Set ℝ} (hO : O ∈ 𝓝 z.1) :
    ∃ (Λ : M → ℝ) (Z : Set M) (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧ IsSliceChart φ (L : Set E) Z ∧
      z.2 ∈ φ.source ∧ z.2 ∈ Z ∧
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f₀ a = Module.finrank ℝ E ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z z.2) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2) = ⊤ ∧
      ContinuousOn Λ Z ∧ Λ z.2 = z.1 ∧
      (∀ y ∈ Z, Λ y ∈ O ∧ Φ (Λ y) y ∈ hX₁.flow.stableSet b) ∧
      ∀ᶠ w in 𝓝 z, Φ w.1 w.2 ∈ hX₁.flow.stableSet b → w.2 ∈ Z ∧ Λ w.2 = w.1 := by
  obtain ⟨s₀, y₀⟩ := z
  obtain ⟨-, hyu, hys⟩ := mem_parametrizedPairSlice.1 hz
  set χ := extChartAt 𝓘(ℝ, E) y₀
  -- `W^s(b)` read along the family is the zero set of `H`; solve `ℓ ∘ H = 0` for the parameter.
  obtain ⟨C, H, OH, A, hOH, hw₀, hH, hHd, hAs, hAi, hC, hHs⟩ :=
    exists_normalCoord_of_rigid h hf₀ hΦ hab hz
  obtain ⟨ℓ, C', Q, hℓ, hQℓ, hrange, hdisj, hK⟩ :=
    A.exists_range_comp_prod_eq_top_and_disjoint_ker hAs hAi
  have hH₀ : H (s₀, χ y₀) = 0 := (hHs _ hw₀).2.2 (by simpa [χ] using hys)
  obtain ⟨Λc, V, hV, hu₀V, hΛc, hΛc₀, hΛcd, hVg, hVuniq⟩ :=
    hH.exists_isOpen_contDiffOn_implicitParameter hOH hw₀ (by simp) hHd hH₀ ℓ hℓ
  -- Keep the points with parameter in `O`; the remaining coordinates `Q ∘ H` cut out `Z`.
  set Vt := V ∩ Λc ⁻¹' interior O
  have hVt : IsOpen Vt := hΛc.continuousOn.isOpen_inter_preimage hV isOpen_interior
  have hu₀Vt : χ y₀ ∈ Vt :=
    ⟨hu₀V, by rw [mem_preimage, hΛc₀]; exact mem_interior_iff_mem_nhds.2 hO⟩
  have hGd : HasFDerivAt (fun u ↦ Q (H (Λc u, u)))
      (Q ∘L A ∘L (-(ℓ ∘L A ∘L .inr ℝ ℝ E)).prod (.id ℝ E)) (χ y₀) := by
    have hHd' : HasFDerivAt H A (Λc (χ y₀), χ y₀) := by rw [hΛc₀]; exact hHd
    exact Q.hasFDerivAt.comp _ (HasFDerivAt.comp (f := fun u ↦ (Λc u, u)) _ hHd'
      (hΛcd.prodMk (hasFDerivAt_id _)))
  have hG₀ : Q (H (Λc (χ y₀), χ y₀)) = 0 := by rw [hΛc₀, hH₀, map_zero]
  obtain ⟨φ, hφ, hyφ, hcut, hspan⟩ := exists_isSliceChart_chart_inter_preimage_zero (by simp) hVt
    hu₀Vt (Q.contDiff.comp_contDiffOn ((hH.comp (hΛc.prodMk contDiffOn_id) fun x hx ↦
      (hVg x hx).1).mono inter_subset_left)) hGd hG₀ hrange
    (.of_finiteDimensional_quotient (Submodule.isClosed_of_finiteDimensional _))
  -- `Z` has dimension `n + 1 - ind b = n - ind a`, by `hK`.
  refine ⟨fun y ↦ Λc (χ y), _, _, φ, hφ, hcut, hyφ, ⟨⟨mem_extChartAt_source y₀, hu₀Vt⟩, hG₀⟩,
    by omega, ?_, (hΛc.continuousOn.mono fun u (hu : u ∈ Vt) ↦ hu.1).comp
      ((continuousOn_extChartAt y₀).mono fun y hy ↦ hy.1.1) fun y hy ↦ hy.1.2, hΛc₀, ?_, ?_⟩
  · rw [hspan]
    refine Submodule.eq_top_of_disjoint _ _ ?_ hdisj
    rw [hX₀.finrank_span_mtangentConeAt_unstableSet hf₀ hyu]
    omega
  · -- On `Z`, `H (Λc (χ y), χ y)` is killed by `Q` and by `ℓ`, so it vanishes.
    rintro y ⟨⟨hyχ, hyV, hyO⟩, hy0⟩
    have hy := (hHs _ (hVg _ hyV).1).2.1 (hQℓ _ hy0 (hVg _ hyV).2)
    rw [χ.left_inv hyχ] at hy
    exact ⟨interior_subset hyO, hy⟩
  · -- Near `(s₀, y₀)`, a pair `w` with `Φ w ∈ W^s(b)` has `H = 0`, so `w.1 = Λc (χ w.2)`.
    have hκ : ContinuousAt (fun w : ℝ × M ↦ (w.1, χ w.2)) (s₀, y₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (s₀, y₀))
        (continuousAt_extChartAt (I := 𝓘(ℝ, E)) y₀) continuousAt_snd)
    filter_upwards [hκ.tendsto.eventually hVuniq, hκ.preimage_mem_nhds (hOH.mem_nhds hw₀),
      continuousAt_snd.preimage_mem_nhds ((continuousOn_extChartAt y₀).isOpen_inter_preimage
        (isOpen_extChartAt_source y₀) hVt |>.mem_nhds ⟨mem_extChartAt_source y₀, hu₀Vt⟩)]
      with w hwΛ hwO hwU hws
    have hH0 : H (w.1, χ w.2) = 0 := (hHs _ hwO).2.2 (by rwa [χ.left_inv hwU.1])
    have hw₁ : w.1 = Λc (χ w.2) := hwΛ (by simp [hH0])
    have hG0 : Q (H (Λc (χ w.2), χ w.2)) = 0 := by rw [← hw₁, hH0, map_zero]
    exact ⟨⟨hwU, hG0⟩, hw₁.symm⟩

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
