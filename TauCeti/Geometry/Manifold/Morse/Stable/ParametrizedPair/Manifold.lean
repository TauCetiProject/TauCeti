/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic

/-!
# One-dimensional parametrized intersections are manifolds with boundary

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
  dimension `ind a - ind b + 1`
  (`IsParametrizedMorseSmalePair.finrank_parametrizedPairTangent_add`).
* **Slice charts.** Near each point `z` of the parametrized intersection, the set of pairs
  `(λ, y)` with `y ∈ W^u_{X₀}(a)` and `Φ λ y ∈ W^s_{X₁}(b)`, with `λ` unrestricted, is flattened
  onto this tangent space by a chart of the maximal atlas of `ℝ × M`
  (`IsParametrizedMorseSmalePair.exists_isSliceChart`). It is the cut of `ℝ × W^u_{X₀}(a)` by the
  zero set of the normal coordinates of `W^s_{X₁}(b)` read along `(λ, y) ↦ Φ λ y`, and the
  Morse–Smale condition of the family makes this cut transverse
  (`TauCeti.exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top`).
* **Away from the edges** the points with `0 < λ < 1` therefore form a `C¹` manifold of dimension
  `ind a - ind b + 1` (`IsParametrizedMorseSmalePair.exists_isManifold`).
* **The edges.** When `ind a = ind b` the intersection is one-dimensional. At a point `z` with
  `λ = 0` or `λ = 1` at which the pair `(X₀, Φ λ)` is transverse, the tangent line meets the slice
  `λ = const` only in `0`, so along it `λ` moves at a nonzero rate and is a coordinate of the
  intersection near `z`. Cutting by `0 ≤ λ ≤ 1` leaves a half-open arc: `z` has a neighbourhood in
  the parametrized intersection homeomorphic to `[0, δ)`, with `z` corresponding to `0`
  (`IsParametrizedMorseSmalePair.exists_homeomorph_Ico`).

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
* `IsParametrizedMorseSmalePair.finrank_parametrizedPairTangent_add`: its dimension.
* `IsParametrizedMorseSmalePair.exists_isSliceChart`: slice charts of the parametrized set.
* `IsParametrizedMorseSmalePair.exists_isManifold`: away from the edges the parametrized
  intersection is a manifold.
* `IsParametrizedMorseSmalePair.exists_homeomorph_Ico`: transverse edge points of a
  one-dimensional parametrized intersection are endpoints.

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
`(λ, y) ↦ Φ λ y` is tangent to `W^s_{X₁}(b)`. For a Morse–Smale family it is the tangent space of
the parametrized intersection from `a` to `b` at its points
(`IsParametrizedMorseSmalePair.exists_isSliceChart`). -/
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

namespace IsParametrizedMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- **The dimension of a parametrized intersection.** For a Morse–Smale family, at a point of the
parametrized intersection from `a` to `b`, its tangent space has dimension `ind a - ind b + 1`, one
more than for a single pair. -/
theorem finrank_parametrizedPairTangent_add (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) :
    Module.finrank ℝ (hX₀.parametrizedPairTangent hX₁ Φ a b z) +
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hS := hX₁.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex hzs
  set W := (⊤ : Submodule ℝ ℝ).prod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))
  set S := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap
  -- The tangent space is the kernel of the onto map `W → E ⧸ S` induced by the derivative.
  set g : W →ₗ[ℝ] E ⧸ S := S.mkQ ∘ₗ d ∘ₗ W.subtype
  have hg : LinearMap.range g = ⊤ :=
    LinearMap.range_eq_top.2 (h.surjective_mkQ_comp_mfderiv_comp_subtype hz)
  have hker : (LinearMap.ker g).map W.subtype = hX₀.parametrizedPairTangent hX₁ Φ a b z := by
    have hkerg : LinearMap.ker g = (S.comap d).comap W.subtype := by
      ext v
      simp [g, Submodule.Quotient.mk_eq_zero]
    rw [hkerg, Submodule.map_comap_subtype, parametrizedPairTangent_def]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hg, finrank_top, ← Submodule.finrank_map_subtype_eq, hker] at hrn
  have hW : Module.finrank ℝ W = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top,
      Module.finrank_self, hX₀.finrank_span_mtangentConeAt_unstableSet hf₀ hzu]
  have hQ := Submodule.finrank_quotient_add_finrank S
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

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The normal coordinates `P ∘ ψ` of a slice chart `ψ`, read along `(λ, y) ↦ Φ λ y`, are `C¹`
where defined, with derivative `P ∘ dψ ∘ dΦ`. -/
private theorem contMDiffOn_and_hasMFDerivAt_comp_uncurry {C : Type*} [NormedAddCommGroup C]
    [NormedSpace ℝ C] (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    {ψ : OpenPartialHomeomorph M E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hzψ : uncurry Φ z ∈ ψ.source) (P : E →L[ℝ] C) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, C) 1 (fun w ↦ P (ψ (uncurry Φ w)))
        (uncurry Φ ⁻¹' ψ.source) ∧
      HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, C) (fun w ↦ P (ψ (uncurry Φ w))) z
        (P.comp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (uncurry Φ z)).comp
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z))) :=
  ⟨P.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hψ).comp hΦ.contMDiffOn
      fun _ hw ↦ hw),
    P.hasMFDerivAt.comp z ((mdifferentiableAt_of_mem_maximalAtlas hψ hzψ).hasMFDerivAt.comp z
      (hΦ.mdifferentiableAt one_ne_zero).hasMFDerivAt)⟩

/-- **Transversality moves through a surjection.** If `W` maps under `d` onto a subspace which,
with the kernel of a surjective `p`, spans the middle space, then `p ∘ d` is onto, and `W` and the
kernel of `p ∘ d` span the source. -/
private theorem range_eq_top_and_sup_ker_eq_top {V V' C : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup C] [Module ℝ C] {W : Submodule ℝ V}
    {d : V →ₗ[ℝ] V'} {p : V' →ₗ[ℝ] C} (hp : Surjective p)
    (htr : W.map d ⊔ LinearMap.ker p = ⊤) :
    LinearMap.range (p ∘ₗ d) = ⊤ ∧ W ⊔ LinearMap.ker (p ∘ₗ d) = ⊤ := by
  have hW : W.map (p ∘ₗ d) = ⊤ := by
    rw [Submodule.map_comp, ← sup_bot_eq ((W.map d).map p),
      ← (LinearMap.le_ker_iff_map (f := p) (p := LinearMap.ker p)).1 le_rfl,
      ← Submodule.map_sup, htr, Submodule.map_top, LinearMap.range_eq_top.2 hp]
  refine ⟨eq_top_iff.2 (hW ▸ LinearMap.map_le_range), eq_top_iff.2 fun v _ ↦ ?_⟩
  obtain ⟨w, hw, hwv⟩ := (Submodule.mem_map (f := p ∘ₗ d)).1
    (hW ▸ Submodule.mem_top (x := (p ∘ₗ d) v))
  refine Submodule.mem_sup.2 ⟨w, hw, v - w, ?_, add_sub_cancel _ _⟩
  rw [LinearMap.mem_ker, map_sub, hwv, sub_self]

/-- **The cut is transverse.** Let `ψ` be a slice chart of `W^s_{X₁}(b)` at `Φ z` and `P` a
surjection whose kernel is its model subspace, so that `W^s_{X₁}(b)` is the zero set of `P ∘ ψ`
near `Φ z`. For a Morse–Smale family the derivative `P ∘ dψ ∘ dΦ` of `P ∘ ψ ∘ Φ` at `z` is onto,
its kernel is the preimage of the tangent space of `W^s_{X₁}(b)`, and with `ℝ × T W^u_{X₀}(a)` it
spans `ℝ × E`. -/
private theorem range_eq_top_and_sup_ker_eq_top_of_isSliceChart
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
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
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap
  set dψ : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (Φ z.1 z.2)).toLinearMap
  -- `dψ` is invertible, and the kernel of `P ∘ dψ` is the tangent space of `W^s(b)`.
  have hdψ : Surjective dψ := by
    have hinv := isInvertible_mfderiv_extend hψ hzψ
    rw [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp] at hinv
    exact hinv.surjective
  have hker : LinearMap.ker (P ∘ₗ dψ) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) := by
    rw [LinearMap.ker_comp, hPL,
      hs.span_mtangentConeAt_eq_comap one_ne_zero hψ L.isClosed_of_finiteDimensional hzψ hzs]
    -- `dψ` is this derivative, read as a linear map of the model space.
    rfl
  have htr : ((⊤ : Submodule ℝ ℝ).prod
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map d ⊔
        LinearMap.ker (P ∘ₗ dψ) = ⊤ := by
    rw [hker]
    exact h.map_sup_span_mtangentConeAt_eq_top hz
  obtain ⟨hrange, hsup⟩ := range_eq_top_and_sup_ker_eq_top
    (by rw [LinearMap.coe_comp]; exact hP.comp hdψ) htr
  have hker₂ : LinearMap.ker ((P ∘ₗ dψ) ∘ₗ d) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))).comap d := by
    rw [LinearMap.ker_comp, hker]
  rw [hker₂] at hsup
  exact ⟨hrange, hsup, hker₂⟩

/-- **Parametrized intersections are embedded submanifolds.** For a Morse–Smale family with
`(λ, y) ↦ Φ λ y` of class `C¹`, near a point `z` of the parametrized intersection from `a` to `b`, a
chart of the maximal atlas of `ℝ × M` flattens the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(a)` and
`Φ λ y ∈ W^s_{X₁}(b)`, the parameter `λ` being unrestricted, onto its tangent space
`hX₀.parametrizedPairTangent hX₁ Φ a b z`.

The set is the transverse cut of `ℝ × W^u_{X₀}(a)` by the zero set of the normal coordinates of
`W^s_{X₁}(b)` along `(λ, y) ↦ Φ λ y`. -/
theorem exists_isSliceChart (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) :
    ∃ q : OpenPartialHomeomorph (ℝ × M) (ℝ × E), z ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (hX₀.parametrizedPairTangent hX₁ Φ a b z : Set (ℝ × E))
        (univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b) := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  -- Read `ℝ × M` as a manifold modelled on the vector space `ℝ × E`, as the cutting lemma
  -- `exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top` needs.
  let _ : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  have : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := by
    have h₁ := (inferInstance : IsManifold (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M))
    rwa [← modelWithCornersSelf_prod] at h₁
  obtain ⟨L₁, q₁, hzq₁, hq₁, hs₁⟩ := exists_isSliceChart_univ_prod_unstableSet hX₀ hf₀ hzu
  rw [← modelWithCornersSelf_prod] at hq₁
  -- Near `Φ z`, `W^s(b)` is the zero set of the normal coordinates `P ∘ ψ` of a slice chart `ψ`.
  obtain ⟨L₂, ψ, -, hyψ, hψ, hs₂⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hzs) hzs
  have hψ₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (n := ∞) (by simp) hψ
  obtain ⟨C, hC⟩ := L₂.exists_isCompl
  set P : E →ₗ[ℝ] C := C.projectionOnto L₂ hC.symm
  have hU : IsOpen (uncurry Φ ⁻¹' ψ.source) := ψ.open_source.preimage hΦ.continuous
  obtain ⟨hgs, hg⟩ := contMDiffOn_and_hasMFDerivAt_comp_uncurry hΦ hψ₁ hyψ P.toContinuousLinearMap
  rw [← modelWithCornersSelf_prod] at hgs hg
  obtain ⟨hrange, hsup, hker⟩ := range_eq_top_and_sup_ker_eq_top_of_isSliceChart h hz hψ₁ hyψ hs₂
    (Submodule.projectionOnto_surjective hC.symm) (Submodule.ker_projectionOnto hC.symm)
  -- Cut `ℝ × W^u(a)` by the zero set of `g = P ∘ ψ ∘ Φ`, whose derivative is `P ∘ dψ ∘ dΦ`.
  set g : ℝ × M → C := fun w ↦ P.toContinuousLinearMap (ψ (uncurry Φ w))
  have hlin : (mvfderiv 𝓘(ℝ, ℝ × E) g z).toLinearMap =
      (P ∘ₗ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (Φ z.1 z.2)).toLinearMap) ∘ₗ
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap :=
    LinearMap.ext fun v ↦ by
      simp only [mvfderiv, hg.mfderiv]
      -- `mvfderiv` is `mfderiv` followed by the identification of the tangent spaces of `C` with
      -- `C`, which is the identity.
      rfl
  have hkerg : (mvfderiv 𝓘(ℝ, ℝ × E) g z).ker =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))).comap
        ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap) :=
    (congrArg LinearMap.ker hlin).trans hker
  have hW : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × E) (univ ×ˢ hX₀.flow.unstableSet a) z) =
      (⊤ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2)) := by
    rw [modelWithCornersSelf_prod, span_mtangentConeAt_prod (by simp) (subset_closure hzu),
      mtangentConeAt_eq_tangentConeAt, tangentConeAt_univ, Submodule.span_univ]
  have hgz : g z = 0 := (LinearMap.mem_ker (f := P)).1 (by
    rw [Submodule.ker_projectionOnto]; exact (hs₂.mem_iff hyψ).1 hzs)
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
  -- `g w` is `P (ψ (Φ w))`, with `P` read as a continuous linear map.
  rfl

/-- **The parametrized intersection away from its edges is a manifold.** For a Morse–Smale family
with `(λ, y) ↦ Φ λ y` of class `C¹`, the points of the parametrized intersection from `a` to `b`
with `0 < λ < 1` form, if there are any, a `C¹` manifold modelled on a subspace of dimension
`ind a - ind b + 1`, with a `C¹` inclusion into `ℝ × M`. -/
theorem exists_isManifold (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hne : {z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b | z.1 ∈ Ioo 0 1}.Nonempty) :
    ∃ L : Submodule ℝ (ℝ × E),
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
      ∃ C : ChartedSpace L ↥{z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b | z.1 ∈ Ioo 0 1}, letI := C
        IsManifold 𝓘(ℝ, L) 1 ↥{z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b | z.1 ∈ Ioo 0 1} ∧
        ContMDiff 𝓘(ℝ, L) (𝓘(ℝ).prod 𝓘(ℝ, E)) 1
          (Subtype.val : ↥{z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b | z.1 ∈ Ioo 0 1} → ℝ × M) := by
  obtain ⟨z₀, hz₀, -⟩ := hne
  refine ⟨_, h.finrank_parametrizedPairTangent_add hf₀ hz₀,
    exists_isManifold_of_finrankSubspaceCharts fun z hz ↦ ?_⟩
  -- Restrict a slice chart of the unrestricted parametrized set to the open slab `0 < λ < 1`.
  obtain ⟨q, hzq, hq, hs⟩ := h.exists_isSliceChart hf₀ hΦ hz.1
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
  · have h₀ := h.finrank_parametrizedPairTangent_add hf₀ hz₀
    have h₁ := h.finrank_parametrizedPairTangent_add hf₀ hz.1
    omega

/-- At an edge point where the slice pair is transverse, the tangent space of a one-dimensional
parametrized intersection meets the slice `λ = const` only in `0`: the derivative of
`y ↦ Φ λ y`, followed by the quotient by `T W^s(b)`, is onto from `T W^u(a)`, between spaces of
the same dimension, hence injective. -/
private theorem eq_zero_of_mem_parametrizedPairTangent_of_fst_eq_zero (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b)
    (hslice : (((⊥ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2)) = ⊤)
    {v : ℝ × E} (hv : v ∈ hX₀.parametrizedPairTangent hX₁ Φ a b z) (hv₁ : v.1 = 0) : v = 0 := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hS := hX₁.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex hzs
  have hu := hX₀.finrank_span_mtangentConeAt_unstableSet hf₀ hzu
  set W := (⊥ : Submodule ℝ ℝ).prod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) z.2))
  set S := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Φ z.1 z.2))
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap
  set g : W →ₗ[ℝ] E ⧸ S := S.mkQ ∘ₗ d ∘ₗ W.subtype
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (E ⧸ S) := by
    have hQ := Submodule.finrank_quotient_add_finrank S
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_bot, zero_add]
    omega
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2
    (Submodule.surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top hslice)
  rw [mem_parametrizedPairTangent] at hv
  have hvW : v ∈ W := Submodule.mem_prod.2 ⟨(Submodule.mem_bot ℝ).2 hv₁, hv.1⟩
  have hgv : g ⟨v, hvW⟩ = 0 := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hv.2
  exact congrArg Subtype.val (hinj (hgv.trans (map_zero g).symm))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The inverse of a chart `q` of the maximal atlas of `ℝ × M`, read on the model vector space
`ℝ × E`, is `C¹` on the target of `q`, with injective derivative. -/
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
  have h₂ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) 1 q (q.symm x) := by
    have h := contMDiffAt_of_mem_maximalAtlas hq (q.map_target hx)
    nth_rw 2 [← modelWithCornersSelf_prod] at h
    exact h
  -- `q ∘ q⁻¹` is the identity near `x`, so `dq ∘ d(q⁻¹)` is the identity.
  have hcomp := (h₂.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp x
    (h₁.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hid : HasMFDerivAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) (q ∘ q.symm) x (ContinuousLinearMap.id ℝ _) :=
    (hasMFDerivAt_id _).congr_of_eventuallyEq
      (Filter.mem_of_superset (q.open_target.mem_nhds hx) fun y hy ↦ q.right_inv hy)
  exact Function.LeftInverse.injective fun v ↦ congrArg (· v) (hcomp.mfderiv.symm.trans hid.mfderiv)

/-- The derivative of the inverse of a slice chart of the unrestricted parametrized set carries
the model slice into the tangent space of the parametrized intersection: the second component of
`q⁻¹` stays in `W^u_{X₀}(a)` and its image under `Φ` in `W^s_{X₁}(b)`. -/
private theorem mfderiv_symm_mem_parametrizedPairTangent
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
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
  have hΦz : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) (q.symm (q z))
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z) := by
    rw [hzx]
    exact (hΦ.mdifferentiableAt one_ne_zero).hasMFDerivAt
  refine mem_parametrizedPairTangent.2 ⟨?_, ?_⟩
  · have h₁ := (((hasMFDerivAt_snd (q.symm (q z))).comp (q z) hD).hasMFDerivWithinAt
      (s := (K : Set (ℝ × E)) ∩ q.target)).mapsTo_mtangentConeAt hcone
    simp only [comp_apply, hzx] at h₁
    refine Submodule.subset_span (mtangentConeAt_mono ?_ _ h₁)
    rintro _ ⟨x, hx, rfl⟩
    exact (hA ⟨x, hx, rfl⟩).1.2
  · have h₁ := ((hΦz.comp (q z) hD).hasMFDerivWithinAt
      (s := (K : Set (ℝ × E)) ∩ q.target)).mapsTo_mtangentConeAt hcone
    simp only [comp_apply, hzx] at h₁
    refine Submodule.subset_span (mtangentConeAt_mono ?_ _ h₁)
    rintro _ ⟨x, hx, rfl⟩
    exact (hA ⟨x, hx, rfl⟩).2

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
  have hqs (y : ℝ × E) (hy : y ∈ q.target) := (contMDiffAt_and_injective_mfderiv_symm hq hy).1
  have hgC : ContDiffOn ℝ 1 g J := fun t ht ↦
    (contDiffAt_const.mul ((contMDiffAt_iff_contDiffAt.1 (contMDiff_fst.contMDiffAt.comp t
      ((hqs _ ht).comp t ((contDiff_const.add (contDiff_id.smul contDiff_const) :
        ContDiff ℝ 1 fun t : ℝ ↦ x + t • w).contMDiff.contMDiffAt)))).sub
        contDiffAt_const)).contDiffWithinAt
  -- The derivative of `g` at `0` is `κ (d(q⁻¹) w).1 = 1`.
  have hg0 : HasDerivAt g 1 0 := by
    have hℓ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × E) (fun t : ℝ ↦ x + t • w) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
      hasMFDerivAt_iff_hasFDerivAt.2 (((1 : ℝ →L[ℝ] ℝ).smulRight w).hasFDerivAt.const_add x)
    have hD : HasMFDerivAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm (x + (0 : ℝ) • w)
        (mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm x) := by
      rw [zero_smul, add_zero]
      exact ((hqs _ hx).mdifferentiableAt one_ne_zero).hasMFDerivAt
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
  -- So `g` is strictly increasing near `0`, and below `1` there.
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ J ∧ 0 < deriv g t ∧ g t < 1 :=
    (hJ.eventually_mem h0J).and
      ((((hgC.continuousOn_deriv_of_isOpen hJ le_rfl).continuousAt (hJ.mem_nhds h0J)).eventually
        (lt_mem_nhds (by rw [hg0.deriv]; exact one_pos))).and
      ((hgC.continuousOn.continuousAt (hJ.mem_nhds h0J)).eventually
        (gt_mem_nhds (by rw [hg00]; exact one_pos))))
  obtain ⟨ε, hε, hεJ⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hI (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : t ∈ J ∧ 0 < deriv g t ∧ g t < 1 :=
    hεJ t (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
  have hmono : StrictMonoOn g (Ioo (-ε) ε) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hgC.continuousOn.mono fun t ht ↦ (hI t ht).1)
      fun t ht ↦ (hI t (interior_subset ht)).2.1
  refine ⟨ε, hε, fun t ht ↦ ⟨(hI t ht).1, ?_, (hI t ht).2.2⟩⟩
  rw [← hmono.le_iff_le ⟨neg_lt_zero.2 hε, hε⟩ ht, hg00]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **A half-open chart from a line in a chart.** Let `q` be a chart around `z` and `φ` a linear
form with `φ w = 1`. If for `|t| < ε` the line `q z + t • w` stays in the target of `q`, with its
preimage in `P` exactly for `t ≥ 0`, and `q` reads the points of `P` in its source on this line,
then `z` has a neighbourhood in `P` homeomorphic to `[0, ε)`, with `z` corresponding to `0`. -/
private theorem exists_homeomorph_Ico_of_line {Y F : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set Y} {z : Y} {q : OpenPartialHomeomorph Y F}
    (hzq : z ∈ q.source) {w : F} {φ : F →L[ℝ] ℝ} (hφ : φ w = 1) {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ t ∈ Ioo (-ε) ε, q z + t • w ∈ q.target ∧ (q.symm (q z + t • w) ∈ P ↔ 0 ≤ t))
    (hP : ∀ y ∈ P, y ∈ q.source → ∃ t : ℝ, q y = q z + t • w) :
    ∃ (N : Set Y) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = z ∧ N ⊆ P ∧ N ∈ 𝓝[P] z := by
  have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hφ
  have hIJ (t : ℝ) (ht : t ∈ Ico 0 ε) : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], ht.2⟩
  set c : ℝ → Y := fun t ↦ q.symm (q z + t • w)
  have hφc (t : ℝ) (ht' : t ∈ Ioo (-ε) ε) : φ (q (c t) - q z) = t := by
    simp [c, q.right_inv (ht t ht').1, hφ]
  have hinv (y : c '' Ico 0 ε) : φ (q y - q z) ∈ Ico 0 ε := by
    obtain ⟨s, hs, hsy⟩ := y.property
    rw [← hsy, hφc s (hIJ s hs)]
    exact hs
  have hcs (y : c '' Ico 0 ε) : (y : Y) ∈ q.source := by
    obtain ⟨s, hs, hsy⟩ := y.property
    rw [← hsy]
    exact q.map_target (ht s (hIJ s hs)).1
  let e : Ico (0 : ℝ) ε ≃ₜ c '' Ico 0 ε :=
    { toFun s := ⟨c s, mem_image_of_mem c s.property⟩
      invFun y := ⟨φ (q y - q z), hinv y⟩
      left_inv s := Subtype.ext (hφc s (hIJ s s.property))
      right_inv y := Subtype.ext (by
        obtain ⟨s, hs, hsy⟩ := y.property
        simp only [← hsy, hφc s (hIJ s hs)])
      continuous_toFun := (q.continuousOn_symm.comp_continuous (by fun_prop)
        fun s : Ico (0 : ℝ) ε ↦ (ht s (hIJ s s.property)).1).subtype_mk
          fun s : Ico (0 : ℝ) ε ↦ mem_image_of_mem c s.property
      continuous_invFun := (φ.continuous.comp ((q.continuousOn.comp_continuous
        continuous_subtypeVal hcs).sub continuous_const)).subtype_mk hinv }
  refine ⟨c '' Ico 0 ε, ε, hε, e, by simp [e, c, q.left_inv hzq], ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (ht s (hIJ s hs)).2.2 hs.1
  -- Near `z`, a point of `P` is read by `q` on the line, at a parameter in `[0, ε)`.
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨q.source ∩ q ⁻¹' Metric.ball (q z) (ε * ‖w‖),
    Filter.inter_mem (q.open_source.mem_nhds hzq) (q.continuousAt hzq
      (Metric.ball_mem_nhds _ (mul_pos hε (norm_pos_iff.2 hw)))), ?_⟩
  rintro y ⟨⟨hys, hyb⟩, hyP⟩
  obtain ⟨t, hqy⟩ := hP y hyP hys
  have htε : t ∈ Ioo (-ε) ε := by
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm, hqy, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs] at hyb
    exact abs_lt.1 ((mul_lt_mul_iff_left₀ (norm_pos_iff.2 hw)).1 hyb)
  have hyc : c t = y := by simp only [c, ← hqy, q.left_inv hys]
  refine ⟨t, ⟨(ht t htε).2.1 ?_, htε.2⟩, hyc⟩
  have hyc' : q.symm (q z + t • w) = y := hyc
  rw [hyc']
  exact hyP

/-- **The edges of a one-dimensional parametrized intersection are endpoints.** Let the family be
Morse–Smale, `(λ, y) ↦ Φ λ y` of class `C¹`, and `ind a = ind b`, so that the parametrized
intersection from `a` to `b` is one-dimensional. Let `z = (λ, y)` be one of its points on an edge,
`λ = 0` or `λ = 1`, at which the pair at the parameter `λ` is transverse: the derivative of
`y ↦ Φ λ y` carries `T_y W^u_{X₀}(a)` onto a subspace which, with `T W^s_{X₁}(b)`, spans the tangent
space of `M`. Then `z` has a neighbourhood in the parametrized intersection homeomorphic to a
half-open interval `[0, δ)`, with `z` corresponding to `0`. -/
theorem exists_homeomorph_Ico (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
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
  set K := hX₀.parametrizedPairTangent hX₁ Φ a b z
  have hK : Module.finrank ℝ K = 1 := by
    have h₁ := h.finrank_parametrizedPairTangent_add hf₀ hz
    rw [hind] at h₁
    exact Nat.add_right_cancel (h₁.trans (add_comm _ _))
  -- A chart `q` flattens the unrestricted parametrized set onto the line `K` near `z`.
  obtain ⟨q, hzq, hq, hs⟩ := h.exists_isSliceChart hf₀ hΦ hz
  have hzA : z ∈ univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b :=
    ⟨⟨mem_univ _, hzu⟩, hzs⟩
  have hx₀K : q z ∈ K := (hs.mem_iff hzq).1 hzA
  -- `d(q⁻¹)` is injective and carries `K` into `K`, which meets the slice `λ = const` only in `0`;
  -- so `K` has a vector `w` along which `λ` moves at the rate `κ = 1 - 2 λ`, which is `±1`.
  set D : (ℝ × E) →L[ℝ] (ℝ × E) := mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod 𝓘(ℝ, E)) q.symm (q z)
  have hD := (contMDiffAt_and_injective_mfderiv_symm hq (q.map_source hzq)).2
  obtain ⟨w₀, hw₀K, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K) fun hb ↦ by
    rw [hb, finrank_bot] at hK
    exact zero_ne_one hK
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

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
