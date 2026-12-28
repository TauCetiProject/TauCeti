/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.Analysis.Convex.LocalToGlobal.ExtremePoints

/-!
# Rational corners from a complete family of weights

Let `f : X → V*` be a map to the dual of a real vector space `V` of dimension `n`. Suppose that `f`
maps the neighbourhoods of a point `q` onto the neighbourhoods of `f q` in the cone
`f q + cone{-α₁, …, -αₙ}` of `n` weights `αₖ ∈ V*`, that a component `⟨f, ζ⟩` with a local minimum
at `q` is minimal there, and that no component `⟨f, ξ⟩` with `ξ ≠ 0` is constant. The moment map of
a symplectic toric manifold or orbifold has these properties at a point fixed by the torus. Then the
weights form a basis of `V*`, since the components along their common zeros are constant near `q`.
If moreover the weights are rational with respect to an integral lattice `i : N →+ V`, the image of
`f` has at `f q` a *simplicial rational corner*: near `f q` it is cut out by the inequalities
`⟨f q, i(u)⟩ ≤ ⟨y, i(u)⟩` for a set of primitive lattice vectors `u` which form a basis of `V`, and
these inequalities hold on the whole image.

This is the condition at the vertices in the characterization of rational simple polytopes
(`TauCeti.Toric.existsUnique_isRationalSimple_facetPolyhedron_eq`).

## Main results

* `TauCeti.Toric.IsIntegralLattice.exists_corner_of_map_nhds_eq`: the simplicial rational corner.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric varieties*,
  Transactions of the American Mathematical Society 349 (1997), 4201–4230.
-/

public section

open Filter Function Module Set Topology
open scoped Pointwise

namespace TauCeti

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : X → StrongDual ℝ V} {q : X}
  {α : Fin (finrank ℝ V) → StrongDual ℝ V}

/-- **The weights of a corner form a basis.** If `f` maps the neighbourhoods of `q` onto those of
`f q` in the cone of `dim V` weights, local minima at `q` of the components of `f` are global, and
only the component along `0` is constant, then the weights are the coordinates in a basis of `V`. -/
private theorem exists_basis_repr_eq_of_map_nhds_eq
    (hmap : map f (𝓝 q) = 𝓝[f q +ᵥ range (weightMomentMap α)] (f q))
    (hmin : ∀ ζ, IsLocalMin (fun p ↦ f p ζ) q → ∀ p, f q ζ ≤ f p ζ)
    (hf : ∀ ξ, (∀ p, f p ξ = f q ξ) → ξ = 0) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, ∀ ξ k, b.repr ξ k = α k ξ := by
  let Φ : V →ₗ[ℝ] Fin (finrank ℝ V) → ℝ := LinearMap.pi fun k ↦ (α k).toLinearMap
  have hle (ζ : V) (hζ : ∀ k, α k ζ = 0) (p) : f q ζ ≤ f p ζ := by
    refine hmin ζ (isLocalMin_apply_of_map_nhds_eq hmap
      (ContinuousLinearMap.apply ℝ ℝ ζ).toLinearMap ?_) p
    rintro _ ⟨z, rfl⟩
    simp [weightMomentMap_apply, hζ]
  -- The components along `ξ` and `-ξ` are both minimal at `q` if all weights vanish on `ξ`.
  have hΦ : Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ξ hξ ↦ hf ξ fun p ↦ by
    have hξ' (k) : α k ξ = 0 := congrFun hξ k
    have h := hle (-ξ) (fun k ↦ by rw [map_neg, hξ', neg_zero]) p
    rw [map_neg, map_neg, neg_le_neg_iff] at h
    exact h.antisymm (hle ξ hξ' p)
  refine ⟨.ofEquivFun (LinearEquiv.ofInjectiveOfFinrankEq Φ hΦ (by simp)), fun ξ k ↦ ?_⟩
  rw [Basis.ofEquivFun_repr_apply, ← LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofInjectiveOfFinrankEq, LinearMap.pi_apply, ContinuousLinearMap.coe_coe]

/-- **A complete family of rational weights gives a simplicial rational corner.** Let
`f : X → V*` map the neighbourhood filter of `q` onto the neighbourhood filter of `f q` within
`f q + cone{-αₖ}`, for `dim V` weights `αₖ`. Suppose that every component `⟨f, ζ⟩` with a local
minimum at `q` is minimal at `q`, and that `⟨f, ξ⟩` is constant only for `ξ = 0`. Let `i : N →+ V`
be an integral lattice such that every `n ∈ N` has a positive multiple on which all the weights are
integers. Then there is a set `s ⊆ N` of primitive lattice vectors, forming a basis of `V`, such
that the image of `f` satisfies the inequalities `⟨f q, i(n)⟩ ≤ ⟨y, i(n)⟩` for `n ∈ s`, and is cut
out by them near `f q`. -/
theorem Toric.IsIntegralLattice.exists_corner_of_map_nhds_eq {N : Type*} [AddCommGroup N]
    {i : N →+ V} (hi : Toric.IsIntegralLattice i)
    (hint : ∀ n, ∃ m : ℕ, 0 < m ∧ ∀ k, ∃ z : ℤ, α k (i (m • n)) = z)
    (hmap : map f (𝓝 q) = 𝓝[f q +ᵥ range (weightMomentMap α)] (f q))
    (hmin : ∀ ζ, IsLocalMin (fun p ↦ f p ζ) q → ∀ p, f q ζ ≤ f p ζ)
    (hf : ∀ ξ, (∀ p, f p ξ = f q ξ) → ξ = 0) :
    ∃ s : Set N, (∀ n ∈ s, IsPrimitive n) ∧ LinearIndepOn ℝ i s ∧
      Submodule.span ℝ (i '' s) = ⊤ ∧ (∀ p, ∀ n ∈ s, f q (i n) ≤ f p (i n)) ∧
      ∀ᶠ y in 𝓝 (f q), y ∈ range f ↔ ∀ n ∈ s, f q (i n) ≤ y (i n) := by
  obtain ⟨b, hb⟩ := exists_basis_repr_eq_of_map_nhds_eq hmap hmin hf
  rw [b.range_weightMomentMap_of_repr hb] at hmap
  -- A negative multiple of each `b k` is a primitive lattice vector `u k`: negate the primitive
  -- vector on the ray through `b k`.
  have hneg (k) : ∃ u : N, IsPrimitive u ∧ ∃ c : ℝ, c < 0 ∧ i u = c • b k := by
    obtain ⟨u, hu, c, hc, huc⟩ := hi.exists_isPrimitive_eq_smul b (by simpa only [hb]) k
    exact ⟨-u, hu.neg, -c, neg_lt_zero.2 hc, by rw [map_neg, huc, neg_smul]⟩
  choose u hprim c hc huc using hneg
  let b' := b.isUnitSMul fun k ↦ (hc k).ne.isUnit
  have hb' : ⇑b' = i ∘ u := funext fun k ↦ (b.isUnitSMul_apply _ k).trans (huc k).symm
  have hineq (y : StrongDual ℝ V) : (∀ n ∈ range u, f q (i n) ≤ y (i n)) ↔
      ∀ k, (y - f q) (b k) ≤ 0 := by
    simp only [forall_mem_range, huc, map_smul, smul_eq_mul, sub_apply, sub_nonpos]
    exact forall_congr' fun k ↦ mul_le_mul_left_of_neg (hc k)
  -- The inequalities hold near `q`, hence everywhere, since local minima are global.
  have hglobal (p) : ∀ n ∈ range u, f q (i n) ≤ f p (i n) := by
    refine forall_mem_range.2 fun k ↦ hmin _ (isLocalMin_apply_of_map_nhds_eq hmap
      (ContinuousLinearMap.apply ℝ ℝ (i (u k))).toLinearMap fun ν hν ↦ ?_) p
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply, huc, map_smul, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (hc k).le (hν k)
  refine ⟨range u, forall_mem_range.2 hprim, ?_, ?_, hglobal, ?_⟩
  · have hli : LinearIndependent ℝ (i ∘ u) := hb' ▸ b'.linearIndependent
    exact (linearIndepOn_range_iff hli.injective.of_comp i).2 hli
  · rw [← range_comp, ← hb', b'.span_eq]
  · have hrange : range f ∈ map f (𝓝 q) := range_mem_map
    rw [hmap, mem_nhdsWithin_iff_eventually] at hrange
    filter_upwards [hrange] with y hy
    refine ⟨?_, fun hy' ↦ hy ⟨_, (hineq y).1 hy', add_sub_cancel _ _⟩⟩
    rintro ⟨p, rfl⟩
    exact hglobal p

end TauCeti
