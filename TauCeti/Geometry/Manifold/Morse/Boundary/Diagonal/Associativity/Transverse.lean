/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# Transverse metric flow trees

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold
`M` of dimension `n`, with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them.
The associativity homotopy of the Morse cup product counts metric flow trees with one root and three
leaves, recorded by their signed internal length `t` and their root vertex `v`: the points `(t, v)`
of the *tree slice* `TauCeti.IsAdaptedPseudoGradient.morseTreeSlice` from a critical point `a` of
`f₀` to critical points `b`, `c` and `d` of `f₁`, `f₂` and `f₃`. For `t ≤ 0` they are the points
with `v ∈ W^u_{X₀}(a) ∩ W^s_{X₃}(d)` and `Φ_Y^{-t}(v) ∈ W^s_{X₁}(b) ∩ W^s_{X₂}(c)`; for `t ≥ 0`
those with `v ∈ W^u_{X₀}(a) ∩ W^s_{X₁}(b)` and `Φ_{Y'}^t(v) ∈ W^s_{X₂}(c) ∩ W^s_{X₃}(d)`. This
file states the transversality condition under which the trees are counted and derives the index
count, the rigidity of the trees of the expected dimension zero, and their breaking.

**Transverse tree maps.** A tree of either shape is a point `x = (t, v)` of `ℝ × M` with
`v ∈ A ∩ B` and `Φ x ∈ C ∩ C'`, for four sets `A`, `B`, `C` and `C'` of `M` and a map
`Φ : ℝ × M → M` carrying the root vertex to the inner vertex. These are the points that the tree
map `(t, v) ↦ (v, v, Φ (t, v), Φ (t, v))` sends into `A × B × C × C'`. The tree map is transverse
at `x` (`TauCeti.IsTreeTransverseAt`) when the image of `P × T_v M` under its derivative
`(τ, w) ↦ (w, w, dΦ (τ, w), dΦ (τ, w))` and the product of the tangent spaces of the four sets
span `E × E × E × E`; here `P` is `ℝ` for a family of trees with moving length and `0` for the
trees of a fixed length. Then

* the codimensions of the four tangent spaces add up to at most `dim P + n`
  (`TauCeti.IsTreeTransverseAt.finrank_quotient_add_le`), and
* when they add up to exactly `1 + n`, every tangent vector at `x` of a set of trees is `0`
  (`TauCeti.IsTreeTransverseAt.eq_zero_of_mem_mtangentConeAt`), since the derivative of the tree
  map followed by the quotient by the product of the tangent spaces is then onto between spaces of
  the same dimension, hence injective; so `x` is not an accumulation point of the trees near it
  (`TauCeti.IsTreeTransverseAt.not_accPt`).

With a fixed length, the tree map of `Prod.snd` is transverse at `x` exactly when the tangent spaces
of the four sets at `v` are in general position. This is preserved by rotating the last three sets
(`TauCeti.IsTreeTransverseAt.snd_bot_rotate`), and it makes the tree map of any `Φ` with
`Φ x = v`, whose derivative at `x` is the identity on `0 × T_v M`, transverse with a moving length
(`TauCeti.IsTreeTransverseAt.of_snd_bot`).

Transversality of a tree map is unchanged by exchanging the two sets at the root vertex or at the
inner vertex (`TauCeti.IsTreeTransverseAt.swap_root`, `TauCeti.IsTreeTransverseAt.swap_inner`).
If `Ψ (t, Φ (t, v)) = v`, the tree `(t, v)` of `Φ`, with root vertex `v` and inner vertex
`Φ (t, v)`, is the tree `(t, Φ (t, v))` of `Ψ`, with the two vertices exchanged, and transversality
of the tree map of `Φ` to `A × B × C × C'` gives that of `Ψ` to `C × C' × A × B`
(`TauCeti.IsTreeTransverseAt.reverse`).

**The Morse–Smale condition for trees.** The data are **Morse–Smale for trees**
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`) when at every point `(t, v)` of every tree
slice the tree map is transverse: for `t < 0` the map `(t, v) ↦ Φ_Y^{-t}(v)` with the sets
`W^u_{X₀}(a)`, `W^s_{X₃}(d)`, `W^s_{X₁}(b)` and `W^s_{X₂}(c)`, for `t > 0` the map
`(t, v) ↦ Φ_{Y'}^t(v)` with `W^u_{X₀}(a)`, `W^s_{X₁}(b)`, `W^s_{X₂}(c)` and `W^s_{X₃}(d)`, each with
the moving length, and for `t = 0` the four-valent vertex
`v ∈ W^u_{X₀}(a) ∩ W^s_{X₁}(b) ∩ W^s_{X₂}(c) ∩ W^s_{X₃}(d)` in general position, the tree map of
`(t, v) ↦ v` with a fixed length. The codimension of `T W^u_{X₀}(a)` is `n - ind a`, that of
`T W^s_{Xᵢ}(b)` is `ind b`, and the tree slice has expected dimension
`ind a - ind b - ind c - ind d + 1`. For Morse–Smale trees, with `f₀` Morse:

* **Index count.** A tree slice is empty unless `ind b + ind c + ind d ≤ ind a + 1`
  (`IsMorseSmaleTree.manifoldMorseIndex_add_le`, `IsMorseSmaleTree.morseTreeSlice_eq_empty`), and
  it has a tree of length zero only if `ind b + ind c + ind d ≤ ind a`
  (`IsMorseSmaleTree.manifoldMorseIndex_add_le_of_fst_eq_zero`).
* **Rigidity.** When `ind a + 1 = ind b + ind c + ind d` no tree has length zero
  (`IsMorseSmaleTree.fst_ne_zero_of_mem_morseTreeSlice`), and the tree slice is discrete
  (`IsMorseSmaleTree.isDiscrete_morseTreeSlice`).
* **Breaking.** If moreover `X₀`, `X₁`, `X₂` and `X₃` are Morse–Smale, a limit in `ℝ × M` of trees
  from `p` to `q`, `r` and `s` is a tree from `a` to `b`, `c` and `d`, where the root can only break
  downwards (`a = p` or `ind a < ind p`) and each leaf only upwards (`b = q` or `ind q < ind b`, and
  likewise for the other two leaves) (`exists_mem_morseTreeSlice_of_mem_closure`).
* **Closedness.** Hence when `ind p + 1 = ind q + ind r + ind s` the tree slice is closed in
  `ℝ × M` (`IsMorseSmaleTree.isClosed_morseTreeSlice`), and its trees of bounded length are
  finitely many (`IsMorseSmaleTree.finite_morseTreeSlice_inter_of_isCompact`).
* **One-dimensional ends at bounded length.** When `ind p = ind q + ind r + ind s` the tree slice
  has expected dimension one, and its closure in `ℝ × M` adds only trees broken once, at the root
  or at one of the three leaves (`IsMorseSmaleTree.closure_morseTreeSlice_subset`).

A limit in `ℝ × M` has bounded length, so these statements see the trees broken at the root and at
the leaves, but not those broken along their internal edge, which arise as the length tends to
`±∞`. Those are treated in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.LongEdge`: for Morse–Smale
pseudo-gradients adapted to Morse functions, with the triples of both bracketings Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`), they do not occur among the rigid trees,
which makes the rigid tree slices finite, and the limits at infinite length of the one-dimensional
tree slices are trees broken along their internal edge. That every broken tree of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic` is the limit of exactly one
end of a one-dimensional tree slice needs the gluing of trees with long internal edges, which is
not treated here; its local existence and uniqueness are
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Gluing`.

The arguments follow those for a one-parameter family of pairs in
`TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic`, with the tree map in place of the
family of maps.

## Main declarations

* `TauCeti.IsTreeTransverseAt`: transversality of a tree map, with
  `TauCeti.IsTreeTransverseAt.finrank_quotient_add_le`,
  `TauCeti.IsTreeTransverseAt.eq_zero_of_mem_mtangentConeAt` and
  `TauCeti.IsTreeTransverseAt.not_accPt`.
* `TauCeti.IsTreeTransverseAt.of_snd_bot` and `TauCeti.IsTreeTransverseAt.snd_bot_rotate`:
  transversality at a four-valent vertex.
* `TauCeti.IsTreeTransverseAt.swap_root`, `TauCeti.IsTreeTransverseAt.swap_inner`: exchanging
  the two sets at the root vertex or at the inner vertex.
* `TauCeti.IsTreeTransverseAt.reverse`: reading a tree from its inner vertex, with the inverse
  tree map.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleTree`: the Morse–Smale condition for metric flow trees, with its unfolding
  `isMorseSmaleTree_iff` and its pointwise forms
  `IsMorseSmaleTree.isTreeTransverseAt_of_fst_neg`, `IsMorseSmaleTree.isTreeTransverseAt_of_fst_pos`
  and `IsMorseSmaleTree.isTreeTransverseAt_of_fst_eq_zero`.
* `IsMorseSmaleTree.manifoldMorseIndex_add_le`,
  `IsMorseSmaleTree.manifoldMorseIndex_add_le_of_fst_eq_zero`,
  `IsMorseSmaleTree.morseTreeSlice_eq_empty`: the index count.
* `IsMorseSmaleTree.fst_ne_zero_of_mem_morseTreeSlice`,
  `IsMorseSmaleTree.not_accPt_morseTreeSlice`, `IsMorseSmaleTree.isDiscrete_morseTreeSlice`:
  rigidity.
* `exists_mem_morseTreeSlice_of_mem_closure`, `IsMorseSmaleTree.isClosed_morseTreeSlice`,
  `IsMorseSmaleTree.finite_morseTreeSlice_inter_of_isCompact`,
  `IsMorseSmaleTree.closure_morseTreeSlice_subset`: breaking at bounded length.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions and their transversality).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (moduli spaces of metric trees with three leaves, their transversality
  and dimension).
-/

public section

open Function Set
open scoped ContDiff Filter Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Transverse tree maps -/

section TreeTransverse

variable {Φ : ℝ × M → M} {P : Submodule ℝ ℝ} {A B C C' : Set M} {x : ℝ × M}

variable (E) in
/-- **Transversality of a tree map.** For four sets `A`, `B`, `C` and `C'` of `M`, a map
`Φ : ℝ × M → M` and a space `P` of parameter directions, the tree map
`(t, v) ↦ (v, v, Φ (t, v), Φ (t, v))` is transverse at `x = (t, v)` to `A × B × C × C'`: the image
of `P × T_v M` under its derivative `(τ, w) ↦ (w, w, dΦ (τ, w), dΦ (τ, w))`, together with the
product of the tangent spaces of `A` and `B` at `v` and of `C` and `C'` at `Φ x`, spans
`E × E × E × E`. The points `(t, v)` with `v ∈ A ∩ B` and `Φ (t, v) ∈ C ∩ C'` are trees with root
vertex `v` and inner vertex `Φ (t, v)`. -/
def IsTreeTransverseAt (Φ : ℝ × M → M) (P : Submodule ℝ ℝ) (A B C C' : Set M) (x : ℝ × M) :
    Prop :=
  ((P.prod ⊤).map ((LinearMap.snd ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap.prod
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap))) :
      Submodule ℝ (E × E × E × E)) ⊔
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)).prod
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)).prod
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))).prod
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))))) = ⊤

/-- The unfolding of `TauCeti.IsTreeTransverseAt`. -/
theorem isTreeTransverseAt_iff :
    IsTreeTransverseAt E Φ P A B C C' x ↔
      ((P.prod ⊤).map ((LinearMap.snd ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap.prod
            (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap))) :
          Submodule ℝ (E × E × E × E)) ⊔
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)).prod
          ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)).prod
            ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))).prod
              (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))))) = ⊤ :=
  Iff.rfl

/-- **The derivative of a tree map on `(0, w)`.** If the derivative of `Ψ` at `x` is the identity
on `0 × E`, then the derivative `(τ, w) ↦ (w, w, dΨ (τ, w), dΨ (τ, w))` of the tree map of `Ψ` at
`x` sends `(0, w)` to `(w, w, w, w)`. -/
theorem snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk {Ψ : ℝ × M → M}
    (hΨ : ∀ w : E, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x ((0 : ℝ), w) = w) (w : E) :
    ((LinearMap.snd ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x).toLinearMap.prod
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x).toLinearMap))) ((0 : ℝ), w) = (w, w, w, w) := by
  -- By definition of `LinearMap.prod`, the left side is `(w, w, dΨ (0, w), dΨ (0, w))`. Its last
  -- two components lie in the tangent space at `Ψ x`, which is `E` only by definition, so `hΨ`
  -- can be rewritten only once the tuple is restated in `E × E × E × E`.
  change ((w, w, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x ((0 : ℝ), w),
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ x ((0 : ℝ), w)) : E × E × E × E) = (w, w, w, w)
  rw [hΨ]

/-- **Transversality at a four-valent vertex for a tree map extending it.** If the tree map of
`Prod.snd` is transverse at `x` to `A × B × C × C'` with a fixed length, so that the tangent spaces
of the four sets at `x.2` are in general position, then the tree map of any `Φ : ℝ × M → M` with
`Φ x = x.2` whose derivative at `x` is the identity on `0 × E` is transverse at `x` with a moving
length. -/
theorem IsTreeTransverseAt.of_snd_bot (h : IsTreeTransverseAt E Prod.snd ⊥ A B C C' x)
    (hΦx : Φ x = x.2)
    (hdΦ : ∀ w : E, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x ((0 : ℝ), w) = w) :
    IsTreeTransverseAt E Φ ⊤ A B C C' x := by
  rw [isTreeTransverseAt_iff] at h ⊢
  have hT (S : Set M) : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (Φ x)) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S x.2) := by
    rw [hΦx]
  rw [hT C, hT C']
  refine eq_top_iff.2 (h.symm.le.trans (sup_le_sup_right ?_ _))
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨t, w⟩ := v
  obtain rfl : t = 0 := by simpa using hv.1
  refine ⟨((0 : ℝ), w), ⟨trivial, trivial⟩, ?_⟩
  exact (snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk hdΦ w).trans
    (snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk (Ψ := Prod.snd)
      (fun w ↦ mfderiv_snd_apply x ((0 : ℝ), w)) w).symm

/-- **Rotating the last three sets preserves general position.** Transversality of the tree map of
`Prod.snd` with a fixed length to `A × B × C × C'` gives it to `A × C' × B × C`. -/
theorem IsTreeTransverseAt.snd_bot_rotate (h : IsTreeTransverseAt E Prod.snd ⊥ A B C C' x) :
    IsTreeTransverseAt E Prod.snd ⊥ A C' B C x := by
  have hsnd := snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk (E := E) (Ψ := Prod.snd)
    (fun w ↦ mfderiv_snd_apply x ((0 : ℝ), w))
  rw [isTreeTransverseAt_iff, eq_top_iff] at h ⊢
  rintro ⟨a, b, c, d⟩ -
  obtain ⟨_, ⟨⟨t, w⟩, hv, rfl⟩, z, hz, hyz⟩ :=
    Submodule.mem_sup.1 (h (Submodule.mem_top (x := (a, c, d, b))))
  obtain rfl : t = 0 := by simpa using hv.1
  replace hyz : ((w, w, w, w) : E × E × E × E) + z = (a, c, d, b) :=
    (congrArg (· + z) (hsnd w)).symm.trans hyz
  obtain ⟨z₁, z₂, z₃, z₄⟩ := z
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hyz
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hyz
  refine Submodule.mem_sup.2 ⟨_, ⟨((0 : ℝ), w), hv, rfl⟩, (z₁, z₄, z₂, z₃),
    ⟨hz.1, hz.2.2.2, hz.2.1, hz.2.2.1⟩, ?_⟩
  exact congrArg (· + (z₁, z₄, z₂, z₃)) (hsnd w)

/-- **Exchanging the two sets at the root vertex.** Transversality of a tree map to `A × B × C × C'`
gives it to `B × A × C × C'`. -/
theorem IsTreeTransverseAt.swap_root (h : IsTreeTransverseAt E Φ P A B C C' x) :
    IsTreeTransverseAt E Φ P B A C C' x := by
  rw [isTreeTransverseAt_iff, eq_top_iff] at h ⊢
  rintro ⟨a, b, c, d⟩ -
  obtain ⟨_, ⟨v, hv, rfl⟩, ⟨z₁, z₂, z₃, z₄⟩, hz, hyz⟩ :=
    Submodule.mem_sup.1 (h (Submodule.mem_top (x := (b, a, c, d))))
  refine Submodule.mem_sup.2 ⟨_, ⟨v, hv, rfl⟩, (z₂, z₁, z₃, z₄), ⟨hz.2.1, hz.1, hz.2.2⟩, ?_⟩
  -- The image of `v` is `(v.2, v.2, dΦ v, dΦ v)`, whose last two components lie in the tangent
  -- space at `Φ x`, which is `E` only by definition; restate it in `E × E × E × E`.
  change ((v.2, v.2, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v,
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v) : E × E × E × E) + _ = _ at hyz ⊢
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hyz ⊢
  exact ⟨hyz.2.1, hyz.1, hyz.2.2⟩

/-- **Exchanging the two sets at the inner vertex.** Transversality of a tree map to
`A × B × C × C'` gives it to `A × B × C' × C`. -/
theorem IsTreeTransverseAt.swap_inner (h : IsTreeTransverseAt E Φ P A B C C' x) :
    IsTreeTransverseAt E Φ P A B C' C x := by
  rw [isTreeTransverseAt_iff, eq_top_iff] at h ⊢
  rintro ⟨a, b, c, d⟩ -
  obtain ⟨_, ⟨v, hv, rfl⟩, ⟨z₁, z₂, z₃, z₄⟩, hz, hyz⟩ :=
    Submodule.mem_sup.1 (h (Submodule.mem_top (x := (a, b, d, c))))
  refine Submodule.mem_sup.2 ⟨_, ⟨v, hv, rfl⟩, (z₁, z₂, z₄, z₃),
    ⟨hz.1, hz.2.1, hz.2.2.2, hz.2.2.1⟩, ?_⟩
  -- The image of `v` is `(v.2, v.2, dΦ v, dΦ v)`, whose last two components lie in the tangent
  -- space at `Φ x`, which is `E` only by definition; restate it in `E × E × E × E`.
  change ((v.2, v.2, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v,
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v) : E × E × E × E) + _ = _ at hyz ⊢
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hyz ⊢
  obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 hyz.2.2
  exact ⟨hyz.1, hyz.2.1, Prod.ext h₄ h₃⟩

/-- **Reading a tree from its inner vertex.** Let `Ψ` undo `Φ` at each length,
`Ψ (t, Φ (t, v)) = v`. If the tree map of `Φ` is transverse at `x` to `A × B × C × C'`, then the
tree map of `Ψ` is transverse at `(x.1, Φ x)` to `C × C' × A × B`: the tree with root vertex `x.2`
and inner vertex `Φ x` is read as a tree with root vertex `Φ x` and inner vertex `x.2`. -/
theorem IsTreeTransverseAt.reverse {Ψ : ℝ × M → M} (h : IsTreeTransverseAt E Φ P A B C C' x)
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x)
    (hΨ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ (x.1, Φ x))
    (hΨΦ : ∀ y : ℝ × M, Ψ (y.1, Φ y) = y.2) :
    IsTreeTransverseAt E Ψ P C C' A B (x.1, Φ x) := by
  -- Differentiating `Ψ (y.1, Φ y) = y.2` at `x` gives `dΨ (τ, dΦ (τ, w)) = w`.
  have hcomp := hΨ.hasMFDerivAt.comp x ((hasMFDerivAt_fst x).prodMk hΦ.hasMFDerivAt)
  rw [show Ψ ∘ (fun y : ℝ × M ↦ (y.1, Φ y)) = Prod.snd from funext hΨΦ] at hcomp
  have hd (v : ℝ × E) : mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ (x.1, Φ x)
      (v.1, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v) = v.2 :=
    (DFunLike.congr_fun hcomp.mfderiv v).symm.trans (mfderiv_snd_apply x v)
  have hT (S : Set M) : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (Ψ (x.1, Φ x))) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S x.2) := by
    rw [hΨΦ x]
  rw [isTreeTransverseAt_iff, eq_top_iff] at h ⊢
  rintro ⟨a, b, c, d⟩ -
  -- Decompose `(c, d, a, b)` for the tree map of `Φ`, and permute the decomposition.
  obtain ⟨_, ⟨⟨τ, w⟩, hv, rfl⟩, ⟨z₁, z₂, z₃, z₄⟩, hz, hyz⟩ :=
    Submodule.mem_sup.1 (h (Submodule.mem_top (x := (c, d, a, b))))
  refine Submodule.mem_sup.2 ⟨_, ⟨(τ, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (τ, w)),
    Submodule.mem_prod.2 ⟨(Submodule.mem_prod.1 hv).1, Submodule.mem_top⟩, rfl⟩,
    (z₃, z₄, z₁, z₂), ⟨hz.2.2.1, hz.2.2.2, (hT A).symm ▸ hz.1, (hT B).symm ▸ hz.2.1⟩, ?_⟩
  -- The image of `(τ, w)` under the tree map of `Φ` is `(w, w, u, u)` with `u = dΦ (τ, w)`, and
  -- that of `(τ, u)` under the tree map of `Ψ` is `(u, u, w, w)`; restate both in `E × E × E × E`,
  -- as in `TauCeti.snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk`.
  change ((w, w, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (τ, w),
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (τ, w)) : E × E × E × E) + _ = _ at hyz
  change ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (τ, w),
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (τ, w),
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ (x.1, Φ x)
      (τ, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (τ, w)),
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Ψ (x.1, Φ x)
      (τ, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x (τ, w))) : E × E × E × E) + _ = _
  rw [hd (τ, w)]
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hyz
  obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 hyz.2.2
  exact Prod.ext h₃ (Prod.ext h₄ (Prod.ext hyz.1 hyz.2.1))

variable [FiniteDimensional ℝ E]

/-- **The dimension count of a transverse tree map.** If the tree map is transverse at `x` to
`A × B × C × C'` with parameter directions `P`, then the codimensions of the tangent spaces of `A`
and `B` at `x.2` and of `C` and `C'` at `Φ x` add up to at most `dim P + dim E`. -/
theorem IsTreeTransverseAt.finrank_quotient_add_le (h : IsTreeTransverseAt E Φ P A B C C' x) :
    Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))) ≤
      Module.finrank ℝ P + Module.finrank ℝ E := by
  -- The derivative of the tree map on `P × E`, followed by the quotient by the product of the
  -- tangent spaces, is onto.
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (Submodule.surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top h)
  simp only [Submodule.finrank_quotient_prod] at hle
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top] at hle
  omega

/-- **Trees transverse in the expected dimension zero have no tangent vectors.** Suppose the tree
map is transverse at `x` to `A × B × C × C'` with a moving length, and the codimensions of the four
tangent spaces add up to `1 + dim E`, so that the trees near `x` have expected dimension zero. If
`Φ` is differentiable at `x`, then every tangent vector at `x` of a set `D` of trees, points `y`
with `y.2 ∈ A ∩ B` and `Φ y ∈ C ∩ C'`, is `0`. -/
theorem IsTreeTransverseAt.eq_zero_of_mem_mtangentConeAt (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hdim : Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))) =
      1 + Module.finrank ℝ E)
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x) {D : Set (ℝ × M)}
    (hD : D ⊆ {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'}) {v : ℝ × E}
    (hv : v ∈ mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E)) D x) : v = 0 := by
  -- The root components of `v` are tangent to `A` and `B`, since `D ⊆ univ ×ˢ A` and
  -- `D ⊆ univ ×ˢ B`.
  have hroot {S : Set M} (hS : D ⊆ univ ×ˢ S) :
      v.2 ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S x.2) :=
    Submodule.subset_span (mtangentConeAt_prod_subset (mtangentConeAt_mono hS x hv)).2
  -- The derivative of `Φ` carries `v` to a vector tangent to `C` and `C'`, since `Φ '' D ⊆ C` and
  -- `Φ '' D ⊆ C'`.
  have hinner {S : Set M} (hS : Φ '' D ⊆ S) :
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v ∈
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (Φ x)) :=
    Submodule.subset_span (mtangentConeAt_mono hS _
      (hΦ.hasMFDerivAt.hasMFDerivWithinAt.mapsTo_mtangentConeAt hv))
  -- The derivative of the tree map followed by the quotient is onto from `ℝ × E`, which has the
  -- dimension of the quotient, so it is injective.
  refine Submodule.eq_zero_of_map_sup_eq_top_of_finrank_eq h ?_ (by simp) ?_
  · simp only [Submodule.finrank_quotient_prod]
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top, finrank_top,
      Module.finrank_self]
    omega
  · refine ⟨hroot fun y hy ↦ ⟨trivial, (hD hy).1⟩, hroot fun y hy ↦ ⟨trivial, (hD hy).2.1⟩,
      hinner ?_, hinner ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hD hy).2.2.1
    · rintro _ ⟨y, hy, rfl⟩
      exact (hD hy).2.2.2

/-- **Trees transverse in the expected dimension zero are isolated.** Suppose the tree map is
transverse at `x` to `A × B × C × C'` with a moving length, the codimensions of the four tangent
spaces add up to `1 + dim E`, and `Φ` is differentiable at `x`. If near `x` the points of a set `S`
are trees, points `y` with `y.2 ∈ A ∩ B` and `Φ y ∈ C ∩ C'`, then `x` is not an accumulation point
of `S`. -/
theorem IsTreeTransverseAt.not_accPt (htr : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hdim : Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))) =
      1 + Module.finrank ℝ E)
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x) {S N : Set (ℝ × M)}
    (hN : N ∈ 𝓝 x) (hSN : S ∩ N ⊆ {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'}) :
    ¬AccPt x (𝓟 S) := fun hacc ↦ by
  -- An accumulation point of `S` is one of `S ∩ N`, at which `S ∩ N` would have a nonzero tangent
  -- vector.
  have hacc' : AccPt x (𝓟 (S ∩ N)) := inter_comm N S ▸ hacc.nhds_inter hN
  obtain ⟨v, hv, hv0⟩ := mtangentConeAt_nonempty_of_properSpace (I := 𝓘(ℝ).prod 𝓘(ℝ, E)) hacc'
  exact hv0 (htr.eq_zero_of_mem_mtangentConeAt hdim hΦ hSN hv)

end TreeTransverse

/-! ### The Morse–Smale condition for metric flow trees -/

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {a b c d p q r s : M} {x : ℝ × M}

/-- **The Morse–Smale condition for metric flow trees.** At every point `x = (t, v)` of every tree
slice from `a` to `b`, `c` and `d`, the tree map is transverse
(`TauCeti.IsTreeTransverseAt`):

* for `t < 0`, the tree map of `(t, v) ↦ Φ_Y^{-t}(v)`, with a moving length, to
  `W^u_{X₀}(a) × W^s_{X₃}(d) × W^s_{X₁}(b) × W^s_{X₂}(c)`;
* for `t > 0`, the tree map of `(t, v) ↦ Φ_{Y'}^t(v)`, with a moving length, to
  `W^u_{X₀}(a) × W^s_{X₁}(b) × W^s_{X₂}(c) × W^s_{X₃}(d)`;
* for `t = 0`, the tree map of `(t, v) ↦ v`, with a fixed length, to
  `W^u_{X₀}(a) × W^s_{X₁}(b) × W^s_{X₂}(c) × W^s_{X₃}(d)`: the tangent spaces of the four manifolds
  at the four-valent vertex `v` are in general position.

Only critical points `a`, `b`, `c` and `d` matter, since the other unstable and stable manifolds
are empty. -/
def IsMorseSmaleTree (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y') : Prop :=
  ∀ ⦃a b c d : M⦄ ⦃x : ℝ × M⦄, x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d →
    (x.1 < 0 → IsTreeTransverseAt E (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) ⊤
      (hX₀.flow.unstableSet a) (hX₃.flow.stableSet d) (hX₁.flow.stableSet b)
      (hX₂.flow.stableSet c) x) ∧
    (0 < x.1 → IsTreeTransverseAt E (fun y : ℝ × M ↦ hY'.flow y.1 y.2) ⊤
      (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c)
      (hX₃.flow.stableSet d) x) ∧
    (x.1 = 0 → IsTreeTransverseAt E Prod.snd ⊥
      (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c)
      (hX₃.flow.stableSet d) x)

/-- The unfolding of `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`. -/
theorem isMorseSmaleTree_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
    {hX₃ : IsAdaptedPseudoGradient f₃ X₃} {hY : IsAdaptedPseudoGradient g Y}
    {hY' : IsAdaptedPseudoGradient g' Y'} :
    IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY' ↔
      ∀ ⦃a b c d : M⦄ ⦃x : ℝ × M⦄, x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d →
        (x.1 < 0 → IsTreeTransverseAt E (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) ⊤
          (hX₀.flow.unstableSet a) (hX₃.flow.stableSet d) (hX₁.flow.stableSet b)
          (hX₂.flow.stableSet c) x) ∧
        (0 < x.1 → IsTreeTransverseAt E (fun y : ℝ × M ↦ hY'.flow y.1 y.2) ⊤
          (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c)
          (hX₃.flow.stableSet d) x) ∧
        (x.1 = 0 → IsTreeTransverseAt E Prod.snd ⊥
          (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c)
          (hX₃.flow.stableSet d) x) :=
  Iff.rfl

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- **The pointwise form of `IsMorseSmaleTree` for trees of the first shape.** At a tree of
negative length the tree map of `(t, v) ↦ Φ_Y^{-t}(v)` is transverse to
`W^u_{X₀}(a) × W^s_{X₃}(d) × W^s_{X₁}(b) × W^s_{X₂}(c)`. -/
theorem isTreeTransverseAt_of_fst_neg (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) (ht : x.1 < 0) :
    IsTreeTransverseAt E (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) ⊤ (hX₀.flow.unstableSet a)
      (hX₃.flow.stableSet d) (hX₁.flow.stableSet b) (hX₂.flow.stableSet c) x :=
  (h hx).1 ht

/-- **The pointwise form of `IsMorseSmaleTree` for trees of the second shape.** At a tree of
positive length the tree map of `(t, v) ↦ Φ_{Y'}^t(v)` is transverse to
`W^u_{X₀}(a) × W^s_{X₁}(b) × W^s_{X₂}(c) × W^s_{X₃}(d)`. -/
theorem isTreeTransverseAt_of_fst_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) (ht : 0 < x.1) :
    IsTreeTransverseAt E (fun y : ℝ × M ↦ hY'.flow y.1 y.2) ⊤ (hX₀.flow.unstableSet a)
      (hX₁.flow.stableSet b) (hX₂.flow.stableSet c) (hX₃.flow.stableSet d) x :=
  (h hx).2.1 ht

/-- **The pointwise form of `IsMorseSmaleTree` at a four-valent vertex.** At a tree of length zero
the tangent spaces of `W^u_{X₀}(a)`, `W^s_{X₁}(b)`, `W^s_{X₂}(c)` and `W^s_{X₃}(d)` are in general
position. -/
theorem isTreeTransverseAt_of_fst_eq_zero (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) (ht : x.1 = 0) :
    IsTreeTransverseAt E Prod.snd ⊥ (hX₀.flow.unstableSet a) (hX₁.flow.stableSet b)
      (hX₂.flow.stableSet c) (hX₃.flow.stableSet d) x :=
  (h hx).2.2 ht

end IsMorseSmaleTree

/-- The codimensions of the tangent spaces of an unstable manifold `W^u(a)` and of three stable
manifolds `W^s(b₁)`, `W^s(b₂)` and `W^s(b₃)`, at points of them, are `n - ind a`, `ind b₁`,
`ind b₂` and `ind b₃`. -/
theorem finrank_quotient_add_finrank_quotient_add_finrank_quotient_add
    {φ₀ φ₁ φ₂ φ₃ : M → ℝ} {Z₀ Z₁ Z₂ Z₃ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀) (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂) (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃)
    (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) {b₁ b₂ b₃ y₀ y₁ y₂ y₃ : M} (h₀ : y₀ ∈ hZ₀.flow.unstableSet a)
    (h₁ : y₁ ∈ hZ₁.flow.stableSet b₁) (h₂ : y₂ ∈ hZ₂.flow.stableSet b₂)
    (h₃ : y₃ ∈ hZ₃.flow.stableSet b₃) :
    Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₀.flow.unstableSet a) y₀)) +
        Module.finrank ℝ
          (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₁.flow.stableSet b₁) y₁)) +
        Module.finrank ℝ
          (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₂.flow.stableSet b₂) y₂)) +
        Module.finrank ℝ
          (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₃.flow.stableSet b₃) y₃)) +
        manifoldMorseIndex 𝓘(ℝ, E) φ₀ a =
      Module.finrank ℝ E + manifoldMorseIndex 𝓘(ℝ, E) φ₁ b₁ +
        manifoldMorseIndex 𝓘(ℝ, E) φ₂ b₂ + manifoldMorseIndex 𝓘(ℝ, E) φ₃ b₃ := by
  have hU := Submodule.finrank_quotient_add_finrank
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₀.flow.unstableSet a) y₀))
  rw [hZ₀.finrank_span_mtangentConeAt_unstableSet hφ₀ h₀] at hU
  rw [hZ₁.finrank_quotient_span_mtangentConeAt_stableSet h₁,
    hZ₂.finrank_quotient_span_mtangentConeAt_stableSet h₂,
    hZ₃.finrank_quotient_span_mtangentConeAt_stableSet h₃]
  omega

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- **The index count of a tree of length zero.** For Morse–Smale trees, if the tree slice from `a`
to `b`, `c` and `d` has a point `x` with `x.1 = 0`, then `ind b + ind c + ind d ≤ ind a`. -/
theorem manifoldMorseIndex_add_le_of_fst_eq_zero (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d)
    (ht : x.1 = 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c +
      manifoldMorseIndex 𝓘(ℝ, E) f₃ d ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  obtain ⟨t, v⟩ := x
  obtain rfl : t = 0 := ht
  obtain ⟨ha, hb, hc, hd⟩ := (hX₀.mk_zero_mem_morseTreeSlice_iff hX₁ hX₂ hX₃ hY hY').1 hx
  have hle := (h.isTreeTransverseAt_of_fst_eq_zero hx rfl).finrank_quotient_add_le
  dsimp only at hle
  rw [finrank_bot] at hle
  have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₁ hX₂ hX₃ hf₀ ha hb
    hc hd
  omega

/-- **The index count of trees.** For Morse–Smale trees, if the tree slice from `a` to `b`, `c` and
`d` is nonempty, then `ind b + ind c + ind d ≤ ind a + 1`. -/
theorem manifoldMorseIndex_add_le (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c +
      manifoldMorseIndex 𝓘(ℝ, E) f₃ d ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 := by
  obtain ⟨t, v⟩ := x
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨ha, hd, hb, hc⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht.le).1 hx
    have hle := (h.isTreeTransverseAt_of_fst_neg hx ht).finrank_quotient_add_le
    dsimp only at hle
    rw [finrank_top, Module.finrank_self] at hle
    have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₃ hX₁ hX₂ hf₀ ha hd
      hb hc
    omega
  · have := h.manifoldMorseIndex_add_le_of_fst_eq_zero hf₀ hx rfl
    omega
  · obtain ⟨ha, hb, hc, hd⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht.le).1 hx
    have hle := (h.isTreeTransverseAt_of_fst_pos hx ht).finrank_quotient_add_le
    dsimp only at hle
    rw [finrank_top, Module.finrank_self] at hle
    have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₁ hX₂ hX₃ hf₀ ha hb
      hc hd
    omega

/-- **The tree slice is empty when the leaves are too high.** For Morse–Smale trees, the tree slice
from `a` to `b`, `c` and `d` is empty when `ind a + 1 < ind b + ind c + ind d`. -/
theorem morseTreeSlice_eq_empty (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 < manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d) :
    hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hx ↦ (h.manifoldMorseIndex_add_le hf₀ hx).not_gt hind

/-- **Rigid trees have nonzero length.** For Morse–Smale trees, if
`ind a + 1 ≤ ind b + ind c + ind d`, then no tree from `a` to `b`, `c` and `d` has length zero: the
four-valent vertices form a space of expected dimension `ind a - ind b - ind c - ind d < 0`. -/
theorem fst_ne_zero_of_mem_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) : x.1 ≠ 0 := fun ht ↦ by
  have := h.manifoldMorseIndex_add_le_of_fst_eq_zero hf₀ hx ht
  omega

/-- **Rigid trees are isolated.** For Morse–Smale trees, with `f₀` Morse, if
`ind a + 1 ≤ ind b + ind c + ind d`, then no point of the tree slice from `a` to `b`, `c` and `d`
is an accumulation point of it. -/
theorem not_accPt_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) :
    ¬AccPt x (𝓟 (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d)) := by
  have hle := h.manifoldMorseIndex_add_le hf₀ hx
  rcases (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind hx).lt_or_gt with ht | ht
  · -- Near a tree of negative length the trees have negative length, and are trees of the first
    -- shape.
    obtain ⟨ha, hd, hb, hc⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht.le).1 hx
    refine (h.isTreeTransverseAt_of_fst_neg hx ht).not_accPt ?_
      ((hY.contMDiff_flow_uncurry.comp ((contMDiff_fst.neg).prodMk contMDiff_snd)).mdifferentiable
        (by simp) _)
      ((isOpen_lt continuous_fst continuous_const).mem_nhds ht) ?_
    · have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₃ hX₁ hX₂ hf₀ ha
        hd hb hc
      omega
    · rintro ⟨t', v'⟩ ⟨hy, ht' : t' < 0⟩
      exact (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht'.le).1 hy
  · -- Near a tree of positive length the trees have positive length, and are trees of the second
    -- shape.
    obtain ⟨ha, hb, hc, hd⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht.le).1 hx
    refine (h.isTreeTransverseAt_of_fst_pos hx ht).not_accPt ?_
      (hY'.contMDiff_flow_uncurry.mdifferentiable (by simp) _)
      ((isOpen_lt continuous_const continuous_fst).mem_nhds ht) ?_
    · have := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₁ hX₂ hX₃ hf₀ ha
        hb hc hd
      omega
    · rintro ⟨t', v'⟩ ⟨hy, ht' : 0 < t'⟩
      exact (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht'.le).1 hy

/-- **Rigid tree slices are discrete.** For Morse–Smale trees, with `f₀` Morse, if
`ind a + 1 ≤ ind b + ind c + ind d`, then the tree slice from `a` to `b`, `c` and `d` is discrete.
By `morseTreeSlice_eq_empty` it is empty unless `ind a + 1 = ind b + ind c + ind d`. -/
theorem isDiscrete_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d) :
    IsDiscrete (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) :=
  isDiscrete_iff_discreteTopology.2 <| discreteTopology_of_noAccPts fun _ hx ↦
    h.not_accPt_morseTreeSlice hf₀ hind hx

end IsMorseSmaleTree

/-! ### Breaking of trees at bounded length -/

/-- The tree slice is the union of the trees of the first shape, of nonpositive length, and of the
trees of the second shape, of nonnegative length. -/
private theorem morseTreeSlice_eq_union (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hX₂ : IsAdaptedPseudoGradient f₂ X₂)
    (hX₃ : IsAdaptedPseudoGradient f₃ X₃) (hY : IsAdaptedPseudoGradient g Y)
    (hY' : IsAdaptedPseudoGradient g' Y') :
    hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s =
      {x | x.1 ≤ 0 ∧ x.2 ∈ hX₀.flow.unstableSet p ∧ x.2 ∈ hX₃.flow.stableSet s ∧
        hY.flow (-x.1) x.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-x.1) x.2 ∈ hX₂.flow.stableSet r} ∪
      {x | 0 ≤ x.1 ∧ x.2 ∈ hX₀.flow.unstableSet p ∧ x.2 ∈ hX₁.flow.stableSet q ∧
        hY'.flow x.1 x.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow x.1 x.2 ∈ hX₃.flow.stableSet s} :=
  Set.ext fun _ ↦ hX₀.mem_morseTreeSlice hX₁ hX₂ hX₃ hY hY'

/-- A limit `x` of trees of the first shape from `p` to `q`, `r` and `s` has nonpositive length, its
root vertex in the closures of `W^u_{X₀}(p)` and `W^s_{X₃}(s)`, and its inner vertex in the closures
of `W^s_{X₁}(q)` and `W^s_{X₂}(r)`. -/
private theorem mem_closure_of_mem_closure_left
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hY : IsAdaptedPseudoGradient g Y) {S : Set (ℝ × M)}
    (hS : ∀ y ∈ S, y.1 ≤ 0 ∧ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₃.flow.stableSet s ∧
      hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r)
    (hx : x ∈ closure S) :
    x.1 ≤ 0 ∧ x.2 ∈ closure (hX₀.flow.unstableSet p) ∧ x.2 ∈ closure (hX₃.flow.stableSet s) ∧
      hY.flow (-x.1) x.2 ∈ closure (hX₁.flow.stableSet q) ∧
      hY.flow (-x.1) x.2 ∈ closure (hX₂.flow.stableSet r) := by
  have hΦ : Continuous fun y : ℝ × M ↦ hY.flow (-y.1) y.2 :=
    hY.contMDiff_flow_uncurry.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  have ht := closure_minimal (fun y hy ↦ (hS y hy).1)
    (isClosed_le continuous_fst continuous_const) hx
  have hp := map_mem_closure continuous_snd hx fun y hy ↦ (hS y hy).2.1
  have hs := map_mem_closure continuous_snd hx fun y hy ↦ (hS y hy).2.2.1
  have hq := map_mem_closure hΦ hx fun y hy ↦ (hS y hy).2.2.2.1
  have hr := map_mem_closure hΦ hx fun y hy ↦ (hS y hy).2.2.2.2
  exact ⟨ht, hp, hs, hq, hr⟩

/-- A limit `x` of trees of the second shape from `p` to `q`, `r` and `s` has nonnegative length,
its root vertex in the closures of `W^u_{X₀}(p)` and `W^s_{X₁}(q)`, and its inner vertex in the
closures of `W^s_{X₂}(r)` and `W^s_{X₃}(s)`. -/
private theorem mem_closure_of_mem_closure_right
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hY' : IsAdaptedPseudoGradient g' Y') {S : Set (ℝ × M)}
    (hS : ∀ y ∈ S, 0 ≤ y.1 ∧ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₁.flow.stableSet q ∧
      hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s)
    (hx : x ∈ closure S) :
    0 ≤ x.1 ∧ x.2 ∈ closure (hX₀.flow.unstableSet p) ∧ x.2 ∈ closure (hX₁.flow.stableSet q) ∧
      hY'.flow x.1 x.2 ∈ closure (hX₂.flow.stableSet r) ∧
      hY'.flow x.1 x.2 ∈ closure (hX₃.flow.stableSet s) := by
  have hΦ : Continuous fun y : ℝ × M ↦ hY'.flow y.1 y.2 := hY'.contMDiff_flow_uncurry.continuous
  have ht := closure_minimal (fun y hy ↦ (hS y hy).1)
    (isClosed_le continuous_const continuous_fst) hx
  have hp := map_mem_closure continuous_snd hx fun y hy ↦ (hS y hy).2.1
  have hq := map_mem_closure continuous_snd hx fun y hy ↦ (hS y hy).2.2.1
  have hr := map_mem_closure hΦ hx fun y hy ↦ (hS y hy).2.2.2.1
  have hs := map_mem_closure hΦ hx fun y hy ↦ (hS y hy).2.2.2.2
  exact ⟨ht, hp, hq, hr, hs⟩

/-- If a limit `x` of trees from `p` to `q`, `r` and `s` is a tree from `a` to `b`, `c` and `d`,
then the closure of each unstable or stable manifold of `p`, `q`, `r` and `s` meets the
corresponding manifold of `a`, `b`, `c` and `d`, at the vertex where the tree meets it. -/
private theorem nonempty_closure_inter_of_mem_closure_morseTreeSlice
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
    {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
    (hx : x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s))
    (hx' : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d) :
    (closure (hX₀.flow.unstableSet p) ∩ hX₀.flow.unstableSet a).Nonempty ∧
      (closure (hX₁.flow.stableSet q) ∩ hX₁.flow.stableSet b).Nonempty ∧
      (closure (hX₂.flow.stableSet r) ∩ hX₂.flow.stableSet c).Nonempty ∧
      (closure (hX₃.flow.stableSet s) ∩ hX₃.flow.stableSet d).Nonempty := by
  obtain ⟨t, v⟩ := x
  rw [morseTreeSlice_eq_union hX₀ hX₁ hX₂ hX₃ hY hY', closure_union] at hx
  rcases hx with hx | hx
  · obtain ⟨ht, hp, hs, hq, hr⟩ :=
      mem_closure_of_mem_closure_left hX₀ hX₁ hX₂ hX₃ hY (fun _ hy ↦ hy) hx
    obtain ⟨ha, hd, hb, hc⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht).1 hx'
    exact ⟨⟨v, hp, ha⟩, ⟨_, hq, hb⟩, ⟨_, hr, hc⟩, ⟨v, hs, hd⟩⟩
  · obtain ⟨ht, hp, hq, hr, hs⟩ :=
      mem_closure_of_mem_closure_right hX₀ hX₁ hX₂ hX₃ hY' (fun _ hy ↦ hy) hx
    obtain ⟨ha, hb, hc, hd⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht).1 hx'
    exact ⟨⟨v, hp, ha⟩, ⟨v, hq, hb⟩, ⟨_, hr, hc⟩, ⟨_, hs, hd⟩⟩

/-- **Limits of trees at bounded length break at the root and at the leaves.** Let `X₀`, `X₁`, `X₂`
and `X₃` be Morse–Smale pseudo-gradients adapted to Morse functions. A limit `x` in `ℝ × M` of trees
from `p` to `q`, `r` and `s` is a tree from `a` to `b`, `c` and `d` for points with `a = p` or
`ind a < ind p`, and `b = q` or `ind q < ind b`, `c = r` or `ind r < ind c`, `d = s` or
`ind s < ind d`, the indices being taken for `f₀`, `f₁`, `f₂` and `f₃`. -/
theorem exists_mem_morseTreeSlice_of_mem_closure {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
    {hX₃ : IsAdaptedPseudoGradient f₃ X₃} {hY : IsAdaptedPseudoGradient g Y}
    {hY' : IsAdaptedPseudoGradient g' Y'} (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hx : x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)) :
    ∃ a b c d, x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d ∧
      (a = p ∨ manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) ∧
      (b = q ∨ manifoldMorseIndex 𝓘(ℝ, E) f₁ q < manifoldMorseIndex 𝓘(ℝ, E) f₁ b) ∧
      (c = r ∨ manifoldMorseIndex 𝓘(ℝ, E) f₂ r < manifoldMorseIndex 𝓘(ℝ, E) f₂ c) ∧
      (d = s ∨ manifoldMorseIndex 𝓘(ℝ, E) f₃ s < manifoldMorseIndex 𝓘(ℝ, E) f₃ d) := by
  -- Each vertex of the limit lies on the unstable or stable manifold of the critical point its
  -- orbit converges to, and these break from the given ones in the direction of the index.
  have hroot (y : M) (hy : y ∈ closure (hX₀.flow.unstableSet p)) :
      ∃ a, y ∈ hX₀.flow.unstableSet a ∧
        (a = p ∨ manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) := by
    obtain ⟨a, -, hya⟩ := hX₀.exists_tendsto_atBot y
    have hya : y ∈ hX₀.flow.unstableSet a := Flow.mem_unstableSet.2 hya
    exact ⟨a, hya, or_iff_not_imp_left.2 fun hap ↦
      h₀.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf₀ hap ⟨y, hy, hya⟩⟩
  have hleaf {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
      {hX : IsAdaptedPseudoGradient f X} (hXs : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
      {q : M} (y : M) (hy : y ∈ closure (hX.flow.stableSet q)) :
      ∃ b, y ∈ hX.flow.stableSet b ∧
        (b = q ∨ manifoldMorseIndex 𝓘(ℝ, E) f q < manifoldMorseIndex 𝓘(ℝ, E) f b) := by
    obtain ⟨b, -, hyb⟩ := hX.exists_tendsto_atTop y
    have hyb : y ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 hyb
    exact ⟨b, hyb, or_iff_not_imp_left.2 fun hbq ↦
      hXs.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf hbq ⟨y, hy, hyb⟩⟩
  rw [morseTreeSlice_eq_union hX₀ hX₁ hX₂ hX₃ hY hY', closure_union] at hx
  rcases hx with hx | hx
  · obtain ⟨ht, hp, hs, hq, hr⟩ :=
      mem_closure_of_mem_closure_left hX₀ hX₁ hX₂ hX₃ hY (fun _ hy ↦ hy) hx
    obtain ⟨a, ha, hap⟩ := hroot _ hp
    obtain ⟨b, hb, hbq⟩ := hleaf h₁ hf₁ _ hq
    obtain ⟨c, hc, hcr⟩ := hleaf h₂ hf₂ _ hr
    obtain ⟨d, hd, hds⟩ := hleaf h₃ hf₃ _ hs
    exact ⟨a, b, c, d, (hX₀.mem_morseTreeSlice hX₁ hX₂ hX₃ hY hY').2 (Or.inl ⟨ht, ha, hd, hb, hc⟩),
      hap, hbq, hcr, hds⟩
  · obtain ⟨ht, hp, hq, hr, hs⟩ :=
      mem_closure_of_mem_closure_right hX₀ hX₁ hX₂ hX₃ hY' (fun _ hy ↦ hy) hx
    obtain ⟨a, ha, hap⟩ := hroot _ hp
    obtain ⟨b, hb, hbq⟩ := hleaf h₁ hf₁ _ hq
    obtain ⟨c, hc, hcr⟩ := hleaf h₂ hf₂ _ hr
    obtain ⟨d, hd, hds⟩ := hleaf h₃ hf₃ _ hs
    exact ⟨a, b, c, d, (hX₀.mem_morseTreeSlice hX₁ hX₂ hX₃ hY hY').2 (Or.inr ⟨ht, ha, hb, hc, hd⟩),
      hap, hbq, hcr, hds⟩

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- **Rigid tree slices are closed.** For Morse–Smale trees of Morse–Smale pseudo-gradients adapted
to Morse functions, if `ind p + 1 ≤ ind q + ind r + ind s`, then the tree slice from `p` to `q`, `r`
and `s` is closed in `ℝ × M`. -/
theorem isClosed_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    IsClosed (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  -- A limit can break neither at the root nor at a leaf: each break would make the leaves too high
  -- for the root of the limit.
  obtain ⟨a, b, c, d, hx', hap, hbq, hcr, hds⟩ :=
    exists_mem_morseTreeSlice_of_mem_closure h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hx
  have hle := h.manifoldMorseIndex_add_le hf₀ hx'
  obtain rfl : a = p := hap.resolve_right fun hlt ↦ by
    rcases hbq with rfl | hbq <;> rcases hcr with rfl | hcr <;> rcases hds with rfl | hds <;> omega
  obtain rfl : b = q := hbq.resolve_right fun hlt ↦ by
    rcases hcr with rfl | hcr <;> rcases hds with rfl | hds <;> omega
  obtain rfl : c = r := hcr.resolve_right fun hlt ↦ by rcases hds with rfl | hds <;> omega
  obtain rfl : d = s := hds.resolve_right fun hlt ↦ by omega
  exact hx'

/-- **Rigid trees of bounded length are finitely many.** For Morse–Smale trees of Morse–Smale
pseudo-gradients adapted to Morse functions, if `ind p + 1 ≤ ind q + ind r + ind s`, then the trees
from `p` to `q`, `r` and `s` in any compact subset of `ℝ × M`, such as those of length in a bounded
interval, are finitely many. -/
theorem finite_morseTreeSlice_inter_of_isCompact (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    {K : Set (ℝ × M)} (hK : IsCompact K) :
    (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ K).Finite :=
  (hK.inter_left (h.isClosed_morseTreeSlice h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind)).finite
    ((h.isDiscrete_morseTreeSlice hf₀ hind).mono inter_subset_left)

/-- **The ends of one-dimensional tree slices at bounded length are once broken.** For Morse–Smale
trees of Morse–Smale pseudo-gradients adapted to Morse functions, if
`ind p = ind q + ind r + ind s`, then besides the tree slice from `p` to `q`, `r` and `s` itself,
its closure in `ℝ × M` meets only

* the tree slices from `a` to `q`, `r` and `s`, for the points `a` with `ind a + 1 = ind p` reached
  by a trajectory of `X₀` from `p`: the trees broken at the root;
* the tree slices from `p` to `b`, `r` and `s`, for the points `b` with `ind b = ind q + 1` from
  which a trajectory of `X₁` runs to `q`, and likewise at the second leaf with `X₂` and at the third
  leaf with `X₃`: the trees broken at a leaf. -/
theorem closure_morseTreeSlice_subset (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) ⊆
      hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∪
        (⋃ a ∈ {a | manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₀ p ∧
            (hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a).Nonempty},
          hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s) ∪
        (⋃ b ∈ {b | manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1 ∧
            (hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q).Nonempty},
          hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s) ∪
        (⋃ c ∈ {c | manifoldMorseIndex 𝓘(ℝ, E) f₂ c = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1 ∧
            (hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r).Nonempty},
          hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q c s) ∪
        (⋃ d ∈ {d | manifoldMorseIndex 𝓘(ℝ, E) f₃ d = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1 ∧
            (hX₃.flow.unstableSet d ∩ hX₃.flow.stableSet s).Nonempty},
          hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r d) := by
  intro x hx
  obtain ⟨a, b, c, d, hx', hap, hbq, hcr, hds⟩ :=
    exists_mem_morseTreeSlice_of_mem_closure h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hx
  have hle := h.manifoldMorseIndex_add_le hf₀ hx'
  obtain ⟨hna, hnb, hnc, hnd⟩ := nonempty_closure_inter_of_mem_closure_morseTreeSlice hx hx'
  have ha₀ : manifoldMorseIndex 𝓘(ℝ, E) f₀ a ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p := by
    rcases hap with rfl | hap <;> omega
  have hb₀ : manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b := by
    rcases hbq with rfl | hbq <;> omega
  have hc₀ : manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₂ c := by
    rcases hcr with rfl | hcr <;> omega
  have hd₀ : manifoldMorseIndex 𝓘(ℝ, E) f₃ s ≤ manifoldMorseIndex 𝓘(ℝ, E) f₃ d := by
    rcases hds with rfl | hds <;> omega
  simp only [mem_union, mem_iUnion₂, mem_ofPred_eq, exists_prop]
  -- At most one end breaks, since the root can only drop and the leaves only rise, while the
  -- leaves of the limit are at most one above its root. A broken end is a trajectory, since the
  -- index changes by one there.
  rcases hap with rfl | hap
  · rcases hbq with rfl | hbq
    · rcases hcr with rfl | hcr
      · rcases hds with rfl | hds
        · exact Or.inl (Or.inl (Or.inl (Or.inl hx')))
        · refine Or.inr ⟨d, ⟨by omega, ?_⟩, hx'⟩
          exact h₃.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet hf₃
            (by rintro rfl; omega) (by omega) hnd
      · rcases hds with rfl | hds
        · refine Or.inl (Or.inr ⟨c, ⟨by omega, ?_⟩, hx'⟩)
          exact h₂.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet hf₂
            (by rintro rfl; omega) (by omega) hnc
        · omega
    · rcases hcr with rfl | hcr
      · rcases hds with rfl | hds
        · refine Or.inl (Or.inl (Or.inr ⟨b, ⟨by omega, ?_⟩, hx'⟩))
          exact h₁.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet hf₁
            (by rintro rfl; omega) (by omega) hnb
        · omega
      · omega
  · rcases hbq with rfl | hbq
    · rcases hcr with rfl | hcr
      · rcases hds with rfl | hds
        · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ⟨by omega, ?_⟩, hx'⟩)))
          exact h₀.nonempty_unstableSet_inter_stableSet_of_mem_closure_unstableSet_inter_unstableSet
            hf₀ (by rintro rfl; omega) (by omega) hna
        · omega
      · omega
    · omega

end IsMorseSmaleTree

end IsAdaptedPseudoGradient

end TauCeti
