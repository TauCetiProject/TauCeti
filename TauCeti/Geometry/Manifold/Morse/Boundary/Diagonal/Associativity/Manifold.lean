/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Transverse
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.TangentCone.Preimage
import TauCeti.Geometry.Manifold.TangentCone.Prod
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# Tree slices are manifolds away from length zero

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`
of dimension `n`, with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them. The
metric flow trees with one root and three leaves from `p` to `q`, `r` and `s` are recorded by their
signed internal length `t` and their root vertex `v`, as the points `(t, v)` of the tree slice
`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`. This file shows that, for Morse–Smale trees
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), the trees of nonzero length form a `C¹`
manifold of dimension `ind p - ind q - ind r - ind s + 1`. When `ind p = ind q + ind r + ind s`
this is the one-dimensional space of trees whose ends, the broken trees, count the defects of the
associativity homotopy of the Morse cup product.

**Transverse tree maps.** A tree of either shape is a point `x = (t, v)` of `ℝ × M` with
`v ∈ A ∩ B` and `Φ x ∈ C ∩ C'`, for four sets `A`, `B`, `C` and `C'` of `M` and a map
`Φ : ℝ × M → M` carrying the root vertex to the inner vertex. The **tree tangent space**
`TauCeti.treeTangent` at `x` consists of the vectors `(τ, w)` of `ℝ × E` with `w` tangent to `A`
and `B` at `v` and with `dΦ (τ, w)` tangent to `C` and `C'` at `Φ x`. When the tree map
`(t, v) ↦ (v, v, Φ (t, v), Φ (t, v))` is transverse to `A × B × C × C'` with a moving length
(`TauCeti.IsTreeTransverseAt`), then

* `A` and `B` are transverse at `v`, and `C` and `C'` at `Φ x`
  (`TauCeti.IsTreeTransverseAt.span_mtangentConeAt_sup_eq_top_root`,
  `TauCeti.IsTreeTransverseAt.span_mtangentConeAt_sup_eq_top_inner`), and the derivative of `Φ`
  carries `ℝ × (T A ∩ T B)` onto a subspace transverse to `T C ∩ T C'`
  (`TauCeti.IsTreeTransverseAt.map_sup_inf_eq_top`);
* the tree tangent space has dimension `1 + n` minus the codimensions of the four tangent spaces
  (`TauCeti.IsTreeTransverseAt.finrank_treeTangent_add`), being the kernel of the derivative of the
  tree map followed by the quotient by the product of the tangent spaces, which is onto;
* if moreover `Φ` is `C¹` and the four sets are flattened by charts near the tree, then the set of
  trees is the cut of `ℝ × (A ∩ B)` by the preimage of `C ∩ C'` under `Φ`, a transverse preimage,
  so a chart of the maximal atlas of `ℝ × M` flattens it onto the tree tangent space
  (`TauCeti.IsTreeTransverseAt.exists_isSliceChart`), whose span of tangent vectors is that tangent
  space (`TauCeti.IsTreeTransverseAt.span_mtangentConeAt_eq_treeTangent`).

If instead the tree map of `Prod.snd` is transverse at `x` with a fixed length and the codimensions
of the four tangent spaces at `v` add up to `n`, then these tangent spaces meet in `0`, so for a map
`Φ` with `Φ x = v` whose derivative is the identity on `0 × E`, no nonzero vector of the tree
tangent space at `x` has length component `0`
(`TauCeti.IsTreeTransverseAt.eq_zero_of_zero_mk_mem_treeTangent`).

**Morse trees.** For trees of negative length the tree map is that of `(t, v) ↦ Φ_Y^{-t}(v)` with
`A = W^u_{X₀}(p)`, `B = W^s_{X₃}(s)`, `C = W^s_{X₁}(q)` and `C' = W^s_{X₂}(r)`; for trees of
positive length that of `(t, v) ↦ Φ_{Y'}^t(v)` with `A = W^u_{X₀}(p)`, `B = W^s_{X₁}(q)`,
`C = W^s_{X₂}(r)` and `C' = W^s_{X₃}(s)`. Unstable and stable manifolds are flattened by slice
charts, so near each tree of nonzero length the tree slice, cut by the open half-space of lengths
of that sign, is flattened by a chart onto its tree tangent space, of dimension
`ind p - ind q - ind r - ind s + 1`
(`TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_morseTree`). Hence the trees of nonzero length
form a `C¹` manifold of that dimension with a `C¹` inclusion into `ℝ × M`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_morseTreeSlice_fst_ne_zero_isManifold`).

The trees of length zero, where the two shapes meet at a four-valent vertex, are treated in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.ZeroLength`; the broken trees
compactifying the tree slice are not treated here.

The cut of `ℝ × (A ∩ B)` by a transverse preimage follows the parametrized intersections of
`TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold`, with `ℝ × W^u` replaced by
`ℝ × (A ∩ B)` and `W^s` by `C ∩ C'`. In the namespace `TauCeti.IsAdaptedPseudoGradient`, its slice
charts and tangent space adapt
`exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet` and
`span_mtangentConeAt_univ_prod_unstableSet_inter_preimage_stableSet`, and the manifold structure
on the trees of nonzero length, from charts restricted to open half-spaces of lengths, adapts
`IsParametrizedMorseSmalePair.exists_parametrizedPairSlice_fst_mem_Ioo_isManifold`. Both cuts are
instances of `TauCeti.exists_isSliceChart_inter_preimage_and_span_mtangentConeAt_eq_prod`.

## Main declarations

* `TauCeti.treeTangent`: the tangent space of a set of trees.
* `TauCeti.IsTreeTransverseAt.finrank_treeTangent_add`: its dimension at a transverse tree.
* `TauCeti.IsTreeTransverseAt.eq_zero_of_zero_mk_mem_treeTangent`: at a four-valent vertex in
  general position, tree tangent vectors change the length.
* `TauCeti.IsTreeTransverseAt.exists_isSliceChart`,
  `TauCeti.IsTreeTransverseAt.span_mtangentConeAt_eq_treeTangent`: slice charts and the tangent
  space of a set of trees at a transverse tree.
* `TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_morseTree`: slice charts of a set of Morse
  trees, flattening it onto its tangent space, of dimension `ind a - ind b - ind c - ind d + 1`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_isSliceChart_morseTreeSlice_fst_ne_zero`
  and
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_morseTreeSlice_fst_ne_zero_isManifold`:
  slice charts of the trees of nonzero length of a tree slice, which form a manifold of the expected
  dimension.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions and their moduli spaces).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (moduli spaces of metric trees with
  three leaves as manifolds of the expected dimension, by transversality).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 6 (transverse preimages and intersections are submanifolds).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### The tangent space of a set of trees -/

section TreeTangent

variable {Φ : ℝ × M → M} {P : Submodule ℝ ℝ} {A B C C' : Set M} {x : ℝ × M}

variable (E) in
/-- **The tangent space of a set of trees** at `x = (t, v)`: the vectors `(τ, w)` of `ℝ × E` with
`w` tangent to `A` and to `B` at `v`, whose image under the derivative of `Φ` at `x` is tangent to
`C` and to `C'` at `Φ x`. At a tree where the tree map is transverse it is the tangent space of the
set of trees, points `y` with `y.2 ∈ A ∩ B` and `Φ y ∈ C ∩ C'`
(`TauCeti.IsTreeTransverseAt.span_mtangentConeAt_eq_treeTangent`). -/
noncomputable def treeTangent (Φ : ℝ × M → M) (A B C C' : Set M) (x : ℝ × M) :
    Submodule ℝ (ℝ × E) :=
  (⊤ : Submodule ℝ ℝ).prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) ⊓
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))).comap
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap : ℝ × E →ₗ[ℝ] E)

/-- The tree tangent space is the intersection of `ℝ × (T A ∩ T B)` with the preimage of
`T C ∩ T C'` under the derivative of `Φ`. -/
theorem treeTangent_def (Φ : ℝ × M → M) (A B C C' : Set M) (x : ℝ × M) :
    treeTangent E Φ A B C C' x =
      (⊤ : Submodule ℝ ℝ).prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) ⊓
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x))).comap
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap : ℝ × E →ₗ[ℝ] E) :=
  (rfl)

/-- Membership in the tree tangent space. -/
@[simp]
theorem mem_treeTangent {v : ℝ × E} :
    v ∈ treeTangent E Φ A B C C' x ↔
      v.2 ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ∧
        v.2 ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2) ∧
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v ∈
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ∧
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x v ∈
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)) := by
  rw [treeTangent_def]
  simp only [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_top, true_and, and_assoc]
  -- Membership in the preimage of `T C ∩ T C'` is membership of the image in both.
  exact Iff.rfl

/-- **The root sets of a transverse tree map are transverse.** If the tree map is transverse at
`x = (t, v)` to `A × B × C × C'`, then the tangent spaces of `A` and `B` at `v` span `E`. -/
theorem IsTreeTransverseAt.span_mtangentConeAt_sup_eq_top_root
    (h : IsTreeTransverseAt E Φ P A B C C' x) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2) = ⊤ := by
  refine eq_top_iff.2 fun e _ ↦ ?_
  -- Write `(e, 0, 0, 0)` as the image of a vector under the derivative of the tree map plus a
  -- vector of the product of the tangent spaces: then `e` is the difference of the first two
  -- tangent components.
  have hmem : ((e, 0, 0, 0) : E × E × E × E) ∈ (⊤ : Submodule ℝ (E × E × E × E)) := trivial
  rw [← isTreeTransverseAt_iff.1 h] at hmem
  obtain ⟨_, ⟨w, -, rfl⟩, z, hz, hwz⟩ := Submodule.mem_sup.1 hmem
  simp only [Submodule.mem_prod] at hz
  have h₁ : w.2 + z.1 = e := congrArg Prod.fst hwz
  have h₂ : w.2 + z.2.1 = 0 := congrArg (fun u ↦ u.2.1) hwz
  rw [← h₁, eq_neg_of_add_eq_zero_left h₂]
  exact add_mem (Submodule.mem_sup_right (neg_mem hz.2.1)) (Submodule.mem_sup_left hz.1)

/-- **The inner sets of a transverse tree map are transverse.** If the tree map is transverse at
`x` to `A × B × C × C'`, then the tangent spaces of `C` and `C'` at `Φ x` span `E`. -/
theorem IsTreeTransverseAt.span_mtangentConeAt_sup_eq_top_inner
    (h : IsTreeTransverseAt E Φ P A B C C' x) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)) = ⊤ := by
  refine eq_top_iff.2 fun e _ ↦ ?_
  -- The derivative of `Φ`, read as a linear map of the model spaces.
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap
  -- Write `(0, 0, e, 0)` through the transversality: `e` is the difference of the last two tangent
  -- components.
  have hmem : ((0, 0, e, 0) : E × E × E × E) ∈ (⊤ : Submodule ℝ (E × E × E × E)) := trivial
  rw [← isTreeTransverseAt_iff.1 h] at hmem
  obtain ⟨_, ⟨w, -, rfl⟩, z, hz, hwz⟩ := Submodule.mem_sup.1 hmem
  simp only [Submodule.mem_prod] at hz
  have h₃ : d w + z.2.2.1 = e :=
    congrArg (fun u ↦ u.2.2.1) hwz
  have h₄ : d w + z.2.2.2 = 0 :=
    congrArg (fun u ↦ u.2.2.2) hwz
  rw [← h₃, eq_neg_of_add_eq_zero_left h₄]
  exact add_mem (Submodule.mem_sup_right (neg_mem hz.2.2.2)) (Submodule.mem_sup_left hz.2.2.1)

/-- **A transverse tree map is transverse to the inner intersection.** If the tree map is
transverse at `x = (t, v)` to `A × B × C × C'` with parameter directions `P`, then the derivative of
`Φ` carries `P × (T_v A ∩ T_v B)` onto a subspace which, with `T_{Φ x} C ∩ T_{Φ x} C'`, spans `E`.
This is the transversality of `Φ`, restricted to `ℝ × (A ∩ B)`, to `C ∩ C'`. -/
theorem IsTreeTransverseAt.map_sup_inf_eq_top (h : IsTreeTransverseAt E Φ P A B C C' x) :
    ((P.prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2))).map
        ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap : ℝ × E →ₗ[ℝ] E) :
        Submodule ℝ E) ⊔
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)) : Submodule ℝ E) = ⊤ := by
  refine eq_top_iff.2 fun e _ ↦ ?_
  -- The derivative of `Φ`, read as a linear map of the model spaces.
  set d : ℝ × E →ₗ[ℝ] E := (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap
  -- Write `(0, 0, e, e)` through the transversality, as the image of `w` plus a tangent vector
  -- `z`: then `w.2` is tangent to `A` and to `B`, and the last two components of `z` agree.
  have hmem : ((0, 0, e, e) : E × E × E × E) ∈ (⊤ : Submodule ℝ (E × E × E × E)) := trivial
  rw [← isTreeTransverseAt_iff.1 h] at hmem
  obtain ⟨_, ⟨w, hw, rfl⟩, z, hz, hwz⟩ := Submodule.mem_sup.1 hmem
  simp only [Submodule.mem_prod] at hz hw
  have h₁ : w.2 + z.1 = 0 := congrArg Prod.fst hwz
  have h₂ : w.2 + z.2.1 = 0 := congrArg (fun u ↦ u.2.1) hwz
  have h₃ : d w + z.2.2.1 = e :=
    congrArg (fun u ↦ u.2.2.1) hwz
  have h₄ : d w + z.2.2.2 = e :=
    congrArg (fun u ↦ u.2.2.2) hwz
  have hzz : z.2.2.1 = z.2.2.2 := add_left_cancel (h₃.trans h₄.symm)
  rw [← h₃]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ⟨hw.1, ?_, ?_⟩) ⟨hz.2.2.1, hzz ▸ hz.2.2.2⟩
  · rw [eq_neg_of_add_eq_zero_left h₁]
    exact neg_mem hz.1
  · rw [eq_neg_of_add_eq_zero_left h₂]
    exact neg_mem hz.2.1

variable [FiniteDimensional ℝ E]

/-- **The dimension of the tree tangent space.** If the tree map is transverse at `x` to
`A × B × C × C'` with a moving length, then the tree tangent space has dimension `1 + dim E` minus
the codimensions of the tangent spaces of `A` and `B` at `x.2` and of `C` and `C'` at `Φ x`. -/
theorem IsTreeTransverseAt.finrank_treeTangent_add (h : IsTreeTransverseAt E Φ ⊤ A B C C' x) :
    Module.finrank ℝ (treeTangent E Φ A B C C' x) +
        (Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
          Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
          Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x))) +
          Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)))) =
      1 + Module.finrank ℝ E := by
  -- The tree tangent space is the kernel of the derivative of the tree map followed by the
  -- quotient by the product of the tangent spaces, which is onto.
  have hrn := Submodule.finrank_inf_comap_add_finrank_quotient_of_map_sup_eq_top
    (isTreeTransverseAt_iff.1 h)
  have hker (W : Submodule ℝ (ℝ × E)) (hW : ∀ v, v ∈ W ↔ v ∈ treeTangent E Φ A B C C' x) :
      Module.finrank ℝ W = Module.finrank ℝ (treeTangent E Φ A B C C' x) := by
    rw [Submodule.ext hW]
  rw [hker _ fun v ↦ ?_, Submodule.prod_top, finrank_top, Module.finrank_prod,
    Module.finrank_self] at hrn
  · simp only [Submodule.finrank_quotient_prod] at hrn
    omega
  · simp only [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_top, true_and,
      Submodule.mem_comap, mem_treeTangent]
    -- The derivative of the tree map sends `v` to `(v.2, v.2, dΦ v, dΦ v)`, and the coercion of
    -- `dΦ` to a linear map applies as `dΦ` does: both sides agree by unfolding these definitions.
    exact Iff.rfl

/-- **At a four-valent vertex in general position, tree tangent vectors change the length.** Let
the tree map of `Prod.snd` be transverse at `x` to `A × B × C × C'` with a fixed length, where the
codimensions of the tangent spaces of the four sets at `x.2` add up to `dim E`. If `Φ x = x.2` and
the derivative of `Φ` at `x` is the identity on `0 × E`, then a vector `(0, w)` of the tree tangent
space of `Φ` at `x` is `0`: the four tangent spaces meet in `0`. -/
theorem IsTreeTransverseAt.eq_zero_of_zero_mk_mem_treeTangent
    (h : IsTreeTransverseAt E Prod.snd ⊥ A B C C' x)
    (hdim : Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' x.2)) =
      Module.finrank ℝ E)
    (hΦx : Φ x = x.2)
    (hdΦ : ∀ w : E, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x ((0 : ℝ), w) = w) {w : E}
    (hw : ((0 : ℝ), w) ∈ treeTangent E Φ A B C C' x) : w = 0 := by
  rw [mem_treeTangent, hΦx] at hw
  obtain ⟨hA, hB, hC, hC'⟩ := hw
  have := Submodule.eq_zero_of_map_sup_eq_top_of_finrank_eq (isTreeTransverseAt_iff.1 h) ?_
    (v := ((0 : ℝ), w)) ⟨by simp, trivial⟩ ?_
  · exact congrArg Prod.snd this
  · simp only [Submodule.finrank_quotient_prod]
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_bot, finrank_top]
    omega
  · -- The tree map of `Prod.snd` sends `(0, w)` to `(w, w, w, w)`. Its last two components lie in
    -- the tangent space at `x.2`, which is `E` only by definition, so the membership is
    -- transported along this equation rather than rewritten.
    refine (congrArg (· ∈ _) (snd_prod_snd_prod_mfderiv_prod_mfderiv_apply_zero_mk (Ψ := Prod.snd)
      (fun w ↦ mfderiv_snd_apply x ((0 : ℝ), w)) w)).mpr ?_
    exact ⟨hA, hB, hdΦ w ▸ hC, hdΦ w ▸ hC'⟩

variable [IsManifold 𝓘(ℝ, E) 1 M]

omit [TopologicalSpace M] in
/-- The set of trees is the cut of `ℝ × (A ∩ B)` by the preimage of `C ∩ C'` under `Φ`. -/
private theorem setOf_tree_eq (Φ : ℝ × M → M) (A B C C' : Set M) :
    {y : ℝ × M | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'} = univ ×ˢ (A ∩ B) ∩ Φ ⁻¹' (C ∩ C') := by
  ext y
  simp [and_assoc]

/-- The data of the cut of `ℝ × (A ∩ B)` by the preimage of `C ∩ C'` at a transverse tree: slice
charts of `ℝ × (A ∩ B)` and of `C ∩ C'`, and the tangent spaces of `ℝ × (A ∩ B)` and `C ∩ C'`. -/
private theorem exists_cut_data (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hx : x.2 ∈ A ∧ x.2 ∈ B ∧ Φ x ∈ C ∧ Φ x ∈ C')
    (hA : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) A)
    (hB : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) B)
    (hC : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C)
    (hC' : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C') :
    ∃ (L : Submodule ℝ E) (q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)), x ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (((⊤ : Submodule ℝ ℝ).prod L : Submodule ℝ (ℝ × E)) : Set (ℝ × E))
        (univ ×ˢ (A ∩ B)) ∧
      Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E)) (univ ×ˢ (A ∩ B)) x) =
        (⊤ : Submodule ℝ ℝ).prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) ∧
      ∃ (L' : Submodule ℝ E) (ψ : OpenPartialHomeomorph M E), Φ x ∈ ψ.source ∧
        ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart ψ (L' : Set E) (C ∩ C') ∧
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (C ∩ C') (Φ x)) =
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (Φ x)) ⊓
            Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (Φ x)) := by
  obtain ⟨_, φA, hxA, hφA, hsA⟩ := hA
  obtain ⟨_, φB, hxB, hφB, hsB⟩ := hB
  obtain ⟨_, φC, hxC, hφC, hsC⟩ := hC
  obtain ⟨_, φC', hxC', hφC', hsC'⟩ := hC'
  obtain ⟨φ, hxφ, hφ, hs, hT⟩ := exists_isSliceChart_inter_and_span_mtangentConeAt_inter_eq
    one_ne_zero hφA hφB hsA hsB hxA hxB h.span_mtangentConeAt_sup_eq_top_root
  obtain ⟨ψ, hxψ, hψ, ht, hT'⟩ := exists_isSliceChart_inter_and_span_mtangentConeAt_inter_eq
    one_ne_zero hφC hφC' hsC hsC' hxC hxC' h.span_mtangentConeAt_sup_eq_top_inner
  obtain ⟨q, hxq, hq, hqs⟩ := exists_isSliceChart_univ_prod hφ hs hxφ
  refine ⟨_, q, hxq, hq, hqs, ?_, _, ψ, hxψ, hψ, ht, hT'⟩
  rw [span_mtangentConeAt_prod (by simp) (subset_closure (s := A ∩ B) ⟨hx.1, hx.2.1⟩),
    mtangentConeAt_eq_tangentConeAt, tangentConeAt_univ, Submodule.span_univ, hT]

/-- The set of trees near a transverse tree `x` is flattened onto the tree tangent space, which is
its tangent space: the cut of `ℝ × (A ∩ B)` by the preimage of `C ∩ C'`. -/
private theorem IsTreeTransverseAt.exists_isSliceChart_and_span_mtangentConeAt_eq
    (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ)
    (hx : x.2 ∈ A ∧ x.2 ∈ B ∧ Φ x ∈ C ∧ Φ x ∈ C')
    (hA : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) A)
    (hB : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) B)
    (hC : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C)
    (hC' : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C') :
    (∃ q : OpenPartialHomeomorph (ℝ × M) (ℝ × E), x ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (treeTangent E Φ A B C C' x : Set (ℝ × E))
        {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'}) ∧
    Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
        {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'} x) =
      treeTangent E Φ A B C C' x := by
  obtain ⟨L, q₁, hxq₁, hq₁, hs₁, hW, L', ψ, hxψ, hψ, ht, hT⟩ := exists_cut_data h hx hA hB hC hC'
  have hcut := exists_isSliceChart_inter_preimage_and_span_mtangentConeAt_eq_prod le_rfl hΦ hq₁
    hs₁ hxq₁ ⟨mem_univ _, hx.1, hx.2.1⟩ hψ ht hxψ ⟨hx.2.2.1, hx.2.2.2⟩
    (by rw [hW, hT]; exact h.map_sup_inf_eq_top)
  rwa [hW, hT, ← setOf_tree_eq, ← treeTangent_def] at hcut

/-- **Slice charts of a set of trees.** Let `Φ : ℝ × M → M` be `C¹`, and `x = (t, v)` a tree, with
`v ∈ A ∩ B` and `Φ x ∈ C ∩ C'`, where the four sets are flattened by charts of the maximal atlas
near `v`, respectively `Φ x`. If the tree map is transverse at `x` to `A × B × C × C'` with a
moving length, then a chart of the maximal atlas of `ℝ × M` flattens the set of trees, the points
`y` with `y.2 ∈ A ∩ B` and `Φ y ∈ C ∩ C'`, near `x` onto the tree tangent space at `x`. -/
theorem IsTreeTransverseAt.exists_isSliceChart (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ)
    (hx : x.2 ∈ A ∧ x.2 ∈ B ∧ Φ x ∈ C ∧ Φ x ∈ C')
    (hA : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) A)
    (hB : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) B)
    (hC : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C)
    (hC' : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C') :
    ∃ q : OpenPartialHomeomorph (ℝ × M) (ℝ × E), x ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (treeTangent E Φ A B C C' x : Set (ℝ × E))
        {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'} := by
  exact (h.exists_isSliceChart_and_span_mtangentConeAt_eq hΦ hx hA hB hC hC').1

/-- **The tangent space of a set of trees.** Under the hypotheses of
`TauCeti.IsTreeTransverseAt.exists_isSliceChart`, the tangent cone of the set of trees at `x` spans
the tree tangent space. -/
theorem IsTreeTransverseAt.span_mtangentConeAt_eq_treeTangent
    (h : IsTreeTransverseAt E Φ ⊤ A B C C' x)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ)
    (hx : x.2 ∈ A ∧ x.2 ∈ B ∧ Φ x ∈ C ∧ Φ x ∈ C')
    (hA : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) A)
    (hB : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) B)
    (hC : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C)
    (hC' : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), Φ x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧ IsSliceChart φ (L : Set E) C') :
    Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
        {y | y.2 ∈ A ∧ y.2 ∈ B ∧ Φ y ∈ C ∧ Φ y ∈ C'} x) =
      treeTangent E Φ A B C C' x := by
  exact (h.exists_isSliceChart_and_span_mtangentConeAt_eq hΦ hx hA hB hC hC').2

end TreeTangent

/-! ### Trees of nonzero length form a manifold -/

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {p q r s : M} {x : ℝ × M}

/-- **Slice charts of a set of Morse trees.** Let `Φ : ℝ × M → M` be `C¹`, and `x = (t, v)` a tree
with `v ∈ W^u_{Z₀}(a) ∩ W^s_{Z₁}(b)` and `Φ x ∈ W^s_{Z₂}(c) ∩ W^s_{Z₃}(d)`, for pseudo-gradients
adapted to functions `φ₀`, `φ₁`, `φ₂` and `φ₃`, with `φ₀` Morse. If the tree map is transverse at
`x` with a moving length, then near `x` a chart of the maximal atlas of `ℝ × M` flattens the set of
these trees onto the tree tangent space, which is the span of the tangent cone of the set at `x` and
has dimension `ind a - ind b - ind c - ind d + 1`. -/
theorem exists_isSliceChart_morseTree {φ₀ φ₁ φ₂ φ₃ : M → ℝ}
    {Z₀ Z₁ Z₂ Z₃ : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀)
    (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁) (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂)
    (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃) (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ) {a b c d : M}
    (hx : x.2 ∈ hZ₀.flow.unstableSet a ∧ x.2 ∈ hZ₁.flow.stableSet b ∧
      Φ x ∈ hZ₂.flow.stableSet c ∧ Φ x ∈ hZ₃.flow.stableSet d)
    (h : IsTreeTransverseAt E Φ ⊤ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
      (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) x) :
    ∃ q : OpenPartialHomeomorph (ℝ × M) (ℝ × E), x ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart q (treeTangent E Φ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
          (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) x : Set (ℝ × E))
        {y | y.2 ∈ hZ₀.flow.unstableSet a ∧ y.2 ∈ hZ₁.flow.stableSet b ∧
          Φ y ∈ hZ₂.flow.stableSet c ∧ Φ y ∈ hZ₃.flow.stableSet d} ∧
      Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
          {y | y.2 ∈ hZ₀.flow.unstableSet a ∧ y.2 ∈ hZ₁.flow.stableSet b ∧
            Φ y ∈ hZ₂.flow.stableSet c ∧ Φ y ∈ hZ₃.flow.stableSet d} x) =
        treeTangent E Φ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
          (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) x ∧
      Module.finrank ℝ (treeTangent E Φ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
          (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) x) +
          manifoldMorseIndex 𝓘(ℝ, E) φ₁ b + manifoldMorseIndex 𝓘(ℝ, E) φ₂ c +
          manifoldMorseIndex 𝓘(ℝ, E) φ₃ d =
        manifoldMorseIndex 𝓘(ℝ, E) φ₀ a + 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := hx
  -- Unstable and stable manifolds are flattened by charts of the maximal atlas.
  have hstable {φ : M → ℝ} {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x}
      (hZ : IsAdaptedPseudoGradient φ Z) {e y : M} (hy : y ∈ hZ.flow.stableSet e) :
      ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), y ∈ φ.source ∧
        φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧
        IsSliceChart φ (L : Set E) (hZ.flow.stableSet e) := by
    obtain ⟨L, φ, -, hyφ, hφ, hs⟩ :=
      hZ.exists_isSliceChart_stableSet (hZ.mfderiv_eq_zero_of_mem_stableSet hy) hy
    exact ⟨L, φ, hyφ, IsManifold.maximalAtlas_subset_of_le (by simp) hφ, hs⟩
  have hunstable : ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph M E), x.2 ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧
      IsSliceChart φ (L : Set E) (hZ₀.flow.unstableSet a) := by
    obtain ⟨L, φ, -, hyφ, hφ, hs⟩ :=
      hZ₀.exists_isSliceChart_unstableSet hφ₀ (hZ₀.mfderiv_eq_zero_of_mem_unstableSet ha) ha
    exact ⟨L, φ, hyφ, IsManifold.maximalAtlas_subset_of_le (by simp) hφ, hs⟩
  obtain ⟨⟨q, hxq, hq, hs⟩, hT⟩ := h.exists_isSliceChart_and_span_mtangentConeAt_eq hΦ
    ⟨ha, hb, hc, hd⟩ hunstable (hstable hZ₁ hb) (hstable hZ₂ hc) (hstable hZ₃ hd)
  refine ⟨q, hxq, hq, hs, hT, ?_⟩
  have hdim := h.finrank_treeTangent_add
  have hcodim := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hZ₀ hZ₁ hZ₂ hZ₃
    hφ₀ ha hb hc hd
  omega

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- The restriction step of `exists_isSliceChart_morseTreeSlice_fst_ne_zero`: a slice chart onto `V`
of a set `S`, restricted to an open set `O` on which `S` agrees with the trees of nonzero length, is
a slice chart of the maximal atlas for these trees, onto `V`. -/
private theorem exists_isSliceChart_of_restr {Q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)}
    {V : Submodule ℝ (ℝ × E)} {S O : Set (ℝ × M)}
    (hQ : Q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M))
    (hs : IsSliceChart Q (V : Set (ℝ × E)) S) (hO : IsOpen O) (hxQ : x ∈ Q.source) (hxO : x ∈ O)
    (hSO : ∀ y ∈ O, y ∈ {y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | y.1 ≠ 0} ↔ y ∈ S)
    (hdim : Module.finrank ℝ V + manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s =
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1) :
    ∃ (Q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)) (V : Submodule ℝ (ℝ × E)), x ∈ Q.source ∧
      Q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart Q (V : Set (ℝ × E))
        {y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | y.1 ≠ 0} ∧
      Module.finrank ℝ V + manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
          manifoldMorseIndex 𝓘(ℝ, E) f₃ s =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 := by
  refine ⟨Q.restr O, V, by rw [Q.restr_source' _ hO]; exact ⟨hxQ, hxO⟩,
    restr_mem_maximalAtlas (contDiffGroupoid 1 (𝓘(ℝ).prod 𝓘(ℝ, E))) hQ hO,
    isSliceChart_iff.2 fun y hy ↦ ?_, hdim⟩
  rw [Q.restr_source' _ hO] at hy
  rw [OpenPartialHomeomorph.restr_apply, ← hs.mem_iff hy.1]
  exact hSO y hy.2

/-- **Slice charts of the trees of nonzero length.** For Morse–Smale trees, with `f₀` Morse, near a
tree `x` of nonzero length a chart of the maximal atlas of `ℝ × M` flattens the trees of nonzero
length from `p` to `q`, `r` and `s` onto a subspace of dimension
`ind p - ind q - ind r - ind s + 1`. -/
theorem exists_isSliceChart_morseTreeSlice_fst_ne_zero (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hx₀ : x.1 ≠ 0) :
    ∃ (Q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)) (V : Submodule ℝ (ℝ × E)), x ∈ Q.source ∧
      Q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧
      IsSliceChart Q (V : Set (ℝ × E))
        {y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | y.1 ≠ 0} ∧
      Module.finrank ℝ V + manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
          manifoldMorseIndex 𝓘(ℝ, E) f₃ s =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 := by
  rcases hx₀.lt_or_gt with ht | ht
  · -- A tree of negative length: restrict a slice chart of the trees of the first shape to the
    -- open half-space of negative lengths, where the tree slice consists of these trees.
    obtain ⟨Q, hxQ, hQ, hs, -, hdim⟩ := exists_isSliceChart_morseTree hX₀ hX₃ hX₁ hX₂ hf₀
      (hY.contMDiff_flow_neg_fst.of_le (by simp))
      ((hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht.le).1 hx)
      (h.isTreeTransverseAt_of_fst_neg hx ht)
    refine exists_isSliceChart_of_restr hQ hs (isOpen_Iio.prod isOpen_univ) hxQ ⟨ht, mem_univ _⟩
      (fun ⟨t, v⟩ hy ↦ ?_) (by omega)
    obtain ⟨ht' : t < 0, -⟩ := hy
    rw [mem_sep_iff, hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht'.le]
    exact and_iff_left ht'.ne
  · -- A tree of positive length: restrict a slice chart of the trees of the second shape to the
    -- open half-space of positive lengths.
    obtain ⟨Q, hxQ, hQ, hs, -, hdim⟩ := exists_isSliceChart_morseTree hX₀ hX₁ hX₂ hX₃ hf₀
      (hY'.contMDiff_flow_uncurry.of_le (by simp))
      ((hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht.le).1 hx)
      (h.isTreeTransverseAt_of_fst_pos hx ht)
    refine exists_isSliceChart_of_restr hQ hs (isOpen_Ioi.prod isOpen_univ) hxQ ⟨ht, mem_univ _⟩
      (fun ⟨t, v⟩ hy ↦ ?_) (by omega)
    obtain ⟨ht' : 0 < t, -⟩ := hy
    rw [mem_sep_iff, hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht'.le]
    exact and_iff_left ht'.ne'

/-- **The trees of nonzero length form a manifold.** For Morse–Smale trees, with `f₀` Morse, the
trees of nonzero length from `p` to `q`, `r` and `s` form, if there are any, a `C¹` manifold
modelled on a subspace of dimension `ind p - ind q - ind r - ind s + 1`, with a `C¹` inclusion into
`ℝ × M`. When `ind p = ind q + ind r + ind s` it is one-dimensional. -/
theorem exists_morseTreeSlice_fst_ne_zero_isManifold (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hne : {x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | x.1 ≠ 0}.Nonempty) :
    ∃ L : Submodule ℝ (ℝ × E),
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
          manifoldMorseIndex 𝓘(ℝ, E) f₃ s =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ∧
      ∃ C : ChartedSpace L ↥{x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | x.1 ≠ 0},
        letI := C
        IsManifold 𝓘(ℝ, L) 1 ↥{x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | x.1 ≠ 0} ∧
        ContMDiff 𝓘(ℝ, L) (𝓘(ℝ).prod 𝓘(ℝ, E)) 1
          (Subtype.val : ↥{x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s | x.1 ≠ 0} →
            ℝ × M) := by
  obtain ⟨x₀, hx₀, hx₀t⟩ := hne
  obtain ⟨-, L, -, -, -, hL⟩ := h.exists_isSliceChart_morseTreeSlice_fst_ne_zero hf₀ hx₀ hx₀t
  refine ⟨L, hL, exists_isManifold_of_finrankSubspaceCharts (L := L) fun x hx ↦ ?_⟩
  obtain ⟨Q, V, hxQ, hQ, hmem, hV⟩ := h.exists_isSliceChart_morseTreeSlice_fst_ne_zero hf₀ hx.1 hx.2
  refine ⟨Q, V, hxQ, fun w hw ↦ ?_, fun w hw ↦ ?_, isSliceChart_iff.1 hmem, by omega⟩
  · have := contMDiffAt_of_mem_maximalAtlas hQ hw
    rwa [← modelWithCornersSelf_prod] at this
  · have := contMDiffAt_symm_of_mem_maximalAtlas hQ hw
    rwa [← modelWithCornersSelf_prod] at this

end IsMorseSmaleTree

end IsAdaptedPseudoGradient

end TauCeti
