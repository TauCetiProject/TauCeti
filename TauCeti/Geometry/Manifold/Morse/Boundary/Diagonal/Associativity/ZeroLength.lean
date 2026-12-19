/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Manifold
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.TangentCone.Curve
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# Trees of length zero are interior points of the tree slice

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`
of dimension `n`, with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them, and
let `p`, `q`, `r` and `s` be critical points with `ind p = ind q + ind r + ind s`. The tree slice
`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice` from `p` to `q`, `r` and `s` is then
one-dimensional, and its ends count the defects of the associativity homotopy of the Morse cup
product. Away from length zero it is a `C¹` curve
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_morseTreeSlice_fst_ne_zero_isManifold`).
At length zero the trees of the two shapes meet at a four-valent vertex
`v ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`, and this file shows that for
Morse–Smale trees such a vertex is not an end: near it, the tree slice is an arc crossing length
zero once, on which the length is a coordinate
(`IsMorseSmaleTree.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
So the trees of negative length near `(0, v)`, of the first shape, continue through `(0, v)` into
the trees of positive length, of the second shape, and no tree of length zero is an end of the
one-dimensional tree slice.

**Transversality at a four-valent vertex.** The Morse–Smale condition at a tree `x = (0, v)` of
length zero is the transversality of the tree map of `Prod.snd` with a fixed length, which says
that the four tangent spaces at `v` are in general position. This condition is symmetric in the
four sets (`TauCeti.IsTreeTransverseAt.snd_bot_rotate`). For a map `Φ : ℝ × M → M` with
`Φ (0, w) = w`, such as `(t, w) ↦ Φ_{Y'}^t(w)` and `(t, w) ↦ Φ_Y^{-t}(w)`, the derivative of `Φ` at
`x` is the identity on `0 × T_v M`, so the tree map of `Φ` is transverse at `x` with a moving
length (`TauCeti.IsTreeTransverseAt.of_snd_bot`). When the codimensions of the four tangent spaces
add up to `n`, the tangent spaces meet in `0`, so no nonzero vector of the tree tangent space of
`Φ` at `x` has length component `0`
(`TauCeti.IsTreeTransverseAt.eq_zero_of_mk_zero_mem_treeTangent`).

**The arc through a four-valent vertex.** Extend the trees of each shape to all lengths: the
points `(t, w)` with `w ∈ W^u_{X₀}(p) ∩ W^s_{X₃}(s)` and `Φ_Y^{-t}(w) ∈ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`,
and those with `w ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` and `Φ_{Y'}^t(w) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`. Each
set is flattened near `(0, v)` by a slice chart onto its tree tangent space
(`TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_morseTree`), a line not contained in
`0 × T_v M`. So the length has nonzero derivative along each of these curves, and parametrizes it
near `(0, v)` (`TauCeti.IsSliceChart.exists_image_eq_inter_of_mvfderiv_ne_zero`). The tree slice
near `(0, v)` is the part of the first curve of length at most `0` together with the part of the
second curve of length at least `0`.

The orientations of the two halves of the arc, and the broken trees at the ends of the tree slice,
are not treated here.

## Main declarations

* `TauCeti.IsTreeTransverseAt.of_snd_bot`, `TauCeti.IsTreeTransverseAt.snd_bot_rotate` and
  `TauCeti.IsTreeTransverseAt.eq_zero_of_mk_zero_mem_treeTangent`: transversality at a four-valent
  vertex.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleTree.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero`: near a tree of length
  zero, a one-dimensional tree slice is an arc parametrized by the length.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions and their moduli spaces).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (moduli spaces of flow trees
  modelled on metric trees with three leaves).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Transversality at a four-valent vertex -/

section TreeTransverse

variable {Φ : ℝ × M → M} {A B C C' : Set M} {x : ℝ × M}

/-- The derivative of `Prod.snd` on `(0, w)`. -/
private theorem mfderiv_snd_apply_zero (w : E) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × M → M) x ((0 : ℝ), w) = w := by
  rw [mfderiv_snd]
  rfl

/-- The derivative of a tree map on `(0, w)`, when that of `Φ` is the identity there. -/
private theorem treeMap_apply_mk_zero {Ψ : ℝ × M → M}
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
  exact (treeMap_apply_mk_zero hdΦ w).trans (treeMap_apply_mk_zero mfderiv_snd_apply_zero w).symm

/-- **General position of four tangent spaces does not depend on their order.** Transversality
of the tree map of `Prod.snd` with a fixed length to `A × B × C × C'` gives it to
`A × C' × B × C`. -/
theorem IsTreeTransverseAt.snd_bot_rotate (h : IsTreeTransverseAt E Prod.snd ⊥ A B C C' x) :
    IsTreeTransverseAt E Prod.snd ⊥ A C' B C x := by
  rw [isTreeTransverseAt_iff, eq_top_iff] at h ⊢
  rintro ⟨a, b, c, d⟩ -
  obtain ⟨_, ⟨⟨t, w⟩, hv, rfl⟩, z, hz, hyz⟩ :=
    Submodule.mem_sup.1 (h (Submodule.mem_top (x := (a, c, d, b))))
  obtain rfl : t = 0 := by simpa using hv.1
  replace hyz : ((w, w, w, w) : E × E × E × E) + z = (a, c, d, b) :=
    (congrArg (· + z) (treeMap_apply_mk_zero mfderiv_snd_apply_zero w)).symm.trans hyz
  obtain ⟨z₁, z₂, z₃, z₄⟩ := z
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hyz
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hyz
  refine Submodule.mem_sup.2 ⟨_, ⟨((0 : ℝ), w), hv, rfl⟩, (z₁, z₄, z₂, z₃),
    ⟨hz.1, hz.2.2.2, hz.2.1, hz.2.2.1⟩, ?_⟩
  exact congrArg (· + (z₁, z₄, z₂, z₃)) (treeMap_apply_mk_zero mfderiv_snd_apply_zero w)

variable [FiniteDimensional ℝ E]

/-- **At a four-valent vertex in general position, tree tangent vectors change the length.** Let
the tree map of `Prod.snd` be transverse at `x` to `A × B × C × C'` with a fixed length, where the
codimensions of the tangent spaces of the four sets at `x.2` add up to `dim E`. If `Φ x = x.2` and
the derivative of `Φ` at `x` is the identity on `0 × E`, then a vector `(0, w)` of the tree tangent
space of `Φ` at `x` is `0`: the four tangent spaces meet in `0`. -/
theorem IsTreeTransverseAt.eq_zero_of_mk_zero_mem_treeTangent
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
  · exact (treeMap_apply_mk_zero (mfderiv_snd_apply_zero (x := x)) w).symm ▸
      ⟨hA, hB, hdΦ w ▸ hC, hdΦ w ▸ hC'⟩

end TreeTransverse

/-! ### Trees near a four-valent vertex -/

attribute [local instance low] chartedSpaceProd

section Arc

/-- A map `Φ : ℝ × M → M` with `Φ (0, v) = v` has derivative the identity on `(0, w)` at
`(0, v)`. -/
private theorem mfderiv_apply_mk_zero_of_forall {Φ : ℝ × M → M} (hΦ0 : ∀ v, Φ (0, v) = v) {v : M}
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ (0, v)) (w : E) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ (0, v) ((0 : ℝ), w) = w := by
  have hcomp := hΦ.hasMFDerivAt.comp v
    ((hasMFDerivAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (0 : ℝ) v).prodMk (hasMFDerivAt_id v))
  have hid : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (id : M → M) v _ :=
    hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hΦ0 y).symm)
  exact DFunLike.congr_fun (hid.mfderiv.symm.trans mfderiv_id) w

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] {Φ : ℝ × M → M} {A B C C' : Set M}
  {x : ℝ × M} {S : Set (ℝ × M)}

/-- **Trees of one shape through a four-valent vertex form an arc parametrized by length.** Let
`x = (0, v)` be a tree of length zero for a `C¹` map `Φ : ℝ × M → M` with `Φ (0, w) = w`, where
the tangent spaces of `A`, `B`, `C` and `C'` at `v` are in general position with codimensions
adding up to `dim E`. If a slice chart flattens a set `S` of trees onto the one-dimensional tree
tangent space of `Φ` at `x`, which spans the tangent cone of `S`, then near `x` the set `S` is the
image of an open set of lengths containing `0` under a continuous map `c` with `(c t).1 = t`. -/
private theorem exists_image_eq_inter_of_fst_eq_zero (hΦ0 : ∀ v, Φ (0, v) = v)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φ) (hx0 : x.1 = 0)
    (h : IsTreeTransverseAt E Prod.snd ⊥ A B C C' x)
    (hdim : Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C x.2)) +
        Module.finrank ℝ (E ⧸ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' x.2)) =
      Module.finrank ℝ E)
    {q : OpenPartialHomeomorph (ℝ × M) (ℝ × E)} (hxq : x ∈ q.source)
    (hq : q ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M))
    (hs : IsSliceChart q (treeTangent E Φ A B C C' x : Set (ℝ × E)) S) (hxS : x ∈ S)
    (hT : Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E)) S x) =
      treeTangent E Φ A B C C' x)
    (h1 : Module.finrank ℝ (treeTangent E Φ A B C C' x) = 1) :
    ∃ (U : Set (ℝ × M)) (T : Set ℝ) (c : ℝ → ℝ × M), IsOpen U ∧ x ∈ U ∧ IsOpen T ∧
      (0 : ℝ) ∈ T ∧ ContinuousOn c T ∧ (∀ t ∈ T, (c t).1 = t) ∧ S ∩ U = c '' T := by
  obtain ⟨t, v⟩ := x
  obtain rfl : t = 0 := hx0
  have hdΦ := mfderiv_apply_mk_zero_of_forall hΦ0 (hΦ.mdifferentiableAt one_ne_zero (x := (0, v)))
  -- A nonzero tangent vector of the trees at `(0, v)` has nonzero length component, since the
  -- four tangent spaces at the four-valent vertex `v` meet in `0`.
  obtain ⟨τ, hτ, hτ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 h1.ge)
  have hτ1 : τ.1 ≠ 0 := fun hτ1 ↦ hτ0 <| Prod.ext hτ1 <|
    h.eq_zero_of_mk_zero_mem_treeTangent hdim (hΦ0 v) hdΦ
      (by rw [show ((0 : ℝ), τ.2) = τ from Prod.ext hτ1.symm rfl]; exact hτ)
  have : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := isManifold_chartedSpaceProd
  have hq' : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := by
    rw [modelWithCornersSelf_prod]
    exact hq
  have hτ' : τ ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × E) S (0, v)) := by
    rw [modelWithCornersSelf_prod, hT]
    exact hτ
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) 1 Prod.fst ((0 : ℝ), v) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiffAt_fst
  have hgτ : mvfderiv 𝓘(ℝ, ℝ × E) Prod.fst ((0 : ℝ), v) τ ≠ 0 := by
    rw [modelWithCornersSelf_prod]
    -- `mvfderiv` of a real function is its `mfderiv` followed by the identity of `ℝ`. The vector
    -- `τ` is stated in `ℝ × E` rather than in the tangent space, so the unfolding lemma
    -- `mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply` does not rewrite here.
    change mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) Prod.fst ((0 : ℝ), v) τ ≠ 0
    rw [mfderiv_fst]
    exact hτ1
  exact hs.exists_image_eq_inter_of_mvfderiv_ne_zero one_ne_zero hq' h1 hxq hxS hg hτ' hgτ

end Arc

section Glue

variable {X : Type*}

/-- A point `(t, w)` lies on an arc `c '' T` parametrized by its first coordinate exactly when
`t ∈ T` and `w` is the second coordinate of `c t`. -/
private theorem mk_mem_inter_iff {S U : Set (ℝ × X)} {T : Set ℝ} {c : ℝ → ℝ × X}
    (hfst : ∀ t ∈ T, (c t).1 = t) (heq : S ∩ U = c '' T) {t : ℝ} {w : X} :
    (t, w) ∈ S ∩ U ↔ t ∈ T ∧ (c t).2 = w := by
  rw [heq]
  refine ⟨fun ⟨t', ht', hct'⟩ ↦ ?_, fun ⟨ht, hw⟩ ↦ ⟨t, ht, Prod.ext (hfst t ht) hw⟩⟩
  obtain rfl : t' = t := by rw [← hfst t' ht', hct']
  exact ⟨ht', by rw [hct']⟩

variable [TopologicalSpace X]

/-- **Gluing two half-arcs at length zero.** Let `Z` agree with `Sm` at nonpositive lengths and with
`Sp` at nonnegative lengths, and let `Sm` and `Sp` be, near `(0, v) ∈ Z`, arcs parametrized by the
length. Then near `(0, v)` the set `Z` is an arc `t ↦ (t, γ t)`, `-ε < t < ε`, following the first
arc for `t ≤ 0` and the second for `t ≥ 0`. -/
private theorem exists_inter_eq_image_of_arcs {Z Sm Sp Um Up : Set (ℝ × X)} {Tm Tp : Set ℝ}
    {cm cp : ℝ → ℝ × X} {v : X} (hZm : ∀ y : ℝ × X, y.1 ≤ 0 → (y ∈ Z ↔ y ∈ Sm))
    (hZp : ∀ y : ℝ × X, 0 ≤ y.1 → (y ∈ Z ↔ y ∈ Sp)) (hUm : IsOpen Um) (hUp : IsOpen Up)
    (hTm : IsOpen Tm) (hTp : IsOpen Tp) (h0m : (0 : ℝ) ∈ Tm) (h0p : (0 : ℝ) ∈ Tp)
    (hcm : ContinuousOn cm Tm) (hcp : ContinuousOn cp Tp) (hfm : ∀ t ∈ Tm, (cm t).1 = t)
    (hfp : ∀ t ∈ Tp, (cp t).1 = t) (heqm : Sm ∩ Um = cm '' Tm) (heqp : Sp ∩ Up = cp '' Tp)
    (hv : ((0 : ℝ), v) ∈ Z) (hvm : ((0 : ℝ), v) ∈ Um) (hvp : ((0 : ℝ), v) ∈ Up) :
    ∃ U : Set (ℝ × X), IsOpen U ∧ ((0 : ℝ), v) ∈ U ∧ ∃ ε > 0, ∃ γ : ℝ → X,
      ContinuousOn γ (Ioo (-ε) ε) ∧ γ 0 = v ∧ Z ∩ U = (fun t ↦ (t, γ t)) '' Ioo (-ε) ε := by
  have hcm0 : cm 0 = (0, v) :=
    Prod.ext (hfm 0 h0m) ((mk_mem_inter_iff hfm heqm).1 ⟨(hZm _ le_rfl).1 hv, hvm⟩).2
  have hcp0 : cp 0 = (0, v) :=
    Prod.ext (hfp 0 h0p) ((mk_mem_inter_iff hfp heqp).1 ⟨(hZp _ le_rfl).1 hv, hvp⟩).2
  -- Near length `0` both arcs are defined and each stays in the neighbourhood of the other.
  obtain ⟨ε, hε, hεT⟩ : ∃ ε > 0, Ioo (-ε) ε ⊆ Tm ∩ Tp ∩ cm ⁻¹' Up ∩ cp ⁻¹' Um := by
    have hm := hcm.continuousAt (hTm.mem_nhds h0m)
    have hp := hcp.continuousAt (hTp.mem_nhds h0p)
    rw [ContinuousAt, hcm0] at hm
    rw [ContinuousAt, hcp0] at hp
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (inter_mem
      (hTm.mem_nhds h0m) (hTp.mem_nhds h0p)) (hm (hUp.mem_nhds hvp))) (hp (hUm.mem_nhds hvm)))
    exact ⟨ε, hε, by rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at h⟩
  refine ⟨Um ∩ Up ∩ Ioo (-ε) ε ×ˢ univ, (hUm.inter hUp).inter (isOpen_Ioo.prod isOpen_univ),
    ⟨⟨hvm, hvp⟩, ⟨neg_neg_iff_pos.2 hε, hε⟩, trivial⟩, ε, hε,
    fun t ↦ if t ≤ 0 then (cm t).2 else (cp t).2, ?_, by simp [hcm0], ?_⟩
  · refine ContinuousOn.if (fun t ht ↦ ?_)
      (continuous_snd.comp_continuousOn (hcm.mono fun t ht ↦ (hεT ht.1).1.1.1))
      (continuous_snd.comp_continuousOn (hcp.mono fun t ht ↦ (hεT ht.1).1.1.2))
    obtain rfl : t = 0 := frontier_Iic_subset (0 : ℝ) ht.2
    simp [hcm0, hcp0]
  refine Subset.antisymm (fun ⟨t, w⟩ ⟨hZ, ⟨hm, hp⟩, ht, _⟩ ↦ ⟨t, ht, ?_⟩) ?_
  · by_cases h : t ≤ 0
    · simp [h, ((mk_mem_inter_iff hfm heqm).1 ⟨(hZm (t, w) h).1 hZ, hm⟩).2]
    · simp [h, ((mk_mem_inter_iff hfp heqp).1 ⟨(hZp (t, w) (not_le.1 h).le).1 hZ, hp⟩).2]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨⟨⟨htm, htp⟩, hcmU⟩, hcpU⟩ := hεT ht
    by_cases h : t ≤ 0
    · have hc : cm t = (t, (cm t).2) := Prod.ext (hfm t htm) rfl
      obtain ⟨hS, hU⟩ : cm t ∈ Sm ∩ Um := heqm ▸ mem_image_of_mem cm htm
      simp only [h, ↓reduceIte]
      rw [← hc]
      exact ⟨(hZm _ (hc ▸ h)).2 hS, ⟨hU, hcmU⟩, hc ▸ ht, trivial⟩
    · have hc : cp t = (t, (cp t).2) := Prod.ext (hfp t htp) rfl
      obtain ⟨hS, hU⟩ : cp t ∈ Sp ∩ Up := heqp ▸ mem_image_of_mem cp htp
      simp only [h, ↓reduceIte]
      rw [← hc]
      exact ⟨(hZp _ (hc ▸ (not_le.1 h).le)).2 hS, ⟨hcpU, hU⟩, hc ▸ ht, trivial⟩

end Glue

namespace IsAdaptedPseudoGradient.IsMorseSmaleTree

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {p q r s : M} {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'} {x : ℝ × M}

/-- **Trees of length zero are interior points of a one-dimensional tree slice.** For Morse–Smale
trees, with `f₀` Morse and `ind p = ind q + ind r + ind s`, let `x` be a tree of length zero from
`p` to `q`, `r` and `s`. Then near `x` the tree slice is an arc parametrized by the length: for some
open neighbourhood `U` of `x` and some `ε > 0`, the trees in `U` are the points `(t, γ t)` with
`-ε < t < ε`, for a map `γ` continuous on `(-ε, ε)` with `γ 0 = x.2`. In particular `x` is not an
end of the tree slice. -/
theorem exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hx0 : x.1 = 0) :
    ∃ U : Set (ℝ × M), IsOpen U ∧ x ∈ U ∧ ∃ ε > 0, ∃ γ : ℝ → M,
      ContinuousOn γ (Ioo (-ε) ε) ∧ γ 0 = x.2 ∧
      hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ U = (fun t ↦ (t, γ t)) '' Ioo (-ε) ε := by
  obtain ⟨t, v⟩ := x
  obtain rfl : t = 0 := hx0
  obtain ⟨hp, hq, hr, hs⟩ := (hX₀.mk_zero_mem_morseTreeSlice_iff hX₁ hX₂ hX₃ hY hY').1 hx
  have h0 := h.isTreeTransverseAt_of_fst_eq_zero hx rfl
  have hcodim := finrank_quotient_add_finrank_quotient_add_finrank_quotient_add hX₀ hX₁ hX₂ hX₃
    hf₀ hp hq hr hs
  -- The trees of the first shape, `Φ_Y^{-t}(w) ∈ W^s(q) ∩ W^s(r)` with `w ∈ W^u(p) ∩ W^s(s)`,
  -- extended to all lengths, form near `(0, v)` an arc parametrized by the length.
  set Φm : ℝ × M → M := fun y ↦ hY.flow (-y.1) y.2
  have hΦm0 (w : M) : Φm (0, w) = w := by simp [Φm]
  have hΦm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φm :=
    (hY.contMDiff_flow_uncurry.comp ((contMDiff_fst.neg).prodMk contMDiff_snd)).of_le (by simp)
  have hxm : ((0 : ℝ), v) ∈ {y : ℝ × M | y.2 ∈ hX₀.flow.unstableSet p ∧
      y.2 ∈ hX₃.flow.stableSet s ∧ Φm y ∈ hX₁.flow.stableSet q ∧ Φm y ∈ hX₂.flow.stableSet r} :=
    ⟨hp, hs, (hΦm0 v).symm ▸ hq, (hΦm0 v).symm ▸ hr⟩
  obtain ⟨Qm, hxQm, hQm, hsm, hTm, hdimm⟩ := exists_isSliceChart_morseTree hX₀ hX₃ hX₁ hX₂ hf₀ hΦm
    hxm (h0.snd_bot_rotate.of_snd_bot (hΦm0 v)
      (mfderiv_apply_mk_zero_of_forall hΦm0 (hΦm.mdifferentiableAt one_ne_zero)))
  obtain ⟨Um, Tm, cm, hUm, hxUm, hTm', h0Tm, hcm, hfstm, heqm⟩ :=
    exists_image_eq_inter_of_fst_eq_zero hΦm0 hΦm rfl h0.snd_bot_rotate (by dsimp only; omega)
      hxQm hQm hsm hxm hTm (by omega)
  -- The trees of the second shape, `Φ_{Y'}^t(w) ∈ W^s(r) ∩ W^s(s)` with
  -- `w ∈ W^u(p) ∩ W^s(q)`, likewise.
  set Φp : ℝ × M → M := fun y ↦ hY'.flow y.1 y.2
  have hΦp0 (w : M) : Φp (0, w) = w := by simp [Φp]
  have hΦp : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 Φp :=
    hY'.contMDiff_flow_uncurry.of_le (by simp)
  have hxp : ((0 : ℝ), v) ∈ {y : ℝ × M | y.2 ∈ hX₀.flow.unstableSet p ∧
      y.2 ∈ hX₁.flow.stableSet q ∧ Φp y ∈ hX₂.flow.stableSet r ∧ Φp y ∈ hX₃.flow.stableSet s} :=
    ⟨hp, hq, (hΦp0 v).symm ▸ hr, (hΦp0 v).symm ▸ hs⟩
  obtain ⟨Qp, hxQp, hQp, hsp, hTp, hdimp⟩ := exists_isSliceChart_morseTree hX₀ hX₁ hX₂ hX₃ hf₀ hΦp
    hxp (h0.of_snd_bot (hΦp0 v)
      (mfderiv_apply_mk_zero_of_forall hΦp0 (hΦp.mdifferentiableAt one_ne_zero)))
  obtain ⟨Up, Tp, cp, hUp, hxUp, hTp', h0Tp, hcp, hfstp, heqp⟩ :=
    exists_image_eq_inter_of_fst_eq_zero hΦp0 hΦp rfl h0 (by dsimp only; omega)
      hxQp hQp hsp hxp hTp (by omega)
  -- The tree slice consists of the trees of the first shape at nonpositive lengths and of those
  -- of the second shape at nonnegative lengths.
  exact exists_inter_eq_image_of_arcs
    (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' hy)
    (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' hy) hUm hUp hTm' hTp'
    h0Tm h0Tp hcm hcp hfstm hfstp heqm heqp hx hxUm hxUp

end IsAdaptedPseudoGradient.IsMorseSmaleTree

end TauCeti
