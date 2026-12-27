/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Homotopy
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Basic
import TauCeti.Data.Set.Card

/-!
# The associativity homotopy of the mod-two Morse cup product

Let `f₀`, `f₁`, `f₂` and `f₃` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁`, `X₂` and `X₃` adapted to them. The two ways of bracketing a triple cup
product `a ∪ b ∪ c` of cochains of `f₁`, `f₂` and `f₃` count two kinds of broken flow trees with one
root and three leaves. The Morse cup product need not be associative on cochains; this file
develops the chain homotopy between the two bracketings that counts unbroken trees.

**Tree slices.** A *metric flow tree* from a critical point `p` of `f₀` to critical points `q`, `r`
and `s` of `f₁`, `f₂` and `f₃` has a root half-trajectory of `X₀` from `p`, an internal edge of
finite length `ℓ ≥ 0`, and three leaf half-trajectories of `X₁`, `X₂` and `X₃` going to `q`, `r`
and `s`. There are two shapes: the internal edge, a trajectory of a pseudo-gradient `Y` adapted to a
Morse function `g`, carries the leaves to `q` and `r`, or, a trajectory of a pseudo-gradient `Y'`
adapted to `g'`, carries the leaves to `r` and `s`. Recording a tree by its signed length `t`, equal
to `-ℓ` for the first shape and `ℓ` for the second, and by its root vertex `v`, the trees form the
*tree slice* `TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`, a subset of `ℝ × M`:

* for `t ≤ 0`, `v ∈ W^u_{X₀}(p) ∩ W^s_{X₃}(s)` and `Φ_Y^{-t}(v) ∈ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`;
* for `t ≥ 0`, `v ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` and `Φ_{Y'}^t(v) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`.

At `t = 0` the two shapes are the same four-valent vertex,
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`
(`TauCeti.IsAdaptedPseudoGradient.mk_zero_mem_morseTreeSlice_iff`), so the two families of trees
are one family over the line of signed lengths. For generic data the tree slice is a manifold of
dimension `ind p - ind q - ind r - ind s + 1`, so it is finite when
`ind p + 1 = ind q + ind r + ind s`.

**The associativity homotopy.** As for the Morse diagonal
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Basic`), this file develops, for an arbitrary
tree family `T : M → M → M → M → Set β` and arbitrary slice families `Sₗ`, `Sₗ'`, `Sᵣ` and `Sᵣ'`
for the two bracketings, the part of the argument that does not depend on what the slices are. The
**associativity homotopy** `H = TauCeti.morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T` is the trilinear map
sending linear forms `a`, `b` and `c` on the mod-two Morse chains of `f₁`, `f₂` and `f₃` to the
linear form on those of `f₀` whose value at `p` is the sum, over the triples `(q, r, s)` with
`ind q + ind r + ind s = ind p + 1`, of the number of points of `T p q r s` modulo two times
`a q * b r * c s` (`TauCeti.morseTreeHomotopy_apply_single`). It lowers the total degree by one.
It is the associativity homotopy `TauCeti.signedMorseTreeHomotopy` of the numbers of points of `T`
over `ZMod 2`, from `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Homotopy`.

**Broken trees.** For `ind p = ind q + ind r + ind s` the trees form a one-dimensional space, whose
ends are the trees broken in one of six ways:

* along the internal edge of the first shape, as its length tends to `∞`
  (`TauCeti.morseLeftBrokenTreeSet`): a point of `Sₗ p e s` and a point of `Sₗ' e q r` for a
  critical point `e` of `g`; they count the coefficients of `(a ∪ b) ∪ c`;
* along the internal edge of the second shape (`TauCeti.morseRightBrokenTreeSet`): a point of
  `Sᵣ p q e` and a point of `Sᵣ' e r s` for a critical point `e` of `g'`; they count the
  coefficients of `a ∪ (b ∪ c)`;
* at the root (`TauCeti.morseRootBrokenTreeSet`), counting `H(a, b, c) ∘ ∂₀`;
* at the first, second or third leaf (`TauCeti.morseFirstLeafBrokenTreeSet`,
  `TauCeti.morseSecondLeafBrokenTreeSet`, `TauCeti.morseThirdLeafBrokenTreeSet`), counting
  `H(a ∘ ∂₁, b, c)`, `H(a, b ∘ ∂₂, c)` and `H(a, b, c ∘ ∂₃)`.

When the slices are finite, these sets count the six terms of the associativity homotopy formula
(`TauCeti.morseCupProduct_morseCupProduct_left_apply_single`,
`TauCeti.morseCupProduct_morseCupProduct_right_apply_single`,
`TauCeti.morseTreeHomotopy_apply_morseBoundary_single` and
`TauCeti.morseTreeHomotopy_comp_morseBoundary_left_apply_single` with its `middle` and `right`
analogues). So the associativity homotopy satisfies

`(a ∪ b) ∪ c + a ∪ (b ∪ c) = δH(a, b, c) + H(δa, b, c) + H(a, δb, c) + H(a, b, δc)`

for all linear forms `a`, `b` and `c`, with `δa = a ∘ ∂`, exactly when the six kinds of broken trees
are evenly many in total (`TauCeti.morseCupProduct_morseCupProduct_add_eq_iff`). Over `ZMod 2` the
signs of the homotopy formula play no role. For the geometric data, `T` is the tree slice and the
four slice families are the Y-slices `TauCeti.IsAdaptedPseudoGradient.morseYSlice` of
`(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)`. The geometric half, that the
broken trees are then the ends of the compactified one-dimensional spaces of trees and so come in
pairs, needs the compactness and gluing of tree spaces and is not proved here: it is
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.even_ncard_ends_morseTreeSlice` in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Ends`. With it, the formula makes
the two bracketings of the cup products of cocycles `a`, `b` and `c` differ by the coboundary of
`H(a, b, c)`, which is the associativity of the cup product on cohomology.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`: the metric flow trees, recorded by their signed
  internal length and their root vertex.
* `TauCeti.IsAdaptedPseudoGradient.mk_zero_mem_morseTreeSlice_iff`: at length zero the two shapes
  are the same four-valent vertex.
* `TauCeti.IsAdaptedPseudoGradient.morseTreeFirstLeafStart`,
  `TauCeti.IsAdaptedPseudoGradient.morseTreeSecondLeafStart`,
  `TauCeti.IsAdaptedPseudoGradient.morseTreeThirdLeafStart`: the vertices at which the three leaves
  of a tree start.
* `TauCeti.IsAdaptedPseudoGradient.mem_morseTreeSlice_iff_mem_unstableSet_and_mem_stableSet`:
  the trees are the pairs whose root vertex lies on the unstable manifold of the root and whose
  leaves start on the stable manifolds of the leaves.
* `TauCeti.morseTreeCoeff`, `TauCeti.morseTreeHomotopy`: the coefficients of the associativity
  homotopy of a tree family, and the homotopy.
* `TauCeti.morseLeftBrokenTreeSet`, `TauCeti.morseRightBrokenTreeSet`: the trees broken along their
  internal edge.
* `TauCeti.IsAdaptedPseudoGradient.injOn_snd_morseRightBrokenTreeSet`,
  `TauCeti.IsAdaptedPseudoGradient.injOn_snd_morseLeftBrokenTreeSet`: for the Y-slices, a tree
  broken along its internal edge is determined by its two vertices.
* `TauCeti.morseRootBrokenTreeSet`, `TauCeti.morseFirstLeafBrokenTreeSet`,
  `TauCeti.morseSecondLeafBrokenTreeSet`, `TauCeti.morseThirdLeafBrokenTreeSet`: the trees broken
  at the root and at the leaves.
* `TauCeti.morseCupProduct_morseCupProduct_add_eq_iff`: the associativity homotopy formula holds
  exactly when the broken trees are evenly many.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (products and their associativity by
  counting flow trees for several Morse functions).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (metric trees with three leaves and the associativity homotopy).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {α β : Type*}

/-! ### Tree slices -/

namespace IsAdaptedPseudoGradient

section TreeSlice

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
  (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y')

/-- The **tree slice** from `p` to `q`, `r` and `s`: the metric flow trees with a root
half-trajectory of `X₀` from `p`, an internal edge of length `ℓ ≥ 0` and leaf half-trajectories of
`X₁`, `X₂` and `X₃` to `q`, `r` and `s`, recorded by their signed length `t` and their root vertex
`v`. For `t ≤ 0` the internal edge is a trajectory of `Y` of length `-t` carrying the leaves to `q`
and `r`, the leaf to `s` starting at `v`; for `t ≥ 0` it is a trajectory of `Y'` of length `t`
carrying the leaves to `r` and `s`, the leaf to `q` starting at `v`. -/
noncomputable def morseTreeSlice (p q r s : M) : Set (ℝ × M) :=
  {x | x.1 ≤ 0 ∧ x.2 ∈ hX₀.flow.unstableSet p ∧ x.2 ∈ hX₃.flow.stableSet s ∧
      hY.flow (-x.1) x.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-x.1) x.2 ∈ hX₂.flow.stableSet r} ∪
    {x | 0 ≤ x.1 ∧ x.2 ∈ hX₀.flow.unstableSet p ∧ x.2 ∈ hX₁.flow.stableSet q ∧
      hY'.flow x.1 x.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow x.1 x.2 ∈ hX₃.flow.stableSet s}

/-- Membership in the tree slice. -/
@[simp]
theorem mem_morseTreeSlice {p q r s : M} {x : ℝ × M} :
    x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ↔
      (x.1 ≤ 0 ∧ x.2 ∈ hX₀.flow.unstableSet p ∧ x.2 ∈ hX₃.flow.stableSet s ∧
        hY.flow (-x.1) x.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-x.1) x.2 ∈ hX₂.flow.stableSet r) ∨
      (0 ≤ x.1 ∧ x.2 ∈ hX₀.flow.unstableSet p ∧ x.2 ∈ hX₁.flow.stableSet q ∧
        hY'.flow x.1 x.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow x.1 x.2 ∈ hX₃.flow.stableSet s) :=
  Iff.rfl

/-- **Trees of the first shape.** For `t ≤ 0`, a tree of signed length `t` with root vertex `v` is
a point `v ∈ W^u_{X₀}(p) ∩ W^s_{X₃}(s)` whose image under the flow of `Y` for time `-t` lies in
`W^s_{X₁}(q) ∩ W^s_{X₂}(r)`. -/
theorem mk_mem_morseTreeSlice_iff_of_nonpos {p q r s v : M} {t : ℝ} (ht : t ≤ 0) :
    (t, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ↔
      v ∈ hX₀.flow.unstableSet p ∧ v ∈ hX₃.flow.stableSet s ∧
        hY.flow (-t) v ∈ hX₁.flow.stableSet q ∧ hY.flow (-t) v ∈ hX₂.flow.stableSet r := by
  rw [mem_morseTreeSlice]
  refine ⟨fun h ↦ h.elim (fun h ↦ h.2) fun h ↦ ?_, fun h ↦ Or.inl ⟨ht, h⟩⟩
  -- A tree of the second shape with `t ≤ 0` has length `0`, where both shapes agree.
  obtain rfl : t = 0 := le_antisymm ht h.1
  simp only [neg_zero, Flow.map_zero_apply] at h ⊢
  exact ⟨h.2.1, h.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

/-- **Trees of the second shape.** For `t ≥ 0`, a tree of signed length `t` with root vertex `v` is
a point `v ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` whose image under the flow of `Y'` for time `t` lies in
`W^s_{X₂}(r) ∩ W^s_{X₃}(s)`. -/
theorem mk_mem_morseTreeSlice_iff_of_nonneg {p q r s v : M} {t : ℝ} (ht : 0 ≤ t) :
    (t, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ↔
      v ∈ hX₀.flow.unstableSet p ∧ v ∈ hX₁.flow.stableSet q ∧
        hY'.flow t v ∈ hX₂.flow.stableSet r ∧ hY'.flow t v ∈ hX₃.flow.stableSet s := by
  rw [mem_morseTreeSlice]
  refine ⟨fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ h.2, fun h ↦ Or.inr ⟨ht, h⟩⟩
  -- A tree of the first shape with `t ≥ 0` has length `0`, where both shapes agree.
  obtain rfl : t = 0 := le_antisymm h.1 ht
  simp only [neg_zero, Flow.map_zero_apply] at h ⊢
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩

/-- **At length zero the two shapes agree.** A tree of length zero with root vertex `v` is a
four-valent vertex: a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`. -/
theorem mk_zero_mem_morseTreeSlice_iff {p q r s v : M} :
    (0, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ↔
      v ∈ hX₀.flow.unstableSet p ∧ v ∈ hX₁.flow.stableSet q ∧ v ∈ hX₂.flow.stableSet r ∧
        v ∈ hX₃.flow.stableSet s := by
  rw [mk_mem_morseTreeSlice_iff_of_nonneg _ _ _ _ _ _ le_rfl, Flow.map_zero_apply]

end TreeSlice

/-! ### The vertices at which the leaves start -/

section Vertices

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y')

/-- The vertex of a tree `x` at which its first leaf starts: the inner vertex `Φ_Y^{-x.1}(x.2)`
for `x.1 ≤ 0` and the root vertex `x.2` for `x.1 ≥ 0`. -/
noncomputable def morseTreeFirstLeafStart (x : ℝ × M) : M :=
  hY.flow (max (-x.1) 0) x.2

/-- The vertex of a tree `x` at which its second leaf starts, the inner vertex: `Φ_Y^{-x.1}(x.2)`
for `x.1 ≤ 0` and `Φ_{Y'}^{x.1}(x.2)` for `x.1 ≥ 0`. -/
noncomputable def morseTreeSecondLeafStart (x : ℝ × M) : M :=
  hY'.flow (max x.1 0) (hY.flow (max (-x.1) 0) x.2)

/-- The vertex of a tree `x` at which its third leaf starts: the root vertex `x.2` for `x.1 ≤ 0`
and the inner vertex `Φ_{Y'}^{x.1}(x.2)` for `x.1 ≥ 0`. -/
noncomputable def morseTreeThirdLeafStart (x : ℝ × M) : M :=
  hY'.flow (max x.1 0) x.2

/-- The vertex at which the first leaf starts depends continuously on the tree. -/
theorem continuous_morseTreeFirstLeafStart :
    Continuous (morseTreeFirstLeafStart hY : ℝ × M → M) :=
  hY.contMDiff_flow_uncurry.continuous.comp
    (by fun_prop : Continuous fun x : ℝ × M ↦ (max (-x.1) 0, x.2))

/-- The vertex at which the second leaf starts depends continuously on the tree. -/
theorem continuous_morseTreeSecondLeafStart :
    Continuous (morseTreeSecondLeafStart hY hY' : ℝ × M → M) :=
  hY'.contMDiff_flow_uncurry.continuous.comp
    ((by fun_prop : Continuous fun x : ℝ × M ↦ max x.1 0).prodMk
      (continuous_morseTreeFirstLeafStart hY))

/-- The vertex at which the third leaf starts depends continuously on the tree. -/
theorem continuous_morseTreeThirdLeafStart :
    Continuous (morseTreeThirdLeafStart hY' : ℝ × M → M) :=
  hY'.contMDiff_flow_uncurry.continuous.comp
    (by fun_prop : Continuous fun x : ℝ × M ↦ (max x.1 0, x.2))

variable {x : ℝ × M}

/-- For a tree of nonnegative length, the first leaf starts at the root vertex. -/
theorem morseTreeFirstLeafStart_of_nonneg (hx : 0 ≤ x.1) :
    morseTreeFirstLeafStart hY x = x.2 := by
  rw [morseTreeFirstLeafStart, max_eq_right (neg_nonpos.2 hx), Flow.map_zero_apply]

/-- For a tree of nonpositive length, the first leaf starts at the inner vertex. -/
theorem morseTreeFirstLeafStart_of_nonpos (hx : x.1 ≤ 0) :
    morseTreeFirstLeafStart hY x = hY.flow (-x.1) x.2 := by
  rw [morseTreeFirstLeafStart, max_eq_left (neg_nonneg.2 hx)]

/-- For a tree of nonnegative length, the second leaf starts at the inner vertex. -/
theorem morseTreeSecondLeafStart_of_nonneg (hx : 0 ≤ x.1) :
    morseTreeSecondLeafStart hY hY' x = hY'.flow x.1 x.2 := by
  rw [morseTreeSecondLeafStart, max_eq_left hx, max_eq_right (neg_nonpos.2 hx),
    Flow.map_zero_apply]

/-- For a tree of nonpositive length, the second leaf starts at the inner vertex. -/
theorem morseTreeSecondLeafStart_of_nonpos (hx : x.1 ≤ 0) :
    morseTreeSecondLeafStart hY hY' x = hY.flow (-x.1) x.2 := by
  rw [morseTreeSecondLeafStart, max_eq_right hx, max_eq_left (neg_nonneg.2 hx),
    Flow.map_zero_apply]

/-- For a tree of nonnegative length, the third leaf starts at the inner vertex. -/
theorem morseTreeThirdLeafStart_of_nonneg (hx : 0 ≤ x.1) :
    morseTreeThirdLeafStart hY' x = hY'.flow x.1 x.2 := by
  rw [morseTreeThirdLeafStart, max_eq_left hx]

/-- For a tree of nonpositive length, the third leaf starts at the root vertex. -/
theorem morseTreeThirdLeafStart_of_nonpos (hx : x.1 ≤ 0) :
    morseTreeThirdLeafStart hY' x = x.2 := by
  rw [morseTreeThirdLeafStart, max_eq_right hx, Flow.map_zero_apply]

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}

/-- **Trees by their vertices.** A pair `x` is a tree from `p` to `q`, `r` and `s` exactly when its
root vertex lies on `W^u_{X₀}(p)` and its three leaves start on `W^s_{X₁}(q)`, `W^s_{X₂}(r)` and
`W^s_{X₃}(s)`. -/
theorem mem_morseTreeSlice_iff_mem_unstableSet_and_mem_stableSet {p q r s : M} :
    x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ↔
      x.2 ∈ hX₀.flow.unstableSet p ∧ morseTreeFirstLeafStart hY x ∈ hX₁.flow.stableSet q ∧
        morseTreeSecondLeafStart hY hY' x ∈ hX₂.flow.stableSet r ∧
        morseTreeThirdLeafStart hY' x ∈ hX₃.flow.stableSet s := by
  rcases le_total x.1 0 with ht | ht
  · refine (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (v := x.2) ht).trans ?_
    rw [morseTreeFirstLeafStart_of_nonpos hY ht, morseTreeSecondLeafStart_of_nonpos hY hY' ht,
      morseTreeThirdLeafStart_of_nonpos hY' ht]
    tauto
  · refine (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (v := x.2) ht).trans ?_
    rw [morseTreeFirstLeafStart_of_nonneg hY ht, morseTreeSecondLeafStart_of_nonneg hY hY' ht,
      morseTreeThirdLeafStart_of_nonneg hY' ht]

/-- The root vertex of a tree from `p` to `q`, `r` and `s` lies on `W^u_{X₀}(p)`, and its three
leaves start on `W^s_{X₁}(q)`, `W^s_{X₂}(r)` and `W^s_{X₃}(s)`. -/
theorem mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice {p q r s : M}
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    x.2 ∈ hX₀.flow.unstableSet p ∧ morseTreeFirstLeafStart hY x ∈ hX₁.flow.stableSet q ∧
      morseTreeSecondLeafStart hY hY' x ∈ hX₂.flow.stableSet r ∧
      morseTreeThirdLeafStart hY' x ∈ hX₃.flow.stableSet s :=
  (mem_morseTreeSlice_iff_mem_unstableSet_and_mem_stableSet hY hY').1 hx

end Vertices

end IsAdaptedPseudoGradient

/-! ### The associativity homotopy -/

section Definitions

variable {f₀ f₁ f₂ f₃ g g' : M → ℝ} {Sₗ Sₗ' Sᵣ Sᵣ' : M → M → M → Set α}
  {T : M → M → M → M → Set β}

variable (f₀ f₁ f₂ f₃ T) in
/-- The coefficient of `(q, r, s)` in the associativity homotopy of the tree family `T` at `p`, for
critical points `p`, `q`, `r` and `s` of `f₀`, `f₁`, `f₂` and `f₃`: the number of points of
`T p q r s` modulo two when `ind p + 1 = ind q + ind r + ind s`, and `0` otherwise. It is a count of
trees only when `T p q r s` is finite; an infinite slice contributes `0`. -/
noncomputable def morseTreeCoeff (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃) : ZMod 2 :=
  signedMorseTreeCoeff (fun (p : criticalPoints 𝓘(ℝ, E) f₀) q r s ↦ ((T p q r s).ncard : ℤ))
    p q r s

/-- When `ind p + 1 = ind q + ind r + ind s`, the coefficient of the associativity homotopy is the
number of points of the tree slice modulo two. -/
theorem morseTreeCoeff_eq_ncard {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    morseTreeCoeff f₀ f₁ f₂ f₃ T p q r s = (T p q r s).ncard := by
  rw [morseTreeCoeff, signedMorseTreeCoeff_of_manifoldMorseIndex_eq hind, Int.cast_natCast]

/-- When `ind p + 1 ≠ ind q + ind r + ind s`, the coefficient of the associativity homotopy
vanishes. -/
@[simp]
theorem morseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≠ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    morseTreeCoeff f₀ f₁ f₂ f₃ T p q r s = 0 := by
  rw [morseTreeCoeff, signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne hind, Int.cast_zero]

/-! ### Trees broken along their internal edge -/

variable (f₀ f₁ f₂ f₃ g) in
/-- The trees from `p` to `q`, `r` and `s` broken along the internal edge of the first shape, which
carries the leaves to `q` and `r`: triples `(e, y, z)` of a critical point `e` of `g` with
`ind p = ind e + ind s` and `ind e = ind q + ind r`, a point `y` of the slice `Sₗ p e s` and a point
`z` of the slice `Sₗ' e q r`. -/
def morseLeftBrokenTreeSet (Sₗ Sₗ' : M → M → M → Set α) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) :
    Set (criticalPoints 𝓘(ℝ, E) g × α × α) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) g x.1 + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
    manifoldMorseIndex 𝓘(ℝ, E) g x.1 =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r ∧
    x.2.1 ∈ Sₗ p x.1 s ∧ x.2.2 ∈ Sₗ' x.1 q r}

/-- Membership in the set of trees broken along the internal edge of the first shape. -/
@[simp]
theorem mem_morseLeftBrokenTreeSet {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃} {x : criticalPoints 𝓘(ℝ, E) g × α × α} :
    x ∈ morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
          manifoldMorseIndex 𝓘(ℝ, E) g x.1 + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
        manifoldMorseIndex 𝓘(ℝ, E) g x.1 =
          manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r ∧
        x.2.1 ∈ Sₗ p x.1 s ∧ x.2.2 ∈ Sₗ' x.1 q r :=
  Iff.rfl

variable (f₀ f₁ f₂ f₃ g') in
/-- The trees from `p` to `q`, `r` and `s` broken along the internal edge of the second shape,
which carries the leaves to `r` and `s`: triples `(e, y, z)` of a critical point `e` of `g'` with
`ind p = ind q + ind e` and `ind e = ind r + ind s`, a point `y` of the slice `Sᵣ p q e` and a point
`z` of the slice `Sᵣ' e r s`. -/
def morseRightBrokenTreeSet (Sᵣ Sᵣ' : M → M → M → Set α) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) :
    Set (criticalPoints 𝓘(ℝ, E) g' × α × α) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g' x.1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) g' x.1 =
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
    x.2.1 ∈ Sᵣ p q x.1 ∧ x.2.2 ∈ Sᵣ' x.1 r s}

/-- Membership in the set of trees broken along the internal edge of the second shape. -/
@[simp]
theorem mem_morseRightBrokenTreeSet {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃} {x : criticalPoints 𝓘(ℝ, E) g' × α × α} :
    x ∈ morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
          manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g' x.1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) g' x.1 =
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
        x.2.1 ∈ Sᵣ p q x.1 ∧ x.2.2 ∈ Sᵣ' x.1 r s :=
  Iff.rfl

/-- **Reordering the leaves of a broken tree.** The trees from `p` to `s`, `q` and `r` broken along
the internal edge of the second shape, for the slice family `(a, e, b) ↦ Sₗ a b e` and `Sₗ'`, are
those from `p` to `q`, `r` and `s` broken along the internal edge of the first shape, for `Sₗ` and
`Sₗ'`. -/
theorem morseRightBrokenTreeSet_eq_morseLeftBrokenTreeSet (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) :
    morseRightBrokenTreeSet f₀ f₃ f₁ f₂ g (fun a e b ↦ Sₗ a b e) Sₗ' p s q r =
      morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s := by
  ext x
  rw [mem_morseRightBrokenTreeSet, mem_morseLeftBrokenTreeSet]
  exact and_congr (by omega) Iff.rfl

variable [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable (f₀) in
/-- **The associativity homotopy** of a tree family `T`: the trilinear map sending linear forms
`a`, `b` and `c` on the mod-two Morse chains of `f₁`, `f₂` and `f₃` to the linear form on those of
`f₀` whose value at a critical point `p` is the sum, over the triples `(q, r, s)` with
`ind q + ind r + ind s = ind p + 1`, of the number of points of `T p q r s` modulo two times
`a q * b r * c s` (`TauCeti.morseTreeHomotopy_apply_single`), an infinite slice counting `0`. -/
noncomputable def morseTreeHomotopy (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (T : M → M → M → M → Set β) :
    ((criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2]
      ((criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2]
        ((criticalPoints 𝓘(ℝ, E) f₃ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2]
          ((criticalPoints 𝓘(ℝ, E) f₀ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
  signedMorseTreeHomotopy hf₁ hf₂ hf₃
    (fun (p : criticalPoints 𝓘(ℝ, E) f₀) q r s ↦ ((T p q r s).ncard : ℤ)) (ZMod 2)

/-- The mod-two associativity homotopy of `T` is the associativity homotopy of the numbers of
points of `T` with coefficients in `ZMod 2`. -/
theorem morseTreeHomotopy_def (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (T : M → M → M → M → Set β) :
    morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T = signedMorseTreeHomotopy hf₁ hf₂ hf₃
      (fun (p : criticalPoints 𝓘(ℝ, E) f₀) q r s ↦ ((T p q r s).ncard : ℤ)) (ZMod 2) :=
  (rfl)

/-- **Finitely many trees broken along the internal edge of the first shape**, when the slices
`Sₗ p e s` with `ind p = ind e + ind s` and `Sₗ' e q r` with `ind e = ind q + ind r` are finite. -/
theorem finite_morseLeftBrokenTreeSet (hg : IsMorse 𝓘(ℝ, E) g) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃)
    (hS : ∀ e : criticalPoints 𝓘(ℝ, E) g, manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) g e + manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (Sₗ p e s).Finite)
    (hS' : ∀ e : criticalPoints 𝓘(ℝ, E) g, manifoldMorseIndex 𝓘(ℝ, E) g e =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r → (Sₗ' e q r).Finite) :
    (morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s).Finite := by
  have := hg.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem hS hS'

/-- **Finitely many trees broken along the internal edge of the second shape**, when the slices
`Sᵣ p q e` with `ind p = ind q + ind e` and `Sᵣ' e r s` with `ind e = ind r + ind s` are finite. -/
theorem finite_morseRightBrokenTreeSet (hg' : IsMorse 𝓘(ℝ, E) g') (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃)
    (hS : ∀ e : criticalPoints 𝓘(ℝ, E) g', manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g' e → (Sᵣ p q e).Finite)
    (hS' : ∀ e : criticalPoints 𝓘(ℝ, E) g', manifoldMorseIndex 𝓘(ℝ, E) g' e =
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (Sᵣ' e r s).Finite) :
    (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s).Finite := by
  have := hg'.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem hS hS'

/-- **The associativity homotopy on a critical point.** The value of `H(a, b, c)` at a critical
point `p` of `f₀` is the sum, over the critical points `q`, `r` and `s` of `f₁`, `f₂` and `f₃`, of
the coefficient `morseTreeCoeff` times `a q * b r * c s`. -/
theorem morseTreeHomotopy_apply_single [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₂)] [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (p : criticalPoints 𝓘(ℝ, E) f₀) :
    morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a b c (Finsupp.single p 1) =
      ∑ q, ∑ r, ∑ s, morseTreeCoeff f₀ f₁ f₂ f₃ T p q r s *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) :=
  signedMorseTreeHomotopy_apply_single hf₁ hf₂ hf₃ a b c p

/-- **`(a ∪ b) ∪ c` counts trees broken along the internal edge of the first shape.** When they are
finitely many, the value of `(a ∪ b) ∪ c` at `p` is the sum over `(q, r, s)` of their number modulo
two times `a q * b r * c s`. -/
theorem morseCupProduct_morseCupProduct_left_apply_single (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g)
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃),
        (morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s).Finite) :
    morseCupProduct f₀ hg hf₃ Sₗ (morseCupProduct g hf₁ hf₂ Sₗ' a b) c (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          ((morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s).ncard : ZMod 2) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  classical
  have := hg.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g)
  rw [morseCupProduct_apply_single, Fintype.sum_prod_type]
  simp_rw [morseCupProduct_apply_single, Fintype.sum_prod_type]
  -- Sort the broken trees by the critical point `e` of `g` at which the internal edge breaks.
  have key (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃) :
      ((morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s).ncard : ZMod 2) =
        ∑ e, morseDiagonalCoeff f₀ g f₃ Sₗ p e s * morseDiagonalCoeff g f₁ f₂ Sₗ' e q r :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun e : criticalPoints 𝓘(ℝ, E) g ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g e + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
      (Q := fun e ↦ manifoldMorseIndex 𝓘(ℝ, E) g e =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
      (A := (Sₗ p · s)) (B := (Sₗ' · q r)) (fun _ ↦ morseDiagonalCoeff_eq_ncard)
      (fun _ ↦ morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ morseDiagonalCoeff_eq_ncard)
      (fun _ ↦ morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne) (hfin q r s)
  -- Distribute the products over the sums.
  simp only [key, Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `e, s, q, r` to `q, r, s, e`, the nesting on the right.
  refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans <|
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- **`a ∪ (b ∪ c)` counts trees broken along the internal edge of the second shape.** When they
are finitely many, the value of `a ∪ (b ∪ c)` at `p` is the sum over `(q, r, s)` of their number
modulo two times `a q * b r * c s`. -/
theorem morseCupProduct_morseCupProduct_right_apply_single (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg' : IsMorse 𝓘(ℝ, E) g')
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃),
        (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s).Finite) :
    morseCupProduct f₀ hf₁ hg' Sᵣ a (morseCupProduct g' hf₂ hf₃ Sᵣ' b c) (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          ((morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s).ncard : ZMod 2) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  classical
  have := hg'.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g')
  rw [morseCupProduct_apply_single, Fintype.sum_prod_type]
  simp_rw [morseCupProduct_apply_single, Fintype.sum_prod_type]
  -- Sort the broken trees by the critical point `e` of `g'` at which the internal edge breaks.
  have key (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃) :
      ((morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s).ncard : ZMod 2) =
        ∑ e, morseDiagonalCoeff f₀ f₁ g' Sᵣ p q e * morseDiagonalCoeff g' f₂ f₃ Sᵣ' e r s :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun e : criticalPoints 𝓘(ℝ, E) g' ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g' e)
      (Q := fun e ↦ manifoldMorseIndex 𝓘(ℝ, E) g' e =
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
      (A := (Sᵣ p q ·)) (B := (Sᵣ' · r s)) (fun _ ↦ morseDiagonalCoeff_eq_ncard)
      (fun _ ↦ morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ morseDiagonalCoeff_eq_ncard)
      (fun _ ↦ morseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne) (hfin q r s)
  -- Distribute the products over the sums.
  simp only [key, Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `q, e, r, s` to `q, r, s, e`, the nesting on the right.
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

end Definitions

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Sₗ Sₗ' Sᵣ Sᵣ' : M → M → M → Set α} {T : M → M → M → M → Set β}

/-! ### Trees broken along the internal edge are determined by their vertices -/

namespace IsAdaptedPseudoGradient

variable {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  {hX₃ : IsAdaptedPseudoGradient f₃ X₃} {hZ : IsAdaptedPseudoGradient g Z}

/-- **A tree broken along the internal edge of the second shape is determined by its two vertices**:
the critical point `e` is the limit of the forward orbit of the root vertex. -/
theorem injOn_snd_morseRightBrokenTreeSet {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃} :
    InjOn Prod.snd (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hX₁ hZ)
      (hZ.morseYSlice hX₂ hX₃) p q r s) := by
  intro b hb b' hb' hbb'
  have he := ((hX₀.mem_morseYSlice hX₁ hZ).1 (mem_morseRightBrokenTreeSet.1 hb).2.2.1).2.2
  have he' := ((hX₀.mem_morseYSlice hX₁ hZ).1 (mem_morseRightBrokenTreeSet.1 hb').2.2.1).2.2
  rw [show b.2.1 = b'.2.1 from congrArg Prod.fst hbb'] at he
  exact Prod.ext (Subtype.ext (tendsto_nhds_unique (Flow.mem_stableSet.1 he)
    (Flow.mem_stableSet.1 he'))) hbb'

/-- **A tree broken along the internal edge of the first shape is determined by its two vertices**:
the critical point `e` is the limit of the forward orbit of the root vertex. -/
theorem injOn_snd_morseLeftBrokenTreeSet {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃} :
    InjOn Prod.snd (morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hZ hX₃)
      (hZ.morseYSlice hX₁ hX₂) p q r s) := by
  have hS : hX₀.morseYSlice hX₃ hZ = fun a e b ↦ hX₀.morseYSlice hZ hX₃ a b e :=
    funext₃ fun a e b ↦ hX₀.morseYSlice_comm hZ hX₃ a b e
  rw [← morseRightBrokenTreeSet_eq_morseLeftBrokenTreeSet, ← hS]
  exact injOn_snd_morseRightBrokenTreeSet

end IsAdaptedPseudoGradient

/-! ### Broken trees -/

section BrokenSets

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)

variable (f₁ f₂ f₃ T) in
/-- The trees from `p` to `q`, `r` and `s` broken at the root: triples `(p', z, y)` of a critical
point `p'` of `f₀` with `ind p = ind p' + 1` and `ind p' + 1 = ind q + ind r + ind s`, a point `z`
on the middle-level slice of the trajectories of `X₀` from `p` to `p'`, and a point `y` of the tree
slice `T p' q r s`. -/
def morseRootBrokenTreeSet (p q r s : M) : Set (criticalPoints 𝓘(ℝ, E) f₀ × M × β) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ x.1 + 1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₀ x.1 + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
    x.2.1 ∈ hX₀.morseTrajectorySlice p x.1 ∧ x.2.2 ∈ T x.1 q r s}

/-- Membership in the set of trees broken at the root. -/
@[simp]
theorem mem_morseRootBrokenTreeSet {p q r s : M} {x : criticalPoints 𝓘(ℝ, E) f₀ × M × β} :
    x ∈ morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ x.1 + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₀ x.1 + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
        x.2.1 ∈ hX₀.morseTrajectorySlice p x.1 ∧ x.2.2 ∈ T x.1 q r s :=
  Iff.rfl

variable (f₀ f₂ f₃ T) in
/-- The trees from `p` to `q`, `r` and `s` broken at the first leaf: triples `(q', y, z)` of a
critical point `q'` of `f₁` with `ind p + 1 = ind q' + ind r + ind s` and `ind q' = ind q + 1`, a
point `y` of the tree slice `T p q' r s`, and a point `z` on the middle-level slice of the
trajectories of `X₁` from `q'` to `q`. -/
def morseFirstLeafBrokenTreeSet (p q r s : M) : Set (criticalPoints 𝓘(ℝ, E) f₁ × β × M) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1 ∧
    x.2.1 ∈ T p x.1 r s ∧ x.2.2 ∈ hX₁.morseTrajectorySlice x.1 q}

/-- Membership in the set of trees broken at the first leaf. -/
@[simp]
theorem mem_morseFirstLeafBrokenTreeSet {p q r s : M} {x : criticalPoints 𝓘(ℝ, E) f₁ × β × M} :
    x ∈ morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1 ∧
        x.2.1 ∈ T p x.1 r s ∧ x.2.2 ∈ hX₁.morseTrajectorySlice x.1 q :=
  Iff.rfl

variable (f₀ f₁ f₃ T) in
/-- The trees from `p` to `q`, `r` and `s` broken at the second leaf: triples `(r', y, z)` of a
critical point `r'` of `f₂` with `ind p + 1 = ind q + ind r' + ind s` and `ind r' = ind r + 1`, a
point `y` of the tree slice `T p q r' s`, and a point `z` on the middle-level slice of the
trajectories of `X₂` from `r'` to `r`. -/
def morseSecondLeafBrokenTreeSet (p q r s : M) : Set (criticalPoints 𝓘(ℝ, E) f₂ × β × M) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ x.1 + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₂ x.1 = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1 ∧
    x.2.1 ∈ T p q x.1 s ∧ x.2.2 ∈ hX₂.morseTrajectorySlice x.1 r}

/-- Membership in the set of trees broken at the second leaf. -/
@[simp]
theorem mem_morseSecondLeafBrokenTreeSet {p q r s : M} {x : criticalPoints 𝓘(ℝ, E) f₂ × β × M} :
    x ∈ morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ x.1 + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₂ x.1 = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1 ∧
        x.2.1 ∈ T p q x.1 s ∧ x.2.2 ∈ hX₂.morseTrajectorySlice x.1 r :=
  Iff.rfl

variable (f₀ f₁ f₂ T) in
/-- The trees from `p` to `q`, `r` and `s` broken at the third leaf: triples `(s', y, z)` of a
critical point `s'` of `f₃` with `ind p + 1 = ind q + ind r + ind s'` and `ind s' = ind s + 1`, a
point `y` of the tree slice `T p q r s'`, and a point `z` on the middle-level slice of the
trajectories of `X₃` from `s'` to `s`. -/
def morseThirdLeafBrokenTreeSet (p q r s : M) : Set (criticalPoints 𝓘(ℝ, E) f₃ × β × M) :=
  {x | manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ x.1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₃ x.1 = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1 ∧
    x.2.1 ∈ T p q r x.1 ∧ x.2.2 ∈ hX₃.morseTrajectorySlice x.1 s}

/-- Membership in the set of trees broken at the third leaf. -/
@[simp]
theorem mem_morseThirdLeafBrokenTreeSet {p q r s : M} {x : criticalPoints 𝓘(ℝ, E) f₃ × β × M} :
    x ∈ morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s ↔
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ x.1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₃ x.1 = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1 ∧
        x.2.1 ∈ T p q r x.1 ∧ x.2.2 ∈ hX₃.morseTrajectorySlice x.1 s :=
  Iff.rfl

end BrokenSets

/-! ### Finitely many broken trees -/

section Finite

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}

/-- **Finitely many trees broken at the root**, when the tree slices `T p' q r s` with
`ind p' + 1 = ind q + ind r + ind s` are finite. -/
theorem finite_morseRootBrokenTreeSet (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃)
    (hT : ∀ p' : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ p' + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
        manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (T p' q r s).Finite) :
    (morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s).Finite := by
  have := hf₀.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem (fun _ ↦ h₀.finite_morseTrajectorySlice hf₀) hT

/-- **Finitely many trees broken at the first leaf**, when the tree slices `T p q' r s` with
`ind p + 1 = ind q' + ind r + ind s` are finite. -/
theorem finite_morseFirstLeafBrokenTreeSet (h₁ : hX₁.IsMorseSmale) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃)
    (hT : ∀ q' : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q' + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
        manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (T p q' r s).Finite) :
    (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s).Finite := by
  have := hf₁.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem hT fun _ ↦ h₁.finite_morseTrajectorySlice hf₁

/-- **Finitely many trees broken at the second leaf**, when the tree slices `T p q r' s` with
`ind p + 1 = ind q + ind r' + ind s` are finite. -/
theorem finite_morseSecondLeafBrokenTreeSet (h₂ : hX₂.IsMorseSmale) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃)
    (hT : ∀ r' : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r' +
        manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (T p q r' s).Finite) :
    (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s).Finite := by
  have := hf₂.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem hT fun _ ↦ h₂.finite_morseTrajectorySlice hf₂

/-- **Finitely many trees broken at the third leaf**, when the tree slices `T p q r s'` with
`ind p + 1 = ind q + ind r + ind s'` are finite. -/
theorem finite_morseThirdLeafBrokenTreeSet (h₃ : hX₃.IsMorseSmale) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃)
    (hT : ∀ s' : criticalPoints 𝓘(ℝ, E) f₃, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
        manifoldMorseIndex 𝓘(ℝ, E) f₃ s' → (T p q r s').Finite) :
    (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s).Finite := by
  have := hf₃.finite_criticalPoints.to_subtype
  exact finite_setOf_and_and_mem_and_mem hT fun _ ↦ h₃.finite_morseTrajectorySlice hf₃

end Finite

/-! ### Counting broken trees -/

section Count

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (h₁ : hX₁.IsMorseSmale) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (h₂ : hX₂.IsMorseSmale) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (h₃ : hX₃.IsMorseSmale) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
  (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
  (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
  (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)

include h₀ in
/-- **`H(a, b, c) ∘ ∂₀` counts trees broken at the root.** When they are finitely many, the value
of `H(a, b, c)` on the Morse boundary of `p` is the sum over `(q, r, s)` of their number modulo two
times `a q * b r * c s`. -/
theorem morseTreeHomotopy_apply_morseBoundary_single (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃), (morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s).Finite) :
    morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a b c (h₀.morseBoundary hf₀ (Finsupp.single p 1)) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          ((morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s).ncard : ZMod 2) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  classical
  have := hf₀.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₀)
  rw [morseTreeHomotopy, signedMorseTreeHomotopy_apply]
  -- Expand the boundary of `p` in the critical points `p'` of `f₀`.
  simp_rw [h₀.morseBoundary_single_apply, one_mul]
  -- Sort the broken trees by the critical point `p'` of `f₀` at which they break.
  have key (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃) :
      ((morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s).ncard : ZMod 2) =
        ∑ p', h₀.morseBoundaryCoeff hf₀ p p' * morseTreeCoeff f₀ f₁ f₂ f₃ T p' q r s :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun p' : criticalPoints 𝓘(ℝ, E) f₀ ↦
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ p' + 1)
      (Q := fun p' ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ p' + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
      (A := (hX₀.morseTrajectorySlice p ·)) (B := (T · q r s))
      (fun _ ↦ h₀.morseBoundaryCoeff_eq_ncard hf₀)
      (fun _ ↦ h₀.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf₀)
      (fun _ ↦ morseTreeCoeff_eq_ncard) (fun _ ↦ morseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (hfin q r s)
  -- Both sides are now the same sums of products of coefficients.
  simp only [key, morseTreeCoeff]

include h₁ in
/-- **`H(a ∘ ∂₁, b, c)` counts trees broken at the first leaf.** When they are finitely many, the
value of `H(a ∘ ∂₁, b, c)` at `p` is the sum over `(q, r, s)` of their number modulo two times
`a q * b r * c s`. -/
theorem morseTreeHomotopy_comp_morseBoundary_left_apply_single (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃),
        (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s).Finite) :
    morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T (a ∘ₗ h₁.morseBoundary hf₁) b c (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          ((morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s).ncard : ZMod 2) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  classical
  rw [morseTreeHomotopy, signedMorseTreeHomotopy_comp_left_apply_single]
  -- Expand the boundary of each critical point `q'` of `f₁` in the critical points `q`.
  simp_rw [h₁.morseBoundary_single_apply, one_mul]
  -- Sort the broken trees by the critical point `q'` of `f₁` at which they break.
  have key (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃) :
      ((morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s).ncard : ZMod 2) =
        ∑ q', morseTreeCoeff f₀ f₁ f₂ f₃ T p q' r s * h₁.morseBoundaryCoeff hf₁ q' q :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun q' : criticalPoints 𝓘(ℝ, E) f₁ ↦
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q' +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
      (Q := fun q' ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
      (A := (T p · r s)) (B := (hX₁.morseTrajectorySlice · q))
      (fun _ ↦ morseTreeCoeff_eq_ncard) (fun _ ↦ morseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ h₁.morseBoundaryCoeff_eq_ncard hf₁)
      (fun _ ↦ h₁.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf₁) (hfin q r s)
  -- Both sides are now the same sums of products of coefficients.
  simp only [key, morseTreeCoeff]

include h₂ in
/-- **`H(a, b ∘ ∂₂, c)` counts trees broken at the second leaf.** When they are finitely many, the
value of `H(a, b ∘ ∂₂, c)` at `p` is the sum over `(q, r, s)` of their number modulo two times
`a q * b r * c s`. -/
theorem morseTreeHomotopy_comp_morseBoundary_middle_apply_single (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃),
        (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s).Finite) :
    morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a (b ∘ₗ h₂.morseBoundary hf₂) c (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          ((morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s).ncard : ZMod 2) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  classical
  rw [morseTreeHomotopy, signedMorseTreeHomotopy_comp_middle_apply_single]
  -- Expand the boundary of each critical point `r'` of `f₂` in the critical points `r`.
  simp_rw [h₂.morseBoundary_single_apply, one_mul]
  -- Sort the broken trees by the critical point `r'` of `f₂` at which they break.
  have key (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃) :
      ((morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s).ncard : ZMod 2) =
        ∑ r', morseTreeCoeff f₀ f₁ f₂ f₃ T p q r' s * h₂.morseBoundaryCoeff hf₂ r' r :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun r' : criticalPoints 𝓘(ℝ, E) f₂ ↦
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r' + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
      (Q := fun r' ↦ manifoldMorseIndex 𝓘(ℝ, E) f₂ r' = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
      (A := (T p q · s)) (B := (hX₂.morseTrajectorySlice · r))
      (fun _ ↦ morseTreeCoeff_eq_ncard) (fun _ ↦ morseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ h₂.morseBoundaryCoeff_eq_ncard hf₂)
      (fun _ ↦ h₂.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf₂) (hfin q r s)
  -- Both sides are now the same sums of products of coefficients.
  simp only [key, morseTreeCoeff]

include h₃ in
/-- **`H(a, b, c ∘ ∂₃)` counts trees broken at the third leaf.** When they are finitely many, the
value of `H(a, b, c ∘ ∂₃)` at `p` is the sum over `(q, r, s)` of their number modulo two times
`a q * b r * c s`. -/
theorem morseTreeHomotopy_comp_morseBoundary_right_apply_single (p : criticalPoints 𝓘(ℝ, E) f₀)
    (hfin : ∀ (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃),
        (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s).Finite) :
    morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a b (c ∘ₗ h₃.morseBoundary hf₃) (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          ((morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s).ncard : ZMod 2) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  classical
  rw [morseTreeHomotopy, signedMorseTreeHomotopy_comp_right_apply_single]
  -- Expand the boundary of each critical point `s'` of `f₃` in the critical points `s`.
  simp_rw [h₃.morseBoundary_single_apply, one_mul]
  -- Sort the broken trees by the critical point `s'` of `f₃` at which they break.
  have key (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃) :
      ((morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s).ncard : ZMod 2) =
        ∑ s', morseTreeCoeff f₀ f₁ f₂ f₃ T p q r s' * h₃.morseBoundaryCoeff hf₃ s' s :=
    natCast_ncard_setOf_and_and_mem_and_mem
      (P := fun s' : criticalPoints 𝓘(ℝ, E) f₃ ↦
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s')
      (Q := fun s' ↦ manifoldMorseIndex 𝓘(ℝ, E) f₃ s' = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
      (A := (T p q r ·)) (B := (hX₃.morseTrajectorySlice · s))
      (fun _ ↦ morseTreeCoeff_eq_ncard) (fun _ ↦ morseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne)
      (fun _ ↦ h₃.morseBoundaryCoeff_eq_ncard hf₃)
      (fun _ ↦ h₃.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf₃) (hfin q r s)
  -- Both sides are now the same sums of products of coefficients.
  simp only [key, morseTreeCoeff]

end Count

/-! ### The associativity homotopy formula -/

section Associativity

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (h₁ : hX₁.IsMorseSmale) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (h₂ : hX₂.IsMorseSmale) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (h₃ : hX₃.IsMorseSmale) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
  (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')

/-- Testing a sum over `(q', r', s')` of coefficients times `a q' * b r' * c s'` against the
coordinate forms at `q`, `r` and `s` picks out the coefficient of `(q, r, s)`. -/
private theorem sum_sum_sum_mul_lapply_single {R ι₁ ι₂ ι₃ : Type*} [CommSemiring R] [Fintype ι₁]
    [Fintype ι₂] [Fintype ι₃] (F : ι₁ → ι₂ → ι₃ → R) (q : ι₁) (r : ι₂) (s : ι₃) :
    ∑ q', ∑ r', ∑ s', F q' r' s' * (FunLike.evalLinearMap R _ q (Finsupp.single q' 1) *
      FunLike.evalLinearMap R _ r (Finsupp.single r' 1) *
        FunLike.evalLinearMap R _ s (Finsupp.single s' 1)) = F q r s := by
  classical
  simp [Finsupp.single_apply]

/-- The associativity homotopy formula at the coefficient of `(q, r, s)` in the image of `p`: the
counts of trees broken along the internal edges agree modulo two with the counts of trees broken at
the root and at the leaves exactly when all broken trees are evenly many, or the indices do not
fit. -/
private theorem natCast_ncard_add_eq_iff (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) :
    ((morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s).ncard : ZMod 2) +
        (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s).ncard =
      (morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s).ncard +
        (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s).ncard +
        (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s).ncard +
        (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s).ncard ↔
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s →
      Even ((morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s).ncard +
        (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s).ncard +
        (morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s).ncard +
        (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s).ncard +
        (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s).ncard +
        (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s).ncard)) := by
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s
  · rw [imp_iff_right hind, ← ZMod.natCast_eq_zero_iff_even, ← CharTwo.add_eq_zero]
    push_cast
    convert Iff.rfl using 2
    ring
  · -- When the indices do not fit, there are no broken trees of any kind.
    have hl : morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by rw [mem_morseLeftBrokenTreeSet] at hx; omega)
    have hr : morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by rw [mem_morseRightBrokenTreeSet] at hx; omega)
    have hroot : morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by rw [mem_morseRootBrokenTreeSet] at hx; omega)
    have hfirst : morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by
        rw [mem_morseFirstLeafBrokenTreeSet] at hx; omega)
    have hsecond : morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by
        rw [mem_morseSecondLeafBrokenTreeSet] at hx; omega)
    have hthird : morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hind (by
        rw [mem_morseThirdLeafBrokenTreeSet] at hx; omega)
    simp [hl, hr, hroot, hfirst, hsecond, hthird, hind]

include h₀ hf₀ h₁ h₂ h₃ in
/-- Both sides of the associativity homotopy formula, evaluated at a critical point `p`, are sums
over `(q, r, s)` of counts of broken trees times `a q * b r * c s`. -/
private theorem morseTreeHomotopy_formula_apply_single_iff [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₂)] [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (hSₗ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (e : criticalPoints 𝓘(ℝ, E) g)
      (s : criticalPoints 𝓘(ℝ, E) f₃), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g e + manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (Sₗ p e s).Finite)
    (hSₗ' : ∀ (e : criticalPoints 𝓘(ℝ, E) g) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂), manifoldMorseIndex 𝓘(ℝ, E) g e =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r → (Sₗ' e q r).Finite)
    (hSᵣ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (e : criticalPoints 𝓘(ℝ, E) g'), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g' e → (Sᵣ p q e).Finite)
    (hSᵣ' : ∀ (e : criticalPoints 𝓘(ℝ, E) g') (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃), manifoldMorseIndex 𝓘(ℝ, E) g' e =
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (Sᵣ' e r s).Finite)
    (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (T p q r s).Finite)
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (p : criticalPoints 𝓘(ℝ, E) f₀) :
    (morseCupProduct f₀ hg hf₃ Sₗ (morseCupProduct g hf₁ hf₂ Sₗ' a b) c +
        morseCupProduct f₀ hf₁ hg' Sᵣ a (morseCupProduct g' hf₂ hf₃ Sᵣ' b c))
        (Finsupp.single p 1) =
      (morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a b c ∘ₗ h₀.morseBoundary hf₀ +
        morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T (a ∘ₗ h₁.morseBoundary hf₁) b c +
        morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a (b ∘ₗ h₂.morseBoundary hf₂) c +
        morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a b (c ∘ₗ h₃.morseBoundary hf₃))
        (Finsupp.single p 1) ↔
    ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
      ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
        ((morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s).ncard +
          (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s).ncard : ZMod 2) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          ((morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s).ncard +
            (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s).ncard +
            (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s).ncard +
            (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s).ncard : ZMod 2) *
              (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply,
    morseCupProduct_morseCupProduct_left_apply_single hf₁ hf₂ hf₃ hg a b c p fun q r s ↦
      finite_morseLeftBrokenTreeSet hg p q r s (hSₗ p · s) (hSₗ' · q r),
    morseCupProduct_morseCupProduct_right_apply_single hf₁ hf₂ hf₃ hg' a b c p fun q r s ↦
      finite_morseRightBrokenTreeSet hg' p q r s (hSᵣ p q ·) (hSᵣ' · r s),
    morseTreeHomotopy_apply_morseBoundary_single h₀ hf₀ hf₁ hf₂ hf₃ a b c p fun q r s ↦
      finite_morseRootBrokenTreeSet h₀ hf₀ p q r s (hT · q r s),
    morseTreeHomotopy_comp_morseBoundary_left_apply_single h₁ hf₁ hf₂ hf₃ a b c p fun q r s ↦
      finite_morseFirstLeafBrokenTreeSet h₁ hf₁ p q r s (hT p · r s),
    morseTreeHomotopy_comp_morseBoundary_middle_apply_single hf₁ h₂ hf₂ hf₃ a b c p
      fun q r s ↦ finite_morseSecondLeafBrokenTreeSet h₂ hf₂ p q r s (hT p q · s),
    morseTreeHomotopy_comp_morseBoundary_right_apply_single hf₁ hf₂ h₃ hf₃ a b c p
      fun q r s ↦ finite_morseThirdLeafBrokenTreeSet h₃ hf₃ p q r s (hT p q r ·),
    ← Finset.sum_add_distrib, ← add_mul]

include h₀ hf₀ h₁ h₂ h₃ in
/-- **The associativity homotopy formula holds exactly when the broken trees come in pairs.** Let
`Sₗ`, `Sₗ'`, `Sᵣ` and `Sᵣ'` be slice families whose slices are finite for fitting indices, defining
the cup products `(a ∪ b) ∪ c`, through the Morse function `g`, and `a ∪ (b ∪ c)`, through `g'`, and
let `T` be a tree family whose slices `T p q r s` with `ind p + 1 = ind q + ind r + ind s` are
finite. Then the associativity homotopy `H` of `T` satisfies

`(a ∪ b) ∪ c + a ∪ (b ∪ c) = H(a, b, c) ∘ ∂₀ + H(a ∘ ∂₁, b, c) + H(a, b ∘ ∂₂, c) + H(a, b, c ∘ ∂₃)`

for all linear forms `a`, `b` and `c` on the Morse chains exactly when, for all critical points
`p`, `q`, `r` and `s` of `f₀`, `f₁`, `f₂` and `f₃` with `ind p = ind q + ind r + ind s`, the trees
from `p` to `q`, `r` and `s` broken along either internal edge, at the root and at each leaf are
evenly many in total. -/
theorem morseCupProduct_morseCupProduct_add_eq_iff
    (hSₗ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (e : criticalPoints 𝓘(ℝ, E) g)
      (s : criticalPoints 𝓘(ℝ, E) f₃), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g e + manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (Sₗ p e s).Finite)
    (hSₗ' : ∀ (e : criticalPoints 𝓘(ℝ, E) g) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂), manifoldMorseIndex 𝓘(ℝ, E) g e =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r → (Sₗ' e q r).Finite)
    (hSᵣ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (e : criticalPoints 𝓘(ℝ, E) g'), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g' e → (Sᵣ p q e).Finite)
    (hSᵣ' : ∀ (e : criticalPoints 𝓘(ℝ, E) g') (r : criticalPoints 𝓘(ℝ, E) f₂)
      (s : criticalPoints 𝓘(ℝ, E) f₃), manifoldMorseIndex 𝓘(ℝ, E) g' e =
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (Sᵣ' e r s).Finite)
    (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s → (T p q r s).Finite) :
    (∀ (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
        (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
        (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2),
        morseCupProduct f₀ hg hf₃ Sₗ (morseCupProduct g hf₁ hf₂ Sₗ' a b) c +
            morseCupProduct f₀ hf₁ hg' Sᵣ a (morseCupProduct g' hf₂ hf₃ Sᵣ' b c) =
          morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a b c ∘ₗ h₀.morseBoundary hf₀ +
            morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T (a ∘ₗ h₁.morseBoundary hf₁) b c +
            morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a (b ∘ₗ h₂.morseBoundary hf₂) c +
            morseTreeHomotopy f₀ hf₁ hf₂ hf₃ T a b (c ∘ₗ h₃.morseBoundary hf₃)) ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
        (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s →
        Even ((morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g Sₗ Sₗ' p q r s).ncard +
          (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' Sᵣ Sᵣ' p q r s).ncard +
          (morseRootBrokenTreeSet f₁ f₂ f₃ T hX₀ p q r s).ncard +
          (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ T hX₁ p q r s).ncard +
          (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ T hX₂ p q r s).ncard +
          (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ T hX₃ p q r s).ncard) := by
  classical
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := hf₃.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₃)
  refine ⟨fun h p q r s ↦ ?_, fun h a b c ↦ Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_⟩
  · -- Test the formula against the coordinate forms at `q`, `r` and `s`.
    refine (natCast_ncard_add_eq_iff p q r s).1 ?_
    have := (morseTreeHomotopy_formula_apply_single_iff h₀ hf₀ h₁ hf₁ h₂ hf₂ h₃ hf₃ hg hg' hSₗ hSₗ'
      hSᵣ hSᵣ' hT (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) q)
          (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) r)
          (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) s) p).1
      congr($(h (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) q)
          (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) r)
          (FunLike.evalLinearMap (ZMod 2) (_ →₀ ZMod 2) s)) (Finsupp.single p 1))
    rwa [sum_sum_sum_mul_lapply_single, sum_sum_sum_mul_lapply_single] at this
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      morseTreeHomotopy_formula_apply_single_iff h₀ hf₀ h₁ hf₁ h₂ hf₂ h₃ hf₃ hg hg' hSₗ hSₗ' hSᵣ
        hSᵣ' hT]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ ?_
    rw [(natCast_ncard_add_eq_iff p q r s).2 (h p q r s)]

end Associativity

end TauCeti
