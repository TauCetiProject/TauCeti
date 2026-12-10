/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Generator

/-!
# Generators of bordered Heegaard diagrams with two boundary circles

A bordered three-manifold with two boundary components, parametrized by pointed matched circles
`Z_L` and `Z_R`, is represented by an arced bordered Heegaard diagram of Lipshitz, Ozsváth and
Thurston: a compact surface `Σ` of genus `g` with two boundary circles, carrying `g` disjoint
`β`-circles and an `α`-system made of `α`-arcs with their ends on the left boundary circle (the
left arcs, whose ends form `Z_L`), `α`-arcs with their ends on the right boundary circle (the
right arcs, whose ends form `Z_R`), and `α`-circles in the interior. A generator is a set of `g`
intersection points with exactly one point on each `β`-circle, exactly one on each `α`-circle, and
at most one on each `α`-arc. So the intersection data of such a diagram are those of
`TauCeti.BorderedHeegaardIntersectionSystem` with arcs `ArcL ⊕ ArcR`, and its generators are the
generators of these data. The occupancy `o(x)` of a generator splits into a left occupancy
`o_L(x)` and a right occupancy `o_R(x)`, and counting points gives `#o_L(x) + #o_R(x) = g - c` for
`c` the number of `α`-circles
(`TauCeti.BorderedHeegaardIntersectionSystem.card_occupiedLeft_add_card_occupiedRight_add_card`).

**Idempotents.** The type `DA` bimodule `CFDA(H)` of such a diagram is a type `D` structure over
`A(-Z_L)` and a type `A` module over `A(Z_R)`. As for diagrams with one boundary circle
(`TauCeti.BorderedHeegaardIntersectionSystem.typeAIdem`,
`TauCeti.BorderedHeegaardIntersectionSystem.typeDIdem`), a generator `x` has the left idempotent
`I(o_L(x)ᶜ)` of the unoccupied left arcs and the right idempotent `I(o_R(x))` of the occupied right
arcs. Unlike for one boundary circle, the numbers of strands of these idempotents vary with the
generator. If the diagram has `2k_L` left arcs and `g - k_L - k_R` `α`-circles, they are tied only
by `#o_L(x)ᶜ + k_R = #o_R(x) + k_L`
(`TauCeti.BorderedHeegaardIntersectionSystem.card_compl_occupiedLeft_add`): the bimodule is spread
over several pairs of summands `A(-Z_L, i) × A(Z_R, i + k_R - k_L)` of the two algebras.

**Gluing.** Gluing a diagram `H₁` with boundary circles `Z_L` and `Z` to a diagram `H₂` with
boundary circles `-Z` and `Z_R`, along `Z` and `-Z`, joins each right arc of `H₁` to the left arc
of `H₂` with the same ends into an `α`-circle, and gives a diagram `H₁ ∪ H₂` of genus `g₁ + g₂` with
boundary circles `Z_L` and `Z_R` (`TauCeti.BorderedHeegaardIntersectionSystem.glueAlong`). Its
generators are exactly the pairs `(x₁, x₂)` of generators with `o_R(x₁) = o_L(x₂)ᶜ`
(`TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGeneratorEquiv`), that is, with nonzero
product `I(o_R(x₁)) I(o_L(x₂)ᶜ)` of the right idempotent of `x₁` and the left idempotent of `x₂`
(`TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGeneratorEquivIdem`). These pairs are the
generators `x₁ ⊗ x₂` of the box tensor product `CFDA(H₁) ⊠ CFDA(H₂)` over the idempotents, and the
generator of `H₁ ∪ H₂` given by `(x₁, x₂)` has the left idempotent of `x₁` and the right
idempotent of `x₂`, as `x₁ ⊗ x₂` does. This is the identification of generators in the gluing
theorem `CFDA(H₁ ∪ H₂) ≃ CFDA(H₁) ⊠ CFDA(H₂)`. With `ArcL` or `ArcR` empty, the same statements
describe gluing a diagram with one boundary circle to one with two.
Gluing along every boundary circle at once, into a closed diagram, is
`TauCeti.BorderedHeegaardIntersectionSystem.glue`.

As in `TauCeti.LowDimTopology.Bordered.Generator`, a diagram is recorded only by its intersection
data, and the arcs are labelled by the pairs of the matched circles through maps from their points
to the arcs. The agreement of these data with actual arced diagrams, and of the generators with
intersection points of tori in the symmetric product, is geometric and is not formalized here.

## Main definitions

* `TauCeti.BorderedHeegaardIntersectionSystem.occupiedLeft`,
  `TauCeti.BorderedHeegaardIntersectionSystem.occupiedRight`: the left and right occupancies.
* `TauCeti.BorderedHeegaardIntersectionSystem.leftTypeDIdem`,
  `TauCeti.BorderedHeegaardIntersectionSystem.rightTypeAIdem`: the idempotents `I(o_L(x)ᶜ)` and
  `I(o_R(x))`.
* `TauCeti.BorderedHeegaardIntersectionSystem.glueAlong`: the intersection data of `H₁ ∪ H₂`.
* `TauCeti.BorderedHeegaardIntersectionSystem.glueAlongLeft`,
  `TauCeti.BorderedHeegaardIntersectionSystem.glueAlongRight`: the generators of `H₁` and `H₂` cut
  out of a generator of `H₁ ∪ H₂`, and
  `TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGenerator` the generator of `H₁ ∪ H₂` made
  of a pair of generators.

## Main results

* `TauCeti.BorderedHeegaardIntersectionSystem.card_occupiedLeft_add_card_occupiedRight_add_card`:
  `#o_L(x) + #o_R(x) + c = g`.
* `TauCeti.BorderedHeegaardIntersectionSystem.card_compl_occupiedLeft_add`: the numbers of strands
  of the two idempotents satisfy `#o_L(x)ᶜ + k_R = #o_R(x) + k_L`.
* `TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGeneratorEquiv`: the generators of
  `H₁ ∪ H₂` are the pairs of generators with `o_R(x₁) = o_L(x₂)ᶜ`.
* `TauCeti.BorderedHeegaardIntersectionSystem.occupied_glueAlong`: the occupancy of a generator of
  `H₁ ∪ H₂` is made of the left occupancy of its first piece and the right occupancy of its
  second.
* `TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGeneratorEquivIdem`: the generators of
  `H₁ ∪ H₂` are the pairs with `I(o_R(x₁)) I(o_L(x₂)ᶜ) ≠ 0`, and
  `TauCeti.BorderedHeegaardIntersectionSystem.leftTypeDIdem_glueAlong`,
  `TauCeti.BorderedHeegaardIntersectionSystem.rightTypeAIdem_glueAlong` give their idempotents.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598):
  arced bordered Heegaard diagrams with two boundary components and their generators, the
  bimodule `CFDA` and the idempotents of its generators, and the pairing theorem for bimodules
  (the generators of a glued diagram).
-/

public section

open Finset

namespace TauCeti

namespace BorderedHeegaardIntersectionSystem

/-! ### The left and right occupancies -/

section Occupancy

variable {g : ℕ} {ArcL ArcR AlphaCircle Point : Type*}
  (H : BorderedHeegaardIntersectionSystem g (ArcL ⊕ ArcR) AlphaCircle Point)

/-- The left occupancy `o_L(x)` of a generator of a diagram with two boundary circles: the set of
left `α`-arcs containing one of its points. -/
def occupiedLeft (x : H.Generator) : Finset ArcL :=
  (H.occupied x).toLeft

/-- The right occupancy `o_R(x)` of a generator of a diagram with two boundary circles: the set of
right `α`-arcs containing one of its points. -/
def occupiedRight (x : H.Generator) : Finset ArcR :=
  (H.occupied x).toRight

variable {H} in
@[simp]
theorem mem_occupiedLeft {x : H.Generator} {a : ArcL} :
    a ∈ H.occupiedLeft x ↔ ∃ j, H.alpha (x.point j) = .inl (.inl a) := by
  simp [occupiedLeft]

variable {H} in
@[simp]
theorem mem_occupiedRight {x : H.Generator} {a : ArcR} :
    a ∈ H.occupiedRight x ↔ ∃ j, H.alpha (x.point j) = .inl (.inr a) := by
  simp [occupiedRight]

/-- The occupancy of a generator is made of its left and right occupancies. -/
theorem occupiedLeft_disjSum_occupiedRight (x : H.Generator) :
    (H.occupiedLeft x).disjSum (H.occupiedRight x) = H.occupied x :=
  toLeft_disjSum_toRight

/-- **The occupancies of a generator** of a diagram of genus `g` with two boundary circles have
`g - c` elements together, for `c` the number of `α`-circles: the `g` points of a generator lie on
distinct `α`-curves, one on each `α`-circle and the others on the occupied arcs. -/
theorem card_occupiedLeft_add_card_occupiedRight_add_card [Fintype AlphaCircle]
    (x : H.Generator) :
    #(H.occupiedLeft x) + #(H.occupiedRight x) + Fintype.card AlphaCircle = g := by
  rw [occupiedLeft, occupiedRight, card_toLeft_add_card_toRight, H.card_occupied_add_card x]

/-- In a diagram of genus `g` with `2k_L` left arcs and `g - k_L - k_R` `α`-circles, the numbers of
unoccupied left arcs and of occupied right arcs of a generator satisfy
`#o_L(x)ᶜ + k_R = #o_R(x) + k_L`. -/
theorem card_compl_occupiedLeft_add [Fintype ArcL] [DecidableEq ArcL] [Fintype AlphaCircle]
    {kL kR : ℕ} (hk : Fintype.card AlphaCircle + kL + kR = g)
    (hArcL : Fintype.card ArcL = 2 * kL) (x : H.Generator) :
    #(H.occupiedLeft x)ᶜ + kR = #(H.occupiedRight x) + kL := by
  have hx := H.card_occupiedLeft_add_card_occupiedRight_add_card x
  have hle := card_le_univ (H.occupiedLeft x)
  rw [card_compl]
  omega

end Occupancy

/-! ### The idempotents of a generator -/

section Idempotents

variable {g : ℕ} {ArcL ArcR AlphaCircle Point : Type*}
  (H : BorderedHeegaardIntersectionSystem g (ArcL ⊕ ArcR) AlphaCircle Point)
  (R : Type*) [CommSemiring R] {αL αR : Type*} [LinearOrder αL] [Fintype αL] [LinearOrder αR]
  [Fintype αR] (ML : αL → ArcL) (MR : αR → ArcR)

/-- The left idempotent `I(o_L(x)ᶜ)` of a generator of a diagram with two boundary circles: the
idempotent of the matched subalgebra for the matching `ML` of the points of the left boundary by
the left arcs, at the unoccupied left arcs. It is the idempotent of `x` in the type `D` structure
of `CFDA(H)` over `A(-Z_L)`, whose matching reads the points of `Z_L` in the reversed order. -/
noncomputable def leftTypeDIdem [Fintype ArcL] [DecidableEq ArcL] (x : H.Generator) :
    StrandsAlgebra R αL :=
  StrandsAlgebra.matchedIdem R ML (H.occupiedLeft x)ᶜ

/-- The right idempotent `I(o_R(x))` of a generator of a diagram with two boundary circles: the
idempotent of the matched subalgebra for the matching `MR` of the points of the right boundary by
the right arcs, at the occupied right arcs. It is the idempotent of `x` in the type `A` module of
`CFDA(H)` over `A(Z_R)`. -/
noncomputable def rightTypeAIdem [DecidableEq ArcR] (x : H.Generator) : StrandsAlgebra R αR :=
  StrandsAlgebra.matchedIdem R MR (H.occupiedRight x)

theorem leftTypeDIdem_def [Fintype ArcL] [DecidableEq ArcL] (x : H.Generator) :
    H.leftTypeDIdem R ML x = StrandsAlgebra.matchedIdem R ML (H.occupiedLeft x)ᶜ :=
  (rfl)

theorem rightTypeAIdem_def [DecidableEq ArcR] (x : H.Generator) :
    H.rightTypeAIdem R MR x = StrandsAlgebra.matchedIdem R MR (H.occupiedRight x) :=
  (rfl)

theorem isIdempotentElem_leftTypeDIdem [Fintype ArcL] [DecidableEq ArcL] (x : H.Generator) :
    IsIdempotentElem (H.leftTypeDIdem R ML x) :=
  StrandsAlgebra.isIdempotentElem_matchedIdem ML _

theorem isIdempotentElem_rightTypeAIdem [DecidableEq ArcR] (x : H.Generator) :
    IsIdempotentElem (H.rightTypeAIdem R MR x) :=
  StrandsAlgebra.isIdempotentElem_matchedIdem MR _

/-- The left idempotent of a generator has one strand for each unoccupied left arc. -/
theorem leftTypeDIdem_mem_matchedSummand [Fintype ArcL] [DecidableEq ArcL] (x : H.Generator) :
    H.leftTypeDIdem R ML x ∈ StrandsAlgebra.matchedSummand R ML #(H.occupiedLeft x)ᶜ :=
  StrandsAlgebra.matchedIdem_mem_matchedSummand ML _

/-- The right idempotent of a generator has one strand for each occupied right arc. -/
theorem rightTypeAIdem_mem_matchedSummand [DecidableEq ArcR] (x : H.Generator) :
    H.rightTypeAIdem R MR x ∈ StrandsAlgebra.matchedSummand R MR #(H.occupiedRight x) :=
  StrandsAlgebra.matchedIdem_mem_matchedSummand MR _

end Idempotents

/-! ### Gluing two diagrams along a boundary circle -/

section GlueAlong

variable {g₁ g₂ : ℕ} {ArcL Arc ArcR AlphaCircle₁ AlphaCircle₂ Point₁ Point₂ : Type*}

/-- The `α`-curve of the glued diagram containing an `α`-arc or `α`-circle of the first diagram:
a left arc stays a left arc, and a right arc becomes the circle made of the two arcs with its
ends. -/
def glueAlongCurveLeft :
    (ArcL ⊕ Arc) ⊕ AlphaCircle₁ → (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :=
  Sum.elim (Sum.elim (.inl ∘ .inl) (.inr ∘ .inr)) (.inr ∘ .inl ∘ .inl)

/-- The `α`-curve of the glued diagram containing an `α`-arc or `α`-circle of the second diagram:
a left arc becomes the circle made of the two arcs with its ends, and a right arc stays a right
arc. -/
def glueAlongCurveRight :
    (Arc ⊕ ArcR) ⊕ AlphaCircle₂ → (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :=
  Sum.elim (Sum.elim (.inr ∘ .inr) (.inl ∘ .inr)) (.inr ∘ .inl ∘ .inr)

@[simp]
theorem glueAlongCurveLeft_inl_inl (a : ArcL) :
    (glueAlongCurveLeft (.inl (.inl a)) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inl (.inl a) :=
  (rfl)

@[simp]
theorem glueAlongCurveLeft_inl_inr (a : Arc) :
    (glueAlongCurveLeft (.inl (.inr a)) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inr (.inr a) :=
  (rfl)

@[simp]
theorem glueAlongCurveLeft_inr (c : AlphaCircle₁) :
    (glueAlongCurveLeft (.inr c) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inr (.inl (.inl c)) :=
  (rfl)

@[simp]
theorem glueAlongCurveRight_inl_inl (a : Arc) :
    (glueAlongCurveRight (.inl (.inl a)) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inr (.inr a) :=
  (rfl)

@[simp]
theorem glueAlongCurveRight_inl_inr (a : ArcR) :
    (glueAlongCurveRight (.inl (.inr a)) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inl (.inr a) :=
  (rfl)

@[simp]
theorem glueAlongCurveRight_inr (c : AlphaCircle₂) :
    (glueAlongCurveRight (.inr c) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inr (.inl (.inr c)) :=
  (rfl)

/-- The `α`-curve of the glued diagram containing an `α`-curve of the first diagram is the left
arc `a` only for the left arc `a` itself. -/
@[simp]
theorem glueAlongCurveLeft_eq_inl_inl_iff {y : (ArcL ⊕ Arc) ⊕ AlphaCircle₁} {a : ArcL} :
    (glueAlongCurveLeft y : (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) =
      .inl (.inl a) ↔ y = .inl (.inl a) := by
  rcases y with (b | b) | c <;> simp

/-- No `α`-curve of the first diagram becomes a right arc of the glued diagram. -/
@[simp]
theorem glueAlongCurveLeft_ne_inl_inr (y : (ArcL ⊕ Arc) ⊕ AlphaCircle₁) (a : ArcR) :
    (glueAlongCurveLeft y : (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) ≠
      .inl (.inr a) := by
  rcases y with (b | b) | c <;> simp

/-- The `α`-curve of the glued diagram containing an `α`-curve of the second diagram is the right
arc `a` only for the right arc `a` itself. -/
@[simp]
theorem glueAlongCurveRight_eq_inl_inr_iff {y : (Arc ⊕ ArcR) ⊕ AlphaCircle₂} {a : ArcR} :
    (glueAlongCurveRight y : (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) =
      .inl (.inr a) ↔ y = .inl (.inr a) := by
  rcases y with (b | b) | c <;> simp

/-- No `α`-curve of the second diagram becomes a left arc of the glued diagram. -/
@[simp]
theorem glueAlongCurveRight_ne_inl_inl (y : (Arc ⊕ ArcR) ⊕ AlphaCircle₂) (a : ArcL) :
    (glueAlongCurveRight y : (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) ≠
      .inl (.inl a) := by
  rcases y with (b | b) | c <;> simp

theorem glueAlongCurveLeft_injective :
    Function.Injective (glueAlongCurveLeft :
      (ArcL ⊕ Arc) ⊕ AlphaCircle₁ → (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) := by
  rintro ((a | a) | c) ((b | b) | d) h <;> simp_all

theorem glueAlongCurveRight_injective :
    Function.Injective (glueAlongCurveRight :
      (Arc ⊕ ArcR) ⊕ AlphaCircle₂ → (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) := by
  rintro ((a | a) | c) ((b | b) | d) h <;> simp_all

variable (H₁ : BorderedHeegaardIntersectionSystem g₁ (ArcL ⊕ Arc) AlphaCircle₁ Point₁)
  (H₂ : BorderedHeegaardIntersectionSystem g₂ (Arc ⊕ ArcR) AlphaCircle₂ Point₂)

/-- The intersection data of the diagram `H₁ ∪ H₂` obtained by gluing a diagram `H₁` with left
arcs `ArcL` and right arcs `Arc` to a diagram `H₂` with left arcs `Arc` and right arcs `ArcR`
along their common boundary circle: its intersection points are those of `H₁` and of `H₂`, its
`β`-circles are those of `H₁` followed by those of `H₂`, its left arcs are those of `H₁`, its
right arcs those of `H₂`, and its `α`-circles are those of `H₁`, those of `H₂`, and one circle for
each arc of `Arc`, made of the right arc of `H₁` and the left arc of `H₂` with the same ends. -/
def glueAlong :
    BorderedHeegaardIntersectionSystem (g₁ + g₂) (ArcL ⊕ ArcR)
      ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) (Point₁ ⊕ Point₂) where
  alpha := Sum.elim (glueAlongCurveLeft ∘ H₁.alpha) (glueAlongCurveRight ∘ H₂.alpha)
  beta := finSumFinEquiv ∘ Sum.map H₁.beta H₂.beta

@[simp]
theorem glueAlong_alpha_inl (p : Point₁) :
    (glueAlong H₁ H₂).alpha (.inl p) = glueAlongCurveLeft (H₁.alpha p) :=
  (rfl)

@[simp]
theorem glueAlong_alpha_inr (p : Point₂) :
    (glueAlong H₁ H₂).alpha (.inr p) = glueAlongCurveRight (H₂.alpha p) :=
  (rfl)

@[simp]
theorem glueAlong_beta_inl (p : Point₁) :
    (glueAlong H₁ H₂).beta (.inl p) = Fin.castAdd g₂ (H₁.beta p) :=
  (rfl)

@[simp]
theorem glueAlong_beta_inr (p : Point₂) :
    (glueAlong H₁ H₂).beta (.inr p) = Fin.natAdd g₁ (H₂.beta p) :=
  (rfl)

variable {H₁ H₂}

/-- The points of the glued diagram on the `β`-circle `j` of the first diagram are the points of
the first diagram on `j`. -/
theorem glueAlong_beta_eq_castAdd_iff (q : Point₁ ⊕ Point₂) (j : Fin g₁) :
    (glueAlong H₁ H₂).beta q = Fin.castAdd g₂ j ↔ ∃ p, q = .inl p ∧ H₁.beta p = j := by
  rcases q with p | p
  · simp
  · simp only [glueAlong_beta_inr, reduceCtorEq, false_and, exists_false, iff_false, Fin.ext_iff,
      Fin.val_natAdd, Fin.val_castAdd]
    omega

/-- The points of the glued diagram on the `β`-circle `j` of the second diagram are the points of
the second diagram on `j`. -/
theorem glueAlong_beta_eq_natAdd_iff (q : Point₁ ⊕ Point₂) (j : Fin g₂) :
    (glueAlong H₁ H₂).beta q = Fin.natAdd g₁ j ↔ ∃ p, q = .inr p ∧ H₂.beta p = j := by
  rcases q with p | p
  · simp only [glueAlong_beta_inl, reduceCtorEq, false_and, exists_false, iff_false, Fin.ext_iff,
      Fin.val_natAdd, Fin.val_castAdd]
    omega
  · simp

theorem glueAlong_beta_gluePoint (x₁ : H₁.Generator) (x₂ : H₂.Generator) (j : Fin (g₁ + g₂)) :
    (glueAlong H₁ H₂).beta (gluePoint x₁ x₂ j) = j := by
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp

/-- The `α`-curves of the points of a pair of generators, read through the two diagrams. -/
private theorem glueAlong_alpha_comp_gluePoint (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    (glueAlong H₁ H₂).alpha ∘ gluePoint x₁ x₂ =
      Sum.elim (glueAlongCurveLeft ∘ H₁.alpha ∘ x₁.point)
        (glueAlongCurveRight ∘ H₂.alpha ∘ x₂.point) ∘ finSumFinEquiv.symm := by
  ext j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp

/-- The points of a pair of generators lie on distinct `α`-curves of the glued diagram exactly
when the right occupancy of the first generator and the left occupancy of the second are disjoint:
the `α`-circles and the outer arcs of the two diagrams stay apart, and an `α`-circle made of two
glued arcs meets both points only if both generators occupy its arcs. -/
theorem glueAlong_alpha_comp_gluePoint_injective_iff (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    Function.Injective ((glueAlong H₁ H₂).alpha ∘ gluePoint x₁ x₂) ↔
      Disjoint (H₁.occupiedRight x₁) (H₂.occupiedLeft x₂) := by
  rw [glueAlong_alpha_comp_gluePoint, Equiv.injective_comp, Sum.elim_injective, disjoint_left]
  refine ⟨?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨-, -, h⟩ a ha₁ ha₂
    obtain ⟨i, hi⟩ := mem_occupiedRight.1 ha₁
    obtain ⟨j, hj⟩ := mem_occupiedLeft.1 ha₂
    exact h i j (by simp [hi, hj])
  · exact glueAlongCurveLeft_injective.comp x₁.alpha_comp_point_injective
  · exact glueAlongCurveRight_injective.comp x₂.alpha_comp_point_injective
  · intro i j hij
    rcases hi : H₁.alpha (x₁.point i) with (a | a) | c <;>
      rcases hj : H₂.alpha (x₂.point j) with (b | b) | d <;>
      simp only [Function.comp_apply, hi, hj, glueAlongCurveLeft_inl_inl,
        glueAlongCurveLeft_inl_inr, glueAlongCurveLeft_inr, glueAlongCurveRight_inl_inl,
        glueAlongCurveRight_inl_inr, glueAlongCurveRight_inr, reduceCtorEq, Sum.inr.injEq,
        Sum.inl.injEq] at hij
    subst hij
    exact h (mem_occupiedRight.2 ⟨i, hi⟩) (mem_occupiedLeft.2 ⟨j, hj⟩)

/-- The points of a pair of generators meet every `α`-circle of the glued diagram exactly when
every glued arc is occupied by one of the two generators: each generator already meets every
`α`-circle of its own diagram. -/
theorem forall_exists_glueAlong_alpha_gluePoint_eq_inr_iff [Fintype Arc] [DecidableEq Arc]
    (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    (∀ c, ∃ j, (glueAlong H₁ H₂).alpha (gluePoint x₁ x₂ j) = .inr c) ↔
      H₁.occupiedRight x₁ ∪ H₂.occupiedLeft x₂ = univ := by
  rw [eq_univ_iff_forall]
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h (.inr a)
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · rcases hi : H₁.alpha (x₁.point j) with (b | b) | c
      · simp [hi] at hj
      · obtain rfl : b = a := by simpa [hi] using hj
        exact mem_union.2 (.inl (mem_occupiedRight.2 ⟨j, hi⟩))
      · simp [hi] at hj
    · rcases hi : H₂.alpha (x₂.point j) with (b | b) | c
      · obtain rfl : b = a := by simpa [hi] using hj
        exact mem_union.2 (.inr (mem_occupiedLeft.2 ⟨j, hi⟩))
      · simp [hi] at hj
      · simp [hi] at hj
  · rintro ((c | c) | a)
    · obtain ⟨j, hj⟩ := x₁.exists_alpha_point_eq_inr c
      exact ⟨Fin.castAdd g₂ j, by simp [hj]⟩
    · obtain ⟨j, hj⟩ := x₂.exists_alpha_point_eq_inr c
      exact ⟨Fin.natAdd g₁ j, by simp [hj]⟩
    · rcases mem_union.1 (h a) with ha | ha
      · obtain ⟨j, hj⟩ := mem_occupiedRight.1 ha
        exact ⟨Fin.castAdd g₂ j, by simp [hj]⟩
      · obtain ⟨j, hj⟩ := mem_occupiedLeft.1 ha
        exact ⟨Fin.natAdd g₁ j, by simp [hj]⟩

/-! ### The generators of the glued diagram -/

/-- The generator of the glued diagram made of a pair of generators whose right and left
occupancies along the glued boundary circle are complementary. -/
def glueAlongGenerator [Fintype Arc] [DecidableEq Arc] (x₁ : H₁.Generator) (x₂ : H₂.Generator)
    (h : H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ) : (glueAlong H₁ H₂).Generator where
  point := gluePoint x₁ x₂
  beta_point := glueAlong_beta_gluePoint x₁ x₂
  alpha_comp_point_injective :=
    (glueAlong_alpha_comp_gluePoint_injective_iff x₁ x₂).2 (by simp [h, disjoint_compl_left])
  exists_alpha_point_eq_inr :=
    (forall_exists_glueAlong_alpha_gluePoint_eq_inr_iff x₁ x₂).2 (by simp [h])

@[simp]
theorem glueAlongGenerator_point [Fintype Arc] [DecidableEq Arc] (x₁ : H₁.Generator)
    (x₂ : H₂.Generator) (h : H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ) :
    (glueAlongGenerator x₁ x₂ h).point = gluePoint x₁ x₂ :=
  (rfl)

/-- The point of a generator of the glued diagram on the `β`-circle `j` of the first diagram, an
intersection point of the first diagram. -/
noncomputable def glueAlongLeftPoint (x : (glueAlong H₁ H₂).Generator) (j : Fin g₁) : Point₁ :=
  (x.point (Fin.castAdd g₂ j)).getLeft (by
    obtain ⟨p, hp, -⟩ := (glueAlong_beta_eq_castAdd_iff _ j).1 (x.beta_point _)
    simp [hp])

/-- The point of a generator of the glued diagram on the `β`-circle `j` of the second diagram, an
intersection point of the second diagram. -/
noncomputable def glueAlongRightPoint (x : (glueAlong H₁ H₂).Generator) (j : Fin g₂) : Point₂ :=
  (x.point (Fin.natAdd g₁ j)).getRight (by
    obtain ⟨p, hp, -⟩ := (glueAlong_beta_eq_natAdd_iff _ j).1 (x.beta_point _)
    simp [hp])

@[simp]
theorem inl_glueAlongLeftPoint (x : (glueAlong H₁ H₂).Generator) (j : Fin g₁) :
    .inl (glueAlongLeftPoint x j) = x.point (Fin.castAdd g₂ j) :=
  Sum.inl_getLeft _ _

@[simp]
theorem inr_glueAlongRightPoint (x : (glueAlong H₁ H₂).Generator) (j : Fin g₂) :
    .inr (glueAlongRightPoint x j) = x.point (Fin.natAdd g₁ j) :=
  Sum.inr_getRight _ _

theorem beta_glueAlongLeftPoint (x : (glueAlong H₁ H₂).Generator) (j : Fin g₁) :
    H₁.beta (glueAlongLeftPoint x j) = j := by
  have h := x.beta_point (Fin.castAdd g₂ j)
  rw [← inl_glueAlongLeftPoint, glueAlong_beta_inl] at h
  exact Fin.castAdd_injective _ _ h

theorem beta_glueAlongRightPoint (x : (glueAlong H₁ H₂).Generator) (j : Fin g₂) :
    H₂.beta (glueAlongRightPoint x j) = j := by
  have h := x.beta_point (Fin.natAdd g₁ j)
  rw [← inr_glueAlongRightPoint, glueAlong_beta_inr] at h
  exact Fin.natAdd_injective _ _ h

/-- The generator of the first diagram cut out of a generator of the glued diagram: its points on
the `β`-circles of the first diagram. -/
noncomputable def glueAlongLeft (x : (glueAlong H₁ H₂).Generator) : H₁.Generator where
  point := glueAlongLeftPoint x
  beta_point := beta_glueAlongLeftPoint x
  alpha_comp_point_injective i j hij := by
    have h : (glueAlong H₁ H₂).alpha (x.point (Fin.castAdd g₂ i)) =
        (glueAlong H₁ H₂).alpha (x.point (Fin.castAdd g₂ j)) := by
      rw [← inl_glueAlongLeftPoint, ← inl_glueAlongLeftPoint, glueAlong_alpha_inl,
        glueAlong_alpha_inl]
      exact congrArg glueAlongCurveLeft hij
    exact Fin.castAdd_injective _ _ (x.alpha_comp_point_injective h)
  exists_alpha_point_eq_inr c := by
    obtain ⟨j, hj⟩ := x.exists_alpha_point_eq_inr (.inl (.inl c))
    have hβ := x.beta_point j
    rcases hq : x.point j with p | p
    · rw [hq, glueAlong_beta_inl] at hβ
      rw [hq, glueAlong_alpha_inl] at hj
      refine ⟨H₁.beta p, ?_⟩
      have hp : glueAlongLeftPoint x (H₁.beta p) = p := by
        apply Sum.inl_injective
        rw [inl_glueAlongLeftPoint, hβ, hq]
      rw [hp]
      exact glueAlongCurveLeft_injective (hj.trans (glueAlongCurveLeft_inr c).symm)
    · rw [hq, glueAlong_alpha_inr] at hj
      rcases hp : H₂.alpha p with (b | b) | d <;> simp [hp] at hj

/-- The generator of the second diagram cut out of a generator of the glued diagram: its points on
the `β`-circles of the second diagram. -/
noncomputable def glueAlongRight (x : (glueAlong H₁ H₂).Generator) : H₂.Generator where
  point := glueAlongRightPoint x
  beta_point := beta_glueAlongRightPoint x
  alpha_comp_point_injective i j hij := by
    have h : (glueAlong H₁ H₂).alpha (x.point (Fin.natAdd g₁ i)) =
        (glueAlong H₁ H₂).alpha (x.point (Fin.natAdd g₁ j)) := by
      rw [← inr_glueAlongRightPoint, ← inr_glueAlongRightPoint, glueAlong_alpha_inr,
        glueAlong_alpha_inr]
      exact congrArg glueAlongCurveRight hij
    exact Fin.natAdd_injective _ _ (x.alpha_comp_point_injective h)
  exists_alpha_point_eq_inr c := by
    obtain ⟨j, hj⟩ := x.exists_alpha_point_eq_inr (.inl (.inr c))
    have hβ := x.beta_point j
    rcases hq : x.point j with p | p
    · rw [hq, glueAlong_alpha_inl] at hj
      rcases hp : H₁.alpha p with (b | b) | d <;> simp [hp] at hj
    · rw [hq, glueAlong_beta_inr] at hβ
      rw [hq, glueAlong_alpha_inr] at hj
      refine ⟨H₂.beta p, ?_⟩
      have hp : glueAlongRightPoint x (H₂.beta p) = p := by
        apply Sum.inr_injective
        rw [inr_glueAlongRightPoint, hβ, hq]
      rw [hp]
      exact glueAlongCurveRight_injective (hj.trans (glueAlongCurveRight_inr c).symm)

@[simp]
theorem glueAlongLeft_point (x : (glueAlong H₁ H₂).Generator) :
    (glueAlongLeft x).point = glueAlongLeftPoint x :=
  (rfl)

@[simp]
theorem glueAlongRight_point (x : (glueAlong H₁ H₂).Generator) :
    (glueAlongRight x).point = glueAlongRightPoint x :=
  (rfl)

/-- A generator of the glued diagram consists of the points of the two generators cut out of it. -/
theorem gluePoint_glueAlongLeft_glueAlongRight (x : (glueAlong H₁ H₂).Generator) :
    gluePoint (glueAlongLeft x) (glueAlongRight x) = x.point := by
  ext j
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp

/-- The occupancy of a generator of the glued diagram: its left arcs are those occupied by the
generator of the first diagram cut out of it, and its right arcs those occupied by the generator
of the second diagram. -/
theorem occupied_glueAlong (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).occupied x =
      (H₁.occupiedLeft (glueAlongLeft x)).disjSum (H₂.occupiedRight (glueAlongRight x)) := by
  ext a
  rw [mem_occupied, ← gluePoint_glueAlongLeft_glueAlongRight,
    finSumFinEquiv.symm.exists_congr_left, Sum.exists]
  rcases a with a | a <;> simp [-inl_glueAlongLeftPoint, -inr_glueAlongRightPoint]

@[simp]
theorem occupiedLeft_glueAlong (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).occupiedLeft x = H₁.occupiedLeft (glueAlongLeft x) := by
  rw [occupiedLeft, occupied_glueAlong, toLeft_disjSum]

@[simp]
theorem occupiedRight_glueAlong (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).occupiedRight x = H₂.occupiedRight (glueAlongRight x) := by
  rw [occupiedRight, occupied_glueAlong, toRight_disjSum]

/-- The right occupancy of the first generator cut out of a generator of the glued diagram is the
complement of the left occupancy of the second: each `α`-circle made of two glued arcs contains
exactly one point of the generator. -/
theorem occupiedRight_glueAlongLeft [Fintype Arc] [DecidableEq Arc]
    (x : (glueAlong H₁ H₂).Generator) :
    H₁.occupiedRight (glueAlongLeft x) = (H₂.occupiedLeft (glueAlongRight x))ᶜ := by
  have hinj := (glueAlong_alpha_comp_gluePoint_injective_iff (glueAlongLeft x)
    (glueAlongRight x)).1 (by
      rw [gluePoint_glueAlongLeft_glueAlongRight]
      exact x.alpha_comp_point_injective)
  have hsurj := (forall_exists_glueAlong_alpha_gluePoint_eq_inr_iff (glueAlongLeft x)
    (glueAlongRight x)).1 (by
      rw [gluePoint_glueAlongLeft_glueAlongRight]
      exact x.exists_alpha_point_eq_inr)
  rw [eq_compl_iff_isCompl, isCompl_iff, codisjoint_iff]
  exact ⟨hinj, by simpa using hsurj⟩

@[simp]
theorem glueAlongLeft_glueAlongGenerator [Fintype Arc] [DecidableEq Arc] (x₁ : H₁.Generator)
    (x₂ : H₂.Generator) (h : H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ) :
    glueAlongLeft (glueAlongGenerator x₁ x₂ h) = x₁ := by
  ext j
  apply Sum.inl_injective (β := Point₂)
  simp

@[simp]
theorem glueAlongRight_glueAlongGenerator [Fintype Arc] [DecidableEq Arc] (x₁ : H₁.Generator)
    (x₂ : H₂.Generator) (h : H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ) :
    glueAlongRight (glueAlongGenerator x₁ x₂ h) = x₂ := by
  ext j
  apply Sum.inr_injective (α := Point₁)
  simp

variable [Fintype Arc] [DecidableEq Arc]

/-- **The generators of a diagram glued along a boundary circle.** The generators of `H₁ ∪ H₂`
are the pairs of generators of `H₁` and of `H₂` whose occupancies along the glued boundary circle
are complementary: a generator of `H₁ ∪ H₂` has one point on each `α`-circle made of two arcs,
lying on one of the two arcs. -/
noncomputable def glueAlongGeneratorEquiv :
    (glueAlong H₁ H₂).Generator ≃
      {x : H₁.Generator × H₂.Generator // H₁.occupiedRight x.1 = (H₂.occupiedLeft x.2)ᶜ} where
  toFun x := ⟨(glueAlongLeft x, glueAlongRight x), occupiedRight_glueAlongLeft x⟩
  invFun x := glueAlongGenerator x.val.1 x.val.2 x.property
  left_inv x := Generator.ext (gluePoint_glueAlongLeft_glueAlongRight x)
  right_inv _ := Subtype.ext (Prod.ext (glueAlongLeft_glueAlongGenerator _ _ _)
    (glueAlongRight_glueAlongGenerator _ _ _))

@[simp]
theorem coe_glueAlongGeneratorEquiv (x : (glueAlong H₁ H₂).Generator) :
    (glueAlongGeneratorEquiv x : H₁.Generator × H₂.Generator) =
      (glueAlongLeft x, glueAlongRight x) :=
  (rfl)

@[simp]
theorem glueAlongGeneratorEquiv_symm_apply
    (x : {x : H₁.Generator × H₂.Generator // H₁.occupiedRight x.1 = (H₂.occupiedLeft x.2)ᶜ}) :
    glueAlongGeneratorEquiv.symm x = glueAlongGenerator x.val.1 x.val.2 x.property :=
  (rfl)

/-! ### The idempotents of the generators of the glued diagram -/

section Idempotents

variable (R : Type*) [CommSemiring R] {αL α αR : Type*} [LinearOrder αL] [Fintype αL]
  [LinearOrder α] [Fintype α] [LinearOrder αR] [Fintype αR] (ML : αL → ArcL) (M : α → Arc)
  (MR : αR → ArcR)

omit [Fintype Arc] [DecidableEq Arc] in
/-- The left idempotent of a generator of the glued diagram is that of the generator of the first
diagram cut out of it. -/
@[simp]
theorem leftTypeDIdem_glueAlong [Fintype ArcL] [DecidableEq ArcL]
    (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).leftTypeDIdem R ML x = H₁.leftTypeDIdem R ML (glueAlongLeft x) := by
  rw [leftTypeDIdem_def, leftTypeDIdem_def, occupiedLeft_glueAlong]

omit [Fintype Arc] [DecidableEq Arc] in
/-- The right idempotent of a generator of the glued diagram is that of the generator of the
second diagram cut out of it. -/
@[simp]
theorem rightTypeAIdem_glueAlong [DecidableEq ArcR] (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).rightTypeAIdem R MR x = H₂.rightTypeAIdem R MR (glueAlongRight x) := by
  rw [rightTypeAIdem_def, rightTypeAIdem_def, occupiedRight_glueAlong]

/-- The product `I(o_R(x₁)) I(o_L(x₂)ᶜ)` of the right idempotent of a generator of the first
diagram and the left idempotent of a generator of the second, for the matching `M` of the points
of the glued boundary circle by the glued arcs, is `I(o_R(x₁))` when `o_R(x₁) = o_L(x₂)ᶜ`, and zero
otherwise. -/
theorem rightTypeAIdem_mul_leftTypeDIdem (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    H₁.rightTypeAIdem R M x₁ * H₂.leftTypeDIdem R M x₂ =
      if H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ then H₁.rightTypeAIdem R M x₁ else 0 :=
  StrandsAlgebra.matchedIdem_mul_matchedIdem M _ _

/-- When every glued arc has an end and the coefficients are nontrivial,
`I(o_R(x₁)) I(o_L(x₂)ᶜ)` is nonzero exactly when `o_R(x₁)` and `o_L(x₂)` are complementary. These
are the pairs giving generators `x₁ ⊗ x₂` of the box tensor product of the type `DA` bimodules of
the two diagrams over the idempotents. -/
theorem rightTypeAIdem_mul_leftTypeDIdem_ne_zero_iff [Nontrivial R] {M : α → Arc}
    (hM : Function.Surjective M) (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    H₁.rightTypeAIdem R M x₁ * H₂.leftTypeDIdem R M x₂ ≠ 0 ↔
      H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ :=
  StrandsAlgebra.matchedIdem_mul_matchedIdem_ne_zero_iff (by simp [hM.range_eq])

/-- **The generators of a glued diagram are those of the box tensor product.** When every glued
arc has an end and the coefficients are nontrivial, the generators of `H₁ ∪ H₂` are the pairs of
generators `x₁` of `H₁` and `x₂` of `H₂` with `I(o_R(x₁)) I(o_L(x₂)ᶜ) ≠ 0`, which index the
generators `x₁ ⊗ x₂` of the box tensor product of the type `DA` bimodules of `H₁` and `H₂` over
the idempotents. -/
noncomputable def glueAlongGeneratorEquivIdem [Nontrivial R] {M : α → Arc}
    (hM : Function.Surjective M) :
    (glueAlong H₁ H₂).Generator ≃
      {x : H₁.Generator × H₂.Generator //
        H₁.rightTypeAIdem R M x.1 * H₂.leftTypeDIdem R M x.2 ≠ 0} :=
  glueAlongGeneratorEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ (rightTypeAIdem_mul_leftTypeDIdem_ne_zero_iff R hM _ _).symm)

@[simp]
theorem coe_glueAlongGeneratorEquivIdem [Nontrivial R] {M : α → Arc}
    (hM : Function.Surjective M) (x : (glueAlong H₁ H₂).Generator) :
    (glueAlongGeneratorEquivIdem R hM x : H₁.Generator × H₂.Generator) =
      (glueAlongLeft x, glueAlongRight x) :=
  (rfl)

end Idempotents

end GlueAlong

end BorderedHeegaardIntersectionSystem

/-! ### Two generators over different summands

In the genus-two intersection data `twoSided`, with two left arcs, two right arcs and no
`α`-circle, the `β`-circle `0` meets the left arc `0` in one point, and the `β`-circle `1` meets
the left arc `1` and the right arc `0` in one point each. The generator through the left arc `1`
occupies both left arcs and no right arc, and the generator through the right arc `0` occupies one
left arc and one right arc. So, by `leftTypeDIdem_mem_matchedSummand` and
`rightTypeAIdem_mem_matchedSummand`, the left idempotents of the two generators have `0` and `1`
strands, and so do their right idempotents: the bimodule of such a diagram is spread over two
pairs of summands.
-/

section Examples

open BorderedHeegaardIntersectionSystem

/-- Genus-two intersection data with two left arcs, two right arcs and no `α`-circle. -/
private abbrev twoSided : BorderedHeegaardIntersectionSystem 2 (Fin 2 ⊕ Fin 2) Empty (Fin 3) :=
  ⟨![.inl (.inl 0), .inl (.inl 1), .inl (.inr 0)], ![0, 1, 1]⟩

/-- The generator of `twoSided` with its points on the left arcs `0` and `1` (for `q = 1`), or on
the left arc `0` and the right arc `0` (for `q = 2`). -/
private def twoSidedGenerator (q : Fin 3) (hq : q ≠ 0 := by decide)
    (hq' : twoSided.beta q = 1 := by decide) : twoSided.Generator where
  point := ![0, q]
  beta_point j := by
    fin_cases j
    · rfl
    · exact hq'
  alpha_comp_point_injective := by
    revert hq hq'
    fin_cases q <;> decide
  exists_alpha_point_eq_inr c := c.elim

example : twoSided.occupiedLeft (twoSidedGenerator 1) = univ ∧
    twoSided.occupiedRight (twoSidedGenerator 1) = ∅ ∧
    twoSided.occupiedLeft (twoSidedGenerator 2) = {0} ∧
    twoSided.occupiedRight (twoSidedGenerator 2) = {0} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a <;> fin_cases a <;>
    simp [twoSidedGenerator, Fin.exists_fin_two]

end Examples

end TauCeti
