/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sum
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Occupancy
public import TauCeti.LowDimTopology.Heegaard.Generator

/-!
# Generators of bordered Heegaard diagrams and their idempotents

A bordered Heegaard diagram of Lipshitz, Ozsváth and Thurston is a compact surface `Σ` of genus
`g` with one boundary circle, carrying `g` disjoint `β`-circles and an `α`-system made of `2k`
disjoint `α`-arcs with their ends on `∂Σ` and `g - k` disjoint `α`-circles in the interior. The
boundary circle with the ends of the `α`-arcs is a pointed matched circle `Z` with `4k` points,
the two ends of each arc forming a matched pair. A *generator* is a set of `g` intersection
points of the `α`- and `β`-curves with exactly one point on each `β`-circle, exactly one on each
`α`-circle, and at most one on each `α`-arc. Its *occupancy* `o(x)` is the set of `α`-arcs it
meets; counting points shows that it has `g - (g - k) = k` elements.

The occupancy decides the idempotent of a generator in the two bordered invariants: in the type
`A` module `CFA(H)` over the algebra `A(Z)` the generator `x` satisfies `x I_A(x) = x` with
`I_A(x) = I(o(x))`, and in the type `D` structure `CFD(H)` over `A(-Z)` it satisfies
`I_D(x) x = x` with `I_D(x) = I(o(x)ᶜ)`, the idempotent of the complementary set of arcs. The
idempotent `I(s)` of a set `s` of matched pairs only depends on the pairs, and `-Z` has the same
pairs as `Z`. Both idempotents have `k` strands, so the bordered invariants of a diagram whose
boundary has genus `k` live over the summands with `k` strands.

Gluing a diagram `H₁` with boundary `Z` to a diagram `H₂` with boundary `-Z` along their
boundaries joins each `α`-arc of `H₁` to the `α`-arc of `H₂` with the same ends into an
`α`-circle, and gives a closed Heegaard diagram `H₁ ∪ H₂` of genus `g₁ + g₂`. Its generators are
exactly the pairs `(x₁, x₂)` of generators with complementary occupancies, that is, with
`I_A(x₁) I_D(x₂) ≠ 0`: these are the generators `x₁ ⊗ x₂` of the box tensor product
`CFA(H₁) ⊠ CFD(H₂)` over the idempotents. This is the identification of generators in the
pairing theorem `CF̂(H₁ ∪ H₂) ≃ CFA(H₁) ⊠ CFD(H₂)`.

Here a diagram is recorded only by its intersection data, as in
`TauCeti.LowDimTopology.Heegaard.Generator`: each intersection point has a `β`-circle in `Fin g`
and an `α`-curve, an arc in `Arc` or a circle in `AlphaCircle`
(`TauCeti.BorderedHeegaardIntersectionSystem`). For the idempotents the arcs are labelled by the
pairs of the matched circle through a map `M` from its points to `Arc`, sending each point to the
arc ending there, as in the matched subalgebra `TauCeti.StrandsAlgebra.matchedSubalgebra R M`;
for the algebra `A(-Z)` the points are read in the reversed order. The counts `2k` and `g - k` of
arcs and circles are hypotheses of the results that use them. Both glued diagrams use the same
labels of the arcs: the ends of an `α`-arc of `H₂` form the same matched pair. The agreement of
these data with an actual bordered diagram and of the generators with intersection points of the
tori in the symmetric product is geometric and is not formalized here.

## Main definitions

* `TauCeti.BorderedHeegaardIntersectionSystem`: the intersection data of a bordered Heegaard
  diagram.
* `TauCeti.BorderedHeegaardIntersectionSystem.Generator`: its generators, one intersection point
  on each `β`-circle, on distinct `α`-curves, meeting every `α`-circle.
* `TauCeti.BorderedHeegaardIntersectionSystem.occupied`: the occupancy `o(x)`.
* `TauCeti.BorderedHeegaardIntersectionSystem.generatorChain`: the `0`-chain of a generator, the
  indicator of its points.
* `TauCeti.BorderedHeegaardIntersectionSystem.typeAIdem`,
  `TauCeti.BorderedHeegaardIntersectionSystem.typeDIdem`: the idempotents `I_A(x)` and `I_D(x)`.
* `TauCeti.BorderedHeegaardIntersectionSystem.genusOneGeneratorEquiv`: the generators of a
  genus-one diagram without `α`-circles are its intersection points.
* `TauCeti.BorderedHeegaardIntersectionSystem.glue`: the intersection data of the closed diagram
  `H₁ ∪ H₂`.
* `TauCeti.BorderedHeegaardIntersectionSystem.glueBeta`: the `β`-circles of the intersection
  points of a diagram glued from two diagrams, and
  `TauCeti.BorderedHeegaardIntersectionSystem.glueLeftPoint`,
  `TauCeti.BorderedHeegaardIntersectionSystem.glueRightPoint` the points of the two diagrams in a
  family of points of the glued diagram with one point on each `β`-circle.

## Main results

* `TauCeti.BorderedHeegaardIntersectionSystem.card_occupied_add_card`: `#o(x) + (g - k) = g`.
* `TauCeti.BorderedHeegaardIntersectionSystem.occupied_eq_singleton_of_alpha_eq`: in a genus-one
  diagram without `α`-circles, a generator occupies the arc through its point.
* `TauCeti.BorderedHeegaardIntersectionSystem.occupied_eq_singleton`: a genus-one diagram with a
  single intersection point and no `α`-circle has a unique generator, which occupies the arc
  through that point.
* `TauCeti.BorderedHeegaardIntersectionSystem.typeAIdem_mem_matchedSummand`,
  `TauCeti.BorderedHeegaardIntersectionSystem.typeDIdem_mem_matchedSummand`: both idempotents lie
  in the summand with `k` strands.
* `TauCeti.BorderedHeegaardIntersectionSystem.typeAIdem_mul_typeDIdem_ne_zero_iff`:
  `I_A(x₁) I_D(x₂)` is nonzero exactly when `o(x₁) = o(x₂)ᶜ`.
* `TauCeti.BorderedHeegaardIntersectionSystem.glueGeneratorEquiv`: the generators of `H₁ ∪ H₂` are
  the pairs of generators with complementary occupancies, and
  `TauCeti.BorderedHeegaardIntersectionSystem.glueGeneratorEquivTypeAIdem` those with
  `I_A(x₁) I_D(x₂) ≠ 0`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687): Chapter 4
  (bordered Heegaard diagrams and their generators), the definitions of `CFD` and `CFA` (the
  idempotents `I_D(x)` and `I_A(x)`), and the proof of the pairing theorem, Theorem 1.3 (the
  generators of the glued diagram).
-/

public section

open Finset

namespace TauCeti

universe u v w

/-- The intersection data of a bordered Heegaard diagram of genus `g`: each intersection point
lies on one of the `g` `β`-circles and on one `α`-curve, which is either an `α`-arc in `Arc`,
with ends on the boundary circle, or an `α`-circle in `AlphaCircle`. Geometric surface data are
additional structure. -/
@[ext]
structure BorderedHeegaardIntersectionSystem (g : ℕ) (Arc : Type u) (AlphaCircle : Type v)
    (Point : Type w) where
  /-- The `α`-arc or `α`-circle containing an intersection point. -/
  alpha : Point → Arc ⊕ AlphaCircle
  /-- The `β`-circle containing an intersection point. -/
  beta : Point → Fin g

namespace BorderedHeegaardIntersectionSystem

variable {g : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w}
  (H : BorderedHeegaardIntersectionSystem g Arc AlphaCircle Point)

/-- A generator of a bordered Heegaard diagram: one intersection point on each `β`-circle, such
that no two of them lie on the same `α`-curve and every `α`-circle contains one of them. So each
`α`-circle contains exactly one point and each `α`-arc at most one. -/
@[ext]
structure Generator where
  /-- The point of the generator on the `β`-circle `j`. -/
  point : Fin g → Point
  beta_point (j : Fin g) : H.beta (point j) = j
  alpha_comp_point_injective : Function.Injective (H.alpha ∘ point)
  exists_alpha_point_eq_inr (c : AlphaCircle) : ∃ j, H.alpha (point j) = .inr c

attribute [simp] Generator.beta_point

/-- A generator is determined by its points. -/
theorem Generator.point_injective : Function.Injective (Generator.point (H := H)) :=
  fun _ _ ↦ Generator.ext

instance [Finite Point] : Finite H.Generator :=
  Finite.of_injective _ (Generator.point_injective H)

/-! ### The occupancy of a generator -/

/-- The occupancy `o(x)` of a generator: the set of `α`-arcs containing one of its points. -/
def occupied (x : H.Generator) : Finset Arc :=
  (univ.map ⟨H.alpha ∘ x.point, x.alpha_comp_point_injective⟩).toLeft

variable {H} in
@[simp]
theorem mem_occupied {x : H.Generator} {a : Arc} :
    a ∈ H.occupied x ↔ ∃ j, H.alpha (x.point j) = .inl a := by
  simp [occupied]

/-- **The occupancy of a generator** of a diagram of genus `g` with `g - k` `α`-circles has `k`
elements: the `g` points of a generator lie on distinct `α`-curves, one on each `α`-circle and
the others on the occupied arcs. -/
theorem card_occupied_add_card [Fintype AlphaCircle] (x : H.Generator) :
    #(H.occupied x) + Fintype.card AlphaCircle = g := by
  have hright : (univ.map ⟨H.alpha ∘ x.point, x.alpha_comp_point_injective⟩).toRight = univ := by
    ext c
    simpa using x.exists_alpha_point_eq_inr c
  have h := card_toLeft_add_card_toRight
    (u := univ.map ⟨H.alpha ∘ x.point, x.alpha_comp_point_injective⟩)
  rwa [hright, card_univ, card_map, card_univ, Fintype.card_fin] at h

/-! ### Genus-one diagrams without `α`-circles -/

section GenusOne

variable {Arc : Type u} {Point : Type w} (H : BorderedHeegaardIntersectionSystem 1 Arc Empty Point)

/-- **The generators of a genus-one diagram without `α`-circles are its intersection points**: a
generator is a single point on the only `β`-circle, and there is no `α`-circle for it to meet. -/
def genusOneGeneratorEquiv : H.Generator ≃ Point where
  toFun x := x.point 0
  invFun p :=
    { point _ := p
      beta_point _ := Subsingleton.elim _ _
      alpha_comp_point_injective := Function.injective_of_subsingleton _
      exists_alpha_point_eq_inr c := c.elim }
  left_inv x := Generator.ext (funext fun j ↦ by rw [Subsingleton.elim j 0])
  right_inv _ := rfl

@[simp]
theorem genusOneGeneratorEquiv_apply (x : H.Generator) : H.genusOneGeneratorEquiv x = x.point 0 :=
  (rfl)

@[simp]
theorem genusOneGeneratorEquiv_symm_apply_point (p : Point) (j : Fin 1) :
    (H.genusOneGeneratorEquiv.symm p).point j = p :=
  (rfl)

variable {H} in
/-- The generator of a genus-one diagram without `α`-circles whose point lies on the `α`-arc `a`
occupies `{a}`. -/
theorem occupied_eq_singleton_of_alpha_eq {x : H.Generator} {a : Arc}
    (h : H.alpha (x.point 0) = .inl a) : H.occupied x = {a} := by
  ext b
  simp [Fin.exists_fin_one, h, eq_comm]

end GenusOne

/-! ### Genus-one diagrams with a single intersection point -/

section OnePoint

variable {Arc : Type u} (H : BorderedHeegaardIntersectionSystem 1 Arc Empty Unit)

/-- **A genus-one diagram with a single intersection point and no `α`-circle has exactly one
generator**: that intersection point. This covers the bordered diagrams of the solid torus. -/
instance : Unique H.Generator :=
  H.genusOneGeneratorEquiv.unique

variable {H} in
/-- The generator of a genus-one diagram whose single intersection point lies on the `α`-arc `a`
occupies `{a}`. -/
theorem occupied_eq_singleton {a : Arc} (h : H.alpha () = .inl a) (x : H.Generator) :
    H.occupied x = {a} :=
  occupied_eq_singleton_of_alpha_eq h

end OnePoint

/-! ### The `0`-chain of a generator -/

/-- The `0`-chain of a generator: the indicator function of its intersection points. -/
noncomputable def generatorChain (x : H.Generator) : Point → ℤ :=
  (Set.range x.point).indicator 1

/-- The `0`-chain of a generator is the indicator of its points: an intersection point `q` is a
point of `x` exactly when it is the point of `x` on the `β`-circle through `q`. -/
@[simp]
theorem generatorChain_apply [DecidableEq Point] (x : H.Generator) (q : Point) :
    H.generatorChain x q = if x.point (H.beta q) = q then 1 else 0 := by
  have : q ∈ Set.range x.point ↔ x.point (H.beta q) = q :=
    ⟨by rintro ⟨j, rfl⟩; simp, fun h => ⟨_, h⟩⟩
  simp only [generatorChain, Set.indicator_apply, this, Pi.one_apply]

/-- Every coefficient of the `0`-chain of a generator is `0` or `1`. -/
theorem generatorChain_eq_zero_or_eq_one (x : H.Generator) (q : Point) :
    H.generatorChain x q = 0 ∨ H.generatorChain x q = 1 :=
  Set.indicator_eq_zero_or_self _ _ _

/-- The `0`-chain of a generator is the sum of the unit chains at its points. -/
theorem generatorChain_eq_sum_single [DecidableEq Point] (x : H.Generator) :
    H.generatorChain x = ∑ j, Pi.single (x.point j) 1 := by
  funext q
  rw [generatorChain_apply, Finset.sum_apply, Finset.sum_eq_single (H.beta q)]
  · simp [Pi.single_apply, eq_comm]
  · intro j _ hj
    exact Pi.single_eq_of_ne (fun h => hj (by simp [h])) 1
  · simp

/-- Pairing the `0`-chain of a generator with a function on intersection points sums the
function over the points of the generator. Only the zero and one scalar laws are needed, so
the values may lie in any commutative additive monoid with a zero-preserving `ℤ`-action. -/
theorem sum_generatorChain_smul [Fintype Point] {M : Type*} [AddCommMonoid M]
    [MulActionWithZero ℤ M] (x : H.Generator) (f : Point → M) :
    ∑ q, H.generatorChain x q • f q = ∑ j, f (x.point j) := by
  classical
  refine (Fintype.sum_of_injective x.point (Function.LeftInverse.injective x.beta_point) _ _
    (fun q hq => ?_) fun j => by simp).symm
  simp [show x.point (H.beta q) ≠ q from fun h => hq ⟨_, h⟩]

/-- Pairing the `0`-chain of a generator with a ring-valued function on intersection points sums
the function over the points of the generator. -/
theorem sum_generatorChain_mul [Fintype Point] {R : Type*} [Ring R] (x : H.Generator)
    (f : Point → R) : ∑ q, (H.generatorChain x q : R) * f q = ∑ j, f (x.point j) := by
  simp_rw [← zsmul_eq_mul]
  exact H.sum_generatorChain_smul x f

/-! ### The idempotents of a generator -/

section Idempotents

variable [DecidableEq Arc] (R : Type*) [CommSemiring R] {α : Type*} [LinearOrder α]
  [Fintype α] (M : α → Arc)

/-- The idempotent `I_A(x) = I(o(x))` of a generator in the type `A` module of the diagram: the
idempotent of the matched subalgebra for the matching `M` of the boundary points by the arcs
ending at them, at the occupied arcs. -/
noncomputable def typeAIdem (x : H.Generator) : StrandsAlgebra R α :=
  StrandsAlgebra.matchedIdem R M (H.occupied x)

/-- The idempotent `I_D(x) = I(o(x)ᶜ)` of a generator in the type `D` structure of the diagram:
the idempotent of the matched subalgebra for the matching `M` at the unoccupied arcs. For a
diagram with boundary `Z` the type `D` structure lives over `A(-Z)`, whose matching reads the
points of `Z` in the reversed order. -/
noncomputable def typeDIdem [Fintype Arc] (x : H.Generator) : StrandsAlgebra R α :=
  StrandsAlgebra.matchedIdem R M (H.occupied x)ᶜ

theorem typeAIdem_def (x : H.Generator) :
    H.typeAIdem R M x = StrandsAlgebra.matchedIdem R M (H.occupied x) :=
  (rfl)

theorem typeDIdem_def [Fintype Arc] (x : H.Generator) :
    H.typeDIdem R M x = StrandsAlgebra.matchedIdem R M (H.occupied x)ᶜ :=
  (rfl)

theorem isIdempotentElem_typeAIdem (x : H.Generator) : IsIdempotentElem (H.typeAIdem R M x) :=
  StrandsAlgebra.isIdempotentElem_matchedIdem M _

theorem isIdempotentElem_typeDIdem [Fintype Arc] (x : H.Generator) :
    IsIdempotentElem (H.typeDIdem R M x) :=
  StrandsAlgebra.isIdempotentElem_matchedIdem M _

/-- In a diagram of genus `g` with `g - k` `α`-circles, the idempotent `I_A(x)` has `k` strands. -/
theorem typeAIdem_mem_matchedSummand [Fintype AlphaCircle] {k : ℕ}
    (hk : Fintype.card AlphaCircle + k = g) (x : H.Generator) :
    H.typeAIdem R M x ∈ StrandsAlgebra.matchedSummand R M k := by
  have hx := H.card_occupied_add_card x
  obtain rfl : #(H.occupied x) = k := by omega
  exact StrandsAlgebra.matchedIdem_mem_matchedSummand M _

/-- In a diagram of genus `g` with `2k` `α`-arcs and `g - k` `α`-circles, the idempotent `I_D(x)`
has `k` strands. -/
theorem typeDIdem_mem_matchedSummand [Fintype Arc] [Fintype AlphaCircle] {k : ℕ}
    (hk : Fintype.card AlphaCircle + k = g) (hArc : Fintype.card Arc = 2 * k) (x : H.Generator) :
    H.typeDIdem R M x ∈ StrandsAlgebra.matchedSummand R M k := by
  have hx := H.card_occupied_add_card x
  have hc : #(H.occupied x)ᶜ = k := by
    rw [card_compl]
    omega
  rw [typeDIdem_def, ← hc]
  exact StrandsAlgebra.matchedIdem_mem_matchedSummand M _

variable {g₂ : ℕ} {AlphaCircle₂ : Type*} {Point₂ : Type*}
  (H₂ : BorderedHeegaardIntersectionSystem g₂ Arc AlphaCircle₂ Point₂)

/-- The product `I_A(x₁) I_D(x₂)` of the idempotents of generators of two diagrams with the same
arcs is `I_A(x₁)` when `o(x₁) = o(x₂)ᶜ`, and zero otherwise. -/
theorem typeAIdem_mul_typeDIdem [Fintype Arc] (x₁ : H.Generator) (x₂ : H₂.Generator) :
    H.typeAIdem R M x₁ * H₂.typeDIdem R M x₂ =
      if H.occupied x₁ = (H₂.occupied x₂)ᶜ then H.typeAIdem R M x₁ else 0 :=
  StrandsAlgebra.matchedIdem_mul_matchedIdem M _ _

/-- When every arc has an end and the coefficients are nontrivial, `I_A(x₁) I_D(x₂)` is nonzero
exactly when the occupancies `o(x₁)` and `o(x₂)` are complementary. These are the pairs giving
generators `x₁ ⊗ x₂` of the box tensor product of the type `A` module of the first diagram with
the type `D` structure of the second over the idempotents. -/
theorem typeAIdem_mul_typeDIdem_ne_zero_iff [Fintype Arc] [Nontrivial R]
    (hM : Function.Surjective M) (x₁ : H.Generator) (x₂ : H₂.Generator) :
    H.typeAIdem R M x₁ * H₂.typeDIdem R M x₂ ≠ 0 ↔ H.occupied x₁ = (H₂.occupied x₂)ᶜ :=
  StrandsAlgebra.matchedIdem_mul_matchedIdem_ne_zero_iff (by simp [hM.range_eq])

end Idempotents

/-! ### Gluing two bordered diagrams -/

section Glue

variable {g₁ g₂ : ℕ} {AlphaCircle₁ : Type*} {AlphaCircle₂ : Type*} {Point₁ : Type*}
  {Point₂ : Type*}

/-- The `α`-curve of the glued diagram containing an `α`-arc or `α`-circle of the first diagram:
an arc becomes the circle made of the two arcs with its ends. -/
def glueCurveLeft : Arc ⊕ AlphaCircle₁ → (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc :=
  Sum.elim .inr (.inl ∘ .inl)

/-- The `α`-curve of the glued diagram containing an `α`-arc or `α`-circle of the second
diagram. -/
def glueCurveRight : Arc ⊕ AlphaCircle₂ → (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc :=
  Sum.elim .inr (.inl ∘ .inr)

@[simp]
theorem glueCurveLeft_inl (a : Arc) :
    (glueCurveLeft (.inl a) : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) = .inr a :=
  (rfl)

@[simp]
theorem glueCurveLeft_inr (c : AlphaCircle₁) :
    (glueCurveLeft (.inr c) : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) = .inl (.inl c) :=
  (rfl)

@[simp]
theorem glueCurveRight_inl (a : Arc) :
    (glueCurveRight (.inl a) : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) = .inr a :=
  (rfl)

@[simp]
theorem glueCurveRight_inr (c : AlphaCircle₂) :
    (glueCurveRight (.inr c) : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) = .inl (.inr c) :=
  (rfl)

theorem glueCurveLeft_injective :
    Function.Injective
      (glueCurveLeft : Arc ⊕ AlphaCircle₁ → (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :=
  Sum.inr_injective.sumElim (Sum.inl_injective.comp Sum.inl_injective) (by simp)

theorem glueCurveRight_injective :
    Function.Injective
      (glueCurveRight : Arc ⊕ AlphaCircle₂ → (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :=
  Sum.inr_injective.sumElim (Sum.inl_injective.comp Sum.inr_injective) (by simp)

section GluePoint

variable {Arc₁ Arc₂ : Type*} {H₁ : BorderedHeegaardIntersectionSystem g₁ Arc₁ AlphaCircle₁ Point₁}
  {H₂ : BorderedHeegaardIntersectionSystem g₂ Arc₂ AlphaCircle₂ Point₂}

/-- The points of a pair of generators, one on each `β`-circle of a diagram glued from the two
diagrams, whose `β`-circles are those of the first followed by those of the second. The two
diagrams may have different arcs, as when only some of their boundary circles are glued. -/
def gluePoint (x₁ : H₁.Generator) (x₂ : H₂.Generator) (j : Fin (g₁ + g₂)) : Point₁ ⊕ Point₂ :=
  Sum.elim (.inl ∘ x₁.point) (.inr ∘ x₂.point) (finSumFinEquiv.symm j)

@[simp]
theorem gluePoint_castAdd (x₁ : H₁.Generator) (x₂ : H₂.Generator) (j : Fin g₁) :
    gluePoint x₁ x₂ (Fin.castAdd g₂ j) = .inl (x₁.point j) := by
  simp [gluePoint]

@[simp]
theorem gluePoint_natAdd (x₁ : H₁.Generator) (x₂ : H₂.Generator) (j : Fin g₂) :
    gluePoint x₁ x₂ (Fin.natAdd g₁ j) = .inr (x₂.point j) := by
  simp [gluePoint]

variable (H₁ H₂) in
/-- The `β`-circles of the intersection points of a diagram glued from two diagrams, whose
intersection points are those of the two diagrams and whose `β`-circles are those of the first
followed by those of the second. -/
def glueBeta : Point₁ ⊕ Point₂ → Fin (g₁ + g₂) :=
  finSumFinEquiv ∘ Sum.map H₁.beta H₂.beta

@[simp]
theorem glueBeta_inl (p : Point₁) : glueBeta H₁ H₂ (.inl p) = Fin.castAdd g₂ (H₁.beta p) :=
  (rfl)

@[simp]
theorem glueBeta_inr (p : Point₂) : glueBeta H₁ H₂ (.inr p) = Fin.natAdd g₁ (H₂.beta p) :=
  (rfl)

/-- The points of the glued diagram on the `β`-circle `j` of the first diagram are the points of
the first diagram on `j`. -/
theorem glueBeta_eq_castAdd_iff (q : Point₁ ⊕ Point₂) (j : Fin g₁) :
    glueBeta H₁ H₂ q = Fin.castAdd g₂ j ↔ ∃ p, q = .inl p ∧ H₁.beta p = j := by
  rcases q with p | p
  · simp
  · simp only [glueBeta_inr, reduceCtorEq, false_and, exists_false, iff_false, Fin.ext_iff,
      Fin.val_natAdd, Fin.val_castAdd]
    omega

/-- The points of the glued diagram on the `β`-circle `j` of the second diagram are the points of
the second diagram on `j`. -/
theorem glueBeta_eq_natAdd_iff (q : Point₁ ⊕ Point₂) (j : Fin g₂) :
    glueBeta H₁ H₂ q = Fin.natAdd g₁ j ↔ ∃ p, q = .inr p ∧ H₂.beta p = j := by
  rcases q with p | p
  · simp only [glueBeta_inl, reduceCtorEq, false_and, exists_false, iff_false, Fin.ext_iff,
      Fin.val_natAdd, Fin.val_castAdd]
    omega
  · simp

@[simp]
theorem glueBeta_gluePoint (x₁ : H₁.Generator) (x₂ : H₂.Generator) (j : Fin (g₁ + g₂)) :
    glueBeta H₁ H₂ (gluePoint x₁ x₂ j) = j := by
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp

/-- The point on the `β`-circle `j` of the first diagram of a family `q` of intersection points of
the glued diagram with one point on each `β`-circle, an intersection point of the first
diagram. -/
def glueLeftPoint (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂) (hq : ∀ j, glueBeta H₁ H₂ (q j) = j)
    (j : Fin g₁) : Point₁ :=
  (q (Fin.castAdd g₂ j)).getLeft (by
    obtain ⟨p, hp, -⟩ := (glueBeta_eq_castAdd_iff _ j).1 (hq _)
    simp [hp])

/-- The point on the `β`-circle `j` of the second diagram of a family `q` of intersection points
of the glued diagram with one point on each `β`-circle, an intersection point of the second
diagram. -/
def glueRightPoint (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂) (hq : ∀ j, glueBeta H₁ H₂ (q j) = j)
    (j : Fin g₂) : Point₂ :=
  (q (Fin.natAdd g₁ j)).getRight (by
    obtain ⟨p, hp, -⟩ := (glueBeta_eq_natAdd_iff _ j).1 (hq _)
    simp [hp])

@[simp]
theorem inl_glueLeftPoint (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂)
    (hq : ∀ j, glueBeta H₁ H₂ (q j) = j) (j : Fin g₁) :
    .inl (glueLeftPoint q hq j) = q (Fin.castAdd g₂ j) :=
  Sum.inl_getLeft _ _

@[simp]
theorem inr_glueRightPoint (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂)
    (hq : ∀ j, glueBeta H₁ H₂ (q j) = j) (j : Fin g₂) :
    .inr (glueRightPoint q hq j) = q (Fin.natAdd g₁ j) :=
  Sum.inr_getRight _ _

theorem beta_glueLeftPoint (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂)
    (hq : ∀ j, glueBeta H₁ H₂ (q j) = j) (j : Fin g₁) : H₁.beta (glueLeftPoint q hq j) = j := by
  have h := hq (Fin.castAdd g₂ j)
  rw [← inl_glueLeftPoint q hq, glueBeta_inl] at h
  exact Fin.castAdd_injective _ _ h

theorem beta_glueRightPoint (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂)
    (hq : ∀ j, glueBeta H₁ H₂ (q j) = j) (j : Fin g₂) : H₂.beta (glueRightPoint q hq j) = j := by
  have h := hq (Fin.natAdd g₁ j)
  rw [← inr_glueRightPoint q hq, glueBeta_inr] at h
  exact Fin.natAdd_injective _ _ h

/-- A point `p` of the first diagram in a family `q` of intersection points of the glued diagram
with one point on each `β`-circle is the point of `q` on the `β`-circle of `p`. -/
theorem glueLeftPoint_beta (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂)
    (hq : ∀ j, glueBeta H₁ H₂ (q j) = j) {j : Fin (g₁ + g₂)} {p : Point₁} (hp : q j = .inl p) :
    glueLeftPoint q hq (H₁.beta p) = p := by
  have h := hq j
  rw [hp, glueBeta_inl] at h
  apply Sum.inl_injective (β := Point₂)
  rw [inl_glueLeftPoint, h, hp]

/-- A point `p` of the second diagram in a family `q` of intersection points of the glued diagram
with one point on each `β`-circle is the point of `q` on the `β`-circle of `p`. -/
theorem glueRightPoint_beta (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂)
    (hq : ∀ j, glueBeta H₁ H₂ (q j) = j) {j : Fin (g₁ + g₂)} {p : Point₂} (hp : q j = .inr p) :
    glueRightPoint q hq (H₂.beta p) = p := by
  have h := hq j
  rw [hp, glueBeta_inr] at h
  apply Sum.inr_injective (α := Point₁)
  rw [inr_glueRightPoint, h, hp]

/-- The points of the first diagram in a family `q` of intersection points of the glued diagram
lie on distinct `α`-curves when the points of `q` lie on distinct `α`-curves `F` of the glued
diagram, provided `F` reads the `α`-curves of the first diagram through a map `φ`. -/
theorem alpha_comp_glueLeftPoint_injective {Y : Type*} {F : Point₁ ⊕ Point₂ → Y}
    {φ : Arc₁ ⊕ AlphaCircle₁ → Y} (hF : ∀ p, F (.inl p) = φ (H₁.alpha p))
    (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂) (hq : ∀ j, glueBeta H₁ H₂ (q j) = j)
    (h : Function.Injective (F ∘ q)) : Function.Injective (H₁.alpha ∘ glueLeftPoint q hq) := by
  intro i j hij
  refine Fin.castAdd_injective _ _ (h ?_)
  rw [Function.comp_apply, Function.comp_apply, ← inl_glueLeftPoint q hq,
    ← inl_glueLeftPoint q hq, hF, hF]
  exact congrArg φ hij

/-- The points of the second diagram in a family `q` of intersection points of the glued diagram
lie on distinct `α`-curves when the points of `q` lie on distinct `α`-curves `F` of the glued
diagram, provided `F` reads the `α`-curves of the second diagram through a map `φ`. -/
theorem alpha_comp_glueRightPoint_injective {Y : Type*} {F : Point₁ ⊕ Point₂ → Y}
    {φ : Arc₂ ⊕ AlphaCircle₂ → Y} (hF : ∀ p, F (.inr p) = φ (H₂.alpha p))
    (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂) (hq : ∀ j, glueBeta H₁ H₂ (q j) = j)
    (h : Function.Injective (F ∘ q)) : Function.Injective (H₂.alpha ∘ glueRightPoint q hq) := by
  intro i j hij
  refine Fin.natAdd_injective _ _ (h ?_)
  rw [Function.comp_apply, Function.comp_apply, ← inr_glueRightPoint q hq,
    ← inr_glueRightPoint q hq, hF, hF]
  exact congrArg φ hij

/-- The points of the first diagram in a family `q` of intersection points of the glued diagram
meet the `α`-circle `c` of the first diagram when a point of `q` lies on the `α`-curve
`φ (.inr c)` of the glued diagram and no point of the second diagram does, provided the
`α`-curves `F` of the glued diagram read those of the first diagram through an injective map
`φ`. -/
theorem exists_alpha_glueLeftPoint_eq_inr {Y : Type*} {F : Point₁ ⊕ Point₂ → Y}
    {φ : Arc₁ ⊕ AlphaCircle₁ → Y} (hF : ∀ p, F (.inl p) = φ (H₁.alpha p))
    (hφ : Function.Injective φ) (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂)
    (hq : ∀ j, glueBeta H₁ H₂ (q j) = j) {c : AlphaCircle₁}
    (hF₂ : ∀ p, F (.inr p) ≠ φ (.inr c)) (h : ∃ j, F (q j) = φ (.inr c)) :
    ∃ j, H₁.alpha (glueLeftPoint q hq j) = .inr c := by
  obtain ⟨j, hj⟩ := h
  rcases hqj : q j with p | p <;> rw [hqj] at hj
  · exact ⟨H₁.beta p, hφ (by rw [glueLeftPoint_beta q hq hqj, ← hF, hj])⟩
  · exact (hF₂ p hj).elim

/-- The points of the second diagram in a family `q` of intersection points of the glued diagram
meet the `α`-circle `c` of the second diagram when a point of `q` lies on the `α`-curve
`φ (.inr c)` of the glued diagram and no point of the first diagram does, provided the
`α`-curves `F` of the glued diagram read those of the second diagram through an injective map
`φ`. -/
theorem exists_alpha_glueRightPoint_eq_inr {Y : Type*} {F : Point₁ ⊕ Point₂ → Y}
    {φ : Arc₂ ⊕ AlphaCircle₂ → Y} (hF : ∀ p, F (.inr p) = φ (H₂.alpha p))
    (hφ : Function.Injective φ) (q : Fin (g₁ + g₂) → Point₁ ⊕ Point₂)
    (hq : ∀ j, glueBeta H₁ H₂ (q j) = j) {c : AlphaCircle₂}
    (hF₁ : ∀ p, F (.inl p) ≠ φ (.inr c)) (h : ∃ j, F (q j) = φ (.inr c)) :
    ∃ j, H₂.alpha (glueRightPoint q hq j) = .inr c := by
  obtain ⟨j, hj⟩ := h
  rcases hqj : q j with p | p <;> rw [hqj] at hj
  · exact (hF₁ p hj).elim
  · exact ⟨H₂.beta p, hφ (by rw [glueRightPoint_beta q hq hqj, ← hF, hj])⟩

end GluePoint

variable (H₁ : BorderedHeegaardIntersectionSystem g₁ Arc AlphaCircle₁ Point₁)
  (H₂ : BorderedHeegaardIntersectionSystem g₂ Arc AlphaCircle₂ Point₂)
  (e : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc ≃ Fin (g₁ + g₂))

variable [Fintype Point₁] [Fintype Point₂]

/-- The intersection data of the closed Heegaard diagram `H₁ ∪ H₂` obtained by gluing two bordered
diagrams along their boundaries: its intersection points are those of `H₁` and of `H₂`, its
`β`-circles are those of `H₁` followed by those of `H₂`, and its `α`-circles are those of `H₁`,
those of `H₂`, and one circle for each arc, made of the arcs of `H₁` and `H₂` with the same ends.
The `α`-circles are numbered by an equivalence `e`. -/
def glue : HeegaardIntersectionSystem (g₁ + g₂) (Point₁ ⊕ Point₂) where
  pointFintype := inferInstance
  alpha := e ∘ Sum.elim (glueCurveLeft ∘ H₁.alpha) (glueCurveRight ∘ H₂.alpha)
  beta := glueBeta H₁ H₂

@[simp]
theorem glue_alpha_inl (p : Point₁) :
    (glue H₁ H₂ e).alpha (.inl p) = e (glueCurveLeft (H₁.alpha p)) :=
  (rfl)

@[simp]
theorem glue_alpha_inr (p : Point₂) :
    (glue H₁ H₂ e).alpha (.inr p) = e (glueCurveRight (H₂.alpha p)) :=
  (rfl)

@[simp]
theorem glue_beta_apply (q : Point₁ ⊕ Point₂) : (glue H₁ H₂ e).beta q = glueBeta H₁ H₂ q :=
  (rfl)

variable {H₁ H₂}

/-- The points of a generator of the glued diagram, one on each `β`-circle. -/
theorem glueBeta_betaPoint (x : (glue H₁ H₂ e).Generator) (j : Fin (g₁ + g₂)) :
    glueBeta H₁ H₂ ((glue H₁ H₂ e).betaPoint x j) = j :=
  (glue H₁ H₂ e).beta_betaPoint x j

/-- The `α`-curves of the points of a pair of generators, read through the two diagrams. -/
private theorem glue_alpha_comp_gluePoint (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    (glue H₁ H₂ e).alpha ∘ gluePoint x₁ x₂ =
      e ∘ Sum.elim (glueCurveLeft ∘ H₁.alpha ∘ x₁.point) (glueCurveRight ∘ H₂.alpha ∘ x₂.point) ∘
        finSumFinEquiv.symm := by
  ext j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp

/-- The points of a pair of generators lie on distinct `α`-curves of the glued diagram exactly
when the occupancies of the two generators are disjoint: the `α`-circles of the two diagrams stay
apart, and an arc of the glued diagram meets both points only if both generators occupy it. -/
theorem glue_alpha_comp_gluePoint_injective_iff (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    Function.Injective ((glue H₁ H₂ e).alpha ∘ gluePoint x₁ x₂) ↔
      Disjoint (H₁.occupied x₁) (H₂.occupied x₂) := by
  rw [glue_alpha_comp_gluePoint, e.comp_injective, Equiv.injective_comp, Sum.elim_injective,
    disjoint_left]
  refine ⟨?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨-, -, h⟩ a ha₁ ha₂
    obtain ⟨i, hi⟩ := mem_occupied.1 ha₁
    obtain ⟨j, hj⟩ := mem_occupied.1 ha₂
    exact h i j (by simp [hi, hj])
  · exact glueCurveLeft_injective.comp x₁.alpha_comp_point_injective
  · exact glueCurveRight_injective.comp x₂.alpha_comp_point_injective
  · intro i j hij
    rcases hi : H₁.alpha (x₁.point i) with a | c <;>
      rcases hj : H₂.alpha (x₂.point j) with b | d <;>
      simp only [Function.comp_apply, hi, hj, glueCurveLeft_inl, glueCurveLeft_inr,
        glueCurveRight_inl, glueCurveRight_inr, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at hij
    subst hij
    exact h (mem_occupied.2 ⟨i, hi⟩) (mem_occupied.2 ⟨j, hj⟩)

/-- The points of a pair of generators meet every `α`-curve of the glued diagram exactly when
every arc is occupied by one of the two generators: each generator already meets every `α`-circle
of its own diagram. -/
theorem glue_alpha_comp_gluePoint_surjective_iff [Fintype Arc] [DecidableEq Arc]
    (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    Function.Surjective ((glue H₁ H₂ e).alpha ∘ gluePoint x₁ x₂) ↔
      H₁.occupied x₁ ∪ H₂.occupied x₂ = univ := by
  rw [glue_alpha_comp_gluePoint, e.comp_surjective, Equiv.surjective_comp, eq_univ_iff_forall]
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h (.inr a)
    rcases j with j | j
    · rcases hi : H₁.alpha (x₁.point j) with b | c
      · obtain rfl : b = a := by simpa [hi] using hj
        exact mem_union.2 (.inl (mem_occupied.2 ⟨j, hi⟩))
      · simp [hi] at hj
    · rcases hi : H₂.alpha (x₂.point j) with b | c
      · obtain rfl : b = a := by simpa [hi] using hj
        exact mem_union.2 (.inr (mem_occupied.2 ⟨j, hi⟩))
      · simp [hi] at hj
  · rintro ((c | c) | a)
    · obtain ⟨j, hj⟩ := x₁.exists_alpha_point_eq_inr c
      exact ⟨.inl j, by simp [hj]⟩
    · obtain ⟨j, hj⟩ := x₂.exists_alpha_point_eq_inr c
      exact ⟨.inr j, by simp [hj]⟩
    · rcases mem_union.1 (h a) with ha | ha
      · obtain ⟨j, hj⟩ := mem_occupied.1 ha
        exact ⟨.inl j, by simp [hj]⟩
      · obtain ⟨j, hj⟩ := mem_occupied.1 ha
        exact ⟨.inr j, by simp [hj]⟩

/-- The points of a pair of generators lie on distinct `α`-curves of the glued diagram exhausting
all of them exactly when the occupancies of the two generators are complementary. -/
theorem glue_alpha_comp_gluePoint_bijective_iff [Fintype Arc] [DecidableEq Arc]
    (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    Function.Bijective ((glue H₁ H₂ e).alpha ∘ gluePoint x₁ x₂) ↔
      H₁.occupied x₁ = (H₂.occupied x₂)ᶜ := by
  simp [Function.Bijective, glue_alpha_comp_gluePoint_injective_iff,
    glue_alpha_comp_gluePoint_surjective_iff, eq_compl_iff_isCompl, isCompl_iff, codisjoint_iff]

/-! ### The generators of the glued diagram -/

/-- The generator of the first diagram cut out of a generator of the glued diagram: its points on
the `β`-circles of the first diagram. -/
noncomputable def glueLeft (x : (glue H₁ H₂ e).Generator) : H₁.Generator where
  point := glueLeftPoint _ (glueBeta_betaPoint e x)
  beta_point := beta_glueLeftPoint _ (glueBeta_betaPoint e x)
  alpha_comp_point_injective :=
    alpha_comp_glueLeftPoint_injective (φ := e ∘ glueCurveLeft) (glue_alpha_inl H₁ H₂ e) _ _
      ((glue H₁ H₂ e).alpha_comp_betaPoint_bijective x).1
  exists_alpha_point_eq_inr _ :=
    exists_alpha_glueLeftPoint_eq_inr (φ := e ∘ glueCurveLeft) (glue_alpha_inl H₁ H₂ e)
      (e.injective.comp glueCurveLeft_injective) _ _
      (fun p ↦ by rcases hp : H₂.alpha p with b | d <;> simp [hp])
      (((glue H₁ H₂ e).alpha_comp_betaPoint_bijective x).2 _)

/-- The generator of the second diagram cut out of a generator of the glued diagram: its points on
the `β`-circles of the second diagram. -/
noncomputable def glueRight (x : (glue H₁ H₂ e).Generator) : H₂.Generator where
  point := glueRightPoint _ (glueBeta_betaPoint e x)
  beta_point := beta_glueRightPoint _ (glueBeta_betaPoint e x)
  alpha_comp_point_injective :=
    alpha_comp_glueRightPoint_injective (φ := e ∘ glueCurveRight) (glue_alpha_inr H₁ H₂ e) _ _
      ((glue H₁ H₂ e).alpha_comp_betaPoint_bijective x).1
  exists_alpha_point_eq_inr _ :=
    exists_alpha_glueRightPoint_eq_inr (φ := e ∘ glueCurveRight) (glue_alpha_inr H₁ H₂ e)
      (e.injective.comp glueCurveRight_injective) _ _
      (fun p ↦ by rcases hp : H₁.alpha p with b | d <;> simp [hp])
      (((glue H₁ H₂ e).alpha_comp_betaPoint_bijective x).2 _)

@[simp]
theorem glueLeft_point (x : (glue H₁ H₂ e).Generator) :
    (glueLeft e x).point = glueLeftPoint _ (glueBeta_betaPoint e x) :=
  (rfl)

@[simp]
theorem glueRight_point (x : (glue H₁ H₂ e).Generator) :
    (glueRight e x).point = glueRightPoint _ (glueBeta_betaPoint e x) :=
  (rfl)

/-- A generator of the glued diagram consists of the points of the two generators cut out of it. -/
theorem gluePoint_glueLeft_glueRight (x : (glue H₁ H₂ e).Generator) :
    gluePoint (glueLeft e x) (glueRight e x) = (glue H₁ H₂ e).betaPoint x := by
  ext j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp

/-- At an intersection point of the first diagram, the `0`-chain of a generator of the glued
diagram is that of the generator of the first diagram cut out of it. -/
theorem glue_generatorChain_inl (x : (glue H₁ H₂ e).Generator) (p : Point₁) :
    (glue H₁ H₂ e).generatorChain x (.inl p) = H₁.generatorChain (glueLeft e x) p := by
  classical
  rw [HeegaardIntersectionSystem.generatorChain_eq_sum_single_betaPoint,
    ← gluePoint_glueLeft_glueRight, H₁.generatorChain_eq_sum_single, Fin.sum_univ_add]
  simp [Pi.single_apply, -inl_glueLeftPoint, -inr_glueRightPoint]

/-- At an intersection point of the second diagram, the `0`-chain of a generator of the glued
diagram is that of the generator of the second diagram cut out of it. -/
theorem glue_generatorChain_inr (x : (glue H₁ H₂ e).Generator) (p : Point₂) :
    (glue H₁ H₂ e).generatorChain x (.inr p) = H₂.generatorChain (glueRight e x) p := by
  classical
  rw [HeegaardIntersectionSystem.generatorChain_eq_sum_single_betaPoint,
    ← gluePoint_glueLeft_glueRight, H₂.generatorChain_eq_sum_single, Fin.sum_univ_add]
  simp [Pi.single_apply, -inl_glueLeftPoint, -inr_glueRightPoint]

theorem glueLeft_generatorOfBetaPoint (x₁ : H₁.Generator) (x₂ : H₂.Generator)
    (hα : Function.Bijective ((glue H₁ H₂ e).alpha ∘ gluePoint x₁ x₂)) :
    glueLeft e ((glue H₁ H₂ e).generatorOfBetaPoint (gluePoint x₁ x₂)
      (by simp) hα) = x₁ := by
  ext j
  apply Sum.inl_injective (β := Point₂)
  simp

theorem glueRight_generatorOfBetaPoint (x₁ : H₁.Generator) (x₂ : H₂.Generator)
    (hα : Function.Bijective ((glue H₁ H₂ e).alpha ∘ gluePoint x₁ x₂)) :
    glueRight e ((glue H₁ H₂ e).generatorOfBetaPoint (gluePoint x₁ x₂)
      (by simp) hα) = x₂ := by
  ext j
  apply Sum.inr_injective (α := Point₁)
  simp

variable [Fintype Arc] [DecidableEq Arc]

/-- **The generators of a glued diagram.** The generators of the closed diagram `H₁ ∪ H₂` are the
pairs of generators of `H₁` and of `H₂` whose occupancies are complementary: a generator of
`H₁ ∪ H₂` has one point on each `α`-circle made of two arcs, lying on one of the two arcs. -/
noncomputable def glueGeneratorEquiv :
    (glue H₁ H₂ e).Generator ≃
      {x : H₁.Generator × H₂.Generator // H₁.occupied x.1 = (H₂.occupied x.2)ᶜ} where
  toFun x := ⟨(glueLeft e x, glueRight e x),
    (glue_alpha_comp_gluePoint_bijective_iff e _ _).1 (by
      rw [gluePoint_glueLeft_glueRight]
      exact (glue H₁ H₂ e).alpha_comp_betaPoint_bijective x)⟩
  invFun x := (glue H₁ H₂ e).generatorOfBetaPoint (gluePoint x.val.1 x.val.2)
    (by simp) ((glue_alpha_comp_gluePoint_bijective_iff e _ _).2 x.property)
  left_inv x := (glue H₁ H₂ e).betaPoint_injective (by simp [gluePoint_glueLeft_glueRight])
  right_inv x := Subtype.ext (Prod.ext (glueLeft_generatorOfBetaPoint e _ _ _)
    (glueRight_generatorOfBetaPoint e _ _ _))

@[simp]
theorem coe_glueGeneratorEquiv (x : (glue H₁ H₂ e).Generator) :
    (glueGeneratorEquiv e x : H₁.Generator × H₂.Generator) = (glueLeft e x, glueRight e x) :=
  (rfl)

/-- The points of the generator of the glued diagram given by a pair of generators. -/
@[simp]
theorem betaPoint_glueGeneratorEquiv_symm
    (x : {x : H₁.Generator × H₂.Generator // H₁.occupied x.1 = (H₂.occupied x.2)ᶜ}) :
    (glue H₁ H₂ e).betaPoint ((glueGeneratorEquiv e).symm x) = gluePoint x.val.1 x.val.2 :=
  (glue H₁ H₂ e).betaPoint_generatorOfBetaPoint _ _ _

/-- **The generators of a glued diagram are those of the box tensor product.** When every arc has
an end and the coefficients are nontrivial, the generators of `H₁ ∪ H₂` are the pairs of
generators `x₁` of `H₁` and `x₂` of `H₂` with `I_A(x₁) I_D(x₂) ≠ 0`, which index the generators
`x₁ ⊗ x₂` of the box tensor product of the type `A` module of `H₁` with the type `D` structure of
`H₂` over the idempotents. -/
noncomputable def glueGeneratorEquivTypeAIdem (R : Type*) [CommSemiring R] [Nontrivial R]
    {α : Type*} [LinearOrder α] [Fintype α] {M : α → Arc} (hM : Function.Surjective M) :
    (glue H₁ H₂ e).Generator ≃
      {x : H₁.Generator × H₂.Generator // H₁.typeAIdem R M x.1 * H₂.typeDIdem R M x.2 ≠ 0} :=
  (glueGeneratorEquiv e).trans
    (Equiv.subtypeEquivRight fun _ ↦ (typeAIdem_mul_typeDIdem_ne_zero_iff H₁ R M H₂ hM _ _).symm)

@[simp]
theorem coe_glueGeneratorEquivTypeAIdem (R : Type*) [CommSemiring R] [Nontrivial R]
    {α : Type*} [LinearOrder α] [Fintype α] {M : α → Arc} (hM : Function.Surjective M)
    (x : (glue H₁ H₂ e).Generator) :
    (glueGeneratorEquivTypeAIdem e R hM x : H₁.Generator × H₂.Generator) =
      (glueLeft e x, glueRight e x) :=
  (rfl)

/-- The points of the generator of the glued diagram given by a pair of generators `x₁`, `x₂`
with `I_A(x₁) I_D(x₂) ≠ 0`. -/
@[simp]
theorem betaPoint_glueGeneratorEquivTypeAIdem_symm (R : Type*) [CommSemiring R] [Nontrivial R]
    {α : Type*} [LinearOrder α] [Fintype α] {M : α → Arc} (hM : Function.Surjective M)
    (x : {x : H₁.Generator × H₂.Generator // H₁.typeAIdem R M x.1 * H₂.typeDIdem R M x.2 ≠ 0}) :
    (glue H₁ H₂ e).betaPoint ((glueGeneratorEquivTypeAIdem e R hM).symm x) =
      gluePoint x.val.1 x.val.2 :=
  (glue H₁ H₂ e).betaPoint_generatorOfBetaPoint _ _ _

end Glue

end BorderedHeegaardIntersectionSystem

/-! ### Gluing two genus-one diagrams

In the genus-one intersection data `oneArc a`, with two `α`-arcs, no `α`-circle and one
`β`-circle, the `β`-circle meets the arc `a` in one point and the other arc not at all; this is the
intersection pattern of the standard bordered diagrams of a solid torus. Its only generator
occupies `{a}`. Gluing two such diagrams along their boundaries gives a closed diagram of genus
two whose two `α`-circles are made of the matching arcs. If the two `β`-circles meet different
arcs the glued diagram has exactly one generator; if they meet the same arc it has none.
-/

section Examples

open BorderedHeegaardIntersectionSystem

/-- The genus-one intersection data in which the `β`-circle meets the arc `a` once and the other
arc not at all. -/
private abbrev oneArc (a : Fin 2) : BorderedHeegaardIntersectionSystem 1 (Fin 2) Empty Unit :=
  ⟨fun _ ↦ .inl a, fun _ ↦ 0⟩

private theorem occupied_oneArc {a : Fin 2} (x : (oneArc a).Generator) :
    (oneArc a).occupied x = {a} :=
  occupied_eq_singleton rfl x

/-- The numbering of the two `α`-circles of a glued genus-two diagram by the two arcs. -/
private def twoArcs : (Empty ⊕ Empty) ⊕ Fin 2 ≃ Fin (1 + 1) :=
  Equiv.emptySum _ _

/-- The `β`-circles meet different arcs: the glued diagram has exactly one generator. -/
example : Nat.card (glue (oneArc 0) (oneArc 1) twoArcs).Generator = 1 := by
  rw [Nat.card_congr (glueGeneratorEquiv twoArcs), Nat.card_eq_one_iff_exists]
  refine ⟨⟨(default, default), ?_⟩, fun y ↦ ?_⟩
  · rw [occupied_oneArc, occupied_oneArc]
    decide
  · exact Subsingleton.elim _ _

/-- The `β`-circles meet the same arc: the glued diagram has no generator. -/
example : IsEmpty (glue (oneArc 0) (oneArc 0) twoArcs).Generator := by
  rw [(glueGeneratorEquiv twoArcs).isEmpty_congr]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
  rw [occupied_oneArc, occupied_oneArc] at hx
  exact absurd hx (by decide)

end Examples

end TauCeti
