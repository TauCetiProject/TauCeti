/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.EmbeddedIndex
public import TauCeti.LowDimTopology.Bordered.Grading.TypeDCoefficient
public import TauCeti.LowDimTopology.Bordered.PointedMatchedCircle
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Summand

/-!
# The bordered Heegaard diagram of a solid torus

A solid torus is presented by a bordered Heegaard diagram of genus one: a torus with one disc
removed, carrying two `α`-arcs with their ends on the boundary circle and one `β`-circle meeting
one of the arcs in a single point. This file constructs this diagram as incidence data
(`TauCeti.BorderedHeegaardRegionSystem.solidTorus`) and works out its generator, its periodic
domains, its admissibility and the possible coefficients of its type `D` structure, which it
identifies with the coefficient of the algebraic solid-torus structure
`TauCeti.StrandsAlgebra.torusRho₁₂TypeD`, `δ¹ x = ρ₁₂ ⊗ x`.

**The diagram.** Draw the punctured torus as the unit square with opposite sides identified and a
small disc around the corners removed. The `α`-arcs are the bottom side `α₀`, identified with the
top, and the left side `α₁`, identified with the right; the `β`-circle is the vertical line
`x = 1/2`, which crosses `α₀` once and misses `α₁`. Going around the boundary circle from the
basepoint `z` in the lower-left corner, the ends of the arcs are the left end `0` of `α₀`, the top
end `1` of `α₁`, the right end `2` of `α₀` and the bottom end `3` of `α₁`, so the matched pairs
`{0, 2}` and `{1, 3}` form the genus-one pointed matched circle. The intervals of the boundary
circle lie in the lower-left corner (the intervals `0` and `4`, on either side of `z`), the
upper-left (`1`), the upper-right (`2`) and the lower-right (`3`) corners. The `β`-circle cuts the
square into two hexagons: the region `0` on its left, containing `z`, and the region `1` on its
right, which meets the boundary circle along the intervals `2` and `3`. The arc `α₀` runs from
`0` to `2`, the arc `α₁` from `3` to `1`, and `β` runs upwards.

**Generators and domains.** The diagram has a single generator, the intersection point, which
occupies the arc `α₀` (`TauCeti.BorderedHeegaardRegionSystem.occupied_solidTorus`). The boundary
of each region consists of whole curves and a part of the boundary circle, so every domain connects
the generator to itself (`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_solidTorus`), and
the periodic domains are the multiples of the region `1`
(`TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_solidTorus_iff`). The border class of
the region `1` is that of the chord `ρ₂₃` from `1` to `3`, so no nonzero periodic domain is
provincial: the diagram is provincially admissible
(`TauCeti.BorderedHeegaardRegionSystem.provinciallyAdmissible_solidTorus`), as the type `D`
structure requires, but not admissible
(`TauCeti.BorderedHeegaardRegionSystem.not_admissible_solidTorus`).

**The type `D` structure.** Both regions are hexagons with six corners, so the region `1` has
Euler measure `1 - 6/4 = -1/2` and point measure `1/2` at the generator, and with the chord `ρ₂₃` it
has embedded index `1` (`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_solidTorus_single_one`).
Rotated by half a turn, `ρ₂₃` becomes the chord `ρ₁₂` from `0` to `2` of the reversed matched
circle, which starts and ends at the type `D` idempotent of the generator, the pair `{0, 2}` after
reversal (`TauCeti.BorderedHeegaardRegionSystem.typeDChordProduct_solidTorus_single`). Conversely,
a domain with basepoint multiplicity zero is `c` times the region `1`; the chords of a compatible
sequence go upwards and have total length `2 c`, and the product of the rotated chords, cut down
by the idempotent, has a grading whose boundary only the chord `ρ₁₂` has. So the type `D`
coefficients of index one are exactly the multiples of `ρ₁₂`
(`TauCeti.BorderedHeegaardRegionSystem.typeDCoefficients_solidTorus`): whatever the counts of
holomorphic curves, the type `D` structure of the diagram is `δ¹ x = c ρ₁₂ ⊗ x` for some
coefficient `c`. Counting the curves in the class of the region `1`, which gives `c = 1`, is not
part of this file.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.solidTorus`: the bordered Heegaard diagram of the solid
  torus.
* `TauCeti.BorderedHeegaardRegionSystem.solidTorusGenerator`: its generator.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_solidTorus_iff`,
  `TauCeti.BorderedHeegaardRegionSystem.provincialPeriodicDomains_solidTorus`: the periodic and
  the provincial periodic domains.
* `TauCeti.BorderedHeegaardRegionSystem.provinciallyAdmissible_solidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.not_admissible_solidTorus`: admissibility.
* `TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_solidTorus_single_one`: the region `1` with
  the chord `ρ₂₃` has embedded index one.
* `TauCeti.BorderedHeegaardRegionSystem.typeDCoefficients_solidTorus`: the type `D` coefficients
  of index one are the multiples of `ρ₁₂`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4
  (bordered Heegaard diagrams, their domains and admissibility), Definition 6.3 (the type `D`
  structure) and Chapter 11 (solid tori).
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace BorderedHeegaardRegionSystem

open StrandsAlgebra StrandDiagram

/-! ### The diagram -/

/-- The ends of the two `α`-arcs of the solid-torus diagram on its boundary: the arc `0` runs
from the point `0` to the point `2`, the arc `1` from the point `3` to the point `1`. -/
private def solidTorusArcEnd : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![0, 3] ![2, 1]
  invFun := ![.inl 0, .inr 1, .inr 0, .inl 1]
  left_inv := by decide
  right_inv := by decide

/-- **The bordered Heegaard diagram of a solid torus**: the punctured torus with the two `α`-arcs
`0` and `1`, ending at the points `0, 2` and `3, 1` of the genus-one pointed matched circle, and a
`β`-circle crossing the arc `0` in the single intersection point `()`. Its two regions are the
region `0` of the basepoint, beside the boundary intervals `0`, `1` and `4`, and the region `1`,
beside the intervals `2` and `3`. -/
def solidTorus : BorderedHeegaardRegionSystem 1 4 (Fin 2) Empty Unit (Fin 2) where
  alpha _ := .inl 0
  beta _ := 0
  arcEnd := solidTorusArcEnd
  alphaNext := Equiv.swap (.inr 0) (.inl ())
  alphaNext_isCycleOn c := by
    rcases c with a | e
    · fin_cases a
      · convert Equiv.Perm.isCycleOn_swap (a := (.inr 0 : Unit ⊕ Fin 2)) (b := .inl ()) using 1
        ext v
        rcases v with _ | b
        · simp
        · fin_cases b <;> simp
      · convert (Equiv.Perm.isCycleOn_singleton (f := Equiv.swap (.inr 0 : Unit ⊕ Fin 2) (.inl ()))
          (a := .inr 1)).2 (by decide) using 1
        ext v
        rcases v with _ | b
        · simp
        · fin_cases b <;> simp
    · exact e.elim
  betaNext := 1
  betaNext_isCycleOn _ := Equiv.Perm.isCycleOn_of_subsingleton _ _
  alphaLeft := Sum.elim (fun _ ↦ 1) ![0, 1]
  alphaRight := Sum.elim (fun _ ↦ 1) fun _ ↦ 0
  betaLeft _ := 0
  betaRight _ := 1
  borderRegion := ![0, 0, 1, 1, 0]
  crossingCompatible p := by
    obtain ⟨⟩ := p
    exact HeegaardRegionSystem.isCrossingCompatible_iff.2
      (.inl ⟨by decide, by decide, by decide, by decide⟩)
  alphaLeft_inr a := by fin_cases a <;> decide
  alphaRight_inr a := by fin_cases a <;> decide
  alphaLeft_symm_inr a := by fin_cases a <;> decide
  alphaRight_symm_inr a := by fin_cases a <;> decide
  borderRegion_last := rfl
  regionCovered r := by
    fin_cases r
    · exact .inl ⟨.inr 0, .inl rfl⟩
    · exact .inl ⟨.inl (), .inl rfl⟩

/-- The intersection point lies on the arc `0`. -/
@[simp]
theorem solidTorus_alpha (p : Unit) : solidTorus.alpha p = .inl 0 :=
  (rfl)

/-- The arc `0` runs from the point `0` to the point `2`, the arc `1` from the point `3` to the
point `1`. -/
theorem solidTorus_arcEnd : ⇑solidTorus.arcEnd = Sum.elim ![0, 3] ![2, 1] :=
  (rfl)

/-- Along the `α`-curves, the intersection point and the boundary node of the arc `0` follow each
other, and the arc `1` meets no `β`-circle. -/
theorem solidTorus_alphaNext : solidTorus.alphaNext = Equiv.swap (.inr 0) (.inl ()) :=
  (rfl)

/-- The intersection point is its own successor along the `β`-circle. -/
@[simp]
theorem solidTorus_betaNext : solidTorus.betaNext = 1 :=
  (rfl)

/-- The regions to the left of the `α`-segments: the segment of the arc `0` ending at the boundary
and the arc `1` have the region `1` on their left. -/
theorem solidTorus_alphaLeft : solidTorus.alphaLeft = Sum.elim (fun _ ↦ 1) ![0, 1] :=
  (rfl)

/-- The regions to the right of the `α`-segments: only the segment of the arc `0` ending at the
boundary has the region `1` on its right. -/
theorem solidTorus_alphaRight : solidTorus.alphaRight = Sum.elim (fun _ ↦ 1) fun _ ↦ 0 :=
  (rfl)

/-- The `β`-circle has the region `0` on its left. -/
@[simp]
theorem solidTorus_betaLeft (p : Unit) : solidTorus.betaLeft p = 0 :=
  (rfl)

/-- The `β`-circle has the region `1` on its right. -/
@[simp]
theorem solidTorus_betaRight (p : Unit) : solidTorus.betaRight p = 1 :=
  (rfl)

/-- The boundary intervals of the solid-torus diagram lie in the region `0` of the basepoint,
except the intervals `2` and `3`, which lie in the region `1`. -/
theorem solidTorus_borderRegion : solidTorus.borderRegion = ![0, 0, 1, 1, 0] :=
  (rfl)

/-- The basepoint lies in the region `0`. -/
@[simp]
theorem solidTorus_borderRegion_zero : solidTorus.borderRegion 0 = 0 :=
  (rfl)

/-- The points `0` and `2` are the ends of the arc `0`, the points `1` and `3` those of the
arc `1`. -/
theorem solidTorus_matching : solidTorus.matching = ![0, 1, 0, 1] := by
  funext i
  rw [matching_eq_iff, solidTorus_arcEnd]
  fin_cases i <;> decide

/-- **The border class of a domain** of the solid-torus diagram is its multiplicity at the region
`1` minus that at the region `0` times the class `[3] - [1]` of the chord `ρ₂₃`. -/
theorem borderClass_solidTorus (D : Fin 2 → ℤ) :
    solidTorus.borderClass D = (D 1 - D 0) • (Pi.single 3 1 - Pi.single 1 1) := by
  ext i
  fin_cases i <;> simp [solidTorus_borderRegion]

/-! ### The generator -/

/-- The generator of the solid-torus diagram: its intersection point. -/
def solidTorusGenerator : solidTorus.Generator where
  point _ := ()
  beta_point _ := Subsingleton.elim _ _
  alpha_comp_point_injective := Function.injective_of_subsingleton _
  exists_alpha_point_eq_inr c := c.elim

/-- The solid-torus diagram has exactly one generator. -/
instance : Unique solidTorus.Generator where
  default := solidTorusGenerator
  uniq _ := BorderedHeegaardIntersectionSystem.Generator.ext (Subsingleton.elim _ _)

/-- The generator occupies the arc `0`, through which the `β`-circle passes. -/
theorem occupied_solidTorus (x : solidTorus.Generator) : solidTorus.occupied x = {0} := by
  ext a
  simp [eq_comm]

/-! ### Domains -/

/-- **Every domain of the solid-torus diagram connects the generator to itself**: both regions
are bounded by whole curves and a part of the boundary circle. -/
theorem isDomainBetween_solidTorus (x y : solidTorus.Generator) (D : Fin 2 → ℤ) :
    solidTorus.IsDomainBetween x y D := by
  obtain rfl := Subsingleton.elim x y
  refine isDomainBetween_iff.2 ⟨fun q ↦ ?_, ?_⟩
  · simp [solidTorus_alphaNext, solidTorus_alphaLeft, solidTorus_alphaRight]
  · ext q
    simp

/-- **The periodic domains of the solid-torus diagram** are the multiples of the region `1`: the
domains with multiplicity zero at the region of the basepoint. -/
theorem mem_periodicDomains_solidTorus_iff {P : Fin 2 → ℤ} :
    P ∈ solidTorus.periodicDomains ↔ P 0 = 0 := by
  rw [mem_periodicDomains_iff, solidTorus_borderRegion_zero, and_iff_left_iff_imp]
  refine fun _ ↦ ⟨funext fun v ↦ ?_, funext fun q ↦ by simp⟩
  rcases v with _ | a
  · simp [solidTorus_alphaNext, solidTorus_alphaLeft, solidTorus_alphaRight]
  · fin_cases a <;>
      simp [solidTorus_alphaNext, solidTorus_alphaLeft, solidTorus_alphaRight, Equiv.swap_apply_def]

/-- **The solid-torus diagram has no nonzero provincial periodic domain**: the region `1` meets the
boundary circle. -/
theorem provincialPeriodicDomains_solidTorus : solidTorus.provincialPeriodicDomains = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun P hP ↦ ?_
  rw [mem_provincialPeriodicDomains_iff, mem_periodicDomains_solidTorus_iff,
    borderClass_solidTorus] at hP
  have h3 : P 1 = 0 := by simpa [hP.1] using congrFun hP.2 3
  ext r
  fin_cases r
  · exact hP.1
  · exact h3

/-- The solid-torus diagram is provincially admissible. -/
theorem provinciallyAdmissible_solidTorus : solidTorus.ProvinciallyAdmissible := by
  rw [provinciallyAdmissible_iff, provincialPeriodicDomains_solidTorus]
  exact fun P hP _ ↦ hP

/-- **The solid-torus diagram is not admissible**: the region `1` is a nonzero periodic domain
with no negative coefficient. -/
theorem not_admissible_solidTorus : ¬solidTorus.Admissible := by
  rw [admissible_iff]
  intro h
  have := congrFun (h (Pi.single 1 1) (mem_periodicDomains_solidTorus_iff.2 (by simp))
    (Pi.single_nonneg.2 zero_le_one)) 1
  simp at this

/-! ### The embedded index of the right hexagon -/

/-- **The region `1` with the chord `ρ₂₃` has embedded index one**, both regions being discs:
its Euler measure is `1 - 6/4`, its point measure at the generator is `1/2`, and the chord
contributes `1 - 1/2`. -/
theorem embeddedIndex_solidTorus_single_one (x y : solidTorus.Generator) :
    solidTorus.embeddedIndex (fun _ ↦ 1) x y (Pi.single 1 1)
      [single 1 3 (by decide : (1 : Fin 4) < 3).le] = 1 := by
  have hcorner : solidTorus.cornerCount 1 = 6 := by
    rw [cornerCount_eq_card, card_filter, card_filter, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [Fintype.univ_unit, sum_singleton, Fin.sum_univ_four, Fin.sum_univ_two,
      cornerRegion_eq, borderCornerRegion_zero, borderCornerRegion_one, solidTorus_alphaNext,
      solidTorus_alphaLeft, solidTorus_alphaRight, solidTorus_borderRegion]
    decide
  have hpoint (z : solidTorus.Generator) :
      solidTorus.generatorPointMeasure z (Pi.single 1 1) = 1 / 2 := by
    simp [solidTorus_alphaNext, solidTorus_alphaLeft, solidTorus_alphaRight, Pi.single_apply]
    norm_num
  rw [embeddedIndex_def, hpoint, hpoint, eulerMeasure_apply, Fin.sum_univ_two, hcorner]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.length_singleton]
  rw [grading_single (by decide : (1 : Fin 4) < 3)]
  simp
  norm_num

/-! ### The type `D` coefficients -/

section TypeD

variable (R : Type*) [CommSemiring R]

/-- The product of chord elements in a type `D` coefficient of the solid-torus diagram lies in the
summand with one strand of the algebra of the reversed matched circle. -/
private theorem typeDChordProduct_solidTorus_mem_matchedSummand (x y : solidTorus.Generator)
    (ρ : List (StrandDiagram (Fin 4))) :
    solidTorus.typeDChordProduct R x y ρ ∈ matchedSummand R (solidTorus.matching ∘ Fin.rev) 1 := by
  set M := solidTorus.matching ∘ Fin.rev
  have hI (z : solidTorus.Generator) :
      matchedIdem R M (solidTorus.occupied z)ᶜ ∈ matchedSummand R M 1 := by
    have h : (solidTorus.occupied z)ᶜ = {1} := by
      rw [occupied_solidTorus]
      decide
    simpa [h] using matchedIdem_mem_matchedSummand (R := R) M (solidTorus.occupied z)ᶜ
  -- Multiplying an element of the matched subalgebra by the chord elements keeps it there.
  have hprod : ∀ (l : List (StrandDiagram (Fin 4))) (a : StrandsAlgebra R (Fin 4)),
      a ∈ matchedSubalgebra R M → a * (l.map fun φ ↦
        chordElement R M (φ.reverse.map Fin.revOrderIso)).prod ∈ matchedSubalgebra R M := by
    intro l
    induction l with
    | nil => simp
    | cons φ l ih =>
      intro a ha
      rw [List.map_cons, List.prod_cons, ← mul_assoc]
      exact ih _ (mul_mem ha
        (matchedAlgebra_le_matchedSubalgebra (chordElement_mem_matchedAlgebra _)))
  rw [typeDChordProduct_def]
  have hx := mem_matchedSummand.1 (hI x)
  exact mem_matchedSummand.2 ⟨mul_mem (hprod ρ _ hx.1) (mem_matchedSummand.1 (hI y)).1,
    mul_mem_strandSummand_left (mul_mem_strandSummand_left hx.2 _) _⟩

/-- The unrefined grading of a product of chord elements cut down by matched idempotents: the
product of the gradings of the rotated chords. -/
private theorem typeDChordProduct_solidTorus_mem_gradedPart (x y : solidTorus.Generator)
    (ρ : List (StrandDiagram (Fin 4))) :
    solidTorus.typeDChordProduct R x y ρ ∈
      gradedPart R (ρ.map fun φ : StrandDiagram (Fin 4) ↦
        (φ.reverse.map Fin.revOrderIso).grading).prod := by
  have hI (s : Finset (Fin 2)) :=
    matchedIdem_mem_gradedPart (R := R) (M := solidTorus.matching ∘ Fin.rev) s
  rw [typeDChordProduct_def]
  simpa only [one_mul, mul_one] using mul_mem_gradedPart (mul_mem_gradedPart
    (hI (solidTorus.occupied x)ᶜ) (list_prod_map_mem_gradedPart ρ fun φ _ ↦
      chordElement_mem_gradedPart (R := R) (M := solidTorus.matching ∘ Fin.rev)
        (φ.reverse.map Fin.revOrderIso))) (hI (solidTorus.occupied y)ᶜ)

/-- The boundary of the product of the gradings of the rotated chords is the reversal of minus the
sum of the boundaries of the chords. -/
private theorem boundary_prod_grading_reverse_map (ρ : List (StrandDiagram (Fin 4)))
    (i : Fin 4) :
    (ρ.map fun φ : StrandDiagram (Fin 4) ↦
        (φ.reverse.map Fin.revOrderIso).grading).prod.boundary i =
      -(ρ.map StrandDiagram.boundary).sum (Fin.rev i) := by
  induction ρ with
  | nil => simp
  | cons φ ρ ih =>
    simp only [List.map_cons, List.prod_cons, StrandGradingGroup.mul_boundary, Pi.add_apply, ih,
      List.sum_cons, grading_boundary, boundary_map, Fin.revOrderIso_symm_apply, boundary_reverse,
      OrderDual.ofDual_toDual]
    ring

/-- A chord sequence of nonhorizontal diagrams has positive total length. -/
private theorem sum_length_pos {ρ : List (StrandDiagram (Fin 4))}
    (hρ : ∀ φ ∈ ρ, φ.grading.maslov = -1 / 2) (hne : ρ ≠ []) :
    0 < (ρ.map StrandDiagram.length).sum := by
  refine List.sum_pos _ (fun ℓ hℓ ↦ ?_) (by simpa using hne)
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hℓ
  refine length_pos fun h ↦ ?_
  have := hρ φ hφ
  rw [h, grading_idOn, StrandGradingGroup.one_maslov] at this
  norm_num at this

/-- The total length of a chord sequence is the length functional applied to the sum of the
boundaries of its chords. -/
private theorem sum_length_eq (ρ : List (StrandDiagram (Fin 4))) :
    (ρ.map StrandDiagram.length).sum =
      ∑ i, (#{j | j < i} : ℤ) * (ρ.map StrandDiagram.boundary).sum i := by
  induction ρ with
  | nil => simp
  | cons φ ρ ih =>
    simp only [List.map_cons, List.sum_cons, ih, length_def, Pi.add_apply, mul_add,
      sum_add_distrib]

/-- **Every possible type `D` coefficient of index one of the solid-torus diagram is a multiple
of the chord from `0` to `2`.** A domain with basepoint multiplicity zero is `c` times the region
`1`, with border class `c ([3] - [1])`. The chords go upwards, so their total length `2 c` is
positive unless there are none, in which case `c = 0` and the index is zero. For `c > 0` the
product of the rotated chords cut down by the idempotent lies in the summand with one strand, with
a grading of boundary `c ([2] - [0])`: no idempotent has it, and only the chord from `0` to `2` can.
-/
private theorem typeDChordProduct_solidTorus_mem_span {x y : solidTorus.Generator} {B : Fin 2 → ℤ}
    {ρ : List (StrandDiagram (Fin 4))} (hB0 : B (solidTorus.borderRegion 0) = 0)
    (hρ : solidTorus.borderClass B = (ρ.map StrandDiagram.boundary).sum)
    (hρ₁ : ∀ φ ∈ ρ, φ.grading.maslov = -1 / 2)
    (hk : solidTorus.embeddedIndex (fun _ ↦ 1) x y B ρ = 1) :
    solidTorus.typeDChordProduct R x y ρ ∈
      R ∙ of (single 0 2 (by decide : (0 : Fin 4) < 2).le) := by
  rw [solidTorus_borderRegion_zero] at hB0
  rw [borderClass_solidTorus, hB0, sub_zero] at hρ
  -- The total length of the chords is `2 B(1)`.
  have hlen : (ρ.map StrandDiagram.length).sum = 2 * B 1 := by
    have h0 : #{j : Fin 4 | j = 0} = 1 := by decide
    have h3 : #{j : Fin 4 | j < 3} = 3 := by decide
    rw [sum_length_eq, ← hρ]
    simp [Fin.sum_univ_four, h0, h3]
    ring
  rcases eq_or_ne ρ [] with rfl | hne
  · -- With no chords the domain is zero and has index zero.
    have hB : B = 0 := by
      ext r
      fin_cases r
      · simpa using hB0
      · simpa using hlen
    rw [hB, embeddedIndex_nil, map_zero, map_zero, map_zero] at hk
    norm_num at hk
  have hpos : 0 < B 1 := by
    have := sum_length_pos hρ₁ hne
    omega
  -- The product of the rotated chords has a grading with boundary `B(1) ([2] - [0])`.
  set g := (ρ.map fun φ : StrandDiagram (Fin 4) ↦ (φ.reverse.map Fin.revOrderIso).grading).prod
  have hg (i : Fin 4) :
      g.boundary i = B 1 * ((Pi.single 2 1 - Pi.single 0 1 : Fin 4 → ℤ) i) := by
    rw [boundary_prod_grading_reverse_map, ← hρ]
    fin_cases i <;> simp
  have hg1 : g ≠ 1 := fun h ↦ by
    have := hg 2
    rw [h, StrandGradingGroup.one_boundary] at this
    simp at this
    omega
  have hchord (u v : Fin 4) (huv : u < v) (h : (single u v huv.le).grading = g) :
      u = 0 ∧ v = 2 := by
    have hu := hg u
    have hv := hg v
    rw [← h, grading_single huv, StrandGradingGroup.mk_boundary] at hu hv
    fin_cases u <;> fin_cases v <;> simp at hu hv huv ⊢
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (mem_span_singleton_oneStrandChord_of_mem_matchedSummandGradedPart
      (x := ⟨_, typeDChordProduct_solidTorus_mem_matchedSummand R x y ρ⟩)
      (mem_matchedSummandGradedPart.2 (typeDChordProduct_solidTorus_mem_gradedPart R x y ρ)) hg1
      (by decide : (0 : Fin 4) < 2) hchord)
  refine Submodule.mem_span_singleton.2 ⟨r, ?_⟩
  simpa using congrArg Subtype.val hr

/-- **The coefficient of the region `1` with the chord `ρ₂₃`.** Rotated by half a turn, the chord
`ρ₂₃` from `1` to `3` becomes the chord from `0` to `2` of the reversed matched circle, which
starts and ends at the pair `{0, 2}` of the type `D` idempotent of the generator, so cutting it
down by the idempotent leaves it unchanged. -/
theorem typeDChordProduct_solidTorus_single (x y : solidTorus.Generator) :
    solidTorus.typeDChordProduct R x y [single 1 3 (by decide : (1 : Fin 4) < 3).le] =
      of (single 0 2 (by decide : (0 : Fin 4) < 2).le) := by
  have hrev : (single 1 3 (by decide : (1 : Fin 4) < 3).le).reverse.map Fin.revOrderIso =
      single 0 2 (by decide : (0 : Fin 4) < 2).le := by
    refine StrandDiagram.ext fun i ↦ Option.ext fun j ↦ ?_
    simp only [← Option.mem_def, StrandDiagram.mem_map, mem_reverse, mem_single,
      Fin.revOrderIso_symm_apply, OrderDual.ofDual_toDual]
    fin_cases i <;> fin_cases j <;> decide
  have hocc (z : solidTorus.Generator) : (solidTorus.occupied z)ᶜ = {1} := by
    rw [occupied_solidTorus]
    decide
  have hM0 : (solidTorus.matching ∘ Fin.rev) 0 = 1 := by simp [solidTorus_matching]
  have hM2 : (solidTorus.matching ∘ Fin.rev) 2 = 1 := by simp [solidTorus_matching]
  have hgen := isMatchedGenerator_single_empty (solidTorus.matching ∘ Fin.rev)
    (by decide : (0 : Fin 4) < 2)
  rw [typeDChordProduct_def, hocc, hocc, List.map_singleton, List.prod_singleton, hrev,
    matchedIdem_mul_chordElement hgen, source_single, target_single, image_singleton,
    image_singleton, hM0, hM2, Finset.sdiff_self,
    ite_eq_left ⟨subset_refl _, disjoint_empty_right _⟩, horizontalCompletion_mul_matchedIdem hgen,
    target_single, image_singleton, hM2, union_empty, ite_eq_left rfl, horizontalCompletion_empty]

/-- **The type `D` coefficients of index one of the solid-torus diagram** are the multiples of
the chord `ρ₁₂` from `0` to `2` of the torus algebra, the coefficient of
`TauCeti.StrandsAlgebra.torusRho₁₂TypeD`, for the Euler characteristic `1` of both regions, which
are discs. So whatever the counts of holomorphic curves, the type `D` structure of the diagram is
`δ¹ x = c ρ₁₂ ⊗ x` for a coefficient `c`. -/
theorem typeDCoefficients_solidTorus (x y : solidTorus.Generator) :
    solidTorus.typeDCoefficients R (fun _ ↦ 1) 1 x y =
      R ∙ (oneStrandChord R PointedMatchedCircle.genusOne.pair
        (by decide : (0 : Fin 4) < 2) : StrandsAlgebra R (Fin 4)) := by
  rw [coe_oneStrandChord]
  refine le_antisymm ((typeDCoefficients_le_iff).2 fun B ρ _ hB0 hρ hρ₁ hk ↦
    typeDChordProduct_solidTorus_mem_span R hB0 hρ hρ₁ (by exact_mod_cast hk)) ?_
  rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    ← typeDChordProduct_solidTorus_single R x y]
  have hρ : solidTorus.borderClass (Pi.single 1 1) =
      ([single 1 3 (by decide : (1 : Fin 4) < 3).le].map StrandDiagram.boundary).sum := by
    rw [borderClass_solidTorus, List.map_singleton, List.sum_singleton, ← grading_boundary,
      grading_single (by decide : (1 : Fin 4) < 3), StrandGradingGroup.mk_boundary]
    simp
  refine typeDChordProduct_mem_typeDCoefficients (isDomainBetween_solidTorus x y _) (by simp) hρ
    ?_ (by exact_mod_cast embeddedIndex_solidTorus_single_one x y)
  simp only [List.mem_singleton, forall_eq]
  rw [grading_single (by decide : (1 : Fin 4) < 3)]
  simp

end TypeD

end BorderedHeegaardRegionSystem

end TauCeti
