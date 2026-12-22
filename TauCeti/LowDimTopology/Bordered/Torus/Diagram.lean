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
# Bordered Heegaard diagrams of a solid torus

A solid torus is presented by a bordered Heegaard diagram of genus one: a torus with one disc
removed, carrying two `α`-arcs with their ends on the boundary circle and one `β`-circle meeting
one of the arcs in a single point. This file constructs this diagram as incidence data
(`TauCeti.BorderedHeegaardRegionSystem.solidTorus`) and works out its generator, its periodic
domains, its admissibility and the possible coefficients of its type `D` structure, which it
identifies with the coefficient of the algebraic solid-torus structure
`TauCeti.StrandsAlgebra.torusRho₁₂TypeD`, `δ¹ x = ρ₁₂ ⊗ x`. It also determines the classes of
index one of its type `A` module, whose chord sequences are those of the operations of the
algebraic solid-torus module `TauCeti.StrandsAlgebra.torusRho₃Rho₂TypeA`.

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

**Generators and domains.** Like every genus-one diagram with a single intersection point and no
`α`-circle, the diagram has a single generator, the intersection point, which occupies the arc `α₀`
(`TauCeti.BorderedHeegaardRegionSystem.occupied_solidTorus`). The boundary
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

**The type `A` module.** The operations of the type `A` module count curves from the generator in
classes `(B, ρ)` where `ρ` is a strongly boundary monotone sequence of sets of Reeb chords from the
arc `0` occupied by the generator. Only one arc is occupied, so each set is a single chord
(`TauCeti.StrandsAlgebra.IsStronglyBoundaryMonotone.exists_eq_single_of_mem`), and no chord starts
at the point `0`, since the border class of `B` vanishes there. From the arc `0` the only remaining
chord is `ρ₃`, from `2` to `3`, which moves to the arc `1`; from the arc `1` the chords are `ρ₂₃`,
which stays on the arc `1`, and `ρ₂`, from `1` to `2`, which returns to the arc `0`. Since `ρ` must
return to the arc `0`, it is a concatenation of blocks `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)`
(`TauCeti.BorderedHeegaardRegionSystem.solidTorusTypeAChords`), and `B` is the corresponding
multiple of the region `1`. The block with `n` copies of `ρ₂₃` has embedded index one with `n + 1`
times the region `1`
(`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_solidTorusTypeAChords`), and the index is
additive under juxtaposition, so the index of `(B, ρ)` is the number of blocks
(`TauCeti.BorderedHeegaardRegionSystem.exists_eq_flatten_map_solidTorusTypeAChords`). Hence the
classes of index one are exactly the single blocks
(`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_solidTorus_eq_one_iff`): whatever the counts
of holomorphic curves, the operations `m_{k+1}(x, a(ρ₁), …, a(ρₖ))` of the type `A` module with
`k ≥ 1` sets of Reeb chords can only be nonzero on the sequences `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)`, those of
the operations `m_{n+3}(x, ρ₃, ρ₂₃, …, ρ₂₃, ρ₂) = x` of `TauCeti.StrandsAlgebra.torusRho₃Rho₂TypeA`.
Counting the curves in these classes is not part of this file.

**The dual and the mirror solid tori.** Exchanging the roles of the two arcs, and running each of
them the other way, gives the arcs of a second diagram on the same punctured square, whose arcs
continue those of `solidTorus` across the boundary circle. With the same vertical `β`-circle, now
crossing the arc `1`, this is the dual solid torus
`TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus`, whose generator occupies the arc `1`; with a
horizontal `β`-circle crossing the arc `0`, it is the mirror image of the solid torus,
`TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorus`, whose generator occupies the arc `0`. In
both, the periodic domains are again the multiples of the region `1`
(`TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_dualSolidTorus_iff`,
`TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_mirrorSolidTorus_iff`), and the region
`1` meets the boundary, so each diagram is provincially admissible but not admissible. Glued to
`solidTorus`, they give closed diagrams of the three-sphere and of `S¹ × S²`, in
`TauCeti.LowDimTopology.Bordered.Torus.Glue`.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.solidTorus`: the bordered Heegaard diagram of the solid
  torus.
* `TauCeti.BorderedHeegaardRegionSystem.solidTorusTypeAChords`: the chord sequences
  `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)`.
* `TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorus`: the bordered Heegaard diagrams of the
  dual and of the mirror solid torus, with the arcs running on from those of `solidTorus`.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_solidTorus_iff`,
  `TauCeti.BorderedHeegaardRegionSystem.provincialPeriodicDomains_solidTorus`: the periodic and
  the provincial periodic domains.
* `TauCeti.BorderedHeegaardRegionSystem.provinciallyAdmissible_solidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.not_admissible_solidTorus`: admissibility.
* `TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_dualSolidTorus_iff`,
  `TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_mirrorSolidTorus_iff`,
  `TauCeti.BorderedHeegaardRegionSystem.provinciallyAdmissible_dualSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.provinciallyAdmissible_mirrorSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.not_admissible_dualSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.not_admissible_mirrorSolidTorus`: the same for the dual
  and the mirror solid tori.
* `TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_solidTorus_single_one`: the region `1` with
  the chord `ρ₂₃` has embedded index one.
* `TauCeti.BorderedHeegaardRegionSystem.typeDCoefficients_solidTorus`: the type `D` coefficients
  of index one are the multiples of `ρ₁₂`.
* `TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_solidTorusTypeAChords`: the classes of the
  sequences `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)` have embedded index one.
* `TauCeti.BorderedHeegaardRegionSystem.exists_eq_flatten_map_solidTorusTypeAChords`: every class
  of the type `A` module is a concatenation of such blocks, of index the number of blocks.
* `TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_solidTorus_eq_one_iff`: the classes of the
  type `A` module of index one are the single blocks.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4
  (bordered Heegaard diagrams, their domains and admissibility), Definition 6.3 (the type `D`
  structure), Definition 7.3 (the type `A` module) and Chapter 11 (solid tori).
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

/-- In a diagram with two `α`-arcs and a single intersection point, on the arc `a`, exchanging the
intersection point with the boundary node of the arc `a` runs once around each arc: around the
point and the node of the arc `a`, and around the node of the other arc alone. -/
private theorem isCycleOn_swap_inr_inl (a : Fin 2) (c : Fin 2 ⊕ Empty) :
    (Equiv.swap (.inr a : Unit ⊕ Fin 2) (.inl ())).IsCycleOn
      {v | Sum.elim (fun _ : Unit ↦ (.inl a : Fin 2 ⊕ Empty)) Sum.inl v = c} := by
  rcases c with b | e
  · by_cases hb : b = a
    · rw [hb]
      convert Equiv.Perm.isCycleOn_swap (a := (.inr a : Unit ⊕ Fin 2)) (b := .inl ()) using 1
      ext v
      rcases v with _ | v <;> simp [eq_comm]
    · convert (Equiv.Perm.isCycleOn_singleton (f := Equiv.swap (.inr a : Unit ⊕ Fin 2) (.inl ()))
          (a := .inr b)).2 (Equiv.swap_apply_of_ne_of_ne (by simpa using hb) (by simp)) using 1
      ext v
      rcases v with _ | v <;> simp [Ne.symm hb, eq_comm]
  · exact e.elim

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
  alphaNext_isCycleOn := isCycleOn_swap_inr_inl 0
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

/-- The point `0` is an end of the arc `0`. -/
@[simp]
theorem solidTorus_matching_zero : solidTorus.matching 0 = 0 := by
  simp [solidTorus_matching]

/-- The point `1` is an end of the arc `1`. -/
@[simp]
theorem solidTorus_matching_one : solidTorus.matching 1 = 1 := by
  simp [solidTorus_matching]

/-- The point `2` is an end of the arc `0`. -/
@[simp]
theorem solidTorus_matching_two : solidTorus.matching 2 = 0 := by
  simp [solidTorus_matching]

/-- The point `3` is an end of the arc `1`. -/
@[simp]
theorem solidTorus_matching_three : solidTorus.matching 3 = 1 := by
  simp [solidTorus_matching]

/-- **The border class of a domain** of the solid-torus diagram is its multiplicity at the region
`1` minus that at the region `0` times the class `[3] - [1]` of the chord `ρ₂₃`. -/
theorem borderClass_solidTorus (D : Fin 2 → ℤ) :
    solidTorus.borderClass D = (D 1 - D 0) • (Pi.single 3 1 - Pi.single 1 1) := by
  ext i
  fin_cases i <;> simp [solidTorus_borderRegion]

/-! ### The generator -/

/-- The generator occupies the arc `0`, through which the `β`-circle passes. -/
@[simp]
theorem occupied_solidTorus (x : solidTorus.Generator) : solidTorus.occupied x = {0} :=
  BorderedHeegaardIntersectionSystem.occupied_eq_singleton_of_alpha_eq rfl

/-- The generator leaves the arc `1` unoccupied. -/
theorem compl_occupied_solidTorus (x : solidTorus.Generator) : (solidTorus.occupied x)ᶜ = {1} := by
  rw [occupied_solidTorus]
  decide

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
@[simp]
theorem provincialPeriodicDomains_solidTorus : solidTorus.provincialPeriodicDomains = ⊥ :=
  provincialPeriodicDomains_eq_bot_of_surjective fun r ↦ by
    fin_cases r
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]

/-- The solid-torus diagram is provincially admissible. -/
theorem provinciallyAdmissible_solidTorus : solidTorus.ProvinciallyAdmissible :=
  provinciallyAdmissible_of_provincialPeriodicDomains_eq_bot provincialPeriodicDomains_solidTorus

/-- **The solid-torus diagram is not admissible**: the region `1` is a nonzero periodic domain
with no negative coefficient. -/
theorem not_admissible_solidTorus : ¬solidTorus.Admissible :=
  not_admissible_of_mem_periodicDomains (P := Pi.single 1 1)
    (mem_periodicDomains_solidTorus_iff.2 (by simp)) (Pi.single_nonneg.2 zero_le_one)
    (Pi.single_ne_zero_iff.2 one_ne_zero)

/-! ### The embedded index of the right hexagon -/

/-- **The Euler measure of the region `1`** is `1 - 6/4 = -1/2`: the region is a disc with six
corners. -/
theorem eulerMeasure_solidTorus_single_one :
    solidTorus.eulerMeasure (fun _ ↦ 1) (Pi.single 1 1) = -1 / 2 := by
  have hcorner : solidTorus.cornerCount 1 = 6 := by
    rw [cornerCount_eq_sum_sum_add_sum]
    simp only [Fintype.univ_unit, sum_singleton, Fin.sum_univ_four, cornerRegion_eq,
      solidTorus_alphaNext, solidTorus_alphaLeft, solidTorus_alphaRight, solidTorus_borderRegion]
    decide
  rw [eulerMeasure_single, hcorner]
  norm_num

/-- **The point measure of the region `1`** at the generator is `1/2`: the region `1` fills two
of the four quadrants at the generator, which is two corners of the hexagon. -/
theorem generatorPointMeasure_solidTorus_single_one (z : solidTorus.Generator) :
    solidTorus.generatorPointMeasure z (Pi.single 1 1) = 1 / 2 := by
  norm_num [solidTorus_alphaNext, solidTorus_alphaLeft, solidTorus_alphaRight, Pi.single_apply]

/-- **The region `1` with the chord `ρ₂₃` has embedded index one**, both regions being discs:
its Euler measure is `1 - 6/4`, its point measure at the generator is `1/2`, and the chord
contributes `1 - 1/2`. -/
theorem embeddedIndex_solidTorus_single_one (x y : solidTorus.Generator) :
    solidTorus.embeddedIndex (fun _ ↦ 1) x y (Pi.single 1 1)
      [single 1 3 (by decide : (1 : Fin 4) < 3).le] = 1 := by
  rw [embeddedIndex_def, generatorPointMeasure_solidTorus_single_one,
    generatorPointMeasure_solidTorus_single_one, eulerMeasure_solidTorus_single_one]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.length_singleton]
  rw [grading_single (by decide : (1 : Fin 4) < 3)]
  norm_num

/-! ### The type `D` coefficients -/

section TypeD

variable (R : Type*) [CommSemiring R]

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
    rw [sum_map_length, ← hρ]
    simp [Fin.sum_univ_four, h0, h3, neg_add_eq_sub, sub_eq_iff_eq_add, ← add_one_mul]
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
    have := sum_map_length_pos (fun φ hφ h ↦ absurd (hρ₁ φ hφ) (by
      rw [h, grading_idOn, StrandGradingGroup.one_maslov]
      norm_num)) hne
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
    exact hpos.ne (by simpa using this)
  have hchord (u v : Fin 4) (huv : u < v) (h : (single u v huv.le).grading = g) :
      u = 0 ∧ v = 2 := by
    have hu := hg u
    have hv := hg v
    rw [← h, grading_single huv, StrandGradingGroup.mk_boundary] at hu hv
    fin_cases u <;> fin_cases v <;> simp at hu hv huv ⊢
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (mem_span_singleton_oneStrandChord_of_mem_matchedSummandGradedPart
      (x := ⟨_, solidTorus.typeDChordProduct_mem_matchedSummand R (k := 1) (by simp) (by simp)
        x y ρ⟩)
      (mem_matchedSummandGradedPart.2
        (solidTorus.typeDChordProduct_mem_gradedPart_prod_grading R x y ρ))
      hg1 (by decide : (0 : Fin 4) < 2) hchord)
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
  have hgen := isMatchedGenerator_single_empty (solidTorus.matching ∘ Fin.rev)
    (by decide : (0 : Fin 4) < 2)
  have hs : {1} \ (single 0 2 (by decide : (0 : Fin 4) < 2).le).source.image
      (solidTorus.matching ∘ Fin.rev) = ∅ := by
    simp
  -- The chord starts and ends at the pair `1` of the idempotent, so both cut-downs keep it.
  rw [typeDChordProduct_def, compl_occupied_solidTorus, compl_occupied_solidTorus,
    List.map_singleton, List.prod_singleton, hrev, matchedIdem_mul_chordElement hgen,
    ite_eq_left (by simp), hs, horizontalCompletion_mul_matchedIdem hgen,
    ite_eq_left (by simp), horizontalCompletion_empty]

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
    rw [borderClass_solidTorus, List.map_singleton, List.sum_singleton, boundary_single]
    simp
  refine typeDChordProduct_mem_typeDCoefficients (isDomainBetween_solidTorus x y _) (by simp) hρ
    ?_ (by exact_mod_cast embeddedIndex_solidTorus_single_one x y)
  simp only [List.mem_singleton, forall_eq]
  rw [grading_single (by decide : (1 : Fin 4) < 3)]
  simp

end TypeD

/-! ### The index-one classes of the type `A` module -/

section TypeA

open StrandGradingGroup

/-- **The chord sequence `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)`** with `n` copies of `ρ₂₃`: the chord `ρ₃` from
`2` to `3`, then `n` times the chord `ρ₂₃` from `1` to `3`, then the chord `ρ₂` from `1` to `2`.
These are the chord sequences of the index-one classes of the type `A` module of the solid-torus
diagram (`TauCeti.BorderedHeegaardRegionSystem.embeddedIndex_solidTorus_eq_one_iff`). -/
def solidTorusTypeAChords (n : ℕ) : List (StrandDiagram (Fin 4)) :=
  single 2 3 (by decide : (2 : Fin 4) < 3).le ::
    (List.replicate n (single 1 3 (by decide : (1 : Fin 4) < 3).le) ++
      [single 1 2 (by decide : (1 : Fin 4) < 2).le])

/-- The chord sequence `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)` is `ρ₃`, then `n` copies of `ρ₂₃`, then `ρ₂`. -/
theorem solidTorusTypeAChords_def (n : ℕ) :
    solidTorusTypeAChords n =
      single 2 3 (by decide : (2 : Fin 4) < 3).le ::
        (List.replicate n (single 1 3 (by decide : (1 : Fin 4) < 3).le) ++
          [single 1 2 (by decide : (1 : Fin 4) < 2).le]) :=
  (rfl)

/-- The chord sequence `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)` with `n` copies of `ρ₂₃` has `n + 2` chords. -/
@[simp]
theorem length_solidTorusTypeAChords (n : ℕ) : (solidTorusTypeAChords n).length = n + 2 := by
  simp [solidTorusTypeAChords_def]

/-- The number `n` of copies of `ρ₂₃` is determined by the chord sequence
`(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)`, so distinct `n` give distinct operations `m_{n+3}`. -/
theorem solidTorusTypeAChords_injective : Function.Injective solidTorusTypeAChords :=
  fun m n h ↦ by simpa using congrArg List.length h

/-- The chords of `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)`, with `n` copies of `ρ₂₃`, cover the intervals `2` and
`3` of the boundary circle `n + 1` times each: their boundaries add up to `(n + 1) ([3] - [1])`. -/
theorem sum_map_boundary_solidTorusTypeAChords (n : ℕ) :
    ((solidTorusTypeAChords n).map StrandDiagram.boundary).sum =
      ((n : ℤ) + 1) • (Pi.single 3 1 - Pi.single 1 1 : Fin 4 → ℤ) := by
  simp only [solidTorusTypeAChords_def, List.map_cons, List.map_append, List.map_replicate,
    List.sum_cons, List.sum_append, List.sum_replicate, boundary_single]
  ext i
  fin_cases i <;> simp <;> ring

/-- The border class of `c` times the region `1` is `c` times the class `[3] - [1]` of `ρ₂₃`. -/
theorem borderClass_solidTorus_smul_single_one (c : ℤ) :
    solidTorus.borderClass (c • Pi.single 1 1) = c • (Pi.single 3 1 - Pi.single 1 1) := by
  rw [borderClass_solidTorus]
  simp

/-- From the arc `1`, the chords `ρ₂₃` keep the arc `1` occupied. -/
private theorem isStronglyBoundaryMonotone_replicate (n : ℕ) :
    IsStronglyBoundaryMonotone solidTorus.matching {1}
        (List.replicate n (single 1 3 (by decide : (1 : Fin 4) < 3).le)) ∧
      chordsOccupancy solidTorus.matching {1}
        (List.replicate n (single 1 3 (by decide : (1 : Fin 4) < 3).le)) = {1} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, isStronglyBoundaryMonotone_cons, chordsOccupancy_cons,
      chordOccupancy_singleton_single _ solidTorus_matching_one, solidTorus_matching_three]
    exact ⟨⟨(isBoundaryMonotoneStep_singleton_single_iff _).2 solidTorus_matching_one, ih.1⟩, ih.2⟩

/-- The chord sequence `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)` is strongly boundary monotone from the arc
occupied by the generator, and returns to that arc. -/
private theorem isStronglyBoundaryMonotone_solidTorusTypeAChords_and_chordsOccupancy
    (x : solidTorus.Generator) (n : ℕ) :
    IsStronglyBoundaryMonotone solidTorus.matching (solidTorus.occupied x)
        (solidTorusTypeAChords n) ∧
      chordsOccupancy solidTorus.matching (solidTorus.occupied x) (solidTorusTypeAChords n) =
        solidTorus.occupied x := by
  obtain ⟨hr, hro⟩ := isStronglyBoundaryMonotone_replicate n
  rw [occupied_solidTorus, solidTorusTypeAChords_def, isStronglyBoundaryMonotone_cons,
    chordsOccupancy_cons, chordOccupancy_singleton_single _ solidTorus_matching_two,
    solidTorus_matching_three, isStronglyBoundaryMonotone_append, chordsOccupancy_append, hro]
  simp [hr, chordOccupancy_singleton_single _ solidTorus_matching_one, solidTorus_matching_two]

/-- **The chord sequence `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)` is strongly boundary monotone** from the arc `0`
occupied by the generator: `ρ₃` leaves the arc `0` for the arc `1`, each `ρ₂₃` runs from the arc
`1` to itself, and `ρ₂` returns to the arc `0`. -/
theorem isStronglyBoundaryMonotone_solidTorusTypeAChords (x : solidTorus.Generator) (n : ℕ) :
    IsStronglyBoundaryMonotone solidTorus.matching (solidTorus.occupied x)
      (solidTorusTypeAChords n) :=
  (isStronglyBoundaryMonotone_solidTorusTypeAChords_and_chordsOccupancy x n).1

/-- The chord sequence `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)` returns to the arc occupied by the generator. -/
theorem chordsOccupancy_solidTorusTypeAChords (x : solidTorus.Generator) (n : ℕ) :
    chordsOccupancy solidTorus.matching (solidTorus.occupied x) (solidTorusTypeAChords n) =
      solidTorus.occupied x :=
  (isStronglyBoundaryMonotone_solidTorusTypeAChords_and_chordsOccupancy x n).2

/-- **The classes `((n + 1) R₁, (ρ₃, ρ₂₃, …, ρ₂₃, ρ₂))` have embedded index one.** The domain
`n + 1` times the region `1` contributes `(n + 1) / 2` through its Euler and point measures, the
`n + 2` chords contribute `n + 2`, and `ι(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂) = -(3 n + 3) / 2`: each chord has
`ι = -1/2`, and the linking `L(ρ₃, ρ₂₃) = L(ρ₃, ρ₂) = L(ρ₂₃, ρ₂) = -1/2`,
`L(ρ₂₃, ρ₂₃) = 0` adds `-(n + 1/2)`. -/
theorem embeddedIndex_solidTorusTypeAChords (x y : solidTorus.Generator) (n : ℕ) :
    solidTorus.embeddedIndex (fun _ ↦ 1) x y (((n : ℤ) + 1) • Pi.single 1 1)
      (solidTorusTypeAChords n) = 1 := by
  have hL₁ : linking (Pi.single 3 1 - Pi.single 1 1 : Fin 4 → ℤ)
      (Pi.single 3 1 - Pi.single 1 1) = 0 := by
    norm_num [linking_apply, Fin.sum_univ_four, pointMultiplicity_single_sub_single]
  have hL₂ : linking (Pi.single 3 1 - Pi.single 2 1 : Fin 4 → ℤ)
      (Pi.single 3 1 - Pi.single 1 1) = -1 / 2 := by
    norm_num [linking_apply, Fin.sum_univ_four, pointMultiplicity_single_sub_single]
  have hL₃ : linking (Pi.single 3 1 - Pi.single 2 1 : Fin 4 → ℤ)
      (Pi.single 2 1 - Pi.single 1 1) = -1 / 2 := by
    norm_num [linking_apply, Fin.sum_univ_four, pointMultiplicity_single_sub_single]
  have hL₄ : linking (Pi.single 3 1 - Pi.single 1 1 : Fin 4 → ℤ)
      (Pi.single 2 1 - Pi.single 1 1) = -1 / 2 := by
    norm_num [linking_apply, Fin.sum_univ_four, pointMultiplicity_single_sub_single]
  rw [embeddedIndex_def, map_zsmul, map_zsmul, map_zsmul, eulerMeasure_solidTorus_single_one,
    generatorPointMeasure_solidTorus_single_one, generatorPointMeasure_solidTorus_single_one]
  simp only [solidTorusTypeAChords_def, List.map_cons, List.map_append, List.map_replicate,
    List.map_nil, List.prod_cons, List.prod_append, List.prod_replicate, List.prod_nil, mul_one,
    List.length_cons, List.length_append, List.length_replicate, List.length_nil,
    grading_single (by decide : (2 : Fin 4) < 3), grading_single (by decide : (1 : Fin 4) < 3),
    grading_single (by decide : (1 : Fin 4) < 2), mul_maslov, mul_boundary, pow_maslov,
    pow_boundary, mk_maslov, mk_boundary, map_add, map_nsmul, AddMonoidHom.smul_apply, hL₁, hL₂,
    hL₃, hL₄]
  simp only [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- At the bottom point `0`, the boundary of a single chord is `-1` if the chord starts there and
`0` otherwise: no chord ends at `0`. -/
private theorem boundary_single_zero {i j : Fin 4} (hij : i < j) :
    (single i j hij.le).boundary 0 = if i = 0 then -1 else 0 := by
  have hj : j ≠ 0 := fun h ↦ Fin.not_lt_zero i (h ▸ hij)
  rw [boundary_single]
  rcases eq_or_ne i 0 with rfl | h
  · simp [Ne.symm hj]
  · simp [Ne.symm hj, Ne.symm h, h]

/-- Single chords have nonpositive boundary at the bottom point `0`. -/
private theorem sum_map_boundary_zero_nonpos {ρ : List (StrandDiagram (Fin 4))}
    (hs : ∀ φ ∈ ρ, ∃ i j, ∃ hij : i < j, φ = single i j hij.le) :
    (ρ.map StrandDiagram.boundary).sum 0 ≤ 0 := by
  induction ρ with
  | nil => simp
  | cons φ ρ ih =>
    obtain ⟨i, j, hij, rfl⟩ := hs φ List.mem_cons_self
    have := ih fun ψ hψ ↦ hs ψ (List.mem_cons_of_mem _ hψ)
    rw [List.map_cons, List.sum_cons, Pi.add_apply, boundary_single_zero hij]
    split_ifs <;> omega

/-- **The chord sequences of the type `A` classes, as a two-state automaton.** Let `ρ` be a
strongly boundary monotone sequence of single chords from the arc `a`, whose boundaries add up to
`0` at the point `0` and to `a` at the point `2`. From the arc `0` the only chord is `ρ₃`, to the
arc `1`; from the arc `1` the chords are `ρ₂₃`, back to the arc `1`, and `ρ₂`, to the arc `0`.
So from the arc `0` the sequence is a concatenation of blocks `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)`, and from
the arc `1` it is `(ρ₂₃, …, ρ₂₃, ρ₂)` followed by such blocks. -/
private theorem exists_eq_flatten_aux (ρ : List (StrandDiagram (Fin 4))) :
    ∀ a : Fin 2, (∀ φ ∈ ρ, ∃ i j, ∃ hij : i < j, φ = single i j hij.le) →
      IsStronglyBoundaryMonotone solidTorus.matching {a} ρ →
      (ρ.map StrandDiagram.boundary).sum 0 = 0 →
      (ρ.map StrandDiagram.boundary).sum 2 = (a : ℕ) →
      (a = 0 → ∃ l : List ℕ, ρ = (l.map solidTorusTypeAChords).flatten) ∧
      (a = 1 → ∃ (k : ℕ) (l : List ℕ),
        ρ = List.replicate k (single 1 3 (by decide : (1 : Fin 4) < 3).le) ++
          single 1 2 (by decide : (1 : Fin 4) < 2).le ::
            (l.map solidTorusTypeAChords).flatten) := by
  induction ρ with
  | nil =>
    intro a _ _ _ h2
    have ha : (a : ℕ) = 0 := by simpa using h2.symm
    refine ⟨fun _ ↦ ⟨[], rfl⟩, fun h ↦ ?_⟩
    simp [h] at ha
  | cons φ ρ ih =>
    intro a hs hmon h0 h2
    obtain ⟨i, j, hij, rfl⟩ := hs φ List.mem_cons_self
    have hs' := fun ψ hψ ↦ hs ψ (List.mem_cons_of_mem _ hψ)
    have hnp := sum_map_boundary_zero_nonpos hs'
    rw [isStronglyBoundaryMonotone_cons] at hmon
    have hi : solidTorus.matching i = a :=
      (isBoundaryMonotoneStep_singleton_single_iff _).1 hmon.1
    rw [chordOccupancy_singleton_single _ hi] at hmon
    rw [List.map_cons, List.sum_cons, Pi.add_apply, boundary_single_zero hij] at h0
    rw [List.map_cons, List.sum_cons, Pi.add_apply, boundary_single] at h2
    -- The boundaries at `0` are nonpositive and add up to zero, so no chord starts at `0`.
    have hi0 : i ≠ 0 := fun h ↦ by
      simp only [h, ite_true] at h0
      omega
    simp only [hi0, ite_false, zero_add] at h0
    have hcases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
      have := i.isLt
      have := j.isLt
      have : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have : (i : ℕ) < j := hij
      simp only [Fin.ext_iff, Fin.val_one, Fin.val_two]
      have : ((3 : Fin 4) : ℕ) = 3 := rfl
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `ρ₂` returns from the arc `1` to the arc `0`.
      rw [solidTorus_matching_one] at hi
      subst hi
      rw [solidTorus_matching_two] at hmon
      obtain ⟨l, rfl⟩ := (ih 0 hs' hmon.2 h0 (by simp at h2 ⊢; omega)).1 rfl
      exact ⟨by simp, fun _ ↦ ⟨0, l, rfl⟩⟩
    · -- `ρ₂₃` runs from the arc `1` to itself.
      rw [solidTorus_matching_one] at hi
      subst hi
      rw [solidTorus_matching_three] at hmon
      obtain ⟨k, l, rfl⟩ := (ih 1 hs' hmon.2 h0 (by simp at h2 ⊢; omega)).2 rfl
      exact ⟨by simp, fun _ ↦ ⟨k + 1, l, by simp [List.replicate_succ]⟩⟩
    · -- `ρ₃` leaves the arc `0` for the arc `1`.
      rw [solidTorus_matching_two] at hi
      subst hi
      rw [solidTorus_matching_three] at hmon
      obtain ⟨k, l, rfl⟩ := (ih 1 hs' hmon.2 h0 (by simp at h2 ⊢; omega)).2 rfl
      exact ⟨fun _ ↦ ⟨k :: l, by simp [solidTorusTypeAChords_def]⟩, by simp⟩

/-- A domain with multiplicity zero at the basepoint region is determined by its border class. -/
private theorem eq_smul_single_one_of_borderClass_eq {B : Fin 2 → ℤ} {c : ℤ} (hB0 : B 0 = 0)
    (hB : solidTorus.borderClass B = c • (Pi.single 3 1 - Pi.single 1 1)) :
    B = c • Pi.single 1 1 := by
  have h3 := congrFun hB 3
  rw [borderClass_solidTorus] at h3
  ext r
  fin_cases r
  · simp [hB0]
  · simpa [hB0] using h3

private theorem sum_map_boundary_flatten (l : List ℕ) :
    (((l.map solidTorusTypeAChords).flatten).map StrandDiagram.boundary).sum =
      (l.map fun n : ℕ ↦ (n : ℤ) + 1).sum • (Pi.single 3 1 - Pi.single 1 1 : Fin 4 → ℤ) := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih,
      sum_map_boundary_solidTorusTypeAChords, List.map_cons, List.sum_cons]
    simp only [add_smul]

/-- The index is additive along the blocks, each of which has index one. -/
private theorem embeddedIndex_flatten (x : solidTorus.Generator) (l : List ℕ) :
    solidTorus.embeddedIndex (fun _ ↦ 1) x x ((l.map fun n : ℕ ↦ (n : ℤ) + 1).sum • Pi.single 1 1)
      (l.map solidTorusTypeAChords).flatten = l.length := by
  induction l with
  | nil => simp [embeddedIndex_nil]
  | cons n l ih =>
    rw [List.map_cons, List.sum_cons, add_smul, List.map_cons, List.flatten_cons,
      (isDomainBetween_solidTorus x x _).embeddedIndex_add _ (isDomainBetween_solidTorus x x _)
        (by rw [borderClass_solidTorus_smul_single_one, sum_map_boundary_solidTorusTypeAChords])
        (by rw [borderClass_solidTorus_smul_single_one, sum_map_boundary_flatten]),
      embeddedIndex_solidTorusTypeAChords, ih, List.length_cons]
    push_cast
    ring

/-- **The classes of the type `A` module of the solid-torus diagram.** Let `(B, ρ)` be a class from
the generator to itself with multiplicity zero at the basepoint region, where `ρ` is a strongly
boundary monotone sequence, from the arc occupied by the generator, of sets of Reeb chords each
containing a chord, compatible with `B`. Then `ρ` is a concatenation of `k` blocks
`(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)`, `B` is the sum of the corresponding multiples of the region `1`, and the
embedded index of `(B, ρ)` is the number `k` of blocks. -/
theorem exists_eq_flatten_map_solidTorusTypeAChords {x y : solidTorus.Generator}
    {B : Fin 2 → ℤ} {ρ : List (StrandDiagram (Fin 4))} (hB0 : B (solidTorus.borderRegion 0) = 0)
    (hρ : solidTorus.borderClass B = (ρ.map StrandDiagram.boundary).sum)
    (hρ₁ : ∀ φ ∈ ρ, φ ≠ idOn φ.source)
    (hmon : IsStronglyBoundaryMonotone solidTorus.matching (solidTorus.occupied x) ρ) :
    ∃ l : List ℕ, ρ = (l.map solidTorusTypeAChords).flatten ∧
      B = (l.map fun n : ℕ ↦ (n : ℤ) + 1).sum • Pi.single 1 1 ∧
      solidTorus.embeddedIndex (fun _ ↦ 1) x y B ρ = l.length := by
  obtain rfl := Subsingleton.elim x y
  rw [solidTorus_borderRegion_zero] at hB0
  rw [occupied_solidTorus] at hmon
  have hb (i : Fin 4) : (ρ.map StrandDiagram.boundary).sum i =
      (B 1 - B 0) * (Pi.single 3 1 - Pi.single 1 1 : Fin 4 → ℤ) i := by
    rw [← hρ, borderClass_solidTorus, Pi.smul_apply, smul_eq_mul]
  obtain ⟨l, rfl⟩ := (exists_eq_flatten_aux ρ 0 (fun _ ↦ hmon.exists_eq_single_of_mem hρ₁) hmon
    (by simp [hb]) (by simp [hb])).1 rfl
  have hB := eq_smul_single_one_of_borderClass_eq hB0 (hρ.trans (sum_map_boundary_flatten l))
  exact ⟨l, rfl, hB, hB ▸ embeddedIndex_flatten x l⟩

/-- **The index-one classes of the type `A` module of the solid-torus diagram** have the chord
sequences `(ρ₃, ρ₂₃, …, ρ₂₃, ρ₂)`, those of the operations `m_{n+3}(x, ρ₃, ρ₂₃, …, ρ₂₃, ρ₂) = x`
of `TauCeti.StrandsAlgebra.torusRho₃Rho₂TypeA`, whose operation `m₂` fixes the generator at the
idempotent of the arc `0` occupied by the generator. Precisely, for a class `(B, ρ)` as in
`TauCeti.BorderedHeegaardRegionSystem.exists_eq_flatten_map_solidTorusTypeAChords`, the embedded
index is one exactly when `ρ` is one such block. So whatever the counts of holomorphic curves, the
operations `m_{k+1}(x, a(ρ₁), …, a(ρₖ))` of the type `A` module of the diagram with `k ≥ 1` can only
be nonzero on these sequences. Counting the curves in these classes is not part of this file. -/
theorem embeddedIndex_solidTorus_eq_one_iff {x y : solidTorus.Generator}
    {B : Fin 2 → ℤ} {ρ : List (StrandDiagram (Fin 4))} (hB0 : B (solidTorus.borderRegion 0) = 0)
    (hρ : solidTorus.borderClass B = (ρ.map StrandDiagram.boundary).sum)
    (hρ₁ : ∀ φ ∈ ρ, φ ≠ idOn φ.source)
    (hmon : IsStronglyBoundaryMonotone solidTorus.matching (solidTorus.occupied x) ρ) :
    solidTorus.embeddedIndex (fun _ ↦ 1) x y B ρ = 1 ↔ ∃ n, ρ = solidTorusTypeAChords n := by
  constructor
  · intro h
    obtain ⟨l, rfl, -, hk⟩ := exists_eq_flatten_map_solidTorusTypeAChords hB0 hρ hρ₁ hmon
    rw [hk, Nat.cast_eq_one, List.length_eq_one_iff] at h
    obtain ⟨n, rfl⟩ := h
    exact ⟨n, by simp⟩
  · rintro ⟨n, rfl⟩
    rw [solidTorus_borderRegion_zero] at hB0
    rw [eq_smul_single_one_of_borderClass_eq hB0
      (hρ.trans (sum_map_boundary_solidTorusTypeAChords n))]
    exact embeddedIndex_solidTorusTypeAChords x y n

end TypeA

/-! ### The dual and the mirror solid tori -/

/-- The ends of the two `α`-arcs of the dual and of the mirror solid-torus diagrams on their
boundaries: the arc `0` runs from the point `1` to the point `3`, the arc `1` from the point `2` to
the point `0`. -/
private def oppositeSolidTorusArcEnd : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![1, 2] ![3, 0]
  invFun := ![.inr 1, .inl 0, .inl 1, .inr 0]
  left_inv := by decide
  right_inv := by decide

/-- **The bordered Heegaard diagram of the dual solid torus**: the punctured torus of
`TauCeti.BorderedHeegaardRegionSystem.solidTorus`, with the roles of the two `α`-arcs exchanged.
The arc `1` is the bottom side, running from the point `2` to the point `0`, the arc `0` is the
left side, running from the point `1` to the point `3`, and the `β`-circle, the upward vertical line
`x = 1/2`, crosses the arc `1` in the single intersection point `()`. The two regions and the
intervals of the boundary beside them are those of `solidTorus`. Its arcs continue those of
`solidTorus` across the boundary
(`TauCeti.BorderedHeegaardRegionSystem.isOppositeBoundary_dualSolidTorus_solidTorus`), and the
meridians of the two solid tori, bounded by their `β`-circles, meet once on the common boundary
torus. -/
def dualSolidTorus : BorderedHeegaardRegionSystem 1 4 (Fin 2) Empty Unit (Fin 2) where
  alpha _ := .inl 1
  beta _ := 0
  arcEnd := oppositeSolidTorusArcEnd
  alphaNext := Equiv.swap (.inr 1) (.inl ())
  alphaNext_isCycleOn := isCycleOn_swap_inr_inl 1
  betaNext := 1
  betaNext_isCycleOn _ := Equiv.Perm.isCycleOn_of_subsingleton _ _
  alphaLeft := Sum.elim (fun _ ↦ 0) ![0, 1]
  alphaRight := Sum.elim (fun _ ↦ 0) fun _ ↦ 1
  betaLeft _ := 0
  betaRight _ := 1
  borderRegion := ![0, 0, 1, 1, 0]
  crossingCompatible p := by
    obtain ⟨⟩ := p
    exact HeegaardRegionSystem.isCrossingCompatible_iff.2
      (.inr ⟨by decide, by decide, by decide, by decide⟩)
  alphaLeft_inr a := by fin_cases a <;> decide
  alphaRight_inr a := by fin_cases a <;> decide
  alphaLeft_symm_inr a := by fin_cases a <;> decide
  alphaRight_symm_inr a := by fin_cases a <;> decide
  borderRegion_last := rfl
  regionCovered r := by
    fin_cases r
    · exact .inl ⟨.inl (), .inl rfl⟩
    · exact .inl ⟨.inr 1, .inl rfl⟩

/-- The intersection point of the dual solid-torus diagram lies on the arc `1`. -/
@[simp]
theorem dualSolidTorus_alpha (p : Unit) : dualSolidTorus.alpha p = .inl 1 :=
  (rfl)

/-- In the dual solid-torus diagram, the arc `0` runs from the point `1` to the point `3`, the
arc `1` from the point `2` to the point `0`. -/
theorem dualSolidTorus_arcEnd : ⇑dualSolidTorus.arcEnd = Sum.elim ![1, 2] ![3, 0] :=
  (rfl)

/-- Along the `α`-curves of the dual solid-torus diagram, the intersection point and the boundary
node of the arc `1` follow each other, and the arc `0` meets no `β`-circle. -/
theorem dualSolidTorus_alphaNext : dualSolidTorus.alphaNext = Equiv.swap (.inr 1) (.inl ()) :=
  (rfl)

/-- The intersection point of the dual solid-torus diagram is its own successor along the
`β`-circle. -/
@[simp]
theorem dualSolidTorus_betaNext : dualSolidTorus.betaNext = 1 :=
  (rfl)

/-- The regions to the left of the `α`-segments of the dual solid-torus diagram: only the initial
segment of the arc `1` has the region `1` on its left. -/
theorem dualSolidTorus_alphaLeft : dualSolidTorus.alphaLeft = Sum.elim (fun _ ↦ 0) ![0, 1] :=
  (rfl)

/-- The regions to the right of the `α`-segments of the dual solid-torus diagram: the segment of
the arc `1` ending at the boundary has the region `0` on its right, the other segments the
region `1`. -/
theorem dualSolidTorus_alphaRight :
    dualSolidTorus.alphaRight = Sum.elim (fun _ ↦ 0) fun _ ↦ 1 :=
  (rfl)

/-- The `β`-circle of the dual solid-torus diagram has the region `0` on its left. -/
@[simp]
theorem dualSolidTorus_betaLeft (p : Unit) : dualSolidTorus.betaLeft p = 0 :=
  (rfl)

/-- The `β`-circle of the dual solid-torus diagram has the region `1` on its right. -/
@[simp]
theorem dualSolidTorus_betaRight (p : Unit) : dualSolidTorus.betaRight p = 1 :=
  (rfl)

/-- The boundary intervals of the dual solid-torus diagram lie beside the same regions as those
of `TauCeti.BorderedHeegaardRegionSystem.solidTorus`. -/
theorem dualSolidTorus_borderRegion : dualSolidTorus.borderRegion = ![0, 0, 1, 1, 0] :=
  (rfl)

/-- The basepoint of the dual solid-torus diagram lies in the region `0`. -/
@[simp]
theorem dualSolidTorus_borderRegion_zero : dualSolidTorus.borderRegion 0 = 0 :=
  (rfl)

/-- The generator of the dual solid-torus diagram occupies the arc `1`, the arc left unoccupied
by the generator of `TauCeti.BorderedHeegaardRegionSystem.solidTorus`. -/
@[simp]
theorem occupied_dualSolidTorus (x : dualSolidTorus.Generator) :
    dualSolidTorus.occupied x = {1} :=
  BorderedHeegaardIntersectionSystem.occupied_eq_singleton_of_alpha_eq rfl

/-- **The periodic domains of the dual solid-torus diagram** are the multiples of the region `1`:
the domains with multiplicity zero at the region of the basepoint. -/
theorem mem_periodicDomains_dualSolidTorus_iff {P : Fin 2 → ℤ} :
    P ∈ dualSolidTorus.periodicDomains ↔ P 0 = 0 := by
  rw [mem_periodicDomains_iff, dualSolidTorus_borderRegion_zero, and_iff_left_iff_imp]
  refine fun _ ↦ ⟨funext fun v ↦ ?_, funext fun q ↦ by simp⟩
  rcases v with _ | a
  · simp [dualSolidTorus_alphaNext, dualSolidTorus_alphaLeft, dualSolidTorus_alphaRight]
  · fin_cases a <;>
      simp [dualSolidTorus_alphaNext, dualSolidTorus_alphaLeft, dualSolidTorus_alphaRight,
        Equiv.swap_apply_def]

/-- **The dual solid-torus diagram has no nonzero provincial periodic domain**: both regions meet
the boundary circle. -/
@[simp]
theorem provincialPeriodicDomains_dualSolidTorus :
    dualSolidTorus.provincialPeriodicDomains = ⊥ :=
  provincialPeriodicDomains_eq_bot_of_surjective fun r ↦ by
    fin_cases r
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]

/-- The dual solid-torus diagram is provincially admissible. -/
theorem provinciallyAdmissible_dualSolidTorus : dualSolidTorus.ProvinciallyAdmissible :=
  provinciallyAdmissible_of_provincialPeriodicDomains_eq_bot
    provincialPeriodicDomains_dualSolidTorus

/-- **The dual solid-torus diagram is not admissible**: the region `1` is a nonzero periodic domain
with no negative coefficient. -/
theorem not_admissible_dualSolidTorus : ¬dualSolidTorus.Admissible :=
  not_admissible_of_mem_periodicDomains (P := Pi.single 1 1)
    (mem_periodicDomains_dualSolidTorus_iff.2 (by simp)) (Pi.single_nonneg.2 zero_le_one)
    (Pi.single_ne_zero_iff.2 one_ne_zero)

/-- **The bordered Heegaard diagram of the mirror solid torus**: the mirror image of
`TauCeti.BorderedHeegaardRegionSystem.solidTorus`, with the arcs of
`TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus`. In the punctured square, the arc `1` is the
bottom side, running from the point `2` to the point `0`, the arc `0` is the left side, running from
the point `1` to the point `3`, and the `β`-circle, the horizontal line `y = 1/2` oriented to the
right, crosses the arc `0` in the single intersection point `()`. It cuts the square into the
region `0` below it, containing the basepoint and beside the boundary intervals `0`, `3` and `4`,
and the region `1` above it, beside the intervals `1` and `2`. Glued to `solidTorus`, the
`β`-circles of the two diagrams bound the same meridian. -/
def mirrorSolidTorus : BorderedHeegaardRegionSystem 1 4 (Fin 2) Empty Unit (Fin 2) where
  alpha _ := .inl 0
  beta _ := 0
  arcEnd := oppositeSolidTorusArcEnd
  alphaNext := Equiv.swap (.inr 0) (.inl ())
  alphaNext_isCycleOn := isCycleOn_swap_inr_inl 0
  betaNext := 1
  betaNext_isCycleOn _ := Equiv.Perm.isCycleOn_of_subsingleton _ _
  alphaLeft := Sum.elim (fun _ ↦ 0) ![1, 1]
  alphaRight := Sum.elim (fun _ ↦ 0) ![1, 0]
  betaLeft _ := 1
  betaRight _ := 0
  borderRegion := ![0, 1, 1, 0, 0]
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
    · exact .inl ⟨.inl (), .inl rfl⟩
    · exact .inl ⟨.inr 0, .inl rfl⟩

/-- The intersection point of the mirror solid-torus diagram lies on the arc `0`. -/
@[simp]
theorem mirrorSolidTorus_alpha (p : Unit) : mirrorSolidTorus.alpha p = .inl 0 :=
  (rfl)

/-- In the mirror solid-torus diagram, the arc `0` runs from the point `1` to the point `3`, the
arc `1` from the point `2` to the point `0`. -/
theorem mirrorSolidTorus_arcEnd : ⇑mirrorSolidTorus.arcEnd = Sum.elim ![1, 2] ![3, 0] :=
  (rfl)

/-- Along the `α`-curves of the mirror solid-torus diagram, the intersection point and the boundary
node of the arc `0` follow each other, and the arc `1` meets no `β`-circle. -/
theorem mirrorSolidTorus_alphaNext : mirrorSolidTorus.alphaNext = Equiv.swap (.inr 0) (.inl ()) :=
  (rfl)

/-- The intersection point of the mirror solid-torus diagram is its own successor along the
`β`-circle. -/
@[simp]
theorem mirrorSolidTorus_betaNext : mirrorSolidTorus.betaNext = 1 :=
  (rfl)

/-- The regions to the left of the `α`-segments of the mirror solid-torus diagram: the segment of
the arc `0` ending at the boundary has the region `0` on its left, the other segments the
region `1`. -/
theorem mirrorSolidTorus_alphaLeft : mirrorSolidTorus.alphaLeft = Sum.elim (fun _ ↦ 0) ![1, 1] :=
  (rfl)

/-- The regions to the right of the `α`-segments of the mirror solid-torus diagram: only the
initial segment of the arc `0` has the region `1` on its right. -/
theorem mirrorSolidTorus_alphaRight :
    mirrorSolidTorus.alphaRight = Sum.elim (fun _ ↦ 0) ![1, 0] :=
  (rfl)

/-- The `β`-circle of the mirror solid-torus diagram has the region `1` on its left. -/
@[simp]
theorem mirrorSolidTorus_betaLeft (p : Unit) : mirrorSolidTorus.betaLeft p = 1 :=
  (rfl)

/-- The `β`-circle of the mirror solid-torus diagram has the region `0` on its right. -/
@[simp]
theorem mirrorSolidTorus_betaRight (p : Unit) : mirrorSolidTorus.betaRight p = 0 :=
  (rfl)

/-- The boundary intervals of the mirror solid-torus diagram lie in the region `0` of the
basepoint, except the intervals `1` and `2`, which lie in the region `1`. -/
theorem mirrorSolidTorus_borderRegion : mirrorSolidTorus.borderRegion = ![0, 1, 1, 0, 0] :=
  (rfl)

/-- The basepoint of the mirror solid-torus diagram lies in the region `0`. -/
@[simp]
theorem mirrorSolidTorus_borderRegion_zero : mirrorSolidTorus.borderRegion 0 = 0 :=
  (rfl)

/-- The generator of the mirror solid-torus diagram occupies the arc `0`, as does the generator of
`TauCeti.BorderedHeegaardRegionSystem.solidTorus`. -/
@[simp]
theorem occupied_mirrorSolidTorus (x : mirrorSolidTorus.Generator) :
    mirrorSolidTorus.occupied x = {0} :=
  BorderedHeegaardIntersectionSystem.occupied_eq_singleton_of_alpha_eq rfl

/-- **The periodic domains of the mirror solid-torus diagram** are the multiples of the region `1`:
the domains with multiplicity zero at the region of the basepoint. -/
theorem mem_periodicDomains_mirrorSolidTorus_iff {P : Fin 2 → ℤ} :
    P ∈ mirrorSolidTorus.periodicDomains ↔ P 0 = 0 := by
  rw [mem_periodicDomains_iff, mirrorSolidTorus_borderRegion_zero, and_iff_left_iff_imp]
  refine fun _ ↦ ⟨funext fun v ↦ ?_, funext fun q ↦ by simp⟩
  rcases v with _ | a
  · simp [mirrorSolidTorus_alphaNext, mirrorSolidTorus_alphaLeft, mirrorSolidTorus_alphaRight]
  · fin_cases a <;>
      simp [mirrorSolidTorus_alphaNext, mirrorSolidTorus_alphaLeft, mirrorSolidTorus_alphaRight,
        Equiv.swap_apply_def]

/-- **The mirror solid-torus diagram has no nonzero provincial periodic domain**: both regions meet
the boundary circle. -/
@[simp]
theorem provincialPeriodicDomains_mirrorSolidTorus :
    mirrorSolidTorus.provincialPeriodicDomains = ⊥ :=
  provincialPeriodicDomains_eq_bot_of_surjective fun r ↦ by
    fin_cases r
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The mirror solid-torus diagram is provincially admissible. -/
theorem provinciallyAdmissible_mirrorSolidTorus : mirrorSolidTorus.ProvinciallyAdmissible :=
  provinciallyAdmissible_of_provincialPeriodicDomains_eq_bot
    provincialPeriodicDomains_mirrorSolidTorus

/-- **The mirror solid-torus diagram is not admissible**: the region `1` is a nonzero periodic
domain with no negative coefficient. -/
theorem not_admissible_mirrorSolidTorus : ¬mirrorSolidTorus.Admissible :=
  not_admissible_of_mem_periodicDomains (P := Pi.single 1 1)
    (mem_periodicDomains_mirrorSolidTorus_iff.2 (by simp)) (Pi.single_nonneg.2 zero_le_one)
    (Pi.single_ne_zero_iff.2 one_ne_zero)

/-- Both regions of the mirror solid-torus diagram are hexagons. -/
theorem cornerCount_mirrorSolidTorus (r : Fin 2) : mirrorSolidTorus.cornerCount r = 6 := by
  rw [cornerCount_eq_sum_sum_add_sum]
  simp only [Fintype.univ_unit, sum_singleton, Fin.sum_univ_four, cornerRegion_eq,
    mirrorSolidTorus_alphaNext, mirrorSolidTorus_alphaLeft, mirrorSolidTorus_alphaRight,
    mirrorSolidTorus_borderRegion]
  fin_cases r <;> decide

end BorderedHeegaardRegionSystem

end TauCeti
