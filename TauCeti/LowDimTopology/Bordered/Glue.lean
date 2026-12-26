/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FirstReturn
public import TauCeti.LowDimTopology.Bordered.Domain
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Gluing two bordered Heegaard diagrams into a closed one

Let `H₁` be a bordered Heegaard diagram with boundary the pointed matched circle `Z` and `H₂` one
with boundary `-Z`. Gluing them along their boundaries gives a closed Heegaard diagram
`H₁ ∪ H₂`: each `α`-arc of `H₁` and the `α`-arc of `H₂` with the same ends close up into an
`α`-circle, and the regions of the two diagrams along the boundary are joined across it. This is
the diagram of the pairing theorem `CF̂(H₁ ∪ H₂) ≃ CFA(H₁) ⊠ CFD(H₂)` of Lipshitz, Ozsváth and
Thurston. This file constructs the incidence data of `H₁ ∪ H₂` from those of `H₁` and `H₂`
(`TauCeti.BorderedHeegaardRegionSystem.glue`), extending the gluing of the intersection data
`TauCeti.BorderedHeegaardIntersectionSystem.glue` to the orders along the curves and the regions,
and identifies its periodic domains and its domains between generators.

**The boundaries.** The boundary of `H₂` is `-Z`: the point `i` of `Z`, counted along the boundary
orientation of `∂Σ₁`, is the point `n - 1 - i` of the boundary of `H₂`, counted along the
boundary orientation of `∂Σ₂`. The two diagrams use the same labels for the arcs, and the glued
`α`-circle of an arc runs along the arc of `H₁` from its initial to its terminal end, then along
the arc of `H₂` from its initial to its terminal end. So the arc of `H₂` starts where that of `H₁`
ends: `H₂` ends its arcs at the reversed points with the two ends exchanged
(`TauCeti.BorderedHeegaardRegionSystem.IsOppositeBoundary`).

**The regions.** The interval `i` of `∂Σ₁ - z`, between the points `i - 1` and `i`, is the interval
`n - i` of `∂Σ₂`. The regions of `H₁ ∪ H₂` are the regions of `H₁` and of `H₂`, with the region of
`H₁` beside each interval joined to the region of `H₂` beside the same interval
(`TauCeti.BorderedHeegaardRegionSystem.GlueRegion`), a quotient type: a region of either diagram
may meet the boundary in several intervals, and gluing may join several regions into one.

**The `α`-circles.** The nodes of the glued `α`-curves are the intersection points of the two
diagrams together with the boundary nodes `Sum.inr a` closing up each arc of each diagram. On
them the successor maps of `H₁` and `H₂`, followed by the exchange of the two boundary nodes of
each arc, give a permutation whose cycles are the glued `α`-curves: the arc of `H₁` runs into the
boundary node of `H₂`, then along the arc of `H₂` and into the boundary node of `H₁`, and back to
its start (`TauCeti.BorderedHeegaardRegionSystem.isCycleOn_glueAlphaNodeNext`). Skipping the
boundary nodes with the first-return permutation `Equiv.Perm.firstReturnInl` gives the order of the
intersection points along the glued `α`-circles. The `α`-segment of `H₁ ∪ H₂` from the last point
of an arc of `H₁` to the first point of the arc of `H₂` is made of the terminal segment of the arc
of `H₁` and the initial segment of that of `H₂`, and these have the same regions beside them after
gluing. This is where the reversal of the boundary enters.

To be a closed diagram in the sense of `TauCeti.HeegaardRegionSystem`, every region of the glued
diagram must lie beside a segment starting at an intersection point. We ask this of the regions of
`H₁` and of `H₂` (`TauCeti.BorderedHeegaardRegionSystem.IsPointCovered`). It holds when the
complement of the `α`-curves is connected and there are `β`-circles, all meeting the `α`-curves,
but the incidence data alone do not imply it.

**Periodic domains.** A domain of `H₁ ∪ H₂` is a function on the glued regions, so a pair of
domains of `H₁` and `H₂` with the same multiplicities on the two sides of each interval of the
boundary. It is periodic exactly when both of its restrictions are periodic
(`TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_glue_iff`): along the intersection
points, the `α`- and `β`-parts of its boundary are those of the two restrictions, and the
basepoint region of `H₁ ∪ H₂` is that of each diagram. In particular, gluing a provincially
admissible diagram to an admissible one gives a weakly admissible diagram
(`weaklyAdmissible_glue_of_provinciallyAdmissible_of_admissible` in the namespace
`TauCeti.BorderedHeegaardRegionSystem`, Lipshitz–Ozsváth–Thurston, Lemma 4.33): a nonnegative
periodic domain restricts to a nonnegative periodic domain of the admissible diagram, which
vanishes, so the other restriction vanishes along the boundary and is a nonnegative provincial
periodic domain, which vanishes too. This is the admissibility that makes the hat complex of
`H₁ ∪ H₂` finite in the pairing theorem.

**Domains between generators.** A generator of `H₁ ∪ H₂` is a pair of generators `x₁` of `H₁` and
`x₂` of `H₂` with complementary occupancies
(`TauCeti.BorderedHeegaardIntersectionSystem.glueGeneratorEquiv`), and its `0`-chain restricts to
the `0`-chains of `x₁` and `x₂`. So a domain of `H₁ ∪ H₂` connects `x₁ × x₂` to `y₁ × y₂` exactly
when its restrictions connect `x₁` to `y₁` and `x₂` to `y₂`
(`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_glue_iff`). A domain `D₁` of `H₁` and a
domain `D₂` of `H₂` agree along the boundary exactly when they have the same multiplicity at the
basepoint and opposite border classes, `∂^∂ D₁ = -∂^∂ D₂`, read through the reversal of the
boundary. Hence the domains of `H₁ ∪ H₂` from `x₁ × x₂` to `y₁ × y₂` are the pairs of domains from
`x₁` to `y₁` and from `x₂` to `y₂` with equal basepoint multiplicities and opposite border classes
(`TauCeti.BorderedHeegaardRegionSystem.glueDomainEquiv`), and such a domain is nonnegative exactly
when both pieces are. This is the bookkeeping of domains behind the pairing theorem, in which a
holomorphic curve in `H₁ ∪ H₂` degenerates under neck stretching into a pair of curves in the two
pieces whose domains are the two restrictions.

As for the pieces, the data do not assert that the glued labels are the complementary regions of
the curves of an actual glued surface.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.IsOppositeBoundary`: `H₂` has the boundary `-Z` of `H₁`,
  with the arcs running on from those of `H₁`.
* `TauCeti.BorderedHeegaardRegionSystem.IsPointCovered`: every region lies beside a segment
  starting at an intersection point.
* `TauCeti.BorderedHeegaardRegionSystem.GlueRegion`: the regions of the glued diagram.
* `TauCeti.BorderedHeegaardRegionSystem.GlueRegion.lift`: the function on the glued regions given by
  functions on the regions of `H₁` and of `H₂` agreeing across the boundary.
* `TauCeti.BorderedHeegaardRegionSystem.glueAlphaNodeNext`: the successor along the glued
  `α`-curves, through the boundary nodes.
* `TauCeti.BorderedHeegaardRegionSystem.glue`: the closed Heegaard diagram `H₁ ∪ H₂`.
* `TauCeti.BorderedHeegaardRegionSystem.glueDomainEquiv`: the domains of `H₁ ∪ H₂` between two
  generators as pairs of domains of `H₁` and of `H₂` with matching boundary data.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.isCycleOn_glueAlphaNodeNext`: the glued `α`-curves are
  cycles.
* `TauCeti.BorderedHeegaardRegionSystem.glueAlphaNext_inl_of_alphaNext_eq_inr`: from the last
  point of an arc of `H₁` the glued `α`-circle continues at the first point of the arc of `H₂`.
* `TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_glue_iff`: the periodic domains of
  `H₁ ∪ H₂` are the domains restricting to periodic domains of `H₁` and of `H₂`.
* `TauCeti.BorderedHeegaardRegionSystem.forall_apply_borderRegion_eq_apply_borderRegion_rev_iff`:
  two domains agree along the boundary exactly when they have the same basepoint multiplicity and
  opposite border classes.
* `TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_glue_iff` and
  `TauCeti.BorderedHeegaardRegionSystem.exists_isDomainBetween_glue_iff`: the domains of `H₁ ∪ H₂`
  between two generators and the pairs of bordered domains they come from.
* In the namespace `TauCeti.BorderedHeegaardRegionSystem`,
  `weaklyAdmissible_glue_of_provinciallyAdmissible_of_admissible` and
  `weaklyAdmissible_glue_of_admissible_of_provinciallyAdmissible`: Lipshitz–Ozsváth–Thurston,
  Lemma 4.33.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Section 4.1
  (bordered Heegaard diagrams and their gluing), Lemma 4.33 (admissibility of the glued diagram)
  and Chapter 9 (the pairing theorem).
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

open Equiv

variable {g n : ℕ} {Arc AlphaCircle Point Region : Type*}

/-- Every region of `H` lies beside an `α`- or a `β`-segment starting at an intersection point.
This is what a region of the closed diagram obtained by gluing needs
(`TauCeti.HeegaardRegionSystem.regionCovered`). A region beside no intersection point is bounded by
whole curves without crossings and the boundary circle; so the condition holds for a diagram with
a `β`-circle, all of whose `β`-circles meet the `α`-curves, and whose complement of the `α`-curves
is connected. The incidence data alone do not imply it. -/
def IsPointCovered (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region) : Prop :=
  ∀ r, ∃ p, H.alphaLeft (.inl p) = r ∨ H.alphaRight (.inl p) = r ∨ H.betaLeft p = r ∨
    H.betaRight p = r

/-- Every region of `H` lies beside an `α`- or a `β`-segment starting at an intersection point
exactly when, for each region, some intersection point has it to the left or to the right of its
`α`- or `β`-segment. -/
theorem isPointCovered_iff {H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region} :
    H.IsPointCovered ↔ ∀ r, ∃ p, H.alphaLeft (.inl p) = r ∨ H.alphaRight (.inl p) = r ∨
      H.betaLeft p = r ∨ H.betaRight p = r :=
  Iff.rfl

variable {g₁ g₂ : ℕ} {AlphaCircle₁ AlphaCircle₂ Point₁ Point₂ Region₁ Region₂ : Type*}
  (H₁ : BorderedHeegaardRegionSystem g₁ n Arc AlphaCircle₁ Point₁ Region₁)
  (H₂ : BorderedHeegaardRegionSystem g₂ n Arc AlphaCircle₂ Point₂ Region₂)

/-- `H₂` has the boundary `-Z` of `H₁`, with its arcs running on from those of `H₁`: each end of an
arc of `H₂` is the point of `H₁` at the other end of the arc, counted from the other side of the
boundary. So the arc of `H₂` starts where the arc of `H₁` ends, and ends where it starts. -/
def IsOppositeBoundary : Prop :=
  ∀ c : Arc ⊕ Arc, H₂.arcEnd c = (H₁.arcEnd c.swap).rev

variable {H₁ H₂} in
/-- `H₂` has the boundary opposite to that of `H₁` exactly when each end of an arc of `H₂` is the
reversed point at the other end of the arc of `H₁`. -/
theorem isOppositeBoundary_iff :
    IsOppositeBoundary H₁ H₂ ↔ ∀ c : Arc ⊕ Arc, H₂.arcEnd c = (H₁.arcEnd c.swap).rev :=
  Iff.rfl

/-! ### The glued regions -/

section Region

/-- The gluing relation on the regions: the region of `H₁` beside the interval `i` of its boundary
is joined to the region of `H₂` beside the interval `n - i` of its boundary, the same interval of
`Z`. -/
def GlueRel (x y : Region₁ ⊕ Region₂) : Prop :=
  ∃ i : Fin (n + 1), x = .inl (H₁.borderRegion i) ∧ y = .inr (H₂.borderRegion i.rev)

/-- The regions of the glued diagram `H₁ ∪ H₂`: those of `H₁` and of `H₂`, joined along the
boundary. -/
def GlueRegion : Type _ :=
  Quot (GlueRel H₁ H₂)

/-- A region of `H₁` as a region of the glued diagram. -/
def glueRegionLeft (r : Region₁) : GlueRegion H₁ H₂ :=
  Quot.mk _ (.inl r)

/-- A region of `H₂` as a region of the glued diagram. -/
def glueRegionRight (r : Region₂) : GlueRegion H₁ H₂ :=
  Quot.mk _ (.inr r)

/-- The regions of `H₁` and `H₂` beside the same interval of the boundary are joined. -/
theorem glueRegionLeft_borderRegion (i : Fin (n + 1)) :
    glueRegionLeft H₁ H₂ (H₁.borderRegion i) = glueRegionRight H₁ H₂ (H₂.borderRegion i.rev) :=
  Quot.sound ⟨i, rfl, rfl⟩

/-- The basepoint regions of the two diagrams are joined. -/
theorem glueRegionLeft_borderRegion_zero :
    glueRegionLeft H₁ H₂ (H₁.borderRegion 0) = glueRegionRight H₁ H₂ (H₂.borderRegion 0) := by
  rw [← H₁.borderRegion_last, glueRegionLeft_borderRegion, Fin.rev_last]

/-- Every glued region comes from a region of `H₁` or of `H₂`. -/
theorem exists_glueRegionLeft_or_exists_glueRegionRight (x : GlueRegion H₁ H₂) :
    (∃ r, glueRegionLeft H₁ H₂ r = x) ∨ ∃ r, glueRegionRight H₁ H₂ r = x := by
  induction x using Quot.ind with
  | mk x => rcases x with r | r
            · exact .inl ⟨r, rfl⟩
            · exact .inr ⟨r, rfl⟩

instance [Finite Region₁] [Finite Region₂] : Finite (GlueRegion H₁ H₂) :=
  Quot.finite _

noncomputable instance [Fintype Region₁] [Fintype Region₂] : Fintype (GlueRegion H₁ H₂) :=
  Fintype.ofFinite _

noncomputable instance : DecidableEq (GlueRegion H₁ H₂) :=
  Classical.decEq _

/-- A function on the glued regions from functions on the regions of `H₁` and of `H₂` that agree
on the two sides of each interval of the boundary. -/
def GlueRegion.lift {γ : Type*} (f₁ : Region₁ → γ) (f₂ : Region₂ → γ)
    (h : ∀ i, f₁ (H₁.borderRegion i) = f₂ (H₂.borderRegion i.rev)) : GlueRegion H₁ H₂ → γ :=
  Quot.lift (Sum.elim f₁ f₂) fun _ _ ⟨i, hx, hy⟩ => by rw [hx, hy]; exact h i

section Lift

variable {H₁ H₂} {γ : Type*} {f₁ : Region₁ → γ} {f₂ : Region₂ → γ}
  {h : ∀ i, f₁ (H₁.borderRegion i) = f₂ (H₂.borderRegion i.rev)}

@[simp]
theorem GlueRegion.lift_glueRegionLeft (r : Region₁) :
    GlueRegion.lift H₁ H₂ f₁ f₂ h (glueRegionLeft H₁ H₂ r) = f₁ r :=
  (rfl)

@[simp]
theorem GlueRegion.lift_glueRegionRight (r : Region₂) :
    GlueRegion.lift H₁ H₂ f₁ f₂ h (glueRegionRight H₁ H₂ r) = f₂ r :=
  (rfl)

end Lift

/-- A pair of functions on the regions of `H₁` and of `H₂` comes from a function on the glued
regions exactly when the two agree on the two sides of each interval of the boundary. -/
theorem exists_comp_glueRegionLeft_eq_and_comp_glueRegionRight_eq_iff {γ : Type*}
    {f₁ : Region₁ → γ} {f₂ : Region₂ → γ} :
    (∃ f : GlueRegion H₁ H₂ → γ, f ∘ glueRegionLeft H₁ H₂ = f₁ ∧ f ∘ glueRegionRight H₁ H₂ = f₂) ↔
      ∀ i, f₁ (H₁.borderRegion i) = f₂ (H₂.borderRegion i.rev) := by
  refine ⟨?_, fun h => ⟨GlueRegion.lift H₁ H₂ f₁ f₂ h, rfl, rfl⟩⟩
  rintro ⟨f, rfl, rfl⟩ i
  exact congrArg f (glueRegionLeft_borderRegion H₁ H₂ i)

/-- Two functions on the glued regions agreeing on the regions of `H₁` and of `H₂` are equal. -/
theorem funext_glueRegion {γ : Type*} {f f' : GlueRegion H₁ H₂ → γ}
    (h₁ : ∀ r, f (glueRegionLeft H₁ H₂ r) = f' (glueRegionLeft H₁ H₂ r))
    (h₂ : ∀ r, f (glueRegionRight H₁ H₂ r) = f' (glueRegionRight H₁ H₂ r)) : f = f' := by
  funext x
  rcases exists_glueRegionLeft_or_exists_glueRegionRight H₁ H₂ x with ⟨r, rfl⟩ | ⟨r, rfl⟩
  exacts [h₁ r, h₂ r]

/-- A function on the glued regions is below another exactly when this holds on the regions of `H₁`
and on those of `H₂`. In particular a domain of `H₁ ∪ H₂` is nonnegative exactly when its
restrictions to `H₁` and to `H₂` are. -/
theorem le_iff_comp_glueRegionLeft_le_and_comp_glueRegionRight_le {γ : Type*} [LE γ]
    {f f' : GlueRegion H₁ H₂ → γ} :
    f ≤ f' ↔ f ∘ glueRegionLeft H₁ H₂ ≤ f' ∘ glueRegionLeft H₁ H₂ ∧
      f ∘ glueRegionRight H₁ H₂ ≤ f' ∘ glueRegionRight H₁ H₂ := by
  refine ⟨fun h => ⟨fun r => h _, fun r => h _⟩, fun ⟨h₁, h₂⟩ x => ?_⟩
  rcases exists_glueRegionLeft_or_exists_glueRegionRight H₁ H₂ x with ⟨r, rfl⟩ | ⟨r, rfl⟩
  exacts [h₁ r, h₂ r]

variable {H₁ H₂} in
/-- **Domains agreeing across the boundary.** A domain of `H₁` and a domain of `H₂` have the same
multiplicities on the two sides of each interval of the boundary exactly when they have the same
multiplicity at the basepoint and opposite border classes, the point `i` of `Z` being the point
`n - 1 - i` of the boundary of `H₂`: the boundary of `H₂` is that of `H₁` with the opposite
orientation. -/
theorem forall_apply_borderRegion_eq_apply_borderRegion_rev_iff {D₁ : Region₁ → ℤ}
    {D₂ : Region₂ → ℤ} :
    (∀ i, D₁ (H₁.borderRegion i) = D₂ (H₂.borderRegion i.rev)) ↔
      D₁ (H₁.borderRegion 0) = D₂ (H₂.borderRegion 0) ∧
        ∀ i, H₁.borderClass D₁ i = -H₂.borderClass D₂ i.rev := by
  refine ⟨fun h => ⟨?_, fun i => ?_⟩, fun ⟨h₀, h⟩ i => ?_⟩
  · rw [h, Fin.rev_zero, H₂.borderRegion_last]
  · rw [borderClass_apply, borderClass_apply, h, h, Fin.rev_castSucc, Fin.rev_succ, neg_sub]
  · induction i using Fin.induction with
    | zero => rwa [Fin.rev_zero, H₂.borderRegion_last]
    | succ i ih =>
      have hi := h i
      rw [borderClass_apply, borderClass_apply, ih, Fin.rev_castSucc] at hi
      rw [Fin.rev_succ]
      linarith

end Region

/-! ### The glued `α`-curves -/

section Alpha

variable {H₁ H₂}

/-- A node of `H₁`, an intersection point or the boundary node of an arc, as a node of the glued
`α`-curves. The nodes of the glued curves are the intersection points of the two diagrams and the
boundary nodes of the arcs of each. -/
def glueNodeLeft (w : Point₁ ⊕ Arc) : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc) :=
  Equiv.sumSumSumComm Point₁ Arc Point₂ Arc (.inl w)

/-- A node of `H₂` as a node of the glued `α`-curves. -/
def glueNodeRight (w : Point₂ ⊕ Arc) : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc) :=
  Equiv.sumSumSumComm Point₁ Arc Point₂ Arc (.inr w)

@[simp]
theorem glueNodeLeft_inl (p : Point₁) :
    (glueNodeLeft (.inl p) : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc)) = .inl (.inl p) :=
  (rfl)

@[simp]
theorem glueNodeLeft_inr (a : Arc) :
    (glueNodeLeft (.inr a) : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc)) = .inr (.inl a) :=
  (rfl)

@[simp]
theorem glueNodeRight_inl (p : Point₂) :
    (glueNodeRight (.inl p) : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc)) = .inl (.inr p) :=
  (rfl)

@[simp]
theorem glueNodeRight_inr (a : Arc) :
    (glueNodeRight (.inr a) : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc)) = .inr (.inr a) :=
  (rfl)

variable (H₁ H₂) in
/-- The successors along `H₁` and along `H₂` together, on the nodes of the glued curves: each arc
of either diagram is still closed up through its own boundary node. -/
def pieceAlphaNext : Perm ((Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc)) :=
  (Equiv.sumSumSumComm Point₁ Arc Point₂ Arc).permCongr (Perm.sumCongr H₁.alphaNext H₂.alphaNext)

theorem pieceAlphaNext_glueNodeLeft (w : Point₁ ⊕ Arc) :
    pieceAlphaNext H₁ H₂ (glueNodeLeft w) = glueNodeLeft (H₁.alphaNext w) := by
  simp only [pieceAlphaNext, glueNodeLeft, permCongr_apply, symm_apply_apply,
    Perm.sumCongr_apply, Sum.map_inl]

theorem pieceAlphaNext_glueNodeRight (w : Point₂ ⊕ Arc) :
    pieceAlphaNext H₁ H₂ (glueNodeRight w) = glueNodeRight (H₂.alphaNext w) := by
  simp only [pieceAlphaNext, glueNodeRight, permCongr_apply, symm_apply_apply,
    Perm.sumCongr_apply, Sum.map_inr]

variable (H₁ H₂) in
/-- The successor along the glued `α`-curves, through the boundary nodes: the successor along
`H₁` or `H₂`, after which a step into the boundary node of an arc of one diagram continues at the
boundary node of the same arc of the other. So the boundary node of each diagram is followed by the
first point of its own arc. -/
def glueAlphaNodeNext : Perm ((Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc)) :=
  Perm.sumCongr 1 (Equiv.sumComm Arc Arc) * pieceAlphaNext H₁ H₂

theorem glueAlphaNodeNext_apply (u : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc)) :
    glueAlphaNodeNext H₁ H₂ u = Perm.sumCongr 1 (Equiv.sumComm Arc Arc) (pieceAlphaNext H₁ H₂ u) :=
  Perm.mul_apply _ _ _

theorem glueAlphaNodeNext_glueNodeLeft (w : Point₁ ⊕ Arc) :
    glueAlphaNodeNext H₁ H₂ (glueNodeLeft w) =
      Sum.elim (fun p => .inl (.inl p)) (fun a => .inr (.inr a)) (H₁.alphaNext w) := by
  rw [glueAlphaNodeNext_apply, pieceAlphaNext_glueNodeLeft]
  rcases H₁.alphaNext w with p | a <;> simp

theorem glueAlphaNodeNext_glueNodeRight (w : Point₂ ⊕ Arc) :
    glueAlphaNodeNext H₁ H₂ (glueNodeRight w) =
      Sum.elim (fun p => .inl (.inr p)) (fun a => .inr (.inl a)) (H₂.alphaNext w) := by
  rw [glueAlphaNodeNext_apply, pieceAlphaNext_glueNodeRight]
  rcases H₂.alphaNext w with p | a <;> simp

theorem glueAlphaNodeNext_symm_inl_inl (p : Point₁) :
    (glueAlphaNodeNext H₁ H₂).symm (.inl (.inl p)) = glueNodeLeft (H₁.alphaNext.symm (.inl p)) := by
  rw [Equiv.symm_apply_eq, glueAlphaNodeNext_glueNodeLeft, Equiv.apply_symm_apply]
  simp

theorem glueAlphaNodeNext_symm_inl_inr (p : Point₂) :
    (glueAlphaNodeNext H₁ H₂).symm (.inl (.inr p)) =
      glueNodeRight (H₂.alphaNext.symm (.inl p)) := by
  rw [Equiv.symm_apply_eq, glueAlphaNodeNext_glueNodeRight, Equiv.apply_symm_apply]
  simp

theorem glueAlphaNodeNext_symm_inr_inl (a : Arc) :
    (glueAlphaNodeNext H₁ H₂).symm (.inr (.inl a)) =
      glueNodeRight (H₂.alphaNext.symm (.inr a)) := by
  rw [Equiv.symm_apply_eq, glueAlphaNodeNext_glueNodeRight, Equiv.apply_symm_apply]
  simp

theorem glueAlphaNodeNext_symm_inr_inr (a : Arc) :
    (glueAlphaNodeNext H₁ H₂).symm (.inr (.inr a)) =
      glueNodeLeft (H₁.alphaNext.symm (.inr a)) := by
  rw [Equiv.symm_apply_eq, glueAlphaNodeNext_glueNodeLeft, Equiv.apply_symm_apply]
  simp

variable (H₁ H₂) in
/-- The glued `α`-curve through a node: the glued circle of an arc for the points of the arcs and
their boundary nodes, and the `α`-circle of either diagram otherwise. -/
def glueNodeCurve : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc) → (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc :=
  Sum.elim
    (Sum.elim (BorderedHeegaardIntersectionSystem.glueCurveLeft ∘ H₁.alpha)
      (BorderedHeegaardIntersectionSystem.glueCurveRight ∘ H₂.alpha))
    (fun c => .inr (Sum.elim id id c))

theorem glueNodeCurve_glueNodeLeft (w : Point₁ ⊕ Arc) :
    glueNodeCurve H₁ H₂ (glueNodeLeft w) =
      BorderedHeegaardIntersectionSystem.glueCurveLeft (H₁.alphaCurve w) := by
  rcases w with p | a <;> simp [glueNodeCurve]

theorem glueNodeCurve_glueNodeRight (w : Point₂ ⊕ Arc) :
    glueNodeCurve H₁ H₂ (glueNodeRight w) =
      BorderedHeegaardIntersectionSystem.glueCurveRight (H₂.alphaCurve w) := by
  rcases w with p | a <;> simp [glueNodeCurve]

/-- The nodes on a glued curve are the nodes of `H₁` and of `H₂` on it. -/
theorem setOf_glueNodeCurve_eq (c : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :
    {u | glueNodeCurve H₁ H₂ u = c} =
      glueNodeLeft '' {w | BorderedHeegaardIntersectionSystem.glueCurveLeft (H₁.alphaCurve w) = c} ∪
        glueNodeRight ''
          {w | BorderedHeegaardIntersectionSystem.glueCurveRight (H₂.alphaCurve w) = c} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · intro hu
    rcases u with (p | p) | (a | a)
    · exact .inl ⟨.inl p, by simpa [glueNodeCurve] using hu, rfl⟩
    · exact .inr ⟨.inl p, by simpa [glueNodeCurve] using hu, rfl⟩
    · exact .inl ⟨.inr a, by simpa [glueNodeCurve] using hu, rfl⟩
    · exact .inr ⟨.inr a, by simpa [glueNodeCurve] using hu, rfl⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · rwa [glueNodeCurve_glueNodeLeft]
    · rwa [glueNodeCurve_glueNodeRight]

/-- The successors along the two diagrams keep the glued curve of every node. -/
theorem glueNodeCurve_pieceAlphaNext (u : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc)) :
    glueNodeCurve H₁ H₂ (pieceAlphaNext H₁ H₂ u) = glueNodeCurve H₁ H₂ u := by
  rcases u with (p | p) | (a | a)
  · rw [← glueNodeLeft_inl, pieceAlphaNext_glueNodeLeft, glueNodeCurve_glueNodeLeft,
      glueNodeCurve_glueNodeLeft, alphaCurve_alphaNext]
  · rw [← glueNodeRight_inl, pieceAlphaNext_glueNodeRight, glueNodeCurve_glueNodeRight,
      glueNodeCurve_glueNodeRight, alphaCurve_alphaNext]
  · rw [← glueNodeLeft_inr, pieceAlphaNext_glueNodeLeft, glueNodeCurve_glueNodeLeft,
      glueNodeCurve_glueNodeLeft, alphaCurve_alphaNext]
  · rw [← glueNodeRight_inr, pieceAlphaNext_glueNodeRight, glueNodeCurve_glueNodeRight,
      glueNodeCurve_glueNodeRight, alphaCurve_alphaNext]

/-- The successors along the two diagrams are cycles on the nodes of `H₁` on each glued curve. -/
theorem isCycleOn_pieceAlphaNext_image_glueNodeLeft (c : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :
    (pieceAlphaNext H₁ H₂).IsCycleOn (glueNodeLeft ''
      {w | BorderedHeegaardIntersectionSystem.glueCurveLeft (H₁.alphaCurve w) = c}) := by
  have := ((H₁.alphaNext_isCycleOn_of_injective
    BorderedHeegaardIntersectionSystem.glueCurveLeft_injective c).sumCongr_inl
      H₂.alphaNext).permCongr (Equiv.sumSumSumComm Point₁ Arc Point₂ Arc)
  rwa [Set.image_image] at this

/-- The successors along the two diagrams are cycles on the nodes of `H₂` on each glued curve. -/
theorem isCycleOn_pieceAlphaNext_image_glueNodeRight (c : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :
    (pieceAlphaNext H₁ H₂).IsCycleOn (glueNodeRight ''
      {w | BorderedHeegaardIntersectionSystem.glueCurveRight (H₂.alphaCurve w) = c}) := by
  have := ((H₂.alphaNext_isCycleOn_of_injective
    BorderedHeegaardIntersectionSystem.glueCurveRight_injective c).sumCongr_inr
      H₁.alphaNext).permCongr (Equiv.sumSumSumComm Point₁ Arc Point₂ Arc)
  rwa [Set.image_image] at this

/-- On an `α`-circle of either diagram, which carries no boundary node, the glued successor is the
successor of that diagram. -/
private theorem isCycleOn_glueAlphaNodeNext_inl (c : AlphaCircle₁ ⊕ AlphaCircle₂) :
    (glueAlphaNodeNext H₁ H₂).IsCycleOn {u | glueNodeCurve H₁ H₂ u = .inl c} := by
  have hfix : Set.EqOn (pieceAlphaNext H₁ H₂) (glueAlphaNodeNext H₁ H₂)
      {u | glueNodeCurve H₁ H₂ u = .inl c} := by
    intro u hu
    have hτu : glueNodeCurve H₁ H₂ (pieceAlphaNext H₁ H₂ u) = .inl c :=
      (glueNodeCurve_pieceAlphaNext u).trans hu
    rw [glueAlphaNodeNext_apply]
    rcases h : pieceAlphaNext H₁ H₂ u with p | b
    · simp
    · rw [h] at hτu; simp [glueNodeCurve] at hτu
  refine Perm.IsCycleOn.congr ?_ hfix
  rw [setOf_glueNodeCurve_eq]
  rcases c with c | c
  · have h₂ : {w | BorderedHeegaardIntersectionSystem.glueCurveRight (H₂.alphaCurve w) =
        (.inl (.inl c) : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w => by
        rw [Set.mem_ofPred_eq]; rcases H₂.alphaCurve w with b | b <;> simp
    rw [h₂, Set.image_empty, Set.union_empty]
    exact isCycleOn_pieceAlphaNext_image_glueNodeLeft (.inl (.inl c))
  · have h₁ : {w | BorderedHeegaardIntersectionSystem.glueCurveLeft (H₁.alphaCurve w) =
        (.inl (.inr c) : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w => by
        rw [Set.mem_ofPred_eq]; rcases H₁.alphaCurve w with b | b <;> simp
    rw [h₁, Set.image_empty, Set.empty_union]
    exact isCycleOn_pieceAlphaNext_image_glueNodeRight (.inl (.inr c))

/-- On the glued circle of an arc, the glued successor exchanges the boundary nodes of the arc
after the successors of the two diagrams, which merges the cycles of the arc in `H₁` and in
`H₂`. -/
private theorem isCycleOn_glueAlphaNodeNext_inr [Finite Point₁] [Finite Point₂] (a : Arc) :
    (glueAlphaNodeNext H₁ H₂).IsCycleOn {u | glueNodeCurve H₁ H₂ u = .inr a} := by
  have := H₁.finite_arc
  classical
  rw [setOf_glueNodeCurve_eq]
  have hdisj : Disjoint
      (glueNodeLeft '' {w | BorderedHeegaardIntersectionSystem.glueCurveLeft (H₁.alphaCurve w) =
        (.inr a : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)})
      (glueNodeRight '' {w | BorderedHeegaardIntersectionSystem.glueCurveRight (H₂.alphaCurve w) =
        (.inr a : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, -, rfl⟩ ⟨w', -, hw'⟩
    rcases w with p | a <;> rcases w' with p' | a' <;> simp at hw'
  refine ((isCycleOn_pieceAlphaNext_image_glueNodeLeft (H₂ := H₂) (.inr a)).swap_mul_union
    (isCycleOn_pieceAlphaNext_image_glueNodeRight (H₁ := H₁) (.inr a)) hdisj
    ⟨.inr a, by simp, rfl⟩ ⟨.inr a, by simp, rfl⟩).congr fun u hu => ?_
  rw [← setOf_glueNodeCurve_eq] at hu
  have hτu : glueNodeCurve H₁ H₂ (pieceAlphaNext H₁ H₂ u) = .inr a :=
    (glueNodeCurve_pieceAlphaNext u).trans hu
  rw [Perm.mul_apply, glueAlphaNodeNext_apply]
  rcases h : pieceAlphaNext H₁ H₂ u with (p | p) | (b | b) <;> rw [h] at hτu
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; simp
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; simp
  · obtain rfl : b = a := by simpa [glueNodeCurve] using hτu
    rw [glueNodeLeft_inr, Equiv.swap_apply_left]; simp
  · obtain rfl : b = a := by simpa [glueNodeCurve] using hτu
    rw [glueNodeRight_inr, Equiv.swap_apply_right]; simp

/-- **The glued `α`-curves are cycles.** The successor through the boundary nodes is one cycle on
the nodes of each glued `α`-curve. -/
theorem isCycleOn_glueAlphaNodeNext [Finite Point₁] [Finite Point₂]
    (c : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :
    (glueAlphaNodeNext H₁ H₂).IsCycleOn {u | glueNodeCurve H₁ H₂ u = c} := by
  rcases c with c | a
  exacts [isCycleOn_glueAlphaNodeNext_inl c, isCycleOn_glueAlphaNodeNext_inr a]

end Alpha

/-! ### The labels of the glued segments -/

section Labels

variable {H₁ H₂}

variable (H₁ H₂) in
/-- The glued region to the left of the `α`-segment starting at a node of the glued curves. -/
def glueAlphaLeftNode : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc) → GlueRegion H₁ H₂
  | .inl (.inl p) => glueRegionLeft H₁ H₂ (H₁.alphaLeft (.inl p))
  | .inl (.inr p) => glueRegionRight H₁ H₂ (H₂.alphaLeft (.inl p))
  | .inr (.inl a) => glueRegionLeft H₁ H₂ (H₁.alphaLeft (.inr a))
  | .inr (.inr a) => glueRegionRight H₁ H₂ (H₂.alphaLeft (.inr a))

variable (H₁ H₂) in
/-- The glued region to the right of the `α`-segment starting at a node of the glued curves. -/
def glueAlphaRightNode : (Point₁ ⊕ Point₂) ⊕ (Arc ⊕ Arc) → GlueRegion H₁ H₂
  | .inl (.inl p) => glueRegionLeft H₁ H₂ (H₁.alphaRight (.inl p))
  | .inl (.inr p) => glueRegionRight H₁ H₂ (H₂.alphaRight (.inl p))
  | .inr (.inl a) => glueRegionLeft H₁ H₂ (H₁.alphaRight (.inr a))
  | .inr (.inr a) => glueRegionRight H₁ H₂ (H₂.alphaRight (.inr a))

attribute [simp] glueAlphaLeftNode.eq_1 glueAlphaLeftNode.eq_2 glueAlphaLeftNode.eq_3
  glueAlphaLeftNode.eq_4 glueAlphaRightNode.eq_1 glueAlphaRightNode.eq_2 glueAlphaRightNode.eq_3
  glueAlphaRightNode.eq_4

@[simp]
theorem glueAlphaLeftNode_glueNodeLeft (w : Point₁ ⊕ Arc) :
    glueAlphaLeftNode H₁ H₂ (glueNodeLeft w) = glueRegionLeft H₁ H₂ (H₁.alphaLeft w) := by
  rcases w with p | a <;> rfl

@[simp]
theorem glueAlphaLeftNode_glueNodeRight (w : Point₂ ⊕ Arc) :
    glueAlphaLeftNode H₁ H₂ (glueNodeRight w) = glueRegionRight H₁ H₂ (H₂.alphaLeft w) := by
  rcases w with p | a <;> rfl

@[simp]
theorem glueAlphaRightNode_glueNodeLeft (w : Point₁ ⊕ Arc) :
    glueAlphaRightNode H₁ H₂ (glueNodeLeft w) = glueRegionLeft H₁ H₂ (H₁.alphaRight w) := by
  rcases w with p | a <;> rfl

@[simp]
theorem glueAlphaRightNode_glueNodeRight (w : Point₂ ⊕ Arc) :
    glueAlphaRightNode H₁ H₂ (glueNodeRight w) = glueRegionRight H₁ H₂ (H₂.alphaRight w) := by
  rcases w with p | a <;> rfl

/-- **The regions beside a glued segment.** The segment starting at a boundary node continues the
segment ending there: the terminal segment of an arc of one diagram and the initial segment of the
arc of the other have the same glued regions to their left. -/
theorem glueAlphaLeftNode_inr_eq (hopp : IsOppositeBoundary H₁ H₂) (b : Arc ⊕ Arc) :
    glueAlphaLeftNode H₁ H₂ (.inr b) =
      glueAlphaLeftNode H₁ H₂ ((glueAlphaNodeNext H₁ H₂).symm (.inr b)) := by
  rcases b with a | a
  · simp [glueAlphaNodeNext_symm_inr_inl, H₁.alphaLeft_inr, H₂.alphaLeft_symm_inr,
      glueRegionLeft_borderRegion, hopp (.inr a), Fin.rev_castSucc]
  · simp [glueAlphaNodeNext_symm_inr_inr, H₁.alphaLeft_symm_inr, H₂.alphaLeft_inr,
      glueRegionLeft_borderRegion, hopp (.inl a), Fin.rev_succ]

/-- The same as `TauCeti.BorderedHeegaardRegionSystem.glueAlphaLeftNode_inr_eq` for the regions to
the right. -/
theorem glueAlphaRightNode_inr_eq (hopp : IsOppositeBoundary H₁ H₂) (b : Arc ⊕ Arc) :
    glueAlphaRightNode H₁ H₂ (.inr b) =
      glueAlphaRightNode H₁ H₂ ((glueAlphaNodeNext H₁ H₂).symm (.inr b)) := by
  rcases b with a | a
  · simp [glueAlphaNodeNext_symm_inr_inl, H₁.alphaRight_inr, H₂.alphaRight_symm_inr,
      glueRegionLeft_borderRegion, hopp (.inr a), Fin.rev_succ]
  · simp [glueAlphaNodeNext_symm_inr_inr, H₁.alphaRight_symm_inr, H₂.alphaRight_inr,
      glueRegionLeft_borderRegion, hopp (.inl a), Fin.rev_castSucc]

end Labels

/-! ### The glued diagram -/

section Glue

variable [Finite Point₁] [Finite Point₂]

/-- The successor along the glued `α`-circles: the first return of the successor through the
boundary nodes to the intersection points. -/
noncomputable def glueAlphaNext : Perm (Point₁ ⊕ Point₂) :=
  have := H₁.finite_arc
  (glueAlphaNodeNext H₁ H₂).firstReturnInl

/-- The successor along the glued `α`-circles is the first return of
`TauCeti.BorderedHeegaardRegionSystem.glueAlphaNodeNext` to the intersection points. -/
theorem glueAlphaNext_def [Finite Arc] :
    glueAlphaNext H₁ H₂ = (glueAlphaNodeNext H₁ H₂).firstReturnInl := by
  rw [glueAlphaNext]

variable {H₁ H₂}

/-- Along an `α`-curve of `H₁`, the glued `α`-circle continues as in `H₁` as long as it meets
points of `H₁`. -/
theorem glueAlphaNext_inl_of_alphaNext_eq_inl {p q : Point₁}
    (h : H₁.alphaNext (.inl p) = .inl q) : glueAlphaNext H₁ H₂ (.inl p) = .inl q := by
  have := H₁.finite_arc
  refine (glueAlphaNodeNext H₁ H₂).firstReturnInl_apply_of_apply_inl ?_
  rw [← glueNodeLeft_inl, glueAlphaNodeNext_glueNodeLeft, h]
  simp

/-- Along an `α`-curve of `H₂`, the glued `α`-circle continues as in `H₂` as long as it meets
points of `H₂`. -/
theorem glueAlphaNext_inr_of_alphaNext_eq_inl {p q : Point₂}
    (h : H₂.alphaNext (.inl p) = .inl q) : glueAlphaNext H₁ H₂ (.inr p) = .inr q := by
  have := H₁.finite_arc
  refine (glueAlphaNodeNext H₁ H₂).firstReturnInl_apply_of_apply_inl ?_
  rw [← glueNodeRight_inl, glueAlphaNodeNext_glueNodeRight, h]
  simp

/-- **Crossing the boundary from `H₁` to `H₂`.** From the last point `p` of an arc `a` of `H₁`, the
glued `α`-circle continues at the first point `q` of the arc `a` of `H₂`. -/
theorem glueAlphaNext_inl_of_alphaNext_eq_inr {p : Point₁} {a : Arc} {q : Point₂}
    (h : H₁.alphaNext (.inl p) = .inr a) (h' : H₂.alphaNext (.inr a) = .inl q) :
    glueAlphaNext H₁ H₂ (.inl p) = .inr q := by
  have := H₁.finite_arc
  refine (glueAlphaNodeNext H₁ H₂).firstReturnInl_apply_of_apply_inr (b := .inr a) ?_ ?_
  · rw [← glueNodeLeft_inl, glueAlphaNodeNext_glueNodeLeft, h]
    simp
  · rw [← glueNodeRight_inr, glueAlphaNodeNext_glueNodeRight, h']
    simp

/-- **Crossing the boundary from `H₂` to `H₁`.** From the last point `p` of an arc `a` of `H₂`, the
glued `α`-circle continues at the first point `q` of the arc `a` of `H₁`. -/
theorem glueAlphaNext_inr_of_alphaNext_eq_inr {p : Point₂} {a : Arc} {q : Point₁}
    (h : H₂.alphaNext (.inl p) = .inr a) (h' : H₁.alphaNext (.inr a) = .inl q) :
    glueAlphaNext H₁ H₂ (.inr p) = .inl q := by
  have := H₁.finite_arc
  refine (glueAlphaNodeNext H₁ H₂).firstReturnInl_apply_of_apply_inr (b := .inl a) ?_ ?_
  · rw [← glueNodeRight_inl, glueAlphaNodeNext_glueNodeRight, h]
    simp
  · rw [← glueNodeLeft_inr, glueAlphaNodeNext_glueNodeLeft, h']
    simp

/-- The first-return predecessor along the glued `α`-circles has the regions of the predecessor
through the boundary nodes beside its segment. -/
theorem glueAlphaLeftNode_glueAlphaNext_symm (hopp : IsOppositeBoundary H₁ H₂)
    (x : Point₁ ⊕ Point₂) :
    glueAlphaLeftNode H₁ H₂ (.inl ((glueAlphaNext H₁ H₂).symm x)) =
      glueAlphaLeftNode H₁ H₂ ((glueAlphaNodeNext H₁ H₂).symm (.inl x)) := by
  have := H₁.finite_arc
  refine (glueAlphaNodeNext H₁ H₂).apply_inl_firstReturnInl_symm (fun u b hu => ?_) x
  rw [glueAlphaLeftNode_inr_eq hopp, ← hu, Equiv.symm_apply_apply]

theorem glueAlphaRightNode_glueAlphaNext_symm (hopp : IsOppositeBoundary H₁ H₂)
    (x : Point₁ ⊕ Point₂) :
    glueAlphaRightNode H₁ H₂ (.inl ((glueAlphaNext H₁ H₂).symm x)) =
      glueAlphaRightNode H₁ H₂ ((glueAlphaNodeNext H₁ H₂).symm (.inl x)) := by
  have := H₁.finite_arc
  refine (glueAlphaNodeNext H₁ H₂).apply_inl_firstReturnInl_symm (fun u b hu => ?_) x
  rw [glueAlphaRightNode_inr_eq hopp, ← hu, Equiv.symm_apply_apply]

/-- The glued regions around each intersection point are those of the diagram containing it. -/
theorem isCrossingCompatible_glueAlphaNext (hopp : IsOppositeBoundary H₁ H₂)
    (x : Point₁ ⊕ Point₂) :
    HeegaardRegionSystem.IsCrossingCompatible (glueAlphaNext H₁ H₂)
      (fun x => glueAlphaLeftNode H₁ H₂ (.inl x)) (fun x => glueAlphaRightNode H₁ H₂ (.inl x))
      (Perm.sumCongr H₁.betaNext H₂.betaNext)
      (Sum.elim (glueRegionLeft H₁ H₂ ∘ H₁.betaLeft) (glueRegionRight H₁ H₂ ∘ H₂.betaLeft))
      (Sum.elim (glueRegionLeft H₁ H₂ ∘ H₁.betaRight) (glueRegionRight H₁ H₂ ∘ H₂.betaRight))
      x x := by
  rw [HeegaardRegionSystem.isCrossingCompatible_iff, glueAlphaLeftNode_glueAlphaNext_symm hopp,
    glueAlphaRightNode_glueAlphaNext_symm hopp]
  rcases x with p | p
  · rcases HeegaardRegionSystem.isCrossingCompatible_iff.mp (H₁.crossingCompatible p) with h | h <;>
      simp [glueAlphaNodeNext_symm_inl_inl, h]
  · rcases HeegaardRegionSystem.isCrossingCompatible_iff.mp (H₂.crossingCompatible p) with h | h <;>
      simp [glueAlphaNodeNext_symm_inl_inr, h]

end Glue

/-! ### The closed diagram -/

section Closed

variable {H₁ H₂} [Fintype Point₁] [Fintype Point₂]
  (e : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc ≃ Fin (g₁ + g₂))

/-- The glued successor is one cycle on the intersection points of each glued `α`-circle. -/
theorem isCycleOn_glueAlphaNext (i : Fin (g₁ + g₂)) :
    (glueAlphaNext H₁ H₂).IsCycleOn {x | (BorderedHeegaardIntersectionSystem.glue
      H₁.toBorderedHeegaardIntersectionSystem H₂.toBorderedHeegaardIntersectionSystem e).alpha x =
        i} := by
  have := H₁.finite_arc
  have hset : {x | (BorderedHeegaardIntersectionSystem.glue
      H₁.toBorderedHeegaardIntersectionSystem H₂.toBorderedHeegaardIntersectionSystem e).alpha x =
        i} = Sum.inl ⁻¹' {u | glueNodeCurve H₁ H₂ u = e.symm i} := by
    ext x
    rcases x with p | p <;> simp [glueNodeCurve, Equiv.eq_symm_apply]
  rw [hset]
  exact (isCycleOn_glueAlphaNodeNext (e.symm i)).firstReturnInl

/-- The successors along the `β`-circles of the two diagrams are one cycle on the intersection
points of each `β`-circle of the glued diagram. -/
theorem isCycleOn_sumCongr_betaNext (j : Fin (g₁ + g₂)) :
    (Perm.sumCongr H₁.betaNext H₂.betaNext).IsCycleOn {x | (BorderedHeegaardIntersectionSystem.glue
      H₁.toBorderedHeegaardIntersectionSystem H₂.toBorderedHeegaardIntersectionSystem e).beta x =
        j} := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · convert (H₁.betaNext_isCycleOn j).sumCongr_inl H₂.betaNext using 1
    ext q
    simp only [Set.mem_ofPred_eq, BorderedHeegaardIntersectionSystem.glue_beta_apply,
      BorderedHeegaardIntersectionSystem.glueBeta_eq_castAdd_iff, Set.mem_image]
    exact ⟨fun ⟨p, hq, hp⟩ => ⟨p, hp, hq.symm⟩, fun ⟨p, hp, hq⟩ => ⟨p, hq.symm, hp⟩⟩
  · convert (H₂.betaNext_isCycleOn j).sumCongr_inr H₁.betaNext using 1
    ext q
    simp only [Set.mem_ofPred_eq, BorderedHeegaardIntersectionSystem.glue_beta_apply,
      BorderedHeegaardIntersectionSystem.glueBeta_eq_natAdd_iff, Set.mem_image]
    exact ⟨fun ⟨p, hq, hp⟩ => ⟨p, hp, hq.symm⟩, fun ⟨p, hp, hq⟩ => ⟨p, hq.symm, hp⟩⟩

omit [Fintype Point₁] [Fintype Point₂] in
/-- When the regions of both diagrams lie beside segments starting at intersection points, so do
the glued regions. -/
theorem exists_point_beside_glueRegion (h₁ : H₁.IsPointCovered) (h₂ : H₂.IsPointCovered)
    (x : GlueRegion H₁ H₂) :
    ∃ q : Point₁ ⊕ Point₂, glueAlphaLeftNode H₁ H₂ (.inl q) = x ∨
      glueAlphaRightNode H₁ H₂ (.inl q) = x ∨
      Sum.elim (glueRegionLeft H₁ H₂ ∘ H₁.betaLeft) (glueRegionRight H₁ H₂ ∘ H₂.betaLeft) q = x ∨
      Sum.elim (glueRegionLeft H₁ H₂ ∘ H₁.betaRight) (glueRegionRight H₁ H₂ ∘ H₂.betaRight) q =
        x := by
  rcases exists_glueRegionLeft_or_exists_glueRegionRight H₁ H₂ x with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · obtain ⟨p, hp⟩ := h₁ r
    refine ⟨.inl p, ?_⟩
    rw [← glueNodeLeft_inl, glueAlphaLeftNode_glueNodeLeft, glueAlphaRightNode_glueNodeLeft]
    rcases hp with hp | hp | hp | hp <;> simp [hp]
  · obtain ⟨p, hp⟩ := h₂ r
    refine ⟨.inr p, ?_⟩
    rw [← glueNodeRight_inl, glueAlphaLeftNode_glueNodeRight, glueAlphaRightNode_glueNodeRight]
    rcases hp with hp | hp | hp | hp <;> simp [hp]

variable (H₁ H₂)

/-- **The closed diagram `H₁ ∪ H₂`** obtained by gluing a bordered diagram `H₁` with boundary `Z`
to a bordered diagram `H₂` with boundary `-Z`. Its intersection data are those of
`TauCeti.BorderedHeegaardIntersectionSystem.glue`, with the `α`-circles numbered by `e`. Its
`α`-circles run along the arcs of `H₁` and then of `H₂`
(`TauCeti.BorderedHeegaardRegionSystem.glueAlphaNext`), its `β`-circles are those of the two
diagrams, its regions are the glued regions, and its basepoint lies in the region of the basepoint
of `H₁` and of `H₂`. -/
@[expose] noncomputable def glue (hopp : IsOppositeBoundary H₁ H₂) (h₁ : H₁.IsPointCovered)
    (h₂ : H₂.IsPointCovered) :
    HeegaardRegionSystem (g₁ + g₂) (Point₁ ⊕ Point₂) (GlueRegion H₁ H₂) Unit where
  toHeegaardIntersectionSystem :=
    BorderedHeegaardIntersectionSystem.glue H₁.toBorderedHeegaardIntersectionSystem
      H₂.toBorderedHeegaardIntersectionSystem e
  alphaNext := glueAlphaNext H₁ H₂
  alphaNext_isCycleOn := isCycleOn_glueAlphaNext e
  betaNext := Perm.sumCongr H₁.betaNext H₂.betaNext
  betaNext_isCycleOn := isCycleOn_sumCongr_betaNext e
  alphaLeft x := glueAlphaLeftNode H₁ H₂ (.inl x)
  alphaRight x := glueAlphaRightNode H₁ H₂ (.inl x)
  betaLeft := Sum.elim (glueRegionLeft H₁ H₂ ∘ H₁.betaLeft) (glueRegionRight H₁ H₂ ∘ H₂.betaLeft)
  betaRight :=
    Sum.elim (glueRegionLeft H₁ H₂ ∘ H₁.betaRight) (glueRegionRight H₁ H₂ ∘ H₂.betaRight)
  regionNonempty := ⟨glueRegionLeft H₁ H₂ (H₁.borderRegion 0)⟩
  crossingCompatible := isCrossingCompatible_glueAlphaNext hopp
  regionCovered x := by
    obtain ⟨q, hq⟩ := exists_point_beside_glueRegion h₁ h₂ x
    exact .inl ⟨q, hq⟩
  basepoint _ := glueRegionLeft H₁ H₂ (H₁.borderRegion 0)

variable {H₁ H₂ e} {hopp : IsOppositeBoundary H₁ H₂} {h₁ : H₁.IsPointCovered}
  {h₂ : H₂.IsPointCovered}

@[simp]
theorem glue_toHeegaardIntersectionSystem :
    (glue H₁ H₂ e hopp h₁ h₂).toHeegaardIntersectionSystem =
      BorderedHeegaardIntersectionSystem.glue H₁.toBorderedHeegaardIntersectionSystem
        H₂.toBorderedHeegaardIntersectionSystem e :=
  (rfl)

@[simp]
theorem glue_alphaNext : (glue H₁ H₂ e hopp h₁ h₂).alphaNext = glueAlphaNext H₁ H₂ :=
  (rfl)

@[simp]
theorem glue_betaNext :
    (glue H₁ H₂ e hopp h₁ h₂).betaNext = Perm.sumCongr H₁.betaNext H₂.betaNext :=
  (rfl)

@[simp]
theorem glue_alphaLeft (x : Point₁ ⊕ Point₂) :
    (glue H₁ H₂ e hopp h₁ h₂).alphaLeft x = glueAlphaLeftNode H₁ H₂ (.inl x) :=
  (rfl)

@[simp]
theorem glue_alphaRight (x : Point₁ ⊕ Point₂) :
    (glue H₁ H₂ e hopp h₁ h₂).alphaRight x = glueAlphaRightNode H₁ H₂ (.inl x) :=
  (rfl)

@[simp]
theorem glue_betaLeft_inl (p : Point₁) :
    (glue H₁ H₂ e hopp h₁ h₂).betaLeft (.inl p) = glueRegionLeft H₁ H₂ (H₁.betaLeft p) :=
  (rfl)

@[simp]
theorem glue_betaLeft_inr (p : Point₂) :
    (glue H₁ H₂ e hopp h₁ h₂).betaLeft (.inr p) = glueRegionRight H₁ H₂ (H₂.betaLeft p) :=
  (rfl)

@[simp]
theorem glue_betaRight_inl (p : Point₁) :
    (glue H₁ H₂ e hopp h₁ h₂).betaRight (.inl p) = glueRegionLeft H₁ H₂ (H₁.betaRight p) :=
  (rfl)

@[simp]
theorem glue_betaRight_inr (p : Point₂) :
    (glue H₁ H₂ e hopp h₁ h₂).betaRight (.inr p) = glueRegionRight H₁ H₂ (H₂.betaRight p) :=
  (rfl)

@[simp]
theorem glue_basepoint (z : Unit) :
    (glue H₁ H₂ e hopp h₁ h₂).basepoint z = glueRegionLeft H₁ H₂ (H₁.borderRegion 0) :=
  (rfl)

end Closed

/-! ### Periodic domains of the glued diagram -/

section Domains

variable {H₁ H₂} [Fintype Point₁] [Fintype Point₂]
  {e : (AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc ≃ Fin (g₁ + g₂)} {hopp : IsOppositeBoundary H₁ H₂}
  {h₁ : H₁.IsPointCovered} {h₂ : H₂.IsPointCovered}

/-- At an intersection point of `H₁`, the boundary of the `α`-part of the boundary of a glued
domain is that of its restriction to `H₁`. -/
theorem glue_alphaArcBoundary_alphaBoundary_inl (D : GlueRegion H₁ H₂ → ℤ) (p : Point₁) :
    (glue H₁ H₂ e hopp h₁ h₂).alphaArcBoundary ((glue H₁ H₂ e hopp h₁ h₂).alphaBoundary D)
        (.inl p) =
      H₁.alphaArcBoundary (H₁.alphaBoundary (D ∘ glueRegionLeft H₁ H₂)) (.inl p) := by
  simp [HeegaardRegionSystem.alphaArcBoundary_apply, HeegaardRegionSystem.alphaBoundary_apply,
    glueAlphaLeftNode_glueAlphaNext_symm hopp, glueAlphaRightNode_glueAlphaNext_symm hopp,
    glueAlphaNodeNext_symm_inl_inl]

/-- At an intersection point of `H₂`, the boundary of the `α`-part of the boundary of a glued
domain is that of its restriction to `H₂`. -/
theorem glue_alphaArcBoundary_alphaBoundary_inr (D : GlueRegion H₁ H₂ → ℤ) (p : Point₂) :
    (glue H₁ H₂ e hopp h₁ h₂).alphaArcBoundary ((glue H₁ H₂ e hopp h₁ h₂).alphaBoundary D)
        (.inr p) =
      H₂.alphaArcBoundary (H₂.alphaBoundary (D ∘ glueRegionRight H₁ H₂)) (.inl p) := by
  simp [HeegaardRegionSystem.alphaArcBoundary_apply, HeegaardRegionSystem.alphaBoundary_apply,
    glueAlphaLeftNode_glueAlphaNext_symm hopp, glueAlphaRightNode_glueAlphaNext_symm hopp,
    glueAlphaNodeNext_symm_inl_inr]

/-- At an intersection point of `H₁`, the boundary of the `β`-part of the boundary of a glued
domain is that of its restriction to `H₁`. -/
theorem glue_betaArcBoundary_betaBoundary_inl (D : GlueRegion H₁ H₂ → ℤ) (p : Point₁) :
    (glue H₁ H₂ e hopp h₁ h₂).betaArcBoundary ((glue H₁ H₂ e hopp h₁ h₂).betaBoundary D)
        (.inl p) =
      H₁.betaArcBoundary (H₁.betaBoundary (D ∘ glueRegionLeft H₁ H₂)) p := by
  simp [HeegaardRegionSystem.betaArcBoundary_apply, HeegaardRegionSystem.betaBoundary_apply]

/-- At an intersection point of `H₂`, the boundary of the `β`-part of the boundary of a glued
domain is that of its restriction to `H₂`. -/
theorem glue_betaArcBoundary_betaBoundary_inr (D : GlueRegion H₁ H₂ → ℤ) (p : Point₂) :
    (glue H₁ H₂ e hopp h₁ h₂).betaArcBoundary ((glue H₁ H₂ e hopp h₁ h₂).betaBoundary D)
        (.inr p) =
      H₂.betaArcBoundary (H₂.betaBoundary (D ∘ glueRegionRight H₁ H₂)) p := by
  simp [HeegaardRegionSystem.betaArcBoundary_apply, HeegaardRegionSystem.betaBoundary_apply]

/-- **The periodic domains of the glued diagram.** A domain of `H₁ ∪ H₂` is periodic exactly when
its restrictions to `H₁` and to `H₂` are periodic domains of the two bordered diagrams. -/
theorem mem_periodicDomains_glue_iff {D : GlueRegion H₁ H₂ → ℤ} :
    D ∈ (glue H₁ H₂ e hopp h₁ h₂).periodicDomains ↔
      D ∘ glueRegionLeft H₁ H₂ ∈ H₁.periodicDomains ∧
        D ∘ glueRegionRight H₁ H₂ ∈ H₂.periodicDomains := by
  simp only [HeegaardRegionSystem.mem_periodicDomains_iff, mem_periodicDomains_iff,
    H₁.alphaArcBoundary_eq_zero_iff_forall_inl, H₂.alphaArcBoundary_eq_zero_iff_forall_inl,
    funext_iff, Pi.zero_apply, Sum.forall, glue_alphaArcBoundary_alphaBoundary_inl,
    glue_alphaArcBoundary_alphaBoundary_inr, glue_betaArcBoundary_betaBoundary_inl,
    glue_betaArcBoundary_betaBoundary_inr, Function.comp_apply]
  simp only [glue_basepoint, ← glueRegionLeft_borderRegion_zero, forall_const]
  tauto

/-- At an intersection point of `H₁`, the `0`-chain of a generator of the glued diagram is that of
the generator of `H₁` cut out of it. The intersection data of the glued diagram are by definition
those of `TauCeti.BorderedHeegaardIntersectionSystem.glue` (`glue_toHeegaardIntersectionSystem`),
so this is `TauCeti.BorderedHeegaardIntersectionSystem.glue_generatorChain_inl`. -/
theorem glue_generatorChain_inl (x : (glue H₁ H₂ e hopp h₁ h₂).Generator) (p : Point₁) :
    (glue H₁ H₂ e hopp h₁ h₂).generatorChain x (.inl p) =
      H₁.generatorChain (BorderedHeegaardIntersectionSystem.glueLeft e x) p :=
  BorderedHeegaardIntersectionSystem.glue_generatorChain_inl e x p

/-- At an intersection point of `H₂`, the `0`-chain of a generator of the glued diagram is that of
the generator of `H₂` cut out of it. The intersection data of the glued diagram are by definition
those of `TauCeti.BorderedHeegaardIntersectionSystem.glue` (`glue_toHeegaardIntersectionSystem`),
so this is `TauCeti.BorderedHeegaardIntersectionSystem.glue_generatorChain_inr`. -/
theorem glue_generatorChain_inr (x : (glue H₁ H₂ e hopp h₁ h₂).Generator) (p : Point₂) :
    (glue H₁ H₂ e hopp h₁ h₂).generatorChain x (.inr p) =
      H₂.generatorChain (BorderedHeegaardIntersectionSystem.glueRight e x) p :=
  BorderedHeegaardIntersectionSystem.glue_generatorChain_inr e x p

/-- **Domains between generators of the glued diagram.** A domain of `H₁ ∪ H₂` connects `x` to `y`
exactly when its restrictions to `H₁` and to `H₂` connect the generators cut out of `x` and `y`. -/
theorem isDomainBetween_glue_iff {x y : (glue H₁ H₂ e hopp h₁ h₂).Generator}
    {D : GlueRegion H₁ H₂ → ℤ} :
    (glue H₁ H₂ e hopp h₁ h₂).IsDomainBetween x y D ↔
      H₁.IsDomainBetween (BorderedHeegaardIntersectionSystem.glueLeft e x)
          (BorderedHeegaardIntersectionSystem.glueLeft e y) (D ∘ glueRegionLeft H₁ H₂) ∧
        H₂.IsDomainBetween (BorderedHeegaardIntersectionSystem.glueRight e x)
          (BorderedHeegaardIntersectionSystem.glueRight e y) (D ∘ glueRegionRight H₁ H₂) := by
  simp only [HeegaardRegionSystem.isDomainBetween_iff, isDomainBetween_iff, funext_iff,
    Sum.forall, Pi.sub_apply, glue_alphaArcBoundary_alphaBoundary_inl,
    glue_alphaArcBoundary_alphaBoundary_inr, glue_betaArcBoundary_betaBoundary_inl,
    glue_betaArcBoundary_betaBoundary_inr, glue_generatorChain_inl, glue_generatorChain_inr]
  tauto

/-- **Domains of the glued diagram as pairs of bordered domains.** A domain `D₁` of `H₁` and a
domain `D₂` of `H₂` are the restrictions of a domain of `H₁ ∪ H₂` connecting `x` to `y` exactly when
they connect the generators cut out of `x` and `y`, have the same multiplicity at the basepoint, and
have opposite border classes. Such a domain of `H₁ ∪ H₂` is unique (`funext_glueRegion`). -/
theorem exists_isDomainBetween_glue_iff {x y : (glue H₁ H₂ e hopp h₁ h₂).Generator}
    {D₁ : Region₁ → ℤ} {D₂ : Region₂ → ℤ} :
    (∃ D, (glue H₁ H₂ e hopp h₁ h₂).IsDomainBetween x y D ∧ D ∘ glueRegionLeft H₁ H₂ = D₁ ∧
        D ∘ glueRegionRight H₁ H₂ = D₂) ↔
      H₁.IsDomainBetween (BorderedHeegaardIntersectionSystem.glueLeft e x)
          (BorderedHeegaardIntersectionSystem.glueLeft e y) D₁ ∧
        H₂.IsDomainBetween (BorderedHeegaardIntersectionSystem.glueRight e x)
          (BorderedHeegaardIntersectionSystem.glueRight e y) D₂ ∧
        D₁ (H₁.borderRegion 0) = D₂ (H₂.borderRegion 0) ∧
        ∀ i, H₁.borderClass D₁ i = -H₂.borderClass D₂ i.rev := by
  rw [← forall_apply_borderRegion_eq_apply_borderRegion_rev_iff,
    ← exists_comp_glueRegionLeft_eq_and_comp_glueRegionRight_eq_iff]
  constructor
  · rintro ⟨D, hD, rfl, rfl⟩
    exact ⟨isDomainBetween_glue_iff.mp hD |>.1, isDomainBetween_glue_iff.mp hD |>.2, D, rfl, rfl⟩
  · rintro ⟨hD₁, hD₂, D, rfl, rfl⟩
    exact ⟨D, isDomainBetween_glue_iff.mpr ⟨hD₁, hD₂⟩, rfl, rfl⟩

variable (e hopp h₁ h₂) in
/-- **The domains between two generators of the glued diagram** are the pairs of domains of `H₁`
and of `H₂` between the generators cut out of them, with the same multiplicity at the basepoint and
opposite border classes. A domain of `H₁ ∪ H₂` goes to its two restrictions. -/
def glueDomainEquiv (x y : (glue H₁ H₂ e hopp h₁ h₂).Generator) :
    {D : GlueRegion H₁ H₂ → ℤ // (glue H₁ H₂ e hopp h₁ h₂).IsDomainBetween x y D} ≃
      {D : (Region₁ → ℤ) × (Region₂ → ℤ) //
        H₁.IsDomainBetween (BorderedHeegaardIntersectionSystem.glueLeft e x)
            (BorderedHeegaardIntersectionSystem.glueLeft e y) D.1 ∧
          H₂.IsDomainBetween (BorderedHeegaardIntersectionSystem.glueRight e x)
            (BorderedHeegaardIntersectionSystem.glueRight e y) D.2 ∧
          D.1 (H₁.borderRegion 0) = D.2 (H₂.borderRegion 0) ∧
          ∀ i, H₁.borderClass D.1 i = -H₂.borderClass D.2 i.rev} where
  toFun D := ⟨(D.val ∘ glueRegionLeft H₁ H₂, D.val ∘ glueRegionRight H₁ H₂),
    exists_isDomainBetween_glue_iff.mp ⟨D.val, D.property, rfl, rfl⟩⟩
  invFun D := ⟨GlueRegion.lift H₁ H₂ D.val.1 D.val.2
      (forall_apply_borderRegion_eq_apply_borderRegion_rev_iff.mpr D.property.2.2),
    isDomainBetween_glue_iff.mpr ⟨D.property.1, D.property.2.1⟩⟩
  left_inv _ := Subtype.ext (funext_glueRegion H₁ H₂ (fun _ => rfl) fun _ => rfl)
  right_inv _ := rfl

@[simp]
theorem coe_glueDomainEquiv_apply {x y : (glue H₁ H₂ e hopp h₁ h₂).Generator}
    (D : {D : GlueRegion H₁ H₂ → ℤ // (glue H₁ H₂ e hopp h₁ h₂).IsDomainBetween x y D}) :
    (glueDomainEquiv e hopp h₁ h₂ x y D : (Region₁ → ℤ) × (Region₂ → ℤ)) =
      (D.val ∘ glueRegionLeft H₁ H₂, D.val ∘ glueRegionRight H₁ H₂) :=
  (rfl)

@[simp]
theorem glueDomainEquiv_symm_apply_glueRegionLeft {x y : (glue H₁ H₂ e hopp h₁ h₂).Generator}
    (D : _) (r : Region₁) :
    ((glueDomainEquiv e hopp h₁ h₂ x y).symm D : GlueRegion H₁ H₂ → ℤ) (glueRegionLeft H₁ H₂ r) =
      D.val.1 r :=
  (rfl)

@[simp]
theorem glueDomainEquiv_symm_apply_glueRegionRight {x y : (glue H₁ H₂ e hopp h₁ h₂).Generator}
    (D : _) (r : Region₂) :
    ((glueDomainEquiv e hopp h₁ h₂ x y).symm D : GlueRegion H₁ H₂ → ℤ) (glueRegionRight H₁ H₂ r) =
      D.val.2 r :=
  (rfl)

/-- **Lipshitz–Ozsváth–Thurston, Lemma 4.33.** Gluing a provincially admissible bordered diagram
`H₁` to an admissible one `H₂` gives a weakly admissible closed diagram. -/
theorem weaklyAdmissible_glue_of_provinciallyAdmissible_of_admissible
    (hA₁ : H₁.ProvinciallyAdmissible) (hA₂ : H₂.Admissible) :
    (glue H₁ H₂ e hopp h₁ h₂).WeaklyAdmissible := by
  rw [HeegaardRegionSystem.weaklyAdmissible_iff]
  intro P hP hnn
  obtain ⟨hP₁, hP₂⟩ := mem_periodicDomains_glue_iff.mp hP
  have hz₂ : P ∘ glueRegionRight H₁ H₂ = 0 := H₂.admissible_iff.mp hA₂ _ hP₂ fun r => hnn _
  have hz₁ : P ∘ glueRegionLeft H₁ H₂ = 0 :=
    hA₁.eq_zero_of_forall_borderRegion hP₁ (fun r => hnn _) fun i => by
      rw [Function.comp_apply, glueRegionLeft_borderRegion]
      exact congrFun hz₂ _
  exact funext_glueRegion H₁ H₂ (fun r => congrFun hz₁ r) (fun r => congrFun hz₂ r)

/-- **Lipshitz–Ozsváth–Thurston, Lemma 4.33**, with the roles exchanged: gluing an admissible
bordered diagram `H₁` to a provincially admissible one `H₂` gives a weakly admissible closed
diagram. -/
theorem weaklyAdmissible_glue_of_admissible_of_provinciallyAdmissible
    (hA₁ : H₁.Admissible) (hA₂ : H₂.ProvinciallyAdmissible) :
    (glue H₁ H₂ e hopp h₁ h₂).WeaklyAdmissible := by
  rw [HeegaardRegionSystem.weaklyAdmissible_iff]
  intro P hP hnn
  obtain ⟨hP₁, hP₂⟩ := mem_periodicDomains_glue_iff.mp hP
  have hz₁ : P ∘ glueRegionLeft H₁ H₂ = 0 := H₁.admissible_iff.mp hA₁ _ hP₁ fun r => hnn _
  have hz₂ : P ∘ glueRegionRight H₁ H₂ = 0 :=
    hA₂.eq_zero_of_forall_borderRegion hP₂ (fun r => hnn _) fun i => by
      rw [Function.comp_apply, ← Fin.rev_rev i, ← glueRegionLeft_borderRegion]
      exact congrFun hz₁ _
  exact funext_glueRegion H₁ H₂ (fun r => congrFun hz₁ r) (fun r => congrFun hz₂ r)

end Domains


end BorderedHeegaardRegionSystem

end TauCeti
