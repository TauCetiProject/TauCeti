/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AddBasepoint
public import TauCeti.LowDimTopology.Heegaard.Iso

/-!
# Removing a basepoint from a Heegaard diagram

Adding a basepoint (`TauCeti.HeegaardRegionSystem.addBasepoint`) draws, inside a region `R₀`, a
small `α`-circle and a small `β`-circle meeting in two points, and puts the new basepoint in the
lens enclosed by both circles. This file constructs the inverse move: it recognizes this local
picture in a Heegaard diagram and removes it.

**Basepoint discs.** A basepoint disc in a diagram with `n + 1` curves of each family
(`TauCeti.HeegaardRegionSystem.BasepointDisc`) records the configuration left by adding a
basepoint, with the labels of `TauCeti.HeegaardRegionSystem.addBasepoint`:

* the last `α`-curve and the last `β`-curve meet each other in two points, `discPoint 0` and
  `discPoint 1`, and meet no other curve;
* the arcs of the two circles separate the `α`-crescent `discRegion 0`, the `β`-crescent
  `discRegion 1`, the lens `discRegion 2` and the surrounding region `outerRegion`, the two circles
  being oriented as the boundaries of the discs they bound;
* the three disc regions meet no other arc, and contain no basepoint except `discBasepoint`, which
  lies in the lens;
* the surrounding region meets another arc, unless the two circles are all there is.

The sides of the `α`-arcs and of the `β`-arc starting at `discPoint 0` are required; the sides of
the two other `β`-arcs follow from the crossing conditions
(`TauCeti.HeegaardRegionSystem.BasepointDisc.betaLeft_discPoint_one` and its companions). The last
condition is exactly what the region system obtained by erasing the disc needs, since a region of
a system with intersection points must meet an arc.

**Removal.** Erasing the two circles, their two points, the three disc regions and the basepoint
in the lens gives a region system with `n` curves of each family
(`TauCeti.HeegaardRegionSystem.BasepointDisc.removeBasepoint`), and adding a basepoint back in the
surrounding region recovers the diagram: the two are isomorphic
(`TauCeti.HeegaardRegionSystem.BasepointDisc.iso`), by the bijections sending the old points,
regions and basepoints to themselves and the new ones to those of the disc. Conversely, the disc
created by adding a basepoint is a basepoint disc
(`TauCeti.HeegaardRegionSystem.addBasepointDisc`), whose removal gives back the original diagram up
to isomorphism (`TauCeti.HeegaardRegionSystem.isoRemoveBasepointAddBasepointDisc`). So every
diagram with a basepoint disc is obtained by adding a basepoint, up to isomorphism, every diagram
obtained by adding a basepoint has one, and removal undoes addition up to isomorphism.

**The hat complex.** When the surrounding region contains another basepoint, the hat complex of a
diagram with a basepoint disc is therefore the hat complex of the diagram with the disc removed,
tensored with the two-dimensional space `W` with zero differential
(`TauCeti.HeegaardRegionSystem.BasepointDisc.hatDifferential_comp_hatChainEquiv`). The Euler
characteristics of the regions are those of the diagram with the disc removed, with the Euler
characteristic of the surrounding region lowered by one, since it loses an open disc, and the
three disc regions being discs.

## Main definitions

* `TauCeti.HeegaardRegionSystem.BasepointDisc`: a basepoint disc in a Heegaard diagram.
* `TauCeti.HeegaardRegionSystem.BasepointDisc.removeBasepoint`: the diagram with the disc removed.
* `TauCeti.HeegaardRegionSystem.BasepointDisc.iso`: adding a basepoint back recovers the diagram.
* `TauCeti.HeegaardRegionSystem.addBasepointDisc`: the basepoint disc created by adding a
  basepoint.
* `TauCeti.HeegaardRegionSystem.isoRemoveBasepointAddBasepointDisc`: removing it recovers the
  original diagram.
* `TauCeti.HeegaardRegionSystem.BasepointDisc.hatChainEquiv`: the identification of the hat chain
  group with that of the diagram with the disc removed, tensored with `W`.

## Main results

* `TauCeti.HeegaardRegionSystem.BasepointDisc.alphaNext_discPoint_zero` and its companions: the
  two points of the disc follow each other along both circles.
* `TauCeti.HeegaardRegionSystem.BasepointDisc.hatDifferential_comp_hatChainEquiv`: the hat
  differential of a diagram with a basepoint disc is `∂ ⊗ 1` on `CF̂ ⊗ W`, where `∂` is the hat
  differential of the diagram with the disc removed.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.5 (stabilizations of type `b`, which add a basepoint, and their inverses).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

open scoped TensorProduct

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}

section Disc

variable (H : HeegaardRegionSystem (n + 1) Point Region Basepoint)

/-- A basepoint disc in a Heegaard diagram with `n + 1` curves of each family: the local picture
left by adding a basepoint (`TauCeti.HeegaardRegionSystem.addBasepoint`). The last `α`-curve and
the last `β`-curve meet each other in the two points `discPoint 0` and `discPoint 1` and no other
curve. Oriented as the boundaries of the discs they bound, they separate the `α`-crescent
`discRegion 0`, the `β`-crescent `discRegion 1` and the lens `discRegion 2` from the surrounding
region `outerRegion`. The three disc regions meet no other arc, and the only basepoint they
contain is `discBasepoint`, in the lens. The surrounding region meets an arc of another curve,
unless the two circles are all there is. -/
structure BasepointDisc where
  /-- The two intersection points of the last `α`-curve and the last `β`-curve. -/
  discPoint : Fin 2 ↪ Point
  /-- The `α`-crescent, the `β`-crescent and the lens. -/
  discRegion : Fin 3 ↪ Region
  /-- The region surrounding the two circles. -/
  outerRegion : Region
  /-- The basepoint in the lens. -/
  discBasepoint : Basepoint
  alpha_eq_last_iff (p : Point) : H.alpha p = Fin.last n ↔ p ∈ Set.range discPoint
  beta_eq_last_iff (p : Point) : H.beta p = Fin.last n ↔ p ∈ Set.range discPoint
  alphaLeft_discPoint_zero : H.alphaLeft (discPoint 0) = discRegion 0
  alphaRight_discPoint_zero : H.alphaRight (discPoint 0) = outerRegion
  alphaLeft_discPoint_one : H.alphaLeft (discPoint 1) = discRegion 2
  alphaRight_discPoint_one : H.alphaRight (discPoint 1) = discRegion 1
  betaLeft_discPoint_zero : H.betaLeft (discPoint 0) = discRegion 2
  outerRegion_notMem : outerRegion ∉ Set.range discRegion
  alphaLeft_notMem {p : Point} : p ∉ Set.range discPoint → H.alphaLeft p ∉ Set.range discRegion
  alphaRight_notMem {p : Point} : p ∉ Set.range discPoint → H.alphaRight p ∉ Set.range discRegion
  basepoint_discBasepoint : H.basepoint discBasepoint = discRegion 2
  basepoint_notMem {z : Basepoint} : z ≠ discBasepoint → H.basepoint z ∉ Set.range discRegion
  outerRegion_covered :
    (∃ p ∉ Set.range discPoint, H.alphaLeft p = outerRegion ∨ H.alphaRight p = outerRegion ∨
        H.betaLeft p = outerRegion ∨ H.betaRight p = outerRegion) ∨
      (∀ p, p ∈ Set.range discPoint) ∧ ∀ r ∉ Set.range discRegion, r = outerRegion

namespace BasepointDisc

variable {H} (d : H.BasepointDisc)

/-- The points of the diagram off the two circles of a basepoint disc. -/
abbrev RemainingPoint : Type u := {p : Point // ∀ k, d.discPoint k ≠ p}

/-- The regions of the diagram other than the three regions of a basepoint disc. -/
abbrev RemainingRegion : Type v := {r : Region // ∀ k, d.discRegion k ≠ r}

/-- The basepoints of the diagram other than the one in the lens of a basepoint disc. -/
abbrev RemainingBasepoint : Type w := {z : Basepoint // z ≠ d.discBasepoint}

/-- A point lies off the two circles exactly when it lies off the last `α`-curve. -/
theorem forall_discPoint_ne_iff (p : Point) :
    (∀ k, d.discPoint k ≠ p) ↔ H.alpha p ≠ Fin.last n := by
  simp [d.alpha_eq_last_iff]

/-- A point lies off the two circles exactly when it lies off the last `β`-curve. -/
theorem forall_discPoint_ne_iff_beta (p : Point) :
    (∀ k, d.discPoint k ≠ p) ↔ H.beta p ≠ Fin.last n := by
  simp [d.beta_eq_last_iff]

/-- The points of the disc lie on the last `α`-curve. -/
@[simp]
theorem alpha_discPoint (k : Fin 2) : H.alpha (d.discPoint k) = Fin.last n :=
  (d.alpha_eq_last_iff _).2 ⟨k, rfl⟩

/-- The points of the disc lie on the last `β`-curve. -/
@[simp]
theorem beta_discPoint (k : Fin 2) : H.beta (d.discPoint k) = Fin.last n :=
  (d.beta_eq_last_iff _).2 ⟨k, rfl⟩

/-- The surrounding region is not a region of the disc. -/
theorem discRegion_ne_outerRegion (k : Fin 3) : d.discRegion k ≠ d.outerRegion :=
  fun h => d.outerRegion_notMem ⟨k, h⟩

/-- A permutation which is one cycle on the two points of the disc exchanges them. -/
private theorem apply_discPoint_eq {f : Equiv.Perm Point}
    (hf : f.IsCycleOn (Set.range d.discPoint)) (k : Fin 2) :
    f (d.discPoint k) = d.discPoint (Equiv.swap 0 1 k) := by
  have hs : (Set.range d.discPoint).Nontrivial :=
    ⟨d.discPoint 0, ⟨0, rfl⟩, d.discPoint 1, ⟨1, rfl⟩, d.discPoint.injective.ne (by decide)⟩
  have hne := hf.apply_ne hs ⟨k, rfl⟩
  obtain ⟨m, hm⟩ := hf.1.mapsTo ⟨k, rfl⟩
  rw [← hm] at hne ⊢
  have hmk : m ≠ k := fun h => hne (by rw [h])
  congr 1
  fin_cases k <;> fin_cases m <;> simp_all

private theorem isCycleOn_alphaNext : H.alphaNext.IsCycleOn (Set.range d.discPoint) := by
  rw [show Set.range d.discPoint = {p | H.alpha p = Fin.last n} from
    Set.ext fun p => (d.alpha_eq_last_iff p).symm]
  exact H.alphaNext_isCycleOn (Fin.last n)

private theorem isCycleOn_betaNext : H.betaNext.IsCycleOn (Set.range d.discPoint) := by
  rw [show Set.range d.discPoint = {p | H.beta p = Fin.last n} from
    Set.ext fun p => (d.beta_eq_last_iff p).symm]
  exact H.betaNext_isCycleOn (Fin.last n)

/-- The second point of the disc follows the first along the `α`-circle. -/
@[simp]
theorem alphaNext_discPoint_zero : H.alphaNext (d.discPoint 0) = d.discPoint 1 :=
  d.apply_discPoint_eq d.isCycleOn_alphaNext 0

/-- The first point of the disc follows the second along the `α`-circle. -/
@[simp]
theorem alphaNext_discPoint_one : H.alphaNext (d.discPoint 1) = d.discPoint 0 :=
  d.apply_discPoint_eq d.isCycleOn_alphaNext 1

/-- The second point of the disc follows the first along the `β`-circle. -/
@[simp]
theorem betaNext_discPoint_zero : H.betaNext (d.discPoint 0) = d.discPoint 1 :=
  d.apply_discPoint_eq d.isCycleOn_betaNext 0

/-- The first point of the disc follows the second along the `β`-circle. -/
@[simp]
theorem betaNext_discPoint_one : H.betaNext (d.discPoint 1) = d.discPoint 0 :=
  d.apply_discPoint_eq d.isCycleOn_betaNext 1

/-- The four sides of the `β`-arcs of the disc, read off the crossing at its first point. -/
private theorem betaSides :
    H.betaLeft (d.discPoint 1) = d.discRegion 1 ∧ H.betaRight (d.discPoint 0) = d.discRegion 0 ∧
      H.betaRight (d.discPoint 1) = d.outerRegion := by
  have hα : H.alphaNext.symm (d.discPoint 0) = d.discPoint 1 := by
    rw [Equiv.symm_apply_eq, alphaNext_discPoint_one]
  have hβ : H.betaNext.symm (d.discPoint 0) = d.discPoint 1 := by
    rw [Equiv.symm_apply_eq, betaNext_discPoint_one]
  rcases isCrossingCompatible_iff.1 (H.crossingCompatible (d.discPoint 0)) with
    ⟨-, h₂, h₃, h₄⟩ | ⟨-, -, -, h₄⟩
  · rw [hα, hβ, d.alphaRight_discPoint_one] at h₂
    rw [d.alphaLeft_discPoint_zero] at h₃
    rw [hβ, d.alphaRight_discPoint_zero] at h₄
    exact ⟨h₂.symm, h₃.symm, h₄.symm⟩
  · rw [d.alphaRight_discPoint_zero, d.betaLeft_discPoint_zero] at h₄
    exact absurd h₄.symm (d.discRegion_ne_outerRegion 2)

/-- The `β`-crescent lies to the left of the `β`-arc starting at the second point of the disc. -/
@[simp]
theorem betaLeft_discPoint_one : H.betaLeft (d.discPoint 1) = d.discRegion 1 :=
  d.betaSides.1

/-- The `α`-crescent lies to the right of the `β`-arc starting at the first point of the disc. -/
@[simp]
theorem betaRight_discPoint_zero : H.betaRight (d.discPoint 0) = d.discRegion 0 :=
  d.betaSides.2.1

/-- The surrounding region lies to the right of the `β`-arc starting at the second point of the
disc. -/
@[simp]
theorem betaRight_discPoint_one : H.betaRight (d.discPoint 1) = d.outerRegion :=
  d.betaSides.2.2

/-- Off the two circles, the predecessor along the `α`-curves stays off them. -/
private theorem forall_discPoint_ne_alphaNext_symm {p : Point} (hp : ∀ k, d.discPoint k ≠ p) :
    ∀ k, d.discPoint k ≠ H.alphaNext.symm p := by
  rw [d.forall_discPoint_ne_iff] at hp ⊢
  rwa [alpha_alphaNext_symm]

/-- The regions to the left of the `β`-arcs off the two circles are not regions of the disc. -/
theorem betaLeft_notMem {p : Point} (hp : p ∉ Set.range d.discPoint) :
    H.betaLeft p ∉ Set.range d.discRegion := by
  have hp' : ∀ k, d.discPoint k ≠ H.alphaNext.symm p :=
    d.forall_discPoint_ne_alphaNext_symm fun k h => hp ⟨k, h⟩
  rcases isCrossingCompatible_iff.1 (H.crossingCompatible p) with
    ⟨h₁, -, -, -⟩ | ⟨-, -, -, h₄⟩
  · exact h₁ ▸ d.alphaLeft_notMem fun ⟨k, hk⟩ => hp' k hk
  · exact h₄ ▸ d.alphaRight_notMem hp

/-- The regions to the right of the `β`-arcs off the two circles are not regions of the disc. -/
theorem betaRight_notMem {p : Point} (hp : p ∉ Set.range d.discPoint) :
    H.betaRight p ∉ Set.range d.discRegion := by
  have hp' : ∀ k, d.discPoint k ≠ H.alphaNext.symm p :=
    d.forall_discPoint_ne_alphaNext_symm fun k h => hp ⟨k, h⟩
  rcases isCrossingCompatible_iff.1 (H.crossingCompatible p) with
    ⟨-, -, h₃, -⟩ | ⟨-, h₂, -, -⟩
  · exact h₃ ▸ d.alphaLeft_notMem hp
  · exact h₂ ▸ d.alphaRight_notMem fun ⟨k, hk⟩ => hp' k hk

section Remove

/-- The successor along the `α`-curves keeps the points off the two circles off them. -/
private theorem forall_discPoint_ne_alphaNext_iff (p : Point) :
    (∀ k, d.discPoint k ≠ H.alphaNext p) ↔ ∀ k, d.discPoint k ≠ p := by
  rw [d.forall_discPoint_ne_iff, d.forall_discPoint_ne_iff, alpha_alphaNext]

/-- The successor along the `β`-curves keeps the points off the two circles off them. -/
private theorem forall_discPoint_ne_betaNext_iff (p : Point) :
    (∀ k, d.discPoint k ≠ H.betaNext p) ↔ ∀ k, d.discPoint k ≠ p := by
  rw [d.forall_discPoint_ne_iff_beta, d.forall_discPoint_ne_iff_beta, beta_betaNext]

private theorem forall_discRegion_ne {r : Region} (hr : r ∉ Set.range d.discRegion) :
    ∀ k, d.discRegion k ≠ r :=
  fun k h => hr ⟨k, h⟩

private theorem notMem_range_discPoint (p : d.RemainingPoint) :
    (p : Point) ∉ Set.range d.discPoint :=
  fun ⟨k, h⟩ => p.property k h

/-- The `α`-curve through a point off the two circles, among the first `n` curves. -/
private def remainingAlpha (p : d.RemainingPoint) : Fin n :=
  (H.alpha p).castPred ((d.forall_discPoint_ne_iff p).1 p.property)

/-- The `β`-curve through a point off the two circles, among the first `n` curves. -/
private def remainingBeta (p : d.RemainingPoint) : Fin n :=
  (H.beta p).castPred ((d.forall_discPoint_ne_iff_beta p).1 p.property)

private theorem castSucc_remainingAlpha (p : d.RemainingPoint) :
    (d.remainingAlpha p).castSucc = H.alpha p :=
  Fin.castSucc_castPred _ _

private theorem castSucc_remainingBeta (p : d.RemainingPoint) :
    (d.remainingBeta p).castSucc = H.beta p :=
  Fin.castSucc_castPred _ _

/-- The successor along the `α`-curves, on the points off the two circles. -/
private def remainingAlphaNext : Equiv.Perm d.RemainingPoint :=
  H.alphaNext.subtypePerm d.forall_discPoint_ne_alphaNext_iff

/-- The successor along the `β`-curves, on the points off the two circles. -/
private def remainingBetaNext : Equiv.Perm d.RemainingPoint :=
  H.betaNext.subtypePerm d.forall_discPoint_ne_betaNext_iff

private theorem coe_remainingAlphaNext (p : d.RemainingPoint) :
    (d.remainingAlphaNext p : Point) = H.alphaNext p :=
  (rfl)

private theorem coe_remainingBetaNext (p : d.RemainingPoint) :
    (d.remainingBetaNext p : Point) = H.betaNext p :=
  (rfl)

private theorem coe_remainingAlphaNext_symm (p : d.RemainingPoint) :
    (d.remainingAlphaNext.symm p : Point) = H.alphaNext.symm p :=
  (rfl)

private theorem coe_remainingBetaNext_symm (p : d.RemainingPoint) :
    (d.remainingBetaNext.symm p : Point) = H.betaNext.symm p :=
  (rfl)

/-- The successor along the `α`-curves is one cycle on each of the first `n` `α`-curves. -/
private theorem remainingAlphaNext_isCycleOn (i : Fin n) :
    d.remainingAlphaNext.IsCycleOn {p | d.remainingAlpha p = i} := by
  have hmem (p : d.RemainingPoint) : p ∈ {p | d.remainingAlpha p = i} ↔ H.alpha p = i.castSucc :=
    by rw [Set.mem_ofPred_eq, ← Fin.castSucc_inj, castSucc_remainingAlpha]
  have hf := H.alphaNext_isCycleOn i.castSucc
  refine ⟨d.remainingAlphaNext.bijOn fun p => ?_, fun p hp q hq => ?_⟩
  · simp only [hmem, coe_remainingAlphaNext, alpha_alphaNext]
  · rw [remainingAlphaNext, Equiv.Perm.sameCycle_subtypePerm]
    exact hf.2 ((hmem p).1 hp) ((hmem q).1 hq)

/-- The successor along the `β`-curves is one cycle on each of the first `n` `β`-curves. -/
private theorem remainingBetaNext_isCycleOn (j : Fin n) :
    d.remainingBetaNext.IsCycleOn {p | d.remainingBeta p = j} := by
  have hmem (p : d.RemainingPoint) : p ∈ {p | d.remainingBeta p = j} ↔ H.beta p = j.castSucc :=
    by rw [Set.mem_ofPred_eq, ← Fin.castSucc_inj, castSucc_remainingBeta]
  have hf := H.betaNext_isCycleOn j.castSucc
  refine ⟨d.remainingBetaNext.bijOn fun p => ?_, fun p hp q hq => ?_⟩
  · simp only [hmem, coe_remainingBetaNext, beta_betaNext]
  · rw [remainingBetaNext, Equiv.Perm.sameCycle_subtypePerm]
    exact hf.2 ((hmem p).1 hp) ((hmem q).1 hq)

/-- The surrounding region, as a region of the diagram with the disc removed. -/
def remainingOuter : d.RemainingRegion :=
  ⟨d.outerRegion, d.discRegion_ne_outerRegion⟩

/-- The surrounding region, as a region of the diagram with the disc removed. -/
@[simp]
theorem coe_remainingOuter : (d.remainingOuter : Region) = d.outerRegion :=
  (rfl)

/-- Every region other than those of the disc meets an arc off the two circles, unless the two
circles are all there is and the surrounding region is the only other region. -/
private theorem remainingRegionCovered (r : d.RemainingRegion) :
    (∃ p : d.RemainingPoint, H.alphaLeft p = r ∨ H.alphaRight p = r ∨
      H.betaLeft p = r ∨ H.betaRight p = r) ∨
      (IsEmpty d.RemainingPoint ∧ Subsingleton d.RemainingRegion) := by
  have houter : (r : Region) = d.outerRegion ∨
      ∃ p : d.RemainingPoint, H.alphaLeft p = r ∨ H.alphaRight p = r ∨
        H.betaLeft p = r ∨ H.betaRight p = r := by
    rcases H.regionCovered r with ⟨p, hp⟩ | ⟨hE, -⟩
    · by_cases hpd : ∀ k, d.discPoint k ≠ p
      · exact Or.inr ⟨⟨p, hpd⟩, hp⟩
      · obtain ⟨k, rfl⟩ := not_forall_not.1 hpd
        left
        fin_cases k <;> rcases hp with hp | hp | hp | hp <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, d.alphaLeft_discPoint_zero,
            d.alphaRight_discPoint_zero, d.alphaLeft_discPoint_one, d.alphaRight_discPoint_one,
            d.betaLeft_discPoint_zero, betaLeft_discPoint_one, betaRight_discPoint_zero,
            betaRight_discPoint_one] at hp <;>
          first | exact hp.symm | exact absurd hp (r.property _)
    · exact (hE.false (d.discPoint 0)).elim
  rcases houter with houter | h
  · rcases d.outerRegion_covered with ⟨p, hp, hpr⟩ | ⟨hp, hr⟩
    · exact Or.inl ⟨⟨p, fun k h => hp ⟨k, h⟩⟩, houter ▸ hpr⟩
    · exact Or.inr ⟨⟨fun p => d.notMem_range_discPoint p (hp p)⟩,
        ⟨fun a b => Subtype.ext ((hr a fun ⟨k, h⟩ => a.property k h).trans
          (hr b fun ⟨k, h⟩ => b.property k h).symm)⟩⟩
  · exact Or.inl h

/-- The Heegaard diagram with a basepoint disc removed: the two circles, their two points, the
three regions of the disc and the basepoint in the lens are erased, and the surrounding region
`outerRegion` regains the disc. -/
noncomputable def removeBasepoint :
    HeegaardRegionSystem n d.RemainingPoint d.RemainingRegion d.RemainingBasepoint where
  pointFintype := letI := H.pointFintype; Fintype.ofFinite _
  alpha := d.remainingAlpha
  beta := d.remainingBeta
  alphaNext := d.remainingAlphaNext
  alphaNext_isCycleOn := d.remainingAlphaNext_isCycleOn
  betaNext := d.remainingBetaNext
  betaNext_isCycleOn := d.remainingBetaNext_isCycleOn
  alphaLeft p := ⟨H.alphaLeft p, forall_discRegion_ne _ (d.alphaLeft_notMem
    (d.notMem_range_discPoint p))⟩
  alphaRight p := ⟨H.alphaRight p, forall_discRegion_ne _ (d.alphaRight_notMem
    (d.notMem_range_discPoint p))⟩
  betaLeft p := ⟨H.betaLeft p, forall_discRegion_ne _ (d.betaLeft_notMem
    (d.notMem_range_discPoint p))⟩
  betaRight p := ⟨H.betaRight p, forall_discRegion_ne _ (d.betaRight_notMem
    (d.notMem_range_discPoint p))⟩
  regionNonempty := ⟨d.remainingOuter⟩
  crossingCompatible p := by
    simpa [isCrossingCompatible_iff, Subtype.ext_iff, coe_remainingAlphaNext_symm,
      coe_remainingBetaNext_symm] using H.crossingCompatible p
  regionCovered r := by
    simpa [Subtype.ext_iff] using d.remainingRegionCovered r
  basepoint z := ⟨H.basepoint z, forall_discRegion_ne _ (d.basepoint_notMem z.property)⟩

/-- The point keeps its `α`-curve, the last curve being removed. -/
@[simp]
theorem castSucc_removeBasepoint_alpha (p : d.RemainingPoint) :
    (d.removeBasepoint.alpha p).castSucc = H.alpha p :=
  d.castSucc_remainingAlpha p

/-- The point keeps its `β`-curve, the last curve being removed. -/
@[simp]
theorem castSucc_removeBasepoint_beta (p : d.RemainingPoint) :
    (d.removeBasepoint.beta p).castSucc = H.beta p :=
  d.castSucc_remainingBeta p

/-- The successor along the `α`-curves is the old one. -/
@[simp]
theorem coe_removeBasepoint_alphaNext (p : d.RemainingPoint) :
    (d.removeBasepoint.alphaNext p : Point) = H.alphaNext p :=
  (rfl)

/-- The predecessor along the `α`-curves is the old one. -/
@[simp]
theorem coe_removeBasepoint_alphaNext_symm (p : d.RemainingPoint) :
    (d.removeBasepoint.alphaNext.symm p : Point) = H.alphaNext.symm p :=
  (rfl)

/-- The successor along the `β`-curves is the old one. -/
@[simp]
theorem coe_removeBasepoint_betaNext (p : d.RemainingPoint) :
    (d.removeBasepoint.betaNext p : Point) = H.betaNext p :=
  (rfl)

/-- The predecessor along the `β`-curves is the old one. -/
@[simp]
theorem coe_removeBasepoint_betaNext_symm (p : d.RemainingPoint) :
    (d.removeBasepoint.betaNext.symm p : Point) = H.betaNext.symm p :=
  (rfl)

/-- The region to the left of an `α`-arc is the old one. -/
@[simp]
theorem coe_removeBasepoint_alphaLeft (p : d.RemainingPoint) :
    (d.removeBasepoint.alphaLeft p : Region) = H.alphaLeft p :=
  (rfl)

/-- The region to the right of an `α`-arc is the old one. -/
@[simp]
theorem coe_removeBasepoint_alphaRight (p : d.RemainingPoint) :
    (d.removeBasepoint.alphaRight p : Region) = H.alphaRight p :=
  (rfl)

/-- The region to the left of a `β`-arc is the old one. -/
@[simp]
theorem coe_removeBasepoint_betaLeft (p : d.RemainingPoint) :
    (d.removeBasepoint.betaLeft p : Region) = H.betaLeft p :=
  (rfl)

/-- The region to the right of a `β`-arc is the old one. -/
@[simp]
theorem coe_removeBasepoint_betaRight (p : d.RemainingPoint) :
    (d.removeBasepoint.betaRight p : Region) = H.betaRight p :=
  (rfl)

/-- A basepoint lies in its old region. -/
@[simp]
theorem coe_removeBasepoint_basepoint (z : d.RemainingBasepoint) :
    (d.removeBasepoint.basepoint z : Region) = H.basepoint z :=
  (rfl)

end Remove

section Iso

/-- The points of the diagram are those off the two circles together with the two points of the
disc. -/
noncomputable def pointEquiv : d.RemainingPoint ⊕ Fin 2 ≃ Point :=
  Equiv.ofBijective (Sum.elim Subtype.val d.discPoint)
    ⟨Subtype.val_injective.sumElim d.discPoint.injective fun p k h => p.property k h.symm,
      fun p => by
        by_cases hp : ∀ k, d.discPoint k ≠ p
        · exact ⟨Sum.inl ⟨p, hp⟩, rfl⟩
        · obtain ⟨k, rfl⟩ := not_forall_not.1 hp
          exact ⟨Sum.inr k, rfl⟩⟩

/-- The regions of the diagram are those other than the regions of the disc together with the
three regions of the disc. -/
noncomputable def regionEquiv : d.RemainingRegion ⊕ Fin 3 ≃ Region :=
  Equiv.ofBijective (Sum.elim Subtype.val d.discRegion)
    ⟨Subtype.val_injective.sumElim d.discRegion.injective fun r k h => r.property k h.symm,
      fun r => by
        by_cases hr : ∀ k, d.discRegion k ≠ r
        · exact ⟨Sum.inl ⟨r, hr⟩, rfl⟩
        · obtain ⟨k, rfl⟩ := not_forall_not.1 hr
          exact ⟨Sum.inr k, rfl⟩⟩

/-- The basepoints of the diagram are those other than the one in the lens together with that
one. -/
noncomputable def basepointEquiv : d.RemainingBasepoint ⊕ Unit ≃ Basepoint :=
  Equiv.ofBijective (Sum.elim Subtype.val fun _ => d.discBasepoint)
    ⟨Subtype.val_injective.sumElim (fun _ _ _ => rfl) fun z _ h => z.property h,
      fun z => by
        by_cases hz : z = d.discBasepoint
        · exact ⟨Sum.inr (), hz.symm⟩
        · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩⟩

/-- The old points are sent to themselves. -/
@[simp]
theorem pointEquiv_inl (p : d.RemainingPoint) : d.pointEquiv (Sum.inl p) = p :=
  (rfl)

/-- The two new points are sent to the points of the disc. -/
@[simp]
theorem pointEquiv_inr (k : Fin 2) : d.pointEquiv (Sum.inr k) = d.discPoint k :=
  (rfl)

/-- The old regions are sent to themselves. -/
@[simp]
theorem regionEquiv_inl (r : d.RemainingRegion) : d.regionEquiv (Sum.inl r) = r :=
  (rfl)

/-- The three new regions are sent to the regions of the disc. -/
@[simp]
theorem regionEquiv_inr (k : Fin 3) : d.regionEquiv (Sum.inr k) = d.discRegion k :=
  (rfl)

/-- The old basepoints are sent to themselves. -/
@[simp]
theorem basepointEquiv_inl (z : d.RemainingBasepoint) : d.basepointEquiv (Sum.inl z) = z :=
  (rfl)

/-- The new basepoint is sent to the basepoint in the lens. -/
@[simp]
theorem basepointEquiv_inr (u : Unit) : d.basepointEquiv (Sum.inr u) = d.discBasepoint :=
  (rfl)

/-- Removing a basepoint disc and adding a basepoint back in the surrounding region recovers the
diagram, up to the identifications `pointEquiv`, `regionEquiv` and `basepointEquiv` of its points,
regions and basepoints. -/
noncomputable def iso : (d.removeBasepoint.addBasepoint d.remainingOuter).Iso H where
  pointEquiv := d.pointEquiv
  regionEquiv := d.regionEquiv
  basepointEquiv := d.basepointEquiv
  alpha_pointEquiv p := by rcases p with p | k <;> simp
  beta_pointEquiv p := by rcases p with p | k <;> simp
  alphaNext_pointEquiv p := by
    rcases p with p | k
    · simp
    · fin_cases k <;> simp
  betaNext_pointEquiv p := by
    rcases p with p | k
    · simp
    · fin_cases k <;> simp
  alphaLeft_pointEquiv p := by
    rcases p with p | k
    · simp
    · fin_cases k <;> simp [d.alphaLeft_discPoint_zero, d.alphaLeft_discPoint_one]
  alphaRight_pointEquiv p := by
    rcases p with p | k
    · simp
    · fin_cases k <;> simp [d.alphaRight_discPoint_zero, d.alphaRight_discPoint_one]
  betaLeft_pointEquiv p := by
    rcases p with p | k
    · simp
    · fin_cases k <;> simp [d.betaLeft_discPoint_zero]
  betaRight_pointEquiv p := by
    rcases p with p | k
    · simp
    · fin_cases k <;> simp
  basepoint_basepointEquiv z := by
    rcases z with z | u
    · simp
    · simp [d.basepoint_discBasepoint]

/-- The bijection of points of `TauCeti.HeegaardRegionSystem.BasepointDisc.iso`. -/
@[simp]
theorem iso_pointEquiv : d.iso.pointEquiv = d.pointEquiv :=
  (rfl)

/-- The bijection of regions of `TauCeti.HeegaardRegionSystem.BasepointDisc.iso`. -/
@[simp]
theorem iso_regionEquiv : d.iso.regionEquiv = d.regionEquiv :=
  (rfl)

/-- The bijection of basepoints of `TauCeti.HeegaardRegionSystem.BasepointDisc.iso`. -/
@[simp]
theorem iso_basepointEquiv : d.iso.basepointEquiv = d.basepointEquiv :=
  (rfl)

end Iso

section Hat

/-- The identification `CF̂ ⊗ W ≅ CF̂(H)` of the hat chain group of the diagram with a basepoint
disc removed, tensored with the two-dimensional space `W` on the two points of the disc, with the
hat chain group of the diagram, sending `x ⊗ k` to the generator formed by the points of `x` and
the point `discPoint k`. -/
noncomputable def hatChainEquiv :
    (d.removeBasepoint.Generator →₀ ZMod 2) ⊗[ZMod 2] (Fin 2 →₀ ZMod 2) ≃ₗ[ZMod 2]
      (H.Generator →₀ ZMod 2) :=
  d.removeBasepoint.addBasepointChainEquiv d.remainingOuter ≪≫ₗ d.iso.chainEquiv (ZMod 2)

/-- The identification sends `x ⊗ k` to the generator formed by the points of `x` and the point
`discPoint k`. -/
@[simp]
theorem hatChainEquiv_single_tmul_single (x : d.removeBasepoint.Generator) (k : Fin 2)
    (a b : ZMod 2) :
    d.hatChainEquiv (Finsupp.single x a ⊗ₜ Finsupp.single k b) =
      Finsupp.single
        (d.iso.generatorEquiv (d.removeBasepoint.addBasepointGenerator d.remainingOuter x k))
        (a * b) := by
  simp [hatChainEquiv]

variable [DecidableEq Region]

/-- The Euler characteristics of the regions of the diagram with a basepoint disc removed: the
surrounding region regains the disc, so its Euler characteristic is one more. -/
def removeBasepointEuler (χ : Region → ℤ) : d.RemainingRegion → ℤ :=
  fun r => χ r + (Pi.single d.remainingOuter 1 : d.RemainingRegion → ℤ) r

/-- The Euler characteristic of a region with the disc removed. -/
@[simp]
theorem removeBasepointEuler_apply (χ : Region → ℤ) (r : d.RemainingRegion) :
    d.removeBasepointEuler χ r = χ r + (Pi.single d.remainingOuter 1 : d.RemainingRegion → ℤ) r :=
  (rfl)

/-- When the three regions of the disc are discs, adding a basepoint back to the diagram with the
disc removed gives back the Euler characteristics of the regions. -/
theorem addBasepointEuler_removeBasepointEuler {χ : Region → ℤ}
    (hχ : ∀ k, χ (d.discRegion k) = 1) :
    addBasepointEuler (d.removeBasepointEuler χ) d.remainingOuter = χ ∘ d.regionEquiv := by
  funext r
  rcases r with r | k
  · simp
  · simp [hχ]

variable [Fintype Point] [DecidableEq Point] [Fintype Region]

/-- If the region surrounding a basepoint disc contains another basepoint and the three regions of
the disc are discs, the hat differential of the diagram is `∂ ⊗ 1` on `CF̂ ⊗ W`, where `∂` is the
hat differential of the diagram with the disc removed and `W` carries the zero differential. -/
theorem hatDifferential_comp_hatChainEquiv {χ : Region → ℤ}
    (hz : ∃ z ≠ d.discBasepoint, H.basepoint z = d.outerRegion)
    (hχ : ∀ k, χ (d.discRegion k) = 1) :
    H.hatDifferential χ ∘ₗ d.hatChainEquiv.toLinearMap =
      d.hatChainEquiv.toLinearMap ∘ₗ
        TensorProduct.map (d.removeBasepoint.hatDifferential (d.removeBasepointEuler χ))
          LinearMap.id := by
  obtain ⟨z, hz, hzr⟩ := hz
  have hr₀ : d.remainingOuter ∈ Set.range d.removeBasepoint.basepoint :=
    ⟨⟨z, hz⟩, Subtype.ext hzr⟩
  have h₁ := d.iso.hatDifferential_comp_chainEquiv χ
  rw [iso_regionEquiv, ← d.addBasepointEuler_removeBasepointEuler hχ] at h₁
  rw [hatChainEquiv, LinearEquiv.coe_trans, ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc,
    d.removeBasepoint.hatDifferential_comp_addBasepointChainEquiv _ hr₀, LinearMap.comp_assoc]

end Hat

end BasepointDisc

end Disc

section AddBasepoint

variable (H : HeegaardRegionSystem n Point Region Basepoint) (r₀ : Region)

/-- The basepoint disc created by adding a basepoint in the region `r₀`: the two new points, the
three new regions, the remainder of `r₀` around them and the new basepoint. -/
def addBasepointDisc : (H.addBasepoint r₀).BasepointDisc where
  discPoint := Function.Embedding.inr
  discRegion := Function.Embedding.inr
  outerRegion := Sum.inl r₀
  discBasepoint := Sum.inr ()
  alpha_eq_last_iff p := by rcases p with p | k <;> simp [Fin.castSucc_ne_last]
  beta_eq_last_iff p := by rcases p with p | k <;> simp [Fin.castSucc_ne_last]
  alphaLeft_discPoint_zero := by simp
  alphaRight_discPoint_zero := by simp
  alphaLeft_discPoint_one := by simp
  alphaRight_discPoint_one := by simp
  betaLeft_discPoint_zero := by simp
  outerRegion_notMem := by simp
  alphaLeft_notMem {p} hp := by
    rcases p with p | k
    · simp
    · exact absurd ⟨k, rfl⟩ hp
  alphaRight_notMem {p} hp := by
    rcases p with p | k
    · simp
    · exact absurd ⟨k, rfl⟩ hp
  basepoint_discBasepoint := by simp
  basepoint_notMem {z} hz := by
    rcases z with z | u
    · simp
    · exact absurd rfl hz
  outerRegion_covered := by
    rcases H.regionCovered r₀ with ⟨p, hp⟩ | ⟨hE, hR⟩
    · exact Or.inl ⟨Sum.inl p, by simp, by simpa using hp⟩
    · refine Or.inr ⟨fun p => ?_, fun r hr => ?_⟩
      · rcases p with p | k
        · exact hE.elim p
        · exact ⟨k, rfl⟩
      · rcases r with r | k
        · rw [Subsingleton.elim r r₀]
        · exact absurd ⟨k, rfl⟩ hr

/-- The points of the disc are the two new points. -/
@[simp]
theorem addBasepointDisc_discPoint (k : Fin 2) :
    (H.addBasepointDisc r₀).discPoint k = Sum.inr k :=
  (rfl)

/-- The regions of the disc are the three new regions. -/
@[simp]
theorem addBasepointDisc_discRegion (k : Fin 3) :
    (H.addBasepointDisc r₀).discRegion k = Sum.inr k :=
  (rfl)

/-- The region surrounding the disc is the remainder of `r₀`. -/
@[simp]
theorem addBasepointDisc_outerRegion : (H.addBasepointDisc r₀).outerRegion = Sum.inl r₀ :=
  (rfl)

/-- The basepoint in the lens is the new basepoint. -/
@[simp]
theorem addBasepointDisc_discBasepoint : (H.addBasepointDisc r₀).discBasepoint = Sum.inr () :=
  (rfl)

/-- The old points are the points off the two circles. -/
private noncomputable def remainingPointEquiv : Point ≃ (H.addBasepointDisc r₀).RemainingPoint :=
  Equiv.ofBijective
    (fun p => ⟨Sum.inl p, fun k h =>
      Sum.inr_ne_inl ((addBasepointDisc_discPoint H r₀ k).symm.trans h)⟩)
    ⟨Function.Injective.of_comp (f := Subtype.val) Sum.inl_injective, fun p => by
      rcases p with ⟨p | k, hp⟩
      · exact ⟨p, rfl⟩
      · exact absurd (addBasepointDisc_discPoint H r₀ k) (hp k)⟩

/-- The old regions are the regions other than the three new ones. -/
private noncomputable def remainingRegionEquiv :
    Region ≃ (H.addBasepointDisc r₀).RemainingRegion :=
  Equiv.ofBijective
    (fun r => ⟨Sum.inl r, fun k h =>
      Sum.inr_ne_inl ((addBasepointDisc_discRegion H r₀ k).symm.trans h)⟩)
    ⟨Function.Injective.of_comp (f := Subtype.val) Sum.inl_injective, fun r => by
      rcases r with ⟨r | k, hr⟩
      · exact ⟨r, rfl⟩
      · exact absurd (addBasepointDisc_discRegion H r₀ k) (hr k)⟩

/-- The old basepoints are the basepoints other than the new one. -/
private noncomputable def remainingBasepointEquiv :
    Basepoint ≃ (H.addBasepointDisc r₀).RemainingBasepoint :=
  Equiv.ofBijective
    (fun z => ⟨Sum.inl z, fun h => Sum.inl_ne_inr (h.trans (addBasepointDisc_discBasepoint H r₀))⟩)
    ⟨Function.Injective.of_comp (f := Subtype.val) Sum.inl_injective, fun z => by
      rcases z with ⟨z | u, hz⟩
      · exact ⟨z, rfl⟩
      · exact absurd (addBasepointDisc_discBasepoint H r₀).symm hz⟩

private theorem coe_remainingPointEquiv (p : Point) :
    (remainingPointEquiv H r₀ p : Point ⊕ Fin 2) = Sum.inl p :=
  (rfl)

private theorem coe_remainingRegionEquiv (r : Region) :
    (remainingRegionEquiv H r₀ r : Region ⊕ Fin 3) = Sum.inl r :=
  (rfl)

private theorem coe_remainingBasepointEquiv (z : Basepoint) :
    (remainingBasepointEquiv H r₀ z : Basepoint ⊕ Unit) = Sum.inl z :=
  (rfl)

/-- Removing the basepoint disc created by adding a basepoint gives back the original diagram, up
to the identifications of its points, regions and basepoints with the old ones. -/
noncomputable def isoRemoveBasepointAddBasepointDisc :
    H.Iso (H.addBasepointDisc r₀).removeBasepoint where
  pointEquiv := remainingPointEquiv H r₀
  regionEquiv := remainingRegionEquiv H r₀
  basepointEquiv := remainingBasepointEquiv H r₀
  alpha_pointEquiv p := by
    rw [← Fin.castSucc_inj, BasepointDisc.castSucc_removeBasepoint_alpha,
      coe_remainingPointEquiv, addBasepoint_alpha_inl]
  beta_pointEquiv p := by
    rw [← Fin.castSucc_inj, BasepointDisc.castSucc_removeBasepoint_beta,
      coe_remainingPointEquiv, addBasepoint_beta_inl]
  alphaNext_pointEquiv p := Subtype.ext (by simp [coe_remainingPointEquiv])
  betaNext_pointEquiv p := Subtype.ext (by simp [coe_remainingPointEquiv])
  alphaLeft_pointEquiv p := Subtype.ext <| by
    simp [coe_remainingPointEquiv, coe_remainingRegionEquiv]
  alphaRight_pointEquiv p := Subtype.ext <| by
    simp [coe_remainingPointEquiv, coe_remainingRegionEquiv]
  betaLeft_pointEquiv p := Subtype.ext <| by
    simp [coe_remainingPointEquiv, coe_remainingRegionEquiv]
  betaRight_pointEquiv p := Subtype.ext <| by
    simp [coe_remainingPointEquiv, coe_remainingRegionEquiv]
  basepoint_basepointEquiv z := Subtype.ext (by
    simp [coe_remainingBasepointEquiv, coe_remainingRegionEquiv])

/-- The isomorphism sends each point to itself, as an old point. -/
@[simp]
theorem coe_isoRemoveBasepointAddBasepointDisc_pointEquiv (p : Point) :
    ((H.isoRemoveBasepointAddBasepointDisc r₀).pointEquiv p : Point ⊕ Fin 2) = Sum.inl p :=
  (rfl)

/-- The isomorphism sends each region to itself, as an old region. -/
@[simp]
theorem coe_isoRemoveBasepointAddBasepointDisc_regionEquiv (r : Region) :
    ((H.isoRemoveBasepointAddBasepointDisc r₀).regionEquiv r : Region ⊕ Fin 3) = Sum.inl r :=
  (rfl)

/-- The isomorphism sends each basepoint to itself, as an old basepoint. -/
@[simp]
theorem coe_isoRemoveBasepointAddBasepointDisc_basepointEquiv (z : Basepoint) :
    ((H.isoRemoveBasepointAddBasepointDisc r₀).basepointEquiv z : Basepoint ⊕ Unit) = Sum.inl z :=
  (rfl)

end AddBasepoint

end HeegaardRegionSystem

end TauCeti
