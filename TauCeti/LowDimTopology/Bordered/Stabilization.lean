/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Basic
public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.LowDimTopology.Bordered.CurveHomology
public import TauCeti.LowDimTopology.Bordered.Grading.Domain
public import TauCeti.LowDimTopology.Heegaard.Stabilization

/-!
# Stabilizing a bordered Heegaard diagram

A bordered Heegaard diagram `(Σ, α, β, z)` of Lipshitz, Ozsváth and Thurston can be stabilized in
the interior of its surface, exactly as a closed diagram: take the connected sum of `Σ` with a
torus `T²` at a point of a region `R₀`, and add to the `α`-circles and to the `β`-circles a pair of
curves `α'` and `β'` on the torus meeting transversally in a single point `x₀`. The boundary circle
of `Σ`, the `α`-arcs and the pointed matched circle `Z` they cut out on it are untouched, so the
stabilized diagram has the same boundary and represents the same bordered three-manifold. Its genus
and its number of `α`-circles both go up by one, so it still has `2k` arcs for a boundary of genus
`k`. Stabilization is one of the moves relating any two bordered Heegaard diagrams of the same
bordered three-manifold. The comparison of generators, domains and gradings proved here is the
combinatorial part of the invariance of the bordered invariants `CFA` and `CFD` under it.

This file performs the move on the incidence data `TauCeti.BorderedHeegaardRegionSystem`, as
`TauCeti.HeegaardRegionSystem.stabilize` does for closed diagrams. The move is
`TauCeti.BorderedHeegaardRegionSystem.stabilize r₀`. The intersection points become
`Point ⊕ Unit`, with `x₀ = Sum.inr ()`; the new curves are the last `β`-circle and a new
`α`-circle `Sum.inr ()`, each made of the single segment from `x₀` back to itself, with the region
`r₀` on both of its sides; the arcs, the ends of the arcs on the boundary, the regions along the
boundary and the regions themselves are unchanged. The nodes of the `α`-curves become
`(Point ⊕ Unit) ⊕ Arc`, the old nodes sitting there through `Sum.map Sum.inl id`, and the successor
along the `α`-curves is the old one on the old nodes and fixes `x₀`.

A generator `x` gives the generator `x ∪ {x₀}` of the stabilized diagram, and every generator
arises in this way exactly once
(`TauCeti.BorderedHeegaardRegionSystem.stabilizeGeneratorEquiv`), since `x₀` is the only point on
the new curves. The new point lies on an `α`-circle, so the occupied arcs are those of `x`
(`TauCeti.BorderedHeegaardRegionSystem.occupied_stabilizeGenerator`), and the idempotents
`I_A(x ∪ {x₀})` and `I_D(x ∪ {x₀})` of the type `A` module and of the type `D` structure are
`I_A(x)` and `I_D(x)`.

The new segments have the same region on both sides, so they contribute nothing to the boundary
of a domain, and the point `x₀` lies in every generator of the stabilized diagram: a domain
connects `x ∪ {x₀}` to `y ∪ {x₀}` exactly when it connects `x` to `y`
(`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_stabilize_iff`), with the same border class.
So the `ε`-classes, the periodic and provincial periodic domains, admissibility and provincial
admissibility are those of the original diagram. In the grading
`g'(D) = (-e(D) - n_x(D) - n_y(D), ∂^∂ D)` the Euler measure loses `2 D(r₀)`, one for the lost
Euler characteristic of `r₀` (`TauCeti.HeegaardRegionSystem.stabilizeEuler`) and one for the four
new quarter corners at `x₀`, while each point measure gains the multiplicity `D(r₀)` of the four
corners at `x₀`, so the grading of every domain is unchanged
(`TauCeti.BorderedHeegaardRegionSystem.domainGrading_stabilize`), and so are the gradings `P(x)`
of the periodic domains, which form the grading sets of the bordered invariants.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.stabilize`: the stabilization of a bordered diagram in a
  region.
* `TauCeti.BorderedHeegaardRegionSystem.stabilizeGenerator`: the generator `x ∪ {x₀}`.
* `TauCeti.BorderedHeegaardRegionSystem.stabilizeGeneratorEquiv`: the generators of the stabilized
  diagram are those of the original one.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.occupied_stabilizeGenerator`: the occupied arcs, and so
  the idempotents, are unchanged.
* `TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_stabilize_iff`,
  `TauCeti.BorderedHeegaardRegionSystem.borderClass_stabilize` and
  `TauCeti.BorderedHeegaardRegionSystem.epsilon_stabilize_eq_zero_iff`: domains, their border
  classes and the `ε`-classes are unchanged.
* `TauCeti.BorderedHeegaardRegionSystem.periodicDomains_stabilize`,
  `TauCeti.BorderedHeegaardRegionSystem.provincialPeriodicDomains_stabilize`,
  `TauCeti.BorderedHeegaardRegionSystem.admissible_stabilize_iff` and
  `TauCeti.BorderedHeegaardRegionSystem.provinciallyAdmissible_stabilize_iff`: so are the
  periodic domains and the two admissibility conditions.
* `TauCeti.BorderedHeegaardRegionSystem.domainGrading_stabilize` and
  `TauCeti.BorderedHeegaardRegionSystem.periodicGradings_stabilize`: so are the gradings of
  domains and of periodic domains.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4
  (bordered Heegaard diagrams and the moves relating them), Chapters 6 and 7 (the invariance of
  `CFD` and `CFA` under these moves), and Chapter 10 (the grading of domains).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §10 (stabilization invariance).
-/

public section

open Function

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

section Construction

/-- The nodes of the `α`-curves of the stabilized diagram, read from those of the original diagram
together with the new point: the old nodes through `Sum.map Sum.inl id`, and the new point
`Sum.inl (Sum.inr ())`. -/
private def stabilizeNodeEquiv : (Point ⊕ Arc) ⊕ Unit ≃ (Point ⊕ Unit) ⊕ Arc where
  toFun := Sum.elim (Sum.map Sum.inl id) fun u => .inl (.inr u)
  invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) fun u => .inr u) (Sum.inl ∘ Sum.inr)
  left_inv := by rintro ((p | a) | u) <;> rfl
  right_inv := by rintro ((p | u) | a) <;> rfl

/-- The successor along the `α`-curves of the stabilized diagram: the old successor on the old
nodes, and the new point is its own successor. -/
private def stabilizeAlphaNext (σ : Equiv.Perm (Point ⊕ Arc)) :
    Equiv.Perm ((Point ⊕ Unit) ⊕ Arc) :=
  stabilizeNodeEquiv.permCongr (Equiv.Perm.sumCongr σ 1)

private theorem stabilizeAlphaNext_map (σ : Equiv.Perm (Point ⊕ Arc)) (v : Point ⊕ Arc) :
    stabilizeAlphaNext σ (Sum.map Sum.inl id v) = Sum.map Sum.inl id (σ v) := by
  rcases v with p | a <;> rfl

private theorem stabilizeAlphaNext_symm_map (σ : Equiv.Perm (Point ⊕ Arc)) (v : Point ⊕ Arc) :
    (stabilizeAlphaNext σ).symm (Sum.map Sum.inl id v) = Sum.map Sum.inl id (σ.symm v) := by
  rw [Equiv.symm_apply_eq, stabilizeAlphaNext_map, Equiv.apply_symm_apply]

private theorem stabilizeAlphaNext_inl_inr (σ : Equiv.Perm (Point ⊕ Arc)) (u : Unit) :
    stabilizeAlphaNext σ (.inl (.inr u)) = .inl (.inr u) :=
  (rfl)

private theorem stabilizeAlphaNext_symm_inl_inr (σ : Equiv.Perm (Point ⊕ Arc)) (u : Unit) :
    (stabilizeAlphaNext σ).symm (.inl (.inr u)) = .inl (.inr u) := by
  rw [Equiv.symm_apply_eq, stabilizeAlphaNext_inl_inr]

/-- A labelling of the `α`-segments of the stabilized diagram by regions: the old labels on the
old nodes, and `r₀` on the new segment. -/
private def stabilizeLabel (f : Point ⊕ Arc → Region) (r₀ : Region) :
    (Point ⊕ Unit) ⊕ Arc → Region :=
  Sum.elim (Sum.elim (f ∘ .inl) fun _ => r₀) (f ∘ .inr)

private theorem stabilizeLabel_map (f : Point ⊕ Arc → Region) (r₀ : Region) (v : Point ⊕ Arc) :
    stabilizeLabel f r₀ (Sum.map Sum.inl id v) = f v := by
  rcases v with p | a <;> rfl

/-- The `α`-curve of an intersection point of the stabilized diagram: the old curve of an old
point, read in `Arc ⊕ (AlphaCircle ⊕ Unit)`, and the new `α`-circle for the new point. -/
private def stabilizeAlpha (α : Point → Arc ⊕ AlphaCircle) :
    Point ⊕ Unit → Arc ⊕ (AlphaCircle ⊕ Unit) :=
  Sum.elim (fun p => Sum.map id Sum.inl (α p)) fun _ => .inr (.inr ())

/-- The curve of a node of the original diagram, read among the curves of the stabilized one, and
the new `α`-circle for the new point. -/
private def stabilizeNodeCurve : (Point ⊕ Arc) ⊕ Unit → Arc ⊕ (AlphaCircle ⊕ Unit) :=
  Sum.elim (fun v => Sum.map id Sum.inl (H.alphaCurve v)) fun _ => .inr (.inr ())

private theorem map_inl_ne_inr_inr (c : Arc ⊕ AlphaCircle) (u : Unit) :
    Sum.map id Sum.inl c ≠ (.inr (.inr u) : Arc ⊕ (AlphaCircle ⊕ Unit)) := by
  rcases c with a | c <;> simp

private theorem map_id_inl_injective :
    Injective (Sum.map id Sum.inl : Arc ⊕ AlphaCircle → Arc ⊕ (AlphaCircle ⊕ Unit)) :=
  Sum.map_injective.2 ⟨injective_id, Sum.inl_injective⟩

/-- The stabilized `α`-successor is one cycle on the nodes of each `α`-curve. -/
private theorem isCycleOn_stabilizeAlphaNext (c : Arc ⊕ (AlphaCircle ⊕ Unit)) :
    (stabilizeAlphaNext H.alphaNext).IsCycleOn
      {v | Sum.elim (stabilizeAlpha H.alpha) Sum.inl v = c} := by
  have hset : {v | Sum.elim (stabilizeAlpha H.alpha) Sum.inl v = c} =
      stabilizeNodeEquiv '' {v | H.stabilizeNodeCurve v = c} := by
    rw [Equiv.image_eq_preimage_symm]
    ext ((p | _) | a) <;> simp [stabilizeAlpha, stabilizeNodeCurve, stabilizeNodeEquiv]
  rw [hset]
  refine Equiv.Perm.IsCycleOn.permCongr _ ?_
  obtain ⟨c₀, rfl⟩ | ⟨u, rfl⟩ : (∃ c₀, Sum.map id Sum.inl c₀ = c) ∨ ∃ u, c = .inr (.inr u) := by
    rcases c with a | c | u
    exacts [.inl ⟨.inl a, rfl⟩, .inl ⟨.inr c, rfl⟩, .inr ⟨u, rfl⟩]
  · convert (H.alphaNext_isCycleOn_alphaCurve c₀).sumCongr_inl 1 using 1
    ext (v | u)
    · simp [stabilizeNodeCurve, map_id_inl_injective.eq_iff]
    · simpa [stabilizeNodeCurve] using (map_inl_ne_inr_inr c₀ u).symm
  · convert (Equiv.Perm.isCycleOn_of_subsingleton (1 : Equiv.Perm Unit) Set.univ).sumCongr_inr
      H.alphaNext using 1
    ext (v | u')
    · simpa [stabilizeNodeCurve] using map_inl_ne_inr_inr _ u
    · simp [stabilizeNodeCurve]

/-- The region labels of the stabilized diagram agree around each crossing: around an old one they
are the old labels, and around the new one they are all `r₀`. -/
private theorem isCrossingCompatible_stabilize (r₀ : Region) (p : Point ⊕ Unit) :
    HeegaardRegionSystem.IsCrossingCompatible (stabilizeAlphaNext H.alphaNext)
      (stabilizeLabel H.alphaLeft r₀) (stabilizeLabel H.alphaRight r₀)
      (Equiv.Perm.sumCongr H.betaNext 1) (Sum.elim H.betaLeft fun _ => r₀)
      (Sum.elim H.betaRight fun _ => r₀) (.inl p) p := by
  rcases p with p | u
  · have h := H.crossingCompatible p
    rw [HeegaardRegionSystem.isCrossingCompatible_iff] at h ⊢
    have hp : (.inl (.inl p) : (Point ⊕ Unit) ⊕ Arc) = Sum.map Sum.inl id (.inl p) :=
      (Sum.map_inl _ _ _).symm
    rw [hp, stabilizeAlphaNext_symm_map]
    simp only [stabilizeLabel_map]
    simpa only [Equiv.Perm.sumCongr_symm, Equiv.Perm.sumCongr_apply, Sum.map_inl,
      Sum.elim_inl] using h
  · simp [HeegaardRegionSystem.isCrossingCompatible_iff, stabilizeAlphaNext_symm_inl_inr,
      stabilizeLabel]

/-- The stabilization of a bordered diagram in the region `r₀`: the connected sum with a torus
carrying a new `α`-circle `Sum.inr ()` and a new `β`-circle, the last one, meeting in the single new
point `Sum.inr ()`. Each new curve is one segment from the new point back to itself, and the region
on both of its sides is `r₀`, which now stands for the connected sum of `r₀` with the square cut
out of the torus by the new curves. The arcs, their ends on the boundary, the regions along the
boundary and the regions are those of the original diagram. -/
def stabilize (r₀ : Region) :
    BorderedHeegaardRegionSystem (g + 1) n Arc (AlphaCircle ⊕ Unit) (Point ⊕ Unit) Region where
  alpha := stabilizeAlpha H.alpha
  beta := Sum.elim (fun p => (H.beta p).castSucc) fun _ => Fin.last g
  arcEnd := H.arcEnd
  alphaNext := stabilizeAlphaNext H.alphaNext
  alphaNext_isCycleOn := H.isCycleOn_stabilizeAlphaNext
  betaNext := Equiv.Perm.sumCongr H.betaNext 1
  betaNext_isCycleOn := Equiv.Perm.isCycleOn_sumCongr_fiber H.betaNext_isCycleOn
    (Equiv.Perm.isCycleOn_of_subsingleton _ _)
  alphaLeft := stabilizeLabel H.alphaLeft r₀
  alphaRight := stabilizeLabel H.alphaRight r₀
  betaLeft := Sum.elim H.betaLeft fun _ => r₀
  betaRight := Sum.elim H.betaRight fun _ => r₀
  borderRegion := H.borderRegion
  crossingCompatible := H.isCrossingCompatible_stabilize r₀
  alphaLeft_inr a := H.alphaLeft_inr a
  alphaRight_inr a := H.alphaRight_inr a
  alphaLeft_symm_inr a := by
    have ha : (.inr a : (Point ⊕ Unit) ⊕ Arc) = Sum.map Sum.inl id (.inr a) := by simp
    rw [ha, stabilizeAlphaNext_symm_map, stabilizeLabel_map, H.alphaLeft_symm_inr]
  alphaRight_symm_inr a := by
    have ha : (.inr a : (Point ⊕ Unit) ⊕ Arc) = Sum.map Sum.inl id (.inr a) := by simp
    rw [ha, stabilizeAlphaNext_symm_map, stabilizeLabel_map, H.alphaRight_symm_inr]
  borderRegion_last := H.borderRegion_last
  regionCovered r := by
    rcases H.regionCovered r with ⟨v, hv⟩ | ⟨p, hp⟩ | ⟨i, hi⟩
    · exact .inl ⟨Sum.map Sum.inl id v, by simpa only [stabilizeLabel_map] using hv⟩
    · exact .inr (.inl ⟨.inl p, hp⟩)
    · exact .inr (.inr ⟨i, hi⟩)

variable (r₀ : Region)

/-- The old points keep their `α`-curves, the `α`-circles now read in `AlphaCircle ⊕ Unit`. -/
@[simp]
theorem stabilize_alpha_inl (p : Point) :
    (H.stabilize r₀).alpha (.inl p) = Sum.map id Sum.inl (H.alpha p) :=
  (rfl)

/-- The new point lies on the new `α`-circle. -/
@[simp]
theorem stabilize_alpha_inr (u : Unit) : (H.stabilize r₀).alpha (.inr u) = .inr (.inr ()) :=
  (rfl)

/-- The old points keep their `β`-circles. -/
@[simp]
theorem stabilize_beta_inl (p : Point) : (H.stabilize r₀).beta (.inl p) = (H.beta p).castSucc :=
  (rfl)

/-- The new point lies on the new last `β`-circle. -/
@[simp]
theorem stabilize_beta_inr (u : Unit) : (H.stabilize r₀).beta (.inr u) = Fin.last g :=
  (rfl)

/-- The ends of the arcs are unchanged. -/
@[simp]
theorem stabilize_arcEnd : (H.stabilize r₀).arcEnd = H.arcEnd :=
  (rfl)

/-- The regions along the boundary are unchanged. -/
@[simp]
theorem stabilize_borderRegion : (H.stabilize r₀).borderRegion = H.borderRegion :=
  (rfl)

/-- The successor of an old node along the `α`-curves is its old successor. -/
@[simp]
theorem stabilize_alphaNext_map (v : Point ⊕ Arc) :
    (H.stabilize r₀).alphaNext (Sum.map Sum.inl id v) = Sum.map Sum.inl id (H.alphaNext v) :=
  stabilizeAlphaNext_map _ v

/-- The predecessor of an old node along the `α`-curves is its old predecessor. -/
@[simp]
theorem stabilize_alphaNext_symm_map (v : Point ⊕ Arc) :
    (H.stabilize r₀).alphaNext.symm (Sum.map Sum.inl id v) =
      Sum.map Sum.inl id (H.alphaNext.symm v) :=
  stabilizeAlphaNext_symm_map _ v

/-- The successor of an old intersection point along the `α`-curves is its old successor. -/
@[simp]
theorem stabilize_alphaNext_inl_inl (p : Point) :
    (H.stabilize r₀).alphaNext (.inl (.inl p)) = Sum.map Sum.inl id (H.alphaNext (.inl p)) :=
  H.stabilize_alphaNext_map r₀ (.inl p)

/-- The predecessor of an old intersection point along the `α`-curves is its old predecessor. -/
@[simp]
theorem stabilize_alphaNext_symm_inl_inl (p : Point) :
    (H.stabilize r₀).alphaNext.symm (.inl (.inl p)) =
      Sum.map Sum.inl id (H.alphaNext.symm (.inl p)) :=
  H.stabilize_alphaNext_symm_map r₀ (.inl p)

/-- The successor of the boundary node of an arc is unchanged. -/
@[simp]
theorem stabilize_alphaNext_inr (a : Arc) :
    (H.stabilize r₀).alphaNext (.inr a) = Sum.map Sum.inl id (H.alphaNext (.inr a)) :=
  H.stabilize_alphaNext_map r₀ (.inr a)

/-- The predecessor of the boundary node of an arc is unchanged. -/
@[simp]
theorem stabilize_alphaNext_symm_inr (a : Arc) :
    (H.stabilize r₀).alphaNext.symm (.inr a) = Sum.map Sum.inl id (H.alphaNext.symm (.inr a)) :=
  H.stabilize_alphaNext_symm_map r₀ (.inr a)

/-- The new point is its own successor on the new `α`-circle. -/
@[simp]
theorem stabilize_alphaNext_inl_inr (u : Unit) :
    (H.stabilize r₀).alphaNext (.inl (.inr u)) = .inl (.inr u) :=
  stabilizeAlphaNext_inl_inr _ u

/-- The new point is its own predecessor on the new `α`-circle. -/
@[simp]
theorem stabilize_alphaNext_symm_inl_inr (u : Unit) :
    (H.stabilize r₀).alphaNext.symm (.inl (.inr u)) = .inl (.inr u) :=
  stabilizeAlphaNext_symm_inl_inr _ u

/-- The region to the left of an old `α`-segment is unchanged. -/
@[simp]
theorem stabilize_alphaLeft_map (v : Point ⊕ Arc) :
    (H.stabilize r₀).alphaLeft (Sum.map Sum.inl id v) = H.alphaLeft v :=
  stabilizeLabel_map _ r₀ v

/-- The region to the right of an old `α`-segment is unchanged. -/
@[simp]
theorem stabilize_alphaRight_map (v : Point ⊕ Arc) :
    (H.stabilize r₀).alphaRight (Sum.map Sum.inl id v) = H.alphaRight v :=
  stabilizeLabel_map _ r₀ v

/-- The region to the left of the `α`-segment starting at an old intersection point is unchanged. -/
@[simp]
theorem stabilize_alphaLeft_inl_inl (p : Point) :
    (H.stabilize r₀).alphaLeft (.inl (.inl p)) = H.alphaLeft (.inl p) :=
  (rfl)

/-- The region to the right of the `α`-segment starting at an old intersection point is
unchanged. -/
@[simp]
theorem stabilize_alphaRight_inl_inl (p : Point) :
    (H.stabilize r₀).alphaRight (.inl (.inl p)) = H.alphaRight (.inl p) :=
  (rfl)

/-- The region to the left of the initial segment of an arc is unchanged. -/
@[simp]
theorem stabilize_alphaLeft_inr (a : Arc) :
    (H.stabilize r₀).alphaLeft (.inr a) = H.alphaLeft (.inr a) :=
  (rfl)

/-- The region to the right of the initial segment of an arc is unchanged. -/
@[simp]
theorem stabilize_alphaRight_inr (a : Arc) :
    (H.stabilize r₀).alphaRight (.inr a) = H.alphaRight (.inr a) :=
  (rfl)

/-- The new `α`-segment has `r₀` to its left. -/
@[simp]
theorem stabilize_alphaLeft_inl_inr (u : Unit) :
    (H.stabilize r₀).alphaLeft (.inl (.inr u)) = r₀ :=
  (rfl)

/-- The new `α`-segment has `r₀` to its right. -/
@[simp]
theorem stabilize_alphaRight_inl_inr (u : Unit) :
    (H.stabilize r₀).alphaRight (.inl (.inr u)) = r₀ :=
  (rfl)

/-- The successor along the `β`-circles: the old one on the old points, and the new point is its
own successor on the new circle. -/
@[simp]
theorem stabilize_betaNext : (H.stabilize r₀).betaNext = Equiv.Perm.sumCongr H.betaNext 1 :=
  (rfl)

/-- The regions to the left of the `β`-segments: `r₀` for the new segment. -/
@[simp]
theorem stabilize_betaLeft : (H.stabilize r₀).betaLeft = Sum.elim H.betaLeft fun _ => r₀ :=
  (rfl)

/-- The regions to the right of the `β`-segments: `r₀` for the new segment. -/
@[simp]
theorem stabilize_betaRight : (H.stabilize r₀).betaRight = Sum.elim H.betaRight fun _ => r₀ :=
  (rfl)

/-- The boundary points are matched by the same arcs. -/
@[simp]
theorem matching_stabilize : (H.stabilize r₀).matching = H.matching := by
  funext i
  obtain ⟨a | a, rfl⟩ := (H.stabilize r₀).arcEnd.surjective i <;>
    simp only [matching_arcEnd_inl, matching_arcEnd_inr] <;> simp

end Construction

section Generator

variable (r₀ : Region)

/-- The generator `x ∪ {x₀}` of the stabilized diagram formed by a generator `x` of the original
diagram and the new point: the points of `x` on the old `β`-circles, and the new point on the new
one. -/
def stabilizeGenerator (x : H.Generator) : (H.stabilize r₀).Generator where
  point := Fin.lastCases (.inr ()) fun j => .inl (x.point j)
  beta_point j := by induction j using Fin.lastCases <;> simp
  alpha_comp_point_injective i j hij := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · exact absurd hij.symm (by simpa using map_inl_ne_inr_inr _ ())
    · exact absurd hij (by simpa using map_inl_ne_inr_inr _ ())
    · simp only [comp_apply, Fin.lastCases_castSucc, stabilize_alpha_inl] at hij
      rw [x.alpha_comp_point_injective (map_id_inl_injective hij)]
  exists_alpha_point_eq_inr := by
    rintro (c | u)
    · obtain ⟨j, hj⟩ := x.exists_alpha_point_eq_inr c
      exact ⟨j.castSucc, by simp [hj]⟩
    · exact ⟨Fin.last g, by simp⟩

/-- On an old `β`-circle, `x ∪ {x₀}` has the point of `x`. -/
@[simp]
theorem stabilizeGenerator_point_castSucc (x : H.Generator) (j : Fin g) :
    (H.stabilizeGenerator r₀ x).point j.castSucc = .inl (x.point j) := by
  simp [stabilizeGenerator]

/-- On the new `β`-circle, `x ∪ {x₀}` has the new point. -/
@[simp]
theorem stabilizeGenerator_point_last (x : H.Generator) :
    (H.stabilizeGenerator r₀ x).point (Fin.last g) = .inr () := by
  simp [stabilizeGenerator]

/-- Distinct generators give distinct generators of the stabilized diagram. -/
theorem stabilizeGenerator_injective : Injective (H.stabilizeGenerator r₀) := by
  intro x y h
  ext j
  simpa using congrArg (fun z : (H.stabilize r₀).Generator => z.point j.castSucc) h

/-- Every generator of the stabilized diagram is `x ∪ {x₀}` for a generator `x` of the original
diagram: its point on the new `β`-circle is the new point, and its other points are old ones. -/
theorem stabilizeGenerator_surjective : Surjective (H.stabilizeGenerator r₀) := by
  intro y
  have hold (j : Fin g) : ∃ q, y.point j.castSucc = .inl q := by
    rcases h : y.point j.castSucc with q | u
    · exact ⟨q, rfl⟩
    · have := y.beta_point j.castSucc
      rw [h, stabilize_beta_inr] at this
      exact absurd this.symm (Fin.castSucc_ne_last j)
  choose q hq using hold
  have hlast : y.point (Fin.last g) = .inr () := by
    rcases h : y.point (Fin.last g) with q' | u
    · have := y.beta_point (Fin.last g)
      rw [h, stabilize_beta_inl] at this
      exact absurd this (Fin.castSucc_ne_last _)
    · rfl
  refine ⟨⟨q, fun j => Fin.castSucc_injective _ ?_, fun i j hij => ?_, fun c => ?_⟩, ?_⟩
  · simpa [hq] using y.beta_point j.castSucc
  · refine Fin.castSucc_injective _ (y.alpha_comp_point_injective ?_)
    simp only [comp_apply, hq, stabilize_alpha_inl]
    exact congrArg _ hij
  · obtain ⟨j, hj⟩ := y.exists_alpha_point_eq_inr (.inl c)
    induction j using Fin.lastCases with
    | last => simp [hlast] at hj
    | cast j =>
      rw [hq, stabilize_alpha_inl] at hj
      exact ⟨j, map_id_inl_injective (a₂ := .inr c) hj⟩
  · ext j
    induction j using Fin.lastCases <;> simp [hq, hlast]

/-- The generators of the stabilized diagram are those of the original diagram, each together with
the new intersection point. -/
noncomputable def stabilizeGeneratorEquiv : H.Generator ≃ (H.stabilize r₀).Generator :=
  Equiv.ofBijective _ ⟨H.stabilizeGenerator_injective r₀, H.stabilizeGenerator_surjective r₀⟩

/-- The equivalence sends `x` to `x ∪ {x₀}`. -/
@[simp]
theorem stabilizeGeneratorEquiv_apply (x : H.Generator) :
    H.stabilizeGeneratorEquiv r₀ x = H.stabilizeGenerator r₀ x :=
  (rfl)

/-- The inverse equivalence forgets the new point. -/
@[simp]
theorem stabilizeGeneratorEquiv_symm_apply (x : H.Generator) :
    (H.stabilizeGeneratorEquiv r₀).symm (H.stabilizeGenerator r₀ x) = x :=
  (H.stabilizeGeneratorEquiv r₀).symm_apply_eq.mpr rfl

/-- **The occupied arcs are unchanged**: the new point of `x ∪ {x₀}` lies on an `α`-circle, and the
other points are those of `x`. -/
@[simp]
theorem occupied_stabilizeGenerator (x : H.Generator) :
    (H.stabilize r₀).occupied (H.stabilizeGenerator r₀ x) = H.occupied x := by
  ext a
  simp only [BorderedHeegaardIntersectionSystem.mem_occupied, Fin.exists_fin_succ',
    stabilizeGenerator_point_castSucc, stabilize_alpha_inl, stabilizeGenerator_point_last,
    stabilize_alpha_inr, reduceCtorEq, or_false]
  exact exists_congr fun j => map_id_inl_injective.eq_iff (b := .inl a)

section Idempotents

variable [DecidableEq Arc] (R : Type*) [CommSemiring R] {α : Type*} [LinearOrder α] [Fintype α]
  (M : α → Arc)

/-- The idempotent `I_A(x ∪ {x₀})` of the type `A` module of the stabilized diagram is `I_A(x)`. -/
@[simp]
theorem typeAIdem_stabilizeGenerator (x : H.Generator) :
    (H.stabilize r₀).typeAIdem R M (H.stabilizeGenerator r₀ x) = H.typeAIdem R M x := by
  simp only [BorderedHeegaardIntersectionSystem.typeAIdem_def, occupied_stabilizeGenerator]

/-- The idempotent `I_D(x ∪ {x₀})` of the type `D` structure of the stabilized diagram is
`I_D(x)`. -/
@[simp]
theorem typeDIdem_stabilizeGenerator [Fintype Arc] (x : H.Generator) :
    (H.stabilize r₀).typeDIdem R M (H.stabilizeGenerator r₀ x) = H.typeDIdem R M x := by
  simp only [BorderedHeegaardIntersectionSystem.typeDIdem_def, occupied_stabilizeGenerator]

end Idempotents

/-- The `0`-chain of `x ∪ {x₀}` at the old intersection points is that of `x`. -/
@[simp]
theorem generatorChain_stabilizeGenerator_inl (x : H.Generator) (q : Point) :
    (H.stabilize r₀).generatorChain (H.stabilizeGenerator r₀ x) (.inl q) =
      H.generatorChain x q := by
  classical
  simp [BorderedHeegaardIntersectionSystem.generatorChain_apply]

/-- The `0`-chain of `x ∪ {x₀}` is `1` at the new intersection point. -/
@[simp]
theorem generatorChain_stabilizeGenerator_inr (x : H.Generator) (u : Unit) :
    (H.stabilize r₀).generatorChain (H.stabilizeGenerator r₀ x) (.inr u) = 1 := by
  classical
  simp [BorderedHeegaardIntersectionSystem.generatorChain_apply]

end Generator

section Domain

variable (r₀ : Region)

/-- The border class of a domain is unchanged, since the regions along the boundary are. -/
@[simp]
theorem borderClass_stabilize : (H.stabilize r₀).borderClass = H.borderClass := by
  ext D i
  simp

/-- At an old node, the boundary of the `α`-part of the boundary of a domain in the stabilized
diagram is that in the original diagram. -/
theorem alphaArcBoundary_alphaBoundary_stabilize_map (D : Region → ℤ) (v : Point ⊕ Arc) :
    (H.stabilize r₀).alphaArcBoundary ((H.stabilize r₀).alphaBoundary D) (Sum.map Sum.inl id v) =
      H.alphaArcBoundary (H.alphaBoundary D) v := by
  simp

/-- At an old intersection point, the boundary of the `α`-part of the boundary of a domain in the
stabilized diagram is that in the original diagram. -/
theorem alphaArcBoundary_alphaBoundary_stabilize_inl_inl (D : Region → ℤ) (p : Point) :
    (H.stabilize r₀).alphaArcBoundary ((H.stabilize r₀).alphaBoundary D) (.inl (.inl p)) =
      H.alphaArcBoundary (H.alphaBoundary D) (.inl p) :=
  H.alphaArcBoundary_alphaBoundary_stabilize_map r₀ D (.inl p)

/-- At the boundary node of an arc, the boundary of the `α`-part of the boundary of a domain in the
stabilized diagram is that in the original diagram. -/
theorem alphaArcBoundary_alphaBoundary_stabilize_inr (D : Region → ℤ) (a : Arc) :
    (H.stabilize r₀).alphaArcBoundary ((H.stabilize r₀).alphaBoundary D) (.inr a) =
      H.alphaArcBoundary (H.alphaBoundary D) (.inr a) :=
  H.alphaArcBoundary_alphaBoundary_stabilize_map r₀ D (.inr a)

/-- The new `α`-segment has `r₀` on both sides, so the boundary of the `α`-part of the boundary of
a domain vanishes at the new point. -/
theorem alphaArcBoundary_alphaBoundary_stabilize_inl_inr (D : Region → ℤ) (u : Unit) :
    (H.stabilize r₀).alphaArcBoundary ((H.stabilize r₀).alphaBoundary D) (.inl (.inr u)) = 0 := by
  simp

/-- At an old intersection point, the boundary of the `β`-part of the boundary of a domain in the
stabilized diagram is that in the original diagram. -/
theorem betaArcBoundary_betaBoundary_stabilize_inl (D : Region → ℤ) (p : Point) :
    (H.stabilize r₀).betaArcBoundary ((H.stabilize r₀).betaBoundary D) (.inl p) =
      H.betaArcBoundary (H.betaBoundary D) p := by
  simp

/-- The new `β`-segment has `r₀` on both sides, so the boundary of the `β`-part of the boundary of
a domain vanishes at the new point. -/
theorem betaArcBoundary_betaBoundary_stabilize_inr (D : Region → ℤ) (u : Unit) :
    (H.stabilize r₀).betaArcBoundary ((H.stabilize r₀).betaBoundary D) (.inr u) = 0 := by
  simp

variable {r₀} {x y : H.Generator}

/-- **Domains are unchanged.** A domain connects `x ∪ {x₀}` to `y ∪ {x₀}` in the stabilized
diagram exactly when it connects `x` to `y` in the original diagram. -/
theorem isDomainBetween_stabilize_iff {D : Region → ℤ} :
    (H.stabilize r₀).IsDomainBetween (H.stabilizeGenerator r₀ x) (H.stabilizeGenerator r₀ y) D ↔
      H.IsDomainBetween x y D := by
  simp only [isDomainBetween_iff, funext_iff, Sum.forall, Pi.sub_apply,
    alphaArcBoundary_alphaBoundary_stabilize_inl_inl,
    alphaArcBoundary_alphaBoundary_stabilize_inl_inr, betaArcBoundary_betaBoundary_stabilize_inl,
    betaArcBoundary_betaBoundary_stabilize_inr, generatorChain_stabilizeGenerator_inl,
    generatorChain_stabilizeGenerator_inr, sub_self, forall_const, and_true]

/-- **The `ε`-classes are unchanged.** The generators `x ∪ {x₀}` and `y ∪ {x₀}` of the stabilized
diagram are in the same `ε`-class exactly when `x` and `y` are. -/
theorem epsilon_stabilize_eq_zero_iff [Finite Point] :
    (H.stabilize r₀).epsilon (H.stabilizeGenerator r₀ x) (H.stabilizeGenerator r₀ y) = 0 ↔
      H.epsilon x y = 0 := by
  simp only [epsilon_eq_zero_iff, isDomainBetween_stabilize_iff]

variable (r₀)

/-- The stabilized diagram has the same periodic domains as the original diagram. -/
@[simp]
theorem periodicDomains_stabilize : (H.stabilize r₀).periodicDomains = H.periodicDomains := by
  ext P
  simp only [mem_periodicDomains_iff, stabilize_borderRegion, funext_iff, Sum.forall,
    Pi.zero_apply, alphaArcBoundary_alphaBoundary_stabilize_inl_inl,
    alphaArcBoundary_alphaBoundary_stabilize_inl_inr, alphaArcBoundary_alphaBoundary_stabilize_inr,
    betaArcBoundary_betaBoundary_stabilize_inl, betaArcBoundary_betaBoundary_stabilize_inr,
    forall_const, and_true]

/-- The stabilized diagram has the same provincial periodic domains as the original diagram. -/
@[simp]
theorem provincialPeriodicDomains_stabilize :
    (H.stabilize r₀).provincialPeriodicDomains = H.provincialPeriodicDomains := by
  ext P
  simp only [mem_provincialPeriodicDomains_iff, periodicDomains_stabilize, borderClass_stabilize]

/-- The stabilized diagram is admissible exactly when the original diagram is. -/
@[simp]
theorem admissible_stabilize_iff : (H.stabilize r₀).Admissible ↔ H.Admissible := by
  simp only [admissible_iff, periodicDomains_stabilize]

/-- The stabilized diagram is provincially admissible exactly when the original diagram is. -/
@[simp]
theorem provinciallyAdmissible_stabilize_iff :
    (H.stabilize r₀).ProvinciallyAdmissible ↔ H.ProvinciallyAdmissible := by
  simp only [provinciallyAdmissible_iff, provincialPeriodicDomains_stabilize]

end Domain

section Grading

variable (r₀ : Region)

/-- The point measure of a domain at an old intersection point is unchanged. -/
theorem pointMeasure_stabilize_inl (D : Region → ℤ) (p : Point) :
    (H.stabilize r₀).pointMeasure D (.inl p) = H.pointMeasure D p := by
  simp

/-- All four corners at the new intersection point lie in `r₀`, so the point measure there is the
multiplicity at `r₀`. -/
theorem pointMeasure_stabilize_inr (D : Region → ℤ) (u : Unit) :
    (H.stabilize r₀).pointMeasure D (.inr u) = D r₀ := by
  simp only [pointMeasure_apply, stabilize_alphaNext_symm_inl_inr, stabilize_alphaLeft_inl_inr,
    stabilize_alphaRight_inl_inr]
  ring

/-- The multiplicities of a domain at the points of the boundary are unchanged. -/
@[simp]
theorem borderPointMultiplicity_stabilize :
    (H.stabilize r₀).borderPointMultiplicity = H.borderPointMultiplicity := by
  ext D i
  simp

/-- The point measure of a domain at `x ∪ {x₀}` is its point measure at `x` plus its
multiplicity at `r₀`. -/
theorem generatorPointMeasure_stabilizeGenerator (x : H.Generator) (D : Region → ℤ) :
    (H.stabilize r₀).generatorPointMeasure (H.stabilizeGenerator r₀ x) D =
      H.generatorPointMeasure x D + D r₀ := by
  simp only [generatorPointMeasure_apply, Fin.sum_univ_castSucc, stabilizeGenerator_point_castSucc,
    stabilizeGenerator_point_last, pointMeasure_stabilize_inl, pointMeasure_stabilize_inr]

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The Euler measure of a domain in the stabilized diagram, whose region `r₀` has one less Euler
characteristic (`TauCeti.HeegaardRegionSystem.stabilizeEuler`) and four more corners, is its Euler
measure in the original diagram minus `2 D(r₀)`. -/
theorem eulerMeasure_stabilize (χ D : Region → ℤ) :
    (H.stabilize r₀).eulerMeasure (HeegaardRegionSystem.stabilizeEuler χ r₀) D =
      H.eulerMeasure χ D - 2 * D r₀ := by
  have hχ : ∑ r, (((χ r - (Pi.single r₀ 1 : Region → ℤ) r : ℤ) : ℚ)) * D r =
      ∑ r, (χ r : ℚ) * D r - D r₀ := by
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  simp only [eulerMeasure_eq_sub_sum_pointMeasure, HeegaardRegionSystem.stabilizeEuler_apply,
    Fintype.sum_sum_type, pointMeasure_stabilize_inl, pointMeasure_stabilize_inr,
    Fintype.sum_unique, borderPointMultiplicity_stabilize, hχ]
  ring

/-- **The grading of domains is unchanged.** The grading `g'(D)` of a domain from `x ∪ {x₀}` to
`y ∪ {x₀}` in the stabilized diagram is its grading from `x` to `y` in the original diagram: the
Euler measure loses `2 D(r₀)`, and the point measures at the two generators each gain `D(r₀)`. -/
@[simp]
theorem domainGrading_stabilize (χ : Region → ℤ) (x y : H.Generator) (D : Region → ℤ) :
    (H.stabilize r₀).domainGrading (HeegaardRegionSystem.stabilizeEuler χ r₀)
        (H.stabilizeGenerator r₀ x) (H.stabilizeGenerator r₀ y) D = H.domainGrading χ x y D := by
  ext
  · simp only [domainGrading_maslov, eulerMeasure_stabilize,
      generatorPointMeasure_stabilizeGenerator]
    ring
  · simp only [domainGrading_boundary, borderClass_stabilize]

/-- The gradings `P(x ∪ {x₀})` of the periodic domains at `x ∪ {x₀}` are the gradings `P(x)` of
the periodic domains at `x`. -/
@[simp]
theorem periodicGradings_stabilize (χ : Region → ℤ) (x : H.Generator) :
    (H.stabilize r₀).periodicGradings (HeegaardRegionSystem.stabilizeEuler χ r₀)
        (H.stabilizeGenerator r₀ x) = H.periodicGradings χ x := by
  ext a
  simp only [mem_periodicGradings_iff, periodicDomains_stabilize, domainGrading_stabilize]

end Grading

end BorderedHeegaardRegionSystem

end TauCeti
