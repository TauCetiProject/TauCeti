/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.FingerMove.Left
public import TauCeti.LowDimTopology.Bordered.Grading.Glue
public import TauCeti.LowDimTopology.Bordered.Torus.Glue

/-!
# A finger move making the mirror solid torus admissible, and the hat homology of `S¹ × S²`

Gluing the mirror solid-torus diagram `TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorus` to
the solid-torus diagram `TauCeti.BorderedHeegaardRegionSystem.solidTorus` gives a diagram of genus
two of `S¹ × S²` which is not weakly admissible and has no generator
(`TauCeti.LowDimTopology.Bordered.Torus.Glue`). Lipshitz, Ozsváth and Thurston make bordered
diagrams admissible by isotopies of the `α`-curves, built from finger moves. This file performs one
finger move on `mirrorSolidTorus`, which makes it admissible, and computes the hat homology of the
glued diagram: it has rank two, the rank of `\widehat{HF}(S¹ × S²)`.

**The finger move.** In the punctured square of `mirrorSolidTorus`, the arc `1` is the bottom side,
running from the point `2` on the right to the point `0` on the left and meeting no `β`-circle,
the arc `0` is the left side, and the `β`-circle is the horizontal line `y = 1/2`, oriented to the
right, with the region `0` of the basepoint below it and the region `1` above it. Push a finger of
the arc `1`, near its start, down through the region `1` and across the `β`-circle
(`TauCeti.BorderedHeegaardRegionSystem.mirrorFingerPath`). The `β`-circle has the region `1` on its
left, so this is the move `TauCeti.BorderedHeegaardRegionSystem.leftFingerMove`, and the result is
`TauCeti.BorderedHeegaardRegionSystem.fingerMirrorSolidTorus`. The finger meets the `β`-circle in
the new points `Sum.inr 0` and then `Sum.inr 1` along the arc `1`, which follow each other in the
opposite order along the `β`-circle. It cuts the region `1` into the piece `Sum.inr 0` on its
right, beside the boundary interval `2`, and the piece `Sum.inl 1` on its left, beside the interval
`1`; below the `β`-circle its tip is the bigon `Sum.inr 1`, and its inside above the `β`-circle
belongs to the region `Sum.inl 0` of the basepoint. The incidence data of the new diagram are
`TauCeti.BorderedHeegaardRegionSystem.fingerMirrorSolidTorus_alphaLeft` and the lemmas after it.

**Admissibility.** The periodic domains of `mirrorSolidTorus` are the multiples of its region `1`.
The transported region has multiplicity `1` on the two pieces of the old region `1` and `-1` on the
tip, so every nonzero periodic domain of the new diagram has coefficients of both signs
(`TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_fingerMirrorSolidTorus_iff`): the new
diagram is admissible (`TauCeti.BorderedHeegaardRegionSystem.admissible_fingerMirrorSolidTorus`),
while `mirrorSolidTorus` is not.

**The glued diagram.** Gluing `fingerMirrorSolidTorus` to `solidTorus` gives the closed diagram
`TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorus` of genus two, which is weakly
admissible since one piece is admissible and the other provincially admissible
(`TauCeti.BorderedHeegaardRegionSystem.weaklyAdmissible_glueFingerMirrorSolidTorus`). It has three
regions (`TauCeti.BorderedHeegaardRegionSystem.glueRegion_fingerMirrorSolidTorus_cases`): the region
`A` of the basepoint, glued from the regions `0` of the two pieces; the region `B`, in which the two
pieces of the old region `1` are joined across the boundary through the region `1` of
`solidTorus`; and the tip `T`. In the statements they are the glued regions of `Sum.inl 0`,
`Sum.inl 1` and `Sum.inr 1`. The generator of `solidTorus` occupies the arc `0`, so a generator of
the glued diagram has its other point on the arc `1`, at one of the two new points: there are two
generators (`TauCeti.BorderedHeegaardRegionSystem.card_generator_glueFingerMirrorSolidTorus`),
told apart by their multiplicity `n(x)` at `Sum.inr 1`. A domain `D` connects `x` to `y` exactly
when `D(B) + D(T) - 2 D(A) = n(x) - n(y)`
(`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_glueFingerMirrorSolidTorus_iff`), and its
Maslov index is `∑ χ(R) D(R)`, the point measures at the four intersection points cancelling
(`TauCeti.BorderedHeegaardRegionSystem.maslovIndex_glueFingerMirrorSolidTorus`).

**The hat homology.** So the hat differential counts only the domains `B` and `T` from the generator
at `Sum.inr 1` to the generator at `Sum.inr 0`, each when its region has Euler characteristic one
(`TauCeti.BorderedHeegaardRegionSystem.mem_hatDomains_glueFingerMirrorSolidTorus_iff`,
`TauCeti.BorderedHeegaardRegionSystem.hatCoefficient_glueFingerMirrorSolidTorus`). It vanishes
exactly when both or neither of `B` and `T` have Euler characteristic one
(`TauCeti.BorderedHeegaardRegionSystem.hatDifferential_glueFingerMirrorSolidTorus_eq_zero_iff`).
Both are discs: `T` is a bigon, and `B` is made of three discs joined along two boundary intervals.
So for the actual Euler characteristics the two bigons cancel modulo two, and the hat homology has
rank two (`TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueFingerMirrorSolidTorus`).
For the Euler characteristics `TauCeti.BorderedHeegaardRegionSystem.glueEulerChar` of the glued
regions when every region of both pieces is a disc, `B` and `T` indeed have Euler characteristic
one (`TauCeti.BorderedHeegaardRegionSystem.glueEulerChar_fingerMirrorSolidTorus_inl_one` and
`TauCeti.BorderedHeegaardRegionSystem.glueEulerChar_fingerMirrorSolidTorus_inr_one`), so then the
hat differential vanishes and the rank is two unconditionally
(`finrank_hatHomology_glueFingerMirrorSolidTorus_glueEulerChar` in the same namespace).
This is the pattern of the genus-one diagram `TauCeti.HeegaardRegionSystem.circleTimesSphere`. For
every choice of Euler characteristics, the hat differential squares to zero
(`hatDifferential_glueFingerMirrorSolidTorus_comp_self_eq_zero` in the same namespace).
That the incidence data come from actual surfaces of genus two, and that the diagram presents
`S¹ × S²`, is geometric and not part of this file.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.mirrorFingerPath`: the finger path of the move.
* `TauCeti.BorderedHeegaardRegionSystem.fingerMirrorSolidTorus`: the mirror solid-torus diagram
  after the finger move.
* `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorus`: the closed diagram obtained by
  gluing it to `solidTorus`.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_fingerMirrorSolidTorus_iff`,
  `TauCeti.BorderedHeegaardRegionSystem.admissible_fingerMirrorSolidTorus`: the periodic domains
  of the new diagram, and its admissibility.
* `TauCeti.BorderedHeegaardRegionSystem.weaklyAdmissible_glueFingerMirrorSolidTorus`: the glued
  diagram is weakly admissible.
* `TauCeti.BorderedHeegaardRegionSystem.card_generator_glueFingerMirrorSolidTorus`: it has two
  generators.
* `TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_glueFingerMirrorSolidTorus_iff`,
  `TauCeti.BorderedHeegaardRegionSystem.maslovIndex_glueFingerMirrorSolidTorus`: its domains and
  their Maslov indices.
* `TauCeti.BorderedHeegaardRegionSystem.hatDifferential_glueFingerMirrorSolidTorus_eq_zero_iff`,
  `TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueFingerMirrorSolidTorus`: when its
  hat differential vanishes, and then its hat homology has rank two.
* `TauCeti.BorderedHeegaardRegionSystem.glueEulerChar_fingerMirrorSolidTorus_inl_one`,
  `finrank_hatHomology_glueFingerMirrorSolidTorus_glueEulerChar` in the same namespace: for the
  Euler characteristics of the glued discs its hat homology has rank two.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4
  (bordered Heegaard diagrams, their gluing and admissibility, achieved by isotopies of the
  `α`-curves), Lemma 4.33 (admissibility of the glued diagram) and Chapter 11 (solid tori).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5 (finger moves making a diagram
  admissible).
-/

public section

noncomputable section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

/-- **The finger path of the move on the mirror solid torus**, a finger path of the diagram with
the `β`-circle reversed. The finger leaves the arc `1` from its initial segment, which has the
region `1` on its left, and crosses the `β`-arc ending at the intersection point `()`, which has
the region `1` on its left too. It cuts off the right part of the region `1`: the piece bounded by
the first part of the arc `1`, the first part of the `β`-arc, the right side of the initial segment
of the arc `0` and the boundary interval `2`. -/
def mirrorFingerPath : FingerPath Unit (Fin 2) 4 :=
  ⟨.inr 1, (), {.inr 1}, {.inr 0}, ∅, {()}, {2}⟩

/-! The data of `TauCeti.BorderedHeegaardRegionSystem.mirrorFingerPath`. -/

@[simp] theorem mirrorFingerPath_alphaStart : mirrorFingerPath.alphaStart = .inr 1 := (rfl)
@[simp] theorem mirrorFingerPath_betaStart : mirrorFingerPath.betaStart = () := (rfl)
@[simp] theorem mirrorFingerPath_alphaLeftCut : mirrorFingerPath.alphaLeftCut = {.inr 1} := (rfl)
@[simp] theorem mirrorFingerPath_alphaRightCut : mirrorFingerPath.alphaRightCut = {.inr 0} := (rfl)
@[simp] theorem mirrorFingerPath_betaLeftCut : mirrorFingerPath.betaLeftCut = ∅ := (rfl)
@[simp] theorem mirrorFingerPath_betaRightCut : mirrorFingerPath.betaRightCut = {()} := (rfl)
@[simp] theorem mirrorFingerPath_borderCut : mirrorFingerPath.borderCut = {2} := (rfl)

private theorem mirror_fingerMoveAlphaNext_symm_inr_zero :
    (mirrorSolidTorus.fingerMoveAlphaNext mirrorFingerPath).symm (.inr 0) = .inl (.inl ()) := by
  have h := mirrorSolidTorus.fingerMoveAlphaNext_symm_fingerMoveNode_of_ne mirrorFingerPath
    (v := .inr 0) (by simp [mirrorSolidTorus_alphaNext, Equiv.swap_apply_of_ne_of_ne])
  simpa [mirrorSolidTorus_alphaNext, fingerMoveNode_inl, fingerMoveNode_inr] using h

private theorem mirror_fingerMoveAlphaNext_symm_inr_one :
    (mirrorSolidTorus.fingerMoveAlphaNext mirrorFingerPath).symm (.inr 1) = .inl (.inr 1) := by
  have h := mirrorSolidTorus.fingerMoveAlphaNext_symm_fingerMoveNode_alphaNext_alphaStart
    mirrorFingerPath
  simpa [mirrorSolidTorus_alphaNext, fingerMoveNode_inr, Equiv.swap_apply_of_ne_of_ne] using h

private theorem mirror_fingerMoveAlphaNext_symm_inl_inl :
    (mirrorSolidTorus.fingerMoveAlphaNext mirrorFingerPath).symm (.inl (.inl ())) = .inr 0 := by
  have h := mirrorSolidTorus.fingerMoveAlphaNext_symm_fingerMoveNode_of_ne mirrorFingerPath
    (v := .inl ()) (by simp [mirrorSolidTorus_alphaNext, Equiv.swap_apply_of_ne_of_ne])
  simpa [mirrorSolidTorus_alphaNext, fingerMoveNode_inl, fingerMoveNode_inr] using h

private theorem mirror_reverseBeta_fingerMoveBetaNext_symm_inl (u : Unit) :
    (mirrorSolidTorus.reverseBeta.fingerMoveBetaNext mirrorFingerPath).symm (.inl u) = .inr 1 := by
  simpa using mirrorSolidTorus.reverseBeta.fingerMoveBetaNext_symm_inl_betaNext_betaStart
    mirrorFingerPath

/-- `TauCeti.BorderedHeegaardRegionSystem.mirrorFingerPath` is a finger path of the mirror
solid-torus diagram with the `β`-circle reversed: the recorded sides and interval lie in the
region `1`, and the relabelled corners still meet consistently. -/
theorem isFingerPath_mirrorFingerPath :
    mirrorSolidTorus.reverseBeta.IsFingerPath mirrorFingerPath where
  alphaLeft_alphaStart_eq_betaRight_betaStart := by simp [mirrorSolidTorus_alphaLeft]
  alphaStart_mem_alphaLeftCut := by simp
  alphaStart_notMem_alphaRightCut := by simp
  betaStart_notMem_betaLeftCut := by simp
  betaStart_mem_betaRightCut := by simp
  alphaLeft_eq_of_mem_alphaLeftCut := by simp
  alphaRight_eq_of_mem_alphaRightCut := by
    simp [mirrorSolidTorus_alphaLeft, mirrorSolidTorus_alphaRight]
  betaLeft_eq_of_mem_betaLeftCut := by simp
  betaRight_eq_of_mem_betaRightCut := by simp [mirrorSolidTorus_alphaLeft]
  borderRegion_eq_of_mem_borderCut := by
    simp [mirrorSolidTorus_alphaLeft, mirrorSolidTorus_borderRegion]
  crossingCompatible q := by
    obtain ⟨⟩ := q
    rw [HeegaardRegionSystem.isCrossingCompatible_iff]
    simp [mirrorSolidTorus_alphaLeft, mirrorSolidTorus_alphaRight,
      mirror_reverseBeta_fingerMoveBetaNext_symm_inl,
      mirror_fingerMoveAlphaNext_symm_inl_inl]
  alphaLeft_inr a := by
    fin_cases a <;> simp [mirrorSolidTorus_alphaLeft, mirrorSolidTorus_borderRegion,
      mirrorSolidTorus_arcEnd, fingerMoveBorderRegion_apply]
  alphaRight_inr a := by
    fin_cases a <;> simp [mirrorSolidTorus_alphaRight, mirrorSolidTorus_borderRegion,
      mirrorSolidTorus_arcEnd, fingerMoveBorderRegion_apply]
  alphaLeft_symm_inr a := by
    fin_cases a <;> simp [mirrorSolidTorus_alphaLeft, mirrorSolidTorus_borderRegion,
      mirrorSolidTorus_arcEnd, fingerMoveBorderRegion_apply,
      mirror_fingerMoveAlphaNext_symm_inr_zero, mirror_fingerMoveAlphaNext_symm_inr_one]
  alphaRight_symm_inr a := by
    fin_cases a <;> simp [mirrorSolidTorus_alphaRight, mirrorSolidTorus_borderRegion,
      mirrorSolidTorus_arcEnd, fingerMoveBorderRegion_apply,
      mirror_fingerMoveAlphaNext_symm_inr_zero, mirror_fingerMoveAlphaNext_symm_inr_one]
  borderRegion_last := by simp [mirrorSolidTorus_borderRegion, fingerMoveBorderRegion_apply]

/-- **The mirror solid torus after the finger move**: the diagram
`TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorus` with a finger of its arc `1` pushed across
its `β`-circle along `TauCeti.BorderedHeegaardRegionSystem.mirrorFingerPath`. Its intersection
points are the old point `()` on the arc `0` and the new points `Sum.inr 0` and `Sum.inr 1` on the
arc `1`; its regions are the region `Sum.inl 0` of the basepoint, the two pieces `Sum.inl 1` and
`Sum.inr 0` of the old region `1`, and the tip `Sum.inr 1` of the finger. -/
def fingerMirrorSolidTorus : BorderedHeegaardRegionSystem 1 4 (Fin 2) Empty (Unit ⊕ Fin 2)
    (Fin 2 ⊕ Fin 2) :=
  mirrorSolidTorus.leftFingerMove isFingerPath_mirrorFingerPath

/-- `fingerMirrorSolidTorus` is the finger move of `mirrorSolidTorus` along
`mirrorFingerPath`. -/
theorem fingerMirrorSolidTorus_def :
    fingerMirrorSolidTorus = mirrorSolidTorus.leftFingerMove isFingerPath_mirrorFingerPath :=
  (rfl)

/-- The point `()` lies on the arc `0`, the new points on the arc `1`. -/
theorem fingerMirrorSolidTorus_alpha :
    fingerMirrorSolidTorus.alpha = Sum.elim (fun _ ↦ .inl 0) fun _ ↦ .inl 1 := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alpha]
  ext (_ | _) <;> simp [alphaCurve_inr]

/-- The point `()` lies on the arc `0`. -/
@[simp]
theorem fingerMirrorSolidTorus_alpha_inl (u : Unit) :
    fingerMirrorSolidTorus.alpha (.inl u) = .inl 0 := by
  rw [fingerMirrorSolidTorus_alpha, Sum.elim_inl]

/-- The new points lie on the arc `1`. -/
@[simp]
theorem fingerMirrorSolidTorus_alpha_inr (k : Fin 2) :
    fingerMirrorSolidTorus.alpha (.inr k) = .inl 1 := by
  rw [fingerMirrorSolidTorus_alpha, Sum.elim_inr]

/-- The arcs end where those of `mirrorSolidTorus` do: the arc `0` runs from the point `1` to the
point `3`, the arc `1` from the point `2` to the point `0`. -/
theorem fingerMirrorSolidTorus_arcEnd :
    ⇑fingerMirrorSolidTorus.arcEnd = Sum.elim ![1, 2] ![3, 0] := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_arcEnd, mirrorSolidTorus_arcEnd]

/-- The regions to the left of the `α`-segments, indexed by their starting nodes: the segments
from `()`, from `Sum.inr 0` and from `Sum.inr 1`, then the initial segments of the arcs `0`
and `1`. -/
theorem fingerMirrorSolidTorus_alphaLeft : fingerMirrorSolidTorus.alphaLeft =
    Sum.elim (Sum.elim (fun _ ↦ .inl 0) ![.inl 0, .inl 1]) ![.inl 1, .inr 0] := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaLeft]
  ext ((_ | k) | k)
  · simp [mirrorSolidTorus_alphaLeft]
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp [mirrorSolidTorus_alphaLeft]
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp [mirrorSolidTorus_alphaLeft]

/-- The regions to the right of the `α`-segments, indexed by their starting nodes as in
`TauCeti.BorderedHeegaardRegionSystem.fingerMirrorSolidTorus_alphaLeft`. -/
theorem fingerMirrorSolidTorus_alphaRight : fingerMirrorSolidTorus.alphaRight =
    Sum.elim (Sum.elim (fun _ ↦ .inl 0) ![.inr 1, .inl 0]) ![.inr 0, .inl 0] := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaRight]
  ext ((_ | k) | k)
  · simp [mirrorSolidTorus_alphaRight]
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp [mirrorSolidTorus_alphaRight]
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp [mirrorSolidTorus_alphaRight]

/-- Along the arc `0`, the point `()` follows the boundary node of the arc. -/
@[simp]
theorem fingerMirrorSolidTorus_alphaNext_symm_inl_inl :
    fingerMirrorSolidTorus.alphaNext.symm (.inl (.inl ())) = .inr 0 := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaNext, mirror_fingerMoveAlphaNext_symm_inl_inl]

/-- Along the arc `1`, the new point `Sum.inr 0` follows the boundary node of the arc. -/
@[simp]
theorem fingerMirrorSolidTorus_alphaNext_symm_inl_inr_zero :
    fingerMirrorSolidTorus.alphaNext.symm (.inl (.inr 0)) = .inr 1 := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaNext]
  simp [fingerMoveNode_inr]

/-- Along the arc `1`, the new point `Sum.inr 1` follows `Sum.inr 0`. -/
@[simp]
theorem fingerMirrorSolidTorus_alphaNext_symm_inl_inr_one :
    fingerMirrorSolidTorus.alphaNext.symm (.inl (.inr 1)) = .inl (.inr 0) := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaNext]
  exact mirrorSolidTorus.fingerMoveAlphaNext_symm_inl_inr_one mirrorFingerPath

/-- The arc `0` ends after the point `()`. -/
@[simp]
theorem fingerMirrorSolidTorus_alphaNext_symm_inr_zero :
    fingerMirrorSolidTorus.alphaNext.symm (.inr 0) = .inl (.inl ()) := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaNext,
    mirror_fingerMoveAlphaNext_symm_inr_zero]

/-- The arc `1` ends after the new point `Sum.inr 1`. -/
@[simp]
theorem fingerMirrorSolidTorus_alphaNext_symm_inr_one :
    fingerMirrorSolidTorus.alphaNext.symm (.inr 1) = .inl (.inr 1) := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaNext, mirror_fingerMoveAlphaNext_symm_inr_one]

/-- Along the `β`-circle, the point `()` follows `Sum.inr 0`. -/
@[simp]
theorem fingerMirrorSolidTorus_betaNext_symm_inl :
    fingerMirrorSolidTorus.betaNext.symm (.inl ()) = .inr 0 := by
  rw [Equiv.symm_apply_eq, fingerMirrorSolidTorus_def]
  exact (leftFingerMove_betaNext_inr_zero _ _).symm

/-- Along the `β`-circle, the new point `Sum.inr 0` follows `Sum.inr 1`. -/
@[simp]
theorem fingerMirrorSolidTorus_betaNext_symm_inr_zero :
    fingerMirrorSolidTorus.betaNext.symm (.inr 0) = .inr 1 := by
  rw [Equiv.symm_apply_eq, fingerMirrorSolidTorus_def, leftFingerMove_betaNext_inr_one]

/-- Along the `β`-circle, the new point `Sum.inr 1` follows `()`. -/
@[simp]
theorem fingerMirrorSolidTorus_betaNext_symm_inr_one :
    fingerMirrorSolidTorus.betaNext.symm (.inr 1) = .inl () := by
  rw [Equiv.symm_apply_eq, fingerMirrorSolidTorus_def]
  exact (mirrorSolidTorus.leftFingerMove_betaNext_inl_betaNext_symm_betaStart _).symm

/-- The regions to the left of the `β`-arcs starting at `()`, `Sum.inr 0` and `Sum.inr 1`: the
two pieces of the old region `1`, and the inside of the finger, which belongs to the region of the
basepoint. -/
theorem fingerMirrorSolidTorus_betaLeft :
    fingerMirrorSolidTorus.betaLeft = Sum.elim (fun _ ↦ .inl 1) ![.inr 0, .inl 0] := by
  ext (_ | k)
  · simp [fingerMirrorSolidTorus_def, mirror_reverseBeta_fingerMoveBetaNext_symm_inl]
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp [fingerMirrorSolidTorus_def, mirrorSolidTorus_alphaRight]

/-- The `β`-arc starting at `()` has the left piece `Sum.inl 1` of the old region `1` on its
left. -/
@[simp]
theorem fingerMirrorSolidTorus_betaLeft_inl (u : Unit) :
    fingerMirrorSolidTorus.betaLeft (.inl u) = .inl 1 := by
  rw [fingerMirrorSolidTorus_betaLeft, Sum.elim_inl]

/-- The `β`-arc starting at `Sum.inr 0` has the right piece `Sum.inr 0` of the old region `1` on
its left. -/
@[simp]
theorem fingerMirrorSolidTorus_betaLeft_inr_zero :
    fingerMirrorSolidTorus.betaLeft (.inr 0) = .inr 0 := by
  rw [fingerMirrorSolidTorus_betaLeft, Sum.elim_inr, Matrix.cons_val_zero]

/-- The `β`-arc starting at `Sum.inr 1` has the inside of the finger, in the region of the
basepoint, on its left. -/
@[simp]
theorem fingerMirrorSolidTorus_betaLeft_inr_one :
    fingerMirrorSolidTorus.betaLeft (.inr 1) = .inl 0 := by
  rw [fingerMirrorSolidTorus_betaLeft, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The regions to the right of the `β`-arcs starting at `()`, `Sum.inr 0` and `Sum.inr 1`: the
region of the basepoint, and the tip of the finger. -/
theorem fingerMirrorSolidTorus_betaRight :
    fingerMirrorSolidTorus.betaRight = Sum.elim (fun _ ↦ .inl 0) ![.inl 0, .inr 1] := by
  ext (_ | k)
  · simp [fingerMirrorSolidTorus_def, mirror_reverseBeta_fingerMoveBetaNext_symm_inl]
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp [fingerMirrorSolidTorus_def]

/-- The `β`-arc starting at `()` has the region of the basepoint on its right. -/
@[simp]
theorem fingerMirrorSolidTorus_betaRight_inl (u : Unit) :
    fingerMirrorSolidTorus.betaRight (.inl u) = .inl 0 := by
  rw [fingerMirrorSolidTorus_betaRight, Sum.elim_inl]

/-- The `β`-arc starting at `Sum.inr 0` has the region of the basepoint on its right. -/
@[simp]
theorem fingerMirrorSolidTorus_betaRight_inr_zero :
    fingerMirrorSolidTorus.betaRight (.inr 0) = .inl 0 := by
  rw [fingerMirrorSolidTorus_betaRight, Sum.elim_inr, Matrix.cons_val_zero]

/-- The `β`-arc starting at `Sum.inr 1` has the tip `Sum.inr 1` of the finger on its right. -/
@[simp]
theorem fingerMirrorSolidTorus_betaRight_inr_one :
    fingerMirrorSolidTorus.betaRight (.inr 1) = .inr 1 := by
  rw [fingerMirrorSolidTorus_betaRight, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The boundary intervals lie in the region of the basepoint, except the interval `1`, beside the
left piece `Sum.inl 1` of the old region `1`, and the interval `2`, beside its right piece
`Sum.inr 0`. -/
theorem fingerMirrorSolidTorus_borderRegion :
    fingerMirrorSolidTorus.borderRegion = ![.inl 0, .inl 1, .inr 0, .inl 0, .inl 0] := by
  ext i
  fin_cases i <;> simp [fingerMirrorSolidTorus_def, fingerMoveBorderRegion_apply,
    mirrorSolidTorus_borderRegion]

/-- The basepoint of the finger-moved diagram lies in the region `Sum.inl 0`. -/
@[simp]
theorem fingerMirrorSolidTorus_borderRegion_zero :
    fingerMirrorSolidTorus.borderRegion 0 = .inl 0 := by
  rw [fingerMirrorSolidTorus_borderRegion]
  rfl

/-- A generator of the finger-moved diagram has a single point. -/
private theorem generatorChain_fingerMirrorSolidTorus_add (y : fingerMirrorSolidTorus.Generator) :
    fingerMirrorSolidTorus.generatorChain y (.inl ()) +
        fingerMirrorSolidTorus.generatorChain y (.inr 0) +
          fingerMirrorSolidTorus.generatorChain y (.inr 1) = 1 := by
  have h := fingerMirrorSolidTorus.sum_generatorChain_smul y fun _ ↦ (1 : ℤ)
  simp only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    one_smul, Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two] at h
  rwa [add_assoc]

/-- **Domains between generators of the finger-moved diagram.** A domain `D` connects `y` to `y'`
exactly when the jumps of the multiplicities of its `α`-boundary at the three intersection points
are the changes of the generators there. The jumps at the points along the `β`-circle are then
determined. -/
theorem isDomainBetween_fingerMirrorSolidTorus_iff {y y' : fingerMirrorSolidTorus.Generator}
    {D : Fin 2 ⊕ Fin 2 → ℤ} :
    fingerMirrorSolidTorus.IsDomainBetween y y' D ↔
      D (.inl 1) - D (.inr 0) =
          fingerMirrorSolidTorus.generatorChain y' (.inl ()) -
            fingerMirrorSolidTorus.generatorChain y (.inl ()) ∧
        D (.inr 0) + D (.inr 1) - 2 * D (.inl 0) =
          fingerMirrorSolidTorus.generatorChain y' (.inr 0) -
            fingerMirrorSolidTorus.generatorChain y (.inr 0) ∧
        2 * D (.inl 0) - D (.inl 1) - D (.inr 1) =
          fingerMirrorSolidTorus.generatorChain y' (.inr 1) -
            fingerMirrorSolidTorus.generatorChain y (.inr 1) := by
  simp only [isDomainBetween_iff, funext_iff, Sum.forall, Fin.forall_fin_two, Unique.forall_iff,
    show (default : Unit) = () from rfl,
    alphaArcBoundary_apply, alphaBoundary_apply, betaArcBoundary_apply, betaBoundary_apply,
    Pi.sub_apply, fingerMirrorSolidTorus_alphaNext_symm_inl_inl,
    fingerMirrorSolidTorus_alphaNext_symm_inl_inr_zero,
    fingerMirrorSolidTorus_alphaNext_symm_inl_inr_one, fingerMirrorSolidTorus_betaNext_symm_inl,
    fingerMirrorSolidTorus_betaNext_symm_inr_zero, fingerMirrorSolidTorus_betaNext_symm_inr_one,
    fingerMirrorSolidTorus_alphaLeft, fingerMirrorSolidTorus_alphaRight,
    fingerMirrorSolidTorus_betaLeft, fingerMirrorSolidTorus_betaRight, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have := generatorChain_fingerMirrorSolidTorus_add y
  have := generatorChain_fingerMirrorSolidTorus_add y'
  omega

/-- **The periodic domains of the finger-moved diagram** are the multiples of the transported
region `1` of `mirrorSolidTorus`: multiplicity zero at the basepoint, equal multiplicities on the
two pieces of the old region `1`, and the opposite multiplicity on the tip of the finger. -/
theorem mem_periodicDomains_fingerMirrorSolidTorus_iff {P : Fin 2 ⊕ Fin 2 → ℤ} :
    P ∈ fingerMirrorSolidTorus.periodicDomains ↔
      P (.inl 0) = 0 ∧ P (.inr 0) = P (.inl 1) ∧ P (.inr 1) = -P (.inl 1) := by
  rw [fingerMirrorSolidTorus_def, mem_periodicDomains_leftFingerMove_iff,
    mem_periodicDomains_mirrorSolidTorus_iff]
  simp [funext_iff, Sum.forall, Fin.forall_fin_two, mirrorSolidTorus_alphaLeft,
    mirrorSolidTorus_alphaRight]
  omega

/-- **The finger-moved mirror solid torus is admissible**: a nonzero periodic domain has
coefficients of both signs, on the old region `1` and on the tip of the finger. -/
theorem admissible_fingerMirrorSolidTorus : fingerMirrorSolidTorus.Admissible := by
  refine fingerMirrorSolidTorus.admissible_iff.2 fun P hP hnn ↦ ?_
  obtain ⟨h0, h1, h2⟩ := mem_periodicDomains_fingerMirrorSolidTorus_iff.1 hP
  have hb := hnn (.inl 1)
  have ht := hnn (.inr 1)
  simp only [Pi.zero_apply] at hb ht
  funext r
  rcases r with k | k <;> obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals simp only [Pi.zero_apply]; omega

/-- Every region of the finger-moved diagram lies beside its `β`-circle. -/
theorem isPointCovered_fingerMirrorSolidTorus : fingerMirrorSolidTorus.IsPointCovered := by
  refine isPointCovered_iff.2 fun r ↦ ?_
  rcases r with k | k <;> obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact ⟨.inl (), by simp⟩
  · exact ⟨.inl (), by simp⟩
  · exact ⟨.inr 0, by simp⟩
  · exact ⟨.inr 1, by simp⟩

/-- The finger-moved mirror solid torus and the solid torus have opposite boundaries, as the arcs
are those of `mirrorSolidTorus`. -/
theorem isOppositeBoundary_fingerMirrorSolidTorus_solidTorus :
    IsOppositeBoundary fingerMirrorSolidTorus solidTorus := by
  rw [isOppositeBoundary_iff, fingerMirrorSolidTorus_def, leftFingerMove_arcEnd]
  exact isOppositeBoundary_iff.1 isOppositeBoundary_mirrorSolidTorus_solidTorus

/-! ### The glued diagram -/

/-- **The closed diagram of genus two glued from the finger-moved mirror solid torus**:
`TauCeti.BorderedHeegaardRegionSystem.fingerMirrorSolidTorus` glued to
`TauCeti.BorderedHeegaardRegionSystem.solidTorus` along their boundaries, with the glued
`α`-circle `a` made of the two arcs `a`. It is the diagram
`TauCeti.BorderedHeegaardRegionSystem.glueMirrorSolidTorus` of `S¹ × S²` after an isotopy of its
`α`-circle `1` across the `β`-circle of the first piece. -/
def glueFingerMirrorSolidTorus : HeegaardRegionSystem (1 + 1) ((Unit ⊕ Fin 2) ⊕ Unit)
    (GlueRegion fingerMirrorSolidTorus solidTorus) Unit :=
  glue fingerMirrorSolidTorus solidTorus (Equiv.emptySum _ _)
    isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
    isPointCovered_solidTorus

/-- `glueFingerMirrorSolidTorus` is the gluing of `fingerMirrorSolidTorus` to `solidTorus`. -/
theorem glueFingerMirrorSolidTorus_def :
    glueFingerMirrorSolidTorus = glue fingerMirrorSolidTorus solidTorus (Equiv.emptySum _ _)
      isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
      isPointCovered_solidTorus :=
  (rfl)

/-- The basepoint of the glued diagram lies in the region `A` glued from the region `Sum.inl 0` of
the basepoint of the finger-moved piece. -/
@[simp]
theorem glueFingerMirrorSolidTorus_basepoint (z : Unit) :
    glueFingerMirrorSolidTorus.basepoint z =
      glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 0) := by
  rw [glueFingerMirrorSolidTorus_def, glue_basepoint, fingerMirrorSolidTorus_borderRegion_zero]

/-- **The glued diagram is weakly admissible**, by Lipshitz–Ozsváth–Thurston, Lemma 4.33: the
finger-moved piece is admissible and `solidTorus` is provincially admissible. -/
theorem weaklyAdmissible_glueFingerMirrorSolidTorus :
    glueFingerMirrorSolidTorus.WeaklyAdmissible :=
  weaklyAdmissible_glue_of_admissible_of_provinciallyAdmissible admissible_fingerMirrorSolidTorus
    provinciallyAdmissible_solidTorus

/-- The two pieces of the old region `1` are joined in the glued diagram, across the boundary
intervals `2` and `1`, through the region `1` of `solidTorus`. -/
@[simp]
theorem glueRegionLeft_fingerMirrorSolidTorus_inr_zero :
    glueRegionLeft fingerMirrorSolidTorus solidTorus (.inr 0) =
      glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 1) := by
  have h2 := glueRegionLeft_borderRegion fingerMirrorSolidTorus solidTorus 2
  have h1 := glueRegionLeft_borderRegion fingerMirrorSolidTorus solidTorus 1
  simp only [fingerMirrorSolidTorus_borderRegion, solidTorus_borderRegion] at h1 h2
  exact h2.trans h1.symm

/-- The region `0` of `solidTorus` is glued to the region of the basepoint. -/
@[simp]
theorem glueRegionRight_fingerMirrorSolidTorus_zero :
    glueRegionRight fingerMirrorSolidTorus solidTorus 0 =
      glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 0) := by
  simpa [fingerMirrorSolidTorus_borderRegion, solidTorus_borderRegion] using
    (glueRegionLeft_borderRegion fingerMirrorSolidTorus solidTorus 0).symm

/-- The region `1` of `solidTorus` is glued to the left piece of the old region `1`. -/
@[simp]
theorem glueRegionRight_fingerMirrorSolidTorus_one :
    glueRegionRight fingerMirrorSolidTorus solidTorus 1 =
      glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 1) := by
  simpa [fingerMirrorSolidTorus_borderRegion, solidTorus_borderRegion] using
    (glueRegionLeft_borderRegion fingerMirrorSolidTorus solidTorus 1).symm

/-- Every region of the glued diagram is the region of the basepoint, the region glued from the
old region `1`, or the tip of the finger. -/
theorem glueRegion_fingerMirrorSolidTorus_cases (r : GlueRegion fingerMirrorSolidTorus solidTorus) :
    r = glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 0) ∨
      r = glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 1) ∨
        r = glueRegionLeft fingerMirrorSolidTorus solidTorus (.inr 1) := by
  rcases exists_glueRegionLeft_or_exists_glueRegionRight fingerMirrorSolidTorus solidTorus r with
    ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rcases r with k | k <;> obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    all_goals simp

/-- The heights `0`, `1` and `2` of the three glued regions. -/
private def glueRegionHeight : GlueRegion fingerMirrorSolidTorus solidTorus → ℕ :=
  GlueRegion.lift _ _ (Sum.elim ![0, 1] ![1, 2]) ![0, 1] fun i ↦ by
    rw [fingerMirrorSolidTorus_borderRegion, solidTorus_borderRegion]
    fin_cases i <;> rfl

/-- The region of the basepoint is not the region glued from the old region `1`. -/
theorem glueRegionLeft_fingerMirrorSolidTorus_inl_zero_ne_inl_one :
    glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 0) ≠
      glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 1) := fun h ↦ by
  simpa [glueRegionHeight] using congrArg glueRegionHeight h

/-- The region of the basepoint is not the tip of the finger. -/
theorem glueRegionLeft_fingerMirrorSolidTorus_inl_zero_ne_inr_one :
    glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 0) ≠
      glueRegionLeft fingerMirrorSolidTorus solidTorus (.inr 1) := fun h ↦ by
  simpa [glueRegionHeight] using congrArg glueRegionHeight h

/-- The region glued from the old region `1` is not the tip of the finger. -/
theorem glueRegionLeft_fingerMirrorSolidTorus_inl_one_ne_inr_one :
    glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 1) ≠
      glueRegionLeft fingerMirrorSolidTorus solidTorus (.inr 1) := fun h ↦ by
  simpa [glueRegionHeight] using congrArg glueRegionHeight h

section Glue

variable {e : (Empty ⊕ Empty) ⊕ Fin 2 ≃ Fin (1 + 1)}

private theorem point_glueLeft_fingerMirrorSolidTorus
    (x : (glue fingerMirrorSolidTorus solidTorus e
      isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
      isPointCovered_solidTorus).Generator) :
    ∃ k, (BorderedHeegaardIntersectionSystem.glueLeft e x).point 0 = .inr k := by
  have h := occupied_glueLeft_solidTorus x
  rcases hx : (BorderedHeegaardIntersectionSystem.glueLeft e x).point 0 with _ | k
  · have : (0 : Fin 2) ∈ fingerMirrorSolidTorus.occupied
        (BorderedHeegaardIntersectionSystem.glueLeft e x) :=
      BorderedHeegaardIntersectionSystem.mem_occupied.2
        ⟨0, by simp [hx]⟩
    rw [h] at this
    exact absurd this (by decide)
  · exact ⟨k, rfl⟩

variable (x y : (glue fingerMirrorSolidTorus solidTorus e
  isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
  isPointCovered_solidTorus).Generator)

private theorem generatorChain_glue_fingerMirrorSolidTorus_inl_inl :
    (glue fingerMirrorSolidTorus solidTorus e
      isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
      isPointCovered_solidTorus).generatorChain x (.inl (.inl ())) = 0 := by
  obtain ⟨k, hk⟩ := point_glueLeft_fingerMirrorSolidTorus x
  rw [glue_generatorChain_inl, BorderedHeegaardIntersectionSystem.generatorChain_apply,
    Subsingleton.elim (fingerMirrorSolidTorus.beta _) 0, hk]
  simp

private theorem generatorChain_glue_fingerMirrorSolidTorus_inr :
    (glue fingerMirrorSolidTorus solidTorus e
      isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
      isPointCovered_solidTorus).generatorChain x (.inr ()) = 1 := by
  rw [glue_generatorChain_inr, BorderedHeegaardIntersectionSystem.generatorChain_apply]
  simp

private theorem generatorChain_glue_fingerMirrorSolidTorus_inl_inr_zero :
    (glue fingerMirrorSolidTorus solidTorus e
      isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
      isPointCovered_solidTorus).generatorChain x (.inl (.inr 0)) =
      1 - (glue fingerMirrorSolidTorus solidTorus e
        isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
        isPointCovered_solidTorus).generatorChain x (.inl (.inr 1)) := by
  have h := generatorChain_fingerMirrorSolidTorus_add
    (BorderedHeegaardIntersectionSystem.glueLeft e x)
  have h₀ := generatorChain_glue_fingerMirrorSolidTorus_inl_inl x
  rw [glue_generatorChain_inl] at h₀ ⊢
  rw [glue_generatorChain_inl]
  omega

private theorem eq_of_generatorChain_glue_fingerMirrorSolidTorus_eq
    (h : (glue fingerMirrorSolidTorus solidTorus e
      isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
      isPointCovered_solidTorus).generatorChain x (.inl (.inr 1)) =
      (glue fingerMirrorSolidTorus solidTorus e
        isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
        isPointCovered_solidTorus).generatorChain y (.inl (.inr 1))) : x = y := by
  refine glueLeft_injective_solidTorus ?_
  obtain ⟨k, hk⟩ := point_glueLeft_fingerMirrorSolidTorus x
  obtain ⟨l, hl⟩ := point_glueLeft_fingerMirrorSolidTorus y
  rw [glue_generatorChain_inl, glue_generatorChain_inl,
    BorderedHeegaardIntersectionSystem.generatorChain_apply,
    BorderedHeegaardIntersectionSystem.generatorChain_apply,
    Subsingleton.elim (fingerMirrorSolidTorus.beta _) 0, hk, hl] at h
  refine BorderedHeegaardIntersectionSystem.Generator.ext (funext fun j ↦ ?_)
  rw [Subsingleton.elim j 0, hk, hl]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  all_goals simp_all

private theorem isDomainBetween_glue_fingerMirrorSolidTorus_iff
    {D : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ} :
    (glue fingerMirrorSolidTorus solidTorus e
      isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
      isPointCovered_solidTorus).IsDomainBetween x y D ↔
      D (glueRegionLeft _ _ (.inl 1)) + D (glueRegionLeft _ _ (.inr 1)) -
          2 * D (glueRegionLeft _ _ (.inl 0)) =
        (glue fingerMirrorSolidTorus solidTorus e
          isOppositeBoundary_fingerMirrorSolidTorus_solidTorus
          isPointCovered_fingerMirrorSolidTorus isPointCovered_solidTorus).generatorChain x
            (.inl (.inr 1)) -
          (glue fingerMirrorSolidTorus solidTorus e
            isOppositeBoundary_fingerMirrorSolidTorus_solidTorus
            isPointCovered_fingerMirrorSolidTorus isPointCovered_solidTorus).generatorChain y
              (.inl (.inr 1)) := by
  have hx₀ := generatorChain_glue_fingerMirrorSolidTorus_inl_inl x
  have hy₀ := generatorChain_glue_fingerMirrorSolidTorus_inl_inl y
  have hx₁ := generatorChain_glue_fingerMirrorSolidTorus_inl_inr_zero x
  have hy₁ := generatorChain_glue_fingerMirrorSolidTorus_inl_inr_zero y
  rw [glue_generatorChain_inl] at hx₀ hy₀ hx₁ hy₁
  rw [glue_generatorChain_inl] at hx₁ hy₁
  rw [isDomainBetween_glue_iff, isDomainBetween_fingerMirrorSolidTorus_iff,
    and_iff_left (isDomainBetween_solidTorus _ _ _), glue_generatorChain_inl,
    glue_generatorChain_inl, hx₀, hy₀, hx₁, hy₁]
  simp only [Function.comp_apply, glueRegionLeft_fingerMirrorSolidTorus_inr_zero]
  omega

private theorem maslovIndex_glue_fingerMirrorSolidTorus
    (χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ)
    (D : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ) :
    (glue fingerMirrorSolidTorus solidTorus e
      isOppositeBoundary_fingerMirrorSolidTorus_solidTorus isPointCovered_fingerMirrorSolidTorus
      isPointCovered_solidTorus).maslovIndex χ x y D = ∑ r, (χ r : ℚ) * D r := by
  rw [HeegaardRegionSystem.maslovIndex_apply,
    HeegaardRegionSystem.eulerMeasure_eq_sub_sum_pointMeasure,
    HeegaardRegionSystem.generatorPointMeasure_eq_sum_generatorChain,
    HeegaardRegionSystem.generatorPointMeasure_eq_sum_generatorChain]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique, PUnit.default_eq_unit,
    generatorChain_glue_fingerMirrorSolidTorus_inl_inl,
    generatorChain_glue_fingerMirrorSolidTorus_inr,
    generatorChain_glue_fingerMirrorSolidTorus_inl_inr_zero,
    HeegaardRegionSystem.pointMeasure_apply_beta, glue_betaNext, Equiv.Perm.sumCongr_symm,
    Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, glue_betaLeft_inl, glue_betaLeft_inr,
    glue_betaRight_inl, glue_betaRight_inr, fingerMirrorSolidTorus_betaNext_symm_inl,
    fingerMirrorSolidTorus_betaNext_symm_inr_zero, fingerMirrorSolidTorus_betaNext_symm_inr_one,
    fingerMirrorSolidTorus_betaLeft, fingerMirrorSolidTorus_betaRight, solidTorus_betaNext,
    solidTorus_betaLeft, solidTorus_betaRight, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, glueRegionLeft_fingerMirrorSolidTorus_inr_zero,
    glueRegionRight_fingerMirrorSolidTorus_zero, glueRegionRight_fingerMirrorSolidTorus_one]
  push_cast
  ring

end Glue

/-- **Domains between generators of the glued diagram.** Writing `A`, `B` and `T` for the region of
the basepoint, the region glued from the old region `1` and the tip of the finger, a domain `D`
connects `x` to `y` exactly when `D(B) + D(T) - 2 D(A)` is the multiplicity of `x` minus that of
`y` at the new point `Sum.inr 1`. -/
theorem isDomainBetween_glueFingerMirrorSolidTorus_iff {x y : glueFingerMirrorSolidTorus.Generator}
    {D : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ} :
    glueFingerMirrorSolidTorus.IsDomainBetween x y D ↔
      D (glueRegionLeft _ _ (.inl 1)) + D (glueRegionLeft _ _ (.inr 1)) -
          2 * D (glueRegionLeft _ _ (.inl 0)) =
        glueFingerMirrorSolidTorus.generatorChain x (.inl (.inr 1)) -
          glueFingerMirrorSolidTorus.generatorChain y (.inl (.inr 1)) :=
  isDomainBetween_glue_fingerMirrorSolidTorus_iff (e := Equiv.emptySum _ _) x y

/-- **The Maslov index of a domain of the glued diagram** is `∑ χ(R) D(R)`, between any two
generators: the point measures of `x` and of `y` cancel those of the four intersection points. -/
theorem maslovIndex_glueFingerMirrorSolidTorus
    (χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ)
    (x y : glueFingerMirrorSolidTorus.Generator)
    (D : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ) :
    glueFingerMirrorSolidTorus.maslovIndex χ x y D = ∑ r, (χ r : ℚ) * D r :=
  maslovIndex_glue_fingerMirrorSolidTorus (e := Equiv.emptySum _ _) x y χ D

private theorem occupied_fingerMirrorSolidTorus_eq_one_iff (y : fingerMirrorSolidTorus.Generator) :
    fingerMirrorSolidTorus.occupied y = {1} ↔
      fingerMirrorSolidTorus.genusOneGeneratorEquiv y ≠ .inl () := by
  rw [BorderedHeegaardIntersectionSystem.genusOneGeneratorEquiv_apply,
    Finset.eq_singleton_iff_unique_mem]
  simp only [BorderedHeegaardIntersectionSystem.mem_occupied, Subsingleton.elim _ (0 : Fin 1),
    exists_const, fingerMirrorSolidTorus_alpha]
  rcases y.point 0 with _ | k <;> simp

/-- **The glued diagram has two generators**: the generator of `solidTorus` occupies the arc `0`,
so the generator of the finger-moved piece lies on the arc `1`, at one of the two new points. -/
theorem card_generator_glueFingerMirrorSolidTorus :
    Fintype.card glueFingerMirrorSolidTorus.Generator = 2 := by
  rw [← Nat.card_eq_fintype_card, glueFingerMirrorSolidTorus_def,
    natCard_generator_glue_solidTorus,
    Nat.card_congr (fingerMirrorSolidTorus.genusOneGeneratorEquiv.subtypeEquiv
      (q := fun p ↦ p ≠ .inl ()) occupied_fingerMirrorSolidTorus_eq_one_iff),
    Nat.card_eq_fintype_card]
  decide

/-- A generator of the glued diagram is determined by its multiplicity at the new point
`Sum.inr 1`. -/
theorem eq_of_generatorChain_glueFingerMirrorSolidTorus_eq
    {x y : glueFingerMirrorSolidTorus.Generator}
    (h : glueFingerMirrorSolidTorus.generatorChain x (.inl (.inr 1)) =
      glueFingerMirrorSolidTorus.generatorChain y (.inl (.inr 1))) : x = y :=
  eq_of_generatorChain_glue_fingerMirrorSolidTorus_eq (e := Equiv.emptySum _ _) x y h

/-- **The domains counted by the hat differential** from the generator at the new point `Sum.inr 1`
to the generator at `Sum.inr 0`: the region `B` glued from the old region `1`, when it has Euler
characteristic one, and the tip `T` of the finger, when it has Euler characteristic one. -/
theorem mem_hatDomains_glueFingerMirrorSolidTorus_iff
    {χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ}
    {x y : glueFingerMirrorSolidTorus.Generator}
    (hx : glueFingerMirrorSolidTorus.generatorChain x (.inl (.inr 1)) = 1)
    (hy : glueFingerMirrorSolidTorus.generatorChain y (.inl (.inr 1)) = 0)
    {D : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ} :
    D ∈ glueFingerMirrorSolidTorus.hatDomains χ x y ↔
      (D = Pi.single (glueRegionLeft _ _ (.inl 1)) 1 ∧ χ (glueRegionLeft _ _ (.inl 1)) = 1) ∨
        (D = Pi.single (glueRegionLeft _ _ (.inr 1)) 1 ∧
          χ (glueRegionLeft _ _ (.inr 1)) = 1) := by
  have hAB := glueRegionLeft_fingerMirrorSolidTorus_inl_zero_ne_inl_one
  have hAT := glueRegionLeft_fingerMirrorSolidTorus_inl_zero_ne_inr_one
  have hBT := glueRegionLeft_fingerMirrorSolidTorus_inl_one_ne_inr_one
  rw [HeegaardRegionSystem.mem_hatDomains_iff, isDomainBetween_glueFingerMirrorSolidTorus_iff,
    maslovIndex_glueFingerMirrorSolidTorus, hx, hy]
  simp only [glueFingerMirrorSolidTorus_basepoint, forall_const]
  have hsum (r₀ : GlueRegion fingerMirrorSolidTorus solidTorus) :
      ∑ r, (χ r : ℚ) * (Pi.single r₀ 1 : GlueRegion _ _ → ℤ) r = χ r₀ := by
    simp [Pi.single_apply]
  constructor
  · rintro ⟨hD, hA, hnn, hμ⟩
    have hB := hnn (glueRegionLeft _ _ (.inl 1))
    have hT := hnn (glueRegionLeft _ _ (.inr 1))
    simp only [Pi.zero_apply] at hB hT
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ :
        (D (glueRegionLeft _ _ (.inl 1)) = 1 ∧ D (glueRegionLeft _ _ (.inr 1)) = 0) ∨
          (D (glueRegionLeft _ _ (.inl 1)) = 0 ∧ D (glueRegionLeft _ _ (.inr 1)) = 1) := by
      omega
    · obtain rfl : D = Pi.single (glueRegionLeft _ _ (.inl 1)) 1 := funext fun r ↦ by
        rcases glueRegion_fingerMirrorSolidTorus_cases r with rfl | rfl | rfl <;>
          simp [hA, h₁, h₂, hAB, hBT.symm]
      exact .inl ⟨rfl, by exact_mod_cast (hsum _).symm.trans hμ⟩
    · obtain rfl : D = Pi.single (glueRegionLeft _ _ (.inr 1)) 1 := funext fun r ↦ by
        rcases glueRegion_fingerMirrorSolidTorus_cases r with rfl | rfl | rfl <;>
          simp [hA, h₁, h₂, hAT, hBT]
      exact .inr ⟨rfl, by exact_mod_cast (hsum _).symm.trans hμ⟩
  · rintro (⟨rfl, hχ⟩ | ⟨rfl, hχ⟩) <;>
      refine ⟨?_, ?_, Pi.single_nonneg.2 zero_le_one, ?_⟩ <;>
      simp [Pi.single_apply, hAB, hAT, hBT, hBT.symm, hχ]

/-- The hat differential counts no domain from the generator at `Sum.inr 0` to the generator at
`Sum.inr 1`: such a domain would have `D(B) + D(T) = -1` with nonnegative multiplicities. -/
theorem hatDomains_glueFingerMirrorSolidTorus_eq_empty
    (χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ)
    {x y : glueFingerMirrorSolidTorus.Generator}
    (hx : glueFingerMirrorSolidTorus.generatorChain x (.inl (.inr 1)) = 0)
    (hy : glueFingerMirrorSolidTorus.generatorChain y (.inl (.inr 1)) = 1) :
    glueFingerMirrorSolidTorus.hatDomains χ x y = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD ↦ ?_
  rw [HeegaardRegionSystem.mem_hatDomains_iff, isDomainBetween_glueFingerMirrorSolidTorus_iff,
    hx, hy] at hD
  obtain ⟨hD, hA, hnn, -⟩ := hD
  have hB := hnn (glueRegionLeft _ _ (.inl 1))
  have hT := hnn (glueRegionLeft _ _ (.inr 1))
  simp only [Pi.zero_apply] at hB hT
  simp only [glueFingerMirrorSolidTorus_basepoint, forall_const] at hA
  omega

/-- A nonzero coefficient of the hat differential of the glued diagram runs from the generator at
the new point `Sum.inr 1` to the generator at `Sum.inr 0`. -/
theorem generatorChain_eq_of_hatCoefficient_glueFingerMirrorSolidTorus_ne_zero
    {χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ}
    {x y : glueFingerMirrorSolidTorus.Generator}
    (h : glueFingerMirrorSolidTorus.hatCoefficient χ x y ≠ 0) :
    glueFingerMirrorSolidTorus.generatorChain x (.inl (.inr 1)) = 1 ∧
      glueFingerMirrorSolidTorus.generatorChain y (.inl (.inr 1)) = 0 := by
  rcases glueFingerMirrorSolidTorus.generatorChain_eq_zero_or_eq_one x (.inl (.inr 1)) with
    hx | hx <;>
    rcases glueFingerMirrorSolidTorus.generatorChain_eq_zero_or_eq_one y (.inl (.inr 1)) with
      hy | hy
  · obtain rfl := eq_of_generatorChain_glueFingerMirrorSolidTorus_eq (hx.trans hy.symm)
    exact absurd (weaklyAdmissible_glueFingerMirrorSolidTorus.hatCoefficient_self χ x) h
  · exact absurd (HeegaardRegionSystem.hatCoefficient_eq_zero_of_hatDomains_eq_empty
      (hatDomains_glueFingerMirrorSolidTorus_eq_empty χ hx hy)) h
  · exact ⟨hx, hy⟩
  · obtain rfl := eq_of_generatorChain_glueFingerMirrorSolidTorus_eq (hx.trans hy.symm)
    exact absurd (weaklyAdmissible_glueFingerMirrorSolidTorus.hatCoefficient_self χ x) h

/-- The hat differential of the glued diagram squares to zero, for every choice of Euler
characteristics of the regions: its only possibly nonzero coefficient runs from the generator at
`Sum.inr 1` to the generator at `Sum.inr 0`. -/
theorem hatDifferential_glueFingerMirrorSolidTorus_comp_self_eq_zero
    (χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ) :
    glueFingerMirrorSolidTorus.hatDifferential χ ∘ₗ
      glueFingerMirrorSolidTorus.hatDifferential χ = 0 := by
  refine Finsupp.lhom_ext fun x a ↦ Finsupp.ext fun y ↦ ?_
  rw [LinearMap.comp_apply, HeegaardRegionSystem.hatDifferential_apply, Finsupp.sum,
    LinearMap.zero_apply, zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [HeegaardRegionSystem.hatDifferential_single_apply]
  by_cases hxz : glueFingerMirrorSolidTorus.hatCoefficient χ x z = 0
  · rw [hxz, mul_zero, zero_mul]
  by_cases hzy : glueFingerMirrorSolidTorus.hatCoefficient χ z y = 0
  · rw [hzy, mul_zero]
  have h₁ := (generatorChain_eq_of_hatCoefficient_glueFingerMirrorSolidTorus_ne_zero hxz).2
  have h₂ := (generatorChain_eq_of_hatCoefficient_glueFingerMirrorSolidTorus_ne_zero hzy).1
  omega

/-- **The coefficient of the hat differential** from the generator at the new point `Sum.inr 1` to
the generator at `Sum.inr 0` counts, modulo two, those of the region `B` glued from the old
region `1` and the tip `T` of the finger which have Euler characteristic one. -/
theorem hatCoefficient_glueFingerMirrorSolidTorus
    (χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ)
    {x y : glueFingerMirrorSolidTorus.Generator}
    (hx : glueFingerMirrorSolidTorus.generatorChain x (.inl (.inr 1)) = 1)
    (hy : glueFingerMirrorSolidTorus.generatorChain y (.inl (.inr 1)) = 0) :
    glueFingerMirrorSolidTorus.hatCoefficient χ x y =
      (if χ (glueRegionLeft _ _ (.inl 1)) = 1 then 1 else 0) +
        if χ (glueRegionLeft _ _ (.inr 1)) = 1 then 1 else 0 := by
  have hBT : (Pi.single (glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 1)) 1 :
      GlueRegion _ _ → ℤ) ≠ Pi.single (glueRegionLeft _ _ (.inr 1)) 1 := fun h ↦
    glueRegionLeft_fingerMirrorSolidTorus_inl_one_ne_inr_one (by
      simpa [Pi.single_apply] using congrFun h (glueRegionLeft _ _ (.inl 1)))
  rw [HeegaardRegionSystem.hatCoefficient_def]
  by_cases hB : χ (glueRegionLeft _ _ (.inl 1)) = 1 <;>
    by_cases hT : χ (glueRegionLeft _ _ (.inr 1)) = 1
  · have : glueFingerMirrorSolidTorus.hatDomains χ x y =
        {Pi.single (glueRegionLeft _ _ (.inl 1)) 1, Pi.single (glueRegionLeft _ _ (.inr 1)) 1} := by
      ext D
      simp [mem_hatDomains_glueFingerMirrorSolidTorus_iff hx hy, hB, hT]
    rw [this, Set.ncard_pair hBT]
    simp only [hB, hT, ite_true]
    decide
  · have : glueFingerMirrorSolidTorus.hatDomains χ x y =
        {Pi.single (glueRegionLeft _ _ (.inl 1)) 1} := by
      ext D
      simp [mem_hatDomains_glueFingerMirrorSolidTorus_iff hx hy, hB, hT]
    simp [this, hB, hT]
  · have : glueFingerMirrorSolidTorus.hatDomains χ x y =
        {Pi.single (glueRegionLeft _ _ (.inr 1)) 1} := by
      ext D
      simp [mem_hatDomains_glueFingerMirrorSolidTorus_iff hx hy, hB, hT]
    simp [this, hB, hT]
  · have : glueFingerMirrorSolidTorus.hatDomains χ x y = ∅ := by
      ext D
      simp [mem_hatDomains_glueFingerMirrorSolidTorus_iff hx hy, hB, hT]
    simp [this, hB, hT]

/-- There are generators of the glued diagram at both new points: one with multiplicity one and
one with multiplicity zero at `Sum.inr 1`. -/
theorem exists_generatorChain_glueFingerMirrorSolidTorus :
    ∃ x y : glueFingerMirrorSolidTorus.Generator,
      glueFingerMirrorSolidTorus.generatorChain x (.inl (.inr 1)) = 1 ∧
        glueFingerMirrorSolidTorus.generatorChain y (.inl (.inr 1)) = 0 := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1
    (card_generator_glueFingerMirrorSolidTorus ▸ one_lt_two)
  have hne : glueFingerMirrorSolidTorus.generatorChain a (.inl (.inr 1)) ≠
      glueFingerMirrorSolidTorus.generatorChain b (.inl (.inr 1)) :=
    fun h ↦ hab (eq_of_generatorChain_glueFingerMirrorSolidTorus_eq h)
  rcases glueFingerMirrorSolidTorus.generatorChain_eq_zero_or_eq_one a (.inl (.inr 1)) with
    ha | ha <;>
    rcases glueFingerMirrorSolidTorus.generatorChain_eq_zero_or_eq_one b (.inl (.inr 1)) with
      hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · exact ⟨b, a, hb, ha⟩
  · exact ⟨a, b, ha, hb⟩
  · exact absurd (ha.trans hb.symm) hne

/-- **The hat differential of the glued diagram vanishes exactly when** the region `B` glued from
the old region `1` and the tip `T` of the finger both have Euler characteristic one, or neither
has. In particular it vanishes for the actual Euler characteristics, as both are discs: the two
domains `B` and `T` from the generator at `Sum.inr 1` to the generator at `Sum.inr 0` are then
both counted, and cancel modulo two. -/
theorem hatDifferential_glueFingerMirrorSolidTorus_eq_zero_iff
    {χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ} :
    glueFingerMirrorSolidTorus.hatDifferential χ = 0 ↔
      (χ (glueRegionLeft _ _ (.inl 1)) = 1 ↔ χ (glueRegionLeft _ _ (.inr 1)) = 1) := by
  rw [HeegaardRegionSystem.hatDifferential_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨x, y, hx, hy⟩ := exists_generatorChain_glueFingerMirrorSolidTorus
    have := h x y
    rw [hatCoefficient_glueFingerMirrorSolidTorus χ hx hy] at this
    by_cases hB : χ (glueRegionLeft _ _ (.inl 1)) = 1 <;>
      by_cases hT : χ (glueRegionLeft _ _ (.inr 1)) = 1 <;>
      simp_all
  · intro hχ x y
    by_contra hc
    obtain ⟨hx, hy⟩ := generatorChain_eq_of_hatCoefficient_glueFingerMirrorSolidTorus_ne_zero hc
    refine hc ?_
    rw [hatCoefficient_glueFingerMirrorSolidTorus χ hx hy]
    by_cases hB : χ (glueRegionLeft _ _ (.inl 1)) = 1
    · simp only [hB, hχ.1 hB, ite_true]
      decide
    · simp [hB, mt hχ.2 hB]

/-- **The hat homology of the glued diagram has rank two**, the rank of `\widehat{HF}(S¹ × S²)`,
when the region `B` glued from the old region `1` and the tip of the finger both have Euler
characteristic one, as they do, or neither has: the hat differential vanishes, so the homology is
spanned by the two generators. -/
theorem finrank_hatHomology_glueFingerMirrorSolidTorus
    {χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ}
    (hχ : χ (glueRegionLeft _ _ (.inl 1)) = 1 ↔ χ (glueRegionLeft _ _ (.inr 1)) = 1) :
    Module.finrank (ZMod 2)
      (glueFingerMirrorSolidTorus.hatHomology χ
        (hatDifferential_glueFingerMirrorSolidTorus_comp_self_eq_zero χ)) = 2 := by
  rw [HeegaardRegionSystem.finrank_hatHomology_of_hatDifferential_eq_zero
      (hatDifferential_glueFingerMirrorSolidTorus_eq_zero_iff.2 hχ),
    card_generator_glueFingerMirrorSolidTorus]

/-- The Euler characteristic of a glued region, for the Euler characteristics `1` of the regions of
both pieces, read off a domain with multiplicity one on it. -/
private theorem glueEulerChar_fingerMirrorSolidTorus_eq
    (ρ : GlueRegion fingerMirrorSolidTorus solidTorus) :
    glueEulerChar fingerMirrorSolidTorus solidTorus 1 1 ρ =
      ∑ r, (Pi.single ρ 1 : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ)
          (glueRegionLeft _ _ r) +
        ∑ r, (Pi.single ρ 1 : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ)
          (glueRegionRight _ _ r) -
        ∑ i : Fin 4, (Pi.single ρ 1 : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ)
          (glueRegionLeft _ _ (fingerMirrorSolidTorus.borderRegion i.castSucc)) := by
  have h := sum_glueEulerChar_mul fingerMirrorSolidTorus solidTorus 1 1
    (Pi.single ρ (1 : ℤ))
  simp only [Pi.one_apply, Int.cast_one, one_mul] at h
  rw [Finset.sum_eq_single ρ (fun b _ hb ↦ by simp [hb])
    (fun h ↦ absurd (Finset.mem_univ ρ) h), Pi.single_eq_same, Int.cast_one, mul_one] at h
  exact_mod_cast h

/-- **The region `B` glued from the old region `1` is a disc**: it is glued from the three discs
`Sum.inl 1`, `Sum.inr 0` and the region `1` of `solidTorus` along the two boundary intervals `1`
and `2`. -/
theorem glueEulerChar_fingerMirrorSolidTorus_inl_one :
    glueEulerChar fingerMirrorSolidTorus solidTorus 1 1 (glueRegionLeft _ _ (.inl 1)) = 1 := by
  have hAB := glueRegionLeft_fingerMirrorSolidTorus_inl_zero_ne_inl_one
  have hBT := glueRegionLeft_fingerMirrorSolidTorus_inl_one_ne_inr_one
  rw [glueEulerChar_fingerMirrorSolidTorus_eq, fingerMirrorSolidTorus_borderRegion]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four]
  simp [Pi.single_apply, hAB, hBT.symm]

/-- **The tip `T` of the finger is a disc**: it is a region of the finger-moved piece meeting no
boundary interval. -/
theorem glueEulerChar_fingerMirrorSolidTorus_inr_one :
    glueEulerChar fingerMirrorSolidTorus solidTorus 1 1 (glueRegionLeft _ _ (.inr 1)) = 1 := by
  have hAT := glueRegionLeft_fingerMirrorSolidTorus_inl_zero_ne_inr_one
  have hBT := glueRegionLeft_fingerMirrorSolidTorus_inl_one_ne_inr_one
  rw [glueEulerChar_fingerMirrorSolidTorus_eq, fingerMirrorSolidTorus_borderRegion]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four]
  simp [hAT, hBT]

/-- **The hat differential of the glued diagram vanishes** for the Euler characteristics of the
glued regions when every region of both pieces is a disc: the two domains `B` and `T` from the
generator at `Sum.inr 1` to the generator at `Sum.inr 0` are both discs, and cancel modulo two. -/
@[simp]
theorem hatDifferential_glueFingerMirrorSolidTorus_glueEulerChar :
    glueFingerMirrorSolidTorus.hatDifferential
      (glueEulerChar fingerMirrorSolidTorus solidTorus 1 1) = 0 :=
  hatDifferential_glueFingerMirrorSolidTorus_eq_zero_iff.2 <| by
    rw [glueEulerChar_fingerMirrorSolidTorus_inl_one, glueEulerChar_fingerMirrorSolidTorus_inr_one]

/-- **The hat homology of the admissible glued diagram of `S¹ × S²` has rank two**, the rank of
`\widehat{HF}(S¹ × S²)`, for the Euler characteristics of the glued regions when every region of
both pieces is a disc. Before the finger move the glued diagram had no generator
(`TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueMirrorSolidTorus`). -/
theorem finrank_hatHomology_glueFingerMirrorSolidTorus_glueEulerChar :
    Module.finrank (ZMod 2)
      (glueFingerMirrorSolidTorus.hatHomology
        (glueEulerChar fingerMirrorSolidTorus solidTorus 1 1)
        (hatDifferential_glueFingerMirrorSolidTorus_comp_self_eq_zero _)) = 2 :=
  finrank_hatHomology_glueFingerMirrorSolidTorus <| by
    rw [glueEulerChar_fingerMirrorSolidTorus_inl_one, glueEulerChar_fingerMirrorSolidTorus_inr_one]

end BorderedHeegaardRegionSystem

end TauCeti
