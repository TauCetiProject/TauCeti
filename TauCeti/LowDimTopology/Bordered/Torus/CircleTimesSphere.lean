/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.FingerMove
public import TauCeti.LowDimTopology.Bordered.Grading.Glue
public import TauCeti.LowDimTopology.Bordered.Torus.FingerMove
public import TauCeti.LowDimTopology.Bordered.Torus.Glue

/-!
# A weakly admissible diagram of `S¹ × S²` glued from two solid tori

Gluing the mirror solid-torus diagram `TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorus` to
the solid-torus diagram `TauCeti.BorderedHeegaardRegionSystem.solidTorus` gives a closed diagram
of genus two of `S¹ × S²` without generators
(`TauCeti.BorderedHeegaardRegionSystem.glueMirrorSolidTorus`). It is not weakly admissible, and its
hat homology vanishes, while `\widehat{HF}(S¹ × S²)` has rank two. This file makes the solid-torus
piece admissible by a finger move, as Lipshitz, Ozsváth and Thurston make bordered diagrams
admissible, and shows that the glued diagram is then weakly admissible with hat homology of rank
two.

**The finger move.** In the punctured square of `solidTorus`, push a finger of the arc `1` (the
right side of the square) to the left at mid-height, through the region `1` and across the vertical
`β`-circle (`TauCeti.BorderedHeegaardRegionSystem.solidTorusFingerPath`). The arc `1` now meets the
`β`-circle in two new points, and the finger cuts the hexagon `1` into a lower and an upper square,
while its tip beyond the `β`-circle is a bigon
(`TauCeti.BorderedHeegaardRegionSystem.fingerSolidTorus`). The periodic domain `1` of `solidTorus`
becomes the two squares minus the tip, which has coefficients of both signs, so the new diagram is
admissible (`TauCeti.BorderedHeegaardRegionSystem.admissible_fingerSolidTorus`).

**The glued diagram.** Glued to `mirrorSolidTorus`, whose generator occupies the arc `0`, the
generators of `TauCeti.BorderedHeegaardRegionSystem.glueMirrorFingerSolidTorus` are those using one
of the two new points on the arc `1`, so there are two of them
(`TauCeti.BorderedHeegaardRegionSystem.card_generator_glueMirrorFingerSolidTorus`). By Lipshitz,
Ozsváth and Thurston's Lemma 4.33 the glued diagram is weakly admissible. The region `1` of the
mirror solid torus joins the two squares across the boundary, so the glued diagram has three
regions: the region of the basepoint, this disc `P` with six corners, and the tip `T`. Its periodic
domains are the multiples of `P - T`
(`TauCeti.BorderedHeegaardRegionSystem.periodicDomains_glueMirrorFingerSolidTorus`).

**The hat differential.** Take for the Euler characteristics of the glued regions those obtained by
gluing discs (`TauCeti.BorderedHeegaardRegionSystem.glueEulerChar` of the constant function `1`).
Then `T` has Maslov index one and `P - T` has Maslov index zero. The domains from the generator
`1` to the generator `0` avoiding the basepoint are `T + m (P - T)`, and those that are
nonnegative are `T` and `P`. Both have Maslov index one
(`TauCeti.BorderedHeegaardRegionSystem.hatDomains_glueMirrorFingerSolidTorus_one_zero`), so they
cancel modulo two, while no nonnegative domain goes from `0` to `1`
(`TauCeti.BorderedHeegaardRegionSystem.hatDomains_glueMirrorFingerSolidTorus_zero_one`). This is
the cancellation of the two bigons in the genus-one diagram of `S¹ × S²`
(`TauCeti.HeegaardRegionSystem.hatDomains_circleTimesSphere_zero_zero_one`). Hence the hat
differential vanishes and the hat homology has rank two, the rank of `\widehat{HF}(S¹ × S²)`
(`TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueMirrorFingerSolidTorus`). That the
incidence data come from actual surfaces, and that the glued diagram presents `S¹ × S²`, is
geometric and not part of this file.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.solidTorusFingerPath`: the finger path in `solidTorus`.
* `TauCeti.BorderedHeegaardRegionSystem.fingerSolidTorus`: the solid-torus diagram after the finger
  move.
* `TauCeti.BorderedHeegaardRegionSystem.glueMirrorFingerSolidTorus`: the closed diagram of genus two
  obtained by gluing `mirrorSolidTorus` to it.
* `TauCeti.BorderedHeegaardRegionSystem.glueMirrorFingerSolidTorusGenerator`: its two generators.
* `TauCeti.BorderedHeegaardRegionSystem.glueMirrorFingerSolidTorusTip`,
  `TauCeti.BorderedHeegaardRegionSystem.glueMirrorFingerSolidTorusPeriodicDomain`: the tip `T` and
  the periodic domain `P - T`.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.admissible_fingerSolidTorus`: the finger move makes the
  solid-torus diagram admissible.
* `TauCeti.BorderedHeegaardRegionSystem.weaklyAdmissible_glueMirrorFingerSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.periodicDomains_glueMirrorFingerSolidTorus`: the glued
  diagram is weakly admissible, with periodic domains the multiples of `P - T`.
* `TauCeti.BorderedHeegaardRegionSystem.card_generator_glueMirrorFingerSolidTorus`: it has two
  generators.
* `TauCeti.BorderedHeegaardRegionSystem.hatDomains_glueMirrorFingerSolidTorus_one_zero`,
  `TauCeti.BorderedHeegaardRegionSystem.hatDomains_glueMirrorFingerSolidTorus_zero_one`: the domains
  counted by the hat differential.
* `TauCeti.BorderedHeegaardRegionSystem.hatDifferential_glueMirrorFingerSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueMirrorFingerSolidTorus`: the hat
  differential vanishes and the hat homology has rank two.
* `BorderedHeegaardRegionSystem.hatDifferential_glueFingerMirrorSolidTorus_glueEulerChar`,
  `BorderedHeegaardRegionSystem.finrank_hatHomology_glueFingerMirrorSolidTorus_glueEulerChar`: the
  same for the finger move made on the mirror piece instead
  (`TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorus`), with the Euler
  characteristics of its regions glued from discs.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Section 4.1
  (gluing bordered Heegaard diagrams), Section 4.4 and Lemma 4.33 (admissibility, achieved by
  isotopies of the `α`-curves, and admissibility of the glued diagram) and Chapter 11 (solid tori).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2 (admissibility).
-/

public section

noncomputable section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

/-- **The finger path of the solid torus.** The finger leaves the arc `1` of
`TauCeti.BorderedHeegaardRegionSystem.solidTorus` from its initial end, at the lower-right corner of
the punctured square, into the region `1` to its left, and crosses the `β`-circle from its
intersection point onwards. It cuts the region `1` into the lower piece, beside the segment of the
arc `0` after the intersection point, the first parts of the `β`-circle and of the arc `1`, and the
boundary interval `3`, and the upper piece. -/
@[expose, simps]
def solidTorusFingerPath : FingerPath Unit (Fin 2) 4 :=
  ⟨.inr 1, (), {.inl (), .inr 1}, ∅, ∅, {()}, {3}⟩

/-- The successor along the `α`-curves after the finger move of the solid torus. -/
private theorem solidTorus_fingerMoveAlphaNext :
    solidTorus.fingerMoveAlphaNext solidTorusFingerPath =
      Equiv.swap (.inr 0) (.inl (.inl ())) * Equiv.swap (.inr 1) (.inl (.inr 1)) *
      Equiv.swap (.inr 1) (.inl (.inr 0)) := by
  ext ((_ | k) | a)
  · simp [fingerMoveAlphaNext_apply, solidTorus_alphaNext, fingerMoveNode_inr, Equiv.swap_apply_def]
  · fin_cases k <;>
      simp [fingerMoveAlphaNext_apply, solidTorus_alphaNext, fingerMoveNode_inr,
        Equiv.swap_apply_def]
  · fin_cases a <;>
      simp [fingerMoveAlphaNext_apply, solidTorus_alphaNext, fingerMoveNode_inl,
        Equiv.swap_apply_def]

/-- The successor along the `β`-circle after the finger move of the solid torus. -/
private theorem solidTorus_fingerMoveBetaNext : solidTorus.fingerMoveBetaNext solidTorusFingerPath =
    Equiv.swap (.inl ()) (.inr 1) * Equiv.swap (.inl ()) (.inr 0) := by
  rw [fingerMoveBetaNext_def, solidTorus_betaNext]
  simp

/-- The regions to the left of the `α`-segments after the finger move of the solid torus. -/
private theorem solidTorus_fingerMoveAlphaLeft :
    solidTorus.fingerMoveAlphaLeft solidTorusFingerPath =
      Sum.elim (Sum.elim (fun _ ↦ .inr 0) ![.inl 0, .inl 1]) ![.inl 0, .inr 0] := by
  funext w
  rcases w with (_ | k) | a
  · simp
  · fin_cases k <;> simp [solidTorus_alphaLeft]
  · fin_cases a <;> simp [solidTorus_alphaLeft]

/-- The regions to the right of the `α`-segments after the finger move of the solid torus. -/
private theorem solidTorus_fingerMoveAlphaRight :
    solidTorus.fingerMoveAlphaRight solidTorusFingerPath =
      Sum.elim (Sum.elim (fun _ ↦ .inl 1) ![.inr 1, .inl 0]) ![.inl 0, .inl 0] := by
  funext w
  rcases w with (_ | k) | a
  · simp [solidTorus_alphaRight]
  · fin_cases k <;> simp [solidTorus_alphaRight]
  · fin_cases a <;> simp [solidTorus_alphaRight]

/-- The regions to the left of the `β`-segments after the finger move of the solid torus. -/
private theorem solidTorus_fingerMoveBetaLeft : solidTorus.fingerMoveBetaLeft solidTorusFingerPath =
    Sum.elim (fun _ ↦ .inl 0) ![.inr 1, .inl 0] := by
  funext q
  rcases q with _ | k
  · simp
  · fin_cases k <;> simp

/-- The regions to the right of the `β`-segments after the finger move of the solid torus. -/
private theorem solidTorus_fingerMoveBetaRight :
    solidTorus.fingerMoveBetaRight solidTorusFingerPath =
      Sum.elim (fun _ ↦ .inr 0) ![.inl 0, .inl 1] := by
  funext q
  rcases q with _ | k
  · simp
  · fin_cases k <;> simp [solidTorus_alphaRight]

/-- The regions beside the boundary intervals after the finger move of the solid torus. -/
private theorem solidTorus_fingerMoveBorderRegion :
    solidTorus.fingerMoveBorderRegion solidTorusFingerPath =
      ![.inl 0, .inl 0, .inl 1, .inr 0, .inl 0] := by
  funext i
  fin_cases i <;> simp [fingerMoveBorderRegion_apply, solidTorus_borderRegion]

/-- The finger path of the solid torus describes a cut of its region `1`. -/
theorem isFingerPath_solidTorusFingerPath : solidTorus.IsFingerPath solidTorusFingerPath where
  alphaLeft_alphaStart_eq_betaRight_betaStart := by simp [solidTorus_alphaLeft]
  alphaStart_mem_alphaLeftCut := by simp
  alphaStart_notMem_alphaRightCut := by simp
  betaStart_notMem_betaLeftCut := by simp
  betaStart_mem_betaRightCut := by simp
  alphaLeft_eq_of_mem_alphaLeftCut := by simp [solidTorus_alphaLeft]
  alphaRight_eq_of_mem_alphaRightCut := by simp
  betaLeft_eq_of_mem_betaLeftCut := by simp
  betaRight_eq_of_mem_betaRightCut := by simp [solidTorus_alphaLeft]
  borderRegion_eq_of_mem_borderCut := by simp [solidTorus_alphaLeft, solidTorus_borderRegion]
  crossingCompatible q := by
    rw [HeegaardRegionSystem.isCrossingCompatible_iff, solidTorus_fingerMoveAlphaNext,
      solidTorus_fingerMoveAlphaLeft, solidTorus_fingerMoveAlphaRight,
      solidTorus_fingerMoveBetaNext, solidTorus_fingerMoveBetaLeft, solidTorus_fingerMoveBetaRight]
    obtain ⟨⟩ := q
    decide
  alphaLeft_inr a := by
    rw [solidTorus_fingerMoveAlphaLeft, solidTorus_fingerMoveBorderRegion, solidTorus_arcEnd]
    fin_cases a <;> decide
  alphaRight_inr a := by
    rw [solidTorus_fingerMoveAlphaRight, solidTorus_fingerMoveBorderRegion, solidTorus_arcEnd]
    fin_cases a <;> decide
  alphaLeft_symm_inr a := by
    rw [solidTorus_fingerMoveAlphaLeft, solidTorus_fingerMoveBorderRegion, solidTorus_arcEnd,
      solidTorus_fingerMoveAlphaNext]
    fin_cases a <;> decide
  alphaRight_symm_inr a := by
    rw [solidTorus_fingerMoveAlphaRight, solidTorus_fingerMoveBorderRegion, solidTorus_arcEnd,
      solidTorus_fingerMoveAlphaNext]
    fin_cases a <;> decide
  borderRegion_last := by rw [solidTorus_fingerMoveBorderRegion]; decide

/-- **The solid torus after a finger move**: the bordered diagram
`TauCeti.BorderedHeegaardRegionSystem.solidTorus` with a finger of its arc `1` pushed across its
`β`-circle along `TauCeti.BorderedHeegaardRegionSystem.solidTorusFingerPath`. The arc `1` now meets
the `β`-circle in the two new points `Sum.inr 0` and `Sum.inr 1`. The regions are the region
`Sum.inl 0` of the basepoint, which now contains the inside of the finger, the upper piece
`Sum.inl 1` and the lower piece `Sum.inr 0` of the old region `1`, and the tip `Sum.inr 1` of the
finger, a bigon. -/
def fingerSolidTorus : BorderedHeegaardRegionSystem 1 4 (Fin 2) Empty (Unit ⊕ Fin 2)
    (Fin 2 ⊕ Fin 2) :=
  solidTorus.fingerMove isFingerPath_solidTorusFingerPath

/-- `fingerSolidTorus` is the finger move of `solidTorus`. -/
theorem fingerSolidTorus_def :
    fingerSolidTorus = solidTorus.fingerMove isFingerPath_solidTorusFingerPath :=
  (rfl)

/-- The old intersection point lies on the arc `0` and the two new points on the arc `1`. -/
theorem fingerSolidTorus_alpha :
    fingerSolidTorus.alpha = Sum.elim (fun _ ↦ .inl 0) (fun _ ↦ .inl 1) := by
  rw [fingerSolidTorus_def, fingerMove_alpha]
  funext q
  rcases q with _ | k <;> simp

/-- The arcs end where those of `solidTorus` do. -/
theorem fingerSolidTorus_arcEnd : ⇑fingerSolidTorus.arcEnd = Sum.elim ![0, 3] ![2, 1] := by
  rw [fingerSolidTorus_def, fingerMove_arcEnd, solidTorus_arcEnd]

/-- Along the `α`-curves, the old intersection point and the boundary node of the arc `0` follow
each other, and the arc `1` runs from its boundary node through the new points `0` and `1`. -/
theorem fingerSolidTorus_alphaNext : fingerSolidTorus.alphaNext =
    Equiv.swap (.inr 0) (.inl (.inl ())) * Equiv.swap (.inr 1) (.inl (.inr 1)) *
      Equiv.swap (.inr 1) (.inl (.inr 0)) := by
  rw [fingerSolidTorus_def, fingerMove_alphaNext, solidTorus_fingerMoveAlphaNext]

/-- The `β`-circle runs through the old point and then the new points `0` and `1`. -/
theorem fingerSolidTorus_betaNext :
    fingerSolidTorus.betaNext = Equiv.swap (.inl ()) (.inr 1) * Equiv.swap (.inl ()) (.inr 0) := by
  rw [fingerSolidTorus_def, fingerMove_betaNext, solidTorus_fingerMoveBetaNext]

/-- The regions to the left of the `α`-segments, by their starting nodes. -/
theorem fingerSolidTorus_alphaLeft : fingerSolidTorus.alphaLeft =
    Sum.elim (Sum.elim (fun _ ↦ .inr 0) ![.inl 0, .inl 1]) ![.inl 0, .inr 0] := by
  rw [fingerSolidTorus_def, fingerMove_alphaLeft, solidTorus_fingerMoveAlphaLeft]

/-- The regions to the right of the `α`-segments, by their starting nodes. -/
theorem fingerSolidTorus_alphaRight : fingerSolidTorus.alphaRight =
    Sum.elim (Sum.elim (fun _ ↦ .inl 1) ![.inr 1, .inl 0]) ![.inl 0, .inl 0] := by
  rw [fingerSolidTorus_def, fingerMove_alphaRight, solidTorus_fingerMoveAlphaRight]

/-- The regions to the left of the `β`-segments, by their starting points. -/
theorem fingerSolidTorus_betaLeft :
    fingerSolidTorus.betaLeft = Sum.elim (fun _ ↦ .inl 0) ![.inr 1, .inl 0] := by
  rw [fingerSolidTorus_def, fingerMove_betaLeft, solidTorus_fingerMoveBetaLeft]

/-- The regions to the right of the `β`-segments, by their starting points. -/
theorem fingerSolidTorus_betaRight :
    fingerSolidTorus.betaRight = Sum.elim (fun _ ↦ .inr 0) ![.inl 0, .inl 1] := by
  rw [fingerSolidTorus_def, fingerMove_betaRight, solidTorus_fingerMoveBetaRight]

/-- The boundary intervals lie in the region of the basepoint, except the interval `2`, beside
the upper piece, and the interval `3`, beside the lower piece. -/
theorem fingerSolidTorus_borderRegion :
    fingerSolidTorus.borderRegion = ![.inl 0, .inl 0, .inl 1, .inr 0, .inl 0] := by
  rw [fingerSolidTorus_def, fingerMove_borderRegion, solidTorus_fingerMoveBorderRegion]

/-- The basepoint lies in the region `Sum.inl 0`. -/
@[simp]
theorem fingerSolidTorus_borderRegion_zero : fingerSolidTorus.borderRegion 0 = .inl 0 := by
  rw [fingerSolidTorus_borderRegion]; rfl

/-- **The periodic domains of the solid torus after the finger move** are the multiples of the
two pieces of the old region `1` minus the tip: the transports of the multiples of the old
region `1`. -/
theorem mem_periodicDomains_fingerSolidTorus_iff {P : Fin 2 ⊕ Fin 2 → ℤ} :
    P ∈ fingerSolidTorus.periodicDomains ↔
      P (.inl 0) = 0 ∧ P (.inr 0) = P (.inl 1) ∧ P (.inr 1) = -P (.inl 1) := by
  rw [fingerSolidTorus_def, mem_periodicDomains_fingerMove_iff, mem_periodicDomains_solidTorus_iff]
  constructor
  · rintro ⟨h, h0⟩
    have h2 : P (.inr 0) = P (.inl 1) := by simpa [solidTorus_alphaLeft] using congrFun h (.inr 0)
    have h3 : P (.inr 1) = P (.inl 0) + P (.inl 0) - P (.inl 1) := by
      simpa [solidTorus_alphaLeft, solidTorus_alphaRight] using congrFun h (.inr 1)
    have h0 : P (.inl 0) = 0 := h0
    refine ⟨h0, h2, ?_⟩
    rw [h3, h0]
    ring
  · rintro ⟨h0, h2, h3⟩
    refine ⟨funext fun r ↦ ?_, h0⟩
    rcases r with r | k
    · simp
    · fin_cases k
      · simpa [solidTorus_alphaLeft] using h2
      · simp [solidTorus_alphaLeft, solidTorus_alphaRight, h0, h3]

/-- **The solid torus after the finger move is admissible**: a nonzero periodic domain has
opposite coefficients on the upper piece and on the tip. The finger move has made the diagram
admissible; `solidTorus` itself is not
(`TauCeti.BorderedHeegaardRegionSystem.not_admissible_solidTorus`). -/
theorem admissible_fingerSolidTorus : fingerSolidTorus.Admissible := by
  refine (admissible_iff _).2 fun P hP hnn ↦ ?_
  obtain ⟨h0, h2, h3⟩ := mem_periodicDomains_fingerSolidTorus_iff.1 hP
  have h1 : P (.inl 1) = 0 := by
    have h := hnn (.inr 1)
    have h' := hnn (.inl 1)
    simp only [Pi.zero_apply] at h h'
    omega
  funext r
  rcases r with r | k
  · fin_cases r
    exacts [h0, h1]
  · fin_cases k
    · simpa [h1] using h2
    · simpa [h1] using h3

/-- The mirror solid torus and the solid torus after the finger move have opposite boundaries,
since the finger move leaves the arcs ending where those of `solidTorus` do. -/
theorem isOppositeBoundary_mirrorSolidTorus_fingerSolidTorus :
    IsOppositeBoundary mirrorSolidTorus fingerSolidTorus :=
  isOppositeBoundary_iff.2 fun c ↦ by
    rw [fingerSolidTorus_def, fingerMove_arcEnd]
    exact isOppositeBoundary_iff.1 isOppositeBoundary_mirrorSolidTorus_solidTorus c

/-- Every region of the solid torus after the finger move lies beside its `β`-circle. -/
theorem isPointCovered_fingerSolidTorus : fingerSolidTorus.IsPointCovered := by
  refine isPointCovered_iff.2 fun r ↦ ?_
  rw [fingerSolidTorus_betaLeft, fingerSolidTorus_betaRight]
  rcases r with r | k
  · fin_cases r
    exacts [⟨.inl (), by simp⟩, ⟨.inr 1, by simp⟩]
  · fin_cases k
    exacts [⟨.inl (), by simp⟩, ⟨.inr 0, by simp⟩]

/-- The generator of the solid torus after the finger move at the new point `k` on the arc `1`. -/
def fingerSolidTorusGenerator (k : Fin 2) : fingerSolidTorus.Generator where
  point _ := .inr k
  beta_point _ := Subsingleton.elim _ _
  alpha_comp_point_injective := Function.injective_of_subsingleton _
  exists_alpha_point_eq_inr c := c.elim

/-- The generator at the new point `k` sits at that point. -/
@[simp]
theorem fingerSolidTorusGenerator_point (k : Fin 2) (j : Fin 1) :
    (fingerSolidTorusGenerator k).point j = .inr k :=
  (rfl)

/-- The generators at the new points occupy the arc `1`. -/
theorem occupied_fingerSolidTorusGenerator (k : Fin 2) :
    fingerSolidTorus.occupied (fingerSolidTorusGenerator k) = {1} := by
  ext a
  simp [fingerSolidTorus_alpha, eq_comm]

/-- The numbers of corners of the regions of the solid torus after the finger move: the upper and
the lower piece of the old region `1` are squares and the tip is a bigon. -/
theorem cornerCount_fingerSolidTorus (r : Fin 2 ⊕ Fin 2) :
    fingerSolidTorus.cornerCount r = Sum.elim ![10, 4] ![4, 2] r := by
  rw [cornerCount_eq_sum_sum_add_sum]
  simp only [Fintype.sum_sum_type, Fintype.univ_unit, Finset.sum_singleton, Fin.sum_univ_four,
    Fin.sum_univ_two, cornerRegion_eq, fingerSolidTorus_alphaNext, fingerSolidTorus_alphaLeft,
    fingerSolidTorus_alphaRight, fingerSolidTorus_borderRegion]
  rcases r with r | r <;> fin_cases r <;> decide

/-- **A weakly admissible diagram of `S¹ × S²` of genus two**: the mirror solid-torus diagram
`TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorus` glued to the solid torus after the finger
move, `TauCeti.BorderedHeegaardRegionSystem.fingerSolidTorus`. It differs from
`TauCeti.BorderedHeegaardRegionSystem.glueMirrorSolidTorus` by the finger move of the `α`-circle
`1` across the `β`-circle of the second piece. -/
@[expose]
def glueMirrorFingerSolidTorus : HeegaardRegionSystem (1 + 1) (Unit ⊕ (Unit ⊕ Fin 2))
    (GlueRegion mirrorSolidTorus fingerSolidTorus) Unit :=
  glue mirrorSolidTorus fingerSolidTorus (Equiv.emptySum _ _)
    isOppositeBoundary_mirrorSolidTorus_fingerSolidTorus isPointCovered_mirrorSolidTorus
    isPointCovered_fingerSolidTorus

/-- `glueMirrorFingerSolidTorus` is the gluing of `mirrorSolidTorus` to `fingerSolidTorus`. -/
theorem glueMirrorFingerSolidTorus_def :
    glueMirrorFingerSolidTorus = glue mirrorSolidTorus fingerSolidTorus (Equiv.emptySum _ _)
      isOppositeBoundary_mirrorSolidTorus_fingerSolidTorus isPointCovered_mirrorSolidTorus
      isPointCovered_fingerSolidTorus :=
  (rfl)

/-- **The diagram is weakly admissible**: the mirror solid torus is provincially admissible and the
solid torus after the finger move is admissible. -/
theorem weaklyAdmissible_glueMirrorFingerSolidTorus :
    glueMirrorFingerSolidTorus.WeaklyAdmissible :=
  weaklyAdmissible_glue_of_provinciallyAdmissible_of_admissible
    provinciallyAdmissible_mirrorSolidTorus admissible_fingerSolidTorus

/-- Across the boundary interval `0`, the regions of the basepoint are joined. -/
private theorem glueRegionLeft_zero_eq_inl_zero :
    glueRegionLeft mirrorSolidTorus fingerSolidTorus 0 =
      glueRegionRight mirrorSolidTorus fingerSolidTorus (.inl 0) := by
  simpa [mirrorSolidTorus_borderRegion, fingerSolidTorus_borderRegion] using
    glueRegionLeft_borderRegion mirrorSolidTorus fingerSolidTorus 0

/-- Across the boundary interval `1`, the region `1` of the mirror joins the lower piece. -/
private theorem glueRegionLeft_one_eq_inr_zero :
    glueRegionLeft mirrorSolidTorus fingerSolidTorus 1 =
      glueRegionRight mirrorSolidTorus fingerSolidTorus (.inr 0) := by
  simpa [mirrorSolidTorus_borderRegion, fingerSolidTorus_borderRegion] using
    glueRegionLeft_borderRegion mirrorSolidTorus fingerSolidTorus 1

/-- Across the boundary interval `2`, the region `1` of the mirror joins the upper piece. -/
private theorem glueRegionLeft_one_eq_inl_one :
    glueRegionLeft mirrorSolidTorus fingerSolidTorus 1 =
      glueRegionRight mirrorSolidTorus fingerSolidTorus (.inl 1) := by
  simpa [mirrorSolidTorus_borderRegion, fingerSolidTorus_borderRegion] using
    glueRegionLeft_borderRegion mirrorSolidTorus fingerSolidTorus 2

/-- **The periodic domain of the diagram**: the region `1` of the mirror solid torus with the upper
and the lower piece, glued along the boundary into a disc with six corners, minus the tip. -/
def glueMirrorFingerSolidTorusPeriodicDomain : GlueRegion mirrorSolidTorus fingerSolidTorus → ℤ :=
  GlueRegion.lift _ _ (Pi.single 1 1) (Sum.elim (Pi.single 1 1) ![1, -1]) fun i ↦ by
    rw [mirrorSolidTorus_borderRegion, fingerSolidTorus_borderRegion]
    fin_cases i <;> simp

/-- The tip of the finger, a bigon, as a domain of the glued diagram. -/
def glueMirrorFingerSolidTorusTip : GlueRegion mirrorSolidTorus fingerSolidTorus → ℤ :=
  GlueRegion.lift _ _ 0 (Pi.single (.inr 1) 1) fun i ↦ by
    fin_cases i <;> simp [fingerSolidTorus_borderRegion]

/-- On the mirror solid torus, the periodic domain is its region `1`. -/
@[simp]
theorem glueMirrorFingerSolidTorusPeriodicDomain_glueRegionLeft (r : Fin 2) :
    glueMirrorFingerSolidTorusPeriodicDomain (glueRegionLeft _ _ r) =
      (Pi.single 1 1 : Fin 2 → ℤ) r :=
  GlueRegion.lift_glueRegionLeft r

/-- On the second piece, the periodic domain is the sum of the two pieces minus the tip. -/
@[simp]
theorem glueMirrorFingerSolidTorusPeriodicDomain_glueRegionRight (r : Fin 2 ⊕ Fin 2) :
    glueMirrorFingerSolidTorusPeriodicDomain (glueRegionRight _ _ r) =
      Sum.elim (Pi.single 1 1 : Fin 2 → ℤ) ![1, -1] r :=
  GlueRegion.lift_glueRegionRight r

/-- The tip vanishes on the mirror solid torus. -/
@[simp]
theorem glueMirrorFingerSolidTorusTip_glueRegionLeft (r : Fin 2) :
    glueMirrorFingerSolidTorusTip (glueRegionLeft _ _ r) = 0 :=
  GlueRegion.lift_glueRegionLeft r

/-- On the second piece, the tip is its region `Sum.inr 1`. -/
@[simp]
theorem glueMirrorFingerSolidTorusTip_glueRegionRight (r : Fin 2 ⊕ Fin 2) :
    glueMirrorFingerSolidTorusTip (glueRegionRight _ _ r) =
      (Pi.single (.inr 1) 1 : Fin 2 ⊕ Fin 2 → ℤ) r :=
  GlueRegion.lift_glueRegionRight r

/-- **The periodic domains of the diagram** are the multiples of
`TauCeti.BorderedHeegaardRegionSystem.glueMirrorFingerSolidTorusPeriodicDomain`. -/
theorem periodicDomains_glueMirrorFingerSolidTorus :
    glueMirrorFingerSolidTorus.periodicDomains =
      AddSubgroup.zmultiples glueMirrorFingerSolidTorusPeriodicDomain := by
  ext D
  rw [glueMirrorFingerSolidTorus_def, mem_periodicDomains_glue_iff,
    mem_periodicDomains_mirrorSolidTorus_iff, mem_periodicDomains_fingerSolidTorus_iff,
    AddSubgroup.mem_zmultiples_iff]
  simp only [Function.comp_apply, ← glueRegionLeft_zero_eq_inl_zero,
    ← glueRegionLeft_one_eq_inr_zero,
    ← glueRegionLeft_one_eq_inl_one]
  constructor
  · rintro ⟨h0, -, -, h3⟩
    refine ⟨D (glueRegionLeft _ _ 1), funext_glueRegion _ _ (fun r ↦ ?_) fun r ↦ ?_⟩
    · fin_cases r <;> simp [h0]
    · rcases r with r | k
      · fin_cases r
        · simp [← glueRegionLeft_zero_eq_inl_zero, h0]
        · simp [← glueRegionLeft_one_eq_inl_one]
      · fin_cases k
        · simp [← glueRegionLeft_one_eq_inr_zero]
        · simp [h3]
  · rintro ⟨k, rfl⟩
    simp

/-- The tip of the finger is a domain from the generator at the new point `1` to that at the new
point `0`. -/
theorem isDomainBetween_fingerSolidTorusGenerator_tip :
    fingerSolidTorus.IsDomainBetween (fingerSolidTorusGenerator 1) (fingerSolidTorusGenerator 0)
      (Pi.single (.inr 1) 1) := by
  refine isDomainBetween_iff.2 ⟨fun q ↦ ?_, funext fun q ↦ ?_⟩
  · rcases q with _ | k
    · simp [BorderedHeegaardIntersectionSystem.generatorChain_apply,
        fingerSolidTorus_alphaNext, fingerSolidTorus_alphaLeft, fingerSolidTorus_alphaRight,
        Equiv.swap_apply_def, Equiv.Perm.mul_def]
    · fin_cases k <;> simp [BorderedHeegaardIntersectionSystem.generatorChain_apply,
        fingerSolidTorus_alphaNext, fingerSolidTorus_alphaLeft,
        fingerSolidTorus_alphaRight, Equiv.swap_apply_def, Equiv.Perm.mul_def, Pi.single_apply]
  · rcases q with _ | k
    · simp [BorderedHeegaardIntersectionSystem.generatorChain_apply,
        fingerSolidTorus_betaNext, fingerSolidTorus_betaLeft, fingerSolidTorus_betaRight,
        Equiv.swap_apply_def, Equiv.Perm.mul_def]
    · fin_cases k <;> simp [BorderedHeegaardIntersectionSystem.generatorChain_apply,
        fingerSolidTorus_betaNext, fingerSolidTorus_betaLeft,
        fingerSolidTorus_betaRight, Equiv.swap_apply_def, Equiv.Perm.mul_def, Pi.single_apply]

/-- The pair of generators of `mirrorSolidTorus` and of `fingerSolidTorus` at the new point `k`,
whose occupancies `{0}` and `{1}` are complementary. -/
private def glueMirrorFingerSolidTorusPair (k : Fin 2) :
    {x : mirrorSolidTorus.Generator × fingerSolidTorus.Generator //
      mirrorSolidTorus.occupied x.1 = (fingerSolidTorus.occupied x.2)ᶜ} :=
  ⟨(default, fingerSolidTorusGenerator k), by
    rw [occupied_mirrorSolidTorus, occupied_fingerSolidTorusGenerator]
    decide⟩

/-- The generator of the glued diagram made of the generator of the mirror solid torus and the
generator of the solid torus after the finger move at the new point `k`. -/
def glueMirrorFingerSolidTorusGenerator (k : Fin 2) : glueMirrorFingerSolidTorus.Generator :=
  (BorderedHeegaardIntersectionSystem.glueGeneratorEquiv (Equiv.emptySum _ _)).symm
    (glueMirrorFingerSolidTorusPair k)

/-- The generator at `k` restricts to the generator at `k` of the second piece. -/
@[simp]
theorem glueRight_glueMirrorFingerSolidTorusGenerator (k : Fin 2) :
    BorderedHeegaardIntersectionSystem.glueRight
      (H₁ := mirrorSolidTorus.toBorderedHeegaardIntersectionSystem)
      (H₂ := fingerSolidTorus.toBorderedHeegaardIntersectionSystem)
      (Equiv.emptySum (Empty ⊕ Empty) (Fin (1 + 1))) (glueMirrorFingerSolidTorusGenerator k) =
        fingerSolidTorusGenerator k := by
  have h := (BorderedHeegaardIntersectionSystem.glueGeneratorEquiv
    (Equiv.emptySum (Empty ⊕ Empty) (Fin (1 + 1)))).apply_symm_apply
      (glueMirrorFingerSolidTorusPair k)
  have h2 := congrArg (fun z ↦ z.val.2) h
  simp only [BorderedHeegaardIntersectionSystem.coe_glueGeneratorEquiv] at h2
  exact h2

/-- The pairs of generators at the two new points are all the pairs with complementary
occupancies: the generator at the old point occupies the arc `0`, as that of the mirror solid
torus does. -/
private theorem glueMirrorFingerSolidTorusPair_bijective :
    Function.Bijective glueMirrorFingerSolidTorusPair := by
  refine ⟨fun k l h ↦ ?_, fun ⟨⟨x₁, x₂⟩, hx⟩ ↦ ?_⟩
  · simpa [glueMirrorFingerSolidTorusPair] using
      congrArg (fun x ↦ x.val.2.point 0) h
  · rw [occupied_mirrorSolidTorus] at hx
    rcases hq : x₂.point 0 with _ | k
    · have h0 : (0 : Fin 2) ∈ fingerSolidTorus.occupied x₂ :=
        BorderedHeegaardIntersectionSystem.mem_occupied.2 ⟨0, by simp [hq, fingerSolidTorus_alpha]⟩
      have : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
      rw [hx, Finset.mem_compl] at this
      exact absurd h0 this
    · refine ⟨k, Subtype.ext (Prod.ext (Subsingleton.elim _ _) ?_)⟩
      refine BorderedHeegaardIntersectionSystem.Generator.ext (funext fun j ↦ ?_)
      rw [Subsingleton.elim j 0, hq]
      exact fingerSolidTorusGenerator_point k 0

/-- The two generators at the new points are all the generators of the glued diagram. -/
theorem glueMirrorFingerSolidTorusGenerator_bijective :
    Function.Bijective glueMirrorFingerSolidTorusGenerator :=
  (Equiv.bijective _).comp glueMirrorFingerSolidTorusPair_bijective

/-- **The glued diagram has two generators.** -/
theorem card_generator_glueMirrorFingerSolidTorus :
    Fintype.card glueMirrorFingerSolidTorus.Generator = 2 := by
  rw [← Fintype.card_of_bijective glueMirrorFingerSolidTorusGenerator_bijective, Fintype.card_fin]

/-- The tip vanishes on the mirror solid torus. -/
theorem glueMirrorFingerSolidTorusTip_comp_glueRegionLeft :
    glueMirrorFingerSolidTorusTip ∘ glueRegionLeft _ _ = 0 :=
  funext fun r ↦ by simp

/-- On the solid torus after the finger move, the tip is its region `Sum.inr 1`. -/
theorem glueMirrorFingerSolidTorusTip_comp_glueRegionRight :
    glueMirrorFingerSolidTorusTip ∘ glueRegionRight _ _ = Pi.single (.inr 1) 1 :=
  funext fun r ↦ by simp

/-- On the mirror solid torus, the periodic domain is its region `1`. -/
theorem glueMirrorFingerSolidTorusPeriodicDomain_comp_glueRegionLeft :
    glueMirrorFingerSolidTorusPeriodicDomain ∘ glueRegionLeft _ _ = Pi.single 1 1 :=
  funext fun r ↦ by simp

/-- On the solid torus after the finger move, the periodic domain is the sum of the two pieces
minus the tip. -/
theorem glueMirrorFingerSolidTorusPeriodicDomain_comp_glueRegionRight :
    glueMirrorFingerSolidTorusPeriodicDomain ∘ glueRegionRight _ _ =
      Sum.elim (Pi.single 1 1) ![1, -1] :=
  funext fun r ↦ by simp

/-- The tip is a domain from the generator `1` to the generator `0` of the glued diagram. -/
theorem isDomainBetween_glueMirrorFingerSolidTorusTip :
    glueMirrorFingerSolidTorus.IsDomainBetween (glueMirrorFingerSolidTorusGenerator 1)
      (glueMirrorFingerSolidTorusGenerator 0) glueMirrorFingerSolidTorusTip := by
  refine (isDomainBetween_glue_iff (e := Equiv.emptySum (Empty ⊕ Empty) (Fin (1 + 1)))
    (hopp := isOppositeBoundary_mirrorSolidTorus_fingerSolidTorus)
    (h₁ := isPointCovered_mirrorSolidTorus) (h₂ := isPointCovered_fingerSolidTorus)).2 ⟨?_, ?_⟩
  · rw [glueMirrorFingerSolidTorusTip_comp_glueRegionLeft, Subsingleton.elim
      (BorderedHeegaardIntersectionSystem.glueLeft _ (glueMirrorFingerSolidTorusGenerator 0))
      (BorderedHeegaardIntersectionSystem.glueLeft _ (glueMirrorFingerSolidTorusGenerator 1))]
    exact isDomainBetween_zero _
  · rw [glueMirrorFingerSolidTorusTip_comp_glueRegionRight,
      glueRight_glueMirrorFingerSolidTorusGenerator, glueRight_glueMirrorFingerSolidTorusGenerator]
    exact isDomainBetween_fingerSolidTorusGenerator_tip

/-- **The tip has Maslov index one** for the Euler characteristics of the glued regions given by
discs on the pieces: its Euler measure is `1 - 2/4` and it fills one quadrant at each of the
new points. -/
theorem maslovIndex_glueMirrorFingerSolidTorusTip :
    glueMirrorFingerSolidTorus.maslovIndex (glueEulerChar mirrorSolidTorus fingerSolidTorus 1 1)
      (glueMirrorFingerSolidTorusGenerator 1) (glueMirrorFingerSolidTorusGenerator 0)
      glueMirrorFingerSolidTorusTip = 1 := by
  refine (glue_maslovIndex (e := Equiv.emptySum (Empty ⊕ Empty) (Fin (1 + 1)))
    (hopp := isOppositeBoundary_mirrorSolidTorus_fingerSolidTorus)
    (h₁ := isPointCovered_mirrorSolidTorus) (h₂ := isPointCovered_fingerSolidTorus) 1 1 _ _
    _).trans ?_
  rw [glueMirrorFingerSolidTorusTip_comp_glueRegionLeft,
    glueMirrorFingerSolidTorusTip_comp_glueRegionRight,
    glueRight_glueMirrorFingerSolidTorusGenerator, glueRight_glueMirrorFingerSolidTorusGenerator,
    eulerMeasure_single, cornerCount_fingerSolidTorus]
  simp [fingerSolidTorus_alphaNext, fingerSolidTorus_alphaLeft,
    fingerSolidTorus_alphaRight, Equiv.swap_apply_def, Equiv.Perm.mul_def, Pi.single_apply]
  norm_num

/-- **The periodic domain has Maslov index zero**, between any two generators: the region `1` of the
mirror solid torus contributes `-1/2 + 1/2 + 1/2`, and on the second piece the two squares and
the bigon contribute `0 + 0 - 1/2`. -/
theorem maslovIndex_glueMirrorFingerSolidTorusPeriodicDomain (k l : Fin 2) :
    glueMirrorFingerSolidTorus.maslovIndex (glueEulerChar mirrorSolidTorus fingerSolidTorus 1 1)
      (glueMirrorFingerSolidTorusGenerator k) (glueMirrorFingerSolidTorusGenerator l)
      glueMirrorFingerSolidTorusPeriodicDomain = 0 := by
  refine (glue_maslovIndex (e := Equiv.emptySum (Empty ⊕ Empty) (Fin (1 + 1)))
    (hopp := isOppositeBoundary_mirrorSolidTorus_fingerSolidTorus)
    (h₁ := isPointCovered_mirrorSolidTorus) (h₂ := isPointCovered_fingerSolidTorus) 1 1 _ _
    _).trans ?_
  rw [glueMirrorFingerSolidTorusPeriodicDomain_comp_glueRegionLeft,
    glueMirrorFingerSolidTorusPeriodicDomain_comp_glueRegionRight,
    glueRight_glueMirrorFingerSolidTorusGenerator, glueRight_glueMirrorFingerSolidTorusGenerator,
    eulerMeasure_single, cornerCount_mirrorSolidTorus, eulerMeasure_apply, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_two, cornerCount_fingerSolidTorus, cornerCount_fingerSolidTorus,
    cornerCount_fingerSolidTorus, cornerCount_fingerSolidTorus]
  fin_cases k <;> fin_cases l <;>
    norm_num [
      fingerSolidTorus_alphaNext, fingerSolidTorus_alphaLeft, fingerSolidTorus_alphaRight,
      mirrorSolidTorus_alphaNext, mirrorSolidTorus_alphaLeft, mirrorSolidTorus_alphaRight,
      Equiv.swap_apply_def, Equiv.Perm.mul_def, Pi.single_apply]

/-- The basepoint of the glued diagram lies in the region `0` of the mirror solid torus. -/
@[simp]
theorem glueMirrorFingerSolidTorus_basepoint (z : Unit) :
    glueMirrorFingerSolidTorus.basepoint z = glueRegionLeft _ _ 0 := by
  rw [glueMirrorFingerSolidTorus_def, glue_basepoint, mirrorSolidTorus_borderRegion_zero]

/-- A domain from the generator `1` to the generator `0` avoiding the basepoint is the tip plus a
multiple of the periodic domain. -/
private theorem exists_eq_tip_add_zsmul {D : GlueRegion mirrorSolidTorus fingerSolidTorus → ℤ}
    (hD : glueMirrorFingerSolidTorus.IsDomainBetween (glueMirrorFingerSolidTorusGenerator 1)
      (glueMirrorFingerSolidTorusGenerator 0) D)
    (hz : ∀ z, D (glueMirrorFingerSolidTorus.basepoint z) = 0) :
    ∃ m : ℤ, D = glueMirrorFingerSolidTorusTip + m • glueMirrorFingerSolidTorusPeriodicDomain := by
  have hP := isDomainBetween_glueMirrorFingerSolidTorusTip.sub_mem_periodicDomains_iff.2
    ⟨hD, fun z ↦ by rw [hz z]; simp⟩
  rw [periodicDomains_glueMirrorFingerSolidTorus, AddSubgroup.mem_zmultiples_iff] at hP
  obtain ⟨m, hm⟩ := hP
  exact ⟨m, by rw [hm, add_sub_cancel]⟩

/-- **The domains counted by the hat differential from the generator `1` to the generator `0`**:
the tip of the finger and the tip plus the periodic domain. -/
theorem hatDomains_glueMirrorFingerSolidTorus_one_zero :
    glueMirrorFingerSolidTorus.hatDomains (glueEulerChar mirrorSolidTorus fingerSolidTorus 1 1)
      (glueMirrorFingerSolidTorusGenerator 1) (glueMirrorFingerSolidTorusGenerator 0) =
      {glueMirrorFingerSolidTorusTip,
        glueMirrorFingerSolidTorusTip + glueMirrorFingerSolidTorusPeriodicDomain} := by
  ext D
  rw [HeegaardRegionSystem.mem_hatDomains_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hD, hz, hD0, -⟩
    obtain ⟨m, rfl⟩ := exists_eq_tip_add_zsmul hD hz
    have h1 := hD0 (glueRegionLeft _ _ 1)
    have h2 := hD0 (glueRegionRight _ _ (.inr 1))
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      glueMirrorFingerSolidTorusTip_glueRegionLeft, glueMirrorFingerSolidTorusTip_glueRegionRight,
      glueMirrorFingerSolidTorusPeriodicDomain_glueRegionLeft,
      glueMirrorFingerSolidTorusPeriodicDomain_glueRegionRight] at h1 h2
    norm_num at h1 h2
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact .inl (by simp)
    · exact .inr (by simp)
  · have hT0 : 0 ≤ glueMirrorFingerSolidTorusTip := fun r ↦ by
      rcases exists_glueRegionLeft_or_exists_glueRegionRight _ _ r with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · simp
      · simp [Pi.single_apply, apply_ite]
    rintro (rfl | rfl)
    · exact ⟨isDomainBetween_glueMirrorFingerSolidTorusTip, fun _ ↦ by simp, hT0,
        maslovIndex_glueMirrorFingerSolidTorusTip⟩
    · have hP : glueMirrorFingerSolidTorusTip + glueMirrorFingerSolidTorusPeriodicDomain -
          glueMirrorFingerSolidTorusTip ∈ glueMirrorFingerSolidTorus.periodicDomains := by
        rw [add_sub_cancel_left, periodicDomains_glueMirrorFingerSolidTorus]
        exact AddSubgroup.mem_zmultiples _
      obtain ⟨hD, hz⟩ :=
        isDomainBetween_glueMirrorFingerSolidTorusTip.sub_mem_periodicDomains_iff.1 hP
      refine ⟨hD, fun z ↦ by rw [hz z]; simp, fun r ↦ ?_, ?_⟩
      · rcases exists_glueRegionLeft_or_exists_glueRegionRight _ _ r with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · fin_cases r <;> simp
        · rcases r with r | r <;> fin_cases r <;> simp
      · rw [map_add, maslovIndex_glueMirrorFingerSolidTorusTip,
          maslovIndex_glueMirrorFingerSolidTorusPeriodicDomain, add_zero]

/-- **No domain is counted by the hat differential from the generator `0` to the generator `1`**:
such a domain would be a multiple of the periodic domain minus the tip, which is negative either on
the tip or on the region `1` of the mirror solid torus. This holds for all Euler characteristics
of the regions. -/
theorem hatDomains_glueMirrorFingerSolidTorus_zero_one
    (χ : GlueRegion mirrorSolidTorus fingerSolidTorus → ℤ) :
    glueMirrorFingerSolidTorus.hatDomains χ (glueMirrorFingerSolidTorusGenerator 0)
      (glueMirrorFingerSolidTorusGenerator 1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD ↦ ?_
  obtain ⟨hD, hz, hD0, -⟩ := HeegaardRegionSystem.mem_hatDomains_iff.1 hD
  obtain ⟨m, hm⟩ := exists_eq_tip_add_zsmul hD.neg (fun z ↦ by simpa using hz z)
  have h1 := congrFun hm (glueRegionLeft _ _ 1)
  have h2 := congrFun hm (glueRegionRight _ _ (.inr 1))
  have h1' := hD0 (glueRegionLeft _ _ 1)
  have h2' := hD0 (glueRegionRight _ _ (.inr 1))
  simp only [Pi.neg_apply, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    glueMirrorFingerSolidTorusTip_glueRegionLeft, glueMirrorFingerSolidTorusTip_glueRegionRight,
    glueMirrorFingerSolidTorusPeriodicDomain_glueRegionLeft,
    glueMirrorFingerSolidTorusPeriodicDomain_glueRegionRight] at h1 h2 h1' h2'
  norm_num at h1 h2
  omega

/-- **The hat differential of the weakly admissible diagram of `S¹ × S²` vanishes**, for the Euler
characteristics of its regions glued from discs: the two domains counted from the generator `1` to
the generator `0` cancel modulo two, and no domain is counted in the other direction. -/
@[simp]
theorem hatDifferential_glueMirrorFingerSolidTorus :
    glueMirrorFingerSolidTorus.hatDifferential
      (glueEulerChar mirrorSolidTorus fingerSolidTorus 1 1) = 0 := by
  refine HeegaardRegionSystem.hatDifferential_eq_zero_iff.2 fun x y ↦ ?_
  obtain ⟨k, rfl⟩ := glueMirrorFingerSolidTorusGenerator_bijective.2 x
  obtain ⟨l, rfl⟩ := glueMirrorFingerSolidTorusGenerator_bijective.2 y
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact weaklyAdmissible_glueMirrorFingerSolidTorus.hatCoefficient_self _ _
  · exact HeegaardRegionSystem.hatCoefficient_eq_zero_of_hatDomains_eq_empty
      (hatDomains_glueMirrorFingerSolidTorus_zero_one _)
  · rw [HeegaardRegionSystem.hatCoefficient_def, hatDomains_glueMirrorFingerSolidTorus_one_zero,
      Set.ncard_pair, ZMod.natCast_self]
    · intro h
      have := congrFun h (glueRegionLeft _ _ 1)
      simp at this
  · exact weaklyAdmissible_glueMirrorFingerSolidTorus.hatCoefficient_self _ _

/-- The hat differential of the glued diagram squares to zero, since it vanishes. -/
theorem hatDifferential_glueMirrorFingerSolidTorus_comp_self_eq_zero :
    glueMirrorFingerSolidTorus.hatDifferential (glueEulerChar mirrorSolidTorus fingerSolidTorus 1 1)
        ∘ₗ glueMirrorFingerSolidTorus.hatDifferential
          (glueEulerChar mirrorSolidTorus fingerSolidTorus 1 1) = 0 := by
  rw [hatDifferential_glueMirrorFingerSolidTorus, LinearMap.zero_comp]

/-- **The hat homology of the weakly admissible diagram of `S¹ × S²` has rank two**, the rank of
`\widehat{HF}(S¹ × S²)`. -/
theorem finrank_hatHomology_glueMirrorFingerSolidTorus :
    Module.finrank (ZMod 2)
      (glueMirrorFingerSolidTorus.hatHomology (glueEulerChar mirrorSolidTorus fingerSolidTorus 1 1)
        hatDifferential_glueMirrorFingerSolidTorus_comp_self_eq_zero) = 2 := by
  rw [HeegaardRegionSystem.finrank_hatHomology_of_hatDifferential_eq_zero
      hatDifferential_glueMirrorFingerSolidTorus, card_generator_glueMirrorFingerSolidTorus]

/-! ### The finger move on the mirror piece, with Euler characteristics glued from discs -/

/-- The region `B` of `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorus` glued from
the old region `1` is a disc: the two pieces of the old region `1` and the region `1` of
`solidTorus` are joined along the two boundary intervals `1` and `2`. -/
theorem glueEulerChar_glueFingerMirrorSolidTorus_inl_one :
    glueEulerChar fingerMirrorSolidTorus solidTorus 1 1
      (glueRegionLeft fingerMirrorSolidTorus solidTorus (.inl 1)) = 1 := by
  have hAB := glueRegionLeft_fingerMirrorSolidTorus_inl_zero_ne_inl_one
  have hBT := glueRegionLeft_fingerMirrorSolidTorus_inl_one_ne_inr_one
  simp only [glueEulerChar_apply, Finset.sum_filter, Finset.card_filter, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_four, fingerMirrorSolidTorus_borderRegion]
  simp [hAB, hBT.symm]

/-- The tip `T` of the finger in `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorus`
is a disc: it lies inside the finger-moved piece, away from the boundary. -/
theorem glueEulerChar_glueFingerMirrorSolidTorus_inr_one :
    glueEulerChar fingerMirrorSolidTorus solidTorus 1 1
      (glueRegionLeft fingerMirrorSolidTorus solidTorus (.inr 1)) = 1 := by
  have hAT := glueRegionLeft_fingerMirrorSolidTorus_inl_zero_ne_inr_one
  have hBT := glueRegionLeft_fingerMirrorSolidTorus_inl_one_ne_inr_one
  simp only [glueEulerChar_apply, Finset.sum_filter, Finset.card_filter, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_four, fingerMirrorSolidTorus_borderRegion]
  simp [hAT, hBT]

/-- **The hat differential of `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorus`
vanishes** for the Euler characteristics of its regions glued from discs: the region `B` glued from
the old region `1` and the tip `T` of the finger are both discs, so the two domains counted from
the generator at `Sum.inr 1` to the generator at `Sum.inr 0` cancel modulo two. -/
@[simp]
theorem hatDifferential_glueFingerMirrorSolidTorus_glueEulerChar :
    glueFingerMirrorSolidTorus.hatDifferential
      (glueEulerChar fingerMirrorSolidTorus solidTorus 1 1) = 0 :=
  hatDifferential_glueFingerMirrorSolidTorus_eq_zero_iff.2 <| by
    rw [glueEulerChar_glueFingerMirrorSolidTorus_inl_one,
      glueEulerChar_glueFingerMirrorSolidTorus_inr_one]

/-- **The hat homology of `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorus` has
rank two**, the rank of `\widehat{HF}(S¹ × S²)`, for the Euler characteristics of its regions glued
from discs. Before the finger move the glued diagram had no generator
(`TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueMirrorSolidTorus`). -/
theorem finrank_hatHomology_glueFingerMirrorSolidTorus_glueEulerChar :
    Module.finrank (ZMod 2)
      (glueFingerMirrorSolidTorus.hatHomology (glueEulerChar fingerMirrorSolidTorus solidTorus 1 1)
        (hatDifferential_glueFingerMirrorSolidTorus_comp_self_eq_zero _)) = 2 :=
  finrank_hatHomology_glueFingerMirrorSolidTorus <| by
    rw [glueEulerChar_glueFingerMirrorSolidTorus_inl_one,
      glueEulerChar_glueFingerMirrorSolidTorus_inr_one]

end BorderedHeegaardRegionSystem

end TauCeti
