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
# An admissible glued diagram of `S¹ × S²`

Gluing the mirror solid-torus diagram `TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorus` to
the solid-torus diagram `TauCeti.BorderedHeegaardRegionSystem.solidTorus` gives a closed diagram of
genus two of `S¹ × S²`, `TauCeti.BorderedHeegaardRegionSystem.glueMirrorSolidTorus`, which has no
generator and is not weakly admissible: its `β`-circles are parallel and miss the `α`-circle `1`.
This file makes the first piece admissible by a finger move and shows that the glued diagram is then
weakly admissible with hat homology of rank two, the rank of `\widehat{HF}(S¹ × S²)`.

**The finger move.** In the punctured square of `mirrorSolidTorus`, the arc `1` is the bottom side,
identified with the top side, and the `β`-circle is the horizontal line `y = 1/2`, with the
region `1` above it and the region `0`, containing the basepoint, below it. Push a finger of the
initial segment of the arc `1` down from the top side through the region `1` and across the
`β`-circle (`TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorusFingerPath`). Since the region `1`
lies to the left of the `β`-circle, this is the move
`TauCeti.BorderedHeegaardRegionSystem.leftFingerMove`, and the result is
`TauCeti.BorderedHeegaardRegionSystem.fingerMirrorSolidTorus`. The `β`-circle now meets the arc `1`
in the two new points `Sum.inr 0` and `Sum.inr 1`. The finger cuts the region `1` into the piece
`Sum.inr 0` beside the boundary interval `2` and the rest `Sum.inl 1` beside the interval `1`; its
tip beyond the `β`-circle is the bigon `Sum.inr 1`, and its inside joins the region `Sum.inl 0` of
the basepoint. All four regions are discs, with `10`, `4`, `4` and `2` corners
(`TauCeti.BorderedHeegaardRegionSystem.cornerCount_fingerMirrorSolidTorus`).

**Admissibility.** The periodic domains of the moved diagram are the transports of those of
`mirrorSolidTorus`, the multiples of its region `1`. The transport of the region `1` has
multiplicity `1` on both of its pieces and `0 + 0 - 1 = -1` on the tip
(`TauCeti.BorderedHeegaardRegionSystem.mem_periodicDomains_fingerMirrorSolidTorus_iff`), so the
moved diagram is admissible
(`TauCeti.BorderedHeegaardRegionSystem.admissible_fingerMirrorSolidTorus`), whereas
`mirrorSolidTorus` is not. Glued to the provincially admissible `solidTorus`, it gives a weakly
admissible closed diagram
(`TauCeti.BorderedHeegaardRegionSystem.weaklyAdmissible_glueFingerMirrorSolidTorus`), by
Lipshitz–Ozsváth–Thurston's Lemma 4.33.

**Generators.** The generators of the glued diagram
`TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorus` are the pairs of generators of
the two pieces with complementary occupancies. The generator of `solidTorus` occupies the arc `0`,
so the point of the first piece must lie on the arc `1`: it is one of the two new points, and the
glued diagram has the two generators
`TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorusGenerator 0` and `… 1`
(`TauCeti.BorderedHeegaardRegionSystem.card_generator_glueFingerMirrorSolidTorus`).

**The hat differential.** A domain of the glued diagram is a pair of domains of the two pieces
agreeing across the boundary. Solving the boundary conditions, the nonnegative domains with
multiplicity zero at the basepoint are zero from a generator to itself, none from the generator
`0` to the generator `1`, and two from the generator `1` to the generator `0`
(`TauCeti.BorderedHeegaardRegionSystem.eq_zero_or_eq_glueFingerMirrorSolidTorusTip_or_eq_glueFingerMirrorSolidTorusOuterBigon`):
the tip `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorusTip`, and the outer bigon
`TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorusOuterBigon`, outside the finger,
made of the two pieces of the region `1` and the region `1` of `solidTorus`, joined across the
boundary into a disc with two corners. Their difference is the periodic domain. For the Euler
characteristics of the glued regions when every region of both pieces is a disc, both have Maslov
index one (`TauCeti.BorderedHeegaardRegionSystem.maslovIndex_glueFingerMirrorSolidTorusTip`,
`TauCeti.BorderedHeegaardRegionSystem.maslovIndex_glueFingerMirrorSolidTorusOuterBigon`), as for
the two bigons of the genus-one diagram `TauCeti.HeegaardRegionSystem.circleTimesSphere`. So the
coefficient from the generator `1` to the generator `0` counts two domains and vanishes modulo
two, the hat differential vanishes
(`TauCeti.BorderedHeegaardRegionSystem.hatDifferential_glueFingerMirrorSolidTorus`), and the hat
homology has rank two
(`TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueFingerMirrorSolidTorus`).

Together with `TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueDualSolidTorus`, this
computes the hat homology of glued solid-torus diagrams of `S³` and, after making the pieces
admissible, of `S¹ × S²`. That the incidence data come from actual surfaces, and the comparison of
the combinatorial count with holomorphic discs, are not part of this file.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorusFingerPath`: the finger of the arc `1` of
  `mirrorSolidTorus` across its `β`-circle.
* `TauCeti.BorderedHeegaardRegionSystem.fingerMirrorSolidTorus`: the mirror solid-torus diagram
  after this finger move.
* `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorus`: the closed diagram of
  `S¹ × S²` glued from it and `solidTorus`.
* `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorusGenerator`: its two generators.
* `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorusTip`,
  `TauCeti.BorderedHeegaardRegionSystem.glueFingerMirrorSolidTorusOuterBigon`: the two counted
  domains.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.admissible_fingerMirrorSolidTorus`: the moved piece is
  admissible.
* `TauCeti.BorderedHeegaardRegionSystem.weaklyAdmissible_glueFingerMirrorSolidTorus`: the glued
  diagram is weakly admissible.
* `TauCeti.BorderedHeegaardRegionSystem.hatDomains_glueFingerMirrorSolidTorus_one_zero`,
  `TauCeti.BorderedHeegaardRegionSystem.hatDomains_glueFingerMirrorSolidTorus_zero_one`: the
  counted domains between the two generators.
* `TauCeti.BorderedHeegaardRegionSystem.hatDifferential_glueFingerMirrorSolidTorus`: the hat
  differential vanishes.
* `TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueFingerMirrorSolidTorus`: the hat
  homology has rank two.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Section 4.4
  (admissibility by isotopies of the `α`-curves), Lemma 4.33 (admissibility of the glued diagram)
  and Chapter 11 (solid tori).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §5 (admissible diagrams by finger
  moves) and §8 (`\widehat{HF}(S¹ × S²)`).
-/

public section

noncomputable section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

/-! ### The finger move -/

/-- **The finger of the mirror solid torus**: in `mirrorSolidTorus` with reversed `β`-circle, the
finger leaves the initial segment of the arc `1` into the region `1` to its left and crosses the
`β`-arc starting at the intersection point, which has the region `1` to its right. The cut-off
piece is bounded by the first part of the arc `1`, the boundary interval `2`, the right side of the
initial segment of the arc `0` and the first part of the `β`-arc. -/
def mirrorSolidTorusFingerPath : FingerPath Unit (Fin 2) 4 :=
  ⟨.inr 1, (), {.inr 1}, {.inr 0}, ∅, {()}, {2}⟩

/-- The predecessors along the `α`-curves after the finger move of the mirror solid torus: the arc
`0` alternates between the old point and its boundary node, and the arc `1` runs from its boundary
node through `Sum.inr 0` and `Sum.inr 1`. -/
private theorem fingerMoveAlphaNext_symm_mirrorSolidTorusFingerPath :
    ⇑(mirrorSolidTorus.reverseBeta.fingerMoveAlphaNext mirrorSolidTorusFingerPath).symm =
      Sum.elim (Sum.elim (fun _ ↦ .inr 0) ![.inr 1, .inl (.inr 0)])
        ![.inl (.inl ()), .inl (.inr 1)] := by
  funext w
  rw [fingerMoveAlphaNext_symm_apply]
  rcases w with (⟨⟩ | k) | k
  all_goals try fin_cases k
  all_goals simp [mirrorSolidTorusFingerPath, mirrorSolidTorus_alphaNext, Equiv.Perm.mul_def,
    Equiv.swap_apply_def, fingerMoveNode_inl, fingerMoveNode_inr]

/-- The successor along the `β`-circle after the finger move of the reversed mirror solid torus:
the old point, then `Sum.inr 0` and `Sum.inr 1`. -/
private theorem fingerMoveBetaNext_mirrorSolidTorusFingerPath :
    ⇑(mirrorSolidTorus.reverseBeta.fingerMoveBetaNext mirrorSolidTorusFingerPath) =
      Sum.elim (fun _ ↦ .inr 0) ![.inr 1, .inl ()] := by
  funext w
  rcases w with ⟨⟩ | k
  all_goals try fin_cases k
  all_goals simp [fingerMoveBetaNext_def, mirrorSolidTorusFingerPath, Equiv.Perm.mul_def,
    Equiv.swap_apply_def]

/-- The predecessor along the `β`-circle after the finger move of the reversed mirror solid
torus. -/
private theorem fingerMoveBetaNext_symm_mirrorSolidTorusFingerPath :
    ⇑(mirrorSolidTorus.reverseBeta.fingerMoveBetaNext mirrorSolidTorusFingerPath).symm =
      Sum.elim (fun _ ↦ .inr 1) ![.inl (), .inr 0] := by
  funext w
  rw [Equiv.symm_apply_eq, fingerMoveBetaNext_mirrorSolidTorusFingerPath]
  rcases w with ⟨⟩ | k
  all_goals try fin_cases k
  all_goals rfl

/-- **The finger of the mirror solid torus is a finger path**: the recorded sides lie in the
region `1`, and the regions still meet consistently at the old point and at the ends of the arcs
after the cut. -/
theorem isFingerPath_mirrorSolidTorusFingerPath :
    mirrorSolidTorus.reverseBeta.IsFingerPath mirrorSolidTorusFingerPath := by
  constructor
  case crossingCompatible =>
    rintro ⟨⟩
    rw [HeegaardRegionSystem.isCrossingCompatible_iff,
      fingerMoveAlphaNext_symm_mirrorSolidTorusFingerPath,
      fingerMoveBetaNext_symm_mirrorSolidTorusFingerPath]
    simp [mirrorSolidTorusFingerPath, mirrorSolidTorus_alphaLeft, mirrorSolidTorus_alphaRight]
  case alphaLeft_symm_inr | alphaRight_symm_inr =>
    rintro a
    rw [fingerMoveAlphaNext_symm_mirrorSolidTorusFingerPath]
    fin_cases a <;>
      simp [mirrorSolidTorusFingerPath, mirrorSolidTorus_alphaLeft, mirrorSolidTorus_alphaRight,
        mirrorSolidTorus_arcEnd, fingerMoveBorderRegion_apply, mirrorSolidTorus_borderRegion]
  all_goals simp [mirrorSolidTorusFingerPath, mirrorSolidTorus_alphaLeft,
    mirrorSolidTorus_alphaRight, mirrorSolidTorus_arcEnd, fingerMoveBorderRegion_apply,
    mirrorSolidTorus_borderRegion]

/-- **The mirror solid torus after a finger move**: `mirrorSolidTorus` with a finger of its arc `1`
pushed across its `β`-circle (`TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorusFingerPath`).
The `β`-circle crosses the arc `0` at the old point and the arc `1` at the two new points
`Sum.inr 0` and `Sum.inr 1`. The regions are the region `Sum.inl 0` of the basepoint, containing
the inside of the finger, the two pieces `Sum.inl 1` and `Sum.inr 0` of the old region `1`, and
the tip `Sum.inr 1` of the finger. -/
def fingerMirrorSolidTorus :
    BorderedHeegaardRegionSystem 1 4 (Fin 2) Empty (Unit ⊕ Fin 2) (Fin 2 ⊕ Fin 2) :=
  mirrorSolidTorus.leftFingerMove isFingerPath_mirrorSolidTorusFingerPath

/-- `fingerMirrorSolidTorus` is the left finger move of `mirrorSolidTorus` along
`mirrorSolidTorusFingerPath`. -/
theorem fingerMirrorSolidTorus_def :
    fingerMirrorSolidTorus =
      mirrorSolidTorus.leftFingerMove isFingerPath_mirrorSolidTorusFingerPath :=
  (rfl)

/-! ### The incidence data of the moved diagram -/

/-- The old point of `fingerMirrorSolidTorus` lies on the arc `0`, the two new points on the
arc `1`. -/
@[simp]
theorem fingerMirrorSolidTorus_alpha :
    fingerMirrorSolidTorus.alpha = Sum.elim (fun _ ↦ .inl 0) fun _ ↦ .inl 1 := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alpha]
  funext q
  rcases q with ⟨⟩ | k <;> simp [mirrorSolidTorusFingerPath]

/-- The predecessors along the `α`-curves of `fingerMirrorSolidTorus`. -/
theorem fingerMirrorSolidTorus_alphaNext_symm :
    ⇑fingerMirrorSolidTorus.alphaNext.symm =
      Sum.elim (Sum.elim (fun _ ↦ .inr 0) ![.inr 1, .inl (.inr 0)])
        ![.inl (.inl ()), .inl (.inr 1)] := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaNext, ← fingerMoveAlphaNext_reverseBeta,
    fingerMoveAlphaNext_symm_mirrorSolidTorusFingerPath]

/-- The regions to the left of the `α`-segments of `fingerMirrorSolidTorus`. -/
theorem fingerMirrorSolidTorus_alphaLeft :
    fingerMirrorSolidTorus.alphaLeft =
      Sum.elim (Sum.elim (fun _ ↦ .inl 0) ![.inl 0, .inl 1]) ![.inl 1, .inr 0] := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaLeft]
  funext w
  rcases w with (⟨⟩ | k) | k
  all_goals try fin_cases k
  all_goals simp [mirrorSolidTorusFingerPath, mirrorSolidTorus_alphaLeft]

/-- The regions to the right of the `α`-segments of `fingerMirrorSolidTorus`. -/
theorem fingerMirrorSolidTorus_alphaRight :
    fingerMirrorSolidTorus.alphaRight =
      Sum.elim (Sum.elim (fun _ ↦ .inl 0) ![.inr 1, .inl 0]) ![.inr 0, .inl 0] := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_alphaRight]
  funext w
  rcases w with (⟨⟩ | k) | k
  all_goals try fin_cases k
  all_goals simp [mirrorSolidTorusFingerPath, mirrorSolidTorus_alphaRight]

/-- The predecessors along the `β`-circle of `fingerMirrorSolidTorus`: it runs from the old point
through `Sum.inr 1` and then `Sum.inr 0`. -/
theorem fingerMirrorSolidTorus_betaNext_symm :
    ⇑fingerMirrorSolidTorus.betaNext.symm = Sum.elim (fun _ ↦ .inr 0) ![.inr 1, .inl ()] := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_betaNext, Equiv.symm_symm,
    fingerMoveBetaNext_mirrorSolidTorusFingerPath]

/-- The regions to the left of the `β`-segments of `fingerMirrorSolidTorus`. -/
theorem fingerMirrorSolidTorus_betaLeft :
    fingerMirrorSolidTorus.betaLeft = Sum.elim (fun _ ↦ .inl 1) ![.inr 0, .inl 0] := by
  funext q
  rw [fingerMirrorSolidTorus_def, leftFingerMove_betaLeft,
    fingerMoveBetaNext_symm_mirrorSolidTorusFingerPath]
  rcases q with ⟨⟩ | k
  all_goals try fin_cases k
  all_goals simp [mirrorSolidTorusFingerPath, mirrorSolidTorus_alphaRight]

/-- The regions to the right of the `β`-segments of `fingerMirrorSolidTorus`. -/
theorem fingerMirrorSolidTorus_betaRight :
    fingerMirrorSolidTorus.betaRight = Sum.elim (fun _ ↦ .inl 0) ![.inl 0, .inr 1] := by
  funext q
  rw [fingerMirrorSolidTorus_def, leftFingerMove_betaRight,
    fingerMoveBetaNext_symm_mirrorSolidTorusFingerPath]
  rcases q with ⟨⟩ | k
  all_goals try fin_cases k
  all_goals simp [mirrorSolidTorusFingerPath]

/-- The boundary intervals of `fingerMirrorSolidTorus` lie beside the region of the basepoint,
except the interval `1`, beside the rest `Sum.inl 1` of the old region `1`, and the interval `2`,
beside the cut-off piece `Sum.inr 0`. -/
theorem fingerMirrorSolidTorus_borderRegion :
    fingerMirrorSolidTorus.borderRegion = ![.inl 0, .inl 1, .inr 0, .inl 0, .inl 0] := by
  rw [fingerMirrorSolidTorus_def, leftFingerMove_borderRegion]
  funext i
  fin_cases i <;>
    simp [fingerMoveBorderRegion_apply, mirrorSolidTorusFingerPath, mirrorSolidTorus_borderRegion]

/-- **The corners of the regions of `fingerMirrorSolidTorus`**: the region of the basepoint has
the six corners of the old region `0` and two more at each new point, the two pieces of the old
region `1` have four corners each, and the tip is a bigon. -/
theorem cornerCount_fingerMirrorSolidTorus :
    fingerMirrorSolidTorus.cornerCount = Sum.elim ![10, 4] ![4, 2] := by
  funext r
  rw [cornerCount_eq_card, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.univ_unit, Finset.sum_singleton, Fin.sum_univ_two,
    Fin.sum_univ_four, cornerRegion_eq, borderCornerRegion_zero,
    borderCornerRegion_one, fingerMirrorSolidTorus_alphaNext_symm, fingerMirrorSolidTorus_alphaLeft,
    fingerMirrorSolidTorus_alphaRight, fingerMirrorSolidTorus_borderRegion]
  revert r
  decide

/-- **The periodic domains of `fingerMirrorSolidTorus`** are the transports of the multiples of
the region `1` of `mirrorSolidTorus`: a periodic domain has multiplicity zero at the basepoint, the
same multiplicity on the two pieces of the old region `1`, and the opposite one on the tip. -/
theorem mem_periodicDomains_fingerMirrorSolidTorus_iff {P : Fin 2 ⊕ Fin 2 → ℤ} :
    P ∈ fingerMirrorSolidTorus.periodicDomains ↔
      P (.inl 0) = 0 ∧ P (.inr 0) = P (.inl 1) ∧ P (.inr 1) = -P (.inl 1) := by
  rw [fingerMirrorSolidTorus_def, mem_periodicDomains_leftFingerMove_iff,
    mem_periodicDomains_mirrorSolidTorus_iff, funext_iff, Sum.forall, Fin.forall_fin_two]
  simp [mirrorSolidTorusFingerPath, mirrorSolidTorus_alphaLeft, mirrorSolidTorus_alphaRight]
  omega

/-- **The mirror solid torus becomes admissible after the finger move**: a periodic domain has
opposite multiplicities on the rest of the old region `1` and on the tip, so a nonnegative one
vanishes. -/
theorem admissible_fingerMirrorSolidTorus : fingerMirrorSolidTorus.Admissible := by
  refine (admissible_iff _).2 fun P hP hP0 ↦ ?_
  obtain ⟨h0, h1, h2⟩ := mem_periodicDomains_fingerMirrorSolidTorus_iff.1 hP
  have h3 : 0 ≤ P (.inl 1) := hP0 _
  have h4 : 0 ≤ P (.inr 1) := hP0 _
  refine funext (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨h0, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
    simp only [Pi.zero_apply] <;> omega

/-- The generator of `fingerMirrorSolidTorus` at the new point `Sum.inr k`. -/
def fingerMirrorSolidTorusGenerator (k : Fin 2) : fingerMirrorSolidTorus.Generator where
  point _ := .inr k
  beta_point _ := Subsingleton.elim _ _
  alpha_comp_point_injective := Function.injective_of_subsingleton _
  exists_alpha_point_eq_inr c := c.elim

/-- The generator `k` of `fingerMirrorSolidTorus` is the new point `Sum.inr k`. -/
@[simp]
theorem fingerMirrorSolidTorusGenerator_point (k : Fin 2) (j : Fin 1) :
    (fingerMirrorSolidTorusGenerator k).point j = .inr k :=
  (rfl)

/-- The generators at the new points occupy the arc `1`. -/
@[simp]
theorem occupied_fingerMirrorSolidTorusGenerator (k : Fin 2) :
    fingerMirrorSolidTorus.occupied (fingerMirrorSolidTorusGenerator k) = {1} := by
  ext a
  simp [eq_comm]

/-- **The domains between the generators at the new points.** A domain of `fingerMirrorSolidTorus`
connects the generator `a` to the generator `b` exactly when it has the same multiplicity on the
two pieces of the old region `1` and the boundary conditions at the two new points hold. -/
theorem isDomainBetween_fingerMirrorSolidTorusGenerator_iff {a b : Fin 2}
    {D : Fin 2 ⊕ Fin 2 → ℤ} :
    fingerMirrorSolidTorus.IsDomainBetween (fingerMirrorSolidTorusGenerator a)
        (fingerMirrorSolidTorusGenerator b) D ↔
      D (.inr 0) = D (.inl 1) ∧
        D (.inr 0) - 2 * D (.inl 0) + D (.inr 1) =
          (if b = 0 then 1 else 0) - (if a = 0 then 1 else 0) ∧
        2 * D (.inl 0) - D (.inr 1) - D (.inl 1) =
          (if b = 1 then 1 else 0) - (if a = 1 then 1 else 0) := by
  simp only [isDomainBetween_iff, funext_iff, Sum.forall, Fin.forall_fin_two,
    alphaArcBoundary_apply, betaArcBoundary_apply, alphaBoundary_apply, betaBoundary_apply,
    Pi.sub_apply, BorderedHeegaardIntersectionSystem.generatorChain_apply,
    fingerMirrorSolidTorus_alphaNext_symm, fingerMirrorSolidTorus_alphaLeft,
    fingerMirrorSolidTorus_alphaRight, fingerMirrorSolidTorus_betaNext_symm,
    fingerMirrorSolidTorus_betaLeft, fingerMirrorSolidTorus_betaRight,
    fingerMirrorSolidTorusGenerator_point, Sum.elim_inl, Sum.elim_inr]
  fin_cases a <;> fin_cases b <;> simp <;> omega

/-- The point measure at the generator `0` of `fingerMirrorSolidTorus`: the corners at `Sum.inr 0`
are the cut-off piece, twice the region of the basepoint and the tip. -/
theorem generatorPointMeasure_fingerMirrorSolidTorusGenerator_zero (D : Fin 2 ⊕ Fin 2 → ℤ) :
    fingerMirrorSolidTorus.generatorPointMeasure (fingerMirrorSolidTorusGenerator 0) D =
      ((D (.inr 0) : ℚ) + 2 * D (.inl 0) + D (.inr 1)) / 4 := by
  simp [fingerMirrorSolidTorus_alphaNext_symm, fingerMirrorSolidTorus_alphaLeft,
    fingerMirrorSolidTorus_alphaRight]
  ring

/-- The point measure at the generator `1` of `fingerMirrorSolidTorus`: the corners at `Sum.inr 1`
are the rest of the old region `1`, twice the region of the basepoint and the tip. -/
theorem generatorPointMeasure_fingerMirrorSolidTorusGenerator_one (D : Fin 2 ⊕ Fin 2 → ℤ) :
    fingerMirrorSolidTorus.generatorPointMeasure (fingerMirrorSolidTorusGenerator 1) D =
      ((D (.inl 1) : ℚ) + 2 * D (.inl 0) + D (.inr 1)) / 4 := by
  simp [fingerMirrorSolidTorus_alphaNext_symm, fingerMirrorSolidTorus_alphaLeft,
    fingerMirrorSolidTorus_alphaRight]
  ring

/-! ### The glued diagram -/

/-- The moved mirror solid torus has the arcs of `mirrorSolidTorus`, so its boundary is opposite to
that of `solidTorus`. -/
theorem isOppositeBoundary_fingerMirrorSolidTorus_solidTorus :
    IsOppositeBoundary fingerMirrorSolidTorus solidTorus :=
  isOppositeBoundary_iff.2 fun c ↦ by
    rw [fingerMirrorSolidTorus_def, leftFingerMove_arcEnd]
    exact isOppositeBoundary_iff.1 isOppositeBoundary_mirrorSolidTorus_solidTorus c

/-- Every region of `fingerMirrorSolidTorus` lies beside a segment starting at an intersection
point. -/
theorem isPointCovered_fingerMirrorSolidTorus : fingerMirrorSolidTorus.IsPointCovered := by
  refine isPointCovered_iff.2 fun r ↦ ?_
  rw [fingerMirrorSolidTorus_alphaLeft, fingerMirrorSolidTorus_alphaRight,
    fingerMirrorSolidTorus_betaLeft, fingerMirrorSolidTorus_betaRight]
  revert r
  decide

/-- **The admissible closed diagram of genus two of `S¹ × S²`**: the mirror solid torus after the
finger move, `TauCeti.BorderedHeegaardRegionSystem.fingerMirrorSolidTorus`, glued to
`TauCeti.BorderedHeegaardRegionSystem.solidTorus`. Its `β`-circles are the meridians of the two
solid tori; the first meets the `α`-circle `0` once and the `α`-circle `1` in the two new points,
the second meets only the `α`-circle `0`. -/
def glueFingerMirrorSolidTorus :
    HeegaardRegionSystem (1 + 1) ((Unit ⊕ Fin 2) ⊕ Unit)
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

/-- **The glued diagram is weakly admissible**: it is glued from an admissible and a provincially
admissible diagram. -/
theorem weaklyAdmissible_glueFingerMirrorSolidTorus :
    glueFingerMirrorSolidTorus.WeaklyAdmissible :=
  weaklyAdmissible_glue_of_admissible_of_provinciallyAdmissible admissible_fingerMirrorSolidTorus
    provinciallyAdmissible_solidTorus

/-- The basepoint of the glued diagram lies in the region of the basepoint of
`fingerMirrorSolidTorus`. -/
@[simp]
theorem glueFingerMirrorSolidTorus_basepoint (z : Unit) :
    glueFingerMirrorSolidTorus.basepoint z = glueRegionLeft _ _ (.inl 0) := by
  rw [glueFingerMirrorSolidTorus_def, glue_basepoint, fingerMirrorSolidTorus_borderRegion]
  rfl

/-- The region `0` of `solidTorus`, beside the intervals `0`, `1` and `4` of its boundary, is
joined to the region of the basepoint of `fingerMirrorSolidTorus`. -/
theorem glueRegionRight_fingerMirrorSolidTorus_solidTorus_zero :
    glueRegionRight fingerMirrorSolidTorus solidTorus 0 = glueRegionLeft _ _ (.inl 0) := by
  simpa [fingerMirrorSolidTorus_borderRegion, solidTorus_borderRegion] using
    (glueRegionLeft_borderRegion fingerMirrorSolidTorus solidTorus 0).symm

/-- The region `1` of `solidTorus`, beside the intervals `2` and `3` of its boundary, is joined to
the rest `Sum.inl 1` of the old region `1` of the mirror solid torus, beside the interval `1`. -/
theorem glueRegionRight_fingerMirrorSolidTorus_solidTorus_one :
    glueRegionRight fingerMirrorSolidTorus solidTorus 1 = glueRegionLeft _ _ (.inl 1) := by
  simpa [fingerMirrorSolidTorus_borderRegion, solidTorus_borderRegion] using
    (glueRegionLeft_borderRegion fingerMirrorSolidTorus solidTorus 1).symm

/-- A function on the glued regions is determined by its values on the regions of
`fingerMirrorSolidTorus`, to which both regions of `solidTorus` are joined. -/
private theorem eq_of_forall_apply_glueRegionLeft_eq {γ : Type*}
    {f f' : GlueRegion fingerMirrorSolidTorus solidTorus → γ}
    (h : ∀ r, f (glueRegionLeft _ _ r) = f' (glueRegionLeft _ _ r)) : f = f' :=
  funext_glueRegion _ _ h <| Fin.forall_fin_two.2
    ⟨by rw [glueRegionRight_fingerMirrorSolidTorus_solidTorus_zero, h],
      by rw [glueRegionRight_fingerMirrorSolidTorus_solidTorus_one, h]⟩

/-! ### Generators -/

/-- The generators of the glued diagram are the pairs of a generator of `fingerMirrorSolidTorus`
and one of `solidTorus` with complementary occupancies
(`TauCeti.BorderedHeegaardIntersectionSystem.glueGeneratorEquiv`). -/
def glueFingerMirrorSolidTorusGeneratorEquiv :
    glueFingerMirrorSolidTorus.Generator ≃
      {x : fingerMirrorSolidTorus.Generator × solidTorus.Generator //
        fingerMirrorSolidTorus.occupied x.1 = (solidTorus.occupied x.2)ᶜ} :=
  BorderedHeegaardIntersectionSystem.glueGeneratorEquiv (Equiv.emptySum _ _)

/-- The generator of `fingerMirrorSolidTorus` at a new point and that of `solidTorus` have
complementary occupancies `{1}` and `{0}`. -/
private theorem occupied_fingerMirrorSolidTorusGenerator_eq_compl (k : Fin 2)
    (x : solidTorus.Generator) :
    fingerMirrorSolidTorus.occupied (fingerMirrorSolidTorusGenerator k) =
      (solidTorus.occupied x)ᶜ := by
  rw [occupied_fingerMirrorSolidTorusGenerator, occupied_solidTorus]
  decide

/-- The generator of `fingerMirrorSolidTorus` at the new point `Sum.inr k` and that of
`solidTorus`, as a pair with complementary occupancies. -/
private def fingerMirrorSolidTorusGeneratorPair (k : Fin 2) :
    {x : fingerMirrorSolidTorus.Generator × solidTorus.Generator //
      fingerMirrorSolidTorus.occupied x.1 = (solidTorus.occupied x.2)ᶜ} :=
  ⟨(fingerMirrorSolidTorusGenerator k, default),
    occupied_fingerMirrorSolidTorusGenerator_eq_compl k default⟩

/-- The generator `k` of the glued diagram: the pair of the generator of `fingerMirrorSolidTorus`
at the new point `Sum.inr k` and the generator of `solidTorus`. -/
def glueFingerMirrorSolidTorusGenerator (k : Fin 2) : glueFingerMirrorSolidTorus.Generator :=
  glueFingerMirrorSolidTorusGeneratorEquiv.symm (fingerMirrorSolidTorusGeneratorPair k)

/-- The generator `k` of the glued diagram is the pair of the generator of `fingerMirrorSolidTorus`
at the new point `Sum.inr k` and the generator of `solidTorus`. -/
@[simp]
theorem coe_glueFingerMirrorSolidTorusGeneratorEquiv_glueFingerMirrorSolidTorusGenerator
    (k : Fin 2) :
    (glueFingerMirrorSolidTorusGeneratorEquiv (glueFingerMirrorSolidTorusGenerator k) :
      fingerMirrorSolidTorus.Generator × solidTorus.Generator) =
      (fingerMirrorSolidTorusGenerator k, default) := by
  rw [glueFingerMirrorSolidTorusGenerator, Equiv.apply_symm_apply]
  rfl

/-- The generator of `fingerMirrorSolidTorus` cut out of the generator `k` of the glued diagram is
the one at the new point `Sum.inr k`. -/
private theorem glueLeft_glueFingerMirrorSolidTorusGenerator (k : Fin 2) :
    BorderedHeegaardIntersectionSystem.glueLeft (Equiv.emptySum _ _)
      (glueFingerMirrorSolidTorusGenerator k) = fingerMirrorSolidTorusGenerator k :=
  (congrArg Prod.fst (BorderedHeegaardIntersectionSystem.coe_glueGeneratorEquiv
    (H₁ := fingerMirrorSolidTorus.toBorderedHeegaardIntersectionSystem)
    (H₂ := solidTorus.toBorderedHeegaardIntersectionSystem) _
    (glueFingerMirrorSolidTorusGenerator k))).symm.trans <| congrArg Prod.fst
      (coe_glueFingerMirrorSolidTorusGeneratorEquiv_glueFingerMirrorSolidTorusGenerator k)

/-- **Every generator of the glued diagram is one of the two**: the generator of `solidTorus`
occupies the arc `0`, so the point of the first piece lies on the arc `1`. -/
theorem exists_eq_glueFingerMirrorSolidTorusGenerator (x : glueFingerMirrorSolidTorus.Generator) :
    ∃ k, x = glueFingerMirrorSolidTorusGenerator k := by
  set E := glueFingerMirrorSolidTorusGeneratorEquiv
  have hx := (E x).property
  obtain ⟨k, hk⟩ : ∃ k, (E x).val.fst = fingerMirrorSolidTorusGenerator k := by
    rcases h : (E x).val.fst.point 0 with u | k
    · have h0 : 0 ∈ fingerMirrorSolidTorus.occupied (E x).val.fst :=
        BorderedHeegaardIntersectionSystem.mem_occupied.2 ⟨0, by simp [h]⟩
      rw [hx, occupied_solidTorus] at h0
      exact absurd h0 (by decide)
    · exact ⟨k, BorderedHeegaardIntersectionSystem.Generator.ext
        (funext fun j ↦ by rw [Subsingleton.elim j 0, h, fingerMirrorSolidTorusGenerator_point])⟩
  refine ⟨k, E.injective ?_⟩
  rw [glueFingerMirrorSolidTorusGenerator, E.apply_symm_apply]
  exact Subtype.ext (Prod.ext hk (Subsingleton.elim _ _))

/-- The two generators of the glued diagram are distinct: they cut out different generators of
`fingerMirrorSolidTorus`. -/
theorem glueFingerMirrorSolidTorusGenerator_injective :
    Function.Injective glueFingerMirrorSolidTorusGenerator := fun a b h ↦ by
  simpa using congrArg (fun x ↦ (glueFingerMirrorSolidTorusGeneratorEquiv x).val.fst.point 0) h

/-- **The glued diagram has two generators**, as `\widehat{HF}(S¹ × S²)` has rank two. -/
theorem card_generator_glueFingerMirrorSolidTorus :
    Fintype.card glueFingerMirrorSolidTorus.Generator = 2 :=
  (Fintype.card_of_bijective ⟨glueFingerMirrorSolidTorusGenerator_injective,
    fun x ↦ (exists_eq_glueFingerMirrorSolidTorusGenerator x).imp fun _ h ↦ h.symm⟩).symm.trans
    (Fintype.card_fin 2)

/-! ### The counted domains -/

/-- **The domains between the two generators of the glued diagram**: every domain restricts to one
from the generator of `solidTorus` to itself, so the conditions are those of
`TauCeti.BorderedHeegaardRegionSystem.isDomainBetween_fingerMirrorSolidTorusGenerator_iff` on the
regions of `fingerMirrorSolidTorus`. -/
private theorem isDomainBetween_glueFingerMirrorSolidTorusGenerator_iff {a b : Fin 2}
    {D : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ} :
    glueFingerMirrorSolidTorus.IsDomainBetween (glueFingerMirrorSolidTorusGenerator a)
        (glueFingerMirrorSolidTorusGenerator b) D ↔
      D (glueRegionLeft _ _ (.inr 0)) = D (glueRegionLeft _ _ (.inl 1)) ∧
        D (glueRegionLeft _ _ (.inr 0)) - 2 * D (glueRegionLeft _ _ (.inl 0)) +
            D (glueRegionLeft _ _ (.inr 1)) =
          (if b = 0 then 1 else 0) - (if a = 0 then 1 else 0) ∧
        2 * D (glueRegionLeft _ _ (.inl 0)) - D (glueRegionLeft _ _ (.inr 1)) -
            D (glueRegionLeft _ _ (.inl 1)) =
          (if b = 1 then 1 else 0) - (if a = 1 then 1 else 0) := by
  refine isDomainBetween_glue_iff.trans ?_
  rw [and_iff_left (isDomainBetween_solidTorus _ _ _), glueLeft_glueFingerMirrorSolidTorusGenerator,
    glueLeft_glueFingerMirrorSolidTorusGenerator,
    isDomainBetween_fingerMirrorSolidTorusGenerator_iff]
  simp only [Function.comp_apply]

/-- **The tip of the finger** as a domain of the glued diagram: multiplicity one on the tip and
zero elsewhere. -/
def glueFingerMirrorSolidTorusTip : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ :=
  GlueRegion.lift _ _ (Pi.single (.inr 1) 1) 0 (by
    rw [fingerMirrorSolidTorus_borderRegion, solidTorus_borderRegion]
    decide)

/-- On the regions of `fingerMirrorSolidTorus`, the tip is the indicator of the tip region. -/
@[simp]
theorem glueFingerMirrorSolidTorusTip_glueRegionLeft (r : Fin 2 ⊕ Fin 2) :
    glueFingerMirrorSolidTorusTip (glueRegionLeft _ _ r) =
      (Pi.single (.inr 1) 1 : Fin 2 ⊕ Fin 2 → ℤ) r :=
  GlueRegion.lift_glueRegionLeft r

/-- The tip vanishes on the regions of `solidTorus`. -/
@[simp]
theorem glueFingerMirrorSolidTorusTip_glueRegionRight (r : Fin 2) :
    glueFingerMirrorSolidTorusTip (glueRegionRight _ _ r) = 0 :=
  GlueRegion.lift_glueRegionRight r

/-- **The outer bigon**, outside the finger, as a domain of the glued diagram: multiplicity one on
the two pieces of the old region `1` of the mirror solid torus and on the region `1` of
`solidTorus`, which are joined across the boundary, and zero elsewhere. -/
def glueFingerMirrorSolidTorusOuterBigon : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ :=
  GlueRegion.lift _ _ (Pi.single (.inl 1) 1 + Pi.single (.inr 0) 1) (Pi.single 1 1) (by
    rw [fingerMirrorSolidTorus_borderRegion, solidTorus_borderRegion]
    decide)

/-- On the regions of `fingerMirrorSolidTorus`, the outer bigon is the indicator of the two pieces
of the old region `1`. -/
@[simp]
theorem glueFingerMirrorSolidTorusOuterBigon_glueRegionLeft (r : Fin 2 ⊕ Fin 2) :
    glueFingerMirrorSolidTorusOuterBigon (glueRegionLeft _ _ r) =
      (Pi.single (.inl 1) 1 + Pi.single (.inr 0) 1 : Fin 2 ⊕ Fin 2 → ℤ) r :=
  GlueRegion.lift_glueRegionLeft r

/-- On the regions of `solidTorus`, the outer bigon is the indicator of the region `1`. -/
@[simp]
theorem glueFingerMirrorSolidTorusOuterBigon_glueRegionRight (r : Fin 2) :
    glueFingerMirrorSolidTorusOuterBigon (glueRegionRight _ _ r) = (Pi.single 1 1 : Fin 2 → ℤ) r :=
  GlueRegion.lift_glueRegionRight r

/-- The two counted domains are distinct: only the tip meets the tip region. -/
theorem glueFingerMirrorSolidTorusTip_ne_glueFingerMirrorSolidTorusOuterBigon :
    glueFingerMirrorSolidTorusTip ≠ glueFingerMirrorSolidTorusOuterBigon := fun h ↦ by
  simpa using congrFun h (glueRegionLeft _ _ (.inr 1))

/-- The tip connects the generator `1` to the generator `0`. -/
theorem isDomainBetween_glueFingerMirrorSolidTorusTip :
    glueFingerMirrorSolidTorus.IsDomainBetween (glueFingerMirrorSolidTorusGenerator 1)
      (glueFingerMirrorSolidTorusGenerator 0) glueFingerMirrorSolidTorusTip := by
  rw [isDomainBetween_glueFingerMirrorSolidTorusGenerator_iff]
  simp

/-- The outer bigon connects the generator `1` to the generator `0`. -/
theorem isDomainBetween_glueFingerMirrorSolidTorusOuterBigon :
    glueFingerMirrorSolidTorus.IsDomainBetween (glueFingerMirrorSolidTorusGenerator 1)
      (glueFingerMirrorSolidTorusGenerator 0) glueFingerMirrorSolidTorusOuterBigon := by
  rw [isDomainBetween_glueFingerMirrorSolidTorusGenerator_iff]
  simp

/-- **The tip has Maslov index one**, for the Euler characteristics of the glued regions when every
region of both pieces is a disc: `1/2 + 1/4 + 1/4`. -/
theorem maslovIndex_glueFingerMirrorSolidTorusTip :
    glueFingerMirrorSolidTorus.maslovIndex
        (glueEulerChar fingerMirrorSolidTorus solidTorus (fun _ ↦ 1) fun _ ↦ 1)
        (glueFingerMirrorSolidTorusGenerator 1) (glueFingerMirrorSolidTorusGenerator 0)
        glueFingerMirrorSolidTorusTip =
      1 := by
  refine (glue_maslovIndex (H₁ := fingerMirrorSolidTorus) (H₂ := solidTorus) _ _ _ _ _).trans ?_
  have h₁ : glueFingerMirrorSolidTorusTip ∘ glueRegionLeft _ _ = Pi.single (.inr 1) 1 :=
    funext glueFingerMirrorSolidTorusTip_glueRegionLeft
  have h₂ : glueFingerMirrorSolidTorusTip ∘ glueRegionRight _ _ = 0 :=
    funext glueFingerMirrorSolidTorusTip_glueRegionRight
  simp only [glueLeft_glueFingerMirrorSolidTorusGenerator, h₁, h₂, map_zero, eulerMeasure_single,
    cornerCount_fingerMirrorSolidTorus, generatorPointMeasure_fingerMirrorSolidTorusGenerator_zero,
    generatorPointMeasure_fingerMirrorSolidTorusGenerator_one]
  norm_num

/-- **The outer bigon has Maslov index one**, for the Euler characteristics of the glued regions
when every region of both pieces is a disc: `1/4 + 1/4` from the mirror solid torus, where both
pieces of the old region `1` have Euler measure zero, and `-1/2 + 1/2 + 1/2` from the region `1`
of `solidTorus`. -/
theorem maslovIndex_glueFingerMirrorSolidTorusOuterBigon :
    glueFingerMirrorSolidTorus.maslovIndex
        (glueEulerChar fingerMirrorSolidTorus solidTorus (fun _ ↦ 1) fun _ ↦ 1)
        (glueFingerMirrorSolidTorusGenerator 1) (glueFingerMirrorSolidTorusGenerator 0)
        glueFingerMirrorSolidTorusOuterBigon =
      1 := by
  refine (glue_maslovIndex (H₁ := fingerMirrorSolidTorus) (H₂ := solidTorus) _ _ _ _ _).trans ?_
  have h₁ : glueFingerMirrorSolidTorusOuterBigon ∘ glueRegionLeft _ _ =
      Pi.single (.inl 1) 1 + Pi.single (.inr 0) 1 :=
    funext glueFingerMirrorSolidTorusOuterBigon_glueRegionLeft
  have h₂ : glueFingerMirrorSolidTorusOuterBigon ∘ glueRegionRight _ _ = Pi.single 1 1 :=
    funext glueFingerMirrorSolidTorusOuterBigon_glueRegionRight
  simp only [glueLeft_glueFingerMirrorSolidTorusGenerator, h₁, h₂,
    generatorPointMeasure_fingerMirrorSolidTorusGenerator_zero,
    generatorPointMeasure_fingerMirrorSolidTorusGenerator_one, eulerMeasure_solidTorus_single_one,
    generatorPointMeasure_solidTorus_single_one]
  norm_num [eulerMeasure_single, cornerCount_fingerMirrorSolidTorus]

/-- **The nonnegative domains of the glued diagram avoiding the basepoint**: from a generator to
itself only zero, from the generator `0` to the generator `1` none, and from the generator `1` to
the generator `0` the tip and the outer bigon. A domain is a pair of domains of the two pieces; the
basepoint and the boundary conditions at the new points leave one free multiplicity, that of the
rest of the old region `1`, which nonnegativity confines to `0` or `1`. -/
theorem eq_zero_or_eq_glueFingerMirrorSolidTorusTip_or_eq_glueFingerMirrorSolidTorusOuterBigon
    {a b : Fin 2} {D : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ}
    (hD : glueFingerMirrorSolidTorus.IsDomainBetween (glueFingerMirrorSolidTorusGenerator a)
      (glueFingerMirrorSolidTorusGenerator b) D)
    (hz : D (glueFingerMirrorSolidTorus.basepoint ()) = 0) (hnn : 0 ≤ D) :
    a = b ∧ D = 0 ∨ a = 1 ∧ b = 0 ∧
      (D = glueFingerMirrorSolidTorusTip ∨ D = glueFingerMirrorSolidTorusOuterBigon) := by
  obtain ⟨h₁, h₂, h₃⟩ := isDomainBetween_glueFingerMirrorSolidTorusGenerator_iff.1 hD
  have hA : D (glueRegionLeft _ _ (.inl 0)) = 0 := by
    rwa [glueFingerMirrorSolidTorus_basepoint] at hz
  have hB : 0 ≤ D (glueRegionLeft _ _ (.inl 1)) := hnn _
  have hT : 0 ≤ D (glueRegionLeft _ _ (.inr 1)) := hnn _
  -- `D` is determined by its multiplicities on the rest of the old region `1` and on the tip.
  have key (f : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ)
      (hf₀ : f (glueRegionLeft _ _ (.inl 0)) = 0)
      (hf₁ : f (glueRegionLeft _ _ (.inr 0)) = f (glueRegionLeft _ _ (.inl 1)))
      (h₄ : D (glueRegionLeft _ _ (.inl 1)) = f (glueRegionLeft _ _ (.inl 1)))
      (h₅ : D (glueRegionLeft _ _ (.inr 1)) = f (glueRegionLeft _ _ (.inr 1))) : D = f :=
    eq_of_forall_apply_glueRegionLeft_eq (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨by rw [hA, hf₀], h₄⟩,
      Fin.forall_fin_two.2 ⟨by rw [h₁, hf₁, h₄], h₅⟩⟩)
  obtain rfl | hab := eq_or_ne a b
  · have : 2 * D (glueRegionLeft _ _ (.inl 0)) - D (glueRegionLeft _ _ (.inr 1)) -
        D (glueRegionLeft _ _ (.inl 1)) = 0 := by simpa using h₃
    exact .inl ⟨rfl, key 0 rfl rfl (by simp only [Pi.zero_apply]; omega)
      (by simp only [Pi.zero_apply]; omega)⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
  · have : 2 * D (glueRegionLeft _ _ (.inl 0)) - D (glueRegionLeft _ _ (.inr 1)) -
        D (glueRegionLeft _ _ (.inl 1)) = 1 := by simpa using h₃
    omega
  · have : 2 * D (glueRegionLeft _ _ (.inl 0)) - D (glueRegionLeft _ _ (.inr 1)) -
        D (glueRegionLeft _ _ (.inl 1)) = -1 := by simpa using h₃
    refine .inr ⟨rfl, rfl, ?_⟩
    rcases (by omega : D (glueRegionLeft _ _ (.inl 1)) = 0 ∨ D (glueRegionLeft _ _ (.inl 1)) = 1)
      with h | h
    · exact .inl (key _ (by simp) (by simp) (by simp [h]) (by simp; omega))
    · exact .inr (key _ (by simp) (by simp) (by simp [h]) (by simp; omega))

/-- **The two counted domains from the generator `1` to the generator `0`** are the tip and the
outer bigon. -/
theorem hatDomains_glueFingerMirrorSolidTorus_one_zero :
    glueFingerMirrorSolidTorus.hatDomains
        (glueEulerChar fingerMirrorSolidTorus solidTorus (fun _ ↦ 1) fun _ ↦ 1)
        (glueFingerMirrorSolidTorusGenerator 1) (glueFingerMirrorSolidTorusGenerator 0) =
      {glueFingerMirrorSolidTorusTip, glueFingerMirrorSolidTorusOuterBigon} := by
  ext D
  rw [HeegaardRegionSystem.mem_hatDomains_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hD, hz, hnn, _⟩ ↦ ?_, ?_⟩
  · rcases eq_zero_or_eq_glueFingerMirrorSolidTorusTip_or_eq_glueFingerMirrorSolidTorusOuterBigon hD
      (hz ()) hnn with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd h (by decide)
    · exact h
  · rintro (rfl | rfl)
    · refine ⟨isDomainBetween_glueFingerMirrorSolidTorusTip, fun _ ↦ ?_, ?_,
        maslovIndex_glueFingerMirrorSolidTorusTip⟩
      · simp
      · refine (le_iff_comp_glueRegionLeft_le_and_comp_glueRegionRight_le _ _).2
          ⟨fun r ↦ ?_, fun r ↦ ?_⟩
        · rcases r with r | r <;> fin_cases r <;> simp
        · simp
    · refine ⟨isDomainBetween_glueFingerMirrorSolidTorusOuterBigon, fun _ ↦ ?_, ?_,
        maslovIndex_glueFingerMirrorSolidTorusOuterBigon⟩
      · simp
      · refine (le_iff_comp_glueRegionLeft_le_and_comp_glueRegionRight_le _ _).2
          ⟨fun r ↦ ?_, fun r ↦ ?_⟩
        · rcases r with r | r <;> fin_cases r <;> simp
        · fin_cases r <;> simp

/-- **No domain is counted from the generator `0` to the generator `1`**, for any Euler
characteristics: no nonnegative domain avoiding the basepoint connects them. -/
theorem hatDomains_glueFingerMirrorSolidTorus_zero_one
    (χ : GlueRegion fingerMirrorSolidTorus solidTorus → ℤ) :
    glueFingerMirrorSolidTorus.hatDomains χ (glueFingerMirrorSolidTorusGenerator 0)
      (glueFingerMirrorSolidTorusGenerator 1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD ↦ ?_
  obtain ⟨hD, hz, hnn, -⟩ := HeegaardRegionSystem.mem_hatDomains_iff.1 hD
  rcases eq_zero_or_eq_glueFingerMirrorSolidTorusTip_or_eq_glueFingerMirrorSolidTorusOuterBigon hD
    (hz ()) hnn with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-! ### The hat homology -/

/-- **The hat differential of the glued diagram vanishes**: the two domains counted from the
generator `1` to the generator `0` cancel modulo two, none is counted from the generator `0` to the
generator `1`, and the diagram is weakly admissible, so none from a generator to itself. -/
@[simp]
theorem hatDifferential_glueFingerMirrorSolidTorus :
    glueFingerMirrorSolidTorus.hatDifferential
      (glueEulerChar fingerMirrorSolidTorus solidTorus (fun _ ↦ 1) fun _ ↦ 1) = 0 := by
  refine HeegaardRegionSystem.hatDifferential_eq_zero_iff.2 fun x y ↦ ?_
  obtain ⟨a, rfl⟩ := exists_eq_glueFingerMirrorSolidTorusGenerator x
  obtain ⟨b, rfl⟩ := exists_eq_glueFingerMirrorSolidTorusGenerator y
  obtain rfl | hab := eq_or_ne a b
  · exact weaklyAdmissible_glueFingerMirrorSolidTorus.hatCoefficient_self _ _
  rw [HeegaardRegionSystem.hatCoefficient_def]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
  · simp [hatDomains_glueFingerMirrorSolidTorus_zero_one]
  · rw [hatDomains_glueFingerMirrorSolidTorus_one_zero,
      Set.ncard_pair glueFingerMirrorSolidTorusTip_ne_glueFingerMirrorSolidTorusOuterBigon,
      ZMod.natCast_self]

/-- The hat differential of the glued diagram squares to zero, since it vanishes. -/
theorem hatDifferential_glueFingerMirrorSolidTorus_comp_self_eq_zero :
    glueFingerMirrorSolidTorus.hatDifferential
        (glueEulerChar fingerMirrorSolidTorus solidTorus (fun _ ↦ 1) fun _ ↦ 1) ∘ₗ
      glueFingerMirrorSolidTorus.hatDifferential
        (glueEulerChar fingerMirrorSolidTorus solidTorus (fun _ ↦ 1) fun _ ↦ 1) = 0 := by
  rw [hatDifferential_glueFingerMirrorSolidTorus, LinearMap.zero_comp]

/-- **The hat homology of the admissible glued diagram of `S¹ × S²` has rank two**, the rank of
`\widehat{HF}(S¹ × S²)`: the hat differential vanishes on the two generators. Before the finger
move the glued diagram had no generator
(`TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueMirrorSolidTorus`). -/
theorem finrank_hatHomology_glueFingerMirrorSolidTorus :
    Module.finrank (ZMod 2)
      (glueFingerMirrorSolidTorus.hatHomology
        (glueEulerChar fingerMirrorSolidTorus solidTorus (fun _ ↦ 1) fun _ ↦ 1)
        hatDifferential_glueFingerMirrorSolidTorus_comp_self_eq_zero) = 2 := by
  rw [HeegaardRegionSystem.finrank_hatHomology_of_hatDifferential_eq_zero
      hatDifferential_glueFingerMirrorSolidTorus, card_generator_glueFingerMirrorSolidTorus]

end BorderedHeegaardRegionSystem

end TauCeti
