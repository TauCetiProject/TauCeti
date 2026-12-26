/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Components
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Path

/-!
# PD-codes of tangle diagrams with boundary ports

A diagram of a tangle on a compact oriented surface `F` is a generic immersion of finitely many
arcs and circles in `F`, with over/under data at its double points, whose arcs end on the boundary
of `F`. Its combinatorial content is a *PD-code with boundary ports*
(`TauCeti.TanglePDCode n k`): `n` crossings, each with four half-edges in counterclockwise order
as in `TauCeti.PDCode`, and `k` *ports*, the endpoints of the arcs on `∂F`. The arcs of the diagram
pair off the half-edges and ports (`TauCeti.TanglePDCode.edgePair`), so that an arc may run from
crossing to crossing, from a crossing to the boundary, or straight from port to port. The ports on
each boundary circle of `F` are listed in the cyclic order given by the boundary orientation
(`TauCeti.TanglePDCode.portRotation`). As for closed codes, the over-strand at each crossing and
the number of crossing-free circles are recorded separately.

Without ports these are exactly the closed PD-codes: `TauCeti.PDCode.tanglePDCodeEquiv`
identifies `TauCeti.PDCode n` with `TauCeti.TanglePDCode n 0`. Like a closed code, a tangle code
is not required to be planar, so it can record a diagram on a surface of any genus.

## Strands and their ends

Following an arc to its far end and then passing straight through the crossing there is the strand
traversal `TauCeti.TanglePDCode.componentPerm`, the product of the opposite-slot involution
`TauCeti.TanglePDCode.crossingTurn` and the arc matching. The involution fixes exactly the ports,
where a strand has nowhere further to go, so the traversal bounces back at a port, and the cycle of
a port runs along the whole strand from that port to the port at its other end and back again.
Each such strand meets exactly two ports
(`TauCeti.TanglePDCode.sameCycle_inr_inr_iff`, from
`TauCeti.IsPerfectMatching.eq_or_eq_pow_minimalPeriod_div_two_of_sameCycle`), and joining the two
ends of each strand is a perfect matching of the ports, `TauCeti.TanglePDCode.portPartner`: the
connectivity of the tangle. In particular the arc components of the tangle are half as many as the
ports (`TauCeti.TanglePDCode.two_mul_card_range_mk_inr`). This is the combinatorial count behind
the Euler characteristic `χ(T) = |E| / 2` of a tangle `T` with endpoint set `E`, whose circle
components contribute `0`.

## Main definitions

* `TauCeti.TanglePDCode n k`: a PD-code with `n` crossings and `k` boundary ports.
* `TauCeti.TanglePDCode.crossingTurn`, `TauCeti.TanglePDCode.componentPerm`: passing through a
  crossing, and the strand traversal.
* `TauCeti.TanglePDCode.portPartner`: the perfect matching joining the two ends of each strand.
* `TauCeti.TanglePDCode.mirror`: switching every crossing.
* `TauCeti.PDCode.tanglePDCodeEquiv`: closed PD-codes are the tangle codes without ports.
* `TauCeti.TanglePDCode.crossingTangle`: one crossing in a disc, joined to four ports.

## Main results

* `TauCeti.TanglePDCode.portPartner_eq_iff`: the partner of a port is the other port on its
  strand.
* `TauCeti.TanglePDCode.portPartner_eq_of_edgePair_eq`: an arc joining two ports is a strand.
* `TauCeti.TanglePDCode.two_mul_card_range_mk_inr`: there are `k / 2` strands with ends on the
  boundary.
* `TauCeti.TanglePDCode.componentPerm_toTanglePDCode`: without ports the strand traversal is that
  of the closed code.
* `TauCeti.PDCode.mirror_toTanglePDCode`: reading a closed code as a tangle code commutes with
  mirroring.
* `TauCeti.TanglePDCode.portPartner_crossingTangle`: the two strands of a crossing join opposite
  ports.

## References

* M. Mastin, *Links and Planar Diagram Codes*, Definitions 2--3 (the PD convention).
* D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. 9 (2005),
  1443–1499, §2 (tangle diagrams in a disc with boundary points).
-/

public section

namespace TauCeti

open Equiv Equiv.Perm

/-- A **PD-code with boundary ports**, the combinatorial data of a tangle diagram on a surface with
`n` crossings and `k` endpoints on the boundary.

As in `TauCeti.PDCode`, the half-edges at crossing `i` occupy slots `0`, `1`, `2`, `3` in
counterclockwise order, slots `0`, `2` and slots `1`, `3` form the two local strands, and
`overPair i = false` selects the `0`-`2` strand as over. The perfect matching `edgePair` joins the
two ends of each arc, an end being a half-edge (`Sum.inl`) or a port (`Sum.inr`).
`portRotation` sends each port to the next port along its boundary circle, in the order given by
the boundary orientation, so that its cycles are the boundary circles meeting the tangle.
`crossinglessComponentCount` counts the closed circle components which meet no crossing. -/
@[ext]
structure TanglePDCode (n k : ℕ) where
  /-- The half-edge labels occupying the four slots of each crossing. -/
  halfEdge : Equiv.Perm (Fin (4 * n))
  /-- The perfect matching joining the two ends, half-edges or ports, of each arc. -/
  edgePair : PerfectMatching (Fin (4 * n) ⊕ Fin k)
  /-- The next port along the boundary circle containing each port. -/
  portRotation : Equiv.Perm (Fin k)
  /-- The number of closed circle components which meet no crossing. -/
  crossinglessComponentCount : ℕ
  /-- Which of the two opposite-slot strands is over at each crossing. -/
  overPair : Fin n → Bool

namespace TanglePDCode

variable {n k : ℕ} (D : TanglePDCode n k)

/-- The half-edge label in a slot of a crossing. -/
def crossing (i : Fin n) (slot : Fin 4) : Fin (4 * n) :=
  D.halfEdge (PDCode.crossingSlotEquiv n (i, slot))

/-- The defining equation of the half-edge in a slot. -/
theorem crossing_apply (i : Fin n) (slot : Fin 4) :
    D.crossing i slot = D.halfEdge (PDCode.crossingSlotEquiv n (i, slot)) := (rfl)

/-! ### Passing through crossings -/

/-- Passing straight through a crossing: a half-edge goes to the opposite slot of its crossing,
and a port, where a strand ends, stays put. -/
def crossingTurn : Perm (Fin (4 * n) ⊕ Fin k) :=
  Perm.sumCongr
    (D.halfEdge.permCongr ((PDCode.crossingSlotEquiv n).permCongr
      (prodCongr (Equiv.refl (Fin n)) PDCode.oppositeCrossingSlot)))
    1

/-- The defining equation of passing through crossings. -/
theorem crossingTurn_def :
    D.crossingTurn = Perm.sumCongr
      (D.halfEdge.permCongr ((PDCode.crossingSlotEquiv n).permCongr
        (prodCongr (Equiv.refl (Fin n)) PDCode.oppositeCrossingSlot)))
      1 := (rfl)

/-- Passing through a crossing takes a slot to the opposite slot. -/
@[simp]
theorem crossingTurn_inl_crossing (i : Fin n) (slot : Fin 4) :
    D.crossingTurn (.inl (D.crossing i slot)) =
      .inl (D.crossing i (PDCode.oppositeCrossingSlot slot)) := by
  simp [crossingTurn, crossing]

/-- A port is fixed by passing through crossings. -/
@[simp]
theorem crossingTurn_inr (p : Fin k) : D.crossingTurn (.inr p) = .inr p := by
  simp [crossingTurn]

/-- On half-edges, passing through crossings is the opposite-slot matching of each crossing
transported along the labelling, so it is a perfect matching. -/
private theorem isPerfectMatching_crossingTurn_halfEdge :
    IsPerfectMatching (D.halfEdge.permCongr ((PDCode.crossingSlotEquiv n).permCongr
      (prodCongr (Equiv.refl (Fin n)) PDCode.oppositeCrossingSlot))) :=
  PerfectMatching.isPerfectMatching_permCongr _ <| PerfectMatching.isPerfectMatching_permCongr _ <|
    PerfectMatching.isPerfectMatching_prodCongrRight fun _ ↦
      PDCode.isPerfectMatching_oppositeCrossingSlot

/-- Every half-edge is moved by passing through its crossing. -/
theorem crossingTurn_inl_ne (h : Fin (4 * n)) : D.crossingTurn (.inl h) ≠ .inl h :=
  fun he ↦ D.isPerfectMatching_crossingTurn_halfEdge.apply_ne h (Sum.inl_injective he)

/-- Passing through crossings is an involution. -/
theorem crossingTurn_involutive : Function.Involutive D.crossingTurn := by
  rintro (h | p)
  · exact congrArg Sum.inl (D.isPerfectMatching_crossingTurn_halfEdge.apply_apply h)
  · simp

/-- Passing through a crossing twice returns to the start. -/
@[simp]
theorem crossingTurn_apply_apply (x : Fin (4 * n) ⊕ Fin k) :
    D.crossingTurn (D.crossingTurn x) = x :=
  D.crossingTurn_involutive x

/-- The points fixed by passing through crossings are exactly the ports. -/
theorem crossingTurn_eq_self_iff (x : Fin (4 * n) ⊕ Fin k) :
    D.crossingTurn x = x ↔ x.isRight := by
  rcases x with h | p
  · simpa using D.crossingTurn_inl_ne h
  · simp

/-! ### The strand traversal -/

/-- The strand traversal: run along the arc to its far end, then pass straight through the
crossing there. At a port the strand ends and the traversal turns back. -/
def componentPerm : Perm (Fin (4 * n) ⊕ Fin k) :=
  D.crossingTurn * D.edgePair.val

/-- The defining equation of the strand traversal. -/
theorem componentPerm_def : D.componentPerm = D.crossingTurn * D.edgePair.val := (rfl)

/-- The strand traversal follows the arc, then passes through the crossing. -/
@[simp]
theorem componentPerm_apply (x : Fin (4 * n) ⊕ Fin k) :
    D.componentPerm x = D.crossingTurn (D.edgePair.val x) := (rfl)

/-- The point halfway round the cycle of a port under the strand traversal: the other end of the
strand starting at the port. -/
private noncomputable def strandEnd (p : Fin k) : Fin (4 * n) ⊕ Fin k :=
  (D.componentPerm ^ (Function.minimalPeriod D.componentPerm (.inr p) / 2)) (.inr p)

/-- The other end of a strand is a port. -/
private theorem isRight_strandEnd (p : Fin k) : (D.strandEnd p).isRight := by
  rw [← crossingTurn_eq_self_iff]
  exact D.edgePair.prop.apply_pow_minimalPeriod_div_two_eq_self D.crossingTurn_involutive
    (D.crossingTurn_inr p)

/-- The other end of a strand is not where it started. -/
private theorem strandEnd_ne (p : Fin k) : D.strandEnd p ≠ .inr p :=
  D.edgePair.prop.pow_minimalPeriod_div_two_apply_ne (D.crossingTurn_inr p)

/-- The port at the other end of the strand starting at a port. -/
private noncomputable def strandEndPort (p : Fin k) : Fin k :=
  (D.strandEnd p).getRight (D.isRight_strandEnd p)

private theorem inr_strandEndPort (p : Fin k) :
    (.inr (D.strandEndPort p) : Fin (4 * n) ⊕ Fin k) = D.strandEnd p :=
  Sum.inr_getRight _ _

/-- Two ports lie on one strand exactly when they are equal or are the two ends of a strand. -/
private theorem sameCycle_inr_inr_iff_strandEndPort {p q : Fin k} :
    D.componentPerm.SameCycle (.inr p) (.inr q) ↔ q = p ∨ q = D.strandEndPort p := by
  constructor
  · intro h
    rcases D.edgePair.prop.eq_or_eq_pow_minimalPeriod_div_two_of_sameCycle
      D.crossingTurn_involutive (D.crossingTurn_inr p) (D.crossingTurn_inr q) h with h | h
    · exact .inl (Sum.inr_injective h)
    · exact .inr (Sum.inr_injective (h.trans (D.inr_strandEndPort p).symm))
  · rintro (rfl | rfl)
    · exact .refl _ _
    · rw [inr_strandEndPort, strandEnd, ← zpow_natCast]
      exact ⟨_, rfl⟩

private theorem strandEndPort_ne (p : Fin k) : D.strandEndPort p ≠ p := fun h ↦
  D.strandEnd_ne p (by rw [← inr_strandEndPort, h])

private theorem strandEndPort_involutive : Function.Involutive D.strandEndPort := by
  intro p
  have h : D.componentPerm.SameCycle (.inr (D.strandEndPort p)) (.inr p) :=
    (D.sameCycle_inr_inr_iff_strandEndPort.mpr (.inr rfl)).symm
  rcases D.sameCycle_inr_inr_iff_strandEndPort.mp h with h | h
  · exact absurd h.symm (D.strandEndPort_ne p)
  · exact h.symm

/-- **The connectivity of a tangle**: the perfect matching of the ports joining the two ends of
each strand that meets the boundary. -/
noncomputable def portPartner : PerfectMatching (Fin k) :=
  PerfectMatching.ofInvolutive D.strandEndPort_involutive D.strandEndPort_ne

private theorem portPartner_val_apply (p : Fin k) : D.portPartner.val p = D.strandEndPort p :=
  PerfectMatching.ofInvolutive_apply _ _ _

/-- The partner of a port is the point halfway round its cycle under the strand traversal. -/
theorem inr_portPartner (p : Fin k) :
    (.inr (D.portPartner.val p) : Fin (4 * n) ⊕ Fin k) =
      (D.componentPerm ^ (Function.minimalPeriod D.componentPerm (.inr p) / 2)) (.inr p) := by
  rw [portPartner_val_apply, inr_strandEndPort, strandEnd]

/-- **Each strand meets exactly two ports.** Two ports lie on one cycle of the strand traversal
exactly when they are equal or partners. -/
theorem sameCycle_inr_inr_iff {p q : Fin k} :
    D.componentPerm.SameCycle (.inr p) (.inr q) ↔ q = p ∨ q = D.portPartner.val p := by
  rw [sameCycle_inr_inr_iff_strandEndPort, portPartner_val_apply]

/-- A port and its partner lie on one strand. -/
theorem sameCycle_inr_inr_portPartner (p : Fin k) :
    D.componentPerm.SameCycle (.inr p) (.inr (D.portPartner.val p)) :=
  D.sameCycle_inr_inr_iff.mpr (.inr rfl)

/-- **The partner of a port** is the other port on its strand. -/
theorem portPartner_eq_iff {p q : Fin k} :
    D.portPartner.val p = q ↔ q ≠ p ∧ D.componentPerm.SameCycle (.inr p) (.inr q) := by
  rw [sameCycle_inr_inr_iff]
  constructor
  · rintro rfl
    exact ⟨D.portPartner.apply_ne p, .inr rfl⟩
  · rintro ⟨hqp, rfl | rfl⟩
    · exact absurd rfl hqp
    · rfl

/-- An arc joining two ports directly is a whole strand, so its ends are partners. -/
theorem portPartner_eq_of_edgePair_eq {p q : Fin k} (h : D.edgePair.val (.inr p) = .inr q) :
    D.portPartner.val p = q := by
  refine D.portPartner_eq_iff.mpr ⟨fun hqp ↦ D.edgePair.apply_ne (.inr p) (by rw [h, hqp]), ?_⟩
  refine ⟨1, ?_⟩
  rw [zpow_one, componentPerm_apply, h, crossingTurn_inr]

/-- **A tangle has `k / 2` strands with ends on the boundary.** The cycles of the strand
traversal through the ports, the arc components of the tangle, are half as many as the ports. -/
theorem two_mul_card_range_mk_inr :
    2 * Nat.card (Set.range fun p : Fin k ↦
      (Quotient.mk (SameCycle.setoid D.componentPerm) (.inr p))) = k := by
  have hker : Setoid.ker (fun p : Fin k ↦
      (Quotient.mk (SameCycle.setoid D.componentPerm) (.inr p))) =
      SameCycle.setoid D.portPartner.val := by
    refine Setoid.ext fun p q ↦ (Setoid.ker_def.trans Quotient.eq).trans ?_
    have h : q = p ∨ q = D.portPartner.val p ↔ p = q ∨ p = D.portPartner.val q :=
      or_congr eq_comm ⟨fun h ↦ by rw [h, PerfectMatching.apply_apply],
        fun h ↦ by rw [h, PerfectMatching.apply_apply]⟩
    exact (D.sameCycle_inr_inr_iff.trans h).trans
      (D.portPartner.prop.involutive.sameCycle_iff p q).symm
  rw [← Nat.card_congr (Setoid.quotientKerEquivRange _), hker, ← orbitCount_def,
    D.portPartner.prop.two_mul_orbitCount, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Mirror image -/

/-- The mirror image of a tangle diagram, switching the over- and under-strand at every
crossing. -/
def mirror : TanglePDCode n k where
  halfEdge := D.halfEdge
  edgePair := D.edgePair
  portRotation := D.portRotation
  crossinglessComponentCount := D.crossinglessComponentCount
  overPair i := !D.overPair i

/-- Mirroring switches every crossing. -/
@[simp]
theorem mirror_overPair (i : Fin n) : D.mirror.overPair i = !D.overPair i := (rfl)

/-- Mirroring keeps the arcs. -/
@[simp]
theorem mirror_edgePair : D.mirror.edgePair = D.edgePair := (rfl)

/-- Mirroring keeps the half-edges at each crossing. -/
@[simp]
theorem mirror_halfEdge : D.mirror.halfEdge = D.halfEdge := (rfl)

/-- Mirroring keeps the ports and their boundary order. -/
@[simp]
theorem mirror_portRotation : D.mirror.portRotation = D.portRotation := (rfl)

/-- Mirroring keeps the crossing-free circles. -/
@[simp]
theorem mirror_crossinglessComponentCount :
    D.mirror.crossinglessComponentCount = D.crossinglessComponentCount := (rfl)

/-- Mirroring keeps every labelled crossing slot. -/
@[simp]
theorem crossing_mirror (i : Fin n) (slot : Fin 4) : D.mirror.crossing i slot = D.crossing i slot :=
  (rfl)

/-- Mirroring twice gives back the diagram. -/
@[simp]
theorem mirror_mirror : D.mirror.mirror = D := by
  ext <;> simp

/-- Mirroring keeps passing through crossings. -/
@[simp]
theorem crossingTurn_mirror : D.mirror.crossingTurn = D.crossingTurn := (rfl)

/-- Mirroring keeps the strand traversal. -/
@[simp]
theorem componentPerm_mirror : D.mirror.componentPerm = D.componentPerm := (rfl)

/-- Mirroring keeps the connectivity of the tangle. -/
@[simp]
theorem portPartner_mirror : D.mirror.portPartner = D.portPartner :=
  PerfectMatching.ext fun p ↦ by
    rw [portPartner_eq_iff, componentPerm_mirror, ← portPartner_eq_iff]

/-! ### Tangles without ports -/

/-- A tangle code without ports, read as a closed PD-code. -/
def toPDCode (D : TanglePDCode n 0) : PDCode n where
  halfEdge := D.halfEdge
  edgePair := PerfectMatching.congr (Equiv.sumEmpty _ _) D.edgePair
  crossinglessComponentCount := D.crossinglessComponentCount
  overPair := D.overPair

/-- Reading a tangle code without ports as a closed code keeps the half-edges. -/
@[simp]
theorem toPDCode_halfEdge (D : TanglePDCode n 0) : D.toPDCode.halfEdge = D.halfEdge := (rfl)

/-- Reading a tangle code without ports as a closed code transports the arcs along
`Fin (4 * n) ⊕ Fin 0 ≃ Fin (4 * n)`. -/
@[simp]
theorem toPDCode_edgePair (D : TanglePDCode n 0) :
    D.toPDCode.edgePair = PerfectMatching.congr (Equiv.sumEmpty _ _) D.edgePair := (rfl)

/-- Reading a tangle code without ports as a closed code keeps the crossing-free circles. -/
@[simp]
theorem toPDCode_crossinglessComponentCount (D : TanglePDCode n 0) :
    D.toPDCode.crossinglessComponentCount = D.crossinglessComponentCount := (rfl)

/-- Reading a tangle code without ports as a closed code keeps the over-strands. -/
@[simp]
theorem toPDCode_overPair (D : TanglePDCode n 0) : D.toPDCode.overPair = D.overPair := (rfl)

end TanglePDCode

/-- A closed PD-code, read as a tangle code without ports. -/
def PDCode.toTanglePDCode {n : ℕ} (P : PDCode n) : TanglePDCode n 0 where
  halfEdge := P.halfEdge
  edgePair := PerfectMatching.congr (Equiv.sumEmpty _ _).symm P.edgePair
  portRotation := 1
  crossinglessComponentCount := P.crossinglessComponentCount
  overPair := P.overPair

namespace PDCode

variable {n : ℕ}

/-- Reading a closed code as a tangle code keeps the half-edges. -/
@[simp]
theorem toTanglePDCode_halfEdge (P : PDCode n) : P.toTanglePDCode.halfEdge = P.halfEdge := (rfl)

/-- Reading a closed code as a tangle code transports the arcs along
`Fin (4 * n) ≃ Fin (4 * n) ⊕ Fin 0`. -/
@[simp]
theorem toTanglePDCode_edgePair (P : PDCode n) :
    P.toTanglePDCode.edgePair = PerfectMatching.congr (Equiv.sumEmpty _ _).symm P.edgePair :=
  (rfl)

/-- A closed code read as a tangle code has no ports to rotate. -/
@[simp]
theorem toTanglePDCode_portRotation (P : PDCode n) : P.toTanglePDCode.portRotation = 1 := (rfl)

/-- Reading a closed code as a tangle code keeps the crossing-free circles. -/
@[simp]
theorem toTanglePDCode_crossinglessComponentCount (P : PDCode n) :
    P.toTanglePDCode.crossinglessComponentCount = P.crossinglessComponentCount := (rfl)

/-- Reading a closed code as a tangle code keeps the over-strands. -/
@[simp]
theorem toTanglePDCode_overPair (P : PDCode n) : P.toTanglePDCode.overPair = P.overPair := (rfl)

/-- Reading a closed code as a tangle code commutes with mirroring. -/
@[simp]
theorem mirror_toTanglePDCode (P : PDCode n) :
    P.mirror.toTanglePDCode = P.toTanglePDCode.mirror := by
  ext <;> simp

end PDCode

namespace TanglePDCode

variable {n : ℕ}

/-- Reading a closed code as a tangle code and back gives the closed code. -/
@[simp]
theorem toPDCode_toTanglePDCode (P : PDCode n) : P.toTanglePDCode.toPDCode = P := by
  ext <;> simp

/-- Reading a tangle code without ports as a closed code and back gives the tangle code. -/
@[simp]
theorem toTanglePDCode_toPDCode (D : TanglePDCode n 0) : D.toPDCode.toTanglePDCode = D := by
  ext x
  · simp
  · rcases x with h | p
    · simp
    · exact p.elim0
  · exact x.elim0
  · simp
  · simp

end TanglePDCode

/-- **Closed PD-codes are the tangle codes without ports.** -/
def PDCode.tanglePDCodeEquiv (n : ℕ) : PDCode n ≃ TanglePDCode n 0 where
  toFun := PDCode.toTanglePDCode
  invFun := TanglePDCode.toPDCode
  left_inv := TanglePDCode.toPDCode_toTanglePDCode
  right_inv := TanglePDCode.toTanglePDCode_toPDCode

/-- The equivalence reads a closed code as a tangle code without ports. -/
@[simp]
theorem PDCode.tanglePDCodeEquiv_apply {n : ℕ} (P : PDCode n) :
    PDCode.tanglePDCodeEquiv n P = P.toTanglePDCode := (rfl)

/-- The inverse equivalence reads a tangle code without ports as a closed code. -/
@[simp]
theorem PDCode.tanglePDCodeEquiv_symm_apply {n : ℕ} (D : TanglePDCode n 0) :
    (PDCode.tanglePDCodeEquiv n).symm D = D.toPDCode := (rfl)

namespace TanglePDCode

variable {n : ℕ}

/-- Without ports, passing through crossings is the opposite-slot involution of the closed
code. -/
theorem crossingTurn_toTanglePDCode (P : PDCode n) :
    P.toTanglePDCode.crossingTurn = Perm.sumCongr P.crossingTurn 1 := by
  rw [PDCode.crossingTurn_def]
  rfl

/-- **Without ports the strand traversal is that of the closed code**, transported along
`Fin (4 * n) ⊕ Fin 0 ≃ Fin (4 * n)`. -/
theorem componentPerm_toTanglePDCode (P : PDCode n) :
    P.toTanglePDCode.componentPerm = (Equiv.sumEmpty _ _).symm.permCongr P.componentPerm := by
  ext (h | p)
  · rw [componentPerm_apply, crossingTurn_toTanglePDCode]
    simp
  · exact p.elim0

/-! ### One crossing in a disc -/

/-- **One crossing in a disc**: a single crossing, with over-strand in slots `0`, `2`, whose slot
`s` is joined by an arc to port `s`, the four ports lying on one boundary circle in the same
counterclockwise order. It is the basic piece from which tangle diagrams in a disc are assembled.
-/
def crossingTangle : TanglePDCode 1 4 where
  halfEdge := 1
  edgePair := PerfectMatching.mk
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr (finCongr (by norm_num)) (finCongr (by norm_num))))
    (by decide) (by decide)
  portRotation := finRotate 4
  crossinglessComponentCount := 0
  overPair _ := false

/-- The crossing of `crossingTangle` carries the half-edges in their natural order. -/
@[simp]
theorem crossingTangle_halfEdge : crossingTangle.halfEdge = 1 := (rfl)

/-- The four ports of `crossingTangle` lie on one boundary circle in counterclockwise order. -/
@[simp]
theorem crossingTangle_portRotation : crossingTangle.portRotation = finRotate 4 := (rfl)

/-- `crossingTangle` has no crossing-free circles. -/
@[simp]
theorem crossingTangle_crossinglessComponentCount :
    crossingTangle.crossinglessComponentCount = 0 := (rfl)

/-- The over-strand of `crossingTangle` runs through slots `0` and `2`. -/
@[simp]
theorem crossingTangle_overPair (i : Fin 1) : crossingTangle.overPair i = false := (rfl)

/-- In `crossingTangle`, port `s` is joined by an arc to slot `s` of the crossing. -/
@[simp]
theorem crossingTangle_edgePair_inr (s : Fin 4) :
    crossingTangle.edgePair.val (.inr s) = .inl (crossingTangle.crossing 0 s) := by
  have h := PDCode.crossingSlotEquiv_apply_val (0 : Fin 1) s
  simp only [Fin.val_zero, mul_zero, add_zero] at h
  simp [crossingTangle, crossing_apply, Fin.ext_iff, h]

/-- In `crossingTangle`, slot `s` of the crossing is joined by an arc to port `s`. -/
@[simp]
theorem crossingTangle_edgePair_inl_crossing (s : Fin 4) :
    crossingTangle.edgePair.val (.inl (crossingTangle.crossing 0 s)) = .inr s :=
  crossingTangle.edgePair.apply_eq_of_apply_eq (crossingTangle_edgePair_inr s)

/-- The two strands of a crossing join opposite ports. -/
theorem portPartner_crossingTangle (p : Fin 4) : crossingTangle.portPartner.val p = p + 2 := by
  refine crossingTangle.portPartner_eq_iff.mpr ⟨by revert p; decide, 2, ?_⟩
  rw [zpow_two, Perm.mul_apply, componentPerm_apply (x := .inr p), crossingTangle_edgePair_inr,
    crossingTurn_inl_crossing, componentPerm_apply, crossingTangle_edgePair_inl_crossing,
    crossingTurn_inr, PDCode.oppositeCrossingSlot_apply]

end TanglePDCode

end TauCeti
