/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Coboundary
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Obstruction
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Sweep
import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Homotopy
import TauCeti.Geometry.Toric.Algebraic.Lattice.Dual

/-!
# Finite families of swept joint correction walls

For a diagram consistent through order `k`, the nonzero homogeneous components
of joint meridian logarithms truncated at order `k + 1` have degree `k + 1`.
When the linear terms in that degree come from full hyperplanes, each such component
is transverse to its joint and gives a pure birth wall on the cooriented sweep.
The family keeps one index for each joint and actual degree, including when several
sweeps have the same support.
The swept walls with their logarithms form a finite oriented-wall presentation
(`DirectedDiagram.JointSweepCorrection.presentation`), whose polyhedral cochain is the
correction cochain (`DirectedDiagram.JointSweepCorrection.cochain`).
If the joint cochain is closed, the coboundary of the swept wall logarithms is
the original joint cochain. Positive crossings use inverse labels, so this is
the signed cochain identity needed for cancellation. To apply it to corrected
path products, identify the joint loop cochain with the chamber-defect coboundary.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Wall.lean`,
`Family.lean`, and `Boundary.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
The construction follows Mandel, *Scattering diagrams, theta functions, and refined
tropical curve counts*, Theorem 2.6.
-/

public section

noncomputable section

open Set TauCeti.BCHGroup TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

universe u

variable {Γ : Type} {Λ R V ι J : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  (D : DirectedDiagram (d := d) h H ι)

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))

section Sweep

variable [Module.Free ℤ Γ]

/-- At a joint, a nonzero component of a loop logarithm in the cutoff degree
gives an outgoing wall. The loop may cross only walls containing the joint.
Its linear terms in the specified degree must come from full hyperplanes.
The new label has the negative component as its logarithm at birth, and its
primitive normal agrees with the swept joint orientation. -/
theorem exists_cooriented_sweep_of_joint_loop {k : ℕ} (σ : OrientedCell h 2)
    {x : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x x)
    (hcross : ∀ S ∈ p.signedCrossingEvents (D.levelNormal k),
      ∀ a ∈ S, σ.carrier ⊆ D.levelSupport k a.1)
    {n : Γ} (hn : d.degree n = k)
    (hfull : ∀ j : D.active k,
      homogeneousComponent (d.truncatedGrading ℒℚ k) n
        (BCHGroup.log (L := d.truncatedLie ℒℚ k) (projection k (D.wall j).label)) ≠ 0 →
      ∃ b, D.levelSupport k j = {v | D.levelNormal k j v = b})
    (hc : homogeneousComponent (d.truncatedGrading ℒℚ k) n
      (BCHGroup.log (L := d.truncatedLie ℒℚ k) (D.levelPathProduct k p)) ≠ 0) :
    ∃ (ht : i (ρ n) ∉ (affineSpan ℝ σ.carrier).direction) (W : DirectedWall (d := d) h H),
      W.support = (σ.sweep (ρ n) ht).carrier ∧
      (∀ v : V, SignType.sign (h.realCharacter W.normal v) =
        (σ.sweep (ρ n) ht).orientation.evalSign (fun _ : Fin 1 => v)) ∧
      IsPrimitive W.normal ∧ n ∈ W.ray.rayDegrees ∧ W.Outgoing ∧ W.HasPureBirthLog k ∧
      BCHGroup.log (L := d.truncatedLie ℒℚ k) (projection k W.label) =
        -homogeneousComponent (d.truncatedGrading ℒℚ k) n
          (BCHGroup.log (L := d.truncatedLie ℒℚ k) (D.levelPathProduct k p)) := by
  have ht : i (ρ n) ∉ (affineSpan ℝ σ.carrier).direction := fun hmem =>
    hc (D.homogeneousComponent_log_levelPathProduct_eq_zero_of_direction_mem p hfull _
      (fun S hS a ha => (D.wall a.1).direction_support ▸
        AffineSubspace.direction_le (affineSpan_mono ℝ (hcross S hS a ha))) hmem)
  obtain ⟨m, _, hm, hwall⟩ := D.exists_homogeneousComponent_log_levelPathProduct_mem_wall
    p hfull σ.rational σ.nonempty σ.finrank_direction_add ht hcross
  exact ⟨ht, DirectedWall.exists_cooriented_sweep σ hn ht hm hwall hc⟩

end Sweep

variable {k : ℕ} {x : J → WallComplement (D.levelSupport (k + 1))}
  (p : ∀ j, AdmissiblePLPath (x j) (x j))

/-- The joint and degree pairs with a nonzero meridian logarithm component at order `k + 1`. -/
abbrev JointCorrectionIndex :=
  Σ n : d.cutoff (k + 1), {j : J // D.jointLoopComponent p j n.val ≠ 0}

/-- A swept correction family has one oriented, outgoing wall with a pure birth label
for each nonzero homogeneous component of the given joint loop logarithms at order `k + 1`. -/
@[ext]
structure JointSweepCorrection (σ : J → OrientedCell h 2) where
  /-- The correction diagram, with its completed labels. -/
  diagram : DirectedDiagram (d := d) h H (D.JointCorrectionIndex p)
  /-- Every contributing degree is transverse to its joint. -/
  transverse (a : D.JointCorrectionIndex p) :
    i (ρ a.1.val) ∉ (affineSpan ℝ (σ a.2.val).carrier).direction
  /-- Each wall is supported on the negative sweep of its joint. -/
  support_eq (a : D.JointCorrectionIndex p) :
    (diagram.wall a).support = ((σ a.2.val).sweep (ρ a.1.val) (transverse a)).carrier
  /-- Each normal induces the coorientation of the sweep. -/
  sign_normal (a : D.JointCorrectionIndex p) (v : V) :
    SignType.sign (h.realCharacter (diagram.wall a).normal v) =
      ((σ a.2.val).sweep (ρ a.1.val) (transverse a)).orientation.evalSign (fun _ : Fin 1 => v)
  /-- The integral normal is primitive. -/
  isPrimitive_normal (a : D.JointCorrectionIndex p) : IsPrimitive (diagram.wall a).normal
  /-- The actual degree lies on the supported ray of the wall. -/
  mem_rayDegrees (a : D.JointCorrectionIndex p) : a.1.val ∈ (diagram.wall a).ray.rayDegrees
  /-- Every wall leaves its joint in the outgoing direction. -/
  outgoing (a : D.JointCorrectionIndex p) : (diagram.wall a).Outgoing
  /-- Every label is born at the correction order. -/
  hasPureBirthLog (a : D.JointCorrectionIndex p) : (diagram.wall a).HasPureBirthLog (k + 1)
  /-- At birth the wall logarithm is the negative of its meridian component. -/
  log_projection (a : D.JointCorrectionIndex p) :
    BCHGroup.log (L := d.truncatedLie ℒℚ (k + 1)) (projection (k + 1) (diagram.wall a).label) =
      -D.jointLoopComponent p a.2.val a.1.val

attribute [simp] JointSweepCorrection.support_eq JointSweepCorrection.sign_normal
  JointSweepCorrection.log_projection

variable {D p} in
/-- Every wall in the correction diagram first becomes active at order `k + 1`. -/
@[simp high]
theorem JointSweepCorrection.mem_active {σ : J → OrientedCell h 2}
    (E : D.JointSweepCorrection p σ) (a : D.JointCorrectionIndex p) (l : ℕ) :
    a ∈ E.diagram.active l ↔ k + 1 ≤ l := by
  rw [DirectedDiagram.mem_active]
  exact (not_congr (E.hasPureBirthLog a).projection_eq_one_iff).trans not_lt

variable {D p} in
/-- The degree rays and completed labels determine the correction family.
The joint sweeps prescribe the supports and the crossing signs of the primitive normals. -/
theorem JointSweepCorrection.ext_wall_data {σ : J → OrientedCell h 2}
    {E F : D.JointSweepCorrection p σ}
    (hray : ∀ a, (E.diagram.wall a).ray = (F.diagram.wall a).ray)
    (hlabel : ∀ a, (E.diagram.wall a).label = (F.diagram.wall a).label) : E = F := by
  apply JointSweepCorrection.ext
  apply DirectedDiagram.ext
  funext a
  refine DirectedWall.ext ?_ (hray a) ?_ (hlabel a)
  · exact h.eq_of_isPrimitive_of_sign_realCharacter_eq (E.isPrimitive_normal a)
      (F.isPrimitive_normal a) (fun v => (E.sign_normal a v).trans (F.sign_normal a v).symm)
  · exact (E.support_eq a).trans (F.support_eq a).symm

/-- For a diagram consistent through order `k` and finitely many joints with
isolating loops, construct one cooriented swept wall per nonzero homogeneous
obstruction component at order `k + 1`. The linear terms of degree `k + 1`
must come from full hyperplanes. -/
theorem nonempty_jointSweepCorrection [Finite J] [Module.Free ℤ Γ]
    (hk : D.IsLevelConsistent k) (σ : J → OrientedCell h 2)
    (hcross : ∀ j S, S ∈ (p j).signedCrossingEvents (D.levelNormal (k + 1)) →
      ∀ a ∈ S, (σ j).carrier ⊆ D.levelSupport (k + 1) a.1)
    (hfull : ∀ n : Γ, d.degree n = (k + 1 : ℕ) → ∀ j : D.active (k + 1),
      homogeneousComponent (d.truncatedGrading ℒℚ (k + 1)) n
        (BCHGroup.log (L := d.truncatedLie ℒℚ (k + 1))
          (projection (k + 1) (D.wall j).label)) ≠ 0 →
      ∃ b, D.levelSupport (k + 1) j = {v | D.levelNormal (k + 1) j v = b}) :
    Nonempty (D.JointSweepCorrection p σ) := by
  classical
  have hw (a : D.JointCorrectionIndex p) :=
    let hd :=
      D.degree_eq_succ_of_homogeneousComponent_log_levelPathProduct_ne_zero hk _ a.2.property
    D.exists_cooriented_sweep_of_joint_loop (σ a.2.val) (p a.2.val) (hcross a.2.val) hd
      (hfull a.1.val hd) a.2.property
  choose ht W hs ho hp hr hout hb hl using hw
  refine ⟨⟨ofFinite W, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [ofFinite_wall] using hs
  · simpa only [ofFinite_wall] using ho
  · simpa only [ofFinite_wall] using hp
  · simpa only [ofFinite_wall] using hr
  · simpa only [ofFinite_wall] using hout
  · simpa only [ofFinite_wall] using hb
  · simpa only [ofFinite_wall] using hl

section Cochain

open PolyhedralCochain

variable [Fintype J] (σ : J → OrientedCell h 2)

namespace JointSweepCorrection

variable {D p σ} (E : D.JointSweepCorrection p σ)

open Classical in
/-- The oriented-wall presentation of the correction walls: each swept wall carries its
logarithm at the correction order. -/
def presentation : OrientedCell h 1 →₀ d.truncatedLie ℒℚ (k + 1) :=
  ∑ a : D.JointCorrectionIndex p,
    Finsupp.single ((σ a.2.val).sweep (ρ a.1.val) (E.transverse a))
      (BCHGroup.log (L := d.truncatedLie ℒℚ (k + 1)) (projection (k + 1) (E.diagram.wall a).label))

open Classical in
/-- The presentation is the sum of the single swept wall logarithms. -/
theorem presentation_def :
    E.presentation = ∑ a : D.JointCorrectionIndex p,
      Finsupp.single ((σ a.2.val).sweep (ρ a.1.val) (E.transverse a))
        (BCHGroup.log (L := d.truncatedLie ℒℚ (k + 1))
          (projection (k + 1) (E.diagram.wall a).label)) := (rfl)

/-- The codimension-one cochain represented by the correction walls with
their swept orientations and their logarithms at the correction order. -/
def cochain : PolyhedralCochain ℚ h (d.truncatedLie ℒℚ (k + 1)) 1 :=
  PolyhedralCochain.ofFinsupp E.presentation

/-- The correction cochain is represented by the swept-wall presentation. -/
@[simp]
theorem ofFinsupp_presentation : PolyhedralCochain.ofFinsupp (R := ℚ) E.presentation = E.cochain :=
  (rfl)

open Classical in
/-- The correction cochain is the sum of the oriented swept wall logarithms. -/
theorem cochain_def :
    E.cochain = ∑ a : D.JointCorrectionIndex p,
      PolyhedralCochain.mk ((σ a.2.val).sweep (ρ a.1.val) (E.transverse a))
        (BCHGroup.log (L := d.truncatedLie ℒℚ (k + 1))
          (projection (k + 1) (E.diagram.wall a).label)) := by
  simp only [← ofFinsupp_presentation, presentation_def, map_sum,
    PolyhedralCochain.ofFinsupp_single]

open Classical in
private theorem coboundary_sum_sweep_degree (n : d.cutoff (k + 1))
    (hclosed : coboundary (D.jointLoopCochain p σ) = 0) :
    coboundary (∑ j : {j : J // D.jointLoopComponent p j n.val ≠ 0},
      PolyhedralCochain.mk (R := ℚ) ((σ j.val).sweep (ρ n.val) (E.transverse ⟨n, j⟩))
        (BCHGroup.log (L := d.truncatedLie ℒℚ (k + 1))
          (projection (k + 1) (E.diagram.wall ⟨n, j⟩).label))) =
        ∑ j : J, PolyhedralCochain.mk (R := ℚ) (σ j) (D.jointLoopComponent p j n.val) := by
  have hsum :
      (∑ j : {j : J // D.jointLoopComponent p j n.val ≠ 0},
        PolyhedralCochain.mk (R := ℚ) (σ j.val) (D.jointLoopComponent p j.val n.val)) =
      ∑ j : J, PolyhedralCochain.mk (σ j) (D.jointLoopComponent p j n.val) := by
    refine (Finset.sum_congr_set {j | D.jointLoopComponent p j n.val ≠ 0} _ _
      (fun _ _ => rfl) (fun j hj => ?_)).symm
    have hz : D.jointLoopComponent p j n.val = 0 := not_not.mp hj
    rw [hz, map_zero]
  have hc := congrArg (map (h := h)
    (homogeneousComponent (d.truncatedGrading ℒℚ (k + 1)) n.val)) hclosed
  rw [map_coboundary, D.jointLoopCochain_def, map_sum, map_zero] at hc
  simp only [map_mk] at hc
  have hb := (coboundary_sweep_eq_neg_iff (R := ℚ) (ρ n.val)
    (∑ j : {j : J // D.jointLoopComponent p j n.val ≠ 0},
      ⟨PolyhedralCochain.mk (R := ℚ) (σ j.val) (D.jointLoopComponent p j.val n.val),
        mk_mem_transverseSubmodule _ _ (E.transverse ⟨n, j⟩) _⟩)).2 (by
      rw [Submodule.coe_sum]
      simpa only [hsum] using hc)
  have hs (j : {j : J // D.jointLoopComponent p j n.val ≠ 0}) :
      sweep (ρ n.val) ⟨PolyhedralCochain.mk (R := ℚ) (σ j.val) (D.jointLoopComponent p j.val n.val),
        mk_mem_transverseSubmodule _ _ (E.transverse ⟨n, j⟩) _⟩ =
        PolyhedralCochain.mk ((σ j.val).sweep (ρ n.val) (E.transverse ⟨n, j⟩))
          (D.jointLoopComponent p j.val n.val) :=
    sweep_mk _ _ _ _
  simp only [map_sum, hs, Submodule.coe_sum, hsum] at hb
  simp only [E.log_projection, map_neg, Finset.sum_neg_distrib, map_sum, hb, neg_neg]

open Classical in
/-- If the joint loop cochain is closed, the coboundary of the correction wall
logarithms is the joint loop cochain. In the signed path product a positive
crossing contributes the inverse label. -/
theorem coboundary_cochain (hclosed : coboundary (D.jointLoopCochain p σ) = 0) :
    coboundary E.cochain = D.jointLoopCochain p σ := by
  rw [E.cochain_def, Fintype.sum_sigma, map_sum, D.jointLoopCochain_def]
  simp_rw [E.coboundary_sum_sweep_degree _ hclosed]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_sum]
  exact congrArg (PolyhedralCochain.mk (R := ℚ) (σ j))
    (d.sum_homogeneousComponent_cutoff ℒℚ (k + 1) _)

end JointSweepCorrection

end Cochain

end TauCeti.DirectedDiagram
