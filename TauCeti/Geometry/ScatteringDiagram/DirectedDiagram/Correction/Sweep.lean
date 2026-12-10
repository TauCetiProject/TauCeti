/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Coboundary
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Obstruction
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Sweep
import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Boundary

/-!
# Finite families of swept joint correction walls

For a diagram consistent through order `k`, the nonzero homogeneous components
of joint meridian logarithms have degree `k + 1`. When the linear terms come
from full hyperplanes, each such component is transverse to its joint and gives
a pure birth wall on the cooriented sweep. The family keeps one index for each
joint and actual degree, including when several sweeps have the same support.
If the joint cochain is closed, the coboundary of the swept wall logarithms is
the original joint cochain. The negative in the signed wall crossing convention
turns this equality into cancellation of the obstruction.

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
local notation "G[" k "]" => (PositiveDegrees.truncatedGrading d ℒℚ k)
local notation "log[" k "]" => (BCHGroup.log (L := PositiveDegrees.truncatedLie d ℒℚ k))
local notation "ν[" D "," k "]" =>
  (fun j : DirectedDiagram.active D k => Toric.IsIntegralLattice.realCharacter h
    (DirectedWall.normal (DirectedDiagram.wall D j)))

/-- The nonzero homogeneous component of a loop logarithm at the successor of a
consistent order has exactly the newly retained degree. -/
theorem degree_eq_succ_of_homogeneousComponent_log_levelPathProduct_ne_zero
    {k : ℕ} (hk : D.IsLevelConsistent k) {x : WallComplement (D.levelSupport (k + 1))}
    (p : AdmissiblePLPath x x) {n : Γ}
    (hn : homogeneousComponent G[k + 1] n (log[k + 1] (D.levelPathProduct (k + 1) p)) ≠ 0) :
    d.degree n = (k + 1 : ℕ) := by
  by_contra hne
  have hp := (D.loopObstruction hk p).property
  rw [← LieSubmodule.mem_toSubmodule, d.ker_truncationMap_succ, D.coe_loopObstruction] at hp
  have hz := homogeneousComponent_mem_of_mem_iSup G[k + 1]
    (Subtype.val : {m : Γ // d.degree m = (k : ℤ) + 1} → Γ)
    (fun _ => le_rfl) (η := n) (T := ⊥) (fun m hm => by
      have he := m.property
      rw [← hm] at hne
      exact (hne (by simpa using he)).elim) hp
  exact hn ((Submodule.mem_bot ℚ).mp hz)

section Sweep

variable [Module.Free ℤ Γ]

/-- At a joint, a nonzero component of a loop logarithm in the cutoff degree
gives an outgoing wall. The loop may cross only walls containing the joint.
Its linear terms in the specified degree must come from full hyperplanes.
The new label has the negative component as its logarithm at birth, and its
normal agrees with the swept joint orientation. -/
theorem exists_cooriented_sweep_of_joint_loop {k : ℕ} (σ : OrientedCell h 2)
    {x : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x x)
    (hcross : ∀ S ∈ p.signedCrossingEvents ν[D,k], ∀ a ∈ S, σ.carrier ⊆ D.levelSupport k a.1)
    {n : Γ} (hn : d.degree n = k)
    (hfull : ∀ j : D.active k,
      homogeneousComponent G[k] n (log[k] (projection k (D.wall j).label)) ≠ 0 →
      ∃ b, D.levelSupport k j = {v | ν[D,k] j v = b})
    (hc : homogeneousComponent G[k] n (log[k] (D.levelPathProduct k p)) ≠ 0) :
    ∃ (ht : i (ρ n) ∉ (affineSpan ℝ σ.carrier).direction) (W : DirectedWall (d := d) h H),
      W.support = (σ.sweep (ρ n) ht).carrier ∧
      (∀ v : V, SignType.sign (h.realCharacter W.normal v) =
        (σ.sweep (ρ n) ht).orientation.evalSign (fun _ : Fin 1 => v)) ∧
      n ∈ W.ray.rayDegrees ∧ W.Outgoing ∧ W.HasPureBirthLog k ∧
      log[k] (projection k W.label) = -homogeneousComponent G[k] n
        (log[k] (D.levelPathProduct k p)) := by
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

local notation "c[" D "," p "," j "," n "]" =>
  (homogeneousComponent G[k + 1] n (log[k + 1] (DirectedDiagram.levelPathProduct D (k + 1) (p j))))

/-- The indices of the swept correction family are the joint and degree pairs
with a nonzero meridian logarithm component. -/
abbrev JointCorrectionIndex :=
  Σ n : d.cutoff (k + 1), {j : J // c[D,p,j,n.val] ≠ 0}

/-- Only finitely many joints and actual degrees can contribute correction walls. -/
instance [Finite J] : Finite (D.JointCorrectionIndex p) :=
  inferInstanceAs (Finite (Σ n : d.cutoff (k + 1), {j : J // c[D,p,j,n.val] ≠ 0}))

/-- A swept correction family has one oriented, outgoing wall with a pure birth label
for each nonzero homogeneous component of the given joint loop logarithms. -/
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
  /-- The actual degree lies on the supported ray of the wall. -/
  mem_rayDegrees (a : D.JointCorrectionIndex p) : a.1.val ∈ (diagram.wall a).ray.rayDegrees
  /-- Every wall leaves its joint in the outgoing direction. -/
  outgoing (a : D.JointCorrectionIndex p) : (diagram.wall a).Outgoing
  /-- Every label is born at the correction order. -/
  hasPureBirthLog (a : D.JointCorrectionIndex p) : (diagram.wall a).HasPureBirthLog (k + 1)
  /-- At birth the wall logarithm is the negative of its meridian component. -/
  log_projection (a : D.JointCorrectionIndex p) :
    log[k + 1] (projection (k + 1) (diagram.wall a).label) = -c[D,p,a.2.val,a.1.val]

variable {D p} in
/-- Every wall in the correction diagram first becomes active at order `k + 1`. -/
theorem JointSweepCorrection.mem_active {σ : J → OrientedCell h 2}
    (E : D.JointSweepCorrection p σ) (a : D.JointCorrectionIndex p) (l : ℕ) :
    a ∈ E.diagram.active l ↔ k + 1 ≤ l := by
  rw [DirectedDiagram.mem_active]
  exact (not_congr (E.hasPureBirthLog a).projection_eq_one_iff).trans not_lt

/-- For a finite family of oriented joints with isolating loops, construct one
cooriented swept wall per nonzero homogeneous obstruction component. Initial walls
are full hyperplanes and all other active walls have pure birth logarithms below
the correction order. -/
theorem nonempty_jointSweepCorrection [Finite J] [Module.Free ℤ Γ]
    (hk : D.IsLevelConsistent k) (σ : J → OrientedCell h 2)
    (hcross : ∀ j S, S ∈ (p j).signedCrossingEvents ν[D,k + 1] →
      ∀ a ∈ S, (σ j).carrier ⊆ D.levelSupport (k + 1) a.1)
    (initial : Set ι)
    (hfull : ∀ j ∈ initial, ∃ b, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (hpure : ∀ j : D.active (k + 1), j.val ∉ initial → ∃ b ≤ k, (D.wall j).HasPureBirthLog b) :
    Nonempty (D.JointSweepCorrection p σ) := by
  classical
  have hpure' (j : D.active (k + 1)) (hj : j.val ∉ initial) :
      ∃ m : Γ, d.degree m < ((k + 1 : ℕ) : ℤ) ∧
        ∃ v ∈ ℒ m, (D.wall j).label = d.expToCompletion ℒℚ v := by
    obtain ⟨b, hb, hw⟩ := hpure j hj
    obtain ⟨m, _, hm, v, hv, _, hl⟩ := ((D.wall j).hasPureBirthLog_iff b).mp hw
    exact ⟨m, by omega, v, hv, hl⟩
  have hw (a : D.JointCorrectionIndex p) :=
    let hd :=
      D.degree_eq_succ_of_homogeneousComponent_log_levelPathProduct_ne_zero hk _ a.2.property
    D.exists_cooriented_sweep_of_joint_loop (σ a.2.val) (p a.2.val) (hcross a.2.val) hd
      (fun _ => D.exists_levelSupport_eq_levelSet_of_homogeneousComponent_ne_zero
        initial hfull hpure' hd)
      a.2.property
  choose ht W hs ho hr hout hb hl using hw
  refine ⟨⟨ofFinite W, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [ofFinite_wall] using hs
  · simpa only [ofFinite_wall] using ho
  · simpa only [ofFinite_wall] using hr
  · simpa only [ofFinite_wall] using hout
  · simpa only [ofFinite_wall] using hb
  · simpa only [ofFinite_wall] using hl

section Cochain

open PolyhedralCochain

variable [Fintype J] (σ : J → OrientedCell h 2)

/-- The oriented joint cochain with coefficients given by the loop logarithms.
For positive meridians in the chosen orientations, these coefficients are the
joint obstructions. -/
def jointLoopCochain : PolyhedralCochain ℚ h (d.truncatedLie ℒℚ (k + 1)) 2 :=
  ∑ j, PolyhedralCochain.mk (σ j) (log[k + 1] (D.levelPathProduct (k + 1) (p j)))

/-- The joint cochain is the sum of its oriented joint generators. -/
theorem jointLoopCochain_def :
    D.jointLoopCochain p σ =
      ∑ j, PolyhedralCochain.mk (σ j) (log[k + 1] (D.levelPathProduct (k + 1) (p j))) := (rfl)

namespace JointSweepCorrection

variable {D p σ} (E : D.JointSweepCorrection p σ)

open Classical in
/-- The codimension-one cochain represented by the correction walls with
their swept orientations and their logarithms at the correction order. -/
def cochain : PolyhedralCochain ℚ h (d.truncatedLie ℒℚ (k + 1)) 1 :=
  ∑ a : D.JointCorrectionIndex p,
    PolyhedralCochain.mk ((σ a.2.val).sweep (ρ a.1.val) (E.transverse a))
      (log[k + 1] (projection (k + 1) (E.diagram.wall a).label))

open Classical in
/-- The correction cochain is the sum of the oriented swept wall logarithms. -/
theorem cochain_def :
    E.cochain = ∑ a : D.JointCorrectionIndex p,
      PolyhedralCochain.mk ((σ a.2.val).sweep (ρ a.1.val) (E.transverse a))
        (log[k + 1] (projection (k + 1) (E.diagram.wall a).label)) := (rfl)

open Classical in
private theorem coboundary_sum_sweep_degree (n : d.cutoff (k + 1))
    (hclosed : coboundary (D.jointLoopCochain p σ) = 0) :
    coboundary (∑ j : {j : J // c[D,p,j,n.val] ≠ 0},
      PolyhedralCochain.mk (R := ℚ) ((σ j.val).sweep (ρ n.val) (E.transverse ⟨n, j⟩))
        (log[k + 1] (projection (k + 1) (E.diagram.wall ⟨n, j⟩).label))) =
        ∑ j : J, PolyhedralCochain.mk (R := ℚ) (σ j) c[D,p,j,n.val] := by
  have hsum :
      (∑ j : {j : J // c[D,p,j,n.val] ≠ 0}, PolyhedralCochain.mk (R := ℚ) (σ j.val)
        c[D,p,j.val,n.val]) = ∑ j : J, PolyhedralCochain.mk (σ j) c[D,p,j,n.val] := by
    let nz := fun j : J => c[D,p,j,n.val] ≠ 0
    rw [← Finset.sum_subtype (p := nz) (Finset.univ.filter nz)
      (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun j => PolyhedralCochain.mk (R := ℚ) (σ j) c[D,p,j,n.val])]
    exact Finset.sum_filter_of_ne (by
      intro j _ hj he
      simp only [he, map_zero, ne_self_iff_false] at hj)
  have hc := congrArg (map (h := h) (homogeneousComponent G[k + 1] n.val)) hclosed
  rw [map_coboundary, D.jointLoopCochain_def, map_sum, map_zero] at hc
  simp only [map_mk] at hc
  have hb := ofFinsupp_coboundaryPresentation_sum_sweep_of_eq_zero (R := ℚ) (k := 1)
    (ρ n.val) (fun j : {j : J // c[D,p,j,n.val] ≠ 0} => σ j.val)
    (fun j => E.transverse ⟨n, j⟩) (fun j => c[D,p,j.val,n.val]) (by
      rw [← coboundary_ofFinsupp, map_sum]
      simpa only [ofFinsupp_single, hsum] using hc)
  simp only [← coboundary_ofFinsupp, map_sum, ofFinsupp_single, hsum] at hb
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
  congr 1
  let z := log[k + 1] (D.levelPathProduct (k + 1) (p j))
  let s := (d.finite_cutoff (k + 1)).toFinset
  rw [← Finset.sum_subtype s (fun n => (d.finite_cutoff (k + 1)).mem_toFinset)
    (fun n => homogeneousComponent G[k + 1] n z)]
  simp only [homogeneousComponent_apply]
  calc
    _ = ∑ n ∈ (DirectSum.decompose G[k + 1] z).support,
        (DirectSum.decompose G[k + 1] z n : d.truncatedLie ℒℚ (k + 1)) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro n hn
        rw [Set.Finite.mem_toFinset]
        have hn' := (DFinsupp.mem_support_toFun _ _).mp hn
        exact (d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒℚ (by
          intro he
          have hm := homogeneousComponent_mem G[k + 1] n z
          rw [he, Submodule.mem_bot, homogeneousComponent_apply] at hm
          exact hn' (Subtype.ext hm))).1
      · intro n _ hn
        rw [DFinsupp.notMem_support_iff.mp hn, ZeroMemClass.coe_zero]
    _ = _ := DirectSum.sum_support_decompose G[k + 1] z

end JointSweepCorrection

end Cochain

end TauCeti.DirectedDiagram
