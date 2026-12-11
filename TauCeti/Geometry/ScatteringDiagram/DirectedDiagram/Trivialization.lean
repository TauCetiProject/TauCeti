/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Adapted
public import TauCeti.Geometry.ScatteringDiagram.Path.Meridian
public import Mathlib.GroupTheory.Subgroup.Center
import TauCeti.Analysis.Normed.Affine.Generic

/-!
# Chamber trivializations of directed scattering diagrams

If the diagram is consistent at order `k`, transport from a base point descends to
the chambers of any adapted complex at order `k + 1`. Its chamber values lift to
the higher BCH group and the lift at the base chamber can be chosen to be the
identity. Inserting the lifts at a path's endpoints gives an element of the
central truncation kernel. These elements multiply under concatenation and
recover the original product on a loop. Their logarithms take values in the
successive Lie truncation kernel and add under concatenation. Both are unchanged by subdividing
the path, and an admissible segment crossing no wall of the complex has zero logarithmic defect.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Trivialization.lean`
in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author Codex.
See also Gross–Hacking–Keel–Kontsevich, [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2),
Construction C.1.
-/

public section

open Set

namespace TauCeti.DirectedDiagram

noncomputable section

universe u

variable {Γ : Type} {Λ R V : Type*} {L : Type u} {ι : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  {D : DirectedDiagram (d := d) h H ι} {C : FinitePolyhedralComplex h} {k : ℕ}

variable (A : D.IsAdapted (k + 1) C)

/-- A normalized choice of lifts to order `k + 1` of the order-`k` transport
from a base point to each chamber of an adapted complex. -/
@[ext]
structure ChamberTrivialization where
  /-- The base point of transport, off all adapted walls. -/
  base : WallComplement (fun Q : C.walls => (Q : Set V))
  /-- The lift on each chamber, including the chambers of the extra cuts. -/
  lift : C.cellsOfCodimension 0 →
    BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) (k + 1))
  /-- The base chamber has identity lift. -/
  lift_base : lift (A.chamber base) = 1
  /-- Lower-order transport carries the source lift's projection to the target lift's projection. -/
  map_pathProduct_mul_lift {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
      (p : AdmissiblePLPath x y) :
    BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) (Nat.le_succ k) (A.pathProduct p) *
      BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) (Nat.le_succ k)
        (lift (A.chamber x)) =
    BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) (Nat.le_succ k)
      (lift (A.chamber y))

private theorem exists_chamber_lift (hk : D.IsLevelConsistent k)
    (b : WallComplement (fun Q : C.walls => (Q : Set V)))
    (q : ∀ x, AdmissiblePLPath b x) (P : C.cellsOfCodimension 0) :
    ∃ g : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) (k + 1)),
      (P = A.chamber b → g = 1) ∧
      ∀ {x : WallComplement (fun Q : C.walls => (Q : Set V))} (p : AdmissiblePLPath b x),
        A.chamber x = P →
        BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) (Nat.le_succ k) g =
          BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) (Nat.le_succ k)
            (A.pathProduct p) := by
  classical
  by_cases hbP : P = A.chamber b
  · refine ⟨1, fun _ => rfl, fun p hp => ?_⟩
    obtain ⟨e, he⟩ := A.exists_segment_pathProduct_eq_one_of_chamber_eq (hp.trans hbP).symm
    rw [← A.truncationMap_pathProduct_eq (Nat.le_succ k) hk e.toPath p, he]
  · obtain ⟨v, hv⟩ := C.interior_nonempty_of_mem_cellsOfCodimension_zero P.property
    let y := C.interiorVertex P ⟨v, hv⟩
    have hy : A.chamber y = P := A.chamber_interiorVertex P ⟨v, hv⟩
    refine ⟨A.pathProduct (q y), fun hP => (hbP hP).elim, fun p hp => ?_⟩
    obtain ⟨e, he⟩ := A.exists_segment_pathProduct_eq_one_of_chamber_eq (hy.trans hp.symm)
    have hcomp := A.truncationMap_pathProduct_eq (Nat.le_succ k) hk ((q y).comp e.toPath) p
    simpa only [IsAdapted.pathProduct_comp, he, one_mul] using hcomp

/-- On any adapted complex and for any allowed base point, consistency at the
previous order gives a normalized chamber trivialization. -/
theorem IsAdapted.exists_chamberTrivialization (hk : D.IsLevelConsistent k)
    (b : WallComplement (fun Q : C.walls => (Q : Set V))) :
    ∃ T : ChamberTrivialization A, T.base = b := by
  let := h.finiteDimensional
  have hpath (x : WallComplement (fun Q : C.walls => (Q : Set V))) : ∃ p : AdmissiblePLPath b x,
      p.length = 2 :=
    AdmissiblePLPath.exists_length_eq_two
      (fun Q : C.walls => C.isConvexPolyhedron (FinitePolyhedralComplex.mem_cellsOfCodimension.mp
        Q.property).1)
      (fun Q : C.walls => (FinitePolyhedralComplex.mem_cellsOfCodimension.mp Q.property).2) b x
  choose q _ using hpath
  choose t ht using fun P => exists_chamber_lift A hk b q P
  refine ⟨⟨b, t, (ht _).1 rfl, ?_⟩, rfl⟩
  intro x y p
  have he := (ht (A.chamber y)).2 ((q x).comp p) rfl
  rw [IsAdapted.pathProduct_comp, map_mul, ← (ht (A.chamber x)).2 (q x) rfl] at he
  exact he.symm

/-- A diagram consistent at order `k` admits a chamber trivialization at order
`k + 1` on its ambient subdivision. -/
theorem exists_chamberTrivialization (D : DirectedDiagram (d := d) h H ι)
    (hk : D.IsLevelConsistent k) :
    Nonempty (ChamberTrivialization (D.isAdapted_adaptedComplex (k + 1))) := by
  let := h.finiteDimensional
  let C := D.adaptedComplex (k + 1)
  obtain ⟨x, _, hx⟩ := AffineSubspace.exists_mem_open_genericLocus
    (fun Q : C.walls => affineSpan ℝ (Q : Set V))
    (fun Q => (affineSpan ℝ (Q : Set V)).ne_top_of_finrank_direction_add_one_eq
      (FinitePolyhedralComplex.mem_cellsOfCodimension.mp Q.property).2) isOpen_univ
    Set.univ_nonempty
  let b : WallComplement (fun Q : C.walls => (Q : Set V)) :=
    ⟨x, fun Q hQ => hx Q (subset_affineSpan ℝ _ hQ)⟩
  obtain ⟨T, -⟩ := (D.isAdapted_adaptedComplex (k + 1)).exists_chamberTrivialization hk b
  exact ⟨T⟩

namespace ChamberTrivialization

open TauCeti.BCHGroup TauCeti.CompletedGroup

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "K" => LieHom.ker (PositiveDegrees.truncationMap d ℒℚ (Nat.le_succ k))

variable {A} (T : ChamberTrivialization A)

/-- The projection of a chamber lift is the projected product of any path from the base. -/
theorem map_lift {x : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath T.base x) :
    BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) (Nat.le_succ k)
        (T.lift (A.chamber x)) =
      BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) (Nat.le_succ k)
        (A.pathProduct p) := by
  simpa only [T.lift_base, map_one, mul_one] using (T.map_pathProduct_mul_lift p).symm

/-- A chamber trivialization places the corrected path product in the kernel of
the transition to the preceding order. -/
def pathDefect {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    (BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) (Nat.le_succ k)).ker := by
  refine ⟨(T.lift (A.chamber y))⁻¹ * A.pathProduct p * T.lift (A.chamber x), ?_⟩
  simp only [MonoidHom.mem_ker, map_mul, map_inv, mul_assoc, T.map_pathProduct_mul_lift p,
    inv_mul_cancel]

/-- The path defect inserts the lifts of the two endpoint chambers. -/
@[simp]
theorem coe_pathDefect {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    (T.pathDefect p : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) (k + 1))) =
      (T.lift (A.chamber y))⁻¹ * A.pathProduct p * T.lift (A.chamber x) := (rfl)

/-- Concatenation cancels the middle chamber lift, with the later defect on the left. -/
@[simp]
theorem pathDefect_comp {x y z : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    T.pathDefect (p.comp q) = T.pathDefect q * T.pathDefect p := by
  apply Subtype.ext
  simp only [coe_pathDefect, Subgroup.coe_mul, IsAdapted.pathProduct_comp]
  group

/-- Reversing a path inverts its defect. -/
@[simp]
theorem pathDefect_reverse {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) : T.pathDefect p.reverse = (T.pathDefect p)⁻¹ := by
  apply Subtype.ext
  simp only [coe_pathDefect, Subgroup.coe_inv, IsAdapted.pathProduct_reverse]
  group

/-- The logarithm of the path defect is central in the order-`k + 1` Lie algebra. -/
theorem log_pathDefect_mem_center {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    BCHGroup.log (T.pathDefect p : BCHGroup
      (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) (k + 1))) ∈
      LieAlgebra.center ℚ (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) (k + 1)) := by
  apply d.ker_truncationMap_succ_le_center _ k
  rw [LieHom.mem_ker, ← BCHGroup.log_truncationMap,
    MonoidHom.mem_ker.mp (T.pathDefect p).property, BCHGroup.log_one]

/-- The corrected path product belongs to the center of the higher BCH group. -/
theorem coe_pathDefect_mem_center {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    (T.pathDefect p : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) (k + 1))) ∈
      Subgroup.center _ := by
  refine Subgroup.mem_center_iff.mpr fun g => ?_
  have hlie := (LieModule.mem_maxTrivSubmodule ℚ _ _ _).mp
    (T.log_pathDefect_mem_center p) (BCHGroup.log g)
  simpa only [BCHGroup.exp_log] using (BCHGroup.commute_exp_of_lie_eq_zero hlie).eq

/-- On a loop the endpoint lift conjugates a central element, so the defect
equals the original product even away from the base chamber. -/
theorem coe_pathDefect_loop {x : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x x) :
    (T.pathDefect p : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) (k + 1))) =
      A.pathProduct p := by
  have hc := Subgroup.mem_center_iff.mp (T.coe_pathDefect_mem_center p) (T.lift (A.chamber x))
  have hprod : A.pathProduct p =
      (T.pathDefect p : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) (k + 1))) *
        T.lift (A.chamber x) * (T.lift (A.chamber x))⁻¹ := by
    rw [← hc, coe_pathDefect]
    group
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using hprod.symm

/-- The empty path has identity defect. -/
@[simp]
theorem pathDefect_nil (x : WallComplement (fun Q : C.walls => (Q : Set V))) :
    T.pathDefect (Quiver.Path.nil : AdmissiblePLPath x x) = 1 := by
  apply Subtype.ext
  simp only [coe_pathDefect_loop, IsAdapted.pathProduct_nil, Subgroup.coe_one]

/-- Subdividing an admissible path preserves its chamber-trivialized path defect. -/
theorem pathDefect_eq_of_isSubdivision {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    T.pathDefect q = T.pathDefect p := by
  apply Subtype.ext
  simp only [coe_pathDefect, A.pathProduct_eq_of_isSubdivision hpq]

/-- The logarithm, in the central Lie kernel, of the path product gauged by the endpoint
chamber lifts. -/
def logPathDefect {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) : K :=
  ⟨log (T.pathDefect p : BCHGroup (d.truncatedLie ℒℚ (k + 1))),
    (mem_ker_truncationMap_iff d ℒℚ (Nat.le_succ k)).mp (T.pathDefect p).property⟩

/-- The coefficient is the logarithm of the path product gauged by the endpoint lifts. -/
@[simp]
theorem coe_logPathDefect {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) :
    (T.logPathDefect p : d.truncatedLie ℒℚ (k + 1)) =
      log ((T.lift (A.chamber y))⁻¹ * A.pathProduct p * T.lift (A.chamber x)) := by
  rw [logPathDefect, Subtype.coe_mk, coe_pathDefect]

/-- The empty path has zero logarithmic defect. -/
@[simp]
theorem logPathDefect_nil (x : WallComplement (fun Q : C.walls => (Q : Set V))) :
    T.logPathDefect (Quiver.Path.nil : AdmissiblePLPath x x) = 0 := by
  apply Subtype.ext
  simp only [logPathDefect, pathDefect_nil, Subgroup.coe_one, log_one, LieSubmodule.coe_zero]

/-- Logarithmic defects add under concatenation, since the successive kernel is central. -/
@[simp]
theorem logPathDefect_comp {x y z : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    T.logPathDefect (p.comp q) = T.logPathDefect p + T.logPathDefect q := by
  apply Subtype.ext
  simp only [logPathDefect, pathDefect_comp, Subgroup.coe_mul, LieSubmodule.coe_add]
  rw [log_mul_of_right_mem_truncationMap_ker_succ d ℒℚ k _ (T.pathDefect p).property, add_comm]

/-- The coerced logarithmic defect of a loop equals the logarithm of its
original path product. -/
theorem coe_logPathDefect_loop {x : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x x) :
    (T.logPathDefect p : d.truncatedLie ℒℚ (k + 1)) = log (A.pathProduct p) := by
  rw [logPathDefect, Subtype.coe_mk, coe_pathDefect_loop]

/-- Reversing a path negates the logarithmic defect. -/
@[simp]
theorem logPathDefect_reverse {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) : T.logPathDefect p.reverse = -T.logPathDefect p := by
  apply Subtype.ext
  simp only [logPathDefect, pathDefect_reverse, Subgroup.coe_inv, log_inv, LieSubmodule.coe_neg]

/-- Subdividing an admissible path preserves its logarithmic chamber defect. -/
theorem logPathDefect_eq_of_isSubdivision {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    T.logPathDefect q = T.logPathDefect p := by
  apply Subtype.ext
  simp only [coe_logPathDefect, A.pathProduct_eq_of_isSubdivision hpq]

open WallComplement in
/-- An admissible segment crossing no wall of the adapted complex stays in one chamber
and has zero logarithmic defect. -/
theorem logPathDefect_toPath_eq_zero_of_crossings_eq_empty
    {x y : WallComplement (fun Q : C.walls => (Q : Set V))} (e : x ⟶ y)
    (he : crossings x y = ∅) : T.logPathDefect e.toPath = 0 := by
  have hmiss : ∀ z ∈ segment ℝ x.val y.val, ∀ Q ∈ C.walls, z ∉ Q := by
    rintro z hz Q hQ hzQ
    obtain ⟨t, ht, rfl⟩ := segment_eq_image_lineMap ℝ x.val y.val ▸ hz
    have hmem : (⟨Q, hQ⟩, t) ∈ crossings x y := (mem_crossings x y ⟨Q, hQ⟩ t).mpr ⟨ht, hzQ⟩
    simp [he] at hmem
  have hchamber : A.chamber y = A.chamber x := by
    refine A.chamber_eq_of_mem_interior y (A.chamber x) ?_
    exact (C.subset_interior_of_isPreconnected_of_forall_notMem_walls (A.chamber x).property
      (convex_segment x.val y.val).isPreconnected hmiss
      ⟨x.val, left_mem_segment ℝ x.val y.val, A.mem_interior_chamber x⟩)
      (right_mem_segment ℝ x.val y.val)
  have hcross : crossings (A.pathPrefunctor.obj x) (A.pathPrefunctor.obj y) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨j, t⟩ hj
    obtain ⟨a, ha, -⟩ := (mem_crossings_wallCoverPrefunctor
      (fun j : D.active (k + 1) => (D.wall j).isConvexPolyhedron.isClosed)
      A.wallCover x y j t).mp hj
    simp [he] at ha
  have hprod : A.pathProduct e.toPath = 1 := by
    rw [A.pathProduct_def, Prefunctor.mapPath_toPath, D.levelPathProduct_def,
      Quiver.Path.wallPathProduct_toPath]
    exact segmentPathProduct_eq_one_of_crossings_eq_empty _ _ _ _ hcross
  apply Subtype.ext
  simp only [coe_logPathDefect, hchamber, hprod, mul_one, inv_mul_cancel, BCHGroup.log_one,
    LieSubmodule.coe_zero]

include T in
/-- A positively oriented meridian can be chosen arbitrarily small around a
joint. It encounters only active supports containing the joint, and its
uncorrected product lies in the central truncation kernel. -/
theorem exists_positive_isolating_joint_loop {J : Set V} (hJ : J ∈ C.joints)
    {p : V} (hp : p ∈ intrinsicInterior ℝ J) {U : Submodule ℝ V}
    (hU : IsCompl (affineSpan ℝ J).direction U)
    (o : Module.Ray ℝ (V [⋀^Fin 2]→ₗ[ℝ] ℝ)) (ho : o.IsConormal (affineSpan ℝ J).direction)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Affine.Triangle ℝ V) (x : WallComplement (fun Q : C.walls => (Q : Set V)))
      (γ : AdmissiblePLPath x x),
      0 < o.someVector (fun j : Fin 2 => s.points j.succ - s.points 0) ∧
      s.centroid = p ∧ vectorSpan ℝ (range s.points) = U ∧
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε ∧
      convexHull ℝ (range s.points) ∩ (C.codimensionGE 2).support = {p} ∧
      Disjoint (convexHull ℝ (range s.points)) (intrinsicFrontier ℝ J) ∧
      (∀ j : D.active (k + 1),
        (convexHull ℝ (range s.points) ∩ D.levelSupport (k + 1) j).Nonempty →
          J ⊆ D.levelSupport (k + 1) j) ∧
      γ.vertices.map WallComplement.val = [s.points 0, s.points 1, s.points 2, s.points 0] ∧
      A.pathProduct γ ∈
        (BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) (Nat.le_succ k)).ker := by
  obtain ⟨s, x, γ, hpos, hp', hplane, hball, hskeleton, hfront, _, hactive, hvert⟩ :=
    A.exists_positive_isolating_joint_loop hJ hp hU o ho hε
  exact ⟨s, x, γ, hpos, hp', hplane, hball, hskeleton, hfront, hactive, hvert,
    T.coe_pathDefect_loop γ ▸ (T.pathDefect γ).property⟩

end ChamberTrivialization

end
end TauCeti.DirectedDiagram
