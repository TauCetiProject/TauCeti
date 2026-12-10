/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Coorientation
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Trivialization
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Chambers
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.AffineSpace.Span
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Chamber-defect cochains of directed scattering diagrams

A chamber trivialization at the successor of a consistent order defines a central Lie
coefficient on each oriented wall cell. A positively oriented crossing reads this coefficient
as the logarithm of the transport with the endpoint lifts inserted. The coefficient is
independent of the choice of crossing segment and changes sign under reversal of the
coorientation, so the resulting cochain is independent of the chosen wall orientations.

The construction follows Mandel, *Scattering diagrams, theta functions, and refined tropical
curve counts*, proof of Theorem 2.6. It adapts the defect construction from
[Mei](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/ScatteringDiagram/DirectedDiagram/DefectCochain/Basic.lean)
(Apache-2.0, copyright 2026 Mei contributors, original author Codex).
-/

public section

open Set Filter Topology
open TauCeti.WallComplement TauCeti.BCHGroup TauCeti.CompletedGroup
  TauCeti.FinitePolyhedralComplex

namespace TauCeti.DirectedDiagram

noncomputable section

universe u

variable {Γ : Type} {Λ R V ι : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  {D : DirectedDiagram (d := d) h H ι} {C : FinitePolyhedralComplex h} {k : ℕ}

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "K" => LieHom.ker (PositiveDegrees.truncationMap d ℒℚ (Nat.le_succ k))

private theorem IsAdapted.mem_crossings_of_singleton
    (A : D.IsAdapted (k + 1) C)
    {Q : C.walls} {x y : WallComplement (fun W : C.walls => (W : Set V))}
    {t : ℝ} (ht : crossings x y = {(Q, t)}) (j : D.active (k + 1)) (s : ℝ) :
    (j, s) ∈ crossings (A.pathPrefunctor.obj x) (A.pathPrefunctor.obj y) ↔
      (Q : Set V) ⊆ D.levelSupport (k + 1) j ∧ s = t := by
  constructor
  · intro hj
    obtain ⟨W, hw, hsub, -⟩ :=
      (mem_crossings_wallCoverPrefunctor _ A.wallCover x y j s).mp hj
    have he := Prod.mk.inj (Set.mem_singleton_iff.mp (ht ▸ hw))
    exact ⟨he.1 ▸ hsub, he.2⟩
  · rintro ⟨hsub, hs⟩
    subst s
    have he := (mem_crossings x y Q t).mp (ht.symm ▸ mem_singleton _)
    apply (mem_crossings _ _ j t).mpr
    simpa only [wallCoverPrefunctor_obj_val] using And.intro he.1 (hsub he.2)

private theorem IsAdapted.pathProduct_toPath_eq_noncommProd_of_singleton
    (A : D.IsAdapted (k + 1) C)
    {Q : C.walls} {x y : WallComplement (fun W : C.walls => (W : Set V))}
    (e : x ⟶ y) {t : ℝ} (ht : crossings x y = {(Q, t)}) :
    let a := A.pathPrefunctor.obj x
    let b := A.pathPrefunctor.obj y
    A.pathProduct e.toPath =
      (crossingWalls a b t).noncommProd
        (fun j => projection (k + 1) (D.wall j).label ^
          crossingExponent (h.realCharacter (D.wall j).normal (y.val - x.val)))
        (crossingWalls_zpow_pairwise _ (D.commute_projection_of_affineSpan_eq (k + 1))
          (A.pathPrefunctor.map e) t _) := by
  rw [IsAdapted.pathProduct_def, Prefunctor.mapPath_toPath, levelPathProduct_def,
    Quiver.Path.wallPathProduct_toPath]
  rw [segmentPathProduct_eq_prod_of_crossingTimes _ _ _ _ [t] (by simp)]
  · simp only [List.reverse_singleton, List.map_singleton, List.prod_singleton,
      crossingEventProduct_eq_crossingWalls, wallCoverPrefunctor_obj_val]
    -- The products have identical factors, and their commutativity proofs are irrelevant.
    rfl
  · intro s hs
    obtain ⟨j, hj⟩ := (mem_orderedCrossingTimes _ _).mp hs
    exact List.mem_singleton.mpr ((A.mem_crossings_of_singleton ht j s).mp hj).2

private theorem IsAdapted.pathProduct_toPath_eq_of_positive_crossings
    (A : D.IsAdapted (k + 1) C) {Q : C.walls}
    {x y x' y' : WallComplement (fun W : C.walls => (W : Set V))}
    (e : x ⟶ y) (e' : x' ⟶ y') {t t' : ℝ}
    (ht : crossings x y = {(Q, t)}) (ht' : crossings x' y' = {(Q, t')})
    {ν : V →ₗ[ℝ] ℝ} (hν : ν.ker = (affineSpan ℝ (Q : Set V)).direction)
    (hv : 0 < ν (y.val - x.val)) (hv' : 0 < ν (y'.val - x'.val)) :
    A.pathProduct e.toPath = A.pathProduct e'.toPath := by
  let a := A.pathPrefunctor.obj x
  let b := A.pathPrefunctor.obj y
  let a' := A.pathPrefunctor.obj x'
  let b' := A.pathPrefunctor.obj y'
  have hs : crossingWalls a b t = crossingWalls a' b' t' := by
    ext j
    simp only [a, b, a', b', mem_crossingWalls,
      A.mem_crossings_of_singleton ht, A.mem_crossings_of_singleton ht', and_true]
  rw [A.pathProduct_toPath_eq_noncommProd_of_singleton e ht,
    A.pathProduct_toPath_eq_noncommProd_of_singleton e' ht']
  refine Finset.noncommProd_congr hs (fun j hj => ?_) _
  have hj' := (mem_crossingWalls _ _ _ _).mp hj
  have hsub := ((A.mem_crossings_of_singleton ht' j t').mp hj').1
  have hle : ν.ker ≤ (h.realCharacter (D.wall j).normal).ker := by
    rw [hν, ← (D.wall j).direction_support]
    exact AffineSubspace.direction_le (affineSpan_mono ℝ hsub)
  obtain ⟨c, hcν⟩ :=
    Submodule.mem_span_singleton.mp (Module.Dual.mem_span_singleton_of_ker_le_ker hle)
  have hexponent : crossingExponent (c * ν (y.val - x.val)) =
      crossingExponent (c * ν (y'.val - x'.val)) :=
    if_congr ((mul_pos_iff_of_pos_right hv).trans (mul_pos_iff_of_pos_right hv').symm) rfl rfl
  simp only [← hcν, LinearMap.smul_apply, smul_eq_mul]
  exact congrArg (fun n : ℤ => projection (k + 1) (D.wall j).label ^ n) hexponent

namespace ChamberTrivialization

variable {A : D.IsAdapted (k + 1) C} (T : ChamberTrivialization A)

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

/-- Logarithmic defects add under concatenation, since the successive kernel is central. -/
@[simp]
theorem logPathDefect_comp {x y z : WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    T.logPathDefect (p.comp q) = T.logPathDefect p + T.logPathDefect q := by
  apply Subtype.ext
  simp only [logPathDefect, pathDefect_comp, Subgroup.coe_mul, LieSubmodule.coe_add]
  rw [log_mul_of_right_mem_truncationMap_ker_succ d ℒℚ k _ (T.pathDefect p).property, add_comm]

/-- On a loop the logarithmic defect evaluates the uncorrected product. -/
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

private theorem exists_positive_wall_segment (Q : C.walls) {ν : V →ₗ[ℝ] ℝ}
    (hν : ν.ker = (affineSpan ℝ (Q : Set V)).direction) :
    ∃ (x y : WallComplement (fun Q : C.walls => (Q : Set V))) (_ : x ⟶ y) (t : ℝ),
      crossings x y = {(Q, t)} ∧ 0 < ν (y.val - x.val) := by
  let := h.finiteDimensional
  have hQc := (mem_cellsOfCodimension.mp Q.property).1
  obtain ⟨p, hp⟩ := (C.nonempty _ hQc).intrinsicInterior (C.isConvexPolyhedron hQc).convex
  have hne : ν ≠ 0 := by
    intro he
    have hd := (mem_cellsOfCodimension.mp Q.property).2
    rw [← hν, he, LinearMap.ker_zero, finrank_top] at hd
    omega
  obtain ⟨v, hv⟩ := (LinearMap.surjective_iff_ne_zero.mpr hne) 1
  obtain ⟨_, x, y, e, -, -, hx, hy, ht⟩ :=
    (C.eventually_exists_positive_crossing hp hν (hv ▸ zero_lt_one)).exists
  refine ⟨x, y, e, 1 / 2, ht, ?_⟩
  rw [map_sub] at hx hy ⊢
  linarith

private theorem crossing_value_between_endpoints
    {x y : WallComplement (fun W : C.walls => (W : Set V))} {Q : C.walls} {t : ℝ}
    (ht : (Q, t) ∈ crossings x y) (ν : V →ₗ[ℝ] ℝ) (hv : 0 < ν (y.val - x.val)) :
    ν x.val < ν (AffineMap.lineMap x.val y.val t) ∧
      ν (AffineMap.lineMap x.val y.val t) < ν y.val := by
  have htI := mem_Ioo_of_mem_crossings ht
  have hxy : ν x.val < ν y.val := sub_pos.mp (by simpa only [map_sub] using hv)
  have hvalue : ν (AffineMap.lineMap x.val y.val t) = AffineMap.lineMap (ν x.val) (ν y.val) t :=
    ν.toAffineMap.apply_lineMap _ _ _
  rw [hvalue]
  exact ⟨(left_lt_lineMap_iff_lt htI.1).mpr hxy, (lineMap_lt_right_iff_lt htI.2).mpr hxy⟩

private theorem chamber_eq_of_positive_crossings
    {x y x' y' : WallComplement (fun W : C.walls => (W : Set V))}
    (e : x ⟶ y) (e' : x' ⟶ y') {Q : C.walls} {t t' : ℝ}
    (ht : crossings x y = {(Q, t)}) (ht' : crossings x' y' = {(Q, t')})
    {ν : V →ₗ[ℝ] ℝ} (hν : ν.ker = (affineSpan ℝ (Q : Set V)).direction)
    (hv : 0 < ν (y.val - x.val)) (hv' : 0 < ν (y'.val - x'.val)) :
    A.chamber x = A.chamber x' ∧ A.chamber y = A.chamber y' := by
  have ⟨hxs, hys⟩ := C.wall_subset_of_crossings_eq_singleton A.support_eq_univ
    (A.mem_interior_chamber x) (A.mem_interior_chamber y) e ht
  have ⟨hxs', hys'⟩ := C.wall_subset_of_crossings_eq_singleton A.support_eq_univ
    (A.mem_interior_chamber x') (A.mem_interior_chamber y') e' ht'
  have hc := ht.symm ▸ mem_singleton (Q, t)
  have hc' := ht'.symm ▸ mem_singleton (Q, t')
  have hp := (mem_crossings x y Q t).mp hc |>.2
  have hq := (mem_crossings x' y' Q t').mp hc' |>.2
  have hpq := ν.apply_eq_of_direction_le_ker hν.ge hp hq
  have ⟨hx, hy⟩ := crossing_value_between_endpoints hc ν hv
  have ⟨hx', hy'⟩ := crossing_value_between_endpoints hc' ν hv'
  refine ⟨Subtype.ext (C.eq_of_wall_subset_of_pos A.support_eq_univ Q.property
    (A.chamber x).property (A.chamber x').property hxs hxs' hp
    (A.mem_interior_chamber x) (A.mem_interior_chamber x')
    ((LinearMap.ker_neg ν).trans hν) ?_ ?_),
    Subtype.ext (C.eq_of_wall_subset_of_pos A.support_eq_univ Q.property
      (A.chamber y).property (A.chamber y').property hys hys' hp
      (A.mem_interior_chamber y) (A.mem_interior_chamber y') hν ?_ ?_)⟩
  all_goals simp only [LinearMap.neg_apply, map_sub]; linarith

private theorem logPathDefect_eq_of_positive_crossings
    {x y x' y' : WallComplement (fun W : C.walls => (W : Set V))}
    (e : x ⟶ y) (e' : x' ⟶ y') {Q : C.walls} {t t' : ℝ}
    (ht : crossings x y = {(Q, t)}) (ht' : crossings x' y' = {(Q, t')})
    {ν : V →ₗ[ℝ] ℝ} (hν : ν.ker = (affineSpan ℝ (Q : Set V)).direction)
    (hv : 0 < ν (y.val - x.val)) (hv' : 0 < ν (y'.val - x'.val)) :
    T.logPathDefect e.toPath = T.logPathDefect e'.toPath := by
  obtain ⟨hx, hy⟩ := chamber_eq_of_positive_crossings (A := A) e e' ht ht' hν hv hv'
  exact Subtype.ext (by
    simp only [coe_logPathDefect, hx, hy, A.pathProduct_toPath_eq_of_positive_crossings e e'
      ht ht' hν hv hv'])

private theorem exists_wallDefect (Q : C.walls) (σ : OrientedCell h 1)
    (hσ : σ.carrier = (Q : Set V)) :
    ∃ c : K, ∀ {x y : WallComplement (fun W : C.walls => (W : Set V))}
      (e : x ⟶ y) {t : ℝ}, crossings x y = {(Q, t)} →
      σ.orientation.evalSign (fun _ : Fin 1 => y.val - x.val) = 1 →
      T.logPathDefect e.toPath = c := by
  obtain ⟨m, -, hm, hsign⟩ := σ.exists_ker_realCharacter_eq_direction_and_sign_eq_evalSign
  rw [hσ] at hm
  obtain ⟨x, y, e, _, ht, hv⟩ := exists_positive_wall_segment Q hm
  refine ⟨T.logPathDefect e.toPath, ?_⟩
  intro x' y' e' t' ht' ho
  apply T.logPathDefect_eq_of_positive_crossings e' e ht' ht hm _ hv
  exact sign_eq_one_iff.mp ((hsign _).trans ho)

/-- The logarithmic defect of transport across a wall cell toward its positive side. -/
def wallDefect (Q : C.walls) (σ : OrientedCell h 1)
    (hσ : σ.carrier = (Q : Set V)) : K :=
  (T.exists_wallDefect Q σ hσ).choose

/-- Any positive segment crossing exactly this wall reads its defect coefficient. -/
theorem logPathDefect_toPath_of_positive_crossing (Q : C.walls) (σ : OrientedCell h 1)
    (hσ : σ.carrier = (Q : Set V)) {x y : WallComplement (fun W : C.walls => (W : Set V))}
    (e : x ⟶ y) {t : ℝ} (ht : crossings x y = {(Q, t)})
    (hs : σ.orientation.evalSign (fun _ : Fin 1 => y.val - x.val) = 1) :
    T.logPathDefect e.toPath = T.wallDefect Q σ hσ :=
  (T.exists_wallDefect Q σ hσ).choose_spec e ht hs

/-- Reversing a wall's orientation negates its chamber defect. -/
@[simp]
theorem wallDefect_reverse (Q : C.walls) (σ : OrientedCell h 1)
    (hσ : σ.carrier = (Q : Set V)) :
    T.wallDefect Q σ.reverse (σ.reverse_carrier.trans hσ) = -T.wallDefect Q σ hσ := by
  obtain ⟨m, -, hm, hsign⟩ := σ.exists_ker_realCharacter_eq_direction_and_sign_eq_evalSign
  rw [hσ] at hm
  obtain ⟨x, y, e, t, ht, hv⟩ := exists_positive_wall_segment Q hm
  have hs := (hsign (y.val - x.val)).symm.trans (sign_pos hv)
  have ht' : crossings y x = {(Q, 1 - t)} := by
    rw [crossings_swap, ht, image_singleton]
  have hs' : σ.reverse.orientation.evalSign (fun _ : Fin 1 => x.val - y.val) = 1 := by
    rw [OrientedCell.reverse_orientation, Module.Ray.evalSign_neg, ← hsign,
      ← neg_sub (y.val), map_neg, Left.sign_neg, sign_pos hv, neg_neg]
  rw [← T.logPathDefect_toPath_of_positive_crossing Q σ hσ e ht hs,
    ← T.logPathDefect_toPath_of_positive_crossing Q σ.reverse _ (Quiver.reverse e) ht' hs',
    ← Quiver.Path.reverse_toPath, logPathDefect_reverse]

/-- A single transverse crossing pairs the oriented wall defect with the sign
of the normal velocity. -/
theorem logPathDefect_toPath_of_singleton_crossing (Q : C.walls) (σ : OrientedCell h 1)
    (hσ : σ.carrier = (Q : Set V)) {x y : WallComplement (fun W : C.walls => (W : Set V))}
    (e : x ⟶ y) {t : ℝ} (ht : crossings x y = {(Q, t)}) :
    T.logPathDefect e.toPath =
      (σ.orientation.evalSign (fun _ : Fin 1 => y.val - x.val) : ℤ) • T.wallDefect Q σ hσ := by
  obtain ⟨m, -, hm, hsign⟩ := σ.exists_ker_realCharacter_eq_direction_and_sign_eq_evalSign
  have hc : (Q, t) ∈ crossings x y := ht.symm ▸ mem_singleton _
  have hn : h.realCharacter m (y.val - x.val) ≠ 0 := by
    intro hz
    exact e.down.transverse Q ⟨t, (mem_crossings x y Q t).mp hc⟩
      (hσ ▸ hm ▸ LinearMap.mem_ker.mpr hz)
  rcases lt_or_gt_of_ne hn with hn | hp
  · have hs : σ.orientation.evalSign (fun _ : Fin 1 => y.val - x.val) = -1 :=
      (hsign _).symm.trans (sign_neg hn)
    have hs' : σ.reverse.orientation.evalSign (fun _ : Fin 1 => y.val - x.val) = 1 := by
      rw [OrientedCell.reverse_orientation, Module.Ray.evalSign_neg, hs, neg_neg]
    rw [T.logPathDefect_toPath_of_positive_crossing Q σ.reverse (σ.reverse_carrier.trans hσ)
      e ht hs', T.wallDefect_reverse Q σ hσ, hs]
    simp
  · have hs := (hsign (y.val - x.val)).symm.trans (sign_pos hp)
    rw [T.logPathDefect_toPath_of_positive_crossing Q σ hσ e ht hs, hs]
    simp

/-- The finite oriented wall presentation of the chamber defects. -/
def defectPresentation (σ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) : OrientedCell h 1 →₀ K := by
  classical
  let := Fintype.ofFinite C.walls
  exact ∑ Q, Finsupp.single (σ Q) (T.wallDefect Q (σ Q) (hσ Q))

/-- The presentation has one term for each wall `Q`, at its chosen oriented cell `σ Q`. -/
theorem defectPresentation_def (σ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    let := Fintype.ofFinite C.walls
    T.defectPresentation σ hσ = ∑ Q, Finsupp.single (σ Q) (T.wallDefect Q (σ Q) (hσ Q)) := (rfl)

/-- Every cell in the support of the presentation is a wall of the adapted complex. -/
theorem carrier_mem_walls_of_mem_support_defectPresentation (σ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) {W : OrientedCell h 1}
    (hW : W ∈ (T.defectPresentation σ hσ).support) : W.carrier ∈ C.walls := by
  let := Fintype.ofFinite C.walls
  rw [T.defectPresentation_def] at hW
  obtain ⟨Q, _, hQ⟩ := Finsupp.mem_support_finsetSum W hW
  obtain ⟨rfl, _⟩ := (Finsupp.mem_support_single _ _ _).mp hQ
  rw [hσ]
  exact Q.property

private theorem ofFinsupp_defectPresentation_eq (σ τ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) (hτ : ∀ Q, (τ Q).carrier = (Q : Set V)) :
    PolyhedralCochain.ofFinsupp (R := ℚ) (T.defectPresentation τ hτ) =
      PolyhedralCochain.ofFinsupp (R := ℚ) (T.defectPresentation σ hσ) := by
  let := Fintype.ofFinite C.walls
  simp only [defectPresentation_def, map_sum, PolyhedralCochain.ofFinsupp_single]
  apply Finset.sum_congr rfl
  intro Q _
  let f (s : {s : OrientedCell h 1 // s.carrier = (Q : Set V)}) :=
    PolyhedralCochain.mk (R := ℚ) s.val (T.wallDefect Q s.val s.property)
  rcases (τ Q).eq_or_eq_reverse_of_carrier_eq (σ Q) ((hτ Q).trans (hσ Q).symm) with he | he
  · have hs : (⟨τ Q, hτ Q⟩ : {s : OrientedCell h 1 // s.carrier = (Q : Set V)}) =
        ⟨σ Q, hσ Q⟩ := Subtype.ext he
    exact congrArg f hs
  · have hs : (⟨τ Q, hτ Q⟩ : {s : OrientedCell h 1 // s.carrier = (Q : Set V)}) =
        ⟨(σ Q).reverse, (σ Q).reverse_carrier.trans (hσ Q)⟩ := Subtype.ext he
    calc
      _ = PolyhedralCochain.mk (σ Q).reverse
          (T.wallDefect Q (σ Q).reverse ((σ Q).reverse_carrier.trans (hσ Q))) :=
        congrArg f hs
      _ = _ := by rw [wallDefect_reverse, PolyhedralCochain.mk_reverse, map_neg, neg_neg]

private theorem exists_wall_orientations :
    ∃ σ : C.walls → OrientedCell h 1, ∀ Q, (σ Q).carrier = (Q : Set V) := by
  choose σ hσ using fun Q : C.walls =>
    (C.rational Q (mem_cellsOfCodimension.mp Q.property).1).exists_orientedCell
      (C.nonempty Q (mem_cellsOfCodimension.mp Q.property).1)
      (mem_cellsOfCodimension.mp Q.property).2
  exact ⟨σ, hσ⟩

/-- The central chamber-defect cochain of a chamber trivialization. -/
def defectCochain : PolyhedralCochain ℚ h K 1 :=
  PolyhedralCochain.ofFinsupp (T.defectPresentation exists_wall_orientations.choose
    exists_wall_orientations.choose_spec)

/-- The chamber-defect cochain is represented by the finite wall presentation using any
choice of conormal orientations. -/
theorem defectCochain_eq_ofFinsupp (σ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    T.defectCochain = PolyhedralCochain.ofFinsupp (T.defectPresentation σ hσ) :=
  T.ofFinsupp_defectPresentation_eq σ _ hσ exists_wall_orientations.choose_spec

end ChamberTrivialization

end
end TauCeti.DirectedDiagram
