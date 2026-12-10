/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Coorientation
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Trivialization
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Chambers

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

open Set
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

private theorem logPathDefect_eq_of_positive_crossings
    {x y x' y' : WallComplement (fun W : C.walls => (W : Set V))}
    (e : x ⟶ y) (e' : x' ⟶ y') {Q : C.walls} {t t' : ℝ}
    (ht : crossings x y = {(Q, t)}) (ht' : crossings x' y' = {(Q, t')})
    {ν : V →ₗ[ℝ] ℝ} (hν : ν.ker = (affineSpan ℝ (Q : Set V)).direction)
    (hv : 0 < ν (y.val - x.val)) (hv' : 0 < ν (y'.val - x'.val)) :
    T.logPathDefect e.toPath = T.logPathDefect e'.toPath := by
  obtain ⟨hx, hy⟩ := C.chambers_eq_of_positive_crossings A.support_eq_univ
    (A.mem_interior_chamber x) (A.mem_interior_chamber y)
    (A.mem_interior_chamber x') (A.mem_interior_chamber y') e e' ht ht' hν.ge hv hv'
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
  obtain ⟨x, y, e, _, ht, hv⟩ := C.exists_positive_wall_segment Q hm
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
  obtain ⟨x, y, e, t, ht, hv⟩ := C.exists_positive_wall_segment Q hm
  have hs := (hsign (y.val - x.val)).symm.trans (sign_pos hv)
  have ht' : crossings y x = {(Q, 1 - t)} := by
    rw [crossings_swap, ht, image_singleton]
  have hs' : σ.reverse.orientation.evalSign (fun _ : Fin 1 => x.val - y.val) = 1 := by
    have hv' : h.realCharacter m (x.val - y.val) < 0 := by simpa [map_sub] using hv
    rw [OrientedCell.reverse_orientation, Module.Ray.evalSign_neg, ← hsign]
    simp only [sign_neg hv', neg_neg]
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
  have hc : (Q, t) ∈ crossings x y := by simp [ht]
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
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) : OrientedCell h 1 →₀ K :=
  ∑ Q ∈ (Set.toFinite (Set.univ : Set C.walls)).toFinset,
    Finsupp.single (σ Q) (T.wallDefect Q (σ Q) (hσ Q))

/-- The presentation has one term for each wall `Q`, at its chosen oriented cell `σ Q`. -/
theorem defectPresentation_def (σ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    T.defectPresentation σ hσ = ∑ Q ∈ (Set.toFinite (Set.univ : Set C.walls)).toFinset,
      Finsupp.single (σ Q) (T.wallDefect Q (σ Q) (hσ Q)) := (rfl)

/-- At the chosen orientation of a wall, the presentation evaluates to its defect. -/
@[simp]
theorem defectPresentation_apply_self (σ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) (Q : C.walls) :
    T.defectPresentation σ hσ (σ Q) = T.wallDefect Q (σ Q) (hσ Q) := by
  classical
  have hσinj : Function.Injective σ := fun W P he =>
    Subtype.ext ((hσ W).symm.trans ((congrArg OrientedCell.carrier he).trans (hσ P)))
  rw [T.defectPresentation_def, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single_of_mem Q (by simp)]
  · simp
  · intro P _ hPQ
    exact Finsupp.single_eq_of_ne (Ne.symm (hσinj.ne hPQ))

/-- The finite presentation is supported on the chosen oriented cells. -/
theorem support_defectPresentation_subset_range (σ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    ((T.defectPresentation σ hσ).support : Set (OrientedCell h 1)) ⊆ Set.range σ := by
  intro W hW
  rw [Finset.mem_coe, T.defectPresentation_def] at hW
  obtain ⟨Q, _, hQ⟩ := Finsupp.mem_support_finsetSum W hW
  exact ⟨Q, (Finsupp.mem_support_single _ _ _).mp hQ |>.1.symm⟩

/-- Every cell in the support of the presentation is a wall of the adapted complex. -/
theorem carrier_mem_walls_of_mem_support_defectPresentation (σ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) {W : OrientedCell h 1}
    (hW : W ∈ (T.defectPresentation σ hσ).support) : W.carrier ∈ C.walls := by
  obtain ⟨Q, rfl⟩ := T.support_defectPresentation_subset_range σ hσ hW
  rw [hσ]
  exact Q.property

private theorem ofFinsupp_defectPresentation_eq (σ τ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) (hτ : ∀ Q, (τ Q).carrier = (Q : Set V)) :
    PolyhedralCochain.ofFinsupp (R := ℚ) (T.defectPresentation τ hτ) =
      PolyhedralCochain.ofFinsupp (R := ℚ) (T.defectPresentation σ hσ) := by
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

/-- The central chamber-defect cochain of a chamber trivialization. -/
def defectCochain : PolyhedralCochain ℚ h K 1 :=
  PolyhedralCochain.ofFinsupp (T.defectPresentation
    (fun Q => (C.exists_orientedCell_of_mem_cellsOfCodimension Q.property).choose)
    (fun Q => (C.exists_orientedCell_of_mem_cellsOfCodimension Q.property).choose_spec))

/-- The chamber-defect cochain is represented by the finite wall presentation using any
choice of conormal orientations. -/
theorem defectCochain_eq_ofFinsupp (σ : C.walls → OrientedCell h 1)
    (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    T.defectCochain = PolyhedralCochain.ofFinsupp (T.defectPresentation σ hσ) :=
  T.ofFinsupp_defectPresentation_eq σ _ hσ
    (fun Q => (C.exists_orientedCell_of_mem_cellsOfCodimension Q.property).choose_spec)

end ChamberTrivialization

end
end TauCeti.DirectedDiagram
