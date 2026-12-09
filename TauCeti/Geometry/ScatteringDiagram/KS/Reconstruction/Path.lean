/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Path
public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.LocalProduct

/-!
# Path products of reconstructed KS complexes

The path product is the target's negative sign factor times the inverse of the source's.
The local calculation absorbs the middle factor into the positive or negative factor at
an isolated wall crossing. The global formula proves consistency, recovers the element
as transport from the positive degree point to its negative, and commutes with truncation.

This is the reconstruction argument of T. Bridgeland, *Scattering diagrams, Hall algebras
and stability conditions*, [§3.4](https://arxiv.org/html/1603.00416v4#S3.SS4).
Adapted from `Mei/Geometry/ScatteringDiagram/KS/WallCrossing.lean` and
`Mei/Geometry/ScatteringDiagram/KS/Reconstruction/PathProduct.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 The Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti.KSSpace

open Set Filter Topology TauCeti.WallComplement

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {k l : ℕ}

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "G" k => BCHGroup (d.truncatedLie ℒℚ k)
local notation "C" k => d.arrangementComplex h k
local notation "W" k => (fun P : FinitePolyhedralComplex.walls (C k) => (P : Set V))
local notation "D" g => s.reconstructFinite d ℒ g
local notation "negFactor[" g "," x "]" =>
  Subtype.val (Equiv.symm (d.signFactorizationEquiv ℒℚ (s.evaluation x) _) g SignType.neg)

private theorem eventually_negFactor_eq (g : G k) {x : V}
    (hx : ∀ P : (C k).walls, x ∉ (P : Set V)) :
    ∀ᶠ y in 𝓝 x, negFactor[g, y] = negFactor[g, x] := by
  filter_upwards [d.eventually_sign_eq_of_notMem_arrangementComplex_walls h hx] with y hy
  apply d.signFactorizationEquiv_symm_eq_of_sign_eq ℒℚ _ g .neg
  intro n hn
  simpa only [← s.normal_eq_realCharacter, s.normal_apply] using hy n hn

private theorem lift_crossingLetter_eq_of_signs (g : G k) (P : (C k).walls)
    {z : V} (hz : z ∈ intrinsicInterior ℝ (P : Set V))
    {x y : WallComplement (W k)} {t : ℝ} (ht : (P, t) ∈ crossings x y)
    (hx : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (s.evaluation x.val n) =
      if s.evaluation z n = 0 then SignType.sign (s.normal ((D g).degree P) x.val)
      else SignType.sign (s.evaluation z n))
    (hy : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (s.evaluation y.val n) =
      if s.evaluation z n = 0 then SignType.sign (s.normal ((D g).degree P) y.val)
      else SignType.sign (s.evaluation z n)) :
    FreeGroup.lift (D g).label ((C k).crossingLetter (fun Q => s.normal ((D g).degree Q)) x y P) =
      negFactor[g, y.val] * (negFactor[g, x.val])⁻¹ := by
  let ν := s.normal ((D g).degree P)
  have htI := mem_Ioo_of_mem_crossings ht
  have hz₀ := (D g).normal_eq_zero P _ ((mem_crossings x y P t).mp ht).2
  simp only [AffineMap.lineMap_apply_module', map_add, map_smul, smul_eq_mul] at hz₀
  have hxν : ν x.val = -(t * ν (y.val - x.val)) := by linarith
  have hyν : ν y.val = (1 - t) * ν (y.val - x.val) := by
    rw [sub_mul, one_mul, sub_eq_add_neg, ← hxν, map_sub]
    ring
  have hv : ν (y.val - x.val) ≠ 0 := by
    intro hzero
    have hker : x.val ∈ (s.normal ((D g).degree P)).ker :=
      LinearMap.mem_ker.mpr (by rw [hxν, hzero, mul_zero, neg_zero])
    rw [s.normal_eq_realCharacter] at hker
    obtain ⟨Q, hQ, hxQ, _⟩ := d.exists_mem_arrangementComplex_walls_subset_ker h
      (s.reconstructFinite_degree_mem_cutoff d ℒ g P) hker
    exact x.notMem ⟨Q, hQ⟩ hxQ
  rw [FinitePolyhedralComplex.crossingLetter_def]
  rcases hv.lt_or_gt with hv | hv
  · have hxpos : 0 < ν x.val := by rw [hxν]; exact neg_pos.mpr (mul_neg_of_pos_of_neg htI.1 hv)
    have hyneg : ν y.val < 0 := by rw [hyν]; exact mul_neg_of_pos_of_neg (sub_pos.mpr htI.2) hv
    simp only [ν] at hxpos hyneg hv
    have hlabel := d.signFactorizationEquiv_neg_mul_inv_eq_middle ℒℚ
      (θ := s.evaluation z) (φ := s.evaluation x.val) (ψ := s.evaluation y.val)
      (fun n hn => by simpa only [SignType.pos_eq_one, sign_pos hxpos] using hx n hn)
      (fun n hn => by simpa only [SignType.neg_eq_neg_one, sign_neg hyneg] using hy n hn) g
    rw [ite_eq_right hv.not_gt, FreeGroup.lift_apply_of, s.reconstructFinite_label d ℒ g P hz]
    exact hlabel.symm
  · have hxneg : ν x.val < 0 := by rw [hxν]; exact neg_neg_of_pos (mul_pos htI.1 hv)
    have hypos : 0 < ν y.val := by rw [hyν]; exact mul_pos (sub_pos.mpr htI.2) hv
    simp only [ν] at hxneg hypos hv
    have hlabel := d.signFactorizationEquiv_neg_mul_inv_eq_middle ℒℚ
      (θ := s.evaluation z) (φ := s.evaluation y.val) (ψ := s.evaluation x.val)
      (fun n hn => by simpa only [SignType.pos_eq_one, sign_pos hypos] using hy n hn)
      (fun n hn => by simpa only [SignType.neg_eq_neg_one, sign_neg hxneg] using hx n hn) g
    rw [ite_eq_left hv, map_inv, FreeGroup.lift_apply_of, s.reconstructFinite_label d ℒ g P hz,
      ← hlabel]
    group

private theorem exists_radius_lift_crossingLetter_eq (g : G k) (P : (C k).walls) (z : V)
    (hz : z ∈ (P : Set V)) (hzreg : z ∉ singularSupport (W k)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x y : WallComplement (W k)),
      x.val ∈ Metric.ball z r → y.val ∈ Metric.ball z r → (∃ t, (P, t) ∈ crossings x y) →
      FreeGroup.lift (D g).label ((C k).crossingLetter (fun Q => s.normal ((D g).degree Q)) x y P) =
        negFactor[g, y.val] * (negFactor[g, x.val])⁻¹ := by
  have hzint := mem_intrinsicInterior_of_notMem_singularSupport (i := P) hz hzreg
  have hnear := d.eventually_sign_eq_of_mem_intrinsicInterior_arrangementComplex_wall h
    P.property hzint (s.reconstructFinite_degree_mem_cutoff d ℒ g P) (fun u hu => by
      rw [← s.normal_eq_realCharacter]
      exact LinearMap.mem_ker.mpr ((D g).normal_eq_zero P u hu))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hsign {u : V} (hu : u ∈ Metric.ball z r) (n : N) (hn : n ∈ d.cutoff k \ {0}) :
      SignType.sign (s.evaluation u n) =
        if s.evaluation z n = 0 then SignType.sign (s.normal ((D g).degree P) u)
        else SignType.sign (s.evaluation z n) := by
    have hs := hball hu n hn
    simp only [← s.normal_eq_realCharacter] at hs
    by_cases hz' : s.evaluation z n = 0 <;> simpa [hz'] using hs
  exact ⟨r, hr, fun _ _ hx hy ⟨_, ht⟩ =>
    s.lift_crossingLetter_eq_of_signs d ℒ g P hzint ht (hsign hx) (hsign hy)⟩

/-- The order-`k` path product of a reconstructed complex is the quotient of the endpoint
negative sign factors, with the target on the left. -/
theorem pathProduct_reconstructFinite (g : G k) {x y : WallComplement (W k)}
    (p : AdmissiblePLPath x y) :
    (D g).pathProduct p = negFactor[g, y.val] * (negFactor[g, x.val])⁻¹ := by
  rw [KSComplex.pathProduct_def]
  exact p.lift_crossingWord_eq_mul_inv_of_local _ _
    (fun _ hx => s.eventually_negFactor_eq d ℒ g hx)
    (s.exists_radius_lift_crossingLetter_eq d ℒ g)

/-- Reconstructed KS complexes are consistent at every cutoff. -/
theorem isConsistent_reconstructFinite (g : G k) : (D g).IsConsistent := by
  rw [KSComplex.isConsistent_iff_pathProduct_eq_one]
  intro x p
  rw [s.pathProduct_reconstructFinite d ℒ g p, mul_inv_cancel]

/-- On paths with the same endpoints, projecting a reconstructed path product agrees with
reconstruction of the projected element. The two paths may use different subdivisions. -/
theorem truncationMap_pathProduct_reconstructFinite (hkl : k ≤ l) (g : G l)
    {x y : WallComplement (W l)} {x' y' : WallComplement (W k)}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    BCHGroup.truncationMap d ℒℚ hkl ((D g).pathProduct p) =
      (D (BCHGroup.truncationMap d ℒℚ hkl g)).pathProduct q := by
  simp only [s.pathProduct_reconstructFinite, map_mul, map_inv,
    d.truncationMap_signFactorizationEquiv_symm]
  rw [hx, hy]

/-- Transport from the positive degree point to the negative degree point recovers the element
used to reconstruct the complex. -/
theorem pathProduct_reconstructFinite_degreePoint (g : G k)
    (p : AdmissiblePLPath
      (⟨s.degreePoint d, (D g).degreePoint_not_mem⟩ : WallComplement (W k))
      ⟨-s.degreePoint d, (D g).neg_degreePoint_not_mem⟩) : (D g).pathProduct p = g := by
  have hsign (ε : SignType) (z : V) (hz : ∀ n ∈ d.cutoff k \ {0},
      SignType.sign (s.evaluation z n) = ε) :
      g ∈ d.truncatedSignSubgroup ℒℚ (s.evaluation z) k ε := by
    rw [d.mem_truncatedSignSubgroup, signSubalgebra_eq_top_of_sign_eq _ _ _
      (fun n hn => hz n (d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒℚ hn))]
    exact LieSubalgebra.mem_top _
  have hp := hsign .pos (s.degreePoint d) (fun n hn => sign_pos (by
    rw [← s.normal_apply]
    exact s.normal_degreePoint_pos d (d.mem_cutoff.mp hn.1).1 hn.2))
  have hm := hsign .neg (-s.degreePoint d) (fun n hn => sign_neg (by
    rw [map_neg, AddMonoidHom.neg_apply, neg_lt_zero, ← s.normal_apply]
    exact s.normal_degreePoint_pos d (d.mem_cutoff.mp hn.1).1 hn.2))
  rw [s.pathProduct_reconstructFinite d ℒ g p,
    d.signFactorizationEquiv_symm_of_mem ℒℚ _ hm,
    d.signFactorizationEquiv_symm_of_mem ℒℚ _ hp]
  simp

/-- Every group element is realized by a path product of its reconstructed complex. -/
theorem exists_pathProduct_reconstructFinite_degreePoint (g : G k) :
    ∃ p : AdmissiblePLPath
      (⟨s.degreePoint d, (D g).degreePoint_not_mem⟩ : WallComplement (W k))
      ⟨-s.degreePoint d, (D g).neg_degreePoint_not_mem⟩, (D g).pathProduct p = g := by
  have hwall (P : (C k).walls) := FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property
  obtain ⟨p, _⟩ := AdmissiblePLPath.exists_length_eq_two
    (fun P => (C k).isConvexPolyhedron (hwall P).1) (fun P => (hwall P).2)
    ⟨s.degreePoint d, (D g).degreePoint_not_mem⟩ ⟨-s.degreePoint d, (D g).neg_degreePoint_not_mem⟩
  exact ⟨p, s.pathProduct_reconstructFinite_degreePoint d ℒ g p⟩

end TauCeti.KSSpace
