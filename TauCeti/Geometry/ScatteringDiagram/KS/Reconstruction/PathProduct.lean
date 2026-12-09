/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Basic
public import TauCeti.Geometry.ScatteringDiagram.KS.Path
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.LocalProduct
import Mathlib.Topology.Instances.Sign

/-!
# Path products of reconstructed KS complexes

A path through the finite reconstruction of a group element computes the negative factor at
its target times the inverse negative factor at its source. At a wall, the change in negative
factors is the middle factor, inverted for a crossing of positive coorientation. Consequently
the reconstructed complex is consistent, and a path from the positive to the negative chamber
recovers the original group element.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/WallCrossing.lean` and
  `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/PathProduct.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

open Set Filter Topology SignType
open TauCeti.WallComplement

namespace TauCeti.PositiveDegrees

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {k : ℕ}

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "G" => BCHGroup (d.truncatedLie ℒℚ k)
local notation "C" => PositiveDegrees.arrangementComplex d h k
local notation "Walls" => FinitePolyhedralComplex.walls C
local notation "W" => (fun P : Walls => (P : Set V))

omit [DecidableEq N] in
private theorem evaluation_ne_zero_of_off_walls {x : V} (hx : ∀ P : Walls, x ∉ (P : Set V))
    {n : N} (hn : n ∈ d.cutoff k \ {0}) : s.evaluation x n ≠ 0 := by
  intro hz
  have hz' : h.realCharacter (AddMonoidHom.eval n) x = 0 := by
    simpa only [← s.normal_eq_realCharacter, s.normal_apply] using hz
  obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp
    ((d.mem_iUnion_arrangementComplex_walls_iff h k x).mpr ⟨n, hn, hz'⟩)
  exact hx ⟨P, hP⟩ hxP

private theorem eventually_signFactor_eq_of_off_walls (g : G) (t : SignType) {x : V}
    (hx : ∀ P : Walls, x ∉ (P : Set V)) :
    ∀ᶠ y in 𝓝 x, s.signFactor d ℒ g y t = s.signFactor d ℒ g x t := by
  let := h.finiteDimensional
  have hrow (n : ↥(d.cutoff k \ {0})) :
      ∀ᶠ y in 𝓝 x, sign (s.evaluation y n) = sign (s.evaluation x n) := by
    have hn : s.normal n x ≠ 0 := by
      simpa only [s.normal_apply] using d.evaluation_ne_zero_of_off_walls s hx n.property
    have hc := (continuousAt_sign_of_ne_zero hn).comp
      (s.normal n).continuous_of_finiteDimensional.continuousAt
    simpa only [Function.comp_apply, KSSpace.normal_apply, nhds_discrete, tendsto_pure] using
      hc.tendsto
  filter_upwards [eventually_all.mpr hrow] with y hy
  exact s.signFactor_eq_of_sign_eq d ℒ g (fun n hn => hy ⟨n, hn⟩) t

private theorem crossingLetter_reconstructFinite_eq_of_signs (g : G)
    (P : Walls) {θ : V} (hθ : θ ∈ intrinsicInterior ℝ (P : Set V))
    (x y : WallComplement W) {t : ℝ} (ht : (P, t) ∈ crossings x y)
    (hx : ∀ n ∈ d.cutoff k \ {0}, sign (s.evaluation x.val n) =
      if s.evaluation θ n = 0 then sign (s.evaluation x.val ((d.reconstructFinite s ℒ g).degree P))
      else sign (s.evaluation θ n))
    (hy : ∀ n ∈ d.cutoff k \ {0}, sign (s.evaluation y.val n) =
      if s.evaluation θ n = 0 then sign (s.evaluation y.val ((d.reconstructFinite s ℒ g).degree P))
      else sign (s.evaluation θ n)) :
    FreeGroup.lift (d.reconstructFinite s ℒ g).label
        (FinitePolyhedralComplex.crossingLetter C
          (fun Q => s.normal ((d.reconstructFinite s ℒ g).degree Q)) x y P) =
      s.signFactor d ℒ g y.val .neg * (s.signFactor d ℒ g x.val .neg)⁻¹ := by
  let D := d.reconstructFinite s ℒ g
  let ν := s.normal (D.degree P)
  have htI := mem_Ioo_of_mem_crossings ht
  have hz : t * (ν y.val - ν x.val) + ν x.val = 0 := by
    simpa only [ν, AffineMap.lineMap_apply_module', map_add, map_sub, map_smul, smul_eq_mul] using
      D.normal_eq_zero P _ ((mem_crossings x y P t).mp ht).2
  have hv : ν y.val - ν x.val ≠ 0 := by
    intro he
    have hxzero := d.evaluation_ne_zero_of_off_walls s x.notMem
      (d.reconstructFinite_degree_mem_cutoff s ℒ g P)
    apply hxzero
    rw [he, mul_zero, zero_add] at hz
    simpa only [ν, D, KSSpace.normal_apply] using hz
  rw [FinitePolyhedralComplex.crossingLetter_def, map_sub]
  by_cases hvpos : 0 < ν y.val - ν x.val
  · have hxneg : ν x.val < 0 := by nlinarith [mul_pos htI.1 hvpos]
    have hypos : 0 < ν y.val := by nlinarith [mul_pos (sub_pos.mpr htI.2) hvpos]
    have hxsign : sign (s.evaluation x.val (D.degree P)) = .neg := by
      simpa only [ν, KSSpace.normal_apply, SignType.neg_eq_neg_one] using sign_neg hxneg
    have hysign : sign (s.evaluation y.val (D.degree P)) = .pos := by
      simpa only [ν, KSSpace.normal_apply, SignType.pos_eq_one] using sign_pos hypos
    dsimp only [D] at hxsign hysign
    have hr := d.signFactorizationEquiv_neg_mul_inv_eq_middle
      (θ := s.evaluation θ) (φ := s.evaluation y.val) (ψ := s.evaluation x.val) ℒℚ g
      (fun n hn => by simpa only [hysign] using hy n hn)
      (fun n hn => by simpa only [hxsign] using hx n hn)
    rw [ite_eq_left hvpos, map_inv, FreeGroup.lift_apply_of, d.reconstructFinite_label s ℒ g P hθ]
    simpa [KSSpace.signFactor_def] using congrArg Inv.inv hr.symm
  · have hvneg : ν y.val - ν x.val < 0 := lt_of_le_of_ne (le_of_not_gt hvpos) hv
    have hxpos : 0 < ν x.val := by nlinarith [mul_neg_of_pos_of_neg htI.1 hvneg]
    have hyneg : ν y.val < 0 := by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr htI.2) hvneg]
    have hxsign : sign (s.evaluation x.val (D.degree P)) = .pos := by
      simpa only [ν, KSSpace.normal_apply, SignType.pos_eq_one] using sign_pos hxpos
    have hysign : sign (s.evaluation y.val (D.degree P)) = .neg := by
      simpa only [ν, KSSpace.normal_apply, SignType.neg_eq_neg_one] using sign_neg hyneg
    dsimp only [D] at hxsign hysign
    have hr := d.signFactorizationEquiv_neg_mul_inv_eq_middle
      (θ := s.evaluation θ) (φ := s.evaluation x.val) (ψ := s.evaluation y.val) ℒℚ g
      (fun n hn => by simpa only [hxsign] using hx n hn)
      (fun n hn => by simpa only [hysign] using hy n hn)
    rw [ite_eq_right hvpos, FreeGroup.lift_apply_of, d.reconstructFinite_label s ℒ g P hθ]
    simpa only [KSSpace.signFactor_def] using hr.symm

private theorem exists_radius_crossingLetter_reconstructFinite (g : G)
    (P : Walls) (θ : V) (hθP : θ ∈ (P : Set V)) (hθ : θ ∉ singularSupport W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : WallComplement W,
      x.val ∈ Metric.ball θ ε → y.val ∈ Metric.ball θ ε →
      (∃ t, (P, t) ∈ crossings x y) →
      FreeGroup.lift (d.reconstructFinite s ℒ g).label
          (FinitePolyhedralComplex.crossingLetter C
          (fun Q => s.normal ((d.reconstructFinite s ℒ g).degree Q)) x y P) =
        s.signFactor d ℒ g y.val .neg * (s.signFactor d ℒ g x.val .neg)⁻¹ := by
  let D := d.reconstructFinite s ℒ g
  have hθint := mem_intrinsicInterior_of_notMem_singularSupport (i := P) hθP hθ
  have hnear := d.eventually_sign_eq_of_mem_intrinsicInterior_arrangementComplex_wall h
    P.property hθint (D.degree P).property.1 (D.degree P).property.2 (fun z hz => by
      simpa only [← s.normal_eq_realCharacter] using D.normal_eq_zero P z hz)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ε, hε, fun x y hx hy ⟨t, ht⟩ => ?_⟩
  apply d.crossingLetter_reconstructFinite_eq_of_signs s ℒ g P hθint x y ht
  · simpa only [mem_ofPred_eq, ← s.normal_eq_realCharacter, s.normal_apply, D] using hball hx
  · simpa only [mem_ofPred_eq, ← s.normal_eq_realCharacter, s.normal_apply, D] using hball hy

/-- The order-`k` path product of the reconstruction is the ratio of the two endpoint
negative factors, with the target factor on the left. -/
theorem pathProduct_reconstructFinite (g : G) {x y : WallComplement W}
    (p : AdmissiblePLPath x y) :
    (d.reconstructFinite s ℒ g).pathProduct p =
      s.signFactor d ℒ g y.val .neg * (s.signFactor d ℒ g x.val .neg)⁻¹ := by
  rw [KSComplex.pathProduct_def]
  exact p.lift_crossingWord_eq_mul_inv_of_local _ _
    (fun _ hx => d.eventually_signFactor_eq_of_off_walls s ℒ g .neg hx)
    (d.exists_radius_crossingLetter_reconstructFinite s ℒ g)

/-- The transition sends the reconstructed path product at order `l` to the product
at order `k` between the same points, even when the arrangements and paths differ. -/
theorem truncationMap_pathProduct_reconstructFinite {l : ℕ} (hkl : k ≤ l)
    (g : BCHGroup (d.truncatedLie ℒℚ l))
    {x y : WallComplement (fun P : (d.arrangementComplex h l).walls => (P : Set V))}
    {x' y' : WallComplement W} (hx : x'.val = x.val) (hy : y'.val = y.val)
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y') :
    BCHGroup.truncationMap d ℒℚ hkl ((d.reconstructFinite s ℒ g).pathProduct p) =
      (d.reconstructFinite s ℒ (BCHGroup.truncationMap d ℒℚ hkl g)).pathProduct q := by
  simp only [pathProduct_reconstructFinite, map_mul, map_inv, KSSpace.truncationMap_signFactor,
    hx, hy]

/-- Reconstruction from a truncated BCH element gives a consistent KS complex. -/
theorem isConsistent_reconstructFinite (g : G) : (d.reconstructFinite s ℒ g).IsConsistent := by
  rw [KSComplex.isConsistent_iff_pathProduct_eq_one]
  intro x p
  rw [pathProduct_reconstructFinite, mul_inv_cancel]

/-- A path from a point positive on every retained degree to one negative on every retained
degree has product equal to the element being reconstructed. -/
theorem pathProduct_reconstructFinite_of_pos_of_neg (g : G) {x y : WallComplement W}
    (p : AdmissiblePLPath x y)
    (hx : ∀ n ∈ d.cutoff k \ {0}, 0 < s.evaluation x.val n)
    (hy : ∀ n ∈ d.cutoff k \ {0}, s.evaluation y.val n < 0) :
    (d.reconstructFinite s ℒ g).pathProduct p = g := by
  rw [pathProduct_reconstructFinite,
    s.signFactor_of_forall_sign_eq d ℒ g (fun n hn => sign_pos (hx n hn)) .neg,
    s.signFactor_of_forall_sign_eq d ℒ g (fun n hn => sign_neg (hy n hn)) .neg]
  simp

/-- The two degree points are joined by an admissible path whose product is the
truncated group element being reconstructed. -/
theorem exists_pathProduct_reconstructFinite_eq (g : G) :
    ∃ (x y : WallComplement W) (p : AdmissiblePLPath x y),
      x.val = s.degreePoint d ∧ y.val = -s.degreePoint d ∧
        (d.reconstructFinite s ℒ g).pathProduct p = g := by
  let D := d.reconstructFinite s ℒ g
  let x : WallComplement W := ⟨s.degreePoint d, D.degreePoint_not_mem⟩
  let y : WallComplement W := ⟨-s.degreePoint d, D.neg_degreePoint_not_mem⟩
  have hcell (P : Walls) := FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property
  obtain ⟨p, _⟩ := AdmissiblePLPath.exists_length_eq_two
    (fun P => FinitePolyhedralComplex.isConvexPolyhedron C (hcell P).1) (fun P => (hcell P).2) x y
  refine ⟨x, y, p, rfl, rfl, d.pathProduct_reconstructFinite_of_pos_of_neg s ℒ g p ?_ ?_⟩
  · intro n hn
    simpa only [x, ← s.normal_apply] using s.normal_degreePoint_pos d
      (d.mem_cutoff.mp hn.1).1 hn.2
  · intro n hn
    simp only [y, map_neg, AddMonoidHom.neg_apply, neg_lt_zero]
    simpa only [s.normal_apply] using s.normal_degreePoint_pos d
      (d.mem_cutoff.mp hn.1).1 hn.2

end TauCeti.PositiveDegrees
