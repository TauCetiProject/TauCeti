/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Sign.Completion
public import TauCeti.Geometry.ScatteringDiagram.KS.Completion
import TauCeti.Analysis.Convex.Polyhedron.SignCell.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.Meridian

/-!
# Sign factorization of KS transport

In a consistent Kontsevich–Soibelman complex, transport from the positive chamber to an
allowed point is the negative factor of the positive-to-negative chamber product, with
respect to evaluation at that point. The path product between two allowed points is
therefore the target factor times the inverse source factor. This calculation holds in
each truncation and in the completed BCH group. At a relative-interior point of a wall,
the corresponding middle factor gives the wall label.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §3,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Transport.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Claude Code.
-/

public section

open Set SignType Filter Topology

namespace TauCeti

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N} {ℒ : N → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))

namespace KSSpace

/-- A label supported on a set containing `x` belongs to the sign subgroup of sign `σ`
for `φ` if every retained degree annihilated by `x` has that sign for `φ`. -/
theorem labelSubgroup_le_truncatedSignSubgroup {S : Set V} {x : V} (hx : x ∈ S)
    {k : ℕ} {φ : N →+ ℝ} {σ : SignType}
    (hφ : ∀ n ∈ d.cutoff k \ {0}, s.evaluation x n = 0 → sign (φ n) = σ) :
    s.labelSubgroup d ℒ S k ≤ d.truncatedSignSubgroup ℒℚ φ k σ := by
  intro a ha
  rw [PositiveDegrees.mem_truncatedSignSubgroup, mem_signSubalgebra_iff]
  intro n hn
  by_cases hcut : n ∈ d.cutoff k \ {0}
  · exact (s.mem_labelSubgroup_iff d ℒ).mp ha x hx n (fun he => hn (hφ n hcut he))
  · have hb : d.truncatedGrading ℒℚ k n = ⊥ := by
      by_cases hp : n ∈ d.monoid ∧ n ≠ 0
      · exact d.truncatedGrading_eq_bot ℒℚ (lt_of_not_ge fun hkn =>
          hcut ⟨d.mem_cutoff.mpr ⟨hp.1, hkn⟩, hp.2⟩)
      · exact IsPositiveGrading.eq_bot (d := d) (ℒ := d.truncatedGrading ℒℚ k) n (by tauto)
    simpa only [hb, Submodule.mem_bot] using
      (DirectSum.decompose (d.truncatedGrading ℒℚ k) (BCHGroup.log a) n).property

end KSSpace

namespace KSComplex

open WallComplement

variable {C : FinitePolyhedralComplex h} {k : ℕ}

local notation "G" => BCHGroup (d.truncatedLie ℒℚ k)

private theorem pathProduct_toPath_mem_signSubgroup (D : KSComplex s d ℒ C k)
    {x y : WallComplement (fun P : C.walls => (P : Set V))}
    (e : x ⟶ y) {φ : N →+ ℝ} {σ : SignType}
    (hs : ∀ (P : C.walls) (t : ℝ), (P, t) ∈ crossings x y →
      ∀ n ∈ d.cutoff k \ {0}, s.evaluation (AffineMap.lineMap x.val y.val t) n = 0 →
        sign (φ n) = σ) :
    D.pathProduct e.toPath ∈ d.truncatedSignSubgroup ℒℚ φ k σ := by
  rw [pathProduct_def, Quiver.Path.crossingWord_toPath, C.segmentCrossingWord_def, map_list_prod]
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨_, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨P, t⟩, hc, rfl⟩ := List.mem_map.mp hb
  have hc := (C.mem_orderedCrossings e (P, t)).mp (List.mem_reverse.mp hc)
  rw [C.crossingLetter_eq_zpow, map_zpow, FreeGroup.lift_apply_of]
  exact Subgroup.zpow_mem _
    (s.labelSubgroup_le_truncatedSignSubgroup ((mem_crossings x y P t).mp hc).2
      (hs P t hc) (D.label_mem P)) _

omit [DecidableEq N] in
private theorem sign_evaluation_right_of_crossing
    {x y : WallComplement (fun P : C.walls => (P : Set V))} {P : C.walls}
    {t : ℝ} (ht : (P, t) ∈ crossings x y) {n : N} {σ : SignType}
    (hx : sign (s.evaluation x.val n) = σ)
    (hz : s.evaluation (AffineMap.lineMap x.val y.val t) n = 0) :
    sign (s.evaluation y.val n) = -σ := by
  have ht' := mem_Ioo_of_mem_crossings ht
  have he : (1 - t) * s.evaluation x.val n + t * s.evaluation y.val n = 0 := by
    rw [← s.normal_apply n] at hz
    simpa only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul,
      KSSpace.normal_apply] using hz
  have hmul : t * s.evaluation y.val n = -((1 - t) * s.evaluation x.val n) := by
    linarith only [he]
  simpa only [sign_mul, Left.sign_neg, sign_pos ht'.1, sign_pos (sub_pos.mpr ht'.2), one_mul, hx]
    using congrArg (sign : ℝ → SignType) hmul

/-- If all retained nonzero degrees have sign `σ ≠ 0` at the source, only degrees of
sign `-σ` at the target can contribute to transport. If a character `φ` assigns a
common sign `τ` to those degrees, transport lies in its sign-`τ` subgroup. -/
theorem IsConsistent.transport_mem_truncatedSignSubgroup {D : KSComplex s d ℒ C k}
    (hD : D.IsConsistent) {x y : WallComplement (fun P : C.walls => (P : Set V))}
    {σ τ : SignType} (hσ : σ ≠ 0)
    (hx : ∀ n ∈ d.cutoff k \ {0}, sign (s.evaluation x.val n) = σ)
    {φ : N →+ ℝ}
    (hy : ∀ n ∈ d.cutoff k \ {0}, sign (s.evaluation y.val n) = -σ → sign (φ n) = τ) :
    hD.transport x y ∈ d.truncatedSignSubgroup ℒℚ φ k τ := by
  let I := ↥(d.cutoff k \ {0})
  let : Finite I := ((d.finite_cutoff k).sdiff).to_subtype
  let := h.finiteDimensional
  let rows : I → V →ᴬ[ℝ] ℝ :=
    fun n => (s.normal (n : N)).toContinuousLinearMap.toContinuousAffineMap
  let U := Convex.signCell rows (fun _ => σ)
  have hU : IsOpen U := Convex.isOpen_signCell (fun _ => hσ)
  obtain ⟨v, hv, hspoke⟩ := WallComplement.exists_mem_open_admissible_spokes
    (fun P : C.walls => C.isConvexPolyhedron (FinitePolyhedralComplex.mem_cellsOfCodimension.mp
      P.property).1)
    (fun P => (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2)
    ![x, y] hU ⟨x.val, Convex.mem_signCell.mpr fun n => by
      simpa [rows, KSSpace.normal_apply] using hx n n.property⟩
  have hvσ (n : N) (hn : n ∈ d.cutoff k \ {0}) :
      sign (s.evaluation v.val n) = σ := by
    simpa [rows, KSSpace.normal_apply] using (Convex.mem_signCell.mp hv ⟨n, hn⟩)
  let e : x ⟶ v := ⟨hspoke 0⟩
  let f : v ⟶ y := ⟨(hspoke 1).symm⟩
  rw [← hD.pathProduct_eq_transport (e.toPath.comp f.toPath), pathProduct_comp]
  apply Subgroup.mul_mem
  · exact D.pathProduct_toPath_mem_signSubgroup f fun _ _ ht n hn hz =>
      hy n hn (sign_evaluation_right_of_crossing ht (hvσ n hn) hz)
  · apply D.pathProduct_toPath_mem_signSubgroup e
    intro P t ht n hn hz
    have he := (hvσ n hn).symm.trans (sign_evaluation_right_of_crossing ht (hx n hn) hz)
    cases σ <;> simp_all

variable {D : KSComplex s d ℒ C k} {a b x y : WallComplement (fun P : C.walls => (P : Set V))}

/-- If the extreme endpoints are positive and negative on the retained degrees,
transport from the positive endpoint to `y` is the negative factor at `y` of the
transport between the extreme endpoints. -/
theorem IsConsistent.transport_eq_negative_sign_factor (hD : D.IsConsistent)
    (ha : ∀ n ∈ d.cutoff k \ {0}, 0 < s.evaluation a.val n)
    (hb : ∀ n ∈ d.cutoff k \ {0}, s.evaluation b.val n < 0) :
    hD.transport a y =
      ((d.signFactorizationEquiv ℒℚ (s.evaluation y.val) k).symm (hD.transport a b) .neg : G) := by
  have hneg : hD.transport a y ∈ d.truncatedSignSubgroup ℒℚ (s.evaluation y.val) k .neg :=
    hD.transport_mem_truncatedSignSubgroup (σ := .pos) (by decide)
      (fun n hn => sign_pos (ha n hn)) (fun _ _ hsign => hsign)
  have hpos : hD.transport y b ∈ d.truncatedSignSubgroup ℒℚ (s.evaluation y.val) k .pos := by
    rw [hD.transport_symm (x := b)]
    exact Subgroup.inv_mem _ (hD.transport_mem_truncatedSignSubgroup (σ := .neg) (by decide)
      (fun n hn => sign_neg (hb n hn)) (fun _ _ hsign => hsign))
  let parts : ∀ σ, d.truncatedSignSubgroup ℒℚ (s.evaluation y.val) k σ
    | .pos => ⟨hD.transport y b, hpos⟩
    | .zero => 1
    | .neg => ⟨hD.transport a y, hneg⟩
  have he : (d.signFactorizationEquiv ℒℚ (s.evaluation y.val) k).symm (hD.transport a b) = parts :=
    (d.signFactorizationEquiv ℒℚ (s.evaluation y.val) k).symm_apply_eq.mpr (by simp [parts])
  rw [he]

/-- Every transport in a consistent finite complex is the target negative factor times
the inverse source negative factor of the positive-to-negative chamber transport. -/
theorem IsConsistent.transport_eq_negative_sign_factors
    (hD : D.IsConsistent)
    (ha : ∀ n ∈ d.cutoff k \ {0}, 0 < s.evaluation a.val n)
    (hb : ∀ n ∈ d.cutoff k \ {0}, s.evaluation b.val n < 0) :
    hD.transport x y =
      ((d.signFactorizationEquiv ℒℚ (s.evaluation y.val) k).symm (hD.transport a b) .neg : G) *
      ((d.signFactorizationEquiv ℒℚ (s.evaluation x.val) k).symm (hD.transport a b) .neg :
        G)⁻¹ := by
  rw [← hD.transport_eq_negative_sign_factor ha hb, ← hD.transport_eq_negative_sign_factor ha hb]
  rw [← hD.transport_symm (x := a), hD.transport_mul_transport]

private theorem exists_transport_eq_label_with_signs (hD : D.IsConsistent)
    {P : C.walls} {p : V} (hp : p ∈ (P : Set V))
    (hreg : p ∉ singularSupport (fun Q : C.walls => (Q : Set V))) :
    ∃ (u v : WallComplement (fun Q : C.walls => (Q : Set V))),
      hD.transport u v = D.label P ∧ ∀ n ∈ d.cutoff k \ {0},
        (sign (s.evaluation u.val n) = .neg → sign (s.evaluation p n) = .neg) ∧
        (sign (s.evaluation v.val n) = .pos → sign (s.evaluation p n) = .pos) := by
  have hv : s.degreePoint d ∉ (affineSpan ℝ (P : Set V)).direction := by
    rw [← D.ker_normal P, LinearMap.mem_ker]
    exact (D.normal_degreePoint_pos P).ne'
  obtain ⟨t, hcross, ht⟩ := ((C.eventually_exists_orderedCrossings_eq_singleton_midpoint
    hp hreg hv).and self_mem_nhdsWithin).exists
  obtain ⟨v, u, e, hv, hu, he⟩ := hcross
  refine ⟨u, v, ?_, fun n hn => ?_⟩
  · have hs : 0 < s.normal (D.degree P) (u.val - v.val) := by
      rw [map_sub, hu, hv, map_add, map_sub, map_smul, smul_eq_mul]
      have hpos := mul_pos ht (D.normal_degreePoint_pos P)
      linarith only [hpos]
    rw [hD.transport_symm, ← hD.pathProduct_eq_transport e.toPath, pathProduct_def,
      Quiver.Path.crossingWord_toPath, C.segmentCrossingWord_def, he]
    have hlt : s.evaluation v.val (D.degree P) < s.evaluation u.val (D.degree P) := by
      simpa only [map_sub, KSSpace.normal_apply, sub_pos] using hs
    simp [C.crossingLetter_def, hlt]
  · have hδ := s.normal_degreePoint_pos d (d.mem_cutoff.mp hn.1).1 hn.2
    have hshift := mul_nonneg ht.le hδ.le
    constructor
    · intro hsign
      have hneg := sign_eq_neg_one_iff.mp hsign
      rw [← s.normal_apply n, hu, map_add, map_smul, smul_eq_mul] at hneg
      exact sign_neg (s.normal_apply n p ▸ (by linarith only [hneg, hshift]))
    · intro hsign
      have hpos := sign_eq_one_iff.mp hsign
      rw [← s.normal_apply n, hv, map_sub, map_smul, smul_eq_mul] at hpos
      exact sign_pos (s.normal_apply n p ▸ (by linarith only [hpos, hshift]))

/-- At any relative-interior point of a wall of a consistent finite KS complex, its
label is the middle factor at that point of the positive-to-negative chamber transport. -/
theorem IsConsistent.label_eq_middle_sign_factor (hD : D.IsConsistent)
    (ha : ∀ n ∈ d.cutoff k \ {0}, 0 < s.evaluation a.val n)
    (hb : ∀ n ∈ d.cutoff k \ {0}, s.evaluation b.val n < 0)
    (P : C.walls) {p : V} (hp : p ∈ intrinsicInterior ℝ (P : Set V)) :
    D.label P =
      ((d.signFactorizationEquiv ℒℚ (s.evaluation p) k).symm (hD.transport a b) .zero : G) := by
  obtain ⟨u, v, huv, hsign⟩ := exists_transport_eq_label_with_signs hD
    (intrinsicInterior_subset hp) (C.notMem_singularSupport_of_mem_intrinsicInterior_wall hp)
  have hneg : hD.transport a u ∈ d.truncatedSignSubgroup ℒℚ (s.evaluation p) k .neg :=
    hD.transport_mem_truncatedSignSubgroup (σ := .pos) (by decide)
      (fun n hn => sign_pos (ha n hn)) (fun n hn => (hsign n hn).1)
  have hpos : hD.transport v b ∈ d.truncatedSignSubgroup ℒℚ (s.evaluation p) k .pos := by
    rw [hD.transport_symm (x := b)]
    exact Subgroup.inv_mem _ (hD.transport_mem_truncatedSignSubgroup (σ := .neg) (by decide)
      (fun n hn => sign_neg (hb n hn)) (fun n hn => (hsign n hn).2))
  have hmid : D.label P ∈ d.truncatedSignSubgroup ℒℚ (s.evaluation p) k .zero :=
    s.labelSubgroup_le_truncatedSignSubgroup (intrinsicInterior_subset hp)
      (fun _ _ hn => by simp [hn]) (D.label_mem P)
  let parts : ∀ σ, d.truncatedSignSubgroup ℒℚ (s.evaluation p) k σ
    | .pos => ⟨hD.transport v b, hpos⟩
    | .zero => ⟨D.label P, hmid⟩
    | .neg => ⟨hD.transport a u, hneg⟩
  have he : (d.signFactorizationEquiv ℒℚ (s.evaluation p) k).symm (hD.transport a b) = parts := by
    apply (d.signFactorizationEquiv ℒℚ (s.evaluation p) k).symm_apply_eq.mpr
    simp [parts, ← huv]
  rw [he]

end KSComplex

namespace CompletedDiagram

open CompletedGroup

variable {D E : CompletedDiagram s d ℒ} (hD : D.IsConsistent)

private theorem degreePoint_pos (k : ℕ) (n : N) (hn : n ∈ d.cutoff k \ {0}) :
    0 < s.evaluation (D.degreePoint.project k).val n := by
  simpa only [CommonWallComplement.project_val, degreePoint_val, KSSpace.normal_apply] using
    s.normal_degreePoint_pos d (d.mem_cutoff.mp hn.1).1 hn.2

private theorem negDegreePoint_neg (k : ℕ) (n : N) (hn : n ∈ d.cutoff k \ {0}) :
    s.evaluation (D.negDegreePoint.project k).val n < 0 := by
  simpa using neg_neg_of_pos (degreePoint_pos (D := D) k n hn)

local notation "G" => d.completedBCHGroup ℒℚ
local notation "g" => hD.transport D.degreePoint D.negDegreePoint

/-- At every cutoff, transport is the target negative factor times the inverse source
negative factor of the projection of the completed chamber transport. -/
theorem IsConsistent.level_transport_eq_negative_sign_factors {k : ℕ}
    (x y : WallComplement (fun P : (D.complex k).walls => (P : Set V))) :
    (D.isConsistent_iff.mp hD k).transport x y =
      ((d.signFactorizationEquiv ℒℚ (s.evaluation y.val) k).symm (projection k g) .neg :
        BCHGroup (d.truncatedLie ℒℚ k)) *
      ((d.signFactorizationEquiv ℒℚ (s.evaluation x.val) k).symm (projection k g) .neg :
        BCHGroup (d.truncatedLie ℒℚ k))⁻¹ := by
  rw [hD.projection_transport_eq_transport]
  exact (D.isConsistent_iff.mp hD k).transport_eq_negative_sign_factors
    (degreePoint_pos k) (negDegreePoint_neg k)

/-- Completed transport is the quotient of the negative factors at its endpoints of
the positive-to-negative chamber transport, with the target factor on the left. -/
theorem IsConsistent.transport_eq_negative_sign_factors (x y : D.Point) :
    hD.transport x y =
      ((d.completedSignFactorizationEquiv ℒℚ (s.evaluation y.val)).symm g .neg : G) *
      ((d.completedSignFactorizationEquiv ℒℚ (s.evaluation x.val)).symm g .neg : G)⁻¹ := by
  apply CompletedGroup.ext
  intro k
  rw [hD.projection_transport_eq_transport, map_mul, map_inv,
    PositiveDegrees.projection_completedSignFactorizationEquiv_symm,
    PositiveDegrees.projection_completedSignFactorizationEquiv_symm]
  exact hD.level_transport_eq_negative_sign_factors (x.project k) (y.project k)

/-- The label of a wall at order `k` is the projection of the middle factor of
the completed chamber transport, with respect to evaluation at a relative-interior point
of the wall. -/
theorem IsConsistent.level_label_eq_projection_middle_sign_factor {k : ℕ}
    (P : (D.complex k).walls) {p : V} (hp : p ∈ intrinsicInterior ℝ (P : Set V)) :
    (D.level k).label P =
      projection k ((d.completedSignFactorizationEquiv ℒℚ (s.evaluation p)).symm g .zero : G) := by
  rw [PositiveDegrees.projection_completedSignFactorizationEquiv_symm,
    hD.projection_transport_eq_transport]
  exact (D.isConsistent_iff.mp hD k).label_eq_middle_sign_factor
    (degreePoint_pos k) (negDegreePoint_neg k) P hp

/-- Two consistent completed diagrams have equal chamber transport exactly when their
transports at every cutoff agree between points allowed in both diagrams at that cutoff. -/
theorem IsConsistent.chamber_transport_eq_iff (hE : E.IsConsistent) :
    g = hE.transport E.degreePoint E.negDegreePoint ↔
      ∀ k (x y : WallComplement (fun P : (D.complex k).walls => (P : Set V)))
        (x' y' : WallComplement (fun P : (E.complex k).walls => (P : Set V))),
        x.val = x'.val → y.val = y'.val →
          (D.isConsistent_iff.mp hD k).transport x y =
            (E.isConsistent_iff.mp hE k).transport x' y' := by
  constructor
  · intro he k x y x' y' hx hy
    rw [hD.level_transport_eq_negative_sign_factors, hE.level_transport_eq_negative_sign_factors,
      he, hx, hy]
  · intro he
    apply CompletedGroup.ext
    intro k
    rw [hD.projection_transport_eq_transport, hE.projection_transport_eq_transport]
    exact he k _ _ _ _ (by simp) (by simp)

end CompletedDiagram

end TauCeti
