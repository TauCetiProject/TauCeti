/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Stokes.Joint
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.DefectCochain.Basic
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Obstruction
public import TauCeti.Geometry.ScatteringDiagram.Path.Pairing
import TauCeti.Combinatorics.Quiver.Vertices
import TauCeti.Geometry.Convex.PolyhedralCochain.Complex
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.SingleCrossing
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# The coboundary of the chamber-defect cochain

For a directed diagram consistent through order `k` and a chamber trivialization at order
`k + 1`, the logarithmic path defect of any admissible path in the adapted complex equals
its intersection pairing with the finite presentation of the chamber-defect cochain `A_k`.
Consequently, on sufficiently small positively oriented triangular meridians at the joints of
the adapted complex, local Stokes identifies the joint loop cochain `ζ_k` with `dA_k`, and in
particular `dζ_k = 0`.

See T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Theorem 2.6, and
Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*,
[arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), Appendix C.1.
-/

public section

open Set
open TauCeti.WallComplement TauCeti.FinitePolyhedralComplex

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

namespace IsAdapted

/-- Subdividing an admissible path in an adapted complex preserves its path product. -/
theorem pathProduct_eq_of_isSubdivision (A : D.IsAdapted k C)
    {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    A.pathProduct q = A.pathProduct p := by
  rw [A.pathProduct_def, A.pathProduct_def, D.levelPathProduct_def, D.levelPathProduct_def,
    IsAdapted.pathPrefunctor, WallComplement.wallCoverPrefunctor_def]
  exact (hpq.map_coarsenPrefunctor _ _).wallPathProduct_eq
    (fun j : D.active k => h.realCharacter (D.wall j).normal)
    (fun j => CompletedGroup.projection k (D.wall j).label)
    (D.commute_projection_of_affineSpan_eq k)

end IsAdapted

namespace ChamberTrivialization

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "K" => LieHom.ker (PositiveDegrees.truncationMap d ℒℚ (Nat.le_succ k))

variable {A : D.IsAdapted (k + 1) C} (T : ChamberTrivialization A)

/-- Subdividing an admissible path preserves its chamber-trivialized path defect. -/
theorem pathDefect_eq_of_isSubdivision {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    T.pathDefect q = T.pathDefect p := by
  apply Subtype.ext
  simp only [coe_pathDefect, A.pathProduct_eq_of_isSubdivision hpq]

/-- Subdividing an admissible path preserves its logarithmic chamber defect. -/
theorem logPathDefect_eq_of_isSubdivision {x y : WallComplement (fun Q : C.walls => (Q : Set V))}
    {p q : AdmissiblePLPath x y} (hpq : p.IsSubdivision q) :
    T.logPathDefect q = T.logPathDefect p := by
  apply Subtype.ext
  simp only [coe_logPathDefect, A.pathProduct_eq_of_isSubdivision hpq]

/-- An admissible segment crossing no wall of the adapted complex stays in one chamber
and has zero logarithmic defect. -/
theorem logPathDefect_toPath_of_crossings_eq_empty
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

private theorem logPathDefect_toPath_eq_intersectionPairing_of_subsingleton_crossings
    {x y : WallComplement (fun Q : C.walls => (Q : Set V))} (e : x ⟶ y)
    (he : (crossings x y).Subsingleton)
    (σ : C.walls → OrientedCell h 1) (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    T.logPathDefect e.toPath =
      OrientedCell.intersectionPairing (R := ℚ) ![x.val, y.val] (T.defectPresentation σ hσ) := by
  let := Fintype.ofFinite C.walls
  have hsum : T.defectPresentation σ hσ =
      ∑ Q : C.walls, Finsupp.single (σ Q) (T.wallDefect Q (σ Q) (hσ Q)) := by
    rw [T.defectPresentation_def σ hσ]
    refine Finset.sum_congr (by ext Q; simp) fun _ _ => rfl
  rcases he.eq_empty_or_singleton with h0 | ⟨⟨Q, t⟩, hQt⟩
  · rw [T.logPathDefect_toPath_of_crossings_eq_empty e h0, hsum,
      intersectionPairing_sum_single_of_crossings_subset σ (fun Q => (hσ Q).le) _ ∅
        (fun j s hj => by simp [h0] at hj),
      Finset.sum_empty]
  · have hmem : (Q, t) ∈ crossings x y := by simp [hQt]
    have hpair := intersectionPairing_sum_single_of_crossings_subset (R := ℚ) (x := x) (y := y) σ
      (fun Q => (hσ Q).le) (fun Q => T.wallDefect Q (σ Q) (hσ Q)) {Q}
      (fun j s hj => by
        rw [hQt, Set.mem_singleton_iff] at hj
        simp [(Prod.mk.inj hj).1])
    rw [hsum, hpair, Finset.sum_singleton, OrientedCell.intersectionIndex_pair]
    have hne : (segment ℝ x.val y.val ∩ (σ Q).carrier).Nonempty := by
      obtain ⟨ht, hxQ⟩ := (mem_crossings x y Q t).mp hmem
      exact ⟨_, lineMap_mem_segment ℝ x.val y.val ht, (hσ Q).symm ▸ hxQ⟩
    simp only [hne, ↓reduceIte]
    exact T.logPathDefect_toPath_of_singleton_crossing Q (σ Q) (hσ Q) e hQt

private theorem logPathDefect_eq_addWeightOfEPs_intersectionPairing_of_isChain
    {x y : WallComplement (fun Q : C.walls => (Q : Set V))} (q : AdmissiblePLPath x y)
    (hchain : q.vertices.IsChain (fun a b => (crossings (V := V) a b).Subsingleton))
    (σ : C.walls → OrientedCell h 1) (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    T.logPathDefect q =
      q.addWeightOfEPs (fun a b =>
        OrientedCell.intersectionPairing (R := ℚ) ![a.val, b.val] (T.defectPresentation σ hσ)) := by
  induction q with
  | nil => simp [Quiver.Path.addWeightOfEPs_nil]
  | @cons u v q e ih =>
    -- `q.cons e` is definitionally `q.comp e.toPath`, so `isChain_vertices_comp` splits it.
    have hcomp : q.cons e = q.comp e.toPath := (rfl)
    have hsplit : q.vertices.IsChain (fun a b => (crossings (V := V) a b).Subsingleton) ∧
        (crossings u v).Subsingleton := by
      rw [hcomp, Quiver.Path.isChain_vertices_comp] at hchain
      simpa only [Quiver.Path.vertices_toPath, List.isChain_pair] using hchain
    rw [hcomp, T.logPathDefect_comp, ih hsplit.1, Quiver.Path.addWeightOfEPs_comp,
      T.logPathDefect_toPath_eq_intersectionPairing_of_subsingleton_crossings e hsplit.2 σ hσ]
    simp only [Quiver.Hom.toPath, Quiver.Path.addWeightOfEPs_cons,
      Quiver.Path.addWeightOfEPs_nil, zero_add]

/-- The logarithmic chamber defect of any admissible path in the adapted complex equals
its intersection pairing with any oriented wall presentation of the defect cochain. -/
theorem logPathDefect_eq_addWeightOfEPs_intersectionPairing
    {x y : WallComplement (fun Q : C.walls => (Q : Set V))} (p : AdmissiblePLPath x y)
    (σ : C.walls → OrientedCell h 1) (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    T.logPathDefect p =
      p.addWeightOfEPs (fun a b =>
        OrientedCell.intersectionPairing (R := ℚ) ![a.val, b.val] (T.defectPresentation σ hσ)) := by
  obtain ⟨q, hpq, hchain⟩ := C.exists_subdivision_subsingleton_crossings p
  have hcover : ∀ W ∈ (T.defectPresentation σ hσ).support,
      W.carrier ⊆ ⋃ Q : C.walls, (Q : Set V) := fun W hW =>
    Set.subset_iUnion_of_subset
      ⟨W.carrier, T.carrier_mem_walls_of_mem_support_defectPresentation σ hσ hW⟩ le_rfl
  rw [← T.logPathDefect_eq_of_isSubdivision hpq,
    ← hpq.addWeightOfEPs_intersectionPairing_eq _ hcover]
  exact T.logPathDefect_eq_addWeightOfEPs_intersectionPairing_of_isChain q hchain σ hσ

/-- The logarithmic chamber defect of a single admissible segment equals its intersection
pairing with any oriented wall presentation of the defect cochain. -/
theorem logPathDefect_toPath_eq_intersectionPairing
    {x y : WallComplement (fun Q : C.walls => (Q : Set V))} (e : x ⟶ y)
    (σ : C.walls → OrientedCell h 1) (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    T.logPathDefect e.toPath =
      OrientedCell.intersectionPairing (R := ℚ) ![x.val, y.val] (T.defectPresentation σ hσ) := by
  simpa only [Quiver.Hom.toPath, Quiver.Path.addWeightOfEPs_cons,
    Quiver.Path.addWeightOfEPs_nil, zero_add] using
    T.logPathDefect_eq_addWeightOfEPs_intersectionPairing e.toPath σ hσ

private theorem addWeightOfEPs_triangle {ι' E : Type*} [AddCommGroup E] {W : ι' → Set V}
    {x : WallComplement W} (p : Quiver.Path x x) (f : V → V → E)
    {v₀ v₁ v₂ : V} (hv : p.vertices.map WallComplement.val = [v₀, v₁, v₂, v₀]) :
    p.addWeightOfEPs (fun a b => f a.val b.val) = f v₀ v₁ + f v₁ v₂ + f v₂ v₀ := by
  cases p with
  | nil => simp at hv
  | cons p₂ e₂₀ =>
    cases p₂ with
    | nil => simp at hv
    | cons p₁ e₁₂ =>
      cases p₁ with
      | nil => simp at hv
      | cons p₀ e₀₁ =>
        cases p₀ with
        | nil =>
          simp only [Quiver.Path.vertices_cons, Quiver.Path.vertices_nil,
            List.concat_eq_append, List.cons_append, List.nil_append,
            List.map_cons, List.map_nil, List.cons.injEq] at hv
          rcases hv with ⟨rfl, rfl, rfl, _⟩
          simp [Quiver.Path.addWeightOfEPs_cons, Quiver.Path.addWeightOfEPs_nil, add_assoc]
        | cons p_extra e_extra =>
          exfalso
          have hlen := congrArg List.length hv
          simp only [Quiver.Path.vertices_cons, List.concat_eq_append, List.map_append,
            List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen
          have hpos : 0 < p_extra.vertices.length :=
            List.length_pos_iff.mpr (Quiver.Path.vertices_ne_nil p_extra)
          omega

/-- On an admissible boundary loop of a triangle, the logarithmic chamber defect equals
the alternating boundary sum of edge pairings with any wall presentation. -/
theorem logPathDefect_triangle_eq_sum_succAbove (s : Affine.Triangle ℝ V)
    {x : WallComplement (fun Q : C.walls => (Q : Set V))} (p : AdmissiblePLPath x x)
    (hvert : p.vertices.map WallComplement.val = [s.points 0, s.points 1, s.points 2, s.points 0])
    (σ : C.walls → OrientedCell h 1) (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    T.logPathDefect p =
      ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) •
        OrientedCell.intersectionPairing (R := ℚ) (s.points ∘ m.succAbove)
          (T.defectPresentation σ hσ) := by
  have h0 : s.points ∘ (0 : Fin 3).succAbove = ![s.points 1, s.points 2] := by
    ext j; fin_cases j <;> rfl
  have h1 : s.points ∘ (1 : Fin 3).succAbove = ![s.points 0, s.points 2] := by
    ext j; fin_cases j <;> rfl
  have h2 : s.points ∘ (2 : Fin 3).succAbove = ![s.points 0, s.points 1] := by
    ext j; fin_cases j <;> rfl
  rw [T.logPathDefect_eq_addWeightOfEPs_intersectionPairing p σ hσ,
    addWeightOfEPs_triangle p (fun a b =>
      OrientedCell.intersectionPairing (R := ℚ) ![a, b] (T.defectPresentation σ hσ)) hvert,
    Fin.sum_univ_three, h0, h1, h2,
    OrientedCell.intersectionPairing_pair_swap (s.points 2) (s.points 0)]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul,
    Fin.val_two, even_two, Even.neg_one_pow, neg_neg]
  abel

/-- For a sufficiently small complementary triangle at a joint, the logarithmic chamber defect
around its admissible boundary computes the signed incidence sum at that joint. -/
theorem exists_ball_logPathDefect_eq_sum_incident {J : Set V} (hJ : J ∈ C.joints)
    {q : V} (hq : q ∈ intrinsicInterior ℝ J)
    (σ : C.walls → OrientedCell h 1) (hσ : ∀ Q, (σ Q).carrier = (Q : Set V)) :
    ∃ ε > 0, ∀ (s : Affine.Triangle ℝ V)
      {x : WallComplement (fun Q : C.walls => (Q : Set V))} (p : AdmissiblePLPath x x),
      q ∈ s.interior →
      IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball q ε →
      p.vertices.map WallComplement.val = [s.points 0, s.points 1, s.points 2, s.points 0] →
      T.logPathDefect p =
        ∑ τ_wall ∈ (T.defectPresentation σ hσ).support,
          ∑ τ ∈ τ_wall.boundaryFacets with τ.carrier = J,
            (τ.orientation.evalSign (fun j : Fin 2 => s.points j.succ - s.points 0) : ℤ) •
              T.defectPresentation σ hσ τ_wall := by
  obtain ⟨ε, hε, hstokes⟩ :=
    PolyhedralCochain.exists_ball_isTransverse_and_sum_incident_eq_sum_succAbove (R := ℚ) C
      (T.defectPresentation σ hσ)
      (fun W hW => (mem_cellsOfCodimension.mp
        (T.carrier_mem_walls_of_mem_support_defectPresentation σ hσ hW)).1) hJ hq
  refine ⟨ε, hε, fun s x p hqs hcompl hsball hvert => ?_⟩
  have hvert' : ∀ j : Fin 3, s.points j ∈ p.vertices.map WallComplement.val := fun j => by
    rw [hvert]
    fin_cases j <;> simp
  have hv : ∀ τ_wall ∈ (T.defectPresentation σ hσ).support,
      ∀ j : Fin 3, s.points j ∉ τ_wall.carrier := by
    intro τ_wall hτ j hmem
    obtain ⟨u, _, hu⟩ := List.mem_map.mp (hvert' j)
    exact u.notMem ⟨τ_wall.carrier,
      T.carrier_mem_walls_of_mem_support_defectPresentation σ hσ hτ⟩ (hu ▸ hmem)
  have hpair := (hstokes s hqs hcompl hsball hv).2.2
  rw [T.logPathDefect_triangle_eq_sum_succAbove s p hvert σ hσ, hpair]

/-- From the `K`-valued coboundary identity on joint meridians, derive the `d.truncatedLie`
form `ζ_k = dA_k` and closedness `dζ_k = 0`. -/
theorem jointLoopCochain_eq_coboundary_defectCochain_of_coboundary_eq
    (σ : C.joints → OrientedCell h 2)
    {x : C.joints → WallComplement (fun Q : C.walls => (Q : Set V))}
    (p : ∀ j, AdmissiblePLPath (x j) (x j))
    (hcob : PolyhedralCochain.coboundary T.defectCochain =
      ∑ j : C.joints, PolyhedralCochain.mk (R := ℚ) (σ j) (T.logPathDefect (p j))) :
    D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ =
      PolyhedralCochain.coboundary (PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain) ∧
    PolyhedralCochain.coboundary (D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ) =
      0 := by
  have hzeta : D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ =
      PolyhedralCochain.coboundary
        (PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain) := by
    rw [← PolyhedralCochain.map_coboundary, hcob, D.jointLoopCochain_def, map_sum]
    refine Finset.sum_congr (by ext j; simp) fun j _ => ?_
    rw [PolyhedralCochain.map_mk, Submodule.subtype_apply,
      ← A.pathProduct_def (p j), T.coe_logPathDefect_loop (p j)]
  exact ⟨hzeta, by rw [hzeta, PolyhedralCochain.coboundary_coboundary]⟩

/-- For sufficiently small positively oriented complementary triangles at the joints of an adapted
complex, the joint loop cochain equals the coboundary of the chamber-defect cochain (`ζ_k = dA_k`),
and in particular `dζ_k = 0`. -/
theorem exists_radius_coboundary_defectCochain_eq
    (σ : C.joints → OrientedCell h 2) (hσ : ∀ j : C.joints, (σ j).carrier = (j : Set V))
    (q : C.joints → V) (hq : ∀ j : C.joints, q j ∈ intrinsicInterior ℝ (j : Set V)) :
    ∃ ε : C.joints → ℝ, (∀ j, 0 < ε j) ∧
      ∀ (s : C.joints → Affine.Triangle ℝ V)
        (x : C.joints → WallComplement (fun Q : C.walls => (Q : Set V)))
        (p : ∀ j, AdmissiblePLPath (x j) (x j)),
        (∀ j : C.joints, 0 < (σ j).orientation.someVector
          (fun a : Fin 2 => (s j).points a.succ - (s j).points 0)) →
        (∀ j : C.joints, q j ∈ (s j).interior) →
        (∀ j : C.joints, IsCompl (affineSpan ℝ (j : Set V)).direction
          (vectorSpan ℝ (range (s j).points))) →
        (∀ j : C.joints, convexHull ℝ (range (s j).points) ⊆ Metric.ball (q j) (ε j)) →
        (∀ j : C.joints, (p j).vertices.map WallComplement.val =
          [(s j).points 0, (s j).points 1, (s j).points 2, (s j).points 0]) →
        PolyhedralCochain.coboundary T.defectCochain =
          ∑ j : C.joints, PolyhedralCochain.mk (R := ℚ) (σ j) (T.logPathDefect (p j)) ∧
        D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ =
          PolyhedralCochain.coboundary
            (PolyhedralCochain.map (K).toSubmodule.subtype T.defectCochain) ∧
        PolyhedralCochain.coboundary
          (D.jointLoopCochain (fun j => A.pathPrefunctor.mapPath (p j)) σ) = 0 := by
  classical
  let σ_wall : C.walls → OrientedCell h 1 :=
    fun Q => (C.exists_orientedCell_of_mem_cellsOfCodimension Q.property).choose
  have hσ_wall : ∀ Q, (σ_wall Q).carrier = (Q : Set V) :=
    fun Q => (C.exists_orientedCell_of_mem_cellsOfCodimension Q.property).choose_spec
  have hball (j : C.joints) :=
    T.exists_ball_logPathDefect_eq_sum_incident j.property (hq j) σ_wall hσ_wall
  choose ε hε hlog using hball
  refine ⟨ε, hε, fun s x p hpos hsint hcompl hsball hvert => ?_⟩
  have hcob : PolyhedralCochain.coboundary T.defectCochain =
      ∑ j : C.joints, PolyhedralCochain.mk (R := ℚ) (σ j) (T.logPathDefect (p j)) := by
    rw [T.defectCochain_eq_ofFinsupp σ_wall hσ_wall,
      PolyhedralCochain.coboundary_ofFinsupp_eq_sum_joints C (T.defectPresentation σ_wall hσ_wall)
        (fun _ hW => T.carrier_mem_walls_of_mem_support_defectPresentation σ_wall hσ_wall hW)
        σ hσ s hpos]
    refine Finset.sum_congr (by ext j; simp) fun j _ => ?_
    rw [hlog j (s j) (p j) (hsint j) (hcompl j) (hsball j) (hvert j)]
  exact ⟨hcob, T.jointLoopCochain_eq_coboundary_defectCochain_of_coboundary_eq σ p hcob⟩

end ChamberTrivialization

end
end TauCeti.DirectedDiagram
