/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Geometry.ScatteringDiagram.KS.Equivalence
public import TauCeti.Geometry.ScatteringDiagram.KS.Path
public import TauCeti.Geometry.ScatteringDiagram.Path.Common
import TauCeti.Combinatorics.Quiver.Symmetric
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Perturbation

/-!
# Completed Kontsevich–Soibelman diagrams

A completed diagram is a sequence of finite KS complexes with compatible products on
common admissible paths at successive cutoffs. The wall complexes can vary with the cutoff.
The product of an all-order path is the element of the completed BCH group whose projections
are the finite path products. When every finite complex is consistent, this product defines
transport between any two points off every wall. Equivalence and consistency of completed
diagrams are both imposed at every cutoff; equivalence is characterized by equality of
all-order path products on matching vertex lists.

This follows T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*,
Definition 2.3 and §§2.9–2.11, [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
Adapted from `Mei/Geometry/ScatteringDiagram/KS/Completion.lean` and
`Mei/Geometry/ScatteringDiagram/KS/Equivalence.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commits
`b8e87a259d4a511370e5f8365cc9bc604614d979` and
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}

variable (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- A sequence of finite KS complexes in which projection from one order to its predecessor
preserves the path product on every vertex list admissible at both orders. -/
@[ext]
structure CompletedDiagram where
  /-- The unlabelled complex at each cutoff. -/
  complex : ℕ → FinitePolyhedralComplex h
  /-- The finite KS labelling at each cutoff. -/
  level : ∀ k, KSComplex s d ℒ (complex k) k
  /-- Truncating the higher path product gives the lower path product. -/
  compatible : ∀ k
    ⦃x y : WallComplement (fun P : (complex k).walls => (P : Set V))⦄
    ⦃x' y' : WallComplement (fun P : (complex (k + 1)).walls => (P : Set V))⦄
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y'),
    p.vertices.map WallComplement.val = q.vertices.map WallComplement.val →
      ((level (k + 1)).truncate (Nat.le_succ k)).toFiniteWallDiagram.pathProduct q =
        (level k).toFiniteWallDiagram.pathProduct p

namespace CompletedDiagram

variable {s d ℒ} (D : CompletedDiagram s d ℒ)

/-- An allowed point lies off every wall at every cutoff. The quiver on these points has
the polygonal paths admissible at all orders. -/
abbrev Point := CommonWallComplement (fun k => fun P : (D.complex k).walls => (P : Set V))

/-- The positive degree point is allowed at every order. -/
def degreePoint : D.Point :=
  ⟨s.degreePoint d, fun k P => (D.level k).degreePoint_not_mem P⟩

@[simp]
theorem degreePoint_val : D.degreePoint.val = s.degreePoint d := (rfl)

/-- The negative degree point is allowed at every order. -/
def negDegreePoint : D.Point :=
  ⟨-s.degreePoint d, fun k P => (D.level k).neg_degreePoint_not_mem P⟩

@[simp]
theorem negDegreePoint_val : D.negDegreePoint.val = -s.degreePoint d := (rfl)

/-- The projected positive degree point is the positive degree point of the order-`k` complex. -/
@[simp]
theorem degreePoint_project (k : ℕ) : D.degreePoint.project k = (D.level k).degreePoint :=
  WallComplement.ext (by simp)

/-- The projected negative degree point is the negative degree point of the order-`k` complex. -/
@[simp]
theorem negDegreePoint_project (k : ℕ) :
    D.negDegreePoint.project k = (D.level k).negDegreePoint :=
  WallComplement.ext (by simp)

/-- The projected positive degree point evaluates positively on each retained nonzero degree. -/
theorem evaluation_degreePoint_project_pos (k : ℕ) (n : N) (hn : n ∈ d.cutoff k \ {0}) :
    0 < s.evaluation (D.degreePoint.project k).val n := by
  rw [degreePoint_project, KSComplex.degreePoint_val]
  exact s.evaluation_degreePoint_pos d k n hn

/-- The projected negative degree point evaluates negatively on each retained nonzero degree. -/
theorem evaluation_negDegreePoint_project_neg (k : ℕ) (n : N) (hn : n ∈ d.cutoff k \ {0}) :
    s.evaluation (D.negDegreePoint.project k).val n < 0 := by
  rw [negDegreePoint_project, KSComplex.negDegreePoint_val]
  exact s.evaluation_neg_degreePoint_neg d k n hn

/-- Any two allowed points are joined by a two-segment path admissible at every cutoff. -/
theorem exists_path_length_eq_two (x y : D.Point) :
    ∃ p : Quiver.Path x y, p.length = 2 := by
  obtain ⟨_, e, f, _⟩ := CommonWallComplement.exists_two_edges_in
    (fun k P => (D.complex k).isConvexPolyhedron
      (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1)
    (fun k P => (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2)
    x y isOpen_univ Set.univ_nonempty
  exact ⟨(Quiver.Path.nil.cons e).cons f, rfl⟩

variable {x y z : D.Point}

open CommonWallComplement

private theorem truncationMap_pathProduct_project (p : Quiver.Path x y) {k l : ℕ} (hkl : k ≤ l) :
    BCHGroup.truncationMap d ℒ hkl
      ((D.level l).toFiniteWallDiagram.pathProduct ((projectPrefunctor l).mapPath p)) =
        (D.level k).toFiniteWallDiagram.pathProduct ((projectPrefunctor k).mapPath p) := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l hkl ih =>
    rw [← BCHGroup.truncationMap_comp d ℒ hkl (Nat.le_succ l), MonoidHom.comp_apply,
      ← KSComplex.pathProduct_truncate]
    rw [D.compatible l _ _ ((vertices_projectPrefunctor l p).trans
      (vertices_projectPrefunctor (l + 1) p).symm), ih]

/-- The complete path product in the inverse limit of the truncated BCH groups. -/
def pathProduct (p : Quiver.Path x y) : d.completedBCHGroup ℒ :=
  ⟨fun k => (D.level k).toFiniteWallDiagram.pathProduct ((projectPrefunctor k).mapPath p),
    (mem_completedGroup_iff _ _).mpr fun k l hkl => by
      rw [PositiveDegrees.bchTower_map]
      exact D.truncationMap_pathProduct_project p hkl⟩

/-- Projecting the complete product computes the path product at the selected cutoff. -/
@[simp]
theorem projection_pathProduct (k : ℕ) (p : Quiver.Path x y) :
    CompletedGroup.projection k (D.pathProduct p) =
      (D.level k).toFiniteWallDiagram.pathProduct ((projectPrefunctor k).mapPath p) := by
  rw [CompletedGroup.projection_apply]
  rfl

private theorem projection_pathProduct_of_mapPath_eq (k : ℕ) (p : Quiver.Path x y)
    {q : Quiver.Path ((projectPrefunctor k).obj x) ((projectPrefunctor k).obj y)}
    (he : (projectPrefunctor k).mapPath p = q) :
    CompletedGroup.projection k (D.pathProduct p) =
      FreeGroup.lift (D.level k).label (q.crossingWord fun P => s.normal ((D.level k).degree P)) :=
  (D.projection_pathProduct k p).trans <|
    (congrArg (D.level k).toFiniteWallDiagram.pathProduct he).trans
      ((D.level k).pathProduct_toFiniteWallDiagram q)

-- After projection, the tower operations reduce to those of the corresponding BCH group.

/-- The constant path has identity product. -/
@[simp]
theorem pathProduct_nil : D.pathProduct (Quiver.Path.nil : Quiver.Path x x) = 1 := by
  apply CompletedGroup.ext
  intro k
  simp only [projection_pathProduct, Prefunctor.mapPath_nil,
    FiniteWallDiagram.pathProduct_nil, map_one]
  rfl

/-- Concatenation places the later path's product on the left. -/
@[simp]
theorem pathProduct_comp (p : Quiver.Path x y) (q : Quiver.Path y z) :
    D.pathProduct (p.comp q) = D.pathProduct q * D.pathProduct p := by
  apply CompletedGroup.ext
  intro k
  simp only [projection_pathProduct, Prefunctor.mapPath_comp,
    FiniteWallDiagram.pathProduct_comp, map_mul]
  rfl

/-- Reversal inverts the complete path product. -/
@[simp]
theorem pathProduct_reverse (p : Quiver.Path x y) :
    D.pathProduct p.reverse = (D.pathProduct p)⁻¹ := by
  apply CompletedGroup.ext
  intro k
  simp only [projection_pathProduct, Prefunctor.mapPath_reverse,
    FiniteWallDiagram.pathProduct_reverse,
    map_inv]
  rfl

/-- A completed diagram is consistent if it is consistent at every cutoff. -/
def IsConsistent : Prop := ∀ k, (D.level k).toFiniteWallDiagram.IsConsistent

/-- Consistency can be checked on the finite complexes independently. -/
theorem isConsistent_iff :
    D.IsConsistent ↔ ∀ k, (D.level k).toFiniteWallDiagram.IsConsistent := Iff.rfl

/-- Two completed diagrams are equivalent if their finite complexes are equivalent at every
cutoff. -/
def Equivalent (E : CompletedDiagram s d ℒ) : Prop :=
  ∀ k, (D.level k).toFiniteWallDiagram.Equivalent (E.level k).toFiniteWallDiagram

/-- Equivalence can be checked on the finite complexes independently. -/
theorem equivalent_iff {E : CompletedDiagram s d ℒ} :
    D.Equivalent E ↔
      ∀ k, (D.level k).toFiniteWallDiagram.Equivalent (E.level k).toFiniteWallDiagram := Iff.rfl

/-- A completed diagram is equivalent to itself. -/
@[refl]
theorem Equivalent.refl : D.Equivalent D := fun _ => .refl _

variable {D} in
/-- Equivalence of completed diagrams is symmetric. -/
@[symm]
theorem Equivalent.symm {E : CompletedDiagram s d ℒ} (he : D.Equivalent E) : E.Equivalent D :=
  fun k => (he k).symm

variable {D} in
/-- Equivalence of completed diagrams is transitive. -/
@[trans]
theorem Equivalent.trans {E F : CompletedDiagram s d ℒ} (h₁ : D.Equivalent E)
    (h₂ : E.Equivalent F) : D.Equivalent F :=
  fun k => (h₁ k).trans (h₂ k)

variable {D} in
/-- In a consistent completed diagram, the complete product depends only on the endpoints. -/
theorem IsConsistent.pathProduct_eq (hD : D.IsConsistent) (p q : Quiver.Path x y) :
    D.pathProduct p = D.pathProduct q := by
  apply CompletedGroup.ext
  intro k
  simp only [projection_pathProduct]
  exact ((isConsistent_iff D).mp hD k).pathProduct_eq _ _

variable {D} (hD : D.IsConsistent)

include hD in
/-- There is a unique common product for the all-order paths between two allowed points. -/
theorem IsConsistent.existsUnique_pathProduct (x y : D.Point) :
    ∃! a, ∀ p : Quiver.Path x y, D.pathProduct p = a := by
  obtain ⟨p, _⟩ := D.exists_path_length_eq_two x y
  exact ⟨D.pathProduct p, fun q => hD.pathProduct_eq q p, fun _ ha => (ha p).symm⟩

/-- Transport between allowed points of a consistent completed diagram is their common
all-order path product. -/
def IsConsistent.transport (x y : D.Point) : d.completedBCHGroup ℒ :=
  (hD.existsUnique_pathProduct x y).exists.choose

/-- Every all-order path computes transport between its endpoints. -/
theorem IsConsistent.pathProduct_eq_transport (p : Quiver.Path x y) :
    D.pathProduct p = hD.transport x y :=
  (hD.existsUnique_pathProduct x y).exists.choose_spec p

/-- The order-`k` transport is computed by any path between the given endpoints
admissible at order `k`. -/
theorem IsConsistent.projection_transport (k : ℕ)
    (p : AdmissiblePLPath (x.project k) (y.project k)) :
    CompletedGroup.projection k (hD.transport x y) =
      (D.level k).toFiniteWallDiagram.pathProduct p := by
  obtain ⟨q, _⟩ := D.exists_path_length_eq_two x y
  rw [← hD.pathProduct_eq_transport q, projection_pathProduct]
  exact ((isConsistent_iff D).mp hD k).pathProduct_eq _ p

/-- At each cutoff, completed transport projects to transport at the projected endpoints. -/
@[simp]
theorem IsConsistent.projection_transport_eq_transport
    (k : ℕ) (x y : D.Point) :
    CompletedGroup.projection k (hD.transport x y) =
      (D.isConsistent_iff.mp hD k).transport (x.project k) (y.project k) := by
  obtain ⟨p, _⟩ := D.exists_path_length_eq_two x y
  let q := (CommonWallComplement.projectPrefunctor k).mapPath p
  exact (hD.projection_transport k q).trans
    ((D.isConsistent_iff.mp hD k).pathProduct_eq_transport q)

/-- Transport from a point to itself is the identity. -/
@[simp]
theorem IsConsistent.transport_self : hD.transport x x = 1 :=
  (hD.pathProduct_eq_transport Quiver.Path.nil).symm.trans D.pathProduct_nil

/-- Successive transports compose with the later transport on the left. -/
@[simp]
theorem IsConsistent.transport_mul_transport :
    hD.transport y z * hD.transport x y = hD.transport x z := by
  obtain ⟨p, _⟩ := D.exists_path_length_eq_two x y
  obtain ⟨q, _⟩ := D.exists_path_length_eq_two y z
  rw [← hD.pathProduct_eq_transport q, ← hD.pathProduct_eq_transport p,
    ← D.pathProduct_comp, hD.pathProduct_eq_transport]

/-- Interchanging endpoints inverts transport. -/
theorem IsConsistent.transport_symm : hD.transport y x = (hD.transport x y)⁻¹ := by
  obtain ⟨p, _⟩ := D.exists_path_length_eq_two x y
  rw [← hD.pathProduct_eq_transport p.reverse, D.pathProduct_reverse, hD.pathProduct_eq_transport]

omit hD in
/-- Equivalent completed diagrams assign the same all-order product to paths with matching
ambient vertices. -/
theorem Equivalent.pathProduct_eq {E : CompletedDiagram s d ℒ} (he : D.Equivalent E)
    {x y : D.Point} {x' y' : E.Point} (p : Quiver.Path x y) (q : Quiver.Path x' y')
    (hpq : p.vertices.map CommonWallComplement.val = q.vertices.map CommonWallComplement.val) :
    D.pathProduct p = E.pathProduct q := by
  apply CompletedGroup.ext
  intro k
  simp only [projection_pathProduct]
  exact (he k).pathProduct_eq _ _ <|
    (vertices_projectPrefunctor k p).trans <| hpq.trans (vertices_projectPrefunctor k q).symm

variable (D) in
omit hD in
/-- Matching order-`k` admissible paths in two completed diagrams can be uniformly translated by
an arbitrarily small vector to matching all-order paths whose order-`k` projections retain both
finite path products. -/
theorem exists_translate_projection_pathProduct_eq (E : CompletedDiagram s d ℒ) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε)
    {x y : WallComplement (fun P : (D.complex k).walls => (P : Set V))}
    {x' y' : WallComplement (fun P : (E.complex k).walls => (P : Set V))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath x' y')
    (hpq : p.vertices.map WallComplement.val = q.vertices.map WallComplement.val) :
    ∃ (w : V) (u v : D.Point) (u' v' : E.Point) (p' : Quiver.Path u v) (q' : Quiver.Path u' v'),
      ‖w‖ < ε ∧
      p'.vertices.map CommonWallComplement.val = (p.vertices.map WallComplement.val).map (· + w) ∧
      q'.vertices.map CommonWallComplement.val = p'.vertices.map CommonWallComplement.val ∧
      CompletedGroup.projection k (D.pathProduct p') =
        (D.level k).toFiniteWallDiagram.pathProduct p ∧
      CompletedGroup.projection k (E.pathProduct q') =
        (E.level k).toFiniteWallDiagram.pathProduct q := by
  -- The two Boolean indices select the left and right order-k paths in the sum family.
  let a : Bool → ℕ ⊕ ℕ := fun b => cond b (.inr k) (.inl k)
  let x₀ : ∀ b,
      WallComplement (fun P : (Sum.elim D.complex E.complex (a b)).walls => (P : Set V)) :=
    fun b => match b with | false => x | true => x'
  let y₀ : ∀ b,
      WallComplement (fun P : (Sum.elim D.complex E.complex (a b)).walls => (P : Set V)) :=
    fun b => match b with | false => y | true => y'
  let pq : ∀ b, Quiver.Path (x₀ b) (y₀ b) := fun b => match b with | false => p | true => q
  obtain ⟨w, u₀, v₀, r, hw, hr, hcw⟩ := exists_translate_crossingWord_eq
    (Sum.elim D.complex E.complex) a
    (l := p.vertices.map WallComplement.val) (by simpa using p.vertices_ne_nil) hε pq
    (fun b => match b with | false => rfl | true => hpq.symm)
    (fun b => match b with
      | false => fun P => s.normal ((D.level k).degree P)
      | true => fun P => s.normal ((E.level k).degree P))
  let u : D.Point := u₀.reindex Sum.inl
  let v : D.Point := v₀.reindex Sum.inl
  let u' : E.Point := u₀.reindex Sum.inr
  let v' : E.Point := v₀.reindex Sum.inr
  let p' : Quiver.Path u v := (reindexPrefunctor Sum.inl).mapPath r
  let q' : Quiver.Path u' v' := (reindexPrefunctor Sum.inr).mapPath r
  refine ⟨w, u, v, u', v', p', q', hw,
    (vertices_reindexPrefunctor Sum.inl r).trans hr,
    (vertices_reindexPrefunctor Sum.inr r).trans (vertices_reindexPrefunctor Sum.inl r).symm,
    ?_, ?_⟩
  · refine (D.projection_pathProduct_of_mapPath_eq k p'
      (mapPath_projectPrefunctor_reindexPrefunctor Sum.inl k r)).trans ?_
    rw [KSComplex.pathProduct_toFiniteWallDiagram]
    exact congrArg (FreeGroup.lift (D.level k).label) (hcw false)
  · refine (E.projection_pathProduct_of_mapPath_eq k q'
      (mapPath_projectPrefunctor_reindexPrefunctor Sum.inr k r)).trans ?_
    rw [KSComplex.pathProduct_toFiniteWallDiagram]
    exact congrArg (FreeGroup.lift (E.level k).label) (hcw true)

omit hD in
/-- Two completed diagrams are equivalent if their all-order products agree on all matching
common paths. -/
theorem Equivalent.of_pathProduct_eq {E : CompletedDiagram s d ℒ}
    (h : ∀ ⦃x y : D.Point⦄ ⦃x' y' : E.Point⦄ (p : Quiver.Path x y) (q : Quiver.Path x' y'),
      p.vertices.map CommonWallComplement.val = q.vertices.map CommonWallComplement.val →
        D.pathProduct p = E.pathProduct q) :
    D.Equivalent E := by
  intro k
  refine (FiniteWallDiagram.equivalent_iff _ _).mpr fun x y x' y' p q hpq => ?_
  obtain ⟨_, _, _, _, _, p', q', -, -, hq'p', hp', hq'⟩ :=
    D.exists_translate_projection_pathProduct_eq E k one_pos p q hpq
  rw [← hp', ← hq', h p' q' hq'p'.symm]

variable (D) in
omit hD in
/-- Two completed diagrams are equivalent if and only if their all-order products agree on all
matching common paths. -/
theorem equivalent_iff_pathProduct_eq {E : CompletedDiagram s d ℒ} :
    D.Equivalent E ↔
      ∀ ⦃x y : D.Point⦄ ⦃x' y' : E.Point⦄ (p : Quiver.Path x y) (q : Quiver.Path x' y'),
        p.vertices.map CommonWallComplement.val = q.vertices.map CommonWallComplement.val →
          D.pathProduct p = E.pathProduct q :=
  ⟨fun he _ _ _ _ p q hpq => he.pathProduct_eq p q hpq, Equivalent.of_pathProduct_eq⟩

end CompletedDiagram
end TauCeti
