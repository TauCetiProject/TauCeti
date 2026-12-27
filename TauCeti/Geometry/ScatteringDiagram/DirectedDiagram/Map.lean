/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Assembly
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Map
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Truncation
-- A polygonal path is indexed by the supports. The wall fields compute here so that
-- restriction along the surviving indices has exactly the mapped support family.
import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.Map
import TauCeti.Geometry.ScatteringDiagram.Path.Restriction.Consistency

/-!
# Changing the coefficients of directed scattering diagrams

A fixed-degree map of the homogeneous wall spaces acts on each indexed wall. At each order,
the mapped diagram keeps just the walls with nonidentity projected labels when computing
transport. Its transport along a path for the original diagram is the image of the original
transport. This gives functoriality and preservation of consistency, transport equivalence and
outgoing completions.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Map/Basic.lean` and
`DirectedDiagram/Map/Equivalence.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commits
`b8e87a259d4a511370e5f8365cc9bc604614d979` and `89e818a8131530bb5a695081c1a5b01653ff6fea`
(Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

open CategoryTheory Opposite Set TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

variable {Γ Λ R V ι κ L L' L'' : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {d : PositiveDegrees Γ} {i : Λ →+ V} {h : Toric.IsIntegralLattice i}
  {ℒ : Γ → Submodule R L} {ℳ : Γ → Submodule R L'} {ℋ : Γ → Submodule R L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading d ℳ] [IsPositiveGrading d ℋ]
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ ℳ} {H'' : DirectedWallSpaces ρ ℋ}
  (D : DirectedDiagram (d := d) h H ι)
  (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
  (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m)

/-- Apply a fixed-degree coefficient map to the label of each indexed wall of the diagram. -/
def map : DirectedDiagram (d := d) h H' ι where
  wall j := (D.wall j).map f hf
  finite_active := by
    simpa only [DirectedWall.map_label] using
      (f.restrictScalars ℚ).hasFiniteSupport_completedMap D.finite_active

/-- The mapped diagram carries the mapped wall at each original index. -/
@[simp]
theorem map_wall (j : ι) : (D.map f hf).wall j = (D.wall j).map f hf := (rfl)

variable {D} in
/-- Changing coefficients preserves full affine hyperplane supports. -/
theorem HasFullHyperplaneWalls.map (hD : D.HasFullHyperplaneWalls)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).HasFullHyperplaneWalls := by
  rw [hasFullHyperplaneWalls_iff] at hD ⊢
  intro j
  simpa only [map_wall, DirectedWall.map_support, DirectedWall.map_normal] using hD j

/-- Truncate the coefficients of a directed diagram by the degree ideal at order `k`. -/
def truncate (k : ℕ) : DirectedDiagram (d := d) h (H.truncated d k) ι :=
  D.map (GradedLieHom.truncation d ℒ k) (fun _ _ _ => H.truncation_mem_truncated_wall d k)

/-- Truncating a diagram applies the canonical degree quotient to its coefficients. -/
theorem truncate_def (k : ℕ) :
    D.truncate k = D.map (GradedLieHom.truncation d ℒ k)
      (fun _ _ _ => H.truncation_mem_truncated_wall d k) := (rfl)

/-- At each index the truncated diagram carries the image of the corresponding wall. -/
@[simp]
theorem truncate_wall (k : ℕ) (j : ι) :
    (D.truncate k).wall j = (D.wall j).map (GradedLieHom.truncation d ℒ k)
      (fun _ _ _ => H.truncation_mem_truncated_wall d k) := (rfl)

/-- The identity on coefficients fixes every indexed diagram. -/
@[simp]
theorem map_id : D.map (GradedLieHom.id ℒ) (fun _ _ _ hx => by simpa using hx) = D := by
  apply DirectedDiagram.ext
  funext j
  simp

/-- Successive coefficient maps of diagrams agree with any fixed-degree map acting as their
composite. -/
theorem map_map (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (hg : ∀ n m, ∀ x ∈ H'.wall n m, g x ∈ H''.wall n m)
    (k : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hk : ∀ x, k x = g (f x)) :
    (D.map f hf).map g hg = D.map k
      (fun n m x hx => hk x ▸ hg n m (f x) (hf n m x hx)) := by
  apply DirectedDiagram.ext
  funext j
  simpa only [map_wall] using (D.wall j).map_map f hf g hg k hk

/-- The order-`k` image of a label is obtained by mapping the order-`k` source label. -/
theorem projection_map_wall (k : ℕ) (j : ι) :
    projection k ((D.map f hf).wall j).label =
      BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le)
        (projection k (D.wall j).label) := by
  rw [map_wall, DirectedWall.map_label, GradedLieHom.projection_completedMap_of_le
    _ (PositiveDegreeMap.id_modulus k).le, LieHom.restrictScalars_self]

/-- Changing coefficients can only remove active walls at each cutoff. -/
theorem active_map_subset (k : ℕ) : (D.map f hf).active k ⊆ D.active k := by
  intro j hj
  have hne := ((D.map f hf).mem_active k j).mp hj
  rw [projection_map_wall] at hne
  exact (D.mem_active k j).mpr fun he => hne (he ▸ map_one _)

/-- A path for the original diagram gives a path for the mapped diagram by forgetting the
walls whose projected label becomes the identity. -/
def mapLevelPath (k : ℕ) :
    WallComplement (D.levelSupport k) ⥤q WallComplement ((D.map f hf).levelSupport k) :=
  WallComplement.restrictPrefunctor (D.levelSupport k)
    (Set.inclusion (D.active_map_subset f hf k))

/-- The path map leaves each vertex at the same point in the ambient space. -/
@[simp]
theorem mapLevelPath_obj_val (k : ℕ) (x : WallComplement (D.levelSupport k)) :
    ((D.mapLevelPath f hf k).obj x).val = x.val := (rfl)

private def levelBCHMap (k : ℕ) :
    BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) k) →*
      BCHGroup (d.truncatedLie (fun n => (ℳ n).restrictScalars ℚ) k) :=
  BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le)

private theorem eq_one_of_notMem_range_activeInclusion (k : ℕ) (j : D.active k)
    (hj : j ∉ range (Set.inclusion (D.active_map_subset f hf k))) :
    BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le)
      (projection k (D.wall j).label) = 1 := by
  by_contra hn
  refine hj ⟨⟨j.val, ((D.map f hf).mem_active k j.val).mpr ?_⟩, Subtype.ext rfl⟩
  rw [projection_map_wall]
  exact hn

/-- Transport along an original path maps to transport along the resulting restricted path. -/
theorem map_levelPathProduct (k : ℕ) {x y : WallComplement (D.levelSupport k)}
    (p : AdmissiblePLPath x y) :
    BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le)
      (D.levelPathProduct k p) =
      (D.map f hf).levelPathProduct k ((D.mapLevelPath f hf k).mapPath p) := by
  let F := levelBCHMap f k
  let ν (j : D.active k) := h.realCharacter (D.wall j).normal
  let c (j : D.active k) := projection k (D.wall j).label
  let e := Set.inclusion (D.active_map_subset f hf k)
  have hc := D.commute_projection_of_affineSpan_eq k
  rw [levelPathProduct_def, levelPathProduct_def]
  refine (Quiver.Path.map_wallPathProduct ν c hc F p).trans ?_
  symm
  refine p.wallPathProduct_restrict_congr (f := e) (Set.inclusion_injective _)
    (funext fun j => ?_) (funext fun j => D.projection_map_wall f hf k j.val)
    (D.eq_one_of_notMem_range_activeInclusion f hf k)
  simp [ν, e]

variable {D} in
/-- Consistency at a cutoff is preserved even if some active labels become trivial. -/
theorem IsLevelConsistent.map {k : ℕ} (hD : D.IsLevelConsistent k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).IsLevelConsistent k := by
  let := h.finiteDimensional
  let F := levelBCHMap f k
  let ν (j : D.active k) := h.realCharacter (D.wall j).normal
  let c (j : D.active k) := projection k (D.wall j).label
  have hc : WallComplement.IsConsistent ν c (D.commute_projection_of_affineSpan_eq k) := by
    rw [WallComplement.isConsistent_iff]
    intro x y p q
    simpa only [levelPathProduct_def] using hD.levelPathProduct_eq p q
  let e := Set.inclusion (D.active_map_subset f hf k)
  have hr := (hc.map F).restrict e (Set.inclusion_injective _)
    (D.eq_one_of_notMem_range_activeInclusion f hf k)
    (fun j => (D.wall j).isConvexPolyhedron) (fun j => (D.wall j).finrank_direction_add_one)
    (fun j => (D.wall (e j)).direction_support.ge)
  have hν : (fun j : (D.map f hf).active k => h.realCharacter ((D.map f hf).wall j).normal) =
      ν ∘ e := by
    funext j
    simp [ν, e]
  have hl : (fun j : (D.map f hf).active k => projection k ((D.map f hf).wall j).label) =
      (fun j => F (c j)) ∘ e :=
    funext fun j => D.projection_map_wall f hf k j.val
  refine ((D.map f hf).isLevelConsistent_iff k).mpr fun x y p q => ?_
  rw [levelPathProduct_def, levelPathProduct_def]
  exact (Quiver.Path.wallPathProduct_congr p hν hl).trans
    ((hr.wallPathProduct_eq p q).trans (Quiver.Path.wallPathProduct_congr q hν hl).symm)

variable {D} in
/-- A consistent indexed diagram remains consistent after changing coefficients. -/
theorem IsConsistent.map (hD : D.IsConsistent)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).IsConsistent :=
  (isConsistent_iff _).mpr fun k => ((isConsistent_iff _).mp hD k).map f hf

variable {D} in
/-- Changing coefficients sends an outgoing completion to one of the mapped initial diagram. -/
theorem IsOutgoingCompletion.map {E : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    (hE : D.IsOutgoingCompletion E) (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).IsOutgoingCompletion (E.map f hf) where
  wall_inl j := by simp only [map_wall, hE.wall_inl]
  outgoing j := by simpa only [map_wall, DirectedWall.outgoing_map_iff] using hE.outgoing j
  consistent := hE.consistent.map f hf

private theorem exists_mapTransportShift {E : DirectedDiagram (d := d) h H κ} {a k : ℕ}
    (P : WallComplement (D.levelSupport a) ⥤q WallComplement ((D.map f hf).levelSupport k))
    (Q : WallComplement (E.levelSupport a) ⥤q WallComplement ((E.map f hf).levelSupport k))
    (hP : ∀ z, (P.obj z).val = z.val) (hQ : ∀ z, (Q.obj z).val = z.val)
    (x : WallComplement ((D.map f hf).levelSupport k))
    (x' : WallComplement ((E.map f hf).levelSupport k)) (hx : x.val = x'.val) :
    ∃ (zD : WallComplement (D.levelSupport a)) (zE : WallComplement (E.levelSupport a))
      (p : AdmissiblePLPath x (P.obj zD)) (q : AdmissiblePLPath x' (Q.obj zE)),
      zD.val = zE.val ∧ (D.map f hf).levelPathProduct k p = 1 ∧
        (E.map f hf).levelPathProduct k q = 1 := by
  obtain ⟨z, u, v, p, q, hu, hv, hp, hq⟩ :=
    (D.map f hf).exists_levelTransportShift (Sum.elim (D.levelSupport a) (E.levelSupport a))
      (Sum.rec
        (D.affineSpan_levelSupport_ne_top a)
        (E.affineSpan_levelSupport_ne_top a)) (E.map f hf) k x x' hx
  let zD : WallComplement (D.levelSupport a) := ⟨z.val, fun j => z.notMem (Sum.inl j)⟩
  let zE : WallComplement (E.levelSupport a) := ⟨z.val, fun j => z.notMem (Sum.inr j)⟩
  have hu' : u = P.obj zD := WallComplement.ext (hu.trans (hP zD).symm)
  have hv' : v = Q.obj zE := WallComplement.ext (hv.symm.trans (hQ zE).symm)
  subst u v
  exact ⟨zD, zE, p, q, rfl, hp, hq⟩

variable {D} in
/-- Changing coefficients preserves finite-order transport equivalence, even when some labels
become trivial and open new admissible paths. -/
theorem LevelTransportEquiv.map {E : DirectedDiagram (d := d) h H κ} {k : ℕ}
    (hDE : D.LevelTransportEquiv E k) (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).LevelTransportEquiv (E.map f hf) k := by
  have hD := ((D.levelTransportEquiv_self_iff k).mp (hDE.trans hDE.symm)).map f hf
  have hE := ((E.levelTransportEquiv_self_iff k).mp (hDE.symm.trans hDE)).map f hf
  refine levelTransportEquiv_of_mapPath (D.mapLevelPath f hf k) (E.mapLevelPath f hf k)
    hD hE (D.exists_mapTransportShift f hf _ _
      (D.mapLevelPath_obj_val f hf k) (E.mapLevelPath_obj_val f hf k)) ?_
  intro _ _ _ _ p q hx hy
  rw [← D.map_levelPathProduct f hf k p, ← E.map_levelPathProduct f hf k q,
    (D.levelTransportEquiv_iff E k).mp hDE p q hx hy]

variable {D} in
/-- Changing coefficients preserves transport equivalence at every cutoff. -/
theorem TransportEquiv.map {E : DirectedDiagram (d := d) h H κ} (hDE : D.TransportEquiv E)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).TransportEquiv (E.map f hf) :=
  ((D.map f hf).transportEquiv_iff (E.map f hf)).mpr fun k =>
    ((D.transportEquiv_iff E).mp hDE k).map f hf

section Truncation

variable {D}

/-- Truncating the coefficients preserves full affine hyperplane supports. -/
theorem HasFullHyperplaneWalls.truncate (hD : D.HasFullHyperplaneWalls) (k : ℕ) :
    (D.truncate k).HasFullHyperplaneWalls := by
  rw [truncate_def]
  exact hD.map _ _

/-- Truncating the coefficients preserves consistency. -/
theorem IsConsistent.truncate (hD : D.IsConsistent) (k : ℕ) :
    (D.truncate k).IsConsistent := by
  rw [truncate_def]
  exact hD.map _ _

/-- Truncating a completion gives an outgoing completion of the truncated input. -/
theorem IsOutgoingCompletion.truncate {E : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    (hE : D.IsOutgoingCompletion E) (k : ℕ) :
    (D.truncate k).IsOutgoingCompletion (E.truncate k) := by
  rw [truncate_def, truncate_def]
  exact hE.map _ _

/-- Truncating the coefficients preserves transport equivalence at each cutoff. -/
theorem LevelTransportEquiv.truncate {E : DirectedDiagram (d := d) h H κ} {l : ℕ}
    (hDE : D.LevelTransportEquiv E l) (k : ℕ) :
    (D.truncate k).LevelTransportEquiv (E.truncate k) l := by
  rw [truncate_def, truncate_def]
  exact hDE.map _ _

/-- Truncating the coefficients preserves all-order transport equivalence. -/
theorem TransportEquiv.truncate {E : DirectedDiagram (d := d) h H κ}
    (hDE : D.TransportEquiv E) (k : ℕ) :
    (D.truncate k).TransportEquiv (E.truncate k) := by
  rw [truncate_def, truncate_def]
  exact hDE.map _ _

-- A path product mapped to the truncated coefficients factors through the retained order.
private theorem truncate_levelBCHMap_factor (k l a : ℕ) (hka : k ≤ a) (hla : l ≤ a) :
    levelBCHMap (GradedLieHom.truncation d ℒ k) l ∘
        BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hla =
      BCHGroup.map
        ((d.truncatedRestrictScalarsEquiv (R := ℚ) (d.truncatedGrading ℒ k) l).symm.toLieHom.comp
          (((d.degreeIdeal (d.truncatedGrading ℒ k) l).mkQ.restrictScalars ℚ).comp
            (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k).toLieHom)) ∘
        BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hka := by
  funext g
  apply BCHGroup.log.injective
  obtain ⟨x, hx⟩ := (d.degreeIdeal (fun n => (ℒ n).restrictScalars ℚ) a).surjective_mkQ
    (BCHGroup.log g)
  simp only [Function.comp_apply, levelBCHMap, BCHGroup.log_map, BCHGroup.log_truncationMap,
    ← hx, PositiveDegrees.truncationMap_mk, LieIdeal.mkQ_apply, GradedLieHom.truncatedMap_mk,
    GradedLieHom.restrictScalars_apply, GradedLieHom.truncation_apply, LieHom.comp_apply,
    PositiveDegrees.truncatedRestrictScalarsEquiv_mk,
    PositiveDegrees.truncatedRestrictScalarsEquiv_symm_mk, LieHom.restrictScalars_apply,
    LieEquiv.coe_toLieHom]

private theorem truncate_levelBCHMap_injective (k : ℕ) :
    Function.Injective (levelBCHMap (GradedLieHom.truncation d ℒ k) k) := by
  have hbot : d.degreeIdeal (d.truncatedGrading ℒ k) k = ⊥ := by
    apply LieSubmodule.toSubmodule_injective
    simpa [PositiveDegrees.degreeSubmodule_def] using
      fun n hn => d.truncatedGrading_eq_bot ℒ (n := n) (k := k) hn
  have hmk : Function.Injective (d.degreeIdeal (d.truncatedGrading ℒ k) k).mkQ :=
    (LieHom.ker_eq_bot _).mp (by rw [LieIdeal.mkQ_ker, hbot])
  have hfactor := truncate_levelBCHMap_factor (d := d) (ℒ := ℒ) k k k le_rfl le_rfl
  intro x y he
  have hf := fun z => congrFun hfactor z
  simp only [BCHGroup.truncationMap_refl, Function.comp_apply, MonoidHom.id_apply] at hf
  rw [hf, hf] at he
  apply BCHGroup.log.injective
  exact (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k).injective
    (hmk ((d.truncatedRestrictScalarsEquiv (R := ℚ) (d.truncatedGrading ℒ k) k).symm.injective
      (by simpa only [BCHGroup.log_map, LieHom.comp_apply, LieHom.restrictScalars_apply,
        LieEquiv.coe_toLieHom] using congrArg BCHGroup.log he)))

/-- The truncated diagrams agree at all orders exactly when the original diagrams agree at
the retained order. -/
theorem transportEquiv_truncate_iff {E : DirectedDiagram (d := d) h H κ}
    (hD : D.IsConsistent) (hE : E.IsConsistent) (k : ℕ) :
    (D.truncate k).TransportEquiv (E.truncate k) ↔ D.LevelTransportEquiv E k := by
  rw [truncate_def, truncate_def, transportEquiv_iff]
  set f := GradedLieHom.truncation d ℒ k
  set hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ (H.truncated d k).wall n m :=
    fun _ _ _ => H.truncation_mem_truncated_wall d k
  constructor
  · intro he
    refine (D.levelTransportEquiv_iff E k).mpr fun _ _ _ _ p q hx hy => ?_
    apply truncate_levelBCHMap_injective (d := d) (ℒ := ℒ) k
    rw [levelBCHMap, D.map_levelPathProduct f hf k p, E.map_levelPathProduct f hf k q]
    exact ((D.map f hf).levelTransportEquiv_iff _ k).mp (he k) _ _ hx hy
  · intro he l
    -- Work with paths admissible at both the retained and the requested order.
    let a := max k l
    let hka : k ≤ a := le_max_left k l
    let hla : l ≤ a := le_max_right k l
    let PD : WallComplement (D.levelSupport a) ⥤q WallComplement (D.levelSupport l) :=
      WallComplement.restrictPrefunctor (D.levelSupport a)
      (Set.inclusion (D.active_mono hla))
    let PE : WallComplement (E.levelSupport a) ⥤q WallComplement (E.levelSupport l) :=
      WallComplement.restrictPrefunctor (E.levelSupport a)
      (Set.inclusion (E.active_mono hla))
    refine levelTransportEquiv_of_mapPath (PD ⋙q D.mapLevelPath f hf l)
      (PE ⋙q E.mapLevelPath f hf l) ((isConsistent_iff _).mp (hD.map f hf) l)
      ((isConsistent_iff _).mp (hE.map f hf) l)
      (D.exists_mapTransportShift f hf _ _ (fun _ => rfl) (fun _ => rfl)) ?_
    intro _ _ _ _ p q hx hy
    simp only [Prefunctor.mapPath_comp_apply]
    -- The path restrictions use the definitional identification of supports at surviving indices.
    erw [← D.map_levelPathProduct f hf, ← E.map_levelPathProduct f hf,
      ← D.truncationMap_levelPathProduct hla p, ← E.truncationMap_levelPathProduct hla q]
    simp only [PositiveDegrees.bchTower_map_apply]
    have hfactor := truncate_levelBCHMap_factor (d := d) (ℒ := ℒ) k l a hka hla
    have hleft := congrFun hfactor (D.levelPathProduct a p)
    have hright := congrFun hfactor (E.levelPathProduct a q)
    have heq := (D.levelTransportEquiv_iff E k).mp he
      ((WallComplement.restrictPrefunctor (D.levelSupport a)
        (Set.inclusion (D.active_mono hka))).mapPath p)
      ((WallComplement.restrictPrefunctor (E.levelSupport a)
        (Set.inclusion (E.active_mono hka))).mapPath q) hx hy
    rw [← D.truncationMap_levelPathProduct hka p, ← E.truncationMap_levelPathProduct hka q] at heq
    simp only [PositiveDegrees.bchTower_map_apply] at heq
    exact hleft.trans ((congrArg _ heq).trans hright.symm)

end Truncation

end TauCeti.DirectedDiagram
