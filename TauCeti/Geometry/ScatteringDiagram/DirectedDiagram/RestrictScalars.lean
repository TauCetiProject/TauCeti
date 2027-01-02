/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Equivalence.Functoriality
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Map
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.RestrictScalars
-- A polygonal path is indexed by the supports. The wall fields compute here so that
-- reindexing active walls gives the exact restricted and mapped support families.
import all TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Map
import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.Map
import all TauCeti.Geometry.ScatteringDiagram.DirectedWall.RestrictScalars

/-!
# Restriction of scalars for directed scattering diagrams

Restricting scalars in every wall of a directed diagram `D` over a commutative `ℚ`-algebra `R`
to a smaller `ℚ`-algebra `K` yields `D.restrictScalars K` for `H.restrictScalars K` with the
same active walls at every cutoff (`active_restrictScalars`) and path products transported by
the inverse finite scalar-tower comparison (`levelPathProduct_restrictScalars`). Hence scalar
restriction preserves and reflects consistency, equivalence, transport equivalence and outgoing
completions.

Composing with `DirectedDiagram.map` and `ofRestrictScalars` yields cross-ring coefficient
changes (`mapRestrictScalars`), preserving consistency, equivalence, transport equivalence and
outgoing completions even when projected labels vanish and for noncommuting successive crossings.

For the wall-crossing formalism see Kontsevich and Soibelman,
[arXiv:1303.3253v2](https://arxiv.org/abs/1303.3253v2), §2.1.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/RestrictScalars.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0, copyright 2026 Mei contributors,
author: Claude Code). Coefficient ring changes follow T. Mandel, *Scattering diagrams, theta
functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Example 2.1(i).
-/

public section

noncomputable section

open Set TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

variable {Γ Λ K R V ι L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing K] [CommRing R] [Algebra ℚ K] [Algebra ℚ R] [SMul K R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra K L] [LieAlgebra ℚ L]
  [IsScalarTower K R L] [IsScalarTower ℚ K L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

section Restrict

variable (K) in
/-- Restrict the scalars of every wall of a directed diagram, retaining its index. -/
def restrictScalars (D : DirectedDiagram (d := d) h H ι) :
    DirectedDiagram (d := d) h (H.restrictScalars K) ι where
  wall j := (D.wall j).restrictScalars K
  finite_active k := (D.finite_active k).subset fun j hj => by
    simpa only [Function.mem_mulSupport, ne_eq,
      DirectedWall.projection_restrictScalars_label_eq_one_iff] using hj

/-- Undo the restriction of scalars of every wall of a directed diagram. -/
def ofRestrictScalars (D : DirectedDiagram (d := d) h (H.restrictScalars K) ι) :
    DirectedDiagram (d := d) h H ι where
  wall j := (D.wall j).ofRestrictScalars
  finite_active k := (D.finite_active k).subset fun j hj => by
    rw [Function.mem_mulSupport, ne_eq,
      ← DirectedWall.projection_restrictScalars_label_eq_one_iff (K := K),
      DirectedWall.restrictScalars_ofRestrictScalars] at hj
    exact hj

variable (D : DirectedDiagram (d := d) h H ι)
  (D' : DirectedDiagram (d := d) h (H.restrictScalars K) ι)

@[simp] theorem restrictScalars_wall (j : ι) :
    (D.restrictScalars K).wall j = (D.wall j).restrictScalars K := (rfl)
@[simp] theorem ofRestrictScalars_wall (j : ι) :
    D'.ofRestrictScalars.wall j = (D'.wall j).ofRestrictScalars := (rfl)
@[simp] theorem ofRestrictScalars_restrictScalars : (D.restrictScalars K).ofRestrictScalars = D :=
  DirectedDiagram.ext (funext fun _ => by simp)
@[simp] theorem restrictScalars_ofRestrictScalars : D'.ofRestrictScalars.restrictScalars K = D' :=
  DirectedDiagram.ext (funext fun _ => by simp)
@[simp] theorem active_restrictScalars (k : ℕ) : (D.restrictScalars K).active k = D.active k := by
  ext j
  rw [mem_active, mem_active, restrictScalars_wall, ne_eq,
    DirectedWall.projection_restrictScalars_label_eq_one_iff]

/-- Undoing scalar restriction leaves the active walls at each cutoff unchanged. -/
@[simp] theorem active_ofRestrictScalars (k : ℕ) : D'.ofRestrictScalars.active k = D'.active k := by
  rw [← active_restrictScalars (K := K), restrictScalars_ofRestrictScalars]

variable (K) in
/-- Paths avoiding the active walls of `D` avoid those of its restriction, keeping vertices. -/
def restrictScalarsLevelPath (k : ℕ) :
    WallComplement (D.levelSupport k) ⥤q WallComplement ((D.restrictScalars K).levelSupport k) :=
  WallComplement.restrictPrefunctor (D.levelSupport k)
    (Set.equivOfEq (D.active_restrictScalars (K := K) k))

variable (K) in
/-- Paths avoiding the active walls of the restriction avoid those of `D`, keeping vertices. -/
def ofRestrictScalarsLevelPath (k : ℕ) :
    WallComplement ((D.restrictScalars K).levelSupport k) ⥤q WallComplement (D.levelSupport k) :=
  WallComplement.restrictPrefunctor ((D.restrictScalars K).levelSupport k)
    (Set.equivOfEq (D.active_restrictScalars (K := K) k).symm)

@[simp] theorem restrictScalarsLevelPath_obj_val (k : ℕ) (x : WallComplement (D.levelSupport k)) :
    ((D.restrictScalarsLevelPath K k).obj x).val = x.val := (rfl)
@[simp] theorem ofRestrictScalarsLevelPath_obj_val (k : ℕ)
    (x : WallComplement ((D.restrictScalars K).levelSupport k)) :
    ((D.ofRestrictScalarsLevelPath K k).obj x).val = x.val := (rfl)

/-- The finite path product of the restriction along a transported path is the image of the
original product under the inverse finite scalar-tower comparison. -/
theorem levelPathProduct_restrictScalars (k : ℕ)
    {x y : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x y) :
    (D.restrictScalars K).levelPathProduct k ((D.restrictScalarsLevelPath K k).mapPath p) =
      (d.truncatedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ k).symm
        (D.levelPathProduct k p) := by
  let e := Set.equivOfEq (D.active_restrictScalars (K := K) k)
  let F := (d.truncatedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ k).symm.toMonoidHom
  rw [levelPathProduct_def, levelPathProduct_def]
  refine (p.wallPathProduct_restrict_congr (f := e) e.injective
    (funext fun j => by simp [e]) (funext fun j => ?_)
    (fun j hj => (hj (e.surjective j)).elim)).trans
    (Quiver.Path.map_wallPathProduct _ _ _ F p).symm
  simp only [F, MulEquiv.coe_toMonoidHom, restrictScalars_wall, DirectedWall.restrictScalars_label,
    PositiveDegrees.projection_completedBCHRestrictScalarsTransEquiv_symm]
  -- The equivalence of active sets preserves the underlying wall index by definition.
  rfl

/-- A finite path product of the restriction is computed by the corresponding path of `D`. -/
theorem levelPathProduct_restrictScalars_eq (k : ℕ)
    {x y : WallComplement ((D.restrictScalars K).levelSupport k)} (p : AdmissiblePLPath x y) :
    (D.restrictScalars K).levelPathProduct k p =
      (d.truncatedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ k).symm
        (D.levelPathProduct k ((D.ofRestrictScalarsLevelPath K k).mapPath p)) := by
  rw [← levelPathProduct_restrictScalars, levelPathProduct_def, levelPathProduct_def]
  refine Quiver.Path.wallPathProduct_eq_of_map_vertices_eq _ _ _ p _ ?_
  simp only [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def,
    restrictScalarsLevelPath_obj_val, ofRestrictScalarsLevelPath_obj_val]

variable {D}

/-- Restriction of scalars preserves and reflects consistency at every order. -/
@[simp]
theorem isLevelConsistent_restrictScalars_iff {k : ℕ} :
    (D.restrictScalars K).IsLevelConsistent k ↔ D.IsLevelConsistent k := by
  rw [isLevelConsistent_iff, isLevelConsistent_iff]
  refine ⟨fun hD _ _ p q => ?_, fun hD _ _ p q => ?_⟩
  · apply (d.truncatedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ k).symm.injective
    rw [← levelPathProduct_restrictScalars, ← levelPathProduct_restrictScalars]
    exact hD _ _
  · rw [levelPathProduct_restrictScalars_eq, levelPathProduct_restrictScalars_eq, hD]

/-- Restriction of scalars preserves and reflects consistency. -/
@[simp]
theorem isConsistent_restrictScalars_iff : (D.restrictScalars K).IsConsistent ↔ D.IsConsistent :=
  (isConsistent_iff _).trans <| (forall_congr' fun _ => isLevelConsistent_restrictScalars_iff).trans
    (isConsistent_iff _).symm

/-- Restriction of scalars preserves and reflects order-`k` equivalence. -/
@[simp]
theorem levelEquivalent_restrictScalars_iff {κ : Type*} {E : DirectedDiagram (d := d) h H κ}
    {k : ℕ} :
    (D.restrictScalars K).LevelEquivalent (E.restrictScalars K) k ↔ D.LevelEquivalent E k := by
  rw [levelEquivalent_iff, levelEquivalent_iff]
  refine ⟨fun hDE _ _ _ _ p q hpq => ?_, fun hDE _ _ _ _ p q hpq => ?_⟩
  · apply (d.truncatedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ k).symm.injective
    rw [← levelPathProduct_restrictScalars, ← levelPathProduct_restrictScalars]
    exact hDE _ _ (by simpa [Function.comp_def] using hpq)
  · rw [levelPathProduct_restrictScalars_eq, levelPathProduct_restrictScalars_eq]
    exact congrArg _ (hDE _ _ (by simpa [Function.comp_def] using hpq))

/-- Restriction of scalars preserves and reflects equivalence. -/
@[simp]
theorem equivalent_restrictScalars_iff {κ : Type*} {E : DirectedDiagram (d := d) h H κ} :
    (D.restrictScalars K).Equivalent (E.restrictScalars K) ↔ D.Equivalent E := by
  simp only [equivalent_iff, levelEquivalent_restrictScalars_iff]

/-- Restriction of scalars preserves and reflects finite-order transport equivalence. -/
@[simp]
theorem levelTransportEquiv_restrictScalars_iff {κ : Type*} {E : DirectedDiagram (d := d) h H κ}
    {k : ℕ} :
    (D.restrictScalars K).LevelTransportEquiv (E.restrictScalars K) k ↔
      D.LevelTransportEquiv E k := by
  simp only [levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent,
    isLevelConsistent_restrictScalars_iff, levelEquivalent_restrictScalars_iff]

/-- Restriction of scalars preserves and reflects transport equivalence. -/
@[simp]
theorem transportEquiv_restrictScalars_iff {κ : Type*} {E : DirectedDiagram (d := d) h H κ} :
    (D.restrictScalars K).TransportEquiv (E.restrictScalars K) ↔ D.TransportEquiv E := by
  simp only [transportEquiv_iff, levelTransportEquiv_restrictScalars_iff]

/-- Restriction of scalars preserves and reflects outgoing completions. -/
@[simp]
theorem isOutgoingCompletion_restrictScalars_iff {κ : Type*}
    {E : DirectedDiagram (d := d) h H (ι ⊕ κ)} :
    (D.restrictScalars K).IsOutgoingCompletion (E.restrictScalars K) ↔
      D.IsOutgoingCompletion E :=
  ⟨fun hE => ⟨fun j => by
      simpa only [restrictScalars_wall, DirectedWall.ofRestrictScalars_restrictScalars] using
        congrArg DirectedWall.ofRestrictScalars (hE.wall_inl j),
    fun j => by simpa only [restrictScalars_wall, DirectedWall.outgoing_restrictScalars_iff] using
      hE.outgoing j, isConsistent_restrictScalars_iff.mp hE.consistent⟩,
   fun hE => ⟨fun j => by rw [restrictScalars_wall, restrictScalars_wall, hE.wall_inl j],
    fun j => by simpa only [restrictScalars_wall, DirectedWall.outgoing_restrictScalars_iff] using
      hE.outgoing j, isConsistent_restrictScalars_iff.mpr hE.consistent⟩⟩

end Restrict

section Map

variable {S L' : Type*} [CommRing S] [Algebra ℚ S] [SMul K S]
  [LieRing L'] [LieAlgebra S L'] [LieAlgebra K L'] [LieAlgebra ℚ L']
  [IsScalarTower K S L'] [IsScalarTower ℚ K L'] [IsScalarTower ℚ S L']
  {ℳ : Γ → Submodule S L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]
  {H' : DirectedWallSpaces ρ ℳ}
  (f : GradedLieHom (PositiveDegreeMap.id d) (fun n => (ℒ n).restrictScalars K)
    (fun n => (ℳ n).restrictScalars K))
  (hf : ∀ n m, ∀ x ∈ (H.restrictScalars K).wall n m, f x ∈ (H'.restrictScalars K).wall n m)
  (D : DirectedDiagram (d := d) h H ι)

/-- Change the coefficient ring of every wall along a `K`-linear fixed-degree graded Lie
homomorphism `f` preserving the restricted wall spaces. -/
def mapRestrictScalars : DirectedDiagram (d := d) h H' ι :=
  ((D.restrictScalars K).map f hf).ofRestrictScalars

@[simp] theorem mapRestrictScalars_wall (j : ι) :
    (D.mapRestrictScalars f hf).wall j = (D.wall j).mapRestrictScalars f hf := by
  simp only [mapRestrictScalars, ofRestrictScalars_wall, map_wall, restrictScalars_wall,
    DirectedWall.mapRestrictScalars]
@[simp] theorem restrictScalars_mapRestrictScalars :
    (D.mapRestrictScalars f hf).restrictScalars K = (D.restrictScalars K).map f hf := by
  simpa only [mapRestrictScalars] using
    ((D.restrictScalars K).map f hf).restrictScalars_ofRestrictScalars

/-- A wall stays active after changing the coefficient ring iff the induced truncated BCH map
does not kill its projected label. -/
theorem mem_active_mapRestrictScalars_iff (k : ℕ) (j : ι) :
    j ∈ (D.mapRestrictScalars f hf).active k ↔
      BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le)
        ((d.truncatedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ k).symm
          (projection k (D.wall j).label)) ≠ 1 := by
  rw [← active_restrictScalars (K := K), restrictScalars_mapRestrictScalars, mem_active,
    projection_map_wall, restrictScalars_wall, DirectedWall.restrictScalars_label,
    PositiveDegrees.projection_completedBCHRestrictScalarsTransEquiv_symm]
  -- Both sides now test the same projected label under the restricted truncated map.
  exact Iff.rfl

/-- Changing the coefficient ring can only drop walls whose projected labels become trivial. -/
theorem active_mapRestrictScalars_subset (k : ℕ) :
    (D.mapRestrictScalars f hf).active k ⊆ D.active k := by
  rw [← active_restrictScalars (K := K) (D := D.mapRestrictScalars f hf),
    restrictScalars_mapRestrictScalars, ← active_restrictScalars (K := K) (D := D)]
  exact (D.restrictScalars K).active_map_subset f hf k

/-- Changing the coefficient ring keeps the full hyperplanes among the walls of a diagram. -/
theorem isFullHyperplane_mapRestrictScalars_wall {j : ι} (hj : (D.wall j).IsFullHyperplane) :
    ((D.mapRestrictScalars f hf).wall j).IsFullHyperplane := by
  rwa [mapRestrictScalars_wall, DirectedWall.isFullHyperplane_mapRestrictScalars_iff]

/-- A path for `D` gives one for `D.mapRestrictScalars f hf` by forgetting killed walls. -/
def mapRestrictScalarsLevelPath (k : ℕ) :
    WallComplement (D.levelSupport k) ⥤q
      WallComplement ((D.mapRestrictScalars f hf).levelSupport k) :=
  WallComplement.restrictPrefunctor (D.levelSupport k)
    (Set.inclusion (D.active_mapRestrictScalars_subset f hf k))

@[simp] theorem mapRestrictScalarsLevelPath_obj_val (k : ℕ)
    (x : WallComplement (D.levelSupport k)) :
    ((D.mapRestrictScalarsLevelPath f hf k).obj x).val = x.val := (rfl)

/-- Transport along any path maps through the truncated BCH homomorphism and scalar-tower
comparisons, preserving crossing order and dropping walls whose projections become trivial. -/
theorem levelPathProduct_mapRestrictScalars (k : ℕ)
    {x y : WallComplement (D.levelSupport k)} (p : AdmissiblePLPath x y) :
    (D.mapRestrictScalars f hf).levelPathProduct k
        ((D.mapRestrictScalarsLevelPath f hf k).mapPath p) =
      d.truncatedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℳ k
        (BCHGroup.map ((f.restrictScalars ℚ).truncatedMap k (PositiveDegreeMap.id_modulus k).le)
          ((d.truncatedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℒ k).symm
            (D.levelPathProduct k p))) := by
  apply (d.truncatedBCHRestrictScalarsTransEquiv (R := ℚ) (T := K) ℳ k).symm.injective
  rw [MulEquiv.symm_apply_apply, ← levelPathProduct_restrictScalars,
    ← levelPathProduct_restrictScalars, (D.restrictScalars K).map_levelPathProduct f hf k]
  refine levelPathProduct_eq_of_map_vertices_eq (D.restrictScalars_mapRestrictScalars f hf) _ _ ?_
  simp only [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def,
    restrictScalarsLevelPath_obj_val, mapRestrictScalarsLevelPath_obj_val, mapLevelPath_obj_val]

variable {D}

/-- Changing the coefficient ring preserves consistency at every cutoff. -/
theorem IsLevelConsistent.mapRestrictScalars {k : ℕ} (hD : D.IsLevelConsistent k) :
    (D.mapRestrictScalars f hf).IsLevelConsistent k := by
  rw [← isLevelConsistent_restrictScalars_iff (K := K), restrictScalars_mapRestrictScalars]
  exact (isLevelConsistent_restrictScalars_iff.mpr hD).map f hf
/-- Changing the coefficient ring preserves consistency. -/
theorem IsConsistent.mapRestrictScalars (hD : D.IsConsistent) :
    (D.mapRestrictScalars f hf).IsConsistent :=
  (isConsistent_iff _).mpr fun k => ((isConsistent_iff _).mp hD k).mapRestrictScalars f hf
/-- Changing the coefficient ring preserves order-`k` equivalence. -/
theorem LevelEquivalent.mapRestrictScalars {κ : Type*} {E : DirectedDiagram (d := d) h H κ}
    {k : ℕ} (hDE : D.LevelEquivalent E k) :
    (D.mapRestrictScalars f hf).LevelEquivalent (E.mapRestrictScalars f hf) k := by
  rw [← levelEquivalent_restrictScalars_iff (K := K), restrictScalars_mapRestrictScalars,
    restrictScalars_mapRestrictScalars]
  exact (levelEquivalent_restrictScalars_iff.mpr hDE).map f hf
/-- Changing the coefficient ring preserves equivalence. -/
theorem Equivalent.mapRestrictScalars {κ : Type*} {E : DirectedDiagram (d := d) h H κ}
    (hDE : D.Equivalent E) :
    (D.mapRestrictScalars f hf).Equivalent (E.mapRestrictScalars f hf) :=
  (equivalent_iff _ _).mpr fun k => (hDE.levelEquivalent k).mapRestrictScalars f hf
/-- Changing the coefficient ring preserves finite-order transport equivalence. -/
theorem LevelTransportEquiv.mapRestrictScalars {κ : Type*} {E : DirectedDiagram (d := d) h H κ}
    {k : ℕ} (hDE : D.LevelTransportEquiv E k) :
    (D.mapRestrictScalars f hf).LevelTransportEquiv (E.mapRestrictScalars f hf) k := by
  rw [← levelTransportEquiv_restrictScalars_iff (K := K), restrictScalars_mapRestrictScalars,
    restrictScalars_mapRestrictScalars]
  exact (levelTransportEquiv_restrictScalars_iff.mpr hDE).map f hf
/-- Changing the coefficient ring preserves transport equivalence. -/
theorem TransportEquiv.mapRestrictScalars {κ : Type*} {E : DirectedDiagram (d := d) h H κ}
    (hDE : D.TransportEquiv E) :
    (D.mapRestrictScalars f hf).TransportEquiv (E.mapRestrictScalars f hf) :=
  ((D.mapRestrictScalars f hf).transportEquiv_iff _).mpr fun k =>
    ((D.transportEquiv_iff E).mp hDE k).mapRestrictScalars f hf
/-- Changing the coefficient ring preserves outgoing completions, even when labels vanish. -/
theorem IsOutgoingCompletion.mapRestrictScalars {κ : Type*}
    {E : DirectedDiagram (d := d) h H (ι ⊕ κ)} (hE : D.IsOutgoingCompletion E) :
    (D.mapRestrictScalars f hf).IsOutgoingCompletion (E.mapRestrictScalars f hf) := by
  rw [← isOutgoingCompletion_restrictScalars_iff (K := K), restrictScalars_mapRestrictScalars,
    restrictScalars_mapRestrictScalars]
  exact (isOutgoingCompletion_restrictScalars_iff.mpr hE).map f hf

end Map

end TauCeti.DirectedDiagram
