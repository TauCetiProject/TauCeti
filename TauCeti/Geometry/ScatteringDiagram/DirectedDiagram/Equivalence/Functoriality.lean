/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.AffineTransport
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Equivalence.Basic
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Map

/-!
# Functoriality of the equivalence of directed diagrams

Fixed-degree coefficient maps and compatible affine coordinate changes preserve equivalence of
directed diagrams, consistent or not. Under a coordinate change, equivalence at a target order `k`
needs equivalence at a source order covering the cutoff modulus of `k`. Walls may become inactive
after such a change, and then more paths are admissible than before; products along the new paths
are recovered from nearby paths admissible for the original diagrams.

Since transport equivalence is equivalence of consistent diagrams, the corresponding statements
`DirectedDiagram.LevelTransportEquiv.map` and `DirectedDiagram.LevelTransportEquiv.image` follow.
At cutoffs covering one another, both relations are reflected as well as preserved by a coordinate
change, and the all-order statements need no comparison of degrees.

The statements on transport equivalence are adapted from
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/Map/Equivalence.lean`,
`DirectedDiagram/AffineTransport/Basic.lean` and `DirectedDiagram/Pushforward/Consistency.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0). Original copyright (c) 2026 Mei
contributors. Original authors: Codex, Claude Code.
-/

public section

open Set TauCeti.CompletedGroup TauCeti.WallComplement

namespace TauCeti.DirectedDiagram

section Map

variable {Γ Λ R V ι κ L L' : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {d : PositiveDegrees Γ} {i : Λ →+ V} {h : Toric.IsIntegralLattice i}
  {ℒ : Γ → Submodule R L} {ℳ : Γ → Submodule R L'}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [IsPositiveGrading d ℒ] [IsPositiveGrading d ℳ]
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ ℳ}
  {D : DirectedDiagram (d := d) h H ι} {E : DirectedDiagram (d := d) h H κ} {k : ℕ}

/-- Changing coefficients preserves order-`k` equivalence. -/
theorem LevelEquivalent.map (hDE : D.LevelEquivalent E k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).LevelEquivalent (E.map f hf) k := by
  refine levelEquivalent_of_forall_common_walls (fun j : D.active k => D.wall j)
    (fun j : E.active k => E.wall j) fun _ _ _ _ _ _ _ _ p q p' q' hp hq hpq => ?_
  rw [levelPathProduct_eq_of_map_vertices_eq rfl p ((D.mapLevelPath f hf k).mapPath p')
      (by simp [hp, Function.comp_def]),
    levelPathProduct_eq_of_map_vertices_eq rfl q ((E.mapLevelPath f hf k).mapPath q')
      (by simp [hq, Function.comp_def]),
    ← D.map_levelPathProduct, ← E.map_levelPathProduct, hDE.levelPathProduct_eq p' q' hpq]

/-- Changing coefficients preserves equivalence. -/
theorem Equivalent.map (hDE : D.Equivalent E) (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).Equivalent (E.map f hf) :=
  (equivalent_iff _ _).mpr fun k => (hDE.levelEquivalent k).map f hf

/-- Changing coefficients preserves finite-order transport equivalence, even when some labels
become trivial and open new admissible paths. -/
theorem LevelTransportEquiv.map (hDE : D.LevelTransportEquiv E k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).LevelTransportEquiv (E.map f hf) k :=
  have ⟨hD, hDE⟩ := levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent.mp hDE
  levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent.mpr ⟨hD.map f hf, hDE.map f hf⟩

/-- Changing coefficients preserves transport equivalence at every cutoff. -/
theorem TransportEquiv.map (hDE : D.TransportEquiv E)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.map f hf).TransportEquiv (E.map f hf) :=
  (transportEquiv_iff _ _).mpr fun k => ((transportEquiv_iff _ _).mp hDE k).map f hf

end Map

section Image

variable {Γ Γ' Λ Λ' R V V' L L' ι κ : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
  [DecidableEq Γ] [DecidableEq Γ'] [AddCommGroup Λ] [AddCommGroup Λ'] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'} {ℒ : Γ → Submodule R L} {ℳ : Γ' → Submodule R L'}
  {d : PositiveDegrees Γ} {d' : PositiveDegrees Γ'}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ]
  {i : Λ →+ V} {i' : Λ' →+ V'} {h : Toric.IsIntegralLattice i} {h' : Toric.IsIntegralLattice i'}
  {H : DirectedWallSpaces ρ ℒ} {H' : DirectedWallSpaces ρ' ℳ}
  {D : DirectedDiagram (d := d) h H ι} {F : DirectedDiagram (d := d) h H κ} {k a : ℕ}

/-- A path admissible for the images of the walls active at a source order covering the cutoff
modulus of `k` pulls back to a path admissible at that order, whose product determines the order-`k`
product of the transported diagram. -/
private theorem exists_levelPathProduct_image_eq (D : DirectedDiagram (d := d) h H ι)
    (e : Toric.IntegralAffineEquiv h h') (E : DirectedWallSpaces.CoordinateChange d d' H H')
    (hE : E.tangentEquiv = e.latticeEquiv) (ha : E.degreeMap.modulus k ≤ a)
    {x y : WallComplement ((D.image e E hE).levelSupport k)} (p : AdmissiblePLPath x y)
    {u v : WallComplement fun j : D.active a => ((D.image e E hE).wall j).support}
    (r : AdmissiblePLPath u v)
    (hpr : p.vertices.map WallComplement.val = r.vertices.map WallComplement.val) :
    ∃ (x' y' : WallComplement (D.levelSupport a)) (p' : AdmissiblePLPath x' y'),
      p'.vertices.map WallComplement.val = (r.vertices.map WallComplement.val).map e.symm ∧
      (D.image e E hE).levelPathProduct k p =
        BCHGroup.map ((E.gradedLieHom.restrictScalars ℚ).truncatedMap k ha)
          (D.levelPathProduct a p') := by
  have hback (j : D.active a) : D.levelSupport a (Equiv.refl _ j) =
      e.symm.toContinuousAffineEquiv '' ((D.image e E hE).wall j).support := by
    simp [Toric.IntegralAffineEquiv.symm_toAffineEquiv,
      Set.preimage_image_eq _ e.toAffineEquiv.injective]
  let p' :=
    (e.symm.toContinuousAffineEquiv.wallComplementMapPrefunctor (Equiv.refl _) hback).mapPath r
  refine ⟨_, _, p', by simp [p', Function.comp_def], ?_⟩
  rw [← D.levelPathProduct_image e E hE k ha p']
  exact levelPathProduct_eq_of_map_vertices_eq rfl p ((D.imageLevelPath e E hE k ha).mapPath p') <|
    hpr.trans <| by simp [p', Function.comp_def, Toric.IntegralAffineEquiv.symm_toAffineEquiv]

/-- Equivalence at a source order covering the cutoff modulus of `k` gives equivalence of the
transported diagrams at order `k`. -/
theorem LevelEquivalent.image (hDF : D.LevelEquivalent F a) (e : Toric.IntegralAffineEquiv h h')
    (E : DirectedWallSpaces.CoordinateChange d d' H H') (hE : E.tangentEquiv = e.latticeEquiv)
    (ha : E.degreeMap.modulus k ≤ a) :
    (D.image e E hE).LevelEquivalent (F.image e E hE) k := by
  refine levelEquivalent_of_forall_common_walls (fun j : D.active a => (D.image e E hE).wall j)
    (fun j : F.active a => (F.image e E hE).wall j) fun _ _ _ _ _ _ _ _ p q r s hp hq hrs => ?_
  obtain ⟨_, _, p', hp', hpp'⟩ := D.exists_levelPathProduct_image_eq e E hE ha p r hp
  obtain ⟨_, _, q', hq', hqq'⟩ := F.exists_levelPathProduct_image_eq e E hE ha q s hq
  rw [hpp', hqq', hDF.levelPathProduct_eq p' q' (by rw [hp', hq', hrs])]

/-- Coordinate changes preserve equivalence, without matching the degree functions. -/
theorem Equivalent.image (hDF : D.Equivalent F) (e : Toric.IntegralAffineEquiv h h')
    (E : DirectedWallSpaces.CoordinateChange d d' H H') (hE : E.tangentEquiv = e.latticeEquiv) :
    (D.image e E hE).Equivalent (F.image e E hE) :=
  (equivalent_iff _ _).mpr fun k =>
    (hDF.levelEquivalent (E.degreeMap.modulus k)).image e E hE le_rfl

variable (e : Toric.IntegralAffineEquiv h h') (E : DirectedWallSpaces.CoordinateChange d d' H H')
  (hE : E.tangentEquiv = e.latticeEquiv)

/-- Equivalence at all orders is preserved and reflected without matching degrees. -/
@[simp]
theorem equivalent_image_iff :
    (D.image e E hE).Equivalent (F.image e E hE) ↔ D.Equivalent F :=
  ⟨fun hDF => by simpa only [image_symm_image] using hDF.image e.symm E.symm (by simp [hE]),
    fun hDF => hDF.image e E hE⟩

/-- Two cutoffs covering each other give equivalent finite-order equivalence conditions. -/
theorem levelEquivalent_image_iff_of_modulus_le (ha : E.degreeMap.modulus k ≤ a)
    (hk : E.symm.degreeMap.modulus a ≤ k) :
    (D.image e E hE).LevelEquivalent (F.image e E hE) k ↔ D.LevelEquivalent F a :=
  ⟨fun hDF => by simpa only [image_symm_image] using hDF.image e.symm E.symm (by simp [hE]) hk,
    fun hDF => hDF.image e E hE ha⟩

/-- Matching degrees allow equivalence to be compared at a common cutoff. -/
theorem levelEquivalent_image_iff (hdeg : d'.degree.comp (E.degreeEquiv : Γ →+ Γ') = d.degree)
    (k : ℕ) : (D.image e E hE).LevelEquivalent (F.image e E hE) k ↔ D.LevelEquivalent F k :=
  levelEquivalent_image_iff_of_modulus_le e E hE (E.degreeMap_modulus_le_of_degree_comp hdeg k)
    (E.symm_degreeMap_modulus_le_of_degree_comp hdeg k)

/-- Transport equivalence at a source cutoff covering the modulus implies target equivalence. -/
theorem LevelTransportEquiv.image (ha : E.degreeMap.modulus k ≤ a)
    (hDF : D.LevelTransportEquiv F a) :
    (D.image e E hE).LevelTransportEquiv (F.image e E hE) k :=
  have ⟨hD, hDF⟩ := levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent.mp hDF
  levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent.mpr
    ⟨hD.image e E hE ha, hDF.image e E hE ha⟩

/-- Transport equivalence at all orders is preserved by a change of coordinates.
See `LevelTransportEquiv.image` and `levelTransportEquiv_image_iff_of_modulus_le` for the
fixed-cutoff statements. -/
theorem TransportEquiv.image (hDF : D.TransportEquiv F) :
    (D.image e E hE).TransportEquiv (F.image e E hE) :=
  (transportEquiv_iff _ _).mpr fun k =>
    ((transportEquiv_iff _ _).mp hDF (E.degreeMap.modulus k)).image e E hE le_rfl

/-- All-order transport equivalence is preserved and reflected without matching degrees. -/
@[simp]
theorem transportEquiv_image_iff :
    (D.image e E hE).TransportEquiv (F.image e E hE) ↔ D.TransportEquiv F := by
  simp only [transportEquiv_iff_isConsistent_and_equivalent, isConsistent_image_iff,
    equivalent_image_iff]

/-- Two cutoffs covering each other give equivalent `LevelTransportEquiv` conditions. -/
theorem levelTransportEquiv_image_iff_of_modulus_le (ha : E.degreeMap.modulus k ≤ a)
    (hk : E.symm.degreeMap.modulus a ≤ k) :
    (D.image e E hE).LevelTransportEquiv (F.image e E hE) k ↔ D.LevelTransportEquiv F a := by
  rw [levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent,
    levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent,
    isLevelConsistent_image_iff_of_modulus_le e E hE ha hk,
    levelEquivalent_image_iff_of_modulus_le e E hE ha hk]

/-- Matching degrees allow comparison of transports at a common cutoff. -/
theorem levelTransportEquiv_image_iff
    (hdeg : d'.degree.comp (E.degreeEquiv : Γ →+ Γ') = d.degree) (k : ℕ) :
    (D.image e E hE).LevelTransportEquiv (F.image e E hE) k ↔ D.LevelTransportEquiv F k :=
  levelTransportEquiv_image_iff_of_modulus_le e E hE
    (E.degreeMap_modulus_le_of_degree_comp hdeg k)
    (E.symm_degreeMap_modulus_le_of_degree_comp hdeg k)

end Image

end TauCeti.DirectedDiagram
