/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Completion
import TauCeti.Geometry.ScatteringDiagram.Path.PolyhedralComplex

/-!
# Coefficient maps of finite and completed KS diagrams

A degree-preserving graded Lie homomorphism `f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ`
pushes forward the wall labels of a finite Kontsevich–Soibelman complex `KSComplex` while keeping
the underlying polyhedral complex and wall coorientations unchanged (`TauCeti.KSComplex.map`).
Because `f` preserves homogeneous degrees, each order-`k` label subgroup maps into the
corresponding target label subgroup without assuming injectivity or surjectivity.

Applying `KSComplex.map` at every cutoff defines `TauCeti.CompletedDiagram.mapDiagram` on
completed KS diagrams, preserving compatibility across cutoffs even for nonstabilizing sequences
of polyhedral complexes. Both finite and completed coefficient maps satisfy identity and
composition laws, commute with truncation, path products, and transport, and preserve consistency
and equivalence.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §2,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Map.lean` and
  `Mei/Geometry/ScatteringDiagram/KS/Completion/Map.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti

variable {N V R L L' L'' : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N}
  {ℒ : N → Submodule R L} {ℳ : N → Submodule R L'} {ℋ : N → Submodule R L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading d ℳ] [IsPositiveGrading d ℋ]

namespace KSSpace

/-- A degree-preserving graded Lie homomorphism carries order-`k` label subgroups into target
label subgroups on the same support. -/
theorem map_labelSubgroup_le (s : KSSpace h)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (S : Set V) (k : ℕ) :
    (s.labelSubgroup d ℒ S k).map
        (BCHGroup.map
          ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)) ≤
      s.labelSubgroup d ℳ S k := by
  rintro _ ⟨a, ha, rfl⟩
  apply (s.mem_labelSubgroup_iff d ℳ).mpr
  intro x hx n hxn
  rw [BCHGroup.log_map, LieHom.restrictScalars_apply,
    f.decompose_truncatedMap_id k le_rfl,
    (s.mem_labelSubgroup_iff d ℒ).mp ha x hx n hxn, map_zero]

end KSSpace

namespace KSComplex

variable {C E : FinitePolyhedralComplex h} {k l : ℕ}

/-- Push forward the wall labels of a finite KS complex along a degree-preserving graded Lie
homomorphism, retaining the underlying conical complex and wall coorientations. -/
def map (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) : KSComplex s d ℳ C k :=
  D.mapLabels
    (BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ))
    (fun S => s.map_labelSubgroup_le f S k)

/-- On the underlying finite wall diagram, coefficient change maps the labels. -/
@[simp] theorem toFiniteWallDiagram_map (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.map f).toFiniteWallDiagram = D.toFiniteWallDiagram.mapLabels
      (BCHGroup.map ((f.truncatedMap k
        (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)) := by
  rw [map, toFiniteWallDiagram_mapLabels]

/-- Changing coefficients preserves heterogeneous equality over equal complexes. -/
theorem map_heq_of_heq (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    {D : KSComplex s d ℒ C k} {D' : KSComplex s d ℒ E k}
    (hc : C = E) (hD : HEq D D') : HEq (D.map f) (D'.map f) := by
  subst hc
  rw [eq_of_heq hD]

/-- Coefficient change retains coorienting degrees. -/
@[simp]
theorem map_degree (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.map f).degree = D.degree := by simp [map]

/-- Each wall label is mapped by the induced homomorphism of order-`k` BCH groups. -/
@[simp]
theorem map_label (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (P : C.walls) :
    (D.map f).label P =
      BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
        (D.label P) := by simp [map]

/-- Coefficient change retains the positive degree point. -/
@[simp]
theorem map_degreePoint (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.map f).degreePoint = D.degreePoint :=
  WallComplement.ext (by simp)

/-- Coefficient change retains the negative degree point. -/
@[simp]
theorem map_negDegreePoint (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.map f).negDegreePoint = D.negDegreePoint :=
  WallComplement.ext (by simp)

/-- The identity graded Lie homomorphism leaves a KS complex unchanged. -/
@[simp]
theorem map_id (D : KSComplex s d ℒ C k) : D.map (GradedLieHom.id ℒ) = D := by
  ext P
  · simp
  · simp

/-- Successive coefficient changes agree with any degree-preserving graded Lie homomorphism
acting as their composite. -/
theorem map_map (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (fg : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hfg : ∀ x, fg x = g (f x)) :
    (D.map f).map g = D.map fg := by
  ext P
  · simp
  · simp only [map_label, ← MonoidHom.comp_apply, ← BCHGroup.map_comp,
      ← LieHom.restrictScalars_comp]
    congr 3
    apply (d.degreeIdeal ℒ k).lieHom_qext
    intro x
    simp [LieIdeal.mkQ_apply, hfg]

/-- Coefficient change commutes with lowering the degree cutoff. -/
@[simp]
theorem truncate_map (D : KSComplex s d ℒ C l)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (hkl : k ≤ l) :
    (D.map f).truncate hkl = (D.truncate hkl).map f := by
  ext P
  · simp
  · simp only [truncate_label, map_label, BCHGroup.truncationMap_eq_map,
      ← MonoidHom.comp_apply, ← BCHGroup.map_comp, ← LieHom.restrictScalars_comp]
    congr 3
    exact f.truncationMap_comp_truncatedMap_of_le hkl hkl
      (PositiveDegreeMap.id_modulus k).le (PositiveDegreeMap.id_modulus l).le

/-- Coefficient change applies the induced order-`k` BCH homomorphism to every path product. -/
theorem pathProduct_map (D : KSComplex s d ℒ C k)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    {x y : WallComplement (fun P : C.walls => (P : Set V))} (p : AdmissiblePLPath x y) :
    (D.map f).toFiniteWallDiagram.pathProduct p =
      BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
        (D.toFiniteWallDiagram.pathProduct p) := by
  rw [toFiniteWallDiagram_map, FiniteWallDiagram.pathProduct_mapLabels]

/-- Coefficient change preserves consistency of finite KS complexes. -/
theorem isConsistent_map {D : KSComplex s d ℒ C k} (hD : D.toFiniteWallDiagram.IsConsistent)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.map f).toFiniteWallDiagram.IsConsistent := by
  rw [toFiniteWallDiagram_map]
  exact hD.mapLabels _

/-- Coefficient change commutes with transport in a consistent finite KS complex. -/
@[simp↓]
theorem transport_map_of_isConsistent {D : KSComplex s d ℒ C k}
    (hD : D.toFiniteWallDiagram.IsConsistent) (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (x y : WallComplement (fun P : C.walls => (P : Set V))) :
    (isConsistent_map hD f).transport x y =
      BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
        (hD.transport x y) := by
  obtain ⟨p⟩ := C.nonempty_admissiblePLPath x y
  rw [← (isConsistent_map hD f).pathProduct_eq_transport p, ← hD.pathProduct_eq_transport p,
    pathProduct_map]

/-- Coefficient change preserves equivalence of finite KS complexes. -/
theorem equivalent_map {D : KSComplex s d ℒ C k} {D' : KSComplex s d ℒ E k}
    (he : D.toFiniteWallDiagram.Equivalent D'.toFiniteWallDiagram)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.map f).toFiniteWallDiagram.Equivalent (D'.map f).toFiniteWallDiagram := by
  rw [toFiniteWallDiagram_map, toFiniteWallDiagram_map]
  exact he.mapLabels _

end KSComplex

namespace CompletedDiagram

/-- Push forward a completed KS diagram along a degree-preserving graded Lie homomorphism by
mapping each finite level. The body is exposed so that `(D.mapDiagram f).complex` and
`(D.mapDiagram f).Point` compute definitionally to `D.complex` and `D.Point`. -/
@[expose]
def mapDiagram (D : CompletedDiagram s d ℒ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) : CompletedDiagram s d ℳ where
  complex := D.complex
  level k := (D.level k).map f
  compatible k _ _ _ _ p q hpq := by
    rw [KSComplex.truncate_map, KSComplex.pathProduct_map, KSComplex.pathProduct_map,
      D.compatible k p q hpq]

/-- Coefficient change preserves the underlying polyhedral complexes at every cutoff. -/
@[simp]
theorem mapDiagram_complex (D : CompletedDiagram s d ℒ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.mapDiagram f).complex = D.complex := (rfl)

/-- Each finite level of `mapDiagram` is the mapped finite KS complex. -/
@[simp]
theorem mapDiagram_level (D : CompletedDiagram s d ℒ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (k : ℕ) :
    (D.mapDiagram f).level k = (D.level k).map f := (rfl)

/-- Coefficient change retains the positive degree point. -/
@[simp]
theorem mapDiagram_degreePoint (D : CompletedDiagram s d ℒ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.mapDiagram f).degreePoint = D.degreePoint :=
  CommonWallComplement.ext (by simp)

/-- Coefficient change retains the negative degree point. -/
@[simp]
theorem mapDiagram_negDegreePoint (D : CompletedDiagram s d ℒ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.mapDiagram f).negDegreePoint = D.negDegreePoint :=
  CommonWallComplement.ext (by simp)

/-- The identity coefficient map leaves a completed diagram unchanged. -/
@[simp]
theorem mapDiagram_id (D : CompletedDiagram s d ℒ) :
    D.mapDiagram (GradedLieHom.id ℒ) = D := by
  apply CompletedDiagram.ext
  · rfl
  · refine heq_of_eq (funext fun k => ?_)
    exact (D.level k).map_id

/-- Successive coefficient changes on completed diagrams agree with any degree-preserving graded
Lie homomorphism acting as their composite. -/
theorem mapDiagram_mapDiagram (D : CompletedDiagram s d ℒ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (fg : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hfg : ∀ x, fg x = g (f x)) :
    (D.mapDiagram f).mapDiagram g = D.mapDiagram fg := by
  apply CompletedDiagram.ext
  · rfl
  · refine heq_of_eq (funext fun k => ?_)
    exact (D.level k).map_map f g fg hfg

/-- Completed path products commute with coefficient change via `GradedLieHom.completedMap`. -/
@[simp]
theorem pathProduct_mapDiagram (D : CompletedDiagram s d ℒ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    {x y : D.Point} (p : Quiver.Path x y) :
    (D.mapDiagram f).pathProduct p = f.completedMap (D.pathProduct p) := by
  apply CompletedGroup.ext
  intro k
  rw [(D.mapDiagram f).projection_pathProduct k p,
    f.projection_completedMap_of_le (PositiveDegreeMap.id_modulus k).le,
    D.projection_pathProduct k p]
  exact (D.level k).pathProduct_map f ((CommonWallComplement.projectPrefunctor k).mapPath p)

/-- Coefficient change preserves consistency of completed diagrams. -/
theorem IsConsistent.mapDiagram {D : CompletedDiagram s d ℒ} (hD : D.IsConsistent)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) : (D.mapDiagram f).IsConsistent :=
  (isConsistent_iff _).mpr fun k => KSComplex.isConsistent_map ((isConsistent_iff _).mp hD k) f

/-- Endpoint transport in a consistent completed diagram commutes with coefficient change. -/
@[simp]
theorem IsConsistent.transport_mapDiagram {D : CompletedDiagram s d ℒ} (hD : D.IsConsistent)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (x y : D.Point) :
    (hD.mapDiagram f).transport x y = f.completedMap (hD.transport x y) := by
  obtain ⟨p, _⟩ := D.exists_path_length_eq_two x y
  rw [← (hD.mapDiagram f).pathProduct_eq_transport p, ← hD.pathProduct_eq_transport p,
    pathProduct_mapDiagram]

/-- Coefficient change preserves equivalence of completed diagrams, even when the two diagrams use
unrelated sequences of polyhedral complexes. -/
theorem Equivalent.mapDiagram {D E : CompletedDiagram s d ℒ} (he : D.Equivalent E)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    (D.mapDiagram f).Equivalent (E.mapDiagram f) :=
  (equivalent_iff _).mpr fun k => KSComplex.equivalent_map ((equivalent_iff _).mp he k) f

end CompletedDiagram

end TauCeti
