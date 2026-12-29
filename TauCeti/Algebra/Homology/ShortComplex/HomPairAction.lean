/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.HomPair
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Algebra.GroupWithZero.Action.Prod

/-!
# Equivariant maps for compatible triples

For two short complexes with group actions, conjugation acts on the group of
morphisms and on each group of component maps. The projection to the last two
components and the difference of composites are equivariant. This gives the
actions on the maps in Tate's sequence of compatible triples.
See R. Kottwitz, *B(G) for all local and global fields*, §6.2.
-/

public section

open CategoryTheory CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Preadditive C]

/-- The difference of composites is natural in both complexes. -/
lemma CategoryTheory.ShortComplex.Hom.homPairDiff_naturality
    {S S' T T' : ShortComplex C} (a : S' ⟶ S) (b : T ⟶ T')
    (p : (S.X₂ ⟶ T.X₂) × (S.X₃ ⟶ T.X₃)) :
    S'.homPairDiff T' (a.τ₂ ≫ p.1 ≫ b.τ₂, a.τ₃ ≫ p.2 ≫ b.τ₃) =
      a.τ₂ ≫ S.homPairDiff T p ≫ b.τ₃ := by
  simp only [homPairDiff_apply, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.assoc, b.comm₂₃, a.comm₂₃_assoc]

namespace Action

variable {G : Type*} [Group G]

/-- Conjugation on morphisms. Use this action locally since the source and
target objects alone do not determine their actions. -/
@[instance_reducible]
def homDistribMulAction (A B : Action C G) : DistribMulAction G (A.V ⟶ B.V) where
  smul g f := (A.ρ g⁻¹).asHom ≫ f ≫ (B.ρ g).asHom
  one_smul f := by
    change (A.ρ (1 : G)⁻¹).asHom ≫ f ≫ (B.ρ 1).asHom = f
    simp
  mul_smul g h f := by
    change (A.ρ (g * h)⁻¹).asHom ≫ f ≫ (B.ρ (g * h)).asHom =
      (A.ρ g⁻¹).asHom ≫ ((A.ρ h⁻¹).asHom ≫ f ≫ (B.ρ h).asHom) ≫ (B.ρ g).asHom
    simp only [mul_inv_rev, map_mul, End.mul_asHom, Category.assoc]
  smul_zero g := by
    change (A.ρ g⁻¹).asHom ≫ (0 : A.V ⟶ B.V) ≫ (B.ρ g).asHom = 0
    simp
  smul_add g f h := by
    change (A.ρ g⁻¹).asHom ≫ (f + h) ≫ (B.ρ g).asHom =
      (A.ρ g⁻¹).asHom ≫ f ≫ (B.ρ g).asHom + (A.ρ g⁻¹).asHom ≫ h ≫ (B.ρ g).asHom
    rw [Preadditive.add_comp, Preadditive.comp_add]

/-- Conjugation precomposes with the inverse action and postcomposes with the action. -/
@[simp]
lemma homDistribMulAction_smul (A B : Action C G) (g : G) (f : A.V ⟶ B.V) :
    letI := A.homDistribMulAction B
    g • f = (A.ρ g⁻¹).asHom ≫ f ≫ (B.ρ g).asHom := (rfl)

variable (S T : Action (ShortComplex C) G)

/-- The diagonal conjugation action on the middle and last component maps. -/
@[instance_reducible]
def homPairDistribMulAction :
    DistribMulAction G ((S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :=
  letI : DistribMulAction G (S.V.X₂ ⟶ T.V.X₂) :=
    ((π₂.mapAction G).obj S).homDistribMulAction ((π₂.mapAction G).obj T)
  letI : DistribMulAction G (S.V.X₃ ⟶ T.V.X₃) :=
    ((π₃.mapAction G).obj S).homDistribMulAction ((π₃.mapAction G).obj T)
  inferInstance

/-- Each component transforms by conjugation in its own degree. -/
@[simp]
lemma homPairDistribMulAction_smul (g : G) (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    letI := S.homPairDistribMulAction T
    g • p = ((S.ρ g⁻¹).asHom.τ₂ ≫ p.1 ≫ (T.ρ g).asHom.τ₂,
      (S.ρ g⁻¹).asHom.τ₃ ≫ p.2 ≫ (T.ρ g).asHom.τ₃) := (rfl)

/-- The equivariant projection to the middle and last components. -/
def homPairEquivariant :=
  letI := S.homDistribMulAction T
  letI := S.homPairDistribMulAction T
  ({ S.V.homPair T.V with
     map_smul' := fun g φ => by
       change S.V.homPair T.V (g • φ) = g • S.V.homPair T.V φ
       rw [homPair_apply, homPair_apply]
       rfl } :
    (S.V ⟶ T.V) →+[G] (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃))

/-- The underlying additive map is the projection of morphisms. -/
@[simp]
lemma homPairEquivariant_toAddMonoidHom :
    letI := S.homDistribMulAction T
    letI := S.homPairDistribMulAction T
    (S.homPairEquivariant T).toAddMonoidHom = S.V.homPair T.V := (rfl)

/-- The projection records the last two components. -/
@[simp]
lemma homPairEquivariant_apply (φ : S.V ⟶ T.V) :
    letI := S.homDistribMulAction T
    letI := S.homPairDistribMulAction T
    S.homPairEquivariant T φ = (φ.τ₂, φ.τ₃) := S.V.homPair_apply T.V φ

/-- The equivariant difference of the two composites in the last square. -/
def homPairDiffEquivariant :=
  letI := S.homPairDistribMulAction T
  letI : DistribMulAction G (S.V.X₂ ⟶ T.V.X₃) :=
    ((π₂.mapAction G).obj S).homDistribMulAction ((π₃.mapAction G).obj T)
  ({ S.V.homPairDiff T.V with
     map_smul' := fun g p =>
       ShortComplex.Hom.homPairDiff_naturality (S.ρ g⁻¹).asHom (T.ρ g).asHom p } :
    (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) →+[G] (S.V.X₂ ⟶ T.V.X₃))

/-- The underlying additive map is the difference of composites. -/
@[simp]
lemma homPairDiffEquivariant_toAddMonoidHom :
    letI := S.homPairDistribMulAction T
    letI : DistribMulAction G (S.V.X₂ ⟶ T.V.X₃) :=
      ((π₂.mapAction G).obj S).homDistribMulAction ((π₃.mapAction G).obj T)
    (S.homPairDiffEquivariant T).toAddMonoidHom = S.V.homPairDiff T.V := (rfl)

/-- Evaluate the equivariant difference on a pair of components. -/
@[simp]
lemma homPairDiffEquivariant_apply (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    letI := S.homPairDistribMulAction T
    letI : DistribMulAction G (S.V.X₂ ⟶ T.V.X₃) :=
      ((π₂.mapAction G).obj S).homDistribMulAction ((π₃.mapAction G).obj T)
    S.homPairDiffEquivariant T p = p.1 ≫ T.V.g - S.V.g ≫ p.2 :=
  S.V.homPairDiff_apply T.V p

end Action
