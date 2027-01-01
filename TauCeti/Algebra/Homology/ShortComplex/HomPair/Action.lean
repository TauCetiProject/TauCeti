/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.HomPair.Basic
public import TauCeti.CategoryTheory.Action.Preadditive
public import Mathlib.GroupTheory.GroupAction.Hom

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

namespace Action

variable {G : Type*} [Group G]
variable (S T : Action (ShortComplex C) G)

/-- The diagonal conjugation action on the middle and last component maps. -/
-- Exposed, so that the middle representation of `homPairShortComplex` reduces to a product.
@[expose, instance_reducible]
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
      (S.ρ g⁻¹).asHom.τ₃ ≫ p.2 ≫ (T.ρ g).asHom.τ₃) := by
  exact Prod.ext
    (homDistribMulAction_smul ((π₂.mapAction G).obj S) ((π₂.mapAction G).obj T) g p.1)
    (homDistribMulAction_smul ((π₃.mapAction G).obj S) ((π₃.mapAction G).obj T) g p.2)

/-- The equivariant projection to the middle and last components. -/
def homPairEquivariant :=
  letI := S.homDistribMulAction T
  letI := S.homPairDistribMulAction T
  ({ S.V.homPair T.V with
     map_smul' := fun g φ => by
       calc
         S.V.homPair T.V (g • φ) =
             S.V.homPair T.V ((S.ρ g⁻¹).asHom ≫ φ ≫ (T.ρ g).asHom) :=
           congrArg (S.V.homPair T.V) (S.homDistribMulAction_smul T g φ)
         _ = g • S.V.homPair T.V φ := by
           simp only [homPairDistribMulAction_smul, homPair_apply, comp_τ₂, comp_τ₃] } :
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
     map_smul' := fun g p => by
       refine (congrArg (S.V.homPairDiff T.V) (S.homPairDistribMulAction_smul T g p)).trans ?_
       refine (ShortComplex.Hom.homPairDiff_naturality (S.ρ g⁻¹).asHom (T.ρ g).asHom p).trans ?_
       exact (homDistribMulAction_smul ((π₂.mapAction G).obj S) ((π₃.mapAction G).obj T)
         g (S.V.homPairDiff T.V p)).symm } :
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
