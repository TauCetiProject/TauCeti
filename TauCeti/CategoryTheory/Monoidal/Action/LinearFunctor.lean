/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing

/-!
# Composition, natural transformations and equivalences of left-linear functors

Let a monoidal category `C` act on the left on categories `D`, `D'`, `D''`. Mathlib's
`Functor.LaxLeftLinear`, `Functor.OplaxLeftLinear` and `Functor.LeftLinear` equip a functor with
lineators `μₗ F c d : c ⊙ₗ F.obj d ⟶ F.obj (c ⊙ₗ d)` and `δₗ F c d` in the other direction. For a
group `G`, a left-linear functor between categories with an action of `Discrete G` is a
`G`-equivariant functor, with commutation isomorphisms satisfying the unit and product
diagrams. This file develops the structure these functors form:

* the identity functor is (lax, oplax) left-linear with identity lineators, and composites of
  (lax, oplax) left-linear functors are (lax, oplax) left-linear (`Functor.LaxLeftLinear.comp`,
  `Functor.OplaxLeftLinear.comp`, `Functor.LeftLinear.comp`);
* `Functor.LeftLinear.ofLaxLeftLinear`: a lax left-linear functor with invertible lineators is
  left-linear;
* `NatTrans.IsLeftLinear`: a natural transformation between lax left-linear functors is
  left-linear (equivariant) when it commutes with the lineators. These are closed under
  identities, vertical and horizontal composition, whiskering and inverses, and the unitors and
  associators of functor composition are left-linear. Between left-linear functors, it is
  equivalent to commute with the oplax lineators (`app_comp_δₗ`, `of_app_comp_δₗ`);
* `Adjunction.rightAdjointLaxLeftLinear`: the right adjoint of an oplax left-linear functor is lax
  left-linear; when the left adjoint is left-linear, the unit and counit are left-linear;
* `Functor.LeftLinear.ofOplaxLeftLinear`: an oplax left-linear functor with invertible lineators
  is left-linear;
* `Adjunction.linearityMate`, `Adjunction.leftAdjointOplaxLeftLinear`: the left adjoint of a lax
  left-linear functor is oplax left-linear, with lineator the mate `linearityMate`;
* `Adjunction.leftAdjointLeftLinear`: if the mates `linearityMate` are invertible, the left
  adjoint is left-linear, and the unit and counit are left-linear
  (`Adjunction.isLeftLinear_unit_leftAdjoint`, `Adjunction.isLeftLinear_counit_leftAdjoint`);
* `Adjunction.isIso_linearityMate_iff`: for an exact pairing `ExactPairing X Y`, the mate at `Y`
  is invertible if and only if the lineator at `X` is. Hence `Adjunction.isIso_linearityMate`: if
  `G` is left-linear and `C` is left rigid, every mate is invertible, and the left adjoint of `G`
  is left-linear with left-linear unit and counit, with no hypothesis on the mates;
* `Adjunction.rightAdjointLeftLinear`: if `F` is left-linear and `C` is right rigid, the right
  adjoint of `F` is left-linear;
* `Functor.LaxLeftLinear.lineator`, `Functor.LaxLeftLinear.dualLineator`: the lineators of a lax
  left-linear functor as a natural transformation, and its mate for an exact pairing;
* `Equivalence.inverseLeftLinear`: the inverse of a left-linear equivalence is left-linear, and
  the unit and counit of the equivalence are then left-linear, so that an equivalence whose
  functor is equivariant is an equivalence of categories with an action.

The constructions follow their monoidal counterparts in Mathlib: `Functor.LaxMonoidal.comp`,
`NatTrans.IsMonoidal`, `Adjunction.rightAdjointLaxMonoidal`, `Equivalence.inverseMonoidal`,
`Adjunction.leftAdjointOplaxMonoidal` (for `leftAdjointOplaxLeftLinear`) and
`Functor.Monoidal.ofOplaxMonoidal` (for `ofOplaxLeftLinear`). The invertibility of the mates uses
the mate and conjugate correspondences of `Mathlib.CategoryTheory.Adjunction.Mates` and the
adjunction `MonoidalLeftAction.actionLeftAdjunction` of an exact pairing.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, American Mathematical Society, 2015, Section 7.12.
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  {D'' : Type*} [Category* D''] [MonoidalLeftAction C D'']

namespace LaxLeftLinear

variable (C D) in
/-- The identity functor is lax left-linear, with identity lineators. -/
@[simps]
instance id : (𝟭 D).LaxLeftLinear C where
  μₗ _ _ := 𝟙 _

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.LaxLeftLinear C] [G.LaxLeftLinear C]

/-- The composite of lax left-linear functors is lax left-linear: the lineator of `F ⋙ G` at
`c` and `d` is `μₗ G c (F.obj d) ≫ G.map (μₗ F c d)`. -/
@[simps]
instance comp : (F ⋙ G).LaxLeftLinear C where
  μₗ c d := μₗ G c (F.obj d) ≫ G.map (μₗ F c d)
  μₗ_naturality_left f d := by simp [← G.map_comp, -Functor.map_comp]
  μₗ_naturality_right c _ _ f := by simp [← G.map_comp, -Functor.map_comp]
  μₗ_associativity c c' d := by simp [← G.map_comp, -Functor.map_comp, ← μₗ_associativity_assoc G]
  μₗ_unitality d := by simp [← G.map_comp, ← μₗ_unitality]

end LaxLeftLinear

namespace OplaxLeftLinear

variable (C D) in
/-- The identity functor is oplax left-linear, with identity lineators. -/
@[simps]
instance id : (𝟭 D).OplaxLeftLinear C where
  δₗ _ _ := 𝟙 _

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.OplaxLeftLinear C] [G.OplaxLeftLinear C]

/-- The composite of oplax left-linear functors is oplax left-linear: the lineator of `F ⋙ G`
at `c` and `d` is `G.map (δₗ F c d) ≫ δₗ G c (F.obj d)`. -/
@[simps]
instance comp : (F ⋙ G).OplaxLeftLinear C where
  δₗ c d := G.map (δₗ F c d) ≫ δₗ G c (F.obj d)
  δₗ_naturality_left f d := by simp [← G.map_comp_assoc]
  δₗ_naturality_right c _ _ f := by simp [← G.map_comp_assoc]
  δₗ_associativity c c' d := by
    simp [← G.map_comp_assoc, -Functor.map_comp, ← δₗ_naturality_right_assoc]
  δₗ_unitality_inv d := by simp

end OplaxLeftLinear

namespace LeftLinear

open LaxLeftLinear OplaxLeftLinear

variable (C D) in
/-- The identity functor is left-linear, with identity lineators. -/
instance id : (𝟭 D).LeftLinear C where
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- A lax left-linear functor whose lineators `μₗ F c d` are isomorphisms is left-linear, with
oplax lineators their inverses. -/
@[instance_reducible]
noncomputable def ofLaxLeftLinear (F : D ⥤ D') [F.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (μₗ F c d)] : F.LeftLinear C where
  δₗ c d := CategoryTheory.inv (μₗ F c d)
  δₗ_naturality_left f d := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, μₗ_naturality_left]
  δₗ_naturality_right c _ _ f := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, μₗ_naturality_right]
  δₗ_associativity c c' d := by
    rw [← cancel_epi (μₗ F (c ⊗ c') d)]
    simp
  δₗ_unitality_inv d := by
    rw [IsIso.eq_comp_inv, μₗ_unitality_inv]
  μₗ_comp_δₗ _ _ := IsIso.hom_inv_id _
  δₗ_comp_μₗ _ _ := IsIso.inv_hom_id _

/-- Strengthening a lax functor keeps its forward lineators. -/
lemma ofLaxLeftLinear_μₗ (F : D ⥤ D') [F.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (μₗ F c d)] (c : C) (d : D) :
    @LaxLeftLinear.μₗ _ _ _ _ F C _ _ _ _
      (ofLaxLeftLinear (C := C) F).toLaxLeftLinear c d = μₗ F c d := by rfl

/-- The oplax lineators of `LeftLinear.ofLaxLeftLinear F` are the inverses of the lax ones. -/
lemma ofLaxLeftLinear_δₗ (F : D ⥤ D') [F.LaxLeftLinear C] [∀ (c : C) (d : D), IsIso (μₗ F c d)]
    (c : C) (d : D) :
    letI := ofLaxLeftLinear (C := C) F
    δₗ F c d = CategoryTheory.inv (μₗ F c d) := by
  rfl

/-- An oplax left-linear functor whose lineators `δₗ F c d` are isomorphisms is left-linear, with
lax lineators their inverses. -/
@[instance_reducible]
noncomputable def ofOplaxLeftLinear (F : D ⥤ D') [inst : F.OplaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (δₗ F c d)] : F.LeftLinear C :=
  { inst with
    μₗ c d := CategoryTheory.inv (δₗ F c d)
    μₗ_naturality_left f d := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, ← δₗ_naturality_left, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id]
    μₗ_naturality_right c _ _ f := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, ← δₗ_naturality_right, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id]
    μₗ_associativity c c' d := by
      rw [IsIso.inv_comp_eq, δₗ_associativity_assoc]
      simp
    μₗ_unitality d := by
      rw [IsIso.eq_inv_comp, δₗ_unitality_hom]
    μₗ_comp_δₗ _ _ := IsIso.inv_hom_id _
    δₗ_comp_μₗ _ _ := IsIso.hom_inv_id _ }

/-- The lax lineators of `LeftLinear.ofOplaxLeftLinear F` are the inverses of the oplax ones. -/
lemma ofOplaxLeftLinear_μₗ (F : D ⥤ D') [F.OplaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (δₗ F c d)] (c : C) (d : D) :
    letI := ofOplaxLeftLinear (C := C) F
    μₗ F c d = CategoryTheory.inv (δₗ F c d) := by
  rfl

section comp

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.LeftLinear C] [G.LeftLinear C]

/-- The composite of left-linear functors is left-linear, with the lineators of
`LaxLeftLinear.comp` and `OplaxLeftLinear.comp`. -/
instance comp : (F ⋙ G).LeftLinear C where
  μₗ_comp_δₗ c d := by simp [← G.map_comp_assoc]
  δₗ_comp_μₗ c d := by simp [← G.map_comp]

end comp

end LeftLinear

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {D : Type*} [Category* D] {D' : Type*} [Category* D']

/-- A natural transformation `τ : F₁ ⟶ F₂` between lax left-linear functors is left-linear
(equivariant) if it commutes with the lineators:
`μₗ F₁ c d ≫ τ.app (c ⊙ₗ d) = c ⊴ₗ τ.app d ≫ μₗ F₂ c d`. -/
class IsLeftLinear {F₁ F₂ : D ⥤ D'} (τ : F₁ ⟶ F₂) (C : Type*) [Category* C]
    [MonoidalCategory C] [MonoidalLeftAction C D] [MonoidalLeftAction C D']
    [F₁.LaxLeftLinear C] [F₂.LaxLeftLinear C] : Prop where
  μₗ_comp_app (τ) (c : C) (d : D) :
    μₗ F₁ c d ≫ τ.app (c ⊙ₗ d) = c ⊴ₗ τ.app d ≫ μₗ F₂ c d := by cat_disch

namespace IsLeftLinear

attribute [reassoc (attr := simp)] μₗ_comp_app

variable {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalLeftAction C D]
  [MonoidalLeftAction C D'] {D'' : Type*} [Category* D''] [MonoidalLeftAction C D'']
  {F₁ F₂ F₃ : D ⥤ D'} [F₁.LaxLeftLinear C] [F₂.LaxLeftLinear C] [F₃.LaxLeftLinear C]
  (τ : F₁ ⟶ F₂)

/-- The identity natural transformation is left-linear. -/
instance id : IsLeftLinear (𝟙 F₁) C where

/-- The vertical composite of left-linear natural transformations is left-linear. -/
instance comp (τ' : F₂ ⟶ F₃) [IsLeftLinear τ C] [IsLeftLinear τ' C] :
    IsLeftLinear (τ ≫ τ') C where
  μₗ_comp_app c d := by simp

/-- The horizontal composite of left-linear natural transformations is left-linear, for the
left-linear structures of `Functor.LaxLeftLinear.comp`. -/
instance hcomp {G₁ G₂ : D' ⥤ D''} [G₁.LaxLeftLinear C] [G₂.LaxLeftLinear C] (τ' : G₁ ⟶ G₂)
    [IsLeftLinear τ C] [IsLeftLinear τ' C] : IsLeftLinear (τ ◫ τ') C where
  μₗ_comp_app c d := by simp [← Functor.map_comp]

instance whiskerRight {G : D' ⥤ D''} [G.LaxLeftLinear C] [IsLeftLinear τ C] :
    IsLeftLinear (Functor.whiskerRight τ G) C := by
  rw [← Functor.hcomp_id]
  infer_instance

instance whiskerLeft {G₁ G₂ : D' ⥤ D''} [G₁.LaxLeftLinear C] [G₂.LaxLeftLinear C]
    (τ' : G₁ ⟶ G₂) [IsLeftLinear τ' C] : IsLeftLinear (Functor.whiskerLeft F₁ τ') C := by
  rw [← Functor.id_hcomp]
  infer_instance

instance (F : D ⥤ D') [F.LaxLeftLinear C] : IsLeftLinear F.leftUnitor.hom C where

instance (F : D ⥤ D') [F.LaxLeftLinear C] : IsLeftLinear F.rightUnitor.hom C where

instance {D''' : Type*} [Category* D'''] [MonoidalLeftAction C D'''] (F : D ⥤ D') (G : D' ⥤ D'')
    (H : D'' ⥤ D''') [F.LaxLeftLinear C] [G.LaxLeftLinear C] [H.LaxLeftLinear C] :
    IsLeftLinear (Functor.associator F G H).hom C where

/-- For left-linear functors, a left-linear natural transformation also commutes with the oplax
lineators `δₗ`. -/
@[reassoc]
lemma app_comp_δₗ {F₁ F₂ : D ⥤ D'} [F₁.LeftLinear C] [F₂.LeftLinear C] (τ : F₁ ⟶ F₂)
    [IsLeftLinear τ C] (c : C) (d : D) :
    τ.app (c ⊙ₗ d) ≫ δₗ F₂ c d = δₗ F₁ c d ≫ c ⊴ₗ τ.app d := by
  rw [← cancel_epi (μₗ F₁ c d), μₗ_comp_app_assoc]
  simp

/-- For left-linear functors, a natural transformation that commutes with the oplax lineators
`δₗ` is left-linear. -/
lemma of_app_comp_δₗ {F₁ F₂ : D ⥤ D'} [F₁.LeftLinear C] [F₂.LeftLinear C] (τ : F₁ ⟶ F₂)
    (h : ∀ (c : C) (d : D), τ.app (c ⊙ₗ d) ≫ δₗ F₂ c d = δₗ F₁ c d ≫ c ⊴ₗ τ.app d) :
    IsLeftLinear τ C where
  μₗ_comp_app c d := by
    rw [← cancel_mono (δₗ F₂ c d), Category.assoc, h]
    simp

end IsLeftLinear

end CategoryTheory.NatTrans

namespace CategoryTheory.Iso

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  {F₁ F₂ : D ⥤ D'} [F₁.LaxLeftLinear C] [F₂.LaxLeftLinear C]

/-- The inverse of a natural isomorphism whose forward map is left-linear is left-linear. -/
instance (e : F₁ ≅ F₂) [NatTrans.IsLeftLinear e.hom C] :
    NatTrans.IsLeftLinear e.inv C where
  μₗ_comp_app c d := by
    rw [← cancel_mono (e.hom.app (c ⊙ₗ d))]
    simp [← actionHomRight_comp_assoc]

end CategoryTheory.Iso

namespace CategoryTheory.Adjunction

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)

variable (C) in
/-- The right adjoint of an oplax left-linear functor is lax left-linear: the lineator
`μₗ G c d : c ⊙ₗ G.obj d ⟶ G.obj (c ⊙ₗ d)` is the adjoint of
`δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d : F.obj (c ⊙ₗ G.obj d) ⟶ c ⊙ₗ d`. -/
@[instance_reducible]
def rightAdjointLaxLeftLinear [F.OplaxLeftLinear C] : G.LaxLeftLinear C where
  μₗ c d := adj.homEquiv _ _ (δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d)
  μₗ_naturality_left f d := (adj.homEquiv _ _).symm.injective (by
    simp [homEquiv_unit, homEquiv_counit, action_exchange])
  μₗ_naturality_right c _ _ f := (adj.homEquiv _ _).symm.injective (by
    simp [homEquiv_unit, homEquiv_counit, ← actionHomRight_comp])
  μₗ_associativity c c' d := (adj.homEquiv _ _).symm.injective (by
    simp [homEquiv_unit, homEquiv_counit, ← actionHomRight_comp])
  μₗ_unitality d := (adj.homEquiv _ _).symm.injective (by
    simp [homEquiv_unit, homEquiv_counit])

/-- The lax lineators of `adj.rightAdjointLaxLeftLinear C`. -/
lemma rightAdjointLaxLeftLinear_μₗ [F.OplaxLeftLinear C] (c : C) (d : D') :
    letI := adj.rightAdjointLaxLeftLinear C
    μₗ G c d = adj.homEquiv _ _ (δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d) := by
  rfl

variable (C)

/-- If `F` is left-linear and `G` carries the lax left-linear structure of
`adj.rightAdjointLaxLeftLinear C`, the unit `𝟭 D ⟶ F ⋙ G` of the adjunction is left-linear. -/
theorem isLeftLinear_unit [F.LeftLinear C] :
    letI := adj.rightAdjointLaxLeftLinear C
    NatTrans.IsLeftLinear adj.unit C := by
  let := adj.rightAdjointLaxLeftLinear C
  refine ⟨fun c d ↦ (adj.homEquiv _ _).symm.injective ?_⟩
  simp [rightAdjointLaxLeftLinear_μₗ, homEquiv_unit, homEquiv_counit,
    ← actionHomRight_comp_assoc, -actionHomRight_comp]

/-- If `F` is left-linear and `G` carries the lax left-linear structure of
`adj.rightAdjointLaxLeftLinear C`, the counit `G ⋙ F ⟶ 𝟭 D'` of the adjunction is
left-linear. -/
theorem isLeftLinear_counit [F.LeftLinear C] :
    letI := adj.rightAdjointLaxLeftLinear C
    NatTrans.IsLeftLinear adj.counit C := by
  let := adj.rightAdjointLaxLeftLinear C
  exact ⟨fun c d ↦ by simp [rightAdjointLaxLeftLinear_μₗ, homEquiv_unit]⟩

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)

/-- The mate `F.obj (c ⊙ₗ d) ⟶ c ⊙ₗ F.obj d` of the lax lineator of the right adjoint `G`: the
adjoint of `c ⊴ₗ adj.unit.app d ≫ μₗ G c (F.obj d) : c ⊙ₗ d ⟶ G.obj (c ⊙ₗ F.obj d)`. -/
def linearityMate [G.LaxLeftLinear C] (c : C) (d : D) : F.obj (c ⊙ₗ d) ⟶ c ⊙ₗ F.obj d :=
  (adj.homEquiv _ _).symm (c ⊴ₗ adj.unit.app d ≫ μₗ G c (F.obj d))

/-- The adjoint of `adj.linearityMate c d` is `c ⊴ₗ adj.unit.app d ≫ μₗ G c (F.obj d)`. -/
lemma homEquiv_linearityMate [G.LaxLeftLinear C] (c : C) (d : D) :
    adj.homEquiv _ _ (adj.linearityMate c d) = c ⊴ₗ adj.unit.app d ≫ μₗ G c (F.obj d) := by
  rw [linearityMate, Equiv.apply_symm_apply]

/-- The unit followed by the image of the mate is the map that defines the mate. -/
@[reassoc]
lemma unit_app_comp_map_linearityMate [G.LaxLeftLinear C] (c : C) (d : D) :
    adj.unit.app (c ⊙ₗ d) ≫ G.map (adj.linearityMate c d) =
      c ⊴ₗ adj.unit.app d ≫ μₗ G c (F.obj d) := by
  have h := adj.homEquiv_linearityMate c d
  rw [homEquiv_unit] at h
  exact h

/-- The mate at `G.obj d` followed by the counit is the image of the lineator of `G` followed by
the counit. -/
@[reassoc]
lemma linearityMate_comp_counit [G.LaxLeftLinear C] (c : C) (d : D') :
    adj.linearityMate c (G.obj d) ≫ c ⊴ₗ adj.counit.app d =
      F.map (μₗ G c d) ≫ adj.counit.app (c ⊙ₗ d) := by
  apply (adj.homEquiv _ _).injective
  rw [homEquiv_naturality_right, homEquiv_linearityMate, homEquiv_naturality_left, homEquiv_unit]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [Category.assoc, ← μₗ_naturality_right, ← actionHomRight_comp_assoc,
    adj.right_triangle_components, adj.right_triangle_components]
  simp

variable (C) in
/-- The left adjoint of a lax left-linear functor is oplax left-linear: the lineator
`δₗ F c d : F.obj (c ⊙ₗ d) ⟶ c ⊙ₗ F.obj d` is the mate `adj.linearityMate c d`. -/
@[instance_reducible]
def leftAdjointOplaxLeftLinear [G.LaxLeftLinear C] : F.OplaxLeftLinear C where
  δₗ c d := adj.linearityMate c d
  δₗ_naturality_left f d := (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_left, homEquiv_naturality_right, homEquiv_linearityMate,
      homEquiv_linearityMate]
    dsimp only [Functor.id_obj, Functor.comp_obj]
    rw [← action_exchange_assoc, μₗ_naturality_left, Category.assoc])
  δₗ_naturality_right c _ _ f := (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_left, homEquiv_naturality_right, homEquiv_linearityMate,
      homEquiv_linearityMate, Category.assoc]
    dsimp only [Functor.id_obj, Functor.comp_obj]
    rw [← μₗ_naturality_right, ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc,
      adj.unit_naturality])
  δₗ_associativity c c' d := (adj.homEquiv _ _).injective (by
    rw [homEquiv_naturality_left, homEquiv_naturality_right, homEquiv_naturality_right,
      homEquiv_linearityMate, homEquiv_linearityMate]
    simp only [Category.assoc, Functor.id_obj, Functor.comp_obj]
    rw [← μₗ_naturality_right, ← actionHomRight_comp_assoc, unit_app_comp_map_linearityMate]
    simp)
  δₗ_unitality_inv d := (adj.homEquiv _ _).injective (by
    simp only [homEquiv_naturality_left, homEquiv_linearityMate]
    rw [homEquiv_unit, actionUnitIso_inv_naturality_assoc]
    dsimp only [Functor.id_obj, Functor.comp_obj]
    rw [μₗ_unitality_inv])

/-- The oplax lineators of `adj.leftAdjointOplaxLeftLinear C` are the mates
`adj.linearityMate c d`. -/
lemma leftAdjointOplaxLeftLinear_δₗ [G.LaxLeftLinear C] (c : C) (d : D) :
    letI := adj.leftAdjointOplaxLeftLinear C
    δₗ F c d = adj.linearityMate c d := by
  rfl

variable (C) in
/-- If `G` is lax left-linear and the mates `adj.linearityMate c d` are isomorphisms, then the left
adjoint `F` of `G` is left-linear, with oplax lineators the mates. -/
@[instance_reducible]
noncomputable def leftAdjointLeftLinear [G.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (adj.linearityMate c d)] : F.LeftLinear C :=
  letI := adj.leftAdjointOplaxLeftLinear C
  haveI (c : C) (d : D) : IsIso (δₗ F c d) := inferInstanceAs (IsIso (adj.linearityMate c d))
  Functor.LeftLinear.ofOplaxLeftLinear F

/-- The lax lineators of `adj.leftAdjointLeftLinear C` are the inverses of the mates. -/
lemma leftAdjointLeftLinear_μₗ [G.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (adj.linearityMate c d)] (c : C) (d : D) :
    letI := adj.leftAdjointLeftLinear C
    μₗ F c d = CategoryTheory.inv (adj.linearityMate c d) := by
  rfl

/-- The oplax lineators of `adj.leftAdjointLeftLinear C` are the mates `adj.linearityMate c d`. -/
lemma leftAdjointLeftLinear_δₗ [G.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (adj.linearityMate c d)] (c : C) (d : D) :
    letI := adj.leftAdjointLeftLinear C
    δₗ F c d = adj.linearityMate c d := by
  rfl

variable (C)

/-- If `G` is lax left-linear and the mates are isomorphisms, the unit `𝟭 D ⟶ F ⋙ G` of the
adjunction is left-linear for the structure of `adj.leftAdjointLeftLinear C`. -/
theorem isLeftLinear_unit_leftAdjoint [G.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (adj.linearityMate c d)] :
    letI := adj.leftAdjointLeftLinear C
    NatTrans.IsLeftLinear adj.unit C := by
  let := adj.leftAdjointLeftLinear C
  refine ⟨fun c d ↦ ?_⟩
  simp only [Functor.LaxLeftLinear.id_μₗ, Functor.LaxLeftLinear.comp_μₗ, Functor.id_obj,
    Functor.comp_obj, Category.id_comp, leftAdjointLeftLinear_μₗ]
  rw [Functor.map_inv, ← Category.assoc, IsIso.eq_comp_inv]
  exact adj.unit_app_comp_map_linearityMate c d

/-- If `G` is lax left-linear and the mates are isomorphisms, the counit `G ⋙ F ⟶ 𝟭 D'` of the
adjunction is left-linear for the structure of `adj.leftAdjointLeftLinear C`. -/
theorem isLeftLinear_counit_leftAdjoint [G.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (adj.linearityMate c d)] :
    letI := adj.leftAdjointLeftLinear C
    NatTrans.IsLeftLinear adj.counit C := by
  let := adj.leftAdjointLeftLinear C
  refine ⟨fun c d ↦ ?_⟩
  simp only [Functor.LaxLeftLinear.id_μₗ, Functor.LaxLeftLinear.comp_μₗ, Functor.id_obj,
    Functor.comp_obj, Category.comp_id, leftAdjointLeftLinear_μₗ]
  rw [Category.assoc, IsIso.inv_comp_eq]
  exact (adj.linearityMate_comp_counit c d).symm

end CategoryTheory.Adjunction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [MonoidalLeftAction C M] (X Y : C) [ExactPairing X Y]

/-- Two morphisms `f g : a ⟶ X ⊙ₗ m` are equal if they are equal after acting by `Y` and
composing with `actionPairingCounit X Y m`. -/
lemma eq_of_actionHomRight_comp_actionPairingCounit_eq {a m : M} {f g : a ⟶ X ⊙ₗ m}
    (h : Y ⊴ₗ f ≫ actionPairingCounit X Y m = Y ⊴ₗ g ≫ actionPairingCounit X Y m) :
    f = g := by
  have key (k : a ⟶ (actionLeft M X).obj m) :
      ((actionLeftAdjunction (M := M) X Y).homEquiv a m).symm k =
        (actionLeft M Y).map k ≫ actionPairingCounit X Y m := by
    rw [Adjunction.homEquiv_counit, actionLeftAdjunction_counit_app]
  apply ((actionLeftAdjunction (M := M) X Y).homEquiv a m).symm.injective
  exact (key f).trans (h.trans (key g).symm)

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace CategoryTheory.Functor.LaxLeftLinear

open MonoidalCategory MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  (G : D' ⥤ D) [G.LaxLeftLinear C]

/-- The lineators `μₗ G c e : c ⊙ₗ G.obj e ⟶ G.obj (c ⊙ₗ e)` of a lax left-linear functor `G`, as
a natural transformation `G ⋙ actionLeft D c ⟶ actionLeft D' c ⋙ G`. -/
def lineator (c : C) : TwoSquare G (actionLeft D' c) (actionLeft D c) G where
  app e := μₗ G c e
  naturality _ _ f := μₗ_naturality_right G c f

/-- The component of `lineator G c` at `e` is the lineator `μₗ G c e`. -/
@[simp]
lemma lineator_app (c : C) (e : D') : (lineator G c).app e = μₗ G c e :=
  (rfl)

variable (X Y : C) [ExactPairing X Y]

/-- The lineators at `X` and `Y` of a lax left-linear functor are compatible with the evaluation
of an exact pairing: `Y ⊴ₗ μₗ G X e ≫ μₗ G Y (X ⊙ₗ e)` followed by the image of the evaluation at
`e` is the evaluation at `G.obj e`. -/
lemma μₗ_comp_actionPairingCounit (e : D') :
    Y ⊴ₗ μₗ G X e ≫ μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e) =
      actionPairingCounit X Y (G.obj e) := by
  simp only [actionPairingCounit, Functor.map_comp]
  rw [μₗ_associativity_inv_assoc, ← μₗ_naturality_left_assoc, ← μₗ_unitality]

/-- The mate of the lineators `lineator G Y` along the adjunctions `Y ⊙ₗ - ⊣ X ⊙ₗ -` of an exact
pairing `ExactPairing X Y`. Its component at `e` is a map `G.obj (X ⊙ₗ e) ⟶ X ⊙ₗ G.obj e`. -/
noncomputable def dualLineator : TwoSquare (actionLeft D' X) G G (actionLeft D X) :=
  mateEquiv (actionLeftAdjunction (M := D') X Y) (actionLeftAdjunction (M := D) X Y)
    (lineator G Y)

/-- The component of `dualLineator G X Y` at `e` is characterized by its image under `Y ⊴ₗ -`
followed by the evaluation at `G.obj e`. -/
lemma dualLineator_comp_actionPairingCounit (e : D') :
    Y ⊴ₗ (dualLineator G X Y).app e ≫ actionPairingCounit X Y (G.obj e) =
      μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e) := by
  have h := mateEquiv_counit (actionLeftAdjunction (M := D') X Y)
    (actionLeftAdjunction (M := D) X Y) (lineator G Y) e
  rw [actionLeftAdjunction_counit_app, actionLeftAdjunction_counit_app] at h
  exact h

/-- The lineator `μₗ G X e` has the component of `dualLineator G X Y` at `e` as a left inverse. -/
lemma μₗ_comp_dualLineator_app (e : D') :
    μₗ G X e ≫ (dualLineator G X Y).app e = 𝟙 _ := by
  have key (r : G.obj (X ⊙ₗ e) ⟶ X ⊙ₗ G.obj e)
      (hr : Y ⊴ₗ r ≫ actionPairingCounit X Y (G.obj e) =
        μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e)) : μₗ G X e ≫ r = 𝟙 _ := by
    apply eq_of_actionHomRight_comp_actionPairingCounit_eq X Y (m := G.obj e)
    rw [actionHomRight_comp, actionHomRight_id, Category.id_comp, Category.assoc, hr,
      μₗ_comp_actionPairingCounit]
  exact key _ (dualLineator_comp_actionPairingCounit G X Y e)

end CategoryTheory.Functor.LaxLeftLinear

namespace CategoryTheory.Adjunction

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)

/-- The mate `adj.linearityMate c d` is the component at `d` of the transpose, along `adj` and
`adj`, of the natural transformation `lineator G c`. -/
lemma linearityMate_eq_mateEquiv_symm_app [G.LaxLeftLinear C] (c : C) (d : D) :
    adj.linearityMate c d = ((mateEquiv adj adj).symm (lineator G c)).app d := by
  apply (adj.homEquiv _ _).injective
  rw [homEquiv_linearityMate]
  exact (unit_mateEquiv_symm adj adj (lineator G c) d).trans (adj.homEquiv_unit ..).symm

/-- Let `ExactPairing X Y` be an exact pairing and let `G` be lax left-linear. The mates
`adj.linearityMate Y d` are all invertible if and only if the lineators `μₗ G X e` are all
invertible. -/
theorem isIso_linearityMate_iff [G.LaxLeftLinear C] (X Y : C) [ExactPairing X Y] :
    (∀ d : D, IsIso (adj.linearityMate Y d)) ↔ ∀ e : D', IsIso (μₗ G X e) := by
  let p := actionLeftAdjunction (M := D) X Y
  let p' := actionLeftAdjunction (M := D') X Y
  have key := iterated_mateEquiv_conjugateEquiv adj adj p p'
    ((mateEquiv adj adj).symm (lineator G Y))
  rw [Equiv.apply_symm_apply] at key
  have h₁ : (∀ d : D, IsIso (adj.linearityMate Y d)) ↔
      IsIso ((mateEquiv adj adj).symm (lineator G Y)) := by
    refine Iff.trans ?_ (NatTrans.isIso_iff_isIso_app _).symm
    exact forall_congr' fun d => by
      rw [linearityMate_eq_mateEquiv_symm_app]
      exact Iff.rfl
  have h₂ : IsIso ((mateEquiv adj adj).symm (lineator G Y)) ↔ IsIso (dualLineator G X Y) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [show dualLineator G X Y = _ from key]
      infer_instance
    · rw [show dualLineator G X Y = _ from key] at h
      exact conjugateEquiv_of_iso (adj.comp p') (p.comp adj) _
  have h₃ : IsIso (dualLineator G X Y) ↔ ∀ e : D', IsIso (μₗ G X e) := by
    have aux (e : D') (r : G.obj (X ⊙ₗ e) ⟶ X ⊙ₗ G.obj e) (hr : μₗ G X e ≫ r = 𝟙 _) :
        IsIso r ↔ IsIso (μₗ G X e) :=
      ⟨fun _ => IsIso.of_isIso_fac_right hr, fun _ => IsIso.of_isIso_fac_left hr⟩
    exact Iff.trans (NatTrans.isIso_iff_isIso_app _)
      (forall_congr' fun e => aux e _ (μₗ_comp_dualLineator_app G X Y e))
  exact h₁.trans (h₂.trans h₃)

/-- If `G` is left-linear and `C` is left rigid, the mate `adj.linearityMate c d` is invertible
for all `c` and `d`: it is the mate at `c`, which has the left dual `ᘁc` as `X` in
`isIso_linearityMate_iff`. -/
instance isIso_linearityMate [G.LeftLinear C] [LeftRigidCategory C] (c : C) (d : D) :
    IsIso (adj.linearityMate c d) :=
  (adj.isIso_linearityMate_iff (HasLeftDual.leftDual (Y := c)) c).2 (fun _ => inferInstance) d

/-- For `F ⊣ G` with `F` oplax left-linear, the mate of the lax lineator of `G` (for the lax
structure `adj.rightAdjointLaxLeftLinear C`) is the oplax lineator of `F`. -/
lemma linearityMate_rightAdjointLaxLeftLinear [F.OplaxLeftLinear C] (c : C) (d : D) :
    letI := adj.rightAdjointLaxLeftLinear C
    adj.linearityMate c d = δₗ F c d := by
  let := adj.rightAdjointLaxLeftLinear C
  have aux (u : d ⟶ G.obj (F.obj d)) (v : F.obj (G.obj (F.obj d)) ⟶ F.obj d)
      (h : F.map u ≫ v = 𝟙 _) :
      F.map (c ⊴ₗ u) ≫ δₗ F c (G.obj (F.obj d)) ≫ c ⊴ₗ v = δₗ F c d := by
    rw [δₗ_naturality_right_assoc, ← actionHomRight_comp, h, actionHomRight_id, Category.comp_id]
  have key : F.map (c ⊴ₗ adj.unit.app d) ≫ δₗ F c (G.obj (F.obj d)) ≫
      c ⊴ₗ adj.counit.app (F.obj d) = δₗ F c d :=
    aux _ _ (adj.left_triangle_components d)
  have aux' (u : d ⟶ G.obj (F.obj d)) (w : F.obj (c ⊙ₗ G.obj (F.obj d)) ⟶ c ⊙ₗ F.obj d)
      (h : F.map (c ⊴ₗ u) ≫ w = δₗ F c d) :
      c ⊴ₗ u ≫ adj.unit.app _ ≫ G.map w = adj.unit.app (c ⊙ₗ d) ≫ G.map (δₗ F c d) := by
    rw [← adj.unit_naturality_assoc, ← Functor.map_comp, h]
  apply (adj.homEquiv _ _).injective
  rw [homEquiv_linearityMate, rightAdjointLaxLeftLinear_μₗ, homEquiv_unit, homEquiv_unit]
  exact aux' _ _ key

/-- If `F` is left-linear and `C` is right rigid, the lax lineators `μₗ G c d` of the structure
`adj.rightAdjointLaxLeftLinear C` are invertible: they are mates of the invertible lineators of
`F` at the right dual of `c`, see `isIso_linearityMate_iff`. -/
theorem isIso_μₗ_rightAdjointLaxLeftLinear [F.LeftLinear C] [RightRigidCategory C] (c : C)
    (d : D') :
    letI := adj.rightAdjointLaxLeftLinear C
    IsIso (μₗ G c d) := by
  let := adj.rightAdjointLaxLeftLinear C
  have h (e : D) : IsIso (adj.linearityMate (HasRightDual.rightDual (X := c)) e) := by
    rw [linearityMate_rightAdjointLaxLeftLinear]
    infer_instance
  exact (adj.isIso_linearityMate_iff c (HasRightDual.rightDual (X := c))).1 h d

variable (C) in
/-- If `F` is left-linear and `C` is right rigid, the right adjoint `G` of `F` is left-linear,
with lax lineators those of `adj.rightAdjointLaxLeftLinear C`. -/
@[instance_reducible]
noncomputable def rightAdjointLeftLinear [F.LeftLinear C] [RightRigidCategory C] :
    G.LeftLinear C :=
  letI := adj.rightAdjointLaxLeftLinear C
  haveI (c : C) (d : D') : IsIso (μₗ G c d) := adj.isIso_μₗ_rightAdjointLaxLeftLinear c d
  Functor.LeftLinear.ofLaxLeftLinear G

end CategoryTheory.Adjunction

namespace CategoryTheory.Equivalence

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']

variable (C) in
/-- If the functor of an equivalence `e` is left-linear, so is its inverse, with lax lineators
those of `e.toAdjunction.rightAdjointLaxLeftLinear C`. -/
@[instance_reducible]
noncomputable def inverseLeftLinear (e : D ≌ D') [e.functor.LeftLinear C] :
    e.inverse.LeftLinear C :=
  letI := e.toAdjunction.rightAdjointLaxLeftLinear C
  haveI (c : C) (d : D') : IsIso (μₗ e.inverse c d) := by
    rw [Adjunction.rightAdjointLaxLeftLinear_μₗ, Adjunction.homEquiv_unit, toAdjunction_unit,
      toAdjunction_counit]
    infer_instance
  Functor.LeftLinear.ofLaxLeftLinear e.inverse

variable (e : D ≌ D') [e.functor.LeftLinear C]

/-- The lax lineators of `e.inverseLeftLinear C`: `μₗ e.inverse c d` is the adjoint of
`δₗ e.functor c (e.inverse.obj d) ≫ c ⊴ₗ e.counit.app d`. -/
lemma inverseLeftLinear_μₗ (c : C) (d : D') :
    letI := e.inverseLeftLinear C
    μₗ e.inverse c d = e.unit.app (c ⊙ₗ e.inverse.obj d) ≫
      e.inverse.map (δₗ e.functor c (e.inverse.obj d) ≫ c ⊴ₗ e.counit.app d) := by
  rfl

/-- The oplax lineators of `e.inverseLeftLinear C` are the inverses of its lax lineators. -/
lemma inverseLeftLinear_δₗ (c : C) (d : D') :
    letI := e.inverseLeftLinear C
    δₗ e.inverse c d = CategoryTheory.inv (μₗ e.inverse c d) := by
  rfl

variable (C)

/-- For the left-linear structure `e.inverseLeftLinear C` on the inverse, the unit
`𝟭 D ⟶ e.functor ⋙ e.inverse` of the equivalence is left-linear. -/
theorem isLeftLinear_unit :
    letI := e.inverseLeftLinear C
    NatTrans.IsLeftLinear e.unit C :=
  e.toAdjunction.isLeftLinear_unit C

/-- For the left-linear structure `e.inverseLeftLinear C` on the inverse, the counit
`e.inverse ⋙ e.functor ⟶ 𝟭 D'` of the equivalence is left-linear. -/
theorem isLeftLinear_counit :
    letI := e.inverseLeftLinear C
    NatTrans.IsLeftLinear e.counit C :=
  e.toAdjunction.isLeftLinear_counit C

end CategoryTheory.Equivalence

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The fixed-source action functor is oplax left-linear with action associator lineators. -/
@[instance_reducible] def actionRightOplaxLeftLinear (m : M) :
    (actionRight C m).OplaxLeftLinear C where
  δₗ X Y := (αₗ X Y m).hom
  δₗ_naturality_left f Y := by
    -- Expand the fixed-source action functor map to the action on morphisms.
    change (f ▷ Y) ⊵ₗ m ≫ (αₗ _ Y m).hom = (αₗ _ Y m).hom ≫ f ⊵ₗ (Y ⊙ₗ m)
    rw [whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  δₗ_naturality_right X _ _ f := by
    -- Expand the fixed-source action functor map to the action on morphisms.
    change (X ◁ f) ⊵ₗ m ≫ (αₗ X _ m).hom = (αₗ X _ m).hom ≫ X ⊴ₗ f ⊵ₗ m
    rw [whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  δₗ_associativity X Y Z := (associator_actionHom X Y Z m).symm
  δₗ_unitality_inv Y := by
    -- Expand the fixed-source action functor map to the action on morphisms.
    change (λₗ (Y ⊙ₗ m)).inv = (λ_ Y).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) Y m).hom
    rw [← cancel_mono (λₗ (Y ⊙ₗ m)).hom]
    simp only [Category.assoc, Iso.inv_hom_id]
    rw [← leftUnitor_actionHom, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]

/-- The oplax lineator of the fixed-source action functor is its action associator. -/
theorem actionRightOplaxLeftLinear_δₗ (m : M) (X Y : C) :
    letI := actionRightOplaxLeftLinear (C := C) m
    Functor.OplaxLeftLinear.δₗ (actionRight C m) X Y = (αₗ X Y m).hom := by
  rfl

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
