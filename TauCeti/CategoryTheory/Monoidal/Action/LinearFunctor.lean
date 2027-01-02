/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Composition, natural transformations and equivalences of linear functors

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
  left-linear, and `Functor.RightLinear.ofLaxRightLinear` is the same statement for right
  actions;
* `Functor.LeftLinear.ofIso`: a functor with coherent natural isomorphisms `F (c ⊙ₗ d) ≅ c ⊙ₗ F d`
  is left-linear;
* `NatTrans.IsLeftLinear`: a natural transformation between lax left-linear functors is
  left-linear (equivariant) when it commutes with the lineators. These are closed under
  identities, vertical and horizontal composition, whiskering and inverses (of isomorphisms and of
  invertible transformations, `NatTrans.IsLeftLinear.inv`), and the unitors and
  associators of functor composition are left-linear. Between left-linear functors, it is
  equivalent to commute with the oplax lineators (`app_comp_δₗ`, `of_app_comp_δₗ`). The image
  of a morphism `c ⊙ₗ d ⟶ d'` under a lax left-linear functor, precomposed with the lineator, can be
  computed on an isomorphic functor (`NatTrans.IsLeftLinear.μₗ_comp_map_eq`);
* `Adjunction.rightAdjointLaxLeftLinear`: the right adjoint of an oplax left-linear functor is lax
  left-linear; when the left adjoint is left-linear, the unit and counit are left-linear;
* `Functor.LeftLinear.ofOplaxLeftLinear`: an oplax left-linear functor with invertible lineators
  is left-linear;
* `Functor.LaxLeftLinear.lineator`: the lineators of a lax left-linear functor as a natural
  transformation;
* `Adjunction.linearityMate`, `Adjunction.leftAdjointOplaxLeftLinear`: the left adjoint of a lax
  left-linear functor is oplax left-linear, with lineator the mate `linearityMate`. This mate is a
  component of the Mathlib mate `(mateEquiv adj adj).symm (lineator G c)`
  (`linearityMate_eq_mateEquiv_symm_app`). For the lax structure `rightAdjointLaxLeftLinear` it is
  the given oplax lineator (`linearityMate_rightAdjointLaxLeftLinear`);
* `Adjunction.leftAdjointLeftLinear`: if the mates `linearityMate` are invertible, the left
  adjoint is left-linear, and the unit and counit are left-linear
  (`Adjunction.isLeftLinear_unit_leftAdjoint`, `Adjunction.isLeftLinear_counit_leftAdjoint`);
* `Adjunction.isLeftLinear_mateEquiv` and `Adjunction.isLeftLinear_mateEquiv_symm`: Mathlib's
  mates bijection preserves equivariance in both directions, as soon as the unit and the counit
  that the relevant pasting uses are equivariant. Only the lax left-linear structures of the six
  functors are needed. `Adjunction.isLeftLinear_conjugateEquiv` and
  `Adjunction.isLeftLinear_conjugateEquiv_symm` are the same statements for conjugation,
  through `Adjunction.conjugateEquiv_eq_mateEquiv`;
* `Equivalence.inverseLeftLinear`: the inverse of a left-linear equivalence is left-linear, and
  the unit and counit of the equivalence are then left-linear, so that an equivalence whose
  functor is equivariant is an equivalence of categories with an action. The image of a morphism
  `c ⊙ₗ d ⟶ d'` under the inverse is determined by `Equivalence.inverseLeftLinear_μₗ_comp_map`;
* `MonoidalCategory.MonoidalLeftAction.actionRightLeftLinear`: the functor `c ↦ c ⊙ₗ m` is
  left-linear, with the action associators as lineators; for the action of a monoidal category on
  itself this is `MonoidalCategory.tensorRightLeftLinear`, making `tensorRight X` left-linear;
  for these lineators the natural isomorphisms `rightUnitorNatIso C` and `tensorRightTensor X Y`
  are left-linear.

The right-linear identity and composition instances are the right-action counterparts of
the corresponding `LaxLeftLinear`, `OplaxLeftLinear` and `LeftLinear` instances in this module.
Horizontal composition of transformations commuting with lax right lineators uses only right
actions and those lineator equations.

The constructions follow their monoidal counterparts in Mathlib: `Functor.LaxMonoidal.comp`,
`NatTrans.IsMonoidal`, `Adjunction.rightAdjointLaxMonoidal`, `Equivalence.inverseMonoidal`,
`Adjunction.leftAdjointOplaxMonoidal` (for `leftAdjointOplaxLeftLinear`) and
`Functor.Monoidal.ofOplaxMonoidal` (for `ofOplaxLeftLinear`).

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.12.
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
  δₗ_naturality_left f d :=
    (CommSq.vert_inv (g := asIso (μₗ F _ d)) (h := asIso (μₗ F _ d))
      ⟨μₗ_naturality_left F f d⟩).w
  δₗ_naturality_right c _ _ f :=
    (CommSq.vert_inv (g := asIso (μₗ F c _)) (h := asIso (μₗ F c _))
      ⟨μₗ_naturality_right F c f⟩).w
  δₗ_associativity c c' d := by
    rw [← cancel_epi (μₗ F (c ⊗ c') d)]
    simp
  δₗ_unitality_inv d := by
    rw [IsIso.eq_comp_inv, μₗ_unitality_inv]
  μₗ_comp_δₗ _ _ := IsIso.hom_inv_id _
  δₗ_comp_μₗ _ _ := IsIso.inv_hom_id _

/-- Strengthening a lax functor keeps its lax left-linear structure. -/
lemma ofLaxLeftLinear_toLaxLeftLinear (F : D ⥤ D') [inst : F.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (μₗ F c d)] :
    (ofLaxLeftLinear (C := C) F).toLaxLeftLinear = inst :=
  (rfl)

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
    μₗ_naturality_left f d :=
      (CommSq.vert_inv (g := asIso (δₗ F _ d)) (h := asIso (δₗ F _ d))
        ⟨δₗ_naturality_left F f d⟩).w
    μₗ_naturality_right c _ _ f :=
      (CommSq.vert_inv (g := asIso (δₗ F c _)) (h := asIso (δₗ F c _))
        ⟨δₗ_naturality_right F c f⟩).w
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

/-- The oplax left-linear structure of `LeftLinear.ofOplaxLeftLinear F` is that of `F`. -/
lemma ofOplaxLeftLinear_toOplaxLeftLinear (F : D ⥤ D') [inst : F.OplaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (δₗ F c d)] :
    (ofOplaxLeftLinear (C := C) F).toOplaxLeftLinear = inst :=
  (rfl)

/-- A functor `F` with isomorphisms `F (c ⊙ₗ d) ≅ c ⊙ₗ F d` is left-linear if these are natural and
compatible with the associativity and unit isomorphisms of the actions. They are the oplax
lineators, and their inverses are the lax ones. -/
@[instance_reducible]
def ofIso (F : D ⥤ D') (e : ∀ (c : C) (d : D), F.obj (c ⊙ₗ d) ≅ c ⊙ₗ F.obj d)
    (naturality_left : ∀ ⦃c c' : C⦄ (f : c ⟶ c') (d : D),
      F.map (f ⊵ₗ d) ≫ (e c' d).hom = (e c d).hom ≫ f ⊵ₗ F.obj d)
    (naturality_right : ∀ (c : C) ⦃d d' : D⦄ (f : d ⟶ d'),
      F.map (c ⊴ₗ f) ≫ (e c d').hom = (e c d).hom ≫ c ⊴ₗ F.map f)
    (associativity : ∀ (c c' : C) (d : D),
      (e (c ⊗ c') d).hom ≫ (αₗ c c' (F.obj d)).hom =
        F.map (αₗ c c' d).hom ≫ (e c (c' ⊙ₗ d)).hom ≫ c ⊴ₗ (e c' d).hom)
    (unitality : ∀ d : D, (e (𝟙_ C) d).hom ≫ (λₗ (F.obj d)).hom = F.map (λₗ d).hom) :
    F.LeftLinear C where
  δₗ c d := (e c d).hom
  δₗ_naturality_left f d := naturality_left f d
  δₗ_naturality_right c _ _ f := naturality_right c f
  δₗ_associativity := associativity
  δₗ_unitality_inv d := by
    rw [← cancel_mono (λₗ (F.obj d)).hom, Category.assoc, unitality, ← F.map_comp]
    simp
  μₗ c d := (e c d).inv
  μₗ_naturality_left f d := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, naturality_left]
  μₗ_naturality_right c _ _ f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, naturality_right]
  μₗ_associativity c c' d := by
    rw [Iso.inv_comp_eq, reassoc_of% (associativity c c' d)]
    simp [← actionHomRight_comp_assoc]
  μₗ_unitality d := by rw [Iso.eq_inv_comp, unitality]
  μₗ_comp_δₗ c d := (e c d).inv_hom_id
  δₗ_comp_μₗ c d := (e c d).hom_inv_id

/-! The next two lemmas are not `simp` lemmas. A functor for which the instance is given by `ofIso`
has its own lemmas on the lineators, and these two would rewrite the left-hand sides of those. -/

/-- The oplax lineators of `ofIso` are the given isomorphisms. -/
lemma ofIso_δₗ (F : D ⥤ D') (e : ∀ (c : C) (d : D), F.obj (c ⊙ₗ d) ≅ c ⊙ₗ F.obj d)
    (naturality_left : ∀ ⦃c c' : C⦄ (f : c ⟶ c') (d : D),
      F.map (f ⊵ₗ d) ≫ (e c' d).hom = (e c d).hom ≫ f ⊵ₗ F.obj d)
    (naturality_right : ∀ (c : C) ⦃d d' : D⦄ (f : d ⟶ d'),
      F.map (c ⊴ₗ f) ≫ (e c d').hom = (e c d).hom ≫ c ⊴ₗ F.map f)
    (associativity : ∀ (c c' : C) (d : D),
      (e (c ⊗ c') d).hom ≫ (αₗ c c' (F.obj d)).hom =
        F.map (αₗ c c' d).hom ≫ (e c (c' ⊙ₗ d)).hom ≫ c ⊴ₗ (e c' d).hom)
    (unitality : ∀ d : D, (e (𝟙_ C) d).hom ≫ (λₗ (F.obj d)).hom = F.map (λₗ d).hom)
    (c : C) (d : D) :
    letI := ofIso F e naturality_left naturality_right associativity unitality
    δₗ F c d = (e c d).hom :=
  (rfl)

/-- The lax lineators of `ofIso` are the inverses of the given isomorphisms. -/
lemma ofIso_μₗ (F : D ⥤ D') (e : ∀ (c : C) (d : D), F.obj (c ⊙ₗ d) ≅ c ⊙ₗ F.obj d)
    (naturality_left : ∀ ⦃c c' : C⦄ (f : c ⟶ c') (d : D),
      F.map (f ⊵ₗ d) ≫ (e c' d).hom = (e c d).hom ≫ f ⊵ₗ F.obj d)
    (naturality_right : ∀ (c : C) ⦃d d' : D⦄ (f : d ⟶ d'),
      F.map (c ⊴ₗ f) ≫ (e c d').hom = (e c d).hom ≫ c ⊴ₗ F.map f)
    (associativity : ∀ (c c' : C) (d : D),
      (e (c ⊗ c') d).hom ≫ (αₗ c c' (F.obj d)).hom =
        F.map (αₗ c c' d).hom ≫ (e c (c' ⊙ₗ d)).hom ≫ c ⊴ₗ (e c' d).hom)
    (unitality : ∀ d : D, (e (𝟙_ C) d).hom ≫ (λₗ (F.obj d)).hom = F.map (λₗ d).hom)
    (c : C) (d : D) :
    letI := ofIso F e naturality_left naturality_right associativity unitality
    μₗ F c d = (e c d).inv :=
  (rfl)

section comp

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.LeftLinear C] [G.LeftLinear C]

/-- The composite of left-linear functors is left-linear, with the lineators of
`LaxLeftLinear.comp` and `OplaxLeftLinear.comp`. -/
instance comp : (F ⋙ G).LeftLinear C where
  μₗ_comp_δₗ c d := by simp [← G.map_comp_assoc]
  δₗ_comp_μₗ c d := by simp [← G.map_comp]

end comp

end LeftLinear

namespace RightLinear

open MonoidalRightAction LaxRightLinear OplaxRightLinear

variable {E : Type*} [Category* E] [MonoidalRightAction C E]
  {E' : Type*} [Category* E'] [MonoidalRightAction C E']

/-- A lax right-linear functor whose lineators `μᵣ F d c` are isomorphisms is right-linear, with
oplax lineators their inverses. -/
@[instance_reducible]
noncomputable def ofLaxRightLinear (F : E ⥤ E') [F.LaxRightLinear C]
    [∀ (d : E) (c : C), IsIso (μᵣ F d c)] : F.RightLinear C where
  δᵣ d c := CategoryTheory.inv (μᵣ F d c)
  δᵣ_naturality_right d _ _ f := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, μᵣ_naturality_right]
  δᵣ_naturality_left f c := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, μᵣ_naturality_left]
  δᵣ_associativity d c c' := by
    rw [← cancel_epi (μᵣ F d (c ⊗ c'))]
    simp [← MonoidalRightAction.comp_actionHomLeft]
  δᵣ_unitality_inv d := by
    rw [IsIso.eq_comp_inv, μᵣ_unitality_inv]
  μᵣ_comp_δᵣ _ _ := IsIso.hom_inv_id _
  δᵣ_comp_μᵣ _ _ := IsIso.inv_hom_id _

/-- Strengthening a lax right-linear functor keeps its forward lineators. -/
lemma ofLaxRightLinear_μᵣ (F : E ⥤ E') [F.LaxRightLinear C]
    [∀ (d : E) (c : C), IsIso (μᵣ F d c)] (d : E) (c : C) :
    @LaxRightLinear.μᵣ _ _ _ _ F C _ _ _ _
      (ofLaxRightLinear (C := C) F).toLaxRightLinear d c = μᵣ F d c := by rfl

/-- The oplax lineators of `RightLinear.ofLaxRightLinear F` are the inverses of the lax ones. -/
lemma ofLaxRightLinear_δᵣ (F : E ⥤ E') [F.LaxRightLinear C]
    [∀ (d : E) (c : C), IsIso (μᵣ F d c)] (d : E) (c : C) :
    letI := ofLaxRightLinear (C := C) F
    δᵣ F d c = CategoryTheory.inv (μᵣ F d c) := by
  rfl

end RightLinear

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open MonoidalCategory
open MonoidalRightAction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalRightAction C D]
  {D' : Type*} [Category* D'] [MonoidalRightAction C D']
  {D'' : Type*} [Category* D''] [MonoidalRightAction C D'']

namespace LaxRightLinear

variable (C D) in
/-- The identity functor is lax right-linear, with identity lineators. -/
@[simps]
instance id : (𝟭 D).LaxRightLinear C where
  μᵣ _ _ := 𝟙 _

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.LaxRightLinear C] [G.LaxRightLinear C]

/-- The composite of lax right-linear functors is lax right-linear. -/
@[simps]
instance comp : (F ⋙ G).LaxRightLinear C where
  μᵣ d c := μᵣ G (F.obj d) c ≫ G.map (μᵣ F d c)
  μᵣ_naturality_right d _ _ f := by simp [← G.map_comp, -Functor.map_comp]
  μᵣ_naturality_left f c := by simp [← G.map_comp, -Functor.map_comp]
  μᵣ_associativity d c c' := by
    simp [← G.map_comp, -Functor.map_comp, ← μᵣ_associativity_assoc G]
  μᵣ_unitality d := by simp [← G.map_comp, ← μᵣ_unitality]

end LaxRightLinear

namespace OplaxRightLinear

variable (C D) in
/-- The identity functor is oplax right-linear, with identity lineators. -/
@[simps]
instance id : (𝟭 D).OplaxRightLinear C where
  δᵣ _ _ := 𝟙 _

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.OplaxRightLinear C] [G.OplaxRightLinear C]

/-- The composite of oplax right-linear functors is oplax right-linear. -/
@[simps]
instance comp : (F ⋙ G).OplaxRightLinear C where
  δᵣ d c := G.map (δᵣ F d c) ≫ δᵣ G (F.obj d) c
  δᵣ_naturality_right d _ _ f := by simp [← G.map_comp_assoc]
  δᵣ_naturality_left f c := by simp [← G.map_comp_assoc]
  δᵣ_associativity d c c' := by
    simp [← G.map_comp_assoc, -Functor.map_comp, ← δᵣ_naturality_left_assoc]
  δᵣ_unitality_inv d := by simp

end OplaxRightLinear

namespace RightLinear

open LaxRightLinear OplaxRightLinear

variable (C D) in
/-- The identity functor is right-linear, with identity lineators. -/
instance id : (𝟭 D).RightLinear C where
  μᵣ_comp_δᵣ _ _ := Category.id_comp _
  δᵣ_comp_μᵣ _ _ := Category.id_comp _

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.RightLinear C] [G.RightLinear C]

/-- The composite of right-linear functors is right-linear. -/
instance comp : (F ⋙ G).RightLinear C where
  μᵣ_comp_δᵣ d c := by simp [← G.map_comp_assoc]
  δᵣ_comp_μᵣ d c := by simp [← G.map_comp]

end RightLinear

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

/-- **Transfer of morphisms out of an action along a left-linear isomorphism.** Let `τ : F₁ ⟶ F₂` be
left-linear, with `τ.app d` invertible, and let `f : c ⊙ₗ d ⟶ d'`. If `F₁` carries `f` to `g₁`,
through its lineator, and `τ` intertwines `g₁` with `g₂`, then `F₂` carries `f` to `g₂`. -/
lemma μₗ_comp_map_eq {F₁ F₂ : D ⥤ D'} [F₁.LaxLeftLinear C] [F₂.LaxLeftLinear C] (τ : F₁ ⟶ F₂)
    [IsLeftLinear τ C] {c : C} {d d' : D} [IsIso (τ.app d)] {f : c ⊙ₗ d ⟶ d'}
    {g₁ : c ⊙ₗ F₁.obj d ⟶ F₁.obj d'} {g₂ : c ⊙ₗ F₂.obj d ⟶ F₂.obj d'}
    (hg : c ⊴ₗ τ.app d ≫ g₂ = g₁ ≫ τ.app d') (h : μₗ F₁ c d ≫ F₁.map f = g₁) :
    μₗ F₂ c d ≫ F₂.map f = g₂ := by
  rw [← cancel_epi (c ⊴ₗ τ.app d), hg, ← h, ← μₗ_comp_app_assoc, ← τ.naturality, Category.assoc]

end IsLeftLinear

end CategoryTheory.NatTrans

namespace CategoryTheory.NatTrans

open MonoidalCategory MonoidalRightAction Functor.LaxRightLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalRightAction C D]
  {D' : Type*} [Category* D'] [MonoidalRightAction C D']
  {D'' : Type*} [Category* D''] [MonoidalRightAction C D'']
  {F₁ F₂ : D ⥤ D'} {G₁ G₂ : D' ⥤ D''}
  [F₁.LaxRightLinear C] [F₂.LaxRightLinear C]
  [G₁.LaxRightLinear C] [G₂.LaxRightLinear C]

/-- Horizontal composition preserves commutation with lax right lineators; neither left
linearity nor invertibility of the lineators is required. -/
@[reassoc]
theorem μᵣ_comp_app_hcomp (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂)
    (hf : ∀ (d : D) (c : C), μᵣ F₁ d c ≫ f.app (d ⊙ᵣ c) = f.app d ⊵ᵣ c ≫ μᵣ F₂ d c)
    (hg : ∀ (d : D') (c : C), μᵣ G₁ d c ≫ g.app (d ⊙ᵣ c) = g.app d ⊵ᵣ c ≫ μᵣ G₂ d c)
    (d : D) (c : C) :
    μᵣ (F₁ ⋙ G₁) d c ≫ (f ◫ g).app (d ⊙ᵣ c) =
      (f ◫ g).app d ⊵ᵣ c ≫ μᵣ (F₂ ⋙ G₂) d c := by
  simp only [comp_μᵣ, Functor.comp_obj, NatTrans.hcomp_app, comp_actionHomLeft,
    Category.assoc]
  rw [reassoc_of% g.naturality (μᵣ F₁ d c), reassoc_of% hg (F₁.obj d) c]
  simp only [← G₂.map_comp]
  rw [hf, G₂.map_comp, ← μᵣ_naturality_left_assoc]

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

/-- The inverse of an invertible left-linear natural transformation is left-linear. -/
instance _root_.CategoryTheory.NatTrans.IsLeftLinear.inv (τ : F₁ ⟶ F₂) [IsIso τ]
    [NatTrans.IsLeftLinear τ C] : NatTrans.IsLeftLinear (CategoryTheory.inv τ) C :=
  letI : NatTrans.IsLeftLinear (asIso τ).hom C := ‹NatTrans.IsLeftLinear τ C›
  inferInstanceAs (NatTrans.IsLeftLinear (asIso τ).inv C)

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

end CategoryTheory.Functor.LaxLeftLinear

namespace CategoryTheory.Adjunction

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)

/-- The mate `F.obj (c ⊙ₗ d) ⟶ c ⊙ₗ F.obj d` of the lax lineator of the right adjoint `G`: the
component at `d` of the transpose, along `adj` and `adj`, of the natural transformation
`lineator G c`. -/
def linearityMate [G.LaxLeftLinear C] (c : C) (d : D) : F.obj (c ⊙ₗ d) ⟶ c ⊙ₗ F.obj d :=
  ((mateEquiv adj adj).symm (lineator G c)).app d

/-- The adjoint of `adj.linearityMate c d` is `c ⊴ₗ adj.unit.app d ≫ μₗ G c (F.obj d)`. -/
@[simp]
lemma homEquiv_linearityMate [G.LaxLeftLinear C] (c : C) (d : D) :
    adj.homEquiv _ _ (adj.linearityMate c d) = c ⊴ₗ adj.unit.app d ≫ μₗ G c (F.obj d) := by
  exact (adj.homEquiv_unit ..).trans (unit_mateEquiv_symm adj adj (lineator G c) d).symm

/-- The mate `adj.linearityMate c d` is the component at `d` of the transpose, along `adj` and
`adj`, of the natural transformation `lineator G c`. -/
lemma linearityMate_eq_mateEquiv_symm_app [G.LaxLeftLinear C] (c : C) (d : D) :
    adj.linearityMate c d = ((mateEquiv adj adj).symm (lineator G c)).app d :=
  (rfl)

/-- The unit followed by the image of the mate is the map that defines the mate. -/
@[reassoc]
lemma unit_app_comp_map_linearityMate [G.LaxLeftLinear C] (c : C) (d : D) :
    adj.unit.app (c ⊙ₗ d) ≫ G.map (adj.linearityMate c d) =
      c ⊴ₗ adj.unit.app d ≫ μₗ G c (F.obj d) := by
  rw [linearityMate_eq_mateEquiv_symm_app]
  exact (unit_mateEquiv_symm adj adj (lineator G c) d).symm

/-- The mate at `G.obj d` followed by the counit is the image of the lineator of `G` followed by
the counit. -/
@[reassoc]
lemma linearityMate_comp_counit [G.LaxLeftLinear C] (c : C) (d : D') :
    adj.linearityMate c (G.obj d) ≫ c ⊴ₗ adj.counit.app d =
      F.map (μₗ G c d) ≫ adj.counit.app (c ⊙ₗ d) := by
  rw [linearityMate_eq_mateEquiv_symm_app]
  exact (mateEquiv_counit_symm adj adj (lineator G c) d).symm

/-- Equivariance of the unit makes the mate a section of the lax lineator of the left
adjoint. No invertibility hypothesis is needed. -/
@[reassoc]
lemma linearityMate_comp_μₗ_of_isLeftLinear_unit [F.LaxLeftLinear C]
    [G.LaxLeftLinear C] [NatTrans.IsLeftLinear adj.unit C] (c : C) (d : D) :
    adj.linearityMate c d ≫ μₗ F c d = 𝟙 _ := by
  apply (adj.homEquiv _ _).injective
  rw [homEquiv_naturality_right, homEquiv_linearityMate, homEquiv_id]
  have h := NatTrans.IsLeftLinear.μₗ_comp_app adj.unit c d
  simp only [Functor.LaxLeftLinear.id_μₗ, Functor.LaxLeftLinear.comp_μₗ,
    Functor.id_obj, Functor.comp_obj, Category.id_comp] at h
  simpa only [Category.assoc] using h.symm

/-- For lax left-linear adjoints, equivariance of the unit and monic left-adjoint lineators
at objects in the image of the right adjoint imply equivariance of the counit. -/
theorem isLeftLinear_counit_of_isLeftLinear_unit [F.LaxLeftLinear C] [G.LaxLeftLinear C]
    [∀ (c : C) (d : D'), Mono (μₗ F c (G.obj d))] [NatTrans.IsLeftLinear adj.unit C] :
    NatTrans.IsLeftLinear adj.counit C := by
  refine ⟨fun c d ↦ ?_⟩
  have h : μₗ F c (G.obj d) ≫ adj.linearityMate c (G.obj d) = 𝟙 _ := by
    apply (cancel_mono (μₗ F c (G.obj d))).1
    simp only [Category.assoc, linearityMate_comp_μₗ_of_isLeftLinear_unit,
      Category.comp_id, Category.id_comp]
  simp only [Functor.LaxLeftLinear.comp_μₗ, Functor.LaxLeftLinear.id_μₗ,
    Functor.comp_obj, Functor.id_obj, Category.comp_id]
  rw [Category.assoc, ← adj.linearityMate_comp_counit, ← Category.assoc, h]
  simp

/-- For `F ⊣ G` with `F` oplax left-linear, the mate of the lax lineator of `G` (for the lax
structure `adj.rightAdjointLaxLeftLinear C`) is the oplax lineator of `F`. -/
@[simp]
lemma linearityMate_rightAdjointLaxLeftLinear [F.OplaxLeftLinear C] (c : C) (d : D) :
    letI := adj.rightAdjointLaxLeftLinear C
    adj.linearityMate c d = δₗ F c d := by
  let := adj.rightAdjointLaxLeftLinear C
  -- The oplax lineators of `F` as a natural transformation. Its mate is `lineator G c`.
  let δ : TwoSquare (actionLeft D c) F F (actionLeft D' c) :=
    { app := fun d ↦ δₗ F c d
      naturality := fun _ _ f ↦ δₗ_naturality_right F c f }
  have h : mateEquiv adj adj δ = lineator G c := by
    ext e
    rw [lineator_app, rightAdjointLaxLeftLinear_μₗ]
    exact (adj.eq_homEquiv_apply _ _).mpr
      ((adj.homEquiv_counit ..).trans (mateEquiv_counit adj adj δ e))
  rw [linearityMate_eq_mateEquiv_symm_app]
  exact congrArg (fun α ↦ NatTrans.app α d) ((mateEquiv adj adj).symm_apply_eq.mpr h.symm)

variable (C) in
/-- The left adjoint of a lax left-linear functor is oplax left-linear: the lineator
`δₗ F c d : F.obj (c ⊙ₗ d) ⟶ c ⊙ₗ F.obj d` is the mate `adj.linearityMate c d`. -/
@[instance_reducible]
def leftAdjointOplaxLeftLinear [G.LaxLeftLinear C] : F.OplaxLeftLinear C where
  δₗ c d := adj.linearityMate c d
  δₗ_naturality_left f d := (adj.homEquiv_naturality_left_square_iff _ _ _ _).mp (by
    rw [homEquiv_linearityMate, homEquiv_linearityMate]
    dsimp only [Functor.id_obj, Functor.comp_obj]
    rw [← action_exchange_assoc, μₗ_naturality_left, Category.assoc])
  δₗ_naturality_right c _ _ f := by
    rw [linearityMate_eq_mateEquiv_symm_app, linearityMate_eq_mateEquiv_symm_app]
    exact ((mateEquiv adj adj).symm (lineator G c)).naturality f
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

/-- The formula for the oplax lineators of `adj.leftAdjointLeftLinear C`, whose body is not exposed:
they are the mates `adj.linearityMate c d`. -/
lemma leftAdjointLeftLinear_δₗ [G.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (adj.linearityMate c d)] (c : C) (d : D) :
    letI := adj.leftAdjointLeftLinear C
    δₗ F c d = adj.linearityMate c d :=
  adj.leftAdjointOplaxLeftLinear_δₗ c d

/-- The oplax left-linear structure of `adj.leftAdjointLeftLinear C` is
`adj.leftAdjointOplaxLeftLinear C`. -/
lemma leftAdjointLeftLinear_toOplaxLeftLinear [G.LaxLeftLinear C]
    [∀ (c : C) (d : D), IsIso (adj.linearityMate c d)] :
    (adj.leftAdjointLeftLinear C).toOplaxLeftLinear = adj.leftAdjointOplaxLeftLinear C :=
  let := adj.leftAdjointOplaxLeftLinear C
  have (c : C) (d : D) : IsIso (δₗ F c d) := inferInstanceAs (IsIso (adj.linearityMate c d))
  Functor.LeftLinear.ofOplaxLeftLinear_toOplaxLeftLinear F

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

section Equivariance

/-! Mathlib's mates bijection preserves equivariance in both directions, as soon as the unit and
the counit that the relevant pasting uses are equivariant. Only the lax left-linear structures of
the six functors are needed, so a right adjoint carrying no more than the lax structure of
`CategoryTheory.Adjunction.rightAdjointLaxLeftLinear` is allowed. -/

variable {C}
variable {D₃ : Type*} [Category* D₃] [MonoidalLeftAction C D₃]
  {D₄ : Type*} [Category* D₄] [MonoidalLeftAction C D₄]
  {F₁ : D ⥤ D'} {G₁ : D' ⥤ D} {F₂ : D₃ ⥤ D₄} {G₂ : D₄ ⥤ D₃} {V : D ⥤ D₃} {W : D' ⥤ D₄}
  [F₁.LaxLeftLinear C] [G₁.LaxLeftLinear C] [F₂.LaxLeftLinear C] [G₂.LaxLeftLinear C]
  [V.LaxLeftLinear C] [W.LaxLeftLinear C]
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂)

/-- The mate of an equivariant square is equivariant: its pasting uses the second unit and the
first counit, which are assumed equivariant. -/
instance isLeftLinear_mateEquiv [NatTrans.IsLeftLinear adj₂.unit C]
    [NatTrans.IsLeftLinear adj₁.counit C] (α : TwoSquare V F₁ F₂ W)
    [NatTrans.IsLeftLinear α C] : NatTrans.IsLeftLinear (mateEquiv adj₁ adj₂ α) C := by
  rw [mateEquiv_apply]
  infer_instance

/-- The inverse mate of an equivariant square of right adjoints is equivariant: its pasting uses
the first unit and the second counit, which are assumed equivariant. -/
instance isLeftLinear_mateEquiv_symm [NatTrans.IsLeftLinear adj₁.unit C]
    [NatTrans.IsLeftLinear adj₂.counit C] (β : TwoSquare G₁ W V G₂)
    [NatTrans.IsLeftLinear β C] :
    NatTrans.IsLeftLinear ((mateEquiv adj₁ adj₂).symm β) C := by
  rw [mateEquiv_symm_apply]
  infer_instance

end Equivariance

section ConjugateEquivariance

variable {C}
variable {L₁ L₂ : D ⥤ D'} {K₁ K₂ : D' ⥤ D}
  [L₁.LaxLeftLinear C] [L₂.LaxLeftLinear C] [K₁.LaxLeftLinear C] [K₂.LaxLeftLinear C]
  (a₁ : L₁ ⊣ K₁) (a₂ : L₂ ⊣ K₂)

/-- The conjugate of an equivariant transformation of left adjoints is equivariant. -/
instance isLeftLinear_conjugateEquiv [NatTrans.IsLeftLinear a₂.unit C]
    [NatTrans.IsLeftLinear a₁.counit C] (α : L₂ ⟶ L₁) [NatTrans.IsLeftLinear α C] :
    NatTrans.IsLeftLinear (conjugateEquiv a₁ a₂ α) C := by
  rw [conjugateEquiv_eq_mateEquiv]
  infer_instance

/-- The inverse conjugate of an equivariant transformation of right adjoints is equivariant. -/
instance isLeftLinear_conjugateEquiv_symm [NatTrans.IsLeftLinear a₁.unit C]
    [NatTrans.IsLeftLinear a₂.counit C] (β : K₁ ⟶ K₂) [NatTrans.IsLeftLinear β C] :
    NatTrans.IsLeftLinear ((conjugateEquiv a₁ a₂).symm β) C := by
  rw [conjugateEquiv_symm_eq_mateEquiv_symm]
  infer_instance

end ConjugateEquivariance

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

/-- The oplax lineator of `e.inverseLeftLinear C` is obtained by applying the inverse functor to
the lax lineator of `e.functor` preceded by the inverse counit, and then composing with the
inverse unit. -/
lemma inverseLeftLinear_δₗ (c : C) (d : D') :
    letI := e.inverseLeftLinear C
    δₗ e.inverse c d =
      e.inverse.map (c ⊴ₗ e.counitInv.app d ≫ μₗ e.functor c (e.inverse.obj d)) ≫
        e.unitInv.app (c ⊙ₗ e.inverse.obj d) := by
  let _ := e.inverseLeftLinear C
  rw [← Functor.LeftLinear.inv_μₗ e.inverse c d]
  simp only [inverseLeftLinear_μₗ, IsIso.inv_comp]
  rw [← Functor.map_inv]
  simp only [IsIso.inv_comp, MonoidalLeftAction.inv_actionHomRight,
    Functor.LeftLinear.inv_δₗ]
  rw [IsIso.inv_eq_of_hom_inv_id (e.counitIso_hom_inv_id_app d),
    IsIso.inv_eq_of_hom_inv_id (e.unitIso_hom_inv_id_app (c ⊙ₗ e.inverse.obj d))]

variable {e} in
/-- **The inverse equivalence on morphisms out of an action.** If `e.functor` carries
`f : c ⊙ₗ e.inverse.obj d ⟶ e.inverse.obj d'` to `g : c ⊙ₗ d ⟶ d'`, through its lineator and the
counit, then `e.inverse` carries `g` to `f`, through the lineator of `e.inverseLeftLinear C`. -/
lemma inverseLeftLinear_μₗ_comp_map {c : C} {d d' : D'}
    {f : c ⊙ₗ e.inverse.obj d ⟶ e.inverse.obj d'} {g : c ⊙ₗ d ⟶ d'}
    (h : μₗ e.functor c (e.inverse.obj d) ≫ e.functor.map f ≫ e.counit.app d' =
      c ⊴ₗ e.counit.app d ≫ g) :
    letI := e.inverseLeftLinear C
    μₗ e.inverse c d ≫ e.inverse.map g = f := by
  rw [inverseLeftLinear_μₗ, Category.assoc, ← Functor.map_comp, Category.assoc, ← h,
    Functor.LeftLinear.δₗ_comp_μₗ_assoc]
  simp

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

/-- The fixed-source action functor `c ↦ c ⊙ₗ m` is left-linear, with the action associators
`c ⊙ₗ (c' ⊙ₗ m) ≅ (c ⊗ c') ⊙ₗ m` as lineators. -/
@[instance_reducible] def actionRightLeftLinear (m : M) :
    (actionRight C m).LeftLinear C where
  μₗ X Y := (αₗ X Y m).inv
  δₗ X Y := (αₗ X Y m).hom
  μₗ_naturality_left f Y := by
    -- Expand the fixed-source action functor map to the action on morphisms.
    change f ⊵ₗ (Y ⊙ₗ m) ≫ (αₗ _ Y m).inv = (αₗ _ Y m).inv ≫ (f ▷ Y) ⊵ₗ m
    rw [whiskerRight_actionHomLeft]
    simp only [Iso.inv_hom_id_assoc]
  μₗ_naturality_right X _ _ f := by
    -- Expand the fixed-source action functor map to the action on morphisms.
    change X ⊴ₗ f ⊵ₗ m ≫ (αₗ X _ m).inv = (αₗ X _ m).inv ≫ (X ◁ f) ⊵ₗ m
    rw [whiskerLeft_actionHomLeft]
    simp only [Iso.inv_hom_id_assoc]
  μₗ_associativity X Y Z := by
    -- Expand the fixed-source action functor map to the action on morphisms.
    change (αₗ (X ⊗ Y) Z m).inv ≫ (α_ X Y Z).hom ⊵ₗ m =
      (αₗ X Y (Z ⊙ₗ m)).hom ≫ X ⊴ₗ (αₗ Y Z m).inv ≫ (αₗ X (Y ⊗ Z) m).inv
    rw [Iso.inv_comp_eq, ← cancel_mono (αₗ X (Y ⊗ Z) m).hom,
      ← cancel_mono (X ⊴ₗ (αₗ Y Z m).hom)]
    simp
  μₗ_unitality Y := by
    -- Expand the fixed-source action functor map to the action on morphisms.
    change (λₗ (Y ⊙ₗ m)).hom = (αₗ (𝟙_ C) Y m).inv ≫ (λ_ Y).hom ⊵ₗ m
    simp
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
  μₗ_comp_δₗ _ _ := Iso.inv_hom_id _
  δₗ_comp_μₗ _ _ := Iso.hom_inv_id _

/-- The lax lineator of the fixed-source action functor is the inverse action associator. -/
theorem actionRightLeftLinear_μₗ (m : M) (X Y : C) :
    letI := actionRightLeftLinear (C := C) m
    Functor.LaxLeftLinear.μₗ (actionRight C m) X Y = (αₗ X Y m).inv := by
  rfl

/-- The oplax lineator of the fixed-source action functor is its action associator. -/
theorem actionRightLeftLinear_δₗ (m : M) (X Y : C) :
    letI := actionRightLeftLinear (C := C) m
    Functor.OplaxLeftLinear.δₗ (actionRight C m) X Y = (αₗ X Y m).hom := by
  rfl

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Tensoring on the right with `X` is left-linear for the left action of `C` on itself, with the
associators `c ⊗ (m ⊗ X) ≅ (c ⊗ m) ⊗ X` as lineators: the case of the regular action in
`MonoidalCategory.MonoidalLeftAction.actionRightLeftLinear`, since `tensorRight X` is
`actionRight C X` for `MonoidalCategory.selfLeftAction`. -/
instance tensorRightLeftLinear (X : C) : (tensorRight X).LeftLinear C :=
  MonoidalLeftAction.actionRightLeftLinear (C := C) (M := C) X

@[simp]
theorem tensorRight_μₗ (X c m : C) : μₗ (tensorRight X) c m = (α_ c m X).inv := (rfl)

@[simp]
theorem tensorRight_δₗ (X c m : C) : δₗ (tensorRight X) c m = (α_ c m X).hom := (rfl)

/-- The right unitors `m ⊗ 𝟙_ C ≅ m` commute with the lineators of `tensorRightLeftLinear`: the
natural isomorphism `rightUnitorNatIso C : tensorRight (𝟙_ C) ≅ 𝟭 C` is left-linear. -/
instance rightUnitorNatIso_hom_isLeftLinear :
    NatTrans.IsLeftLinear (rightUnitorNatIso C).hom C where
  μₗ_comp_app c m := by
    -- For the action of `C` on itself, `⊙ₗ` is `⊗` and `⊴ₗ` is `◁` by definition.
    change (α_ c m (𝟙_ C)).inv ≫ (ρ_ (c ⊗ m)).hom = c ◁ (ρ_ m).hom ≫ 𝟙 (c ⊗ m)
    simp

/-- The associators `(m ⊗ X) ⊗ Y ≅ m ⊗ (X ⊗ Y)` commute with the lineators of
`tensorRightLeftLinear` and of its composites: the natural isomorphism
`tensorRightTensor X Y : tensorRight (X ⊗ Y) ≅ tensorRight X ⋙ tensorRight Y` is left-linear. -/
instance tensorRightTensor_hom_isLeftLinear (X Y : C) :
    NatTrans.IsLeftLinear (tensorRightTensor X Y).hom C where
  μₗ_comp_app c m := by
    -- For the action of `C` on itself, `⊙ₗ` is `⊗`, `⊴ₗ` is `◁`, and `tensorRight Y` maps `f`
    -- to `f ▷ Y`, all by definition.
    change (α_ c m (X ⊗ Y)).inv ≫ (α_ (c ⊗ m) X Y).inv =
      c ◁ (α_ m X Y).inv ≫ (α_ c (m ⊗ X) Y).inv ≫ (α_ c m X).inv ▷ Y
    exact pentagon_inv.symm

section SelfAction

/-! The lineator laws of Mathlib's `Functor.LaxLeftLinear` and `Functor.LaxRightLinear`, for the
actions of `C` on itself, restated with `⊗`, `◁` and `▷`. The general statements use the action
notation `⊙ₗ`, `⊴ₗ`, …, which agrees with these definitionally but which `simp` and `rw` do not
match against the tensor notation. -/

variable {F : C ⥤ C}

@[reassoc]
lemma selfLeftAction_μₗ_naturality_left [F.LaxLeftLinear C] {c c' : C} (f : c ⟶ c') (d : C) :
    f ▷ F.obj d ≫ μₗ F c' d = μₗ F c d ≫ F.map (f ▷ d) :=
  Functor.LaxLeftLinear.μₗ_naturality_left F f d

@[reassoc]
lemma selfLeftAction_μₗ_naturality_right [F.LaxLeftLinear C] (c : C) {d d' : C} (f : d ⟶ d') :
    c ◁ F.map f ≫ μₗ F c d' = μₗ F c d ≫ F.map (c ◁ f) :=
  Functor.LaxLeftLinear.μₗ_naturality_right F c f

@[reassoc]
lemma selfLeftAction_μₗ_associativity [F.LaxLeftLinear C] (c c' d : C) :
    μₗ F (c ⊗ c') d ≫ F.map (α_ c c' d).hom =
      (α_ c c' (F.obj d)).hom ≫ c ◁ μₗ F c' d ≫ μₗ F c (c' ⊗ d) :=
  Functor.LaxLeftLinear.μₗ_associativity F c c' d

@[reassoc]
lemma selfRightAction_μᵣ_naturality_left [F.LaxRightLinear C] {d d' : C} (f : d ⟶ d') (c : C) :
    F.map f ▷ c ≫ μᵣ F d' c = μᵣ F d c ≫ F.map (f ▷ c) :=
  Functor.LaxRightLinear.μᵣ_naturality_left F f c

@[reassoc]
lemma selfRightAction_μᵣ_naturality_right [F.LaxRightLinear C] (d : C) {c c' : C}
    (f : c ⟶ c') :
    F.obj d ◁ f ≫ μᵣ F d c' = μᵣ F d c ≫ F.map (d ◁ f) :=
  Functor.LaxRightLinear.μᵣ_naturality_right F d f

@[reassoc]
lemma selfRightAction_μᵣ_associativity [F.LaxRightLinear C] (d c c' : C) :
    μᵣ F d (c ⊗ c') ≫ F.map (α_ d c c').inv =
      (α_ (F.obj d) c c').inv ≫ μᵣ F d c ▷ c' ≫ μᵣ F (d ⊗ c) c' :=
  Functor.LaxRightLinear.μᵣ_associativity F d c c'

/-- `NatTrans.IsLeftLinear.μₗ_comp_app` for the left action of `C` on itself, restated with `⊗`
and `◁`. -/
@[reassoc]
lemma selfLeftAction_μₗ_comp_app {G : C ⥤ C} [F.LaxLeftLinear C] [G.LaxLeftLinear C]
    (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] (c d : C) :
    μₗ F c d ≫ τ.app (c ⊗ d) = c ◁ τ.app d ≫ μₗ G c d :=
  NatTrans.IsLeftLinear.μₗ_comp_app τ c d

end SelfAction

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

open Functor.LaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']

/-- Left-linearity of an equivariant transformation, acted on by `c`. -/
@[reassoc]
theorem actionHomRight_μₗ_comp_app (c c' : C) {F G : D ⥤ D'}
    [F.LaxLeftLinear C] [G.LaxLeftLinear C] (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] (x : D) :
    c ⊴ₗ μₗ F c' x ≫ c ⊴ₗ τ.app (c' ⊙ₗ x) =
      c ⊴ₗ c' ⊴ₗ τ.app x ≫ c ⊴ₗ μₗ G c' x :=
  (map_of% NatTrans.IsLeftLinear.μₗ_comp_app τ c' x) (actionLeft D' c)

/-- Naturality of a lineator in the acting object, acted on by `c`. -/
@[reassoc]
theorem actionHomRight_μₗ_naturality_left (c : C) {c' c'' : C} (F : D ⥤ D') [F.LaxLeftLinear C]
    (g : c' ⟶ c'') (x : D) :
    c ⊴ₗ μₗ F c' x ≫ c ⊴ₗ F.map (g ⊵ₗ x) =
      c ⊴ₗ g ⊵ₗ F.obj x ≫ c ⊴ₗ μₗ F c'' x :=
  (map_of% (μₗ_naturality_left F g x).symm) (actionLeft D' c)

/-- Naturality of a lineator in the acted-on object, acted on by `c`. -/
@[reassoc]
theorem actionHomRight_μₗ_naturality_right (c c' : C) (F : D ⥤ D') [F.LaxLeftLinear C] {x x' : D}
    (h : x ⟶ x') :
    c ⊴ₗ μₗ F c' x ≫ c ⊴ₗ F.map (c' ⊴ₗ h) =
      c ⊴ₗ c' ⊴ₗ F.map h ≫ c ⊴ₗ μₗ F c' x' :=
  (map_of% (μₗ_naturality_right F c' h).symm) (actionLeft D' c)

/-- Associativity of a lineator, acted on by `c`. -/
@[reassoc]
theorem actionHomRight_μₗ_associativity (c c' c'' : C) (F : D ⥤ D') [F.LaxLeftLinear C] (x : D) :
    c ⊴ₗ μₗ F (c' ⊗ c'') x ≫ c ⊴ₗ F.map (αₗ c' c'' x).hom =
      c ⊴ₗ (αₗ c' c'' (F.obj x)).hom ≫ c ⊴ₗ c' ⊴ₗ μₗ F c'' x ≫
        c ⊴ₗ μₗ F c' (c'' ⊙ₗ x) :=
  (map_of% μₗ_associativity F c' c'' x) (actionLeft D' c)

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
