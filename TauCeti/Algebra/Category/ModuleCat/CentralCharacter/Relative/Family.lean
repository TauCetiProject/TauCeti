/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BaseChangeTwist.Family
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Twist
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Relative.Basic

/-!
# Relative character fibers with their twists and base change

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, and let `A` be a
category with functors `F` to commutative `k`-algebras, `H` to monoids and `Γ` to categories. In the
main example `A` is a category of coefficient algebras, `F` is the inclusion, `Λ` is a completed
enveloping algebra of an affine Lie algebra, `H R` is a group of loops with coefficients in `R`, and
`Γ R` is a groupoid of local parameters over `R`. Suppose given:

* for each `R` in `A` and each parameter `p` in `Γ R`, a character `χ R p : Z → F R`, compatibly
  with the arrows of `A`;
* for each `R` in `A`, an action `a R` of `H R` on `F R ⊗[k] Λ` by ring automorphisms which fix
  `F R` and `Z`, whose inverses are coefficientwise continuous on `Λ`, compatibly with the arrows of
  `A`.

Then `H R` acts by twists on the category `C_R(p)` of modules over `F R ⊗[k] Λ` which are discrete
over `Λ` and on which `Z` acts through `χ R p`, and an arrow `f : R ⟶ S` induces the base change
functor `C_R(p) ⥤ C_S(f p)`, `M ↦ F S ⊗[F R] M`. This file shows that these categories, twists and
base changes form one pseudofunctor on the index category `TauCeti.PrescribedParameters Γ H`. This
is the input of `TauCeti.RelativeEquivariantLift`, whose data are the functors `C_R(p) ⥤ C_R(q)`
that remain to be attached to the arrows `p ⟶ q` of `Γ R`.

The characters at `p` and `q` need not agree when there is an arrow `p ⟶ q` of `Γ R`. Therefore the
family is defined on the arrows with trivial component in `Γ` only, although all modules form a
pseudofunctor on all of `TauCeti.RelativeParameters Γ H`, by
`TauCeti.twistedBaseChangePseudofunctor`.

## Main definitions

* `TauCeti.prescribedCharacterFamily`: the pseudofunctor `(R, p) ↦ C_R(p)`, with its inclusion
  `TauCeti.prescribedCharacterFamilyι` into all modules;
* `TauCeti.preadditiveFiberPrescribedCharacterFamily`,
  `TauCeti.linearFiberPrescribedCharacterFamily`: the linear structures of its categories;
* `TauCeti.prescribedBaseChangeCharacterFamilyIso`: its base change functors are
  `CommAlgCat.relativeDiscreteCentralCharacterBaseChange`, by `s ⊗ m ↦ s ⊗ m`;
* `TauCeti.prescribedActionCharacterFamilyIso`: the elements of `H R` act by the twists of
  `MonoidHom.relativeDiscreteCentralCharacterMonoidalLeftAction`, by `r ⊗ m ↦ r • m`.

The equivariance of the base change functors for these actions is
`TauCeti.prescribedActionBaseChangeIso`, given by `s ⊗ (r ⊗ m) ↦ f(r) s ⊗ (1 ⊗ m)`
(`TauCeti.prescribedActionBaseChangeIso_prescribedCharacterFamily_hom_app_hom_hom_tmul`).

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base,
  their base change and the loop group actions on them.
* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3 and §10: categories
  attached to local parameters, with loop group actions.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Bicategory CommAlgCat
open scoped TensorProduct ModuleCat.Algebra

universe w v u v₀ u₀ v₁ u₁ u₂

namespace TauCeti

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {A : Type u₀} [Category.{v₀} A] {Γ : A ⥤ Cat.{v₁, u₁}} {H : A ⥤ MonCat.{u₂}}
  {F : A ⥤ CommAlgCat.{u} k} (χ : ∀ R, Γ.obj R → (Subalgebra.center k Λ →ₐ[k] F.obj R))
  (a : ∀ R, H.obj R →* RingAut (F.obj R ⊗[k] Λ))
  (hR : ∀ R h r, a R h (algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r) =
    algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r)
  (ha : ∀ {R S : A} (f : R ⟶ S) (h : H.obj R) (x : F.obj R ⊗[k] Λ),
    Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) (a R h x) =
      a S ((H.map f).hom h) (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) x))
  (hc : ∀ R h, IsCoefficientwiseContinuous fun l ↦ (a R h).symm ((1 : F.obj R) ⊗ₜ[k] l))
  (hz : ∀ R h (z : Subalgebra.center k Λ), a R h ((1 : F.obj R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  (hχ : ∀ {R S : A} (f : R ⟶ S) (p : Γ.obj R),
    (F.map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p))

include hR hc hz in
/-- Base change along `F f` followed by the twist by an element of `H S` carries the fiber of a
character `χ₁` to the fiber of `F f ∘ χ₁`. -/
theorem relativeDiscreteCentralCharacterModules_twistedBaseChange {X Y : RelativeParameters Γ H}
    (φ : X ⟶ Y) {χ₁ : Subalgebra.center k Λ →ₐ[k] F.obj X.base}
    {χ₂ : Subalgebra.center k Λ →ₐ[k] F.obj Y.base} (h : (F.map φ.base).hom.comp χ₁ = χ₂)
    {M : ModuleCat.{u} (F.obj X.base ⊗[k] Λ)}
    (hM : relativeDiscreteCentralCharacterModules χ₁ M) :
    relativeDiscreteCentralCharacterModules χ₂ ((twistedBaseChange a φ).obj M) := by
  let := (a Y.base).restrictScalarsMonoidalLeftAction.{u}
  have := (a Y.base).isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{u} χ₂
    (hc Y.base) (hR Y.base) (hz Y.base)
  subst h
  -- By definition, `(twistedBaseChange a φ).obj M` is the twist of the base change of `M`.
  exact ObjectProperty.prop_actionObj _ (Discrete.mk (monoidComponent φ))
    (relativeDiscreteCentralCharacterModules_moduleCatBaseChange (F.map φ.base) hM)

-- `prescribedCharacterObjectProperty`, `prescribedCharacterFamily` and `prescribedCharacterFamilyι`
-- are exposed because the statements about their values are only type-correct once the objects of
-- the family unfold to full subcategories of modules.

/-- The character fibers `(R, p) ↦ C_R(p)`, as a property of the objects of the restriction of
`TauCeti.twistedBaseChangePseudofunctor` to the arrows with trivial component in `Γ`. -/
@[expose] def prescribedCharacterObjectProperty :
    Pseudofunctor.ObjectProperty
      ((wideSubcategoryInclusion (parameterTrivial Γ H)).toPseudofunctor.comp
        (twistedBaseChangePseudofunctor Γ a hR ha)) where
  prop X := relativeDiscreteCentralCharacterModules.{u} (χ X.as.obj.base X.as.obj.fiber.1)

@[simp]
lemma prescribedCharacterObjectProperty_prop (X : LocallyDiscrete (PrescribedParameters Γ H)) :
    (prescribedCharacterObjectProperty χ a hR ha).prop X =
      relativeDiscreteCentralCharacterModules.{u} (χ X.as.obj.base X.as.obj.fiber.1) :=
  rfl

include hc hz hχ in
/-- Base changes and twists carry the character fibers of a compatible family of characters to each
other. -/
theorem isClosedUnderMapObj_prescribedCharacterObjectProperty :
    (prescribedCharacterObjectProperty χ a hR ha).IsClosedUnderMapObj where
  map_obj {X Y M} hM φ := by
    obtain ⟨hp, -⟩ := (parameterTrivial_iff _).1 φ.as.property
    -- By definition, `φ` acts by `twistedBaseChange a φ.as.hom`.
    exact relativeDiscreteCentralCharacterModules_twistedBaseChange a hR hc hz φ.as.hom
      ((hχ _ _).trans (congrArg (χ _) hp)) hM

/-- **The family of relative character fibers.** The pseudofunctor `(R, p) ↦ C_R(p)` on the category
`PrescribedParameters Γ H`, given by a compatible family of characters `χ R p` and compatible
actions of the monoids `H R` on `F R ⊗[k] Λ`. An arrow acts by base change along its component in
`A`, followed by the twist by its component in the monoid, and the comparisons are those of
`TauCeti.twistedBaseChangePseudofunctor`. -/
@[expose] noncomputable def prescribedCharacterFamily :
    LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{u, max (u + 1) v} :=
  haveI := isClosedUnderMapObj_prescribedCharacterObjectProperty χ a hR ha hc hz hχ
  (prescribedCharacterObjectProperty χ a hR ha).fullsubcategory

/-- The categories prescribed by the family are preadditive, as full subcategories of modules. -/
instance preadditiveFiberPrescribedCharacterFamily (R : A) (p : Γ.obj R) :
    Preadditive (EquivariantGroupoidLift.fiber
      (prescribedAction (prescribedCharacterFamily χ a hR ha hc hz hχ) R) p) :=
  inferInstanceAs
    (Preadditive (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory)

/-- The categories prescribed by the family over `R` are linear over every commutative ring `S` for
which `F R ⊗[k] Λ` is an `S`-algebra, in particular over `F R` and over `k`. -/
instance linearFiberPrescribedCharacterFamily (R : A) (p : Γ.obj R) (S : Type*) [CommRing S]
    [Algebra S (F.obj R ⊗[k] Λ)] :
    CategoryTheory.Linear S (EquivariantGroupoidLift.fiber
      (prescribedAction (prescribedCharacterFamily χ a hR ha hc hz hχ) R) p) :=
  inferInstanceAs
    (CategoryTheory.Linear S (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory)

/-- The inclusion of the character fibers into all modules, as a strong transformation of
pseudofunctors with identity naturality isomorphisms. -/
@[expose] noncomputable def prescribedCharacterFamilyι :
    Pseudofunctor.StrongTrans (prescribedCharacterFamily χ a hR ha hc hz hχ)
      ((wideSubcategoryInclusion (parameterTrivial Γ H)).toPseudofunctor.comp
        (twistedBaseChangePseudofunctor Γ a hR ha)) :=
  haveI := isClosedUnderMapObj_prescribedCharacterObjectProperty χ a hR ha hc hz hχ
  (prescribedCharacterObjectProperty χ a hR ha).ι

@[simp]
lemma prescribedCharacterFamily_obj (X : LocallyDiscrete (PrescribedParameters Γ H)) :
    (prescribedCharacterFamily χ a hR ha hc hz hχ).obj X = Cat.of
      (relativeDiscreteCentralCharacterModules.{u}
        (χ X.as.obj.base X.as.obj.fiber.1)).FullSubcategory :=
  rfl

@[simp]
lemma prescribedCharacterFamilyι_app_toFunctor (X : LocallyDiscrete (PrescribedParameters Γ H)) :
    ((prescribedCharacterFamilyι χ a hR ha hc hz hχ).app X).toFunctor =
      (relativeDiscreteCentralCharacterModules.{u} (χ X.as.obj.base X.as.obj.fiber.1)).ι :=
  rfl

section Values

variable {X Y Z : LocallyDiscrete (PrescribedParameters Γ H)}
  {M N : (relativeDiscreteCentralCharacterModules.{u}
    (χ X.as.obj.base X.as.obj.fiber.1)).FullSubcategory}

-- By definition, the functors and comparisons of `Pseudofunctor.ObjectProperty.fullsubcategory` are
-- the restrictions of those of the ambient pseudofunctor.

@[simp]
lemma prescribedCharacterFamily_map_obj_obj (φ : X ⟶ Y) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).map φ).toFunctor.obj M).obj =
      (twistedBaseChange a φ.as.hom).obj M.obj :=
  rfl

@[simp]
lemma prescribedCharacterFamily_map_map_hom (φ : X ⟶ Y) (g : M ⟶ N) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).map φ).toFunctor.map g).hom =
      (twistedBaseChange a φ.as.hom).map g.hom :=
  rfl

variable (M)

/-- The unit isomorphisms of the family are those of all modules, `r ⊗ m ↦ r • m`. -/
@[simp]
lemma prescribedCharacterFamily_mapId_hom_toNatTrans_app_hom :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapId X).hom.toNatTrans.app M).hom =
      (twistedBaseChangeId a (𝟙 X.as.obj) rfl).hom.app M.obj :=
  rfl

/-- The inverse unit isomorphisms of the family are those of all modules, `m ↦ 1 ⊗ m`. -/
@[simp]
lemma prescribedCharacterFamily_mapId_inv_toNatTrans_app_hom :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapId X).inv.toNatTrans.app M).hom =
      (twistedBaseChangeId a (𝟙 X.as.obj) rfl).inv.app M.obj :=
  rfl

/-- The composition isomorphisms of the family are those of all modules, `t ⊗ m ↦ t ⊗ (1 ⊗ m)`. -/
@[simp]
lemma prescribedCharacterFamily_mapComp_hom_toNatTrans_app_hom (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapComp φ ψ).hom.toNatTrans.app M).hom =
      (twistedBaseChangeComp a hR ha φ.as.hom ψ.as.hom (φ ≫ ψ).as.hom rfl).hom.app M.obj :=
  rfl

/-- The inverse composition isomorphisms of the family are those of all modules,
`t ⊗ (s ⊗ m) ↦ s t ⊗ m`. -/
@[simp]
lemma prescribedCharacterFamily_mapComp_inv_toNatTrans_app_hom (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapComp φ ψ).inv.toNatTrans.app M).hom =
      (twistedBaseChangeComp a hR ha φ.as.hom ψ.as.hom (φ ≫ ψ).as.hom rfl).inv.app M.obj :=
  rfl

/-- The unit isomorphisms of the family at an arrow which equals an identity. -/
@[simp]
lemma prescribedCharacterFamily_mapId'_hom_toNatTrans_app_hom (φ : X ⟶ X) (h : φ = 𝟙 X) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapId' φ h).hom.toNatTrans.app M).hom =
      (twistedBaseChangeId a φ.as.hom (congrArg (fun f ↦ f.as.hom) h)).hom.app M.obj := by
  subst h
  rw [Pseudofunctor.mapId'_eq_mapId]
  -- The arrow `(𝟙 X).as` is `𝟙 X.as`, by definition.
  exact prescribedCharacterFamily_mapId_hom_toNatTrans_app_hom ..

@[simp]
lemma prescribedCharacterFamily_mapId'_inv_toNatTrans_app_hom (φ : X ⟶ X) (h : φ = 𝟙 X) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapId' φ h).inv.toNatTrans.app M).hom =
      (twistedBaseChangeId a φ.as.hom (congrArg (fun f ↦ f.as.hom) h)).inv.app M.obj := by
  subst h
  rw [Pseudofunctor.mapId'_eq_mapId]
  -- The arrow `(𝟙 X).as` is `𝟙 X.as`, by definition.
  exact prescribedCharacterFamily_mapId_inv_toNatTrans_app_hom ..

/-- The composition isomorphisms of the family at a factorization `φ ≫ ψ = ω`. -/
@[simp]
lemma prescribedCharacterFamily_mapComp'_hom_toNatTrans_app_hom (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (ω : X ⟶ Z) (h : φ ≫ ψ = ω) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapComp' φ ψ ω h).hom.toNatTrans.app M).hom =
      (twistedBaseChangeComp a hR ha φ.as.hom ψ.as.hom ω.as.hom
        (congrArg (fun f ↦ f.as.hom) h)).hom.app M.obj := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, prescribedCharacterFamily_mapComp_hom_toNatTrans_app_hom]

@[simp]
lemma prescribedCharacterFamily_mapComp'_inv_toNatTrans_app_hom (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (ω : X ⟶ Z) (h : φ ≫ ψ = ω) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapComp' φ ψ ω h).inv.toNatTrans.app M).hom =
      (twistedBaseChangeComp a hR ha φ.as.hom ψ.as.hom ω.as.hom
        (congrArg (fun f ↦ f.as.hom) h)).inv.app M.obj := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, prescribedCharacterFamily_mapComp_inv_toNatTrans_app_hom]

/-- At an arrow which equals an identity, the unit isomorphism of the family sends `r ⊗ m` to
`r • m`.

Not a simp lemma: `simp` first rewrites the left-hand side, by
`TauCeti.prescribedCharacterFamily_mapId'_hom_toNatTrans_app_hom`. -/
lemma prescribedCharacterFamily_mapId'_hom_toNatTrans_app_hom_hom_tmul (φ : X ⟶ X) (h : φ = 𝟙 X)
    (r : F.obj X.as.obj.base) (m : M.obj) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapId' φ h).hom.toNatTrans.app M).hom.hom
        (twistedBaseChangeTmul a φ.as.hom r m) = r • m :=
  -- The objects are values of functors only up to unfolding, so the formulas are applied as terms.
  (congrArg (fun f : (_ : ModuleCat.{u} (F.obj X.as.obj.base ⊗[k] Λ)) ⟶ _ ↦ f.hom _)
    (prescribedCharacterFamily_mapId'_hom_toNatTrans_app_hom χ a hR ha hc hz hχ M φ h)).trans
      (twistedBaseChangeId_hom_app_hom_tmul a φ.as.hom _ M.obj r m)

/-- At a factorization `φ ≫ ψ = ω`, the composition isomorphism of the family sends `t ⊗ m` to
`t ⊗ (1 ⊗ m)`.

Not a simp lemma: `simp` first rewrites the left-hand side, by
`TauCeti.prescribedCharacterFamily_mapComp'_hom_toNatTrans_app_hom`. -/
lemma prescribedCharacterFamily_mapComp'_hom_toNatTrans_app_hom_hom_tmul (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (ω : X ⟶ Z) (h : φ ≫ ψ = ω) (t : F.obj Z.as.obj.base) (m : M.obj) :
    (((prescribedCharacterFamily χ a hR ha hc hz hχ).mapComp' φ ψ ω h).hom.toNatTrans.app M).hom.hom
        (twistedBaseChangeTmul a ω.as.hom t m) =
      twistedBaseChangeTmul a ψ.as.hom t (twistedBaseChangeTmul a φ.as.hom 1 m) :=
  -- As above.
  (congrArg (fun f : (_ : ModuleCat.{u} (F.obj Z.as.obj.base ⊗[k] Λ)) ⟶ _ ↦ f.hom _)
    (prescribedCharacterFamily_mapComp'_hom_toNatTrans_app_hom χ a hR ha hc hz hχ M φ ψ ω h)).trans
      (twistedBaseChangeComp_hom_app_hom_tmul a hR ha φ.as.hom ψ.as.hom ω.as.hom _ M.obj t m)

/-- The naturality isomorphisms of the inclusion of the character fibers are identities. -/
@[simp]
lemma prescribedCharacterFamilyι_naturality_hom_toNatTrans_app (φ : X ⟶ Y) :
    ((prescribedCharacterFamilyι χ a hR ha hc hz hχ).naturality φ).hom.toNatTrans.app M = 𝟙 _ :=
  rfl

/-- The inverse naturality isomorphisms of the inclusion of the character fibers are identities. -/
@[simp]
lemma prescribedCharacterFamilyι_naturality_inv_toNatTrans_app (φ : X ⟶ Y) :
    ((prescribedCharacterFamilyι χ a hR ha hc hz hχ).naturality φ).inv.toNatTrans.app M = 𝟙 _ :=
  rfl

end Values

/-! ### Comparison with base change and with the twisting actions -/

section BaseChange

variable {R S : A} (f : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S} (h : (Γ.map f).toFunctor.obj p = q)

/-- **Base change in the family.** The functor `C_R(p) ⥤ C_S(q)` prescribed by the family for
`f : R ⟶ S` and `f p = q` is isomorphic to base change between the character fibers, by
`s ⊗ m ↦ s ⊗ m`. -/
noncomputable def prescribedBaseChangeCharacterFamilyIso :
    prescribedBaseChange (prescribedCharacterFamily χ a hR ha hc hz hχ) f h ≅
      relativeDiscreteCentralCharacterBaseChange (F.map f)
        ((hχ f p).trans (congrArg (χ S) h)) :=
  -- By definition, the functors of the family restrict those of all modules, and the image of
  -- `preimageIso e` under the inclusion of the fiber is `e`. The formulas on elements use this too.
  ((relativeDiscreteCentralCharacterModules (χ S q)).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules (χ R p)).ι
      (twistedBaseChangeIsoBaseChange a (prescribedTransport f h).hom f
        (congrArg Grothendieck.Hom.base (prescribedTransport_hom f h))
        ((congrArg monoidComponent (prescribedTransport_hom f h)).trans
          (monoidComponent_toTransportOfEq ..))))

variable (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) (s : F.obj S)
  (m : M.obj)

@[simp]
lemma prescribedBaseChangeCharacterFamilyIso_hom_app_hom_hom_tmul :
    ((prescribedBaseChangeCharacterFamilyIso χ a hR ha hc hz hχ f h).hom.app M).hom.hom
        (twistedBaseChangeTmul a (prescribedTransport f h).hom s m) =
      moduleCatBaseChangeTmul Λ (F.map f) s m :=
  twistedBaseChangeIsoBaseChange_hom_app_hom_tmul a (prescribedTransport f h).hom f _ _ M.obj s m

@[simp]
lemma prescribedBaseChangeCharacterFamilyIso_inv_app_hom_hom_tmul :
    ((prescribedBaseChangeCharacterFamilyIso χ a hR ha hc hz hχ f h).inv.app M).hom.hom
        (moduleCatBaseChangeTmul Λ (F.map f) s m) =
      twistedBaseChangeTmul a (prescribedTransport f h).hom s m :=
  twistedBaseChangeIsoBaseChange_inv_app_hom_tmul a (prescribedTransport f h).hom f _ _ M.obj s m

end BaseChange

section Action

variable (R : A) (p : Γ.obj R) (g : H.obj R)

/-- **The action in the family.** The functor `C_R(p) ⥤ C_R(p)` prescribed by the family for
`g : H R` is isomorphic to the twist by `g`, by `r ⊗ m ↦ r • m`. The isomorphism is given in the
direction from the twist, `m ↦ 1 ⊗ m`. -/
noncomputable def prescribedActionCharacterFamilyIso :
    letI := (a R).relativeDiscreteCentralCharacterMonoidalLeftAction.{u} (χ R p) (hc R) (hR R)
      (hz R)
    actionLeft (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory
        (Discrete.mk g) ≅
      ((prescribedAction (prescribedCharacterFamily χ a hR ha hc hz hχ) R p).map
        (X := ⟨SingleObj.star _⟩) (Y := ⟨SingleObj.star _⟩) ⟨g⟩).toFunctor :=
  -- As above, `preimageIso` lifts the comparison for all modules, by definition.
  ((relativeDiscreteCentralCharacterModules (χ R p)).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules (χ R p)).ι
      (twistedBaseChangeIsoTwist a (X := ((monoidInclusion R p).obj (SingleObj.star _)).obj)
        ((monoidInclusion (H := H) R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g).hom
        -- The component in `A` of the arrow given by `g` is `𝟙 R` by definition.
        rfl g (monoidComponent_monoidInclusion_map_hom R p _)).symm)

variable (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory) (r : F.obj R)
  (m : M.obj)

/-- The comparison sends `m` to `1 ⊗ m`. -/
@[simp]
lemma prescribedActionCharacterFamilyIso_hom_app_hom_hom_twistElem :
    ((prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g).hom.app M).hom.hom
        ((a R).twistElem ⟨g⟩ m) =
      twistedBaseChangeTmul a ((monoidInclusion (H := H) R p).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g).hom 1 m :=
  twistedBaseChangeIsoTwist_inv_app_hom_twistElem a
    (X := ((monoidInclusion R p).obj (SingleObj.star _)).obj)
    ((monoidInclusion (H := H) R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g).hom
    rfl g (monoidComponent_monoidInclusion_map_hom R p _) M.obj m

/-- The inverse of the comparison sends `r ⊗ m` to `r • m`.

Not a simp lemma: `simp` first rewrites the arrow of the index category in the tensor `r ⊗ m`, by
`TauCeti.monoidInclusion_map_hom`. -/
lemma prescribedActionCharacterFamilyIso_inv_app_hom_hom_tmul :
    ((prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ R p g).inv.app M).hom.hom
        (twistedBaseChangeTmul a ((monoidInclusion (H := H) R p).map
          (X := SingleObj.star _) (Y := SingleObj.star _) g).hom r m) =
      (a R).twistElem ⟨g⟩ (r • m) :=
  twistedBaseChangeIsoTwist_hom_app_hom_tmul a
    (X := ((monoidInclusion R p).obj (SingleObj.star _)).obj)
    ((monoidInclusion (H := H) R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g).hom
    rfl g (monoidComponent_monoidInclusion_map_hom R p _) M.obj r m

end Action

section Equivariance

variable {R S : A} (f : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S} (h : (Γ.map f).toFunctor.obj p = q)
  (g : H.obj R) (M : (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory)

/-- **Equivariance of base change in the family.** The isomorphism
`TauCeti.prescribedActionBaseChangeIso` from the twist by `g` followed by base change along `f` to
base change followed by the twist by `f g` is a composite of two composition isomorphisms of all
modules.

Not a simp lemma: `simp` first rewrites the left-hand side, by
`TauCeti.prescribedActionBaseChangeIso_hom_app`. -/
lemma prescribedActionBaseChangeIso_prescribedCharacterFamily_hom_app_hom :
    ((prescribedActionBaseChangeIso (prescribedCharacterFamily χ a hR ha hc hz hχ) f h
        g).hom.app M).hom =
      (twistedBaseChangeComp a hR ha ((monoidInclusion R p).map (X := SingleObj.star _)
          (Y := SingleObj.star _) g).hom (prescribedTransport f h).hom _ rfl).inv.app M.obj ≫
        (twistedBaseChangeComp a hR ha (prescribedTransport f h).hom ((monoidInclusion S q).map
          (X := SingleObj.star _) (Y := SingleObj.star _) ((H.map f).hom g)).hom _
          (congrArg (·.hom) (monoidInclusion_map_comp_prescribedTransport f h g).symm)).hom.app
            M.obj :=
  -- Composition in the fiber is that of the underlying morphisms of modules, by definition.
  (congrArg InducedCategory.Hom.hom (prescribedActionBaseChangeIso_hom_app
    (prescribedCharacterFamily χ a hR ha hc hz hχ) f h g M)).trans (congrArg₂ (· ≫ ·)
      (prescribedCharacterFamily_mapComp_inv_toNatTrans_app_hom ..)
      (prescribedCharacterFamily_mapComp'_hom_toNatTrans_app_hom ..))

/-- The inverse of the equivariance of base change in the family, as a composite of two composition
isomorphisms of all modules.

Not a simp lemma, for the same reason as
`TauCeti.prescribedActionBaseChangeIso_prescribedCharacterFamily_hom_app_hom`. -/
lemma prescribedActionBaseChangeIso_prescribedCharacterFamily_inv_app_hom :
    ((prescribedActionBaseChangeIso (prescribedCharacterFamily χ a hR ha hc hz hχ) f h
        g).inv.app M).hom =
      (twistedBaseChangeComp a hR ha (prescribedTransport f h).hom ((monoidInclusion S q).map
          (X := SingleObj.star _) (Y := SingleObj.star _) ((H.map f).hom g)).hom _
          (congrArg (·.hom) (monoidInclusion_map_comp_prescribedTransport f h g).symm)).inv.app
            M.obj ≫
        (twistedBaseChangeComp a hR ha ((monoidInclusion R p).map (X := SingleObj.star _)
          (Y := SingleObj.star _) g).hom (prescribedTransport f h).hom _ rfl).hom.app M.obj :=
  -- As above.
  (congrArg InducedCategory.Hom.hom (prescribedActionBaseChangeIso_inv_app
    (prescribedCharacterFamily χ a hR ha hc hz hχ) f h g M)).trans (congrArg₂ (· ≫ ·)
      (prescribedCharacterFamily_mapComp'_inv_toNatTrans_app_hom ..)
      (prescribedCharacterFamily_mapComp_hom_toNatTrans_app_hom ..))

variable (s : F.obj S) (m : M.obj)

/-- The equivariance of base change in the family sends `s ⊗ (r ⊗ m)` to `f(r) s ⊗ (1 ⊗ m)`.

Not a simp lemma, for the same reason as
`TauCeti.prescribedActionBaseChangeIso_prescribedCharacterFamily_hom_app_hom`. -/
lemma prescribedActionBaseChangeIso_prescribedCharacterFamily_hom_app_hom_hom_tmul (r : F.obj R) :
    ((prescribedActionBaseChangeIso (prescribedCharacterFamily χ a hR ha hc hz hχ) f h
        g).hom.app M).hom.hom
      (twistedBaseChangeTmul a (prescribedTransport f h).hom s (twistedBaseChangeTmul a
        ((monoidInclusion R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g).hom r m)) =
      twistedBaseChangeTmul a ((monoidInclusion S q).map (X := SingleObj.star _)
        (Y := SingleObj.star _) ((H.map f).hom g)).hom ((F.map f).hom r * s)
          (twistedBaseChangeTmul a (prescribedTransport f h).hom 1 m) := by
  have hb : (F.map (prescribedTransport (H := H) f h).hom.base).hom r = (F.map f).hom r :=
    congrArg (fun φ ↦ (F.map (Grothendieck.Hom.base φ)).hom r) (prescribedTransport_hom f h)
  -- The objects are values of functors only up to unfolding, so the formulas on tensors are applied
  -- as terms.
  exact (congrArg (fun φ : (_ : ModuleCat.{u} (F.obj S ⊗[k] Λ)) ⟶ _ ↦ φ.hom _)
    (prescribedActionBaseChangeIso_prescribedCharacterFamily_hom_app_hom
      χ a hR ha hc hz hχ f h g M)).trans <|
    (twistedBaseChangeComp_inv_app_comp_hom_app_hom_tmul a hR ha
      ((monoidInclusion R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g).hom
      (prescribedTransport f h).hom _ rfl (prescribedTransport f h).hom
      ((monoidInclusion S q).map (X := SingleObj.star _) (Y := SingleObj.star _)
        ((H.map f).hom g)).hom _ M.obj s r m).trans
      (congrArg (fun x : F.obj S ↦ twistedBaseChangeTmul a ((monoidInclusion S q).map
        (X := SingleObj.star _) (Y := SingleObj.star _) ((H.map f).hom g)).hom (x * s)
          (twistedBaseChangeTmul a (prescribedTransport f h).hom 1 m)) hb)

/-- The inverse of the equivariance of base change in the family sends `s ⊗ (t ⊗ m)` to
`t s ⊗ (1 ⊗ m)`.

Not a simp lemma, for the same reason as
`TauCeti.prescribedActionBaseChangeIso_prescribedCharacterFamily_hom_app_hom`. -/
lemma prescribedActionBaseChangeIso_prescribedCharacterFamily_inv_app_hom_hom_tmul (t : F.obj S) :
    ((prescribedActionBaseChangeIso (prescribedCharacterFamily χ a hR ha hc hz hχ) f h
        g).inv.app M).hom.hom
      (twistedBaseChangeTmul a ((monoidInclusion S q).map (X := SingleObj.star _)
        (Y := SingleObj.star _) ((H.map f).hom g)).hom s
          (twistedBaseChangeTmul a (prescribedTransport f h).hom t m)) =
      twistedBaseChangeTmul a (prescribedTransport f h).hom (t * s) (twistedBaseChangeTmul a
        ((monoidInclusion R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g).hom 1 m) := by
  -- The component in `A` of the arrow given by `f g` is `𝟙 S`, by definition.
  have hb : (F.map ((monoidInclusion (H := H) S q).map (X := SingleObj.star _)
      (Y := SingleObj.star _) ((H.map f).hom g)).hom.base).hom t = t :=
    congrArg (fun φ ↦ φ.hom t) (F.map_id S)
  -- As above, the formulas are applied as terms.
  exact (congrArg (fun φ : (_ : ModuleCat.{u} (F.obj S ⊗[k] Λ)) ⟶ _ ↦ φ.hom _)
    (prescribedActionBaseChangeIso_prescribedCharacterFamily_inv_app_hom
      χ a hR ha hc hz hχ f h g M)).trans <|
    (twistedBaseChangeComp_inv_app_comp_hom_app_hom_tmul a hR ha (prescribedTransport f h).hom
      ((monoidInclusion S q).map (X := SingleObj.star _) (Y := SingleObj.star _)
        ((H.map f).hom g)).hom _ _
      ((monoidInclusion R p).map (X := SingleObj.star _) (Y := SingleObj.star _) g).hom
      (prescribedTransport f h).hom rfl M.obj s t m).trans
      (congrArg (fun x : F.obj S ↦ twistedBaseChangeTmul a (prescribedTransport f h).hom (x * s)
        (twistedBaseChangeTmul a ((monoidInclusion R p).map (X := SingleObj.star _)
          (Y := SingleObj.star _) g).hom 1 m)) hb)

end Equivariance

end TauCeti
