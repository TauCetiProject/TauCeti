/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.CategoryTheory.GrothendieckGroup.Split

/-!
# Scalar change on finitely generated projective modules

Let `f : R →+* S` be a ring homomorphism of possibly noncommutative rings. This file records how
the two scalar-change functors act on the object property `TauCeti.finiteProjectiveModules`
whose split Grothendieck group is the projective `K₀`.

* Extension of scalars `P ↦ S ⊗_R P` (`TauCeti.BalancedExtension.functor f`) sends finitely
  generated projective `R`-modules to finitely generated projective `S`-modules, for every `f`.
  This is what lets it induce a homomorphism `K₀(R) → K₀(S)`. When `f` is surjective, for
  instance the reduction `R → R/I` modulo a two-sided ideal, the functor is moreover full: maps
  between extended modules lift, because a finitely generated projective module is projective and
  `N → S ⊗_R N`, `n ↦ 1 ⊗ n`, is onto. Fullness of reduction modulo `I` is the property of this
  base change used for the relative group `K₀(R, I)`.
* Restriction of scalars (`ModuleCat.restrictScalars f`) sends finitely generated projective
  `S`-modules to finitely generated projective `R`-modules exactly when `S` itself is a finitely
  generated projective `R`-module through `f`. Necessity is seen on the regular module `S`; for
  instance along `ℤ → ℚ` the finitely generated projective `ℚ`-module `ℚ` restricts to a
  `ℤ`-module that is not finitely generated. When it holds, restriction is an additive functor
  between the two categories, which induces the transfer `K₀(S) → K₀(R)`.

The module-level statements are the `Module.Finite` and `Module.Projective` instances on
`TauCeti.BalancedExtension f P`, and `RingHom.finite_restrictScalars_iff_of_finite` together with
`RingHom.projective_restrictScalars_of_projective`.

## Main definitions

* `RingHom.finiteProjectiveModulesExtendScalars`: extension of scalars as an additive functor
  between the categories of finitely generated projective modules.
* `RingHom.finiteProjectiveModulesExtendScalarsCompιIso`: followed by the inclusion into all
  modules, it is extension of scalars `TauCeti.BalancedExtension.functor` on all modules.
* `RingHom.finiteProjectiveModulesExtendScalarsObjEquiv`: over commutative rings, the base change
  `S ⊗_R P` is the extended module.
* `RingHom.finiteProjectiveModulesExtendScalarsCompIso`: for a commuting square
  `g₁ ∘ f₁ = g₂ ∘ f₂` of ring homomorphisms, the natural isomorphism between extending along `f₁`
  then `g₁` and along `f₂` then `g₂`, through extension along the common composite.
* `RingHom.finiteProjectiveModulesExtendScalarsIdIso`: extension along a ring endomorphism equal to
  the identity is naturally isomorphic to the identity functor, through `A ⊗_A P ≃ P`.
* `RingHom.finiteProjectiveModulesExtendScalarsOfCompIso`: extension along a composite `g ∘ f` is
  naturally isomorphic to extension along `f` and then along `g`, through
  `C ⊗_A P ≃ C ⊗_B (B ⊗_A P)`.
* `RingHom.finiteProjectiveModulesRestrictScalars`: when `S` is a finitely generated projective
  `R`-module through `f`, restriction of scalars as an additive functor between the categories of
  finitely generated projective modules.
* `RingHom.finiteProjectiveModulesRestrictScalarsCompιIso`: followed by the inclusion into all
  modules, it is restriction of scalars `ModuleCat.restrictScalars f` on all modules.
* `RingHom.finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv`: for an `R`-algebra `S`, the
  restriction of an `S`-module `M` along `algebraMap R S` is `M` with its own `R`-module structure.

## Main results

* `TauCeti.SplitK0.of_extendScalars_obj`: the split `K₀` class of an extended module agrees
  with the class of any module linearly isomorphic to its balanced extension; in particular
  `TauCeti.SplitK0.of_extendScalars_obj_finiteProjectiveModulesRegular`: `[S ⊗_R R] = [S]`.
* `TauCeti.SplitK0.map_extendScalars_algebraMap_of`: for an algebra `S` over a commutative ring
  `R`, extension of scalars to `S` sends `[M]` to `[S ⊗[R] M]`;
  `TauCeti.SplitK0.map_extendScalars_of` is the same formula along a homomorphism of commutative
  rings.
* `TauCeti.BalancedExtension.finiteProjectiveModules_le_inverseImage_functor`: extension of
  scalars preserves finitely generated projective modules.
* `RingHom.finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_apply`: on every element, the
  component of the square isomorphism is `D ⊗_B (B ⊗_A P) ≃ D ⊗_A P ≃ D ⊗_C (C ⊗_A P)`.
* `RingHom.full_finiteProjectiveModulesExtendScalars`: extension of scalars along a surjective
  ring homomorphism is full on finitely generated projective modules, and in particular reduction
  modulo a two-sided ideal is full on finitely generated projective right modules (an instance);
  `RingHom.not_full_finiteProjectiveModulesExtendScalars_int_rat`: along `ℤ → ℚ` it is not.
* `RingHom.finiteProjectiveModules_le_inverseImage_restrictScalars_iff`: restriction of scalars
  along `f` preserves finitely generated projective modules if and only if `S` is a finitely
  generated projective `R`-module through `f`.

## References

* C. A. Weibel, *The K-book*, Chapter II, §2.8 and Example 2.8.1, pp. 12–13, and, for the
  relative group `K₀(R, I)` of the base change `R → R/I`, Definition 2.10 and Exercise 2.17.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)

namespace TauCeti.BalancedExtension

/-- **Extension of scalars preserves finitely generated projective modules.** Along any ring
homomorphism `f : R →+* S`, the extension of scalars `S ⊗_R P` of a finitely generated projective
`R`-module `P` is a finitely generated projective `S`-module. -/
theorem finiteProjectiveModules_le_inverseImage_functor :
    finiteProjectiveModules R ≤ (finiteProjectiveModules S).inverseImage (functor f) := by
  intro P hP
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hP
  exact finiteProjectiveModules_iff.mpr
    ⟨inferInstanceAs (Module.Finite S (BalancedExtension f P)),
      inferInstanceAs (Module.Projective S (BalancedExtension f P))⟩

end TauCeti.BalancedExtension

namespace RingHom

open TauCeti

/-- **Extension of scalars on finitely generated projective modules.** A ring homomorphism
`f : R →+* S` induces a functor from the finitely generated projective `R`-modules to the
finitely generated projective `S`-modules, sending `P` to `S ⊗_R P`. -/
-- Exposed, like `TauCeti.BalancedExtension.functor`, so that elements of the extended modules can
-- be written as tensors in `S ⊗_R P`.
@[expose]
noncomputable def finiteProjectiveModulesExtendScalars :
    (finiteProjectiveModules R).FullSubcategory ⥤ (finiteProjectiveModules S).FullSubcategory :=
  (finiteProjectiveModules S).lift
    ((finiteProjectiveModules R).ι ⋙ BalancedExtension.functor.{u, u, u} f)
    fun P ↦ BalancedExtension.finiteProjectiveModules_le_inverseImage_functor f P.obj P.property

instance : f.finiteProjectiveModulesExtendScalars.Additive := by
  -- Instance search does not find Mathlib's additivity instance for `ObjectProperty.lift` here,
  -- so additivity is read off the composite with the faithful inclusion, which is the additive
  -- functor `ι ⋙ BalancedExtension.functor f`.
  have : (f.finiteProjectiveModulesExtendScalars ⋙ (finiteProjectiveModules S).ι).Additive :=
    inferInstanceAs ((finiteProjectiveModules R).ι ⋙ BalancedExtension.functor.{u, u, u} f).Additive
  exact Functor.additive_of_comp_faithful _ (finiteProjectiveModules S).ι

@[simp]
theorem finiteProjectiveModulesExtendScalars_obj_obj
    (P : (finiteProjectiveModules R).FullSubcategory) :
    (f.finiteProjectiveModulesExtendScalars.obj P).obj =
      ModuleCat.of S (BalancedExtension f P.obj) :=
  (rfl)

@[simp]
theorem finiteProjectiveModulesExtendScalars_map_hom
    {P Q : (finiteProjectiveModules R).FullSubcategory} (g : P ⟶ Q) :
    (f.finiteProjectiveModulesExtendScalars.map g).hom =
      eqToHom (f.finiteProjectiveModulesExtendScalars_obj_obj P) ≫
        ModuleCat.ofHom (BalancedExtension.map f g.hom.hom) ≫
          eqToHom (f.finiteProjectiveModulesExtendScalars_obj_obj Q).symm :=
  (rfl)

/-- The extension of a map `g` is `TauCeti.BalancedExtension.map f g` on underlying linear maps.
Not `@[simp]`: `simp` first rewrites `(f.finiteProjectiveModulesExtendScalars.map g).hom` by
`RingHom.finiteProjectiveModulesExtendScalars_map_hom`. -/
theorem finiteProjectiveModulesExtendScalars_map_hom_hom
    {P Q : (finiteProjectiveModules R).FullSubcategory} (g : P ⟶ Q) :
    (f.finiteProjectiveModulesExtendScalars.map g).hom.hom = BalancedExtension.map f g.hom.hom :=
  (rfl)

/-- Extension of scalars on finitely generated projective modules, followed by the inclusion into
all modules, is the inclusion followed by extension of scalars
`TauCeti.BalancedExtension.functor f` on all modules. Its components are the identifications
`RingHom.finiteProjectiveModulesExtendScalars_obj_obj`. -/
noncomputable def finiteProjectiveModulesExtendScalarsCompιIso :
    f.finiteProjectiveModulesExtendScalars ⋙ (finiteProjectiveModules S).ι ≅
      (finiteProjectiveModules R).ι ⋙ BalancedExtension.functor.{u, u, u} f :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem finiteProjectiveModulesExtendScalarsCompιIso_hom_app
    (P : (finiteProjectiveModules R).FullSubcategory) :
    f.finiteProjectiveModulesExtendScalarsCompιIso.hom.app P =
      eqToHom ((f.finiteProjectiveModulesExtendScalars_obj_obj P).trans
        (BalancedExtension.functor_obj f P.obj).symm) :=
  (rfl)

@[simp]
theorem finiteProjectiveModulesExtendScalarsCompιIso_inv_app
    (P : (finiteProjectiveModules R).FullSubcategory) :
    f.finiteProjectiveModulesExtendScalarsCompιIso.inv.app P =
      eqToHom ((f.finiteProjectiveModulesExtendScalars_obj_obj P).trans
        (BalancedExtension.functor_obj f P.obj).symm).symm :=
  (rfl)

/-- Extending along `f` and then along `g` on finitely generated projective modules has the same
underlying module as extending along `f` and then along `g` on all modules. -/
theorem finiteProjectiveModulesExtendScalars_comp_obj_obj {T : Type u} [Ring T] (g : S →+* T)
    (P : (finiteProjectiveModules R).FullSubcategory) :
    ((f.finiteProjectiveModulesExtendScalars ⋙ g.finiteProjectiveModulesExtendScalars).obj P).obj =
      (BalancedExtension.functor.{u, u, u} f ⋙ BalancedExtension.functor.{u, u, u} g).obj P.obj :=
  ((g.finiteProjectiveModulesExtendScalars_obj_obj _).trans
    (BalancedExtension.functor_obj g _).symm).trans
      (congrArg (BalancedExtension.functor g).obj
        ((f.finiteProjectiveModulesExtendScalars_obj_obj P).trans
          (BalancedExtension.functor_obj f P.obj).symm))

section CommRing

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- Over commutative rings, the base change `S ⊗_R P` of a finitely generated projective module
`P` along `f` is its extension of scalars, by `TauCeti.BalancedExtension.tensorProductEquiv`. -/
noncomputable def finiteProjectiveModulesExtendScalarsObjEquiv
    (P : (finiteProjectiveModules R).FullSubcategory) :
    letI := f.toAlgebra
    TensorProduct R S P.obj ≃ₗ[S] (f.finiteProjectiveModulesExtendScalars.obj P).obj :=
  letI := f.toAlgebra
  (BalancedExtension.tensorProductEquiv R S P.obj).symm.trans
    (eqToIso (f.finiteProjectiveModulesExtendScalars_obj_obj P)).symm.toLinearEquiv

end CommRing

section Composite

variable {A B C : Type u} [Ring A] [Ring B] [Ring C] (f : A →+* B) (g : B →+* C) (k : A →+* C)
  (hk : g.comp f = k)

/-- **Extension of scalars along a composite.** Extending finitely generated projective `A`-modules
along a ring homomorphism `k` equal to `g ∘ f` is naturally isomorphic to extending them along `f`
and then along `g`, through the inverse of `C ⊗_B (B ⊗_A P) ≃ C ⊗_A P`,
`t ⊗ (s ⊗ p) ↦ (t * g s) ⊗ p` (`TauCeti.BalancedExtension.cancelBaseChange`). The equation `hk`
admits homomorphisms that are not syntactically the composite, such as `RingHom.op (v.comp u)` for
`u : R →+* S` and `v : S →+* T`, which equals `(RingHom.op v).comp (RingHom.op u)`. This is the form
of `TauCeti.BalancedExtension.functorComp` for finitely generated projective modules. -/
noncomputable def finiteProjectiveModulesExtendScalarsOfCompIso :
    k.finiteProjectiveModulesExtendScalars ≅
      f.finiteProjectiveModulesExtendScalars ⋙ g.finiteProjectiveModulesExtendScalars :=
  Iso.symm <| NatIso.ofComponents
    (F := f.finiteProjectiveModulesExtendScalars ⋙ g.finiteProjectiveModulesExtendScalars)
    (G := k.finiteProjectiveModulesExtendScalars)
    (fun P ↦ ObjectProperty.isoMk _
      ((BalancedExtension.cancelBaseChange f g (P := P.obj)).trans
        (BalancedExtension.congrRingHom hk)).toModuleIso)
    fun {P Q} φ ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext
      -- On underlying linear maps this is naturality of `cancelBaseChange` and `congrRingHom`.
      (by rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.comp_assoc,
          BalancedExtension.cancelBaseChange_comp_map, ← LinearMap.comp_assoc,
          BalancedExtension.congrRingHom_comp_map, LinearMap.comp_assoc] :
        ((BalancedExtension.cancelBaseChange f g).trans
              (BalancedExtension.congrRingHom hk)).toLinearMap ∘ₗ
            BalancedExtension.map g (BalancedExtension.map f φ.hom.hom) =
          BalancedExtension.map k φ.hom.hom ∘ₗ
            ((BalancedExtension.cancelBaseChange f g).trans
              (BalancedExtension.congrRingHom hk)).toLinearMap)

/-- The component of `RingHom.finiteProjectiveModulesExtendScalarsOfCompIso` at `P` is, on
underlying modules, `C ⊗_A P ≃ C ⊗_B (B ⊗_A P)`, `t ⊗ p ↦ t ⊗ (1 ⊗ p)`. -/
theorem finiteProjectiveModulesExtendScalarsOfCompIso_hom_app_hom_hom
    (P : (finiteProjectiveModules A).FullSubcategory) :
    ((finiteProjectiveModulesExtendScalarsOfCompIso f g k hk).hom.app P).hom.hom =
      ((BalancedExtension.cancelBaseChange f g (P := P.obj)).trans
        (BalancedExtension.congrRingHom hk)).symm.toLinearMap :=
  (rfl)

/-- The inverse component of `RingHom.finiteProjectiveModulesExtendScalarsOfCompIso` at `P` is, on
underlying modules, `C ⊗_B (B ⊗_A P) ≃ C ⊗_A P`, `t ⊗ (s ⊗ p) ↦ (t * g s) ⊗ p`. -/
theorem finiteProjectiveModulesExtendScalarsOfCompIso_inv_app_hom_hom
    (P : (finiteProjectiveModules A).FullSubcategory) :
    ((finiteProjectiveModulesExtendScalarsOfCompIso f g k hk).inv.app P).hom.hom =
      ((BalancedExtension.cancelBaseChange f g (P := P.obj)).trans
        (BalancedExtension.congrRingHom hk)).toLinearMap :=
  (rfl)

end Composite

section Square

variable {A B C D : Type u} [Ring A] [Ring B] [Ring C] [Ring D] (f₁ : A →+* B) (g₁ : B →+* D)
  (f₂ : A →+* C) (g₂ : C →+* D) (h : g₁.comp f₁ = g₂.comp f₂)

/-- **Extension of scalars around a commuting square.** For ring homomorphisms with
`g₁ ∘ f₁ = g₂ ∘ f₂`, extending a finitely generated projective `A`-module along `f₁` and then
along `g₁` is naturally isomorphic to extending it along `f₂` and then along `g₂`: both are
extension along the common composite, through `TauCeti.BalancedExtension.cancelBaseChange`. The
component at `P` sends `t ⊗ (s ⊗ p)` to `(t * g₁ s) ⊗ (1 ⊗ p)`, in particular `1 ⊗ (1 ⊗ p)` to
`1 ⊗ (1 ⊗ p)` (`RingHom.finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_tmul`); for the
trivial square it is the identity (`RingHom.finiteProjectiveModulesExtendScalarsCompIso_refl`). -/
noncomputable def finiteProjectiveModulesExtendScalarsCompIso :
    f₁.finiteProjectiveModulesExtendScalars ⋙ g₁.finiteProjectiveModulesExtendScalars ≅
      f₂.finiteProjectiveModulesExtendScalars ⋙ g₂.finiteProjectiveModulesExtendScalars :=
  (finiteProjectiveModulesExtendScalarsOfCompIso f₁ g₁ _ h).symm ≪≫
    finiteProjectiveModulesExtendScalarsOfCompIso f₂ g₂ _ rfl

/-- The component of `RingHom.finiteProjectiveModulesExtendScalarsCompIso` at `P` on an arbitrary
element of `D ⊗_B (B ⊗_A P)`: it is `TauCeti.BalancedExtension.cancelBaseChange` along `f₁, g₁`,
followed by the transport `TauCeti.BalancedExtension.congrRingHom h` and by the inverse of
`cancelBaseChange` along `f₂, g₂`. -/
theorem finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_apply
    (P : (finiteProjectiveModules A).FullSubcategory)
    (x : BalancedExtension g₁ (BalancedExtension f₁ P.obj)) :
    ((finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₂ g₂ h).hom.app P).hom x =
      (BalancedExtension.cancelBaseChange f₂ g₂).symm
        (BalancedExtension.congrRingHom h (BalancedExtension.cancelBaseChange f₁ g₁ x)) := by
  -- By definition the composite isomorphism applies its two factors in turn.
  change ((finiteProjectiveModulesExtendScalarsOfCompIso f₂ g₂ _ rfl).hom.app P).hom.hom
    (((finiteProjectiveModulesExtendScalarsOfCompIso f₁ g₁ _ h).inv.app P).hom.hom x) = _
  rw [finiteProjectiveModulesExtendScalarsOfCompIso_hom_app_hom_hom,
    finiteProjectiveModulesExtendScalarsOfCompIso_inv_app_hom_hom,
    BalancedExtension.congrRingHom_refl, LinearEquiv.trans_refl]
  -- The composite equivalence applies `cancelBaseChange` and then `congrRingHom`.
  rfl

/-- The component of `RingHom.finiteProjectiveModulesExtendScalarsCompIso` at `P` is, on underlying
modules, `D ⊗_B (B ⊗_A P) ≃ D ⊗_A P ≃ D ⊗_C (C ⊗_A P)`, the composite of the inverse of
`TauCeti.BalancedExtension.functorComp f₁ g₁`, of `TauCeti.BalancedExtension.functorCongr h` and of
`TauCeti.BalancedExtension.functorComp f₂ g₂`: it sends `t ⊗ (s ⊗ p)` to `(t * g₁ s) ⊗ (1 ⊗ p)`
(`RingHom.finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_tmul`). -/
theorem finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom
    (P : (finiteProjectiveModules A).FullSubcategory) :
    ((finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₂ g₂ h).hom.app P).hom =
      eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₁ g₁ P) ≫
        (BalancedExtension.functorComp f₁ g₁).inv.app P.obj ≫
          (BalancedExtension.functorCongr h).hom.app P.obj ≫
            (BalancedExtension.functorComp f₂ g₂).hom.app P.obj ≫
              eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₂ g₂ P).symm := by
  refine ModuleCat.hom_ext (LinearMap.ext
    fun (x : BalancedExtension g₁ (BalancedExtension f₁ P.obj)) ↦ ?_)
  have h' : (BalancedExtension.functorComp f₂ g₂).hom.app P.obj
        ((BalancedExtension.functorCongr h).hom.app P.obj
          ((BalancedExtension.functorComp f₁ g₁).inv.app P.obj x)) =
      (BalancedExtension.cancelBaseChange f₂ g₂).symm
        (BalancedExtension.congrRingHom h (BalancedExtension.cancelBaseChange f₁ g₁ x)) := by
    rw [BalancedExtension.functorComp_inv_app_apply, BalancedExtension.functorCongr_hom_app_apply,
      BalancedExtension.functorComp_hom_app_apply]
  -- By definition composites apply their factors in turn, and the `eqToHom`s are identities.
  exact (finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_apply f₁ g₁ f₂ g₂ h P x).trans
    h'.symm

/-- The component of `RingHom.finiteProjectiveModulesExtendScalarsCompIso` at `P` sends
`t ⊗ (s ⊗ p)` to `(t * g₁ s) ⊗ (1 ⊗ p)`; in particular it sends `1 ⊗ (1 ⊗ p)` to `1 ⊗ (1 ⊗ p)`. -/
theorem finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_tmul
    (P : (finiteProjectiveModules A).FullSubcategory) (t : D) (s : B) (p : P.obj) :
    (eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₁ g₁ P).symm ≫
        ((finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₂ g₂ h).hom.app P).hom ≫
          eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₂ g₂ P)).hom
        (BalancedExtension.tmul g₁ t (BalancedExtension.tmul f₁ s p)) =
      BalancedExtension.tmul g₂ (t * g₁ s) (BalancedExtension.tmul f₂ 1 p) := by
  simp only [finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  exact (congrArg ((BalancedExtension.functorComp f₂ g₂).hom.app P.obj)
    ((congrArg ((BalancedExtension.functorCongr h).hom.app P.obj)
      (BalancedExtension.functorComp_inv_app_tmul f₁ g₁ P.obj t s p)).trans
        (BalancedExtension.functorCongr_hom_app_tmul h P.obj _ p))).trans
    (BalancedExtension.functorComp_hom_app_tmul f₂ g₂ P.obj _ p)

/-- The inverse of the component of `RingHom.finiteProjectiveModulesExtendScalarsCompIso` at `P`
sends `t ⊗ (c ⊗ p)` to `(t * g₂ c) ⊗ (1 ⊗ p)`. -/
theorem finiteProjectiveModulesExtendScalarsCompIso_inv_app_hom_tmul
    (P : (finiteProjectiveModules A).FullSubcategory) (t : D) (c : C) (p : P.obj) :
    (eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₂ g₂ P).symm ≫
        ((finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₂ g₂ h).inv.app P).hom ≫
          eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₁ g₁ P)).hom
        (BalancedExtension.tmul g₂ t (BalancedExtension.tmul f₂ c p)) =
      BalancedExtension.tmul g₁ (t * g₂ c) (BalancedExtension.tmul f₁ 1 p) := by
  -- The argument `t ⊗ (c ⊗ p) = (t * g₂ c * g₁ 1) ⊗ (1 ⊗ p)` is the image of the claimed value
  -- under the component composite, and the inverse composite undoes the component composite.
  have key : BalancedExtension.tmul g₂ t
      (BalancedExtension.tmul f₂ c p : (BalancedExtension.functor f₂).obj P.obj) =
        BalancedExtension.tmul g₂ (t * g₂ c * g₁ 1)
          (BalancedExtension.tmul f₂ 1 p : (BalancedExtension.functor f₂).obj P.obj) := by
    rw [map_one, mul_one]
    exact (congrArg (BalancedExtension.tmul g₂ t)
      (BalancedExtension.tmul_eq_smul_one_tmul c p)).trans (BalancedExtension.tmul_smul t c _)
  have hinv : (eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₁ g₁ P).symm ≫
      ((finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₂ g₂ h).hom.app P).hom ≫
        eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₂ g₂ P)) ≫
      eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₂ g₂ P).symm ≫
        ((finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₂ g₂ h).inv.app P).hom ≫
          eqToHom (finiteProjectiveModulesExtendScalars_comp_obj_obj f₁ g₁ P) = 𝟙 _ := by
    simp
  refine (congrArg _ (key.trans (finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_tmul
    f₁ g₁ f₂ g₂ h P _ 1 p).symm)).trans ?_
  exact (ModuleCat.comp_apply _ _ _).symm.trans
    ((congrArg (fun φ ↦ ModuleCat.Hom.hom φ _) hinv).trans (ModuleCat.id_apply _ _))

/-- Extension of scalars around the trivial square `g ∘ f = g ∘ f` is the identity. -/
@[simp]
theorem finiteProjectiveModulesExtendScalarsCompIso_refl :
    finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₁ g₁ rfl = Iso.refl _ := by
  refine Iso.ext (NatTrans.ext (funext fun P ↦ ObjectProperty.hom_ext _ ?_))
  simp [finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom]

end Square

section Identity

variable {A : Type u} [Ring A] (f : A →+* A) (hf : f = RingHom.id A)

/-- **Extension of scalars along the identity.** Extending finitely generated projective
`A`-modules along a ring endomorphism `f` equal to the identity is naturally isomorphic to the
identity functor, through `A ⊗_A P ≃ P`, `a ⊗ p ↦ a • p` (`TauCeti.BalancedExtension.lid`). The
equation `hf` admits endomorphisms that are not syntactically the identity, such as
`RingHom.op (RingHom.id R)` on `Rᵐᵒᵖ`. -/
noncomputable def finiteProjectiveModulesExtendScalarsIdIso :
    f.finiteProjectiveModulesExtendScalars ≅ 𝟭 _ :=
  NatIso.ofComponents (fun P ↦ ObjectProperty.isoMk _
      (eqToIso (f.finiteProjectiveModulesExtendScalars_obj_obj P) ≪≫
        ((BalancedExtension.congrRingHom hf).trans (BalancedExtension.lid A P.obj)).toModuleIso))
    fun {P Q} φ ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext
      -- The `eqToHom`s of `finiteProjectiveModulesExtendScalars_map_hom` and of the components
      -- are identities, so on underlying linear maps this is naturality of `lid`.
      (BalancedExtension.hom_ext fun p ↦ by subst hf; simp :
        ((BalancedExtension.congrRingHom hf).trans (BalancedExtension.lid A Q.obj)).toLinearMap ∘ₗ
            BalancedExtension.map f φ.hom.hom =
          φ.hom.hom ∘ₗ
            ((BalancedExtension.congrRingHom hf).trans (BalancedExtension.lid A P.obj)).toLinearMap)

/-- The component of `RingHom.finiteProjectiveModulesExtendScalarsIdIso` at `P` is, on underlying
modules, `A ⊗_A P ≃ P`, `a ⊗ p ↦ a • p`. -/
theorem finiteProjectiveModulesExtendScalarsIdIso_hom_app_hom_hom
    (P : (finiteProjectiveModules A).FullSubcategory) :
    ((finiteProjectiveModulesExtendScalarsIdIso f hf).hom.app P).hom.hom =
      ((BalancedExtension.congrRingHom hf).trans (BalancedExtension.lid A P.obj)).toLinearMap :=
  (rfl)

/-- The inverse component of `RingHom.finiteProjectiveModulesExtendScalarsIdIso` at `P` is, on
underlying modules, `P ≃ A ⊗_A P`, `p ↦ 1 ⊗ p`. -/
theorem finiteProjectiveModulesExtendScalarsIdIso_inv_app_hom_hom
    (P : (finiteProjectiveModules A).FullSubcategory) :
    ((finiteProjectiveModulesExtendScalarsIdIso f hf).inv.app P).hom.hom =
      ((BalancedExtension.congrRingHom hf).trans
        (BalancedExtension.lid A P.obj)).symm.toLinearMap :=
  (rfl)

end Identity

/-- **Extension of scalars along a surjection is full on finitely generated projective modules.**
If `f : R →+* S` is surjective, every `S`-linear map `S ⊗_R P → S ⊗_R Q` between extensions of
finitely generated projective `R`-modules is `S ⊗_R g` for an `R`-linear map `g : P → Q`. Along the
non-surjective `ℤ → ℚ` the functor is not full. -/
theorem full_finiteProjectiveModulesExtendScalars (hf : Function.Surjective f) :
    f.finiteProjectiveModulesExtendScalars.Full where
  map_surjective {P Q} φ := by
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp P.property
    obtain ⟨g, hg⟩ := BalancedExtension.functor_map_surjective.{u, u, u} f hf
      (P := P.obj) (N := Q.obj) φ.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

/-- **Reduction modulo a two-sided ideal is full on finitely generated projective right modules.**
For a two-sided ideal `I` of `R`, base change `P ↦ P ⊗_R R/I` from finitely generated projective
right `R`-modules to finitely generated projective right `R/I`-modules, the extension of scalars
along `(R → R/I)ᵐᵒᵖ`, is full: a right `R/I`-linear map `P/PI → Q/QI` lifts to a right `R`-linear
map `P → Q`. -/
instance full_finiteProjectiveModulesExtendScalars_op_quotientMk (I : Ideal R) [I.IsTwoSided] :
    (Ideal.Quotient.mk I).op.finiteProjectiveModulesExtendScalars.Full :=
  full_finiteProjectiveModulesExtendScalars _ fun x ↦
    ⟨.op (Ideal.Quotient.mk_surjective x.unop).choose,
      MulOpposite.unop_injective (Ideal.Quotient.mk_surjective x.unop).choose_spec⟩

/-- **Fullness needs surjectivity.** Extension of scalars along the inclusion `ℤ → ℚ` is not full
on finitely generated projective modules: multiplication by `1/2` on `ℚ ⊗_ℤ ℤ ≅ ℚ` is not
`ℚ ⊗_ℤ g` for any `g : ℤ → ℤ`, since `ℚ ⊗_ℤ g` is multiplication by the integer `g 1`. -/
theorem not_full_finiteProjectiveModulesExtendScalars_int_rat :
    ¬(Int.castRingHom ℚ).finiteProjectiveModulesExtendScalars.Full := by
  intro h
  let Z : (finiteProjectiveModules ℤ).FullSubcategory :=
    ⟨ModuleCat.of ℤ ℤ, finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨g, hg⟩ := h.map_surjective (X := Z) (Y := Z)
    (ObjectProperty.homMk (ModuleCat.ofHom ((1 / 2 : ℚ) • LinearMap.id)))
  -- Evaluate both sides at `1 ⊗ 1`. The functor acts on morphisms by `BalancedExtension.map`
  -- (`finiteProjectiveModulesExtendScalars_map_hom`, whose `eqToHom`s are identities).
  have key : BalancedExtension.map (Int.castRingHom ℚ) g.hom.hom
      (BalancedExtension.tmul (Int.castRingHom ℚ) 1 (1 : ℤ)) =
      (1 / 2 : ℚ) • BalancedExtension.tmul (Int.castRingHom ℚ) 1 (1 : ℤ) :=
    congr($(hg).hom (BalancedExtension.tmul (Int.castRingHom ℚ) 1 (1 : ℤ)))
  -- Identify `ℚ ⊗_ℤ ℤ` with `ℚ`: the left side becomes the integer `g 1`, the right side `1 / 2`.
  have h := congrArg (BalancedExtension.rid (Int.castRingHom ℚ)) key
  simp only [BalancedExtension.map_tmul, BalancedExtension.rid_tmul, eq_intCast, one_mul, one_div,
    BalancedExtension.smul_tmul, mul_one, Int.cast_one] at h
  have h2 : (2 * g.hom.hom 1 : ℤ) = 1 := by
    exact_mod_cast (show 2 * (g.hom.hom 1 : ℚ) = 1 by rw [h]; norm_num)
  omega

/-- **Restriction of scalars on finitely generated projective modules.** Restriction of scalars
along `f : R →+* S` sends finitely generated projective `S`-modules to finitely generated
projective `R`-modules if and only if `S` is a finitely generated projective `R`-module through
`f`. -/
theorem finiteProjectiveModules_le_inverseImage_restrictScalars_iff :
    finiteProjectiveModules S ≤
        (finiteProjectiveModules R).inverseImage (ModuleCat.restrictScalars f) ↔
      letI := f.toModule; Module.Finite R S ∧ Module.Projective R S := by
  refine ⟨fun h ↦ ?_, fun ⟨hfin, hproj⟩ M hM ↦ ?_⟩
  · -- Test the regular module `S`: its restriction of scalars is `S` with the `R`-module
    -- structure `f.toModule`, by definition of `ModuleCat.restrictScalars`.
    exact finiteProjectiveModules_iff.mp (h (ModuleCat.of S S)
      (finiteProjectiveModules_iff.mpr ⟨Module.Finite.self S, Module.Projective.of_free⟩))
  · obtain ⟨hMfin, _⟩ := finiteProjectiveModules_iff.mp hM
    exact finiteProjectiveModules_iff.mpr
      ⟨(f.finite_restrictScalars_iff_of_finite hfin M).mpr hMfin,
        f.projective_restrictScalars_of_projective hproj M⟩

/-- **Restriction of scalars on finitely generated projective modules.** A ring homomorphism
`f : R →+* S` making `S` a finitely generated projective `R`-module induces a functor from the
finitely generated projective `S`-modules to the finitely generated projective `R`-modules,
sending a module to the same module with scalars restricted along `f`. -/
noncomputable def finiteProjectiveModulesRestrictScalars
    (hfin : letI := f.toModule; Module.Finite R S)
    (hproj : letI := f.toModule; Module.Projective R S) :
    (finiteProjectiveModules S).FullSubcategory ⥤ (finiteProjectiveModules R).FullSubcategory :=
  (finiteProjectiveModules R).lift ((finiteProjectiveModules S).ι ⋙ ModuleCat.restrictScalars f)
    fun M ↦ (f.finiteProjectiveModules_le_inverseImage_restrictScalars_iff.mpr ⟨hfin, hproj⟩)
      M.obj M.property

section RestrictScalars

variable (hfin : letI := f.toModule; Module.Finite R S)
  (hproj : letI := f.toModule; Module.Projective R S)

instance : (f.finiteProjectiveModulesRestrictScalars hfin hproj).Additive := by
  -- As for `RingHom.finiteProjectiveModulesExtendScalars`, additivity is read off the composite
  -- with the faithful inclusion, which is the additive functor `ι ⋙ ModuleCat.restrictScalars f`.
  have : (f.finiteProjectiveModulesRestrictScalars hfin hproj ⋙
      (finiteProjectiveModules R).ι).Additive :=
    inferInstanceAs ((finiteProjectiveModules S).ι ⋙ ModuleCat.restrictScalars f).Additive
  exact Functor.additive_of_comp_faithful _ (finiteProjectiveModules R).ι

@[simp]
theorem finiteProjectiveModulesRestrictScalars_obj_obj
    (M : (finiteProjectiveModules S).FullSubcategory) :
    ((f.finiteProjectiveModulesRestrictScalars hfin hproj).obj M).obj =
      (ModuleCat.restrictScalars f).obj M.obj :=
  (rfl)

@[simp]
theorem finiteProjectiveModulesRestrictScalars_map_hom
    {M N : (finiteProjectiveModules S).FullSubcategory} (g : M ⟶ N) :
    ((f.finiteProjectiveModulesRestrictScalars hfin hproj).map g).hom =
      eqToHom (f.finiteProjectiveModulesRestrictScalars_obj_obj hfin hproj M) ≫
        (ModuleCat.restrictScalars f).map g.hom ≫
          eqToHom (f.finiteProjectiveModulesRestrictScalars_obj_obj hfin hproj N).symm :=
  (rfl)

/-- Restriction of scalars on finitely generated projective modules, followed by the inclusion
into all modules, is the inclusion followed by restriction of scalars on all modules. Its
components are the identifications `RingHom.finiteProjectiveModulesRestrictScalars_obj_obj`. -/
noncomputable def finiteProjectiveModulesRestrictScalarsCompιIso :
    f.finiteProjectiveModulesRestrictScalars hfin hproj ⋙ (finiteProjectiveModules R).ι ≅
      (finiteProjectiveModules S).ι ⋙ ModuleCat.restrictScalars f :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem finiteProjectiveModulesRestrictScalarsCompιIso_hom_app
    (M : (finiteProjectiveModules S).FullSubcategory) :
    (f.finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj).hom.app M =
      eqToHom (f.finiteProjectiveModulesRestrictScalars_obj_obj hfin hproj M) :=
  (rfl)

@[simp]
theorem finiteProjectiveModulesRestrictScalarsCompιIso_inv_app
    (M : (finiteProjectiveModules S).FullSubcategory) :
    (f.finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj).inv.app M =
      eqToHom (f.finiteProjectiveModulesRestrictScalars_obj_obj hfin hproj M).symm :=
  (rfl)

end RestrictScalars

section Algebra

variable {R S : Type u} [CommRing R] [Ring S] [Algebra R S]
  (hfin : letI := (algebraMap R S).toModule; Module.Finite R S)
  (hproj : letI := (algebraMap R S).toModule; Module.Projective R S)
  (M : (finiteProjectiveModules S).FullSubcategory) [Module R M.obj] [IsScalarTower R S M.obj]

/-- For a finitely generated projective `S`-module `M` whose `R`-module structure factors through
`algebraMap R S`, restricting the scalars of `M` along `algebraMap R S` gives back `M` as an
`R`-module. This is `ModuleCat.restrictScalarsAlgebraMapIso` on finitely generated projective
modules. -/
noncomputable def finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv :
    (((algebraMap R S).finiteProjectiveModulesRestrictScalars hfin hproj).obj M).obj ≃ₗ[R] M.obj :=
  (((algebraMap R S).finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj).app M ≪≫
    ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) M.obj).toLinearEquiv

/-- `RingHom.finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv` is the identity on elements, up
to the identification `RingHom.finiteProjectiveModulesRestrictScalars_obj_obj`. -/
@[simp]
theorem finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv_apply
    (m : (((algebraMap R S).finiteProjectiveModulesRestrictScalars hfin hproj).obj M).obj) :
    finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv hfin hproj M m =
      (eqToHom ((algebraMap R S).finiteProjectiveModulesRestrictScalars_obj_obj hfin hproj M)).hom
        m := by
  simp only [finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv, Functor.comp_obj,
    ObjectProperty.ι_obj, Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.app_hom,
    finiteProjectiveModulesRestrictScalarsCompιIso_hom_app, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply]
  exact ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) M.obj _

/-- The inverse of `RingHom.finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv` is the identity
on elements, up to the identification `RingHom.finiteProjectiveModulesRestrictScalars_obj_obj`. -/
@[simp]
theorem finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv_symm_apply (m : M.obj) :
    (finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv hfin hproj M).symm m =
      (eqToHom ((algebraMap R S).finiteProjectiveModulesRestrictScalars_obj_obj
        hfin hproj M).symm).hom m := by
  simp only [finiteProjectiveModulesRestrictScalarsAlgebraMapEquiv, Functor.comp_obj,
    ObjectProperty.ι_obj, Iso.toLinearEquiv_symm, Iso.trans_symm, Iso.toLinearEquiv_apply,
    Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    finiteProjectiveModulesRestrictScalarsCompιIso_inv_app, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply]
  exact congrArg _ (ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (R := R) (S := S) M.obj m)

end Algebra

end RingHom

namespace TauCeti.SplitK0

variable {f}

/-- The class of `S ⊗_R P` is the class of any module isomorphic to it. -/
theorem of_extendScalars_obj {P : (finiteProjectiveModules R).FullSubcategory}
    {Q : (finiteProjectiveModules S).FullSubcategory}
    (θ : BalancedExtension f P.obj ≃ₗ[S] Q.obj) :
    SplitK0.of.{u} (f.finiteProjectiveModulesExtendScalars.obj P) = SplitK0.of.{u} Q :=
  SplitK0.of_congr (ObjectProperty.isoMk _
    (eqToIso (f.finiteProjectiveModulesExtendScalars_obj_obj P) ≪≫ θ.toModuleIso))

/-- Extension of scalars along the structure map of an `R`-algebra `S` sends the class of `M` in
projective `K₀(R)` to the class of `S ⊗[R] M` in projective `K₀(S)`. -/
theorem map_extendScalars_algebraMap_of {R S : Type u} [CommRing R] [Ring S] [Algebra R S]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    SplitK0.map.{u, u} (algebraMap R S).finiteProjectiveModulesExtendScalars
        (SplitK0.of.{u} (FiniteProjectiveModules.of R M)) =
      SplitK0.of.{u} (FiniteProjectiveModules.of S (S ⊗[R] M)) :=
  (SplitK0.map_of _ _).trans
    (SplitK0.of_extendScalars_obj (BalancedExtension.tensorProductEquiv R S M))

/-- Extension of scalars along `φ : R →+* S` sends the class of `M` in projective `K₀(R)` to the
class of `S ⊗[R] M` in projective `K₀(S)`, where `S` is an `R`-algebra through `φ`. -/
theorem map_extendScalars_of {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    SplitK0.map.{u, u} φ.finiteProjectiveModulesExtendScalars
        (SplitK0.of.{u} (FiniteProjectiveModules.of R M)) =
      (letI := φ.toAlgebra; SplitK0.of.{u} (FiniteProjectiveModules.of S (S ⊗[R] M))) :=
  letI := φ.toAlgebra
  -- The structure map of `φ.toAlgebra` is `φ` by definition.
  map_extendScalars_algebraMap_of M

variable (f) in
/-- The class of `S ⊗_R R` is the class `[S]` of the free module of rank one. -/
@[simp]
theorem of_extendScalars_obj_finiteProjectiveModulesRegular :
    SplitK0.of.{u} (f.finiteProjectiveModulesExtendScalars.obj (finiteProjectiveModulesRegular R)) =
      SplitK0.of.{u} (finiteProjectiveModulesRegular S) :=
  of_extendScalars_obj (BalancedExtension.rid f)

end TauCeti.SplitK0
