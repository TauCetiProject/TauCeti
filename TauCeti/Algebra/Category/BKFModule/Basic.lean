/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import TauCeti.RingTheory.Prismatic.FCrystal.OverPrism

/-!
# Breuil–Kisin–Fargues modules

Let `A` be a commutative ring with an endomorphism `φ`, let `L` be an `A`-algebra and let `ϖ ∈ A`.
A **Breuil–Kisin–Fargues module** (`TauCeti.BKFModule φ L ϖ`) is a finitely presented `A`-module
`M` such that `M[1/ϖ]` is free over `A[1/ϖ]`, together with an `L`-linear isomorphism
`φ_M : L ⊗_{A,φ} M ≅ L ⊗_A M`. In the case of Bhatt, Morrow and Scholze (*Integral `p`-adic Hodge
theory*, Definition 4.22) the ring `A` is `A_inf = W(O_C♭)` with its Witt vector Frobenius `φ`,
`ϖ = p` and `L = A_inf[1/ξ̃]` for `ξ̃ = φ(ξ)`, so `φ_M` is an isomorphism
`(φ^* M)[1/ξ̃] ≅ M[1/ξ̃]`.

As `M` is finitely presented, `M[1/ϖ]` is automatically finitely generated, so the condition on it
says that it is finite free.

## Relation to F-crystals and Kisin modules

An F-crystal over a prism (`TauCeti.Prismatic.FCrystal.OverPrism φ L`) carries the same Frobenius
datum on a finite *projective* module, and a Kisin module (`TauCeti.KisinModule`) is finite *free*.
Breuil–Kisin–Fargues modules may have torsion: `A_inf/p` is one. So neither carrier contains them. Conversely an
F-crystal need not be a Breuil–Kisin–Fargues module, since `M[1/ϖ]` need not be free. Neither
condition implies the other, so `BKFModule` is not a generalisation of `OverPrism` but a second
full subcategory of the same ambient category, Mathlib's inserter `CategoryTheory.Inserter` of the
functors `L ⊗_{A,φ} -` and `L ⊗_A -`, with a different condition on the module. The two
subcategories have the same finite free objects, so finite free Breuil–Kisin–Fargues modules, and
the rank-one ones in particular, are obtained from F-crystals
(`TauCeti.BKFModule.ofFCrystal`, `TauCeti.BKFModule.freeEquivalence`) rather than defined again.

## Main definitions

* `TauCeti.IsBKFModule φ L ϖ`: the condition on an object of the inserter of `L ⊗_{A,φ} -` and
  `L ⊗_A -` to be a Breuil–Kisin–Fargues module.
* `TauCeti.BKFModule φ L ϖ`: the category of Breuil–Kisin–Fargues modules. Its morphisms are the
  `A`-linear maps commuting with the linearized Frobenii.
* `TauCeti.BKFModule.linearization`: the linearized Frobenius `L ⊗_{A,φ} M ≅ L ⊗_A M`.
* `TauCeti.BKFModule.frobenius`: the Frobenius `M → L ⊗_A M`, `m ↦ φ_M (1 ⊗ m)`.
* `TauCeti.BKFModule.forget`: the forgetful functor to `A`-modules.
* `TauCeti.BKFModule.isFree φ L ϖ`: the finite free Breuil–Kisin–Fargues modules.
* `TauCeti.BKFModule.ofFCrystal`: a finite free F-crystal as a Breuil–Kisin–Fargues module.
* `TauCeti.BKFModule.freeEquivalence`: finite free Breuil–Kisin–Fargues modules are the F-crystals
  with free underlying module.

## Main results

* `TauCeti.BKFModule.map_comp_linearization_hom_iff`: a module map commutes with the linearized
  Frobenii exactly when it commutes with the Frobenii.
* The forgetful functor is faithful (`TauCeti.BKFModule.hom_ext`) and reflects isomorphisms.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace TauCeti

variable {A : Type u} [CommRing A] (φ : A →+* A) (L : Type u) [CommRing L] [Algebra A L] (ϖ : A)

/-- The property of an object of the inserter of `L ⊗_{A,φ} -` and `L ⊗_A -`, an `A`-module `M`
with an `L`-linear map `L ⊗_{A,φ} M → L ⊗_A M`, of being a Breuil–Kisin–Fargues module: `M` is
finitely presented, `M[1/ϖ]` is free over `A[1/ϖ]`, and the map is an isomorphism. -/
abbrev IsBKFModule :
    ObjectProperty (Inserter (ModuleCat.extendScalars.{u} ((algebraMap A L).comp φ))
      (ModuleCat.extendScalars.{u} (algebraMap A L))) :=
  fun M ↦ Module.FinitePresentation A M.obj ∧
    Module.Free (Localization.Away ϖ) (LocalizedModule (Submonoid.powers ϖ) M.obj) ∧ IsIso M.hom

/-- A **Breuil–Kisin–Fargues module** over a commutative ring `A` with an endomorphism `φ`, with
coefficients in an `A`-algebra `L`: a finitely presented `A`-module `M` with `M[1/ϖ]` finite free
over `A[1/ϖ]`, and an `L`-linear isomorphism `L ⊗_{A,φ} M ≅ L ⊗_A M`. For `A = A_inf`, `ϖ = p` and
`L = A_inf[1/ξ̃]` this is Definition 4.22 of Bhatt, Morrow and Scholze, *Integral `p`-adic Hodge
theory*. Morphisms are the module maps `f` with `φ_N ∘ (L ⊗ f) = (L ⊗ f) ∘ φ_M`. -/
abbrev BKFModule :=
  (IsBKFModule φ L ϖ).FullSubcategory

namespace BKFModule

variable {φ L ϖ}

/-- The underlying `A`-module of a Breuil–Kisin–Fargues module. -/
abbrev carrier (M : BKFModule φ L ϖ) : ModuleCat.{u} A :=
  M.obj.obj

instance (M : BKFModule φ L ϖ) : Module.FinitePresentation A M.carrier :=
  M.property.1

/-- After inverting `ϖ`, a Breuil–Kisin–Fargues module is free. It is also finitely generated, by
the instance for localizations of finitely generated modules. -/
instance (M : BKFModule φ L ϖ) :
    Module.Free (Localization.Away ϖ) (LocalizedModule (Submonoid.powers ϖ) M.carrier) :=
  M.property.2.1

instance (M : BKFModule φ L ϖ) : IsIso M.obj.hom :=
  M.property.2.2

/-- The linearized Frobenius `L ⊗_{A,φ} M ≅ L ⊗_A M` of a Breuil–Kisin–Fargues module. -/
def linearization (M : BKFModule φ L ϖ) :
    (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj M.carrier ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj M.carrier :=
  asIso M.obj.hom

theorem linearization_hom (M : BKFModule φ L ϖ) : M.linearization.hom = M.obj.hom := (rfl)

section Of

variable (M : ModuleCat.{u} A) [Module.FinitePresentation A M]
  (hM : Module.Free (Localization.Away ϖ) (LocalizedModule (Submonoid.powers ϖ) M))

/-- The Breuil–Kisin–Fargues module on a finitely presented `A`-module `M` with `M[1/ϖ]` free and
linearized Frobenius `e : L ⊗_{A,φ} M ≅ L ⊗_A M`. -/
@[expose] def of (e : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj M ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj M) : BKFModule φ L ϖ :=
  ⟨⟨e.hom⟩, ‹_›, hM, inferInstance⟩

@[simp] theorem of_carrier (e : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj M ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj M) :
    (of M hM e).carrier = M := (rfl)

@[simp] theorem of_linearization (e : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj M ≅
      (ModuleCat.extendScalars (algebraMap A L)).obj M) :
    (of M hM e).linearization = e :=
  Iso.ext (rfl)

end Of

/-- A Breuil–Kisin–Fargues module is determined by its module and its linearized Frobenius. -/
@[simp]
theorem of_linearization_self (M : BKFModule φ L ϖ) :
    of M.carrier M.property.2.1 M.linearization = M := (rfl)

/-! ### The Frobenius -/

/-- The **Frobenius** of a Breuil–Kisin–Fargues module: the map `M → L ⊗_A M`,
`m ↦ φ_M (1 ⊗ m)`, semilinear along `a ↦ φ a` from `A` to `L`. -/
def frobenius (M : BKFModule φ L ϖ) :
    M.carrier →ₛₗ[(algebraMap A L).comp φ]
      (ModuleCat.extendScalars (algebraMap A L)).obj M.carrier :=
  ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _ M.linearization.hom

theorem frobenius_apply (M : BKFModule φ L ϖ) (m : M.carrier) :
    M.frobenius m = M.linearization.hom ((1 : L) ⊗ₜ[A,(algebraMap A L).comp φ] m) :=
  ModuleCat.extendScalarsHomEquivSemilinearMap_apply _ _ m

/-- The linearized Frobenius is the linearization of the Frobenius. -/
theorem linearization_hom_eq (M : BKFModule φ L ϖ) :
    M.linearization.hom =
      (ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm M.frobenius :=
  ((ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm_apply_apply _).symm

/-- The linearized Frobenius in terms of the Frobenius: `φ_M (s ⊗ m) = s • F m`. -/
@[simp]
theorem linearization_hom_tmul (M : BKFModule φ L ϖ) (s : L) (m : M.carrier) :
    M.linearization.hom (s ⊗ₜ[A,(algebraMap A L).comp φ] m) = s • M.frobenius m := by
  rw [linearization_hom_eq]
  exact ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_tmul _ M.frobenius s m

/-- The linearized Frobenius sends `1 ⊗ m` to `F m`. -/
@[simp]
theorem linearization_hom_oneTmul (M : BKFModule φ L ϖ) (m : M.carrier) :
    M.linearization.hom (ModuleCat.ExtendScalars.oneTmul _ _ m) = M.frobenius m :=
  (congrArg _ (ModuleCat.ExtendScalars.oneTmul_apply _ _ m)).trans (M.frobenius_apply m).symm

/-- The image of the Frobenius spans `L ⊗_A M`: the linearized Frobenius is surjective. -/
theorem span_range_frobenius (M : BKFModule φ L ϖ) :
    Submodule.span L (Set.range M.frobenius) = ⊤ := by
  rw [← ModuleCat.range_extendScalarsHomEquivSemilinearMap_symm, ← linearization_hom_eq,
    LinearMap.range_eq_top]
  exact M.linearization.toLinearEquiv.surjective

/-! ### Morphisms -/

variable {M N : BKFModule φ L ϖ}

/-- The underlying module map of a morphism of Breuil–Kisin–Fargues modules commutes with the
linearized Frobenii: `φ_N ∘ (L ⊗ f) = (L ⊗ f) ∘ φ_M`. -/
@[reassoc (attr := simp)]
theorem comm (f : M ⟶ N) :
    (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map f.hom.hom ≫ N.linearization.hom =
      M.linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map f.hom.hom :=
  f.hom.comm

/-- A morphism of Breuil–Kisin–Fargues modules is determined by its underlying module map. -/
@[ext]
theorem hom_ext {f g : M ⟶ N} (h : f.hom.hom = g.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (Inserter.hom_ext h)

/-- A morphism of Breuil–Kisin–Fargues modules from a module map commuting with the linearized
Frobenii. -/
def homMk (f : M.carrier ⟶ N.carrier)
    (h : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map f ≫ N.linearization.hom =
      M.linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map f) : M ⟶ N :=
  ObjectProperty.homMk ⟨f, h⟩

@[simp] theorem homMk_hom_hom (f : M.carrier ⟶ N.carrier) (h) : (homMk f h).hom.hom = f :=
  (rfl)

/-- A module map commutes with the linearized Frobenii exactly when it commutes with the Frobenii:
`(L ⊗ f) (F_M m) = F_N (f m)`. -/
theorem map_comp_linearization_hom_iff (f : M.carrier ⟶ N.carrier) :
    (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map f ≫ N.linearization.hom =
        M.linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map f ↔
      ∀ m, (ModuleCat.extendScalars (algebraMap A L)).map f (M.frobenius m) =
        N.frobenius (f m) := by
  rw [M.linearization_hom_eq, N.linearization_hom_eq]
  exact ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff _ f _
    M.frobenius N.frobenius

/-- A morphism of Breuil–Kisin–Fargues modules commutes with the Frobenii. -/
@[simp]
theorem map_frobenius (f : M ⟶ N) (m : M.carrier) :
    (ModuleCat.extendScalars (algebraMap A L)).map f.hom.hom (M.frobenius m) =
      N.frobenius (f.hom.hom m) :=
  (map_comp_linearization_hom_iff f.hom.hom).mp (comm f) m

/-- An isomorphism of Breuil–Kisin–Fargues modules from a module isomorphism commuting with the
linearized Frobenii. -/
def isoMk (e : M.carrier ≅ N.carrier)
    (h : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map e.hom ≫ N.linearization.hom =
      M.linearization.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map e.hom) : M ≅ N :=
  (IsBKFModule φ L ϖ).isoMk (Inserter.mkIso e h)

@[simp] theorem isoMk_hom_hom_hom (e : M.carrier ≅ N.carrier) (h) :
    (isoMk e h).hom.hom.hom = e.hom :=
  (rfl)

@[simp] theorem isoMk_inv_hom_hom (e : M.carrier ≅ N.carrier) (h) :
    (isoMk e h).inv.hom.hom = e.inv :=
  (rfl)

variable (φ L ϖ) in
/-- The forgetful functor from Breuil–Kisin–Fargues modules to `A`-modules. -/
-- Exposed so that `(forget φ L ϖ).obj M` reduces to `M.carrier` in dependent morphism types.
@[expose] def forget : BKFModule φ L ϖ ⥤ ModuleCat.{u} A :=
  (IsBKFModule φ L ϖ).ι ⋙ Inserter.proj _ _

@[simp] theorem forget_obj (M : BKFModule φ L ϖ) : (forget φ L ϖ).obj M = M.carrier := (rfl)

@[simp] theorem forget_map (f : M ⟶ N) : (forget φ L ϖ).map f = f.hom.hom := (rfl)

instance : (forget φ L ϖ).Faithful :=
  inferInstanceAs ((IsBKFModule φ L ϖ).ι ⋙ Inserter.proj _ _).Faithful

/-- A morphism of Breuil–Kisin–Fargues modules is an isomorphism when its underlying module map
is. -/
instance : (forget φ L ϖ).ReflectsIsomorphisms :=
  inferInstanceAs ((IsBKFModule φ L ϖ).ι ⋙ Inserter.proj _ _).ReflectsIsomorphisms

/-- Being a Breuil–Kisin–Fargues module is invariant under isomorphism of modules with a
linearized Frobenius. -/
instance : (IsBKFModule φ L ϖ).IsClosedUnderIsomorphisms where
  of_iso {X Y} e := fun ⟨_, _, _⟩ ↦ by
    let i : X.obj ≃ₗ[A] Y.obj := ((Inserter.proj _ _).mapIso e).toLinearEquiv
    refine ⟨.of_equiv i, .of_equiv (IsLocalizedModule.mapEquiv (Submonoid.powers ϖ)
      (LocalizedModule.mkLinearMap (.powers ϖ) X.obj)
      (LocalizedModule.mkLinearMap (.powers ϖ) Y.obj)
      (Localization.Away ϖ) i), ?_⟩
    have h : Y.hom = (ModuleCat.extendScalars ((algebraMap A L).comp φ)).map e.inv.hom ≫
        X.hom ≫ (ModuleCat.extendScalars (algebraMap A L)).map e.hom.hom := by
      rw [← Inserter.comm e.hom, ← Functor.map_comp_assoc, ← Inserter.comp_hom, e.inv_hom_id]
      simp
    have := (Inserter.proj _ _).map_isIso e.hom
    have := (Inserter.proj _ _).map_isIso e.inv
    simp only [Inserter.proj_map] at *
    rw [h]
    infer_instance

/-! ### Finite free objects -/

variable (φ L ϖ) in
/-- The finite free Breuil–Kisin–Fargues modules: those whose underlying `A`-module is free. -/
-- Exposed so that a proof of freeness can be used as an object of the full subcategory.
@[expose] def isFree : ObjectProperty (BKFModule φ L ϖ) :=
  fun M ↦ Module.Free A M.carrier

@[simp] theorem isFree_iff (M : BKFModule φ L ϖ) :
    isFree φ L ϖ M ↔ Module.Free A M.carrier := Iff.rfl

variable (ϖ) in
/-- An F-crystal with free underlying module, as a Breuil–Kisin–Fargues module with the same
module and the same linearized Frobenius. -/
@[expose] def ofFCrystal (M : Prismatic.FCrystal.OverPrism φ L) [Module.Free A M.carrier] :
    BKFModule φ L ϖ :=
  ⟨M.obj, Module.finitePresentation_of_projective A M.carrier,
    Module.free_of_isLocalizedModule (.powers ϖ)
      (LocalizedModule.mkLinearMap (.powers ϖ) M.carrier),
    M.property.2.2⟩

section OfFCrystal

variable (P : Prismatic.FCrystal.OverPrism φ L) [Module.Free A P.carrier]

@[simp] theorem ofFCrystal_carrier : (ofFCrystal ϖ P).carrier = P.carrier := (rfl)

@[simp] theorem ofFCrystal_linearization :
    (ofFCrystal ϖ P).linearization = P.linearization :=
  Iso.ext P.linearization_hom.symm

@[simp] theorem ofFCrystal_frobenius : (ofFCrystal ϖ P).frobenius = P.frobenius :=
  LinearMap.ext fun m ↦
    (frobenius_apply _ m).trans <|
      (congrArg (fun e ↦ e.hom ((1 : L) ⊗ₜ[A,(algebraMap A L).comp φ] m))
        (ofFCrystal_linearization P)).trans (P.frobenius_apply m).symm

theorem isFree_ofFCrystal : isFree φ L ϖ (ofFCrystal ϖ P) := ‹Module.Free A P.carrier›

end OfFCrystal

variable (φ L ϖ) in
/-- The finite free Breuil–Kisin–Fargues modules are the F-crystals with free underlying module:
the two full subcategories of modules with a linearized Frobenius have the same objects. -/
def freeEquivalence :
    ObjectProperty.FullSubcategory
        (fun M : Prismatic.FCrystal.OverPrism φ L ↦ Module.Free A M.carrier) ≌
      (isFree φ L ϖ).FullSubcategory where
  functor :=
    { obj M := haveI : Module.Free A M.obj.carrier := M.property
        ⟨ofFCrystal ϖ M.obj, M.property⟩
      map f := ObjectProperty.homMk (ObjectProperty.homMk f.hom.hom) }
  inverse :=
    { obj M := haveI : Module.Free A M.obj.carrier := M.property
        ⟨⟨M.obj.obj, inferInstanceAs (Module.Finite A M.obj.carrier),
          inferInstanceAs (Module.Projective A M.obj.carrier), M.obj.property.2.2⟩, M.property⟩
      map f := ObjectProperty.homMk (ObjectProperty.homMk f.hom.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end BKFModule

end TauCeti
