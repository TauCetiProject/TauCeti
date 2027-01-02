/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Linear.Conjugate.Basic

/-!
# Monoidal, braided and rigid structures on the conjugate of a linear category

Let `C` be a monoidal category and `γ : k ≃+* k` a ring automorphism. The conjugate
`TauCeti.CategoryTheory.Conjugate γ C` carries the tensor product, unit, associator and unitors of
`C`. When `C` is `k`-linear with `k`-bilinear tensor product, so is its conjugate
(`MonoidalLinear k`). Right and left duals, with their evaluations and coevaluations, and
braidings and symmetric braidings of `C` are those of the conjugate, and conjugation commutes with
reversing the braiding (`TauCeti.CategoryTheory.Conjugate.reverseBraiding_eq`).

The identity equivalence `TauCeti.CategoryTheory.Conjugate.equivalence γ C` is a braided monoidal
equivalence whose tensorator and unit morphism are identities, and the lemmas above are stated
through it. The `k`-linear equivalences `TauCeti.CategoryTheory.Conjugate.reflEquivalence` and
`TauCeti.CategoryTheory.Conjugate.transEquivalence` are monoidal, and a (braided) monoidal
structure on a functor is one on its conjugate.

## Main results

* The instances `MonoidalCategory`, `MonoidalPreadditive`, `MonoidalLinear k`, `BraidedCategory`,
  `SymmetricCategory`, `RightRigidCategory`, `LeftRigidCategory` and `RigidCategory` on
  `TauCeti.CategoryTheory.Conjugate γ C`.
* `TauCeti.CategoryTheory.Conjugate.equivalence_functor_μ` and
  `TauCeti.CategoryTheory.Conjugate.equivalence_functor_ε`: the identity functor to the conjugate
  is strictly monoidal.
* `TauCeti.CategoryTheory.Conjugate.rightDual_of`,
  `TauCeti.CategoryTheory.Conjugate.evaluation_of` and
  `TauCeti.CategoryTheory.Conjugate.coevaluation_of`: duals in the conjugate are those of `C`.
* `TauCeti.CategoryTheory.Conjugate.reverseBraiding_eq`: conjugation commutes with reversing the
  braiding.
-/

public section

open CategoryTheory MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace TauCeti.CategoryTheory.Conjugate

variable {k : Type w} [Semiring k] (γ δ : k ≃+* k) (C : Type u₁) [Category.{v₁} C]
  [MonoidalCategory C]

instance : MonoidalCategory (Conjugate γ C) := inferInstanceAs (MonoidalCategory C)

@[simp]
theorem tensorObj_of (X Y : C) : of γ C X ⊗ of γ C Y = of γ C (X ⊗ Y) := (rfl)

@[simp]
theorem tensorUnit_eq : 𝟙_ (Conjugate γ C) = of γ C (𝟙_ C) := (rfl)

/-- The identity functor to the conjugate is monoidal, with identity tensorator and unit
morphism. -/
instance : (equivalence γ C).functor.Monoidal := inferInstanceAs (𝟭 C).Monoidal

instance : (equivalence γ C).inverse.Monoidal := inferInstanceAs (𝟭 C).Monoidal

instance : (equivalence γ C).IsMonoidal :=
  inferInstanceAs (CategoryTheory.Equivalence.refl (C := C)).IsMonoidal

@[simp]
theorem equivalence_functor_ε :
    Functor.LaxMonoidal.ε (equivalence γ C).functor = 𝟙 (𝟙_ (Conjugate γ C)) :=
  (rfl)

@[simp]
theorem equivalence_functor_μ (X Y : C) :
    Functor.LaxMonoidal.μ (equivalence γ C).functor X Y = 𝟙 (of γ C X ⊗ of γ C Y) :=
  (rfl)

@[simp]
theorem equivalence_functor_η :
    Functor.OplaxMonoidal.η (equivalence γ C).functor = 𝟙 (𝟙_ (Conjugate γ C)) :=
  (rfl)

@[simp]
theorem equivalence_functor_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (equivalence γ C).functor X Y = 𝟙 (of γ C X ⊗ of γ C Y) :=
  (rfl)

/-- The associator of the conjugate is that of `C`. -/
theorem associator_of (X Y Z : C) :
    α_ (of γ C X) (of γ C Y) (of γ C Z) = (equivalence γ C).functor.mapIso (α_ X Y Z) :=
  (rfl)

/-- The left unitor of the conjugate is that of `C`. -/
theorem leftUnitor_of (X : C) : λ_ (of γ C X) = (equivalence γ C).functor.mapIso (λ_ X) := (rfl)

/-- The right unitor of the conjugate is that of `C`. -/
theorem rightUnitor_of (X : C) : ρ_ (of γ C X) = (equivalence γ C).functor.mapIso (ρ_ X) := (rfl)

/-- The conjugate along the identity is monoidally equivalent to `C`. -/
instance : (reflEquivalence (k := k) C).functor.Monoidal := inferInstanceAs (𝟭 C).Monoidal

instance : (reflEquivalence (k := k) C).inverse.Monoidal := inferInstanceAs (𝟭 C).Monoidal

instance : (reflEquivalence (k := k) C).IsMonoidal :=
  inferInstanceAs (CategoryTheory.Equivalence.refl (C := C)).IsMonoidal

/-- Iterated conjugation is monoidally equivalent to conjugation along the composite. -/
instance : (transEquivalence γ δ C).functor.Monoidal := inferInstanceAs (𝟭 C).Monoidal

instance : (transEquivalence γ δ C).inverse.Monoidal := inferInstanceAs (𝟭 C).Monoidal

instance : (transEquivalence γ δ C).IsMonoidal :=
  inferInstanceAs (CategoryTheory.Equivalence.refl (C := C)).IsMonoidal

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

instance : MonoidalPreadditive (Conjugate γ C) := inferInstanceAs (MonoidalPreadditive C)

/-- The tensor product of the conjugate is `k`-bilinear when that of `C` is. -/
instance [Linear k C] [MonoidalLinear k C] : MonoidalLinear k (Conjugate γ C) where
  whiskerLeft_smul X _ _ r f := MonoidalLinear.whiskerLeft_smul (C := C) X (γ.symm r) f
  smul_whiskerRight r _ _ f X := MonoidalLinear.smul_whiskerRight (C := C) (γ.symm r) f X

end Linear

section Rigid

instance [RightRigidCategory C] : RightRigidCategory (Conjugate γ C) :=
  inferInstanceAs (RightRigidCategory C)

instance [LeftRigidCategory C] : LeftRigidCategory (Conjugate γ C) :=
  inferInstanceAs (LeftRigidCategory C)

instance [RigidCategory C] : RigidCategory (Conjugate γ C) := inferInstanceAs (RigidCategory C)

variable {C}

/-- The right dual of an object of the conjugate is its right dual in `C`. -/
@[simp]
theorem rightDual_of [RightRigidCategory C] (X : C) : (of γ C X)ᘁ = of γ C Xᘁ := (rfl)

/-- The evaluation of a right dual in the conjugate is that of `C`. -/
theorem evaluation_of [RightRigidCategory C] (X : C) :
    ε_ (of γ C X) (of γ C X)ᘁ = (equivalence γ C).functor.map (ε_ X Xᘁ) :=
  (rfl)

/-- The coevaluation of a right dual in the conjugate is that of `C`. -/
theorem coevaluation_of [RightRigidCategory C] (X : C) :
    η_ (of γ C X) (of γ C X)ᘁ = (equivalence γ C).functor.map (η_ X Xᘁ) :=
  (rfl)

/-- The left dual of an object of the conjugate is its left dual in `C`. -/
@[simp]
theorem leftDual_of [LeftRigidCategory C] (X : C) :
    (ᘁ(of γ C X) : Conjugate γ C) = of γ C (ᘁX : C) :=
  (rfl)

/-- The evaluation of a left dual in the conjugate is that of `C`. -/
theorem evaluation_leftDual_of [LeftRigidCategory C] (X : C) :
    ε_ (ᘁ(of γ C X) : Conjugate γ C) (of γ C X) = (equivalence γ C).functor.map (ε_ (ᘁX : C) X) :=
  (rfl)

/-- The coevaluation of a left dual in the conjugate is that of `C`. -/
theorem coevaluation_leftDual_of [LeftRigidCategory C] (X : C) :
    η_ (ᘁ(of γ C X) : Conjugate γ C) (of γ C X) = (equivalence γ C).functor.map (η_ (ᘁX : C) X) :=
  (rfl)

end Rigid

section Braided

/-- A braiding of `C` is a braiding of its conjugate. -/
instance instBraidedCategory [BraidedCategory C] : BraidedCategory (Conjugate γ C) :=
  inferInstanceAs (BraidedCategory C)

instance [SymmetricCategory C] : SymmetricCategory (Conjugate γ C) :=
  inferInstanceAs (SymmetricCategory C)

instance [BraidedCategory C] : (equivalence γ C).functor.Braided := inferInstanceAs (𝟭 C).Braided

instance [BraidedCategory C] : (equivalence γ C).inverse.Braided := inferInstanceAs (𝟭 C).Braided

variable {C}

/-- The braiding of the conjugate is that of `C`. -/
theorem braiding_of [BraidedCategory C] (X Y : C) :
    β_ (of γ C X) (of γ C Y) = (equivalence γ C).functor.mapIso (β_ X Y) :=
  (rfl)

variable (C) in
/-- Conjugation commutes with reversing the braiding: the reverse of the conjugate braiding is the
conjugate of the reverse braiding. -/
theorem reverseBraiding_eq [BraidedCategory C] :
    reverseBraiding (Conjugate γ C) = @instBraidedCategory k _ γ C _ _ (reverseBraiding C) :=
  (rfl)

end Braided

end TauCeti.CategoryTheory.Conjugate

namespace CategoryTheory

open TauCeti.CategoryTheory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace Functor

instance (F : C ⥤ D) [F.LaxMonoidal] (γ : k ≃+* k) : (F.conjugate γ).LaxMonoidal :=
  inferInstanceAs F.LaxMonoidal

instance (F : C ⥤ D) [F.OplaxMonoidal] (γ : k ≃+* k) : (F.conjugate γ).OplaxMonoidal :=
  inferInstanceAs F.OplaxMonoidal

/-- A monoidal structure on a functor is one on its conjugate. -/
instance (F : C ⥤ D) [F.Monoidal] (γ : k ≃+* k) : (F.conjugate γ).Monoidal :=
  inferInstanceAs F.Monoidal

/-- A braided structure on a functor is one on its conjugate. -/
instance [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] (γ : k ≃+* k) :
    (F.conjugate γ).Braided :=
  inferInstanceAs F.Braided

@[simp]
theorem conjugate_ε (F : C ⥤ D) [F.LaxMonoidal] (γ : k ≃+* k) :
    ε (F.conjugate γ) = (Conjugate.equivalence γ D).functor.map (ε F) :=
  (rfl)

@[simp]
theorem conjugate_μ (F : C ⥤ D) [F.LaxMonoidal] (γ : k ≃+* k) (X Y : C) :
    μ (F.conjugate γ) (Conjugate.of γ C X) (Conjugate.of γ C Y) =
      (Conjugate.equivalence γ D).functor.map (μ F X Y) :=
  (rfl)

@[simp]
theorem conjugate_η (F : C ⥤ D) [F.OplaxMonoidal] (γ : k ≃+* k) :
    η (F.conjugate γ) = (Conjugate.equivalence γ D).functor.map (η F) :=
  (rfl)

@[simp]
theorem conjugate_δ (F : C ⥤ D) [F.OplaxMonoidal] (γ : k ≃+* k) (X Y : C) :
    δ (F.conjugate γ) (Conjugate.of γ C X) (Conjugate.of γ C Y) =
      (Conjugate.equivalence γ D).functor.map (δ F X Y) :=
  (rfl)

end Functor

/-- The conjugate of a monoidal natural transformation is monoidal. -/
instance NatTrans.isMonoidal_conjugate {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (α : F ⟶ G)
    [NatTrans.IsMonoidal α] (γ : k ≃+* k) : NatTrans.IsMonoidal (α.conjugate γ) :=
  inferInstanceAs (NatTrans.IsMonoidal α)

namespace Equivalence

variable (e : C ≌ D)

instance [e.functor.Monoidal] (γ : k ≃+* k) : (e.conjugate γ).functor.Monoidal :=
  inferInstanceAs (e.functor.conjugate γ).Monoidal

instance [e.inverse.Monoidal] (γ : k ≃+* k) : (e.conjugate γ).inverse.Monoidal :=
  inferInstanceAs (e.inverse.conjugate γ).Monoidal

/-- The conjugate of a monoidal equivalence is a monoidal equivalence. -/
instance [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] (γ : k ≃+* k) :
    (e.conjugate γ).IsMonoidal :=
  inferInstanceAs e.IsMonoidal

end Equivalence

end CategoryTheory
