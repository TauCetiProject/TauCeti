/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Pretorsion

/-!
# Induction between hereditary pretorsion classes of modules

Let `f : R →+* A` be a ring homomorphism, `P` a hereditary pretorsion class of `A`-modules and `Q`
a class of `R`-modules such that the restriction along `f` of a module in `P` is in `Q`. Then
restriction `P ⥤ Q` has a right adjoint, the *induction* from `Q` to `P`. It sends `N` to the
largest submodule in `P` of `Hom_R(A, N)`, on which `A` acts by `(b • g) a = g (a * b)`.

The adjunction is Frobenius reciprocity: `R`-linear maps `M → N` out of a module in `P` are the
`A`-linear maps from `M` to the module induced from `N`, and the counit is evaluation at `1`.
Restriction preserves monomorphisms, so induction preserves injective objects. Being a right
adjoint, induction is left exact. If `Q` is also a hereditary pretorsion class, it has enough
injectives (`TauCeti.enoughInjectives_fullSubcategory`), so induction has right derived functors.
Induction is transitive along composable ring homomorphisms.

Examples are the smooth representations of a group with respect to a subgroup, and the type-1
modules over a quantum group with respect to its Borel part, where the right derived functors at
the characters of the Borel part are the quantum analogue of the cohomology of line bundles on the
flag variety.

`TauCeti.coinduction` is the functor on all `R`-modules. The functor here is its restriction to
`Q`, and its right derived functors are computed with injective objects of `Q`, which need not be
injective as `R`-modules.

## Main definitions

* `TauCeti.pretorsionRestriction f h`: restriction of scalars from `P` to `Q`.
* `TauCeti.pretorsionInduction f P Q`: induction from `Q` to `P`.
* `TauCeti.pretorsionInductionAdjunction f h`: restriction is left adjoint to induction.
* `TauCeti.pretorsionInductionComp`: induction in stages.

## Main results

* `TauCeti.pretorsionInductionAdjunction_homEquiv_symm_apply`,
  `TauCeti.pretorsionInductionAdjunction_homEquiv_apply`: Frobenius reciprocity in formulas.
* `TauCeti.preservesInjectiveObjects_pretorsionInduction`: induction preserves injective objects.
* `TauCeti.preservesFiniteLimits_pretorsionInduction`: induction is left exact.

## References

* H. H. Andersen, P. Polo, K. X. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1--59, for induction from the quantum Borel subalgebra.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3, for induction of
  representations of group schemes.
-/

public section

namespace TauCeti

open CategoryTheory Limits

universe v w u₁ u₂ u

variable {R : Type u₁} {A : Type u} [Ring R] [Ring A] (f : R →+* A)

/-! ### Restriction -/

section Restriction

variable {P : ObjectProperty (ModuleCat.{v} A)} {Q : ObjectProperty (ModuleCat.{v} R)}
  (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))

/-- Restriction of scalars along `f : R →+* A`, from a class `P` of `A`-modules to a class `Q` of
`R`-modules that contains the restrictions of the modules in `P`. -/
@[expose]
noncomputable def pretorsionRestriction : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ ModuleCat.restrictScalars f) fun M => h M.obj M.property

@[simp]
theorem pretorsionRestriction_obj_obj (M : P.FullSubcategory) :
    ((pretorsionRestriction f h).obj M).obj = (ModuleCat.restrictScalars f).obj M.obj :=
  rfl

@[simp]
theorem pretorsionRestriction_map_hom {M N : P.FullSubcategory} (g : M ⟶ N) :
    ((pretorsionRestriction f h).map g).hom = (ModuleCat.restrictScalars f).map g.hom :=
  rfl

/-- Restriction preserves monomorphisms if the inclusion of `P` in all modules does, for instance
if `P` is a hereditary pretorsion class. -/
instance [P.ι.PreservesMonomorphisms] : (pretorsionRestriction f h).PreservesMonomorphisms where
  preserves g _ := Q.ι.mono_of_mono_map
    (inferInstanceAs (Mono ((P.ι ⋙ ModuleCat.restrictScalars f).map g)))

end Restriction

/-! ### Induction and Frobenius reciprocity -/

section Induction

variable {P : ObjectProperty (ModuleCat.{max u w} A)} [IsHereditaryPretorsion P]
  {Q : ObjectProperty (ModuleCat.{max u w} R)}

variable (P Q) in
/-- The *induction* along `f : R →+* A` from a class `Q` of `R`-modules to a hereditary pretorsion
class `P` of `A`-modules: `N` is sent to the largest submodule of `Hom_R(A, N)` that is in `P`. -/
@[expose]
noncomputable def pretorsionInduction : Q.FullSubcategory ⥤ P.FullSubcategory :=
  Q.ι ⋙ coinduction.{w} f directed_quotientLeftIdeals ⋙
    ObjectProperty.ιOfLE (smoothModules_quotientLeftIdeals.{w} P).le

/-- The module induced from `N` is the largest submodule of `Hom_R(A, N)` that is in `P`. -/
@[simp]
theorem pretorsionInduction_obj_obj (N : Q.FullSubcategory) :
    ((pretorsionInduction.{w} f P Q).obj N).obj =
      ModuleCat.of A (pretorsionPart.{w} P ((ModuleCat.coextendScalars f).obj N.obj)) :=
  rfl

/-- Induction is an additive functor. -/
instance : (pretorsionInduction.{w} f P Q).Additive where
  map_add := rfl

variable (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))

/-- **Frobenius reciprocity.** Restriction from `P` to `Q` is left adjoint to induction. -/
noncomputable def pretorsionInductionAdjunction :
    pretorsionRestriction f h ⊣ pretorsionInduction.{w} f P Q :=
  (coinductionAdjunction.{w} f directed_quotientLeftIdeals).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulιOfLE (smoothModules_quotientLeftIdeals.{w} P).ge)
    Q.fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- Under Frobenius reciprocity an `A`-linear map `ψ` from `M` to the module induced from `N`
corresponds to the `R`-linear map `m ↦ ψ m 1`. -/
theorem pretorsionInductionAdjunction_homEquiv_symm_apply {M : P.FullSubcategory}
    {N : Q.FullSubcategory} (ψ : M ⟶ (pretorsionInduction.{w} f P Q).obj N) (m : M.obj) :
    (((pretorsionInductionAdjunction f h).homEquiv M N).symm ψ).hom.hom m =
      (ψ.hom.hom m).val (1 : A) :=
  coinductionAdjunction_counit_app_apply.{w} f directed_quotientLeftIdeals N.obj (ψ.hom.hom m)

/-- Under Frobenius reciprocity an `R`-linear map `φ : M → N` out of a module in `P` corresponds to
the `A`-linear map `m ↦ (a ↦ φ (a • m))`. -/
theorem pretorsionInductionAdjunction_homEquiv_apply {M : P.FullSubcategory}
    {N : Q.FullSubcategory} (φ : (pretorsionRestriction f h).obj M ⟶ N) (m : M.obj) (a : A) :
    (((pretorsionInductionAdjunction.{w} f h).homEquiv M N φ).hom.hom m).val a =
      φ.hom.hom (a • m : M.obj) :=
  coinductionAdjunction_homEquiv_apply_apply.{w} f directed_quotientLeftIdeals
    (M := (ObjectProperty.ιOfLE (smoothModules_quotientLeftIdeals.{w} P).ge).obj M) φ.hom m a

include h in
/-- Induction preserves injective objects, because its left adjoint preserves monomorphisms. -/
theorem preservesInjectiveObjects_pretorsionInduction :
    (pretorsionInduction.{w} f P Q).PreservesInjectiveObjects := by
  have := IsHereditaryPretorsion.isClosedUnderFiniteLimits.{w} P
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (pretorsionInductionAdjunction f h)

include h in
/-- Induction is left exact, because it is a right adjoint. -/
theorem preservesFiniteLimits_pretorsionInduction :
    PreservesFiniteLimits (pretorsionInduction.{w} f P Q) :=
  have : PreservesLimitsOfSize.{0, 0} (pretorsionInduction.{w} f P Q) :=
    (pretorsionInductionAdjunction f h).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

end Induction

/-! ### Induction in stages -/

section Comp

variable {S : Type u₂} [Ring S] (g : S →+* R)

/-- Restricting along `f : R →+* A` and then along `g : S →+* R` is restricting along
`f.comp g`. -/
@[expose]
noncomputable def pretorsionRestrictionComp {P : ObjectProperty (ModuleCat.{v} A)}
    {Q : ObjectProperty (ModuleCat.{v} R)} {T : ObjectProperty (ModuleCat.{v} S)}
    (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))
    (h' : ∀ M, Q M → T ((ModuleCat.restrictScalars g).obj M))
    (h'' : ∀ M, P M → T ((ModuleCat.restrictScalars (f.comp g)).obj M)) :
    pretorsionRestriction (f.comp g) h'' ≅
      pretorsionRestriction f h ⋙ pretorsionRestriction g h' :=
  NatIso.ofComponents fun M => T.isoMk ((ModuleCat.restrictScalarsComp g f).app M.obj)

/-- **Induction in stages.** Inducing along `g : S →+* R` and then along `f : R →+* A` is inducing
along `f.comp g`. -/
noncomputable def pretorsionInductionComp {P : ObjectProperty (ModuleCat.{max u₁ u w} A)}
    [IsHereditaryPretorsion P] {Q : ObjectProperty (ModuleCat.{max u₁ u w} R)}
    [IsHereditaryPretorsion Q] {T : ObjectProperty (ModuleCat.{max u₁ u w} S)}
    (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))
    (h' : ∀ M, Q M → T ((ModuleCat.restrictScalars g).obj M)) :
    pretorsionInduction.{max u w} g Q T ⋙ pretorsionInduction.{max u₁ w} f P Q ≅
      pretorsionInduction.{max u₁ w} (f.comp g) P T :=
  ((pretorsionInductionAdjunction.{max u₁ w} f h).comp
    (pretorsionInductionAdjunction.{max u w} g h')).rightAdjointUniq
      ((pretorsionInductionAdjunction.{max u₁ w} (f.comp g) fun M hM =>
          h' _ (h M hM)).ofNatIsoLeft
        (pretorsionRestrictionComp f g h h' _))

end Comp

end TauCeti
