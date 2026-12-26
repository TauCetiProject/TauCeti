/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Pretorsion.Basic
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Coinduction between hereditary pretorsion classes of modules

Let `f : R →+* A` be a ring homomorphism, `P` a hereditary pretorsion class of `A`-modules and `Q`
a class of `R`-modules such that the restriction along `f` of a module in `P` is in `Q`. Then
restriction `P ⥤ Q` has a right adjoint, the *coinduction* from `Q` to `P`. It sends `N` to the
largest submodule in `P` of `Hom_R(A, N)`, on which `A` acts by `(b • g) a = g (a * b)`. In the
representation theory of algebraic groups and of quantum groups this functor is called induction.

The adjunction is Frobenius reciprocity: `R`-linear maps `M → N` out of a module in `P` are the
`A`-linear maps from `M` to the module coinduced from `N`, and the counit is evaluation at `1`.
Restriction preserves monomorphisms, so coinduction preserves injective objects. Being a right
adjoint, coinduction is left exact. If `Q` is also a hereditary pretorsion class and `R` is small in
the universe of the modules, then `Q` has enough injectives
(`ObjectProperty.IsHereditaryPretorsionClass.enoughInjectives`), so coinduction has right derived
functors. Coinduction is transitive along composable ring homomorphisms.

Examples are the smooth representations of a group with respect to a subgroup, and the type-1
modules over a quantum group with respect to its Borel part, where the right derived functors at
the characters of the Borel part are the quantum analogue of the cohomology of line bundles on the
flag variety.

`TauCeti.coinduction` is the functor on all `R`-modules. The functor here is its restriction to
`Q`, and its right derived functors are computed with injective objects of `Q`, which need not be
injective as `R`-modules.

## Main definitions

* `TauCeti.fullSubcategoryRestrictScalars f h`: restriction of scalars from `P` to `Q`.
* `TauCeti.pretorsionCoinduction f P Q`: coinduction from `Q` to `P`.
* `TauCeti.pretorsionCoinductionAdjunction f h`: restriction is left adjoint to coinduction.
* `TauCeti.pretorsionCoinductionComp`: coinduction in stages.

## Main results

* `TauCeti.pretorsionCoinductionAdjunction_homEquiv_symm_apply`,
  `TauCeti.pretorsionCoinductionAdjunction_homEquiv_apply_apply`: Frobenius reciprocity in formulas.
* `TauCeti.preservesInjectiveObjects_pretorsionCoinduction`: coinduction preserves injective
  objects.
* `TauCeti.preservesFiniteLimits_pretorsionCoinduction`: coinduction is left exact.
* `TauCeti.pretorsionCoinductionComp_hom_app_apply`,
  `TauCeti.pretorsionCoinductionComp_inv_app_apply`: coinduction in stages in formulas.

## References

* H. H. Andersen, P. Polo, K. X. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1--59, for induction from the quantum Borel subalgebra.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3, for induction of
  representations of group schemes.
-/

public section

namespace TauCeti

open CategoryTheory Limits ObjectProperty

universe v w u₁ u₂ u

variable {R : Type u₁} {A : Type u} [Ring R] [Ring A] (f : R →+* A)

/-! ### Restriction -/

section Restriction

variable {P : ObjectProperty (ModuleCat.{v} A)} {Q : ObjectProperty (ModuleCat.{v} R)}
  (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))

/-- Restriction of scalars along `f : R →+* A`, from a class `P` of `A`-modules to a class `Q` of
`R`-modules that contains the restrictions of the modules in `P`. -/
@[expose]
noncomputable def fullSubcategoryRestrictScalars : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ ModuleCat.restrictScalars f) fun M => h M.obj M.property

@[simp]
theorem fullSubcategoryRestrictScalars_obj_obj (M : P.FullSubcategory) :
    ((fullSubcategoryRestrictScalars f h).obj M).obj = (ModuleCat.restrictScalars f).obj M.obj :=
  rfl

@[simp]
theorem fullSubcategoryRestrictScalars_map_hom {M N : P.FullSubcategory} (g : M ⟶ N) :
    ((fullSubcategoryRestrictScalars f h).map g).hom = (ModuleCat.restrictScalars f).map g.hom :=
  rfl

/-- Restriction preserves monomorphisms if the inclusion of `P` in all modules does, for instance
if `P` is a hereditary pretorsion class. -/
instance [P.ι.PreservesMonomorphisms] :
    (fullSubcategoryRestrictScalars f h).PreservesMonomorphisms where
  preserves g _ := Q.ι.mono_of_mono_map
    (inferInstanceAs (Mono ((P.ι ⋙ ModuleCat.restrictScalars f).map g)))

end Restriction

/-! ### Coinduction and Frobenius reciprocity -/

section Coinduction

variable {P : ObjectProperty (ModuleCat.{max u w} A)} [IsHereditaryPretorsionClass P]
  {Q : ObjectProperty (ModuleCat.{max u w} R)}

variable (P Q) in
/-- The *coinduction* along `f : R →+* A` from a class `Q` of `R`-modules to a hereditary pretorsion
class `P` of `A`-modules: `N` is sent to the largest submodule of `Hom_R(A, N)` that is in `P`. -/
@[expose]
noncomputable def pretorsionCoinduction : Q.FullSubcategory ⥤ P.FullSubcategory :=
  Q.ι ⋙ coinduction.{w} f directed_quotientIdeals ⋙
    ObjectProperty.ιOfLE (smoothModules_quotientIdeals.{w} P).le

/-- The module coinduced from `N` is the largest submodule of `Hom_R(A, N)` that is in `P`. -/
@[simp]
theorem pretorsionCoinduction_obj_obj (N : Q.FullSubcategory) :
    ((pretorsionCoinduction.{w} f P Q).obj N).obj =
      ModuleCat.of A (pretorsionPart.{w} P ((ModuleCat.coextendScalars f).obj N.obj)) :=
  rfl

/-- The coinduction of a linear map `φ` is postcomposition with `φ`. -/
theorem pretorsionCoinduction_map_hom_apply {N N' : Q.FullSubcategory} (φ : N ⟶ N')
    (g : pretorsionPart.{w} P ((ModuleCat.coextendScalars f).obj N.obj)) (a : A) :
    (((pretorsionCoinduction.{w} f P Q).map φ).hom.hom g).val a = φ.hom.hom (g.val a) :=
  rfl

omit [IsHereditaryPretorsionClass P] in
/-- The value at `a` of a map `g : A → N` is the value at `1` of `a • g`. -/
private theorem smul_val_one {N : ModuleCat.{max u w} R}
    (g : pretorsionPart.{w} P ((ModuleCat.coextendScalars f).obj N)) (a : A) :
    (a • g).val (1 : A) = g.val a :=
  (ModuleCat.CoextendScalars.smul_apply f N g.val a 1).trans (by rw [one_mul])

omit [IsHereditaryPretorsionClass P] in
/-- An element `g` of `Hom_R(A, N)` is `R`-linear: `g (f r * a) = r • g a`. -/
private theorem val_map_mul {N : ModuleCat.{max u w} R}
    (g : pretorsionPart.{w} P ((ModuleCat.coextendScalars f).obj N)) (r : R) (a : A) :
    g.val (f r * a) = r • g.val a :=
  -- `R` acts on `A`, the domain of `CoextendScalars.equiv f N g`, by `r • a = f r * a`.
  (ModuleCat.CoextendScalars.equiv f N g.val).map_smul r a

/-- Coinduction is an additive functor. -/
-- The coinduction of `φ` is `g ↦ φ ∘ g` (`pretorsionCoinduction_map_hom_apply`), and the sum of two
-- maps into `N'` is defined pointwise. So both sides are `g ↦ (a ↦ φ (g a) + ψ (g a))`.
instance : (pretorsionCoinduction.{w} f P Q).Additive where
  map_add := rfl

variable (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))

/-- **Frobenius reciprocity.** Restriction from `P` to `Q` is left adjoint to coinduction. -/
noncomputable def pretorsionCoinductionAdjunction :
    fullSubcategoryRestrictScalars f h ⊣ pretorsionCoinduction.{w} f P Q :=
  (coinductionAdjunction.{w} f directed_quotientIdeals).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulιOfLE (smoothModules_quotientIdeals.{w} P).ge)
    Q.fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- The unit of the coinduction adjunction sends `m` to the orbit map `a ↦ a • m`. -/
theorem pretorsionCoinductionAdjunction_unit_app_apply (M : P.FullSubcategory) (m : M.obj)
    (a : A) :
    (((pretorsionCoinductionAdjunction.{w} f h).unit.app M).hom.hom m).val a = (a • m : M.obj) :=
  -- The comparison isomorphisms in `restrictFullyFaithful` are identities, so this is the unit of
  -- `coinductionAdjunction`.
  coinductionAdjunction_unit_app_apply.{w} f directed_quotientIdeals
    ((ObjectProperty.ιOfLE (smoothModules_quotientIdeals.{w} P).ge).obj M) m a

/-- The counit of the coinduction adjunction is evaluation at `1`. -/
theorem pretorsionCoinductionAdjunction_counit_app_apply (N : Q.FullSubcategory)
    (g : pretorsionPart.{w} P ((ModuleCat.coextendScalars f).obj N.obj)) :
    ((pretorsionCoinductionAdjunction.{w} f h).counit.app N).hom.hom g = g.val (1 : A) :=
  -- As for the unit, this is the counit of `coinductionAdjunction`.
  coinductionAdjunction_counit_app_apply.{w} f directed_quotientIdeals N.obj g

/-- Under Frobenius reciprocity an `A`-linear map `ψ` from `M` to the module coinduced from `N`
corresponds to the `R`-linear map `m ↦ ψ m 1`. -/
theorem pretorsionCoinductionAdjunction_homEquiv_symm_apply {M : P.FullSubcategory}
    {N : Q.FullSubcategory} (ψ : M ⟶ (pretorsionCoinduction.{w} f P Q).obj N) (m : M.obj) :
    (((pretorsionCoinductionAdjunction f h).homEquiv M N).symm ψ).hom.hom m =
      (ψ.hom.hom m).val (1 : A) := by
  rw [Adjunction.homEquiv_counit]
  exact pretorsionCoinductionAdjunction_counit_app_apply f h N (ψ.hom.hom m)

/-- Under Frobenius reciprocity an `R`-linear map `φ : M → N` out of a module in `P` corresponds to
the `A`-linear map `m ↦ (a ↦ φ (a • m))`. -/
theorem pretorsionCoinductionAdjunction_homEquiv_apply_apply {M : P.FullSubcategory}
    {N : Q.FullSubcategory} (φ : (fullSubcategoryRestrictScalars f h).obj M ⟶ N) (m : M.obj)
    (a : A) :
    (((pretorsionCoinductionAdjunction.{w} f h).homEquiv M N φ).hom.hom m).val a =
      φ.hom.hom (a • m : M.obj) := by
  rw [Adjunction.homEquiv_unit]
  exact congrArg φ.hom.hom (pretorsionCoinductionAdjunction_unit_app_apply f h M m a)

include h in
/-- Coinduction preserves injective objects, because its left adjoint preserves monomorphisms. -/
theorem preservesInjectiveObjects_pretorsionCoinduction :
    (pretorsionCoinduction.{w} f P Q).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (pretorsionCoinductionAdjunction f h)

include h in
/-- Coinduction is left exact, because it is a right adjoint. -/
theorem preservesFiniteLimits_pretorsionCoinduction :
    PreservesFiniteLimits (pretorsionCoinduction.{w} f P Q) :=
  have : PreservesLimitsOfSize.{0, 0} (pretorsionCoinduction.{w} f P Q) :=
    (pretorsionCoinductionAdjunction f h).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

end Coinduction

/-! ### Coinduction in stages -/

section Comp

variable {S : Type u₂} [Ring S] (g : S →+* R)

/-- Restricting along `f : R →+* A` and then along `g : S →+* R` is restricting along
`f.comp g`. -/
noncomputable def fullSubcategoryRestrictScalarsComp {P : ObjectProperty (ModuleCat.{v} A)}
    {Q : ObjectProperty (ModuleCat.{v} R)} {T : ObjectProperty (ModuleCat.{v} S)}
    (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))
    (h' : ∀ M, Q M → T ((ModuleCat.restrictScalars g).obj M))
    (h'' : ∀ M, P M → T ((ModuleCat.restrictScalars (f.comp g)).obj M)) :
    fullSubcategoryRestrictScalars (f.comp g) h'' ≅
      fullSubcategoryRestrictScalars f h ⋙ fullSubcategoryRestrictScalars g h' :=
  NatIso.ofComponents fun M => T.isoMk ((ModuleCat.restrictScalarsComp g f).app M.obj)

/-- The comparison of restriction in stages is that of
`ModuleCat.restrictScalarsComp`. -/
@[simp]
theorem fullSubcategoryRestrictScalarsComp_hom_app {P : ObjectProperty (ModuleCat.{v} A)}
    {Q : ObjectProperty (ModuleCat.{v} R)} {T : ObjectProperty (ModuleCat.{v} S)}
    (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))
    (h' : ∀ M, Q M → T ((ModuleCat.restrictScalars g).obj M))
    (h'' : ∀ M, P M → T ((ModuleCat.restrictScalars (f.comp g)).obj M)) (M : P.FullSubcategory) :
    (fullSubcategoryRestrictScalarsComp f g h h' h'').hom.app M =
      ObjectProperty.homMk ((ModuleCat.restrictScalarsComp g f).hom.app M.obj) :=
  (rfl)

/-- The comparison of restriction in stages is the identity on elements. -/
theorem fullSubcategoryRestrictScalarsComp_hom_app_apply {P : ObjectProperty (ModuleCat.{v} A)}
    {Q : ObjectProperty (ModuleCat.{v} R)} {T : ObjectProperty (ModuleCat.{v} S)}
    (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))
    (h' : ∀ M, Q M → T ((ModuleCat.restrictScalars g).obj M))
    (h'' : ∀ M, P M → T ((ModuleCat.restrictScalars (f.comp g)).obj M)) (M : P.FullSubcategory)
    (m : M.obj) : ((fullSubcategoryRestrictScalarsComp f g h h' h'').hom.app M).hom.hom m = m :=
  (rfl)

/-- The inverse of the comparison of restriction in stages is that of
`ModuleCat.restrictScalarsComp`. -/
@[simp]
theorem fullSubcategoryRestrictScalarsComp_inv_app {P : ObjectProperty (ModuleCat.{v} A)}
    {Q : ObjectProperty (ModuleCat.{v} R)} {T : ObjectProperty (ModuleCat.{v} S)}
    (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))
    (h' : ∀ M, Q M → T ((ModuleCat.restrictScalars g).obj M))
    (h'' : ∀ M, P M → T ((ModuleCat.restrictScalars (f.comp g)).obj M)) (M : P.FullSubcategory) :
    (fullSubcategoryRestrictScalarsComp f g h h' h'').inv.app M =
      ObjectProperty.homMk ((ModuleCat.restrictScalarsComp g f).inv.app M.obj) :=
  (rfl)

/-- The inverse of the comparison of restriction in stages is the identity on elements. -/
theorem fullSubcategoryRestrictScalarsComp_inv_app_apply {P : ObjectProperty (ModuleCat.{v} A)}
    {Q : ObjectProperty (ModuleCat.{v} R)} {T : ObjectProperty (ModuleCat.{v} S)}
    (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))
    (h' : ∀ M, Q M → T ((ModuleCat.restrictScalars g).obj M))
    (h'' : ∀ M, P M → T ((ModuleCat.restrictScalars (f.comp g)).obj M)) (M : P.FullSubcategory)
    (m : M.obj) : ((fullSubcategoryRestrictScalarsComp f g h h' h'').inv.app M).hom.hom m = m :=
  (rfl)

variable {P : ObjectProperty (ModuleCat.{max u₁ u w} A)} [IsHereditaryPretorsionClass P]
  {Q : ObjectProperty (ModuleCat.{max u₁ u w} R)} [IsHereditaryPretorsionClass Q]
  {T : ObjectProperty (ModuleCat.{max u₁ u w} S)}
  (h : ∀ M, P M → Q ((ModuleCat.restrictScalars f).obj M))
  (h' : ∀ M, Q M → T ((ModuleCat.restrictScalars g).obj M))

/-- **Coinduction in stages.** Coinducing along `f.comp g` is coinducing along `g : S →+* R` and
then along `f : R →+* A`. -/
noncomputable def pretorsionCoinductionComp :
    pretorsionCoinduction.{max u₁ w} (f.comp g) P T ≅
      pretorsionCoinduction.{max u w} g Q T ⋙ pretorsionCoinduction.{max u₁ w} f P Q :=
  (conjugateIsoEquiv ((pretorsionCoinductionAdjunction.{max u₁ w} f h).comp
      (pretorsionCoinductionAdjunction.{max u w} g h'))
    (pretorsionCoinductionAdjunction.{max u₁ w} (f.comp g) fun M hM => h' _ (h M hM))
    (fullSubcategoryRestrictScalarsComp f g h h' _)).symm

private theorem pretorsionCoinductionComp_inv_app_apply_one (N : T.FullSubcategory)
    (G : pretorsionPart.{max u₁ w} P ((ModuleCat.coextendScalars f).obj
      ((pretorsionCoinduction.{max u w} g Q T).obj N).obj)) :
    (((pretorsionCoinductionComp.{w} f g h h').inv.app N).hom.hom G).val (1 : A) =
      (G.val (1 : A)).val (1 : R) := by
  -- Both sides are values of counits, and the comparison of right adjoints respects these.
  have key := conjugateEquiv_counit ((pretorsionCoinductionAdjunction.{max u₁ w} f h).comp
      (pretorsionCoinductionAdjunction.{max u w} g h'))
    (pretorsionCoinductionAdjunction.{max u₁ w} (f.comp g) fun M hM => h' _ (h M hM))
    (fullSubcategoryRestrictScalarsComp f g h h' _).hom N
  rw [Adjunction.comp_counit_app] at key
  -- Evaluate `key` at `G`. A composite of morphisms is evaluated by definition, restriction does
  -- not change the underlying map of a morphism, and the comparison of restriction in stages is the
  -- identity on elements by definition.
  refine (pretorsionCoinductionAdjunction_counit_app_apply.{max u₁ w} (f.comp g)
    (fun M hM => h' _ (h M hM)) N _).symm.trans ((congrArg (fun φ => φ.hom.hom G) key).trans ?_)
  refine (pretorsionCoinductionAdjunction_counit_app_apply.{max u w} g h' N _).trans ?_
  exact congrArg (fun x : pretorsionPart.{max u w} Q ((ModuleCat.coextendScalars g).obj N.obj) =>
    x.val (1 : R)) (pretorsionCoinductionAdjunction_counit_app_apply.{max u₁ w} f h _ G)

/-- The inverse of coinduction in stages sends `G`, a map from `A` to the maps
`R → N`, to `a ↦ (G a) 1`. -/
theorem pretorsionCoinductionComp_inv_app_apply (N : T.FullSubcategory)
    (G : pretorsionPart.{max u₁ w} P ((ModuleCat.coextendScalars f).obj
      ((pretorsionCoinduction.{max u w} g Q T).obj N).obj)) (a : A) :
    (((pretorsionCoinductionComp.{w} f g h h').inv.app N).hom.hom G).val a =
      (G.val a).val (1 : R) := by
  have key := pretorsionCoinductionComp_inv_app_apply_one f g h h' N (a • G)
  have hsmul := map_smul ((pretorsionCoinductionComp.{w} f g h h').inv.app N).hom.hom a G
  refine (smul_val_one.{max u₁ w} (f.comp g) _ a).symm.trans (Eq.trans ?_ (key.trans ?_))
  · exact congrArg (fun x : pretorsionPart.{max u₁ w} P ((ModuleCat.coextendScalars
      (f.comp g)).obj N.obj) => x.val (1 : A)) hsmul.symm
  · exact congrArg (fun x : pretorsionPart.{max u w} Q ((ModuleCat.coextendScalars g).obj
      N.obj) => x.val (1 : R)) (smul_val_one.{max u₁ w} f G a)

/-- Coinduction in stages sends `F : A → N` to `a ↦ (r ↦ F (f r * a))`. -/
theorem pretorsionCoinductionComp_hom_app_apply (N : T.FullSubcategory)
    (F : pretorsionPart.{max u₁ w} P ((ModuleCat.coextendScalars (f.comp g)).obj N.obj)) (a : A)
    (r : R) :
    ((((pretorsionCoinductionComp.{w} f g h h').hom.app N).hom.hom F).val a).val r =
      F.val (f r * a) := by
  let G : pretorsionPart.{max u₁ w} P ((ModuleCat.coextendScalars f).obj
      ((pretorsionCoinduction.{max u w} g Q T).obj N).obj) :=
    ((pretorsionCoinductionComp.{w} f g h h').hom.app N).hom.hom F
  have hG : ((pretorsionCoinductionComp.{w} f g h h').inv.app N).hom.hom G = F :=
    congrArg (fun φ => φ.hom.hom F) ((pretorsionCoinductionComp.{w} f g h h').hom_inv_id_app N)
  -- `G` is `R`-linear, so `(G a) r = (r • G a) 1 = (G (f r * a)) 1`.
  have h1 := pretorsionCoinductionComp_inv_app_apply f g h h' N G (f r * a)
  rw [hG, val_map_mul] at h1
  exact (smul_val_one.{max u w} g _ r).symm.trans h1.symm

end Comp

end TauCeti
