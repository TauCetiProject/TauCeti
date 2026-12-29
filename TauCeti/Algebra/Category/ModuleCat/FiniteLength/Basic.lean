/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.Quotient
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.CategoryTheory.ObjectProperty.Retract
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Finite-length modules

An object property holding on zero and simple modules and closed under short exact extensions
holds on every finite-length module. This packages composition-series induction in `ModuleCat`.

The finite-length modules form the object property `ModuleCat.isFiniteLength R`, closed under
subobjects (hence retracts and isomorphisms), extensions and finite products.
Over a left Artinian ring it is
the property of being finitely generated (`ModuleCat.isFiniteLength_eq_isFG`). For an algebra `B`
over a commutative ring `R`, the `B`-modules of finite length over `R` are the inverse image of
`ModuleCat.isFiniteLength R` under restriction of scalars
(`ModuleCat.isFiniteLength_inverseImage_restrictScalars_iff`).

The modules of a given length `n : ℕ` form the object property `ModuleCat.hasLength R n`, closed
under isomorphisms. A module has at most one length (`ModuleCat.hasLength.unique`), and the modules
of length zero are the zero modules (`ModuleCat.hasLength_zero_iff`).
-/

public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type v} [Ring R]

/-- Prove a property of a finite-length module by removing one simple quotient at a time.
Only the kernel needs to satisfy the induction hypothesis. -/
theorem induction_on_simple_quotient (X : ModuleCat.{u} R) (hX : IsFiniteLength R X)
    (P : ObjectProperty (ModuleCat.{u} R))
    (hzero : ∀ M, IsZero M → P M)
    (step : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact → Simple S.X₃ → P S.X₁ → P S.X₂) :
    P X := by
  suffices key : ∀ (M : Type u) [AddCommGroup M] [Module R M], IsFiniteLength R M →
      P (ModuleCat.of R M) from key X hX
  intro M _ _ hM
  induction hM with
  | of_subsingleton => exact hzero _ (ModuleCat.isZero_of_subsingleton _)
  | @of_simple_quotient M _ _ L _ _ ih =>
    exact step _ L.shortExact_quotientShortComplex inferInstance ih

/-- An extension-closed property holding on zero and simple modules holds on every
finite-length module. -/
theorem prop_of_isFiniteLength (X : ModuleCat.{u} R) (hX : IsFiniteLength R X)
    (P : ObjectProperty (ModuleCat.{u} R))
    (hzero : ∀ M : ModuleCat.{u} R, IsZero M → P M)
    (hsimple : ∀ M : ModuleCat.{u} R, IsSimpleModule R M → P M)
    (hext : ∀ {S : ShortComplex (ModuleCat.{u} R)}, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂) :
    P X :=
  X.induction_on_simple_quotient hX P hzero fun S hS hs h₁ ↦
    hext hS h₁ (hsimple _ ((simple_iff_isSimpleModule' S.X₃).mp hs))

variable (R) in
/-- The finite-length modules, as a property of objects of `ModuleCat R`. -/
def isFiniteLength : ObjectProperty (ModuleCat.{u} R) := fun M ↦ IsFiniteLength R M

@[simp]
theorem isFiniteLength_iff (M : ModuleCat.{u} R) : isFiniteLength R M ↔ IsFiniteLength R M :=
  Iff.rfl

instance : (isFiniteLength.{u} R).IsClosedUnderSubobjects where
  prop_of_mono f _ h :=
    IsFiniteLength.of_injective h ((ModuleCat.mono_iff_injective f).1 inferInstance)

instance : (isFiniteLength.{u} R).ContainsZero where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    IsFiniteLength.of_subsingleton⟩

instance : (isFiniteLength.{u} R).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h₁
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h₃
    have he := hS.exact.moduleCat_range_eq_ker
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
      ⟨isNoetherian_of_range_eq_ker S.f.hom S.g.hom he,
        isArtinian_of_range_eq_ker S.f.hom S.g.hom he⟩

instance : (isFiniteLength.{u} R).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN ↦ by
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hM
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hN
    let e := (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm
    exact isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨isNoetherian_of_linearEquiv e, isArtinian_of_linearEquiv e⟩

instance : (isFiniteLength.{u} R).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

open TauCeti in
/-- Over a left Artinian ring, a module is finitely generated exactly when it has finite length. -/
theorem isFiniteLength_eq_isFG [IsArtinianRing R] :
    isFiniteLength.{u} R = ModuleCat.isFG.{u} R :=
  funext fun M ↦ propext <| by
    rw [isFiniteLength_iff, ModuleCat.isFG_iff]
    refine ⟨fun h ↦ ?_, fun _ ↦ isFiniteLength_of_finite R M⟩
    have := (isFiniteLength_iff_isNoetherian_isArtinian.1 h).1
    infer_instance

section HasLength

variable (R) in
/-- The property of an `R`-module of having length `n`, for a natural number `n`. -/
def hasLength (n : ℕ) : ObjectProperty (ModuleCat.{u} R) := fun M ↦ Module.length R M = n

/-- A module has length `n` in the sense of `ModuleCat.hasLength` exactly when its `Module.length`
is `n`. -/
@[simp]
theorem hasLength_iff {n : ℕ} {M : ModuleCat.{u} R} : hasLength R n M ↔ Module.length R M = n :=
  Iff.rfl

instance (n : ℕ) : (hasLength.{u} R n).IsClosedUnderIsomorphisms where
  of_iso e h := e.toLinearEquiv.length_eq.symm.trans h

/-- A module has at most one length. -/
theorem hasLength.unique {m n : ℕ} {M : ModuleCat.{u} R} (hm : hasLength R m M)
    (hn : hasLength R n M) : m = n := by
  exact_mod_cast (hasLength_iff.mp hm).symm.trans (hasLength_iff.mp hn)

/-- The modules of length zero are the zero modules. -/
theorem hasLength_zero_iff {M : ModuleCat.{u} R} : hasLength R 0 M ↔ IsZero M := by
  rw [hasLength_iff, Nat.cast_zero, Module.length_eq_zero_iff, isZero_iff_subsingleton]

end HasLength

section Algebra

attribute [local instance] moduleOfAlgebra

/-- A module over an `R`-algebra lies in the inverse image of the modules of finite length over `R`
exactly when it has finite length over `R`. -/
theorem isFiniteLength_inverseImage_restrictScalars_iff {R : Type*} [CommRing R] {B : Type*}
    [Ring B] [Algebra R B] (M : ModuleCat.{u} B) :
    (isFiniteLength.{u} R).inverseImage (restrictScalars.{u} (algebraMap R B)) M ↔
      IsFiniteLength R M := by
  rw [ObjectProperty.prop_inverseImage_iff, isFiniteLength_iff]
  -- `(restrictScalars (algebraMap R B)).obj M` has the same carrier as `M`, and its `R`-action
  -- `r • m = algebraMap R B r • m` is by definition the one of `ModuleCat.moduleOfAlgebra`
  -- (`Module.restrictScalars R B M`), so the two `IsFiniteLength R` statements agree.
  rfl

end Algebra

end ModuleCat
