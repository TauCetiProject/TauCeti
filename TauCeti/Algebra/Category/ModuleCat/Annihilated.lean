/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.CategoryTheory.ObjectProperty.KilledBy
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.IdempotentFG
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.Limits
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Modules annihilated by a set of scalars

For a ring `R` and any set `s : Set R`, modules annihilated by every scalar in `s` are closed
under limits and colimits of any shape (`Set.isClosedUnderLimitsOfShape_isTorsionBySet` and
`Set.isClosedUnderColimitsOfShape_isTorsionBySet`). Both these proofs and the
closure proofs for `TauCeti.centralCharacterModules` compare two scalar actions. For modules
annihilated by `s`, the second scalar is zero.

Modules annihilated by an ideal are also closed under submodules and quotients.

If `I` is the kernel of a surjective ring homomorphism `f : R →+* S`, these are the modules
isomorphic to an `S`-module with scalars restricted along `f` (`RingHom.essImage_restrictScalars`).

For an idempotent ideal `I` of a ring `R`, modules annihilated by `I` form a
Serre class. This supplies the Serre class of almost zero modules used to construct the
almost category. No flatness assumption on `I` or its tensor square is needed.

For a commutative ring, idempotence is necessary: closure under extensions, applied to the
kernel sequence of `R / I² → R / I`, forces `I` to annihilate `R / I²`, hence `I ⊆ I²`.
Thus, for `R`-modules in the universe of `R`, annihilation by an ideal of a commutative ring
is a Serre property exactly for idempotent ideals.

Over a domain the only idempotent principal ideals are `0` and `R`, so annihilation by a single
element `a` is a Serre property exactly when `a` is zero or a unit. For `R = ℤ`: abelian groups
killed by a fixed integer `n` form a Serre class only for `n ∈ {0, 1, -1}`. In particular, for
`d ≥ 2` and `m ≥ 1`, the groups killed by `dᵐ` are not closed under extensions (`ℤ/d²ᵐ` is an
extension of `ℤ/dᵐ` by itself), whereas the groups killed by some power of `d` are a Serre class.

A natural number `e` kills a module in the categorical sense of
`CategoryTheory.ObjectProperty.isKilledBy`, `e • 𝟙 M = 0`, exactly when it annihilates every
element (`ModuleCat.prop_isKilledBy_iff`).

## References

* O. Gabber and L. Ramero, *Almost ring theory*, §2.2, (2.2.2).
* P. Scholze, *Perfectoid spaces*, §4, Lemma 4.2.
-/

public section

universe u v

open CategoryTheory

namespace Set

/-- A limit of modules annihilated by a set of scalars is annihilated by that set. -/
theorem isClosedUnderLimitsOfShape_isTorsionBySet {R : Type u} [Ring R] (s : Set R)
    (J : Type*) [Category* J] :
    ObjectProperty.IsClosedUnderLimitsOfShape
      (fun M : ModuleCat.{v} R ↦ Module.IsTorsionBySet R M s) J where
  limitsOfShape_le := by
    rintro M ⟨h⟩ y r
    simpa only [zero_smul] using TauCeti.ModuleCat.smul_eq_smul_of_isLimit h.isLimit
      (a := (r : R)) (b := 0) (fun j x ↦ by
        simpa only [zero_smul] using h.prop_diag_obj j (x := x) (a := r)) y

/-- A colimit of modules annihilated by a set of scalars is annihilated by that set. -/
theorem isClosedUnderColimitsOfShape_isTorsionBySet {R : Type u} [Ring R] (s : Set R)
    (J : Type*) [Category* J] :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (fun M : ModuleCat.{v} R ↦ Module.IsTorsionBySet R M s) J where
  colimitsOfShape_le := by
    rintro M ⟨h⟩ y r
    simpa only [zero_smul] using TauCeti.ModuleCat.smul_eq_smul_of_isColimit h.isColimit
      (a := (r : R)) (b := 0) (fun j x ↦ by
        simpa only [zero_smul] using h.prop_diag_obj j (x := x) (a := r)) y

end Set

namespace Ideal

/-- Submodules of modules annihilated by an ideal are annihilated by it. -/
theorem isClosedUnderSubobjects_isTorsionBySet {R : Type u} [Ring R] (I : Ideal R) :
    ObjectProperty.IsClosedUnderSubobjects
      (fun M : ModuleCat.{v} R ↦ Module.IsTorsionBySet R M (I : Set R)) where
  prop_of_mono {M N} f hf hN := by
    rw [Module.isTorsionBySet_iff_subset_annihilator] at hN ⊢
    exact hN.trans (f.hom.annihilator_le_of_injective (ModuleCat.mono_iff_injective f |>.mp hf))

/-- Quotients of modules annihilated by an ideal are annihilated by it. -/
theorem isClosedUnderQuotients_isTorsionBySet {R : Type u} [Ring R] (I : Ideal R) :
    ObjectProperty.IsClosedUnderQuotients
      (fun M : ModuleCat.{v} R ↦ Module.IsTorsionBySet R M (I : Set R)) where
  prop_of_epi {M N} f hf hM := by
    rw [Module.isTorsionBySet_iff_subset_annihilator] at hM ⊢
    exact hM.trans (f.hom.annihilator_le_of_surjective (ModuleCat.epi_iff_surjective f |>.mp hf))

/-- Modules killed by an idempotent ideal form a Serre class, in any module universe. -/
theorem isSerreClass_isTorsionBySet {R : Type u} [Ring R] (I : Ideal R)
    (hI : IsIdempotentElem I) :
    ObjectProperty.IsSerreClass
      (fun M : ModuleCat.{v} R ↦ Module.IsTorsionBySet R M (I : Set R)) where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    fun _ _ ↦ Subsingleton.elim _ _⟩
  toIsClosedUnderSubobjects := I.isClosedUnderSubobjects_isTorsionBySet
  toIsClosedUnderQuotients := I.isClosedUnderQuotients_isTorsionBySet
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [Module.isTorsionBySet_iff_subset_annihilator]
    rw [← hI.eq]
    refine mul_le.mpr fun a ha b hb ↦ Module.mem_annihilator.mpr fun x ↦ ?_
    obtain ⟨y, hy⟩ := S.moduleCat_exact_iff.mp hS.exact (b • x) (by
      rw [map_smul]
      exact h₃ (a := ⟨b, hb⟩))
    rw [mul_smul, ← hy, ← map_smul, h₁ (a := ⟨a, ha⟩), map_zero]

variable {R : Type u} [CommRing R]

/-- If modules in the universe of `R` killed by `I` are closed under extensions,
then `I` is idempotent. -/
theorem isIdempotentElem_of_isClosedUnderExtensions_isTorsionBySet (I : Ideal R)
    (h : ObjectProperty.IsClosedUnderExtensions
      (fun M : ModuleCat.{u} R ↦ Module.IsTorsionBySet R M (I : Set R))) : IsIdempotentElem I := by
  let f := (Quotient.factorₐ R (mul_le_left : I * I ≤ I)).toLinearMap
  have hf (r : R) : f (Quotient.mk (I * I) r) = Quotient.mk I r :=
    Quotient.factorₐ_apply_mk R (mul_le_left : I * I ≤ I) r
  have hker : Module.IsTorsionBySet R (LinearMap.ker f) (I : Set R) := by
    intro x a
    apply Subtype.ext
    obtain ⟨r, hr⟩ := Quotient.mk_surjective (x : R ⧸ (I * I))
    have hrI : r ∈ I := Quotient.eq_zero_iff_mem.mp (by
      rw [← hf, hr]
      exact x.property)
    simpa [← hr, Algebra.smul_def] using
      (Quotient.eq_zero_iff_mem.mpr (mul_mem_mul a.property hrI))
  have hquot : Module.IsTorsionBySet R (R ⧸ I) (I : Set R) :=
    (Module.isTorsionBySet_quotient_iff I (I : Set R)).mpr fun r a ha ↦ I.mul_mem_right r ha
  have hmid : Module.IsTorsionBySet R (R ⧸ (I * I)) (I : Set R) :=
    h.prop_X₂_of_shortExact
      (LinearMap.shortExact_shortComplexKer (f := f)
        (Quotient.factor_surjective (mul_le_left : I * I ≤ I))) hker hquot
  exact (mul_le_left.antisymm fun r hr ↦ Quotient.eq_zero_iff_mem.mp (by
    simpa [Algebra.smul_def] using
      (hmid (x := Quotient.mk (I * I) 1) (a := ⟨r, hr⟩))) : I * I = I)

/-- Modules in the universe of `R` annihilated by `I` form a Serre class exactly when
`I` is idempotent. -/
theorem isSerreClass_isTorsionBySet_iff (I : Ideal R) :
    ObjectProperty.IsSerreClass
      (fun M : ModuleCat.{u} R ↦ Module.IsTorsionBySet R M (I : Set R)) ↔
      IsIdempotentElem I :=
  ⟨fun h ↦ I.isIdempotentElem_of_isClosedUnderExtensions_isTorsionBySet
    h.toIsClosedUnderExtensions, I.isSerreClass_isTorsionBySet⟩

end Ideal

/-- An `S`-module with scalars restricted along `f : R →+* S` is annihilated by the kernel of
`f`. -/
theorem RingHom.isTorsionBySet_ker_of_essImage_restrictScalars {R : Type*} {S : Type*} [Ring R]
    [Ring S] (f : R →+* S) {M : ModuleCat.{v} R}
    (hM : (ModuleCat.restrictScalars.{v} f).essImage M) :
    Module.IsTorsionBySet R M (RingHom.ker f : Set R) := by
  obtain ⟨N, ⟨e⟩⟩ := hM
  intro m r
  apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  rw [map_smul, map_zero, ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero r.property]

/-- Let `f : R →+* S` be surjective. An `R`-module is isomorphic to an `S`-module with scalars
restricted along `f` exactly when it is annihilated by the kernel of `f`. -/
theorem RingHom.essImage_restrictScalars {R : Type*} {S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    (ModuleCat.restrictScalars.{v} f).essImage =
      fun M : ModuleCat.{v} R ↦ Module.IsTorsionBySet R M (RingHom.ker f : Set R) := by
  ext M
  refine ⟨f.isTorsionBySet_ker_of_essImage_restrictScalars, fun hM ↦ ?_⟩
  -- The action of `R` on `M` factors through `f`.
  let g : S →+* AddMonoid.End M := f.liftOfSurjective hf ⟨Module.toAddMonoidEnd R M, fun r hr ↦
    RingHom.mem_ker.mpr (AddMonoidHom.ext fun m ↦ hM (x := m) (a := ⟨r, hr⟩))⟩
  have hg (r : R) (m : M) : g (f r) m = r • m :=
    DFunLike.congr_fun (f.liftOfSurjective_comp_apply hf _ r) m
  let := Module.compHom M g
  exact ⟨ModuleCat.of S M,
    ⟨f.restrictScalarsIsoOfAddEquiv (Z := .of S M) (AddEquiv.refl M) hg⟩⟩

namespace ModuleCat

/-- A natural number `e` kills a module, as an object of `ModuleCat R`, exactly when it annihilates
every element. -/
theorem prop_isKilledBy_iff {R : Type u} [Ring R] (e : ℕ) (M : ModuleCat.{v} R) :
    ObjectProperty.isKilledBy (ModuleCat.{v} R) e M ↔ ∀ x : M, e • x = 0 := by
  rw [ObjectProperty.prop_isKilledBy_iff]
  refine ⟨fun h x ↦ by simpa using congr(($h).hom x), fun h ↦ ?_⟩
  ext x
  simpa using h x

end ModuleCat

namespace TauCeti

/-- Over a domain, modules in the universe of `R` killed by a single element `a` form a Serre
class exactly when `a` is zero or a unit. -/
theorem isSerreClass_isTorsionBy_iff {R : Type u} [CommRing R] [IsDomain R] (a : R) :
    ObjectProperty.IsSerreClass (fun M : ModuleCat.{u} R ↦ Module.IsTorsionBy R M a) ↔
      a = 0 ∨ IsUnit a := by
  simp_rw [← Module.isTorsionBySet_span_singleton_iff]
  rw [(Ideal.span {a}).isSerreClass_isTorsionBySet_iff,
    Ideal.isIdempotentElem_iff_eq_bot_or_top _ (Submodule.fg_span_singleton a),
    Ideal.span_singleton_eq_bot, Ideal.span_singleton_eq_top]

end TauCeti
