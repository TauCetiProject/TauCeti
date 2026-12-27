/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Algebra.Category.ModuleCat.Subobject
public import TauCeti.CategoryTheory.Subobject.Functor
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Basic
import Mathlib.CategoryTheory.Abelian.FreydMitchell
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Primitive

/-!
# The monodromy filtration in an abelian category

Let `N` be a nilpotent endomorphism of an object `X` of an abelian category, and let `c` be an
integer. There is a unique finite increasing filtration `M` of `X` by subobjects with
`N (M i) ⊆ M (i - 2)` for which each power `N ^ r` induces an isomorphism from the graded piece of
degree `c + r` to the one of degree `c - r`. This is the monodromy filtration of `N` centred at
`c`. It is given by the kernel-image formula
`M (c + a) = ∑_{j ≥ 0} ker N ^ (j + a + 1) ⊓ im N ^ j`, and `N` is strict for it:
`N (M (i + 2)) = im N ⊓ M i`.

For modules this is `Module.End.IsMonodromyFiltration`. The general case follows, because a faithful
exact functor to a category of modules, which exists by the Freyd-Mitchell theorem, reflects all
the identities of subobjects in question.

## Main definitions and results

* `CategoryTheory.End.IsMonodromyFiltration`: monodromy filtrations of an endomorphism.
* `CategoryTheory.End.monodromyFiltration`: the kernel-image formula.
* `CategoryTheory.End.monodromyFiltration_le_iff`: for a nilpotent endomorphism, a step is the
  smallest subobject containing the terms `ker N ^ (i + 1) ⊓ im N ^ j` of its degree.
* `CategoryTheory.End.isMonodromyFiltration_iff`: for a nilpotent endomorphism, the monodromy
  filtration centred at `c` exists and is unique, and is given by the kernel-image formula.
* `CategoryTheory.End.IsMonodromyFiltration.exists_obj_add_two`: strictness.
* `CategoryTheory.End.isMonodromyFiltration_iff_module`: the comparison with modules along a
  faithful exact functor.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.End

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C} (N : End X)

/-- `M` is a monodromy filtration of `N` centred at `c`: a finite increasing filtration, lowered by
two steps by `N`, such that for every `r ≥ 0` the map `gr_{c + r} → gr_{c - r}` induced by `N ^ r`
is an isomorphism. Surjectivity is the equality `exists_pow_sup` and injectivity the equality
`inf_pullback_pow`. -/
structure IsMonodromyFiltration (c : ℤ) (M : ℤ → Subobject X) : Prop where
  /-- The filtration is increasing. -/
  monotone : Monotone M
  /-- The filtration vanishes from some step down. -/
  exists_eq_bot : ∃ a, M a = ⊥
  /-- The filtration is everything from some step up. -/
  exists_eq_top : ∃ b, M b = ⊤
  /-- The endomorphism `N` lowers the filtration by two steps. -/
  exists_le (i : ℤ) : (Subobject.exists N.asHom).obj (M i) ≤ M (i - 2)
  /-- The map `gr_{c + r} → gr_{c - r}` induced by `N ^ r` is an epimorphism. -/
  exists_pow_sup (r : ℕ) :
    (Subobject.exists (N ^ r).asHom).obj (M (c + r)) ⊔ M (c - r - 1) = M (c - r)
  /-- The map `gr_{c + r} → gr_{c - r}` induced by `N ^ r` is a monomorphism. -/
  inf_pullback_pow (r : ℕ) :
    M (c + r) ⊓ (Subobject.pullback (N ^ r).asHom).obj (M (c - r - 1)) = M (c + r - 1)

/-- The monodromy filtration of a nilpotent endomorphism `N`, centred at `0`, given by the
kernel-image formula `M a = ∑_j ker N ^ (j + a + 1) ⊓ im N ^ j`. The sum is over the `j` below the
nilpotency class of `N`, and the terms with `j + a < 0` vanish. -/
noncomputable def monodromyFiltration (a : ℤ) : Subobject X :=
  (Finset.range (nilpotencyClass N)).sup fun j ↦
    kernelSubobject (N ^ (j + a + 1).toNat).asHom ⊓ imageSubobject (N ^ j).asHom

/-- The kernel-image formula defining the monodromy filtration. -/
theorem monodromyFiltration_def (a : ℤ) :
    N.monodromyFiltration a = (Finset.range (nilpotencyClass N)).sup fun j ↦
      kernelSubobject (N ^ (j + a + 1).toNat).asHom ⊓ imageSubobject (N ^ j).asHom := by
  rw [monodromyFiltration]

section Module

variable {R : Type u'} [Ring R] (F : C ⥤ ModuleCat.{v'} R) [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- If `N ^ d = 0`, an exact functor to modules sends the kernel-image formula with the terms
`j < d` to the monodromy filtration of the induced linear map. -/
private theorem subobjectModule_mapSubobject_finset_sup {d : ℕ} (hd : N ^ d = 0) (a : ℤ) :
    (F.obj X).subobjectModule (F.mapSubobject X ((Finset.range d).sup fun j ↦
      kernelSubobject (N ^ (j + a + 1).toNat).asHom ⊓ imageSubobject (N ^ j).asHom)) =
      Module.End.monodromyFiltration (F.map N.asHom).hom a := by
  have h : (F.map N.asHom).hom ^ d = 0 := by
    rw [← F.hom_map_asHom_pow, hd, End.zero_asHom, F.map_zero, ModuleCat.hom_zero]
  rw [Module.End.monodromyFiltration_eq_finset_sup _ h, F.mapSubobject_finset_sup, map_finset_sup]
  -- `imageSubobject` abbreviates a `Subobject.mk`, so `mapSubobject_mk` would hide the image.
  simp [Function.comp_def, F.mapSubobject_inf, F.mapSubobject_imageSubobject,
    -Functor.mapSubobject_mk]

/-- An exact functor to modules sends the monodromy filtration of a nilpotent endomorphism to the
monodromy filtration of the induced linear map. -/
theorem subobjectModule_mapSubobject_monodromyFiltration (hN : IsNilpotent N) (a : ℤ) :
    (F.obj X).subobjectModule (F.mapSubobject X (N.monodromyFiltration a)) =
      Module.End.monodromyFiltration (F.map N.asHom).hom a := by
  rw [monodromyFiltration_def,
    subobjectModule_mapSubobject_finset_sup N F (pow_nilpotencyClass hN)]

/-- Monodromy filtrations can be recognized after a faithful exact functor to modules. -/
theorem isMonodromyFiltration_iff_module [F.Faithful] {c : ℤ} {M : ℤ → Subobject X} :
    N.IsMonodromyFiltration c M ↔ Module.End.IsMonodromyFiltration (F.map N.asHom).hom c
      fun i ↦ (F.obj X).subobjectModule (F.mapSubobject X (M i)) := by
  have hinj : Function.Injective fun B ↦ (F.obj X).subobjectModule (F.mapSubobject X B) :=
    (F.obj X).subobjectModule.injective.comp F.mapSubobject_injective
  refine ⟨fun h ↦ ⟨fun i j hij ↦ by simpa using h.monotone hij, ?_, ?_, fun i ↦ ?_, fun r ↦ ?_,
    fun r ↦ ?_⟩, fun h ↦ ⟨fun i j hij ↦ by simpa using h.monotone hij, ?_, ?_, fun i ↦ ?_,
    fun r ↦ hinj ?_, fun r ↦ hinj ?_⟩⟩
  · exact h.exists_eq_bot.imp fun a ha ↦ by simp [ha]
  · exact h.exists_eq_top.imp fun a ha ↦ by simp [ha]
  · rw [← ModuleCat.subobjectModule_exists, ← F.mapSubobject_exists, OrderIso.le_iff_le,
      F.mapSubobject_le_iff_le]
    exact h.exists_le i
  · simpa [F.mapSubobject_sup, F.mapSubobject_exists] using
      congrArg (fun B ↦ (F.obj X).subobjectModule (F.mapSubobject X B)) (h.exists_pow_sup r)
  · simpa [F.mapSubobject_inf, F.mapSubobject_pullback] using
      congrArg (fun B ↦ (F.obj X).subobjectModule (F.mapSubobject X B)) (h.inf_pullback_pow r)
  · exact h.exists_eq_bot.imp fun a ha ↦ hinj (by simpa using ha)
  · exact h.exists_eq_top.imp fun a ha ↦ hinj (by simpa using ha)
  · rw [← F.mapSubobject_le_iff_le, ← OrderIso.le_iff_le (F.obj X).subobjectModule,
      F.mapSubobject_exists, ModuleCat.subobjectModule_exists]
    exact h.map_le i
  · simpa [F.mapSubobject_sup, F.mapSubobject_exists] using h.map_pow_sup r
  · simpa [F.mapSubobject_inf, F.mapSubobject_pullback] using h.inf_comap_pow r

end Module

variable {N} {c : ℤ} {M : ℤ → Subobject X}

/-- If `N ^ d = 0`, the step `a` of the monodromy filtration is the finite supremum of
`ker N ^ (j + a + 1) ⊓ im N ^ j` over `j < d`. The terms with `j + a < 0` vanish. -/
theorem monodromyFiltration_eq_finset_sup {d : ℕ} (hd : N ^ d = 0) (a : ℤ) :
    N.monodromyFiltration a = (Finset.range d).sup fun j ↦
      kernelSubobject (N ^ (j + a + 1).toNat).asHom ⊓ imageSubobject (N ^ j).asHom := by
  obtain ⟨R, _, F, _, _, _, _⟩ := Abelian.freyd_mitchell C
  refine F.mapSubobject_injective ((F.obj X).subobjectModule.injective ?_)
  rw [subobjectModule_mapSubobject_monodromyFiltration N F ⟨d, hd⟩,
    subobjectModule_mapSubobject_finset_sup N F hd]

/-- For `N` nilpotent, the step `a` of the monodromy filtration is the smallest subobject containing
each `ker N ^ (i + 1) ⊓ im N ^ j` with `i - j = a`. -/
theorem monodromyFiltration_le_iff (hN : IsNilpotent N) {a : ℤ} {B : Subobject X} :
    N.monodromyFiltration a ≤ B ↔ ∀ i j : ℕ, (i : ℤ) - j = a →
      kernelSubobject (N ^ (i + 1)).asHom ⊓ imageSubobject (N ^ j).asHom ≤ B := by
  obtain ⟨R, _, F, _, _, _, _⟩ := Abelian.freyd_mitchell C
  have key (A : Subobject X) : A ≤ B ↔ (F.obj X).subobjectModule (F.mapSubobject X A) ≤
      (F.obj X).subobjectModule (F.mapSubobject X B) := by simp
  simp only [key, subobjectModule_mapSubobject_monodromyFiltration N F hN,
    Module.End.monodromyFiltration_le_iff]
  simp

/-- For `N` nilpotent, the term `ker N ^ (i + 1) ⊓ im N ^ j` lies in every step `a ≥ i - j` of the
monodromy filtration. -/
theorem kernelSubobject_pow_inf_imageSubobject_pow_le_monodromyFiltration (hN : IsNilpotent N)
    {i j : ℕ} {a : ℤ} (h : (i : ℤ) - j ≤ a) :
    kernelSubobject (N ^ (i + 1)).asHom ⊓ imageSubobject (N ^ j).asHom ≤
      N.monodromyFiltration a := by
  obtain ⟨R, _, F, _, _, _, _⟩ := Abelian.freyd_mitchell C
  rw [← F.mapSubobject_le_iff_le, ← OrderIso.le_iff_le (F.obj X).subobjectModule,
    subobjectModule_mapSubobject_monodromyFiltration N F hN]
  -- `imageSubobject` abbreviates a `Subobject.mk`, so `mapSubobject_mk` would hide the image.
  simpa [F.mapSubobject_inf, F.mapSubobject_imageSubobject, -Functor.mapSubobject_mk] using
    Module.End.ker_pow_inf_range_pow_le_monodromyFiltration _ h

/-- For a nilpotent endomorphism, the kernel-image filtration shifted to `c` is a monodromy
filtration centred at `c`. -/
theorem isMonodromyFiltration_monodromyFiltration (hN : IsNilpotent N) (c : ℤ) :
    N.IsMonodromyFiltration c fun i ↦ N.monodromyFiltration (i - c) := by
  obtain ⟨R, _, F, _, _, _, _⟩ := Abelian.freyd_mitchell C
  rw [isMonodromyFiltration_iff_module N F]
  simpa only [subobjectModule_mapSubobject_monodromyFiltration N F hN] using
    Module.End.isMonodromyFiltration_monodromyFiltration (F.isNilpotent_hom_map_asHom_iff.2 hN) c

namespace IsMonodromyFiltration

/-- An endomorphism with a monodromy filtration is nilpotent. -/
theorem isNilpotent (hM : N.IsMonodromyFiltration c M) : IsNilpotent N := by
  obtain ⟨R, _, F, _, _, _, _⟩ := Abelian.freyd_mitchell C
  exact F.isNilpotent_hom_map_asHom_iff.1 ((isMonodromyFiltration_iff_module N F).1 hM).isNilpotent

/-- A monodromy filtration of `N` centred at `c` is unique. -/
theorem unique {M' : ℤ → Subobject X} (hM : N.IsMonodromyFiltration c M)
    (hM' : N.IsMonodromyFiltration c M') : M = M' := by
  obtain ⟨R, _, F, _, _, _, _⟩ := Abelian.freyd_mitchell C
  have h := ((isMonodromyFiltration_iff_module N F).1 hM).unique
    ((isMonodromyFiltration_iff_module N F).1 hM')
  exact funext fun i ↦
    F.mapSubobject_injective ((F.obj X).subobjectModule.injective (congrFun h i))

/-- **The kernel-image formula for a monodromy filtration.** A monodromy filtration of `N` centred
at `c` is the kernel-image filtration of `N` shifted to `c`. -/
theorem monodromyFiltration_eq (hM : N.IsMonodromyFiltration c M) (a : ℤ) :
    N.monodromyFiltration a = M (c + a) := by
  simpa using (congrFun (hM.unique
    (isMonodromyFiltration_monodromyFiltration hM.isNilpotent c)) (c + a)).symm

/-- **Strictness of `N`** for its monodromy filtration: `N (M (i + 2)) = im N ⊓ M i`. -/
theorem exists_obj_add_two (hM : N.IsMonodromyFiltration c M) (i : ℤ) :
    (Subobject.exists N.asHom).obj (M (i + 2)) = imageSubobject N.asHom ⊓ M i := by
  obtain ⟨R, _, F, _, _, _, _⟩ := Abelian.freyd_mitchell C
  refine F.mapSubobject_injective ((F.obj X).subobjectModule.injective ?_)
  simpa using LinearMap.isStrict_iff.1 ((isMonodromyFiltration_iff_module N F).1 hM).isStrict i

end IsMonodromyFiltration

/-- **The monodromy filtration of a nilpotent endomorphism of an object of an abelian category**,
centred at `c`, exists and is unique: it is the kernel-image filtration shifted to `c`. -/
theorem isMonodromyFiltration_iff (hN : IsNilpotent N) :
    N.IsMonodromyFiltration c M ↔ M = fun i ↦ N.monodromyFiltration (i - c) :=
  ⟨fun hM ↦ hM.unique (isMonodromyFiltration_monodromyFiltration hN c),
    fun h ↦ h ▸ isMonodromyFiltration_monodromyFiltration hN c⟩

end CategoryTheory.End
