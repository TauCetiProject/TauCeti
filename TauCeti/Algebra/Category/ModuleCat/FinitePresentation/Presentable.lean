/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Ring.Shrink
import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Finite presentability in the category of modules over a ring

For a ring small in the universe of its modules, a module is finitely presentable as an object
of `ModuleCat` exactly when it has a finite module presentation. After shrinking the ring,
the equivalence with modules over a one-object preadditive category identifies the two notions.
-/

public section

universe v u

open CategoryTheory TauCeti

namespace ModuleCat

private theorem finitePresentation_restrictScalars_of_ringEquiv
    {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (M : ModuleCat.{v} S)
    [Module.FinitePresentation S M] :
    Module.FinitePresentation R ((restrictScalars e.toRingHom).obj M) := by
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' S M
  let E (k : ℕ) : (Fin k → R) ≃+ (Fin k → S) := AddEquiv.piCongrRight fun _ ↦ e.toAddEquiv
  have hsmul (k : ℕ) (r : R) (x : Fin k → R) : E k (r • x) = e r • E k x :=
    funext fun i ↦ e.map_mul r (x i)
  let T := (restrictScalars e.toRingHom).obj M
  let f' : (Fin n → R) →ₗ[R] T :=
    { toFun := fun x ↦ f (E n x)
      map_add' := fun x y ↦ by
        change f (E n (x + y)) = f (E n x) + f (E n y)
        simp only [map_add]
      map_smul' := fun r x ↦ by
        change f (E n (r • x)) = e r • f (E n x)
        rw [hsmul, map_smul] }
  let g' : (Fin m → R) →ₗ[R] (Fin n → R) :=
    { toFun := fun x ↦ (E n).symm (g (E m x))
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun r x ↦ (E n).injective (by
        simp only [hsmul, map_smul, AddEquiv.apply_symm_apply, RingHom.id_apply]) }
  have hexact : Function.Exact g' f' := by
    intro x
    change f (E n x) = 0 ↔ x ∈ Set.range g'
    rw [hfg]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(E m).symm y, (E n).injective (by simpa [g'] using hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨E m y, ((E n).apply_symm_apply _).symm⟩
  exact Module.finitePresentation_of_free_of_surjective f' (hf.comp (E n).surjective)
    ((LinearMap.exact_iff.mp hexact).symm ▸ Submodule.fg_range g')

variable {A : Type u} [Ring A]

/-- If the coefficient ring is small in the carrier universe of its modules, finite
presentability of a left module is equivalent to finite presentation over the ring. -/
theorem isFinitelyPresentable_iff_finitePresentation [Small.{v} A] (M : ModuleCat.{v} A) :
    IsFinitelyPresentable.{v} M ↔ Module.FinitePresentation A M := by
  let e := Shrink.ringEquiv.{v} (α := A)
  let E := restrictScalarsEquivalenceOfRingEquiv.{v} e
  let N := E.functor.obj M
  let F := (moduleCatEquivModCat (Shrink.{v} A)).functor
  have := Cardinal.fact_isRegular_aleph0.{v}
  refine (isCardinalPresentable_iff_of_isEquivalence M Cardinal.aleph0 E.functor).symm.trans
    ((isCardinalPresentable_iff_of_isEquivalence N Cardinal.aleph0 F).symm.trans
      ((TauCeti.ModCat.isFinitelyPresentable_iff_isFinitelyPresentedFunctor (F.obj N)).trans
        ((isFinitelyPresentedFunctor_moduleCatEquivModCat_iff N).trans ?_)))
  constructor
  · intro hN
    exact (E.unitIso.app M).toLinearEquiv.finitePresentation_iff.mpr
      (finitePresentation_restrictScalars_of_ringEquiv e.symm N)
  · intro hM
    exact finitePresentation_restrictScalars_of_ringEquiv e M

end ModuleCat
