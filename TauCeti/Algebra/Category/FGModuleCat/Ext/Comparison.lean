/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Derived

import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import TauCeti.Algebra.Category.FGModuleCat.Projective

/-!
# Extensions of finitely generated modules

Over a left Noetherian ring, `Ext` between finitely generated modules may be computed in the
category of finitely generated modules: the inclusion into all modules induces a linear
equivalence on `Ext` in every degree (`FGModuleCat.extLinearEquiv`). In degree one it gives a
linear equivalence on Yoneda `Ext¹` (`FGModuleCat.ext1LinearEquiv`), which commutes with base
and cobase change, so dualities expressed via ambient module extensions can be transported to the
exact category of finitely generated modules. Finite length of this `Ext¹` over an Artin algebra is
`FGModuleCat.isFiniteLength_ext1` in `TauCeti/Algebra/Category/FGModuleCat/Ext/FiniteLength.lean`.

The comparison uses Mathlib's bijectivity theorem for a fully faithful exact functor preserving
projectives and, in degree one, the linear identification of Yoneda extensions with derived
`Ext¹`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Section IV.4, for the formulas relating module extensions to stable morphisms.
-/

public section

open CategoryTheory CategoryTheory.Abelian TauCeti TauCeti.ExactStructure
open scoped ModuleCat.Algebra

namespace FGModuleCat

universe u v w

/-- The inclusion of finitely generated modules into all modules is additive, over any ring. The
full-subcategory `HasForget₂` instance defines `forget₂` as the inclusion `P.ι`, so the instance
of `(ModuleCat.isFG A).ι` transfers by `inferInstanceAs`; Mathlib states it only over a
commutative ring. -/
instance forget₂_additive (A : Type v) [Ring A] :
    (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)).Additive :=
  inferInstanceAs ((ModuleCat.isFG.{w} A).ι.Additive)

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A] [Small.{w} A]

section Noetherian

variable [IsNoetherianRing A]

local instance : HasExt.{w} (FGModuleCat.{w} A) := hasExt_of_enoughProjectives _

/-- **`Ext` of finitely generated modules.** Over a left Noetherian ring, the inclusion of
finitely generated modules into all modules induces an `R`-linear equivalence
`Extⁿ_{mod A}(M, N) ≃ Extⁿ_{Mod A}(M, N)` in every degree: the inclusion is exact, fully faithful
and preserves projective objects. The smallness hypothesis allows projective presentations in the
universe of the modules. -/
noncomputable def extLinearEquiv (M N : FGModuleCat.{w} A) (n : ℕ) :
    Ext.{w} M N n ≃ₗ[R] Ext.{w} M.obj N.obj n :=
  let F := forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)
  -- As for `FGModuleCat.forget₂_additive`: `forget₂` is the full-subcategory inclusion.
  letI : F.Linear R := inferInstanceAs ((ModuleCat.isFG.{w} A).ι.Linear R)
  letI : F.PreservesProjectiveObjects :=
    ⟨fun {X} hX ↦ (projective_obj_iff X).2 hX⟩
  LinearEquiv.ofBijective (F.mapExtLinearMap R M N n) (by
    simpa only [Functor.mapExtLinearMap_coe, Functor.mapExtAddHom_coe] using
      F.mapExt_bijective_of_preservesProjectiveObjects M N n)

/-- The comparison `FGModuleCat.extLinearEquiv` is the map induced by the inclusion. -/
@[simp]
theorem extLinearEquiv_apply {M N : FGModuleCat.{w} A} {n : ℕ} (α : Ext.{w} M N n) :
    extLinearEquiv R M N n α =
      α.mapExactFunctor (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)) :=
  (rfl)

/-- `FGModuleCat.extLinearEquiv_apply` for the underlying additive equivalence, for use inside
composites of additive equivalences. -/
theorem extLinearEquiv_toAddEquiv_apply {M N : FGModuleCat.{w} A} {n : ℕ} (α : Ext.{w} M N n) :
    (extLinearEquiv R M N n).toAddEquiv α =
      α.mapExactFunctor (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)) :=
  (rfl)

/-- The inclusion of finitely generated modules into all modules induces an equivalence on
Yoneda `Ext¹` for the abelian exact structures: the case `n = 1` of
`FGModuleCat.extLinearEquiv`. -/
noncomputable def ext1LinearEquiv (M N : FGModuleCat.{w} A) :
    (ExactStructure.abelian _).Ext1 M N ≃ₗ[R]
      (ExactStructure.abelian _).Ext1 M.obj N.obj :=
  (Ext1.abelianLinearEquiv R M N).trans
    ((extLinearEquiv R M N 1).trans (Ext1.abelianLinearEquiv R M.obj N.obj).symm)

/-- On derived extension classes the comparison is the map induced by the inclusion. -/
@[simp low] -- Give the short exact sequence formula priority on representatives.
theorem toExt_ext1LinearEquiv {M N : FGModuleCat.{w} A}
    (ξ : (ExactStructure.abelian _).Ext1 M N) :
    (ext1LinearEquiv R M N ξ).toExt =
      ξ.toExt.mapExactFunctor (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)) := by
  simp only [ext1LinearEquiv, LinearEquiv.trans_apply, Ext1.toExt_abelianLinearEquiv_symm,
    Ext1.abelianLinearEquiv_apply, extLinearEquiv_apply]

/-- On a representative the comparison takes the Yoneda class of the same short exact
sequence in the ambient module category. -/
@[simp]
theorem ext1LinearEquiv_mk {M N : FGModuleCat.{w} A}
    (e : (ExactStructure.abelian _).Extension M N) :
    ext1LinearEquiv R M N (Ext1.mk e) =
      Ext1.mk (E := ExactStructure.abelian (ModuleCat.{w} A)) (Z := M.obj) (X := N.obj)
        ⟨e.obj.obj, (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)).map e.f,
          (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)).map e.g,
          by rw [← Functor.map_comp, e.zero, Functor.map_zero],
          (ExactStructure.abelian_conflation _).mpr (e.isKernelCokernelPair.shortExact.map_of_exact
            (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)))⟩ :=
  Ext1.toExt_injective (by
    simp only [toExt_ext1LinearEquiv, Ext1.toExt_mk, Ext.mapExactFunctor_extClass])

/-- The inclusion comparison commutes with base change in the first argument. -/
@[simp]
theorem ext1LinearEquiv_pullback {M M' N : FGModuleCat.{w} A} (f : M' ⟶ M)
    (ξ : (ExactStructure.abelian _).Ext1 M N) :
    ext1LinearEquiv R M' N (ξ.pullback f) = (ext1LinearEquiv R M N ξ).pullback f.hom := by
  apply Ext1.toExt_injective
  simp only [toExt_ext1LinearEquiv, Ext1.toExt_pullback, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, forget₂_map]

/-- The inclusion comparison commutes with cobase change in the second argument. -/
@[simp]
theorem ext1LinearEquiv_pushout {M N N' : FGModuleCat.{w} A} (g : N ⟶ N')
    (ξ : (ExactStructure.abelian _).Ext1 M N) :
    ext1LinearEquiv R M N' (ξ.pushout g) = (ext1LinearEquiv R M N ξ).pushout g.hom := by
  apply Ext1.toExt_injective
  simp only [toExt_ext1LinearEquiv, Ext1.toExt_pushout, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, forget₂_map]

end Noetherian

end FGModuleCat
