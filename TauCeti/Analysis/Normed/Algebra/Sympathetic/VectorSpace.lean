/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Basic

import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Sympathetic Vector Spaces

Let `C` be a normed field which is a `ℚ_p`-algebra. A *sympathetic Vector Space* over `C` is a
covariant functor from the category `TauCeti.SympatheticAlgebra p C` of sympathetic algebras to
`ℚ_p`-vector spaces. These functors, with natural transformations as morphisms, form an abelian
category in which a sequence is exact exactly when it is exact after evaluation at every
sympathetic algebra. A Banach–Colmez space is the quotient, by a finite-dimensional constant
Vector Space, of an extension of some `𝕍^d : Λ ↦ Λ^d` (`TauCeti.SympatheticVectorSpace.affine`) by
a finite-dimensional constant Vector Space. The morphisms of Vector Spaces are only
`ℚ_p`-linear: the `C`-structure of `Λ^d` is not part of the functor.

## Main definitions

* `TauCeti.SympatheticVectorSpace p C`: sympathetic Vector Spaces, the functors from sympathetic
  algebras to `ℚ_p`-vector spaces.
* `TauCeti.SympatheticVectorSpace.affineModule p C d`: the functor `Λ ↦ Λ^d` to `C`-modules, a
  continuous algebra map acting in every coordinate.
* `TauCeti.SympatheticVectorSpace.affine p C d`: the sympathetic Vector Space `𝕍^d : Λ ↦ Λ^d`.

## Main results

* `TauCeti.SympatheticVectorSpace.shortExact_iff`: a short complex of sympathetic Vector Spaces is
  short exact if and only if it is short exact after evaluation at every sympathetic algebra.
* `TauCeti.SympatheticVectorSpace.isZero_affine_zero`: `𝕍^0` is zero.
* `TauCeti.SympatheticVectorSpace.affineAddIso`: `𝕍^(d + e) ≅ 𝕍^d ⊞ 𝕍^e`, coordinatewise.

## References

* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu 1 (2002), 331–439,
  §2.
* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §3.1.1.
-/

public section

universe u v

open CategoryTheory Limits

namespace TauCeti

variable (p : ℕ) (C : Type u) [NormedField C]

section

variable [Fact p.Prime]

/-- **Sympathetic Vector Spaces** over `C`: covariant functors from sympathetic `C`-algebras to
`ℚ_p`-vector spaces. Their morphisms are the natural transformations, which are `ℚ_p`-linear at
every sympathetic algebra. -/
abbrev SympatheticVectorSpace :=
  SympatheticAlgebra.{u, v} p C ⥤ ModuleCat.{v} ℚ_[p]

/-- **Exactness of sympathetic Vector Spaces is pointwise**: a short complex is short exact if and
only if it is short exact after evaluation at every sympathetic algebra. -/
theorem SympatheticVectorSpace.shortExact_iff
    (S : ShortComplex (SympatheticVectorSpace.{u, v} p C)) :
    S.ShortExact ↔ ∀ Λ : SympatheticAlgebra.{u, v} p C,
      (S.map ((evaluation _ (ModuleCat.{v} ℚ_[p])).obj Λ)).ShortExact :=
  JointlyReflectIsomorphisms.shortExact_iff
    ⟨fun f h => @NatIso.isIso_of_isIso_app _ _ _ _ _ _ f h⟩ S

end

namespace SympatheticVectorSpace

/-- The functor `Λ ↦ Λ^d` from sympathetic algebras to `C`-modules: a continuous algebra map acts
in every coordinate. It is `TauCeti.SympatheticVectorSpace.affine p C d` with its `C`-linear
structure. -/
@[simps]
abbrev affineModule (d : ℕ) : SympatheticAlgebra.{u, v} p C ⥤ ModuleCat.{v} C where
  obj Λ := ModuleCat.of C (Fin d → Λ)
  map f := ModuleCat.ofHom ((f.hom : _ →ₐ[C] _).toLinearMap.compLeft (Fin d))

/-- The splitting `Λ^(d + e) ≃ Λ^d × Λ^e` of coordinates into the first `d` and the last `e`. -/
private abbrev appendEquiv (d e : ℕ) (Λ : SympatheticAlgebra.{u, v} p C) :
    (Fin (d + e) → Λ) ≃ₗ[C] (Fin d → Λ) × (Fin e → Λ) :=
  (LinearEquiv.funCongrLeft C Λ finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow _ _ C Λ)

/-- The coordinate splitting of `Λ^(d + e)` as a biproduct bicone of `C`-module-valued
functors. -/
private abbrev affineModuleBicone (d e : ℕ) :
    BinaryBicone (affineModule.{u, v} p C d) (affineModule.{u, v} p C e) where
  pt := affineModule p C (d + e)
  fst := { app Λ := ModuleCat.ofHom (LinearMap.fst C _ _ ∘ₗ (appendEquiv p C d e Λ).toLinearMap) }
  snd := { app Λ := ModuleCat.ofHom (LinearMap.snd C _ _ ∘ₗ (appendEquiv p C d e Λ).toLinearMap) }
  inl :=
    { app Λ := ModuleCat.ofHom ((appendEquiv p C d e Λ).symm.toLinearMap ∘ₗ LinearMap.inl C _ _)
      naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [appendEquiv] }
  inr :=
    { app Λ := ModuleCat.ofHom ((appendEquiv p C d e Λ).symm.toLinearMap ∘ₗ LinearMap.inr C _ _)
      naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [appendEquiv] }
  inl_fst := by ext; simp
  inl_snd := by ext; simp
  inr_fst := by ext; simp
  inr_snd := by ext; simp

/-- The two coordinate projections of `Λ^(d + e)`, followed by the matching inclusions, add up to
the identity. -/
private theorem affineModuleBicone_total (d e : ℕ) :
    (affineModuleBicone p C d e).fst ≫ (affineModuleBicone p C d e).inl +
      (affineModuleBicone p C d e).snd ≫ (affineModuleBicone p C d e).inr = 𝟙 _ := by
  refine NatTrans.ext <| funext fun Λ => ?_
  rw [NatTrans.app_add, NatTrans.comp_app, NatTrans.comp_app]
  refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
  simp only [affineModuleBicone, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.add_apply, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.hom_id,
    LinearMap.id_apply]
  rw [← map_add]
  ext i
  simp

variable [Fact p.Prime] [Algebra ℚ_[p] C]

/-- **The sympathetic Vector Space `𝕍^d`**: `Λ ↦ Λ^d` as a `ℚ_p`-vector space, a continuous
algebra map acting in every coordinate. -/
noncomputable abbrev affine (d : ℕ) : SympatheticVectorSpace.{u, v} p C :=
  affineModule p C d ⋙ ModuleCat.restrictScalars (algebraMap ℚ_[p] C)

variable {p C} in
/-- A continuous algebra map `f : Λ → Λ'` acts on `𝕍^d` coordinatewise. -/
theorem affine_map_apply (d : ℕ) {Λ Λ' : SympatheticAlgebra.{u, v} p C} (f : Λ ⟶ Λ')
    (x : Fin d → Λ) (i : Fin d) :
    (((affine p C d).map f).hom x : Fin d → Λ') i = f.hom (x i) :=
  (rfl)

/-- `𝕍^0` is the zero Vector Space. -/
theorem isZero_affine_zero : IsZero (affine.{u, v} p C 0) :=
  Functor.isZero _ fun Λ =>
    @ModuleCat.isZero_of_subsingleton _ _ _ (inferInstanceAs (Subsingleton (Fin 0 → Λ)))

/-- **`𝕍^(d + e) ≅ 𝕍^d ⊞ 𝕍^e`**: the first `d` and the last `e` coordinates split `Λ^(d + e)`
naturally in the sympathetic algebra `Λ`. -/
noncomputable def affineAddIso (d e : ℕ) :
    affine.{u, v} p C (d + e) ≅ affine.{u, v} p C d ⊞ affine.{u, v} p C e :=
  let F := (Functor.whiskeringRight (SympatheticAlgebra.{u, v} p C) _ _).obj
    (ModuleCat.restrictScalars.{v} (algebraMap ℚ_[p] C))
  biprod.uniqueUpToIso (affine.{u, v} p C d) (affine.{u, v} p C e)
    (b := F.mapBinaryBicone (affineModuleBicone p C d e)) <|
    isBinaryBilimitOfTotal _ <| by
      rw [Functor.mapBinaryBicone_fst, Functor.mapBinaryBicone_snd,
        Functor.mapBinaryBicone_inl, Functor.mapBinaryBicone_inr, ← F.map_comp, ← F.map_comp,
        ← F.map_add, affineModuleBicone_total, F.map_id]
      -- The cone point of `F.mapBinaryBicone b` is `F.obj b.pt` by definition.
      rfl

end SympatheticVectorSpace

end TauCeti
