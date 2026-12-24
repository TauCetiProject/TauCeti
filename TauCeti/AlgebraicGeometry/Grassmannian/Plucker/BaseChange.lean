/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Congr
public import TauCeti.AlgebraicGeometry.Grassmannian.Plucker.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Localization

/-!
# The Plücker morphism commutes with base change

Let `R → R'` be a map of commutative rings and `f : M → M'` a linear map exhibiting `M'` as the
base change of `M` to `R'`. The Plücker morphisms `G(k, M) ⟶ G(1, ⋀ᵏ M)` and
`G(k, M') ⟶ G(1, ⋀ᵏ M')` (`Module.Grassmannian.pluckerHom`) are compatible with the base change
morphisms of Grassmannians (`IsBaseChange.grassmannianSchemeHom`).

The statement `IsBaseChange.grassmannianSchemeHom_comp_pluckerHom` allows the exterior powers to
be presented by modules `L ≃ ⋀ᵏ M` and `L' ≃ ⋀ᵏ M'`, with any base change map `g : L → L'` that
sends `m₁ ∧ ⋯ ∧ mₖ` to `f m₁ ∧ ⋯ ∧ f mₖ`. For a quasi-coherent sheaf `E`, the sections of `⋀ᵏ E`
over an affine open are such a presentation of the exterior power of the sections of `E`, and this
is the form in which the Plücker morphisms over the affine opens are glued.

## Main results

* `IsBaseChange.grassmannianSchemeHom_comp_pluckerHom`: the Plücker morphism commutes with base
  change.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
-/

public section

universe u v w

open CategoryTheory AlgebraicGeometry TensorProduct

namespace IsBaseChange

open Module.Grassmannian

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {M M' L L' : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [Module R M']
  [IsScalarTower R R' M'] [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R' L']
  [Module R L'] [IsScalarTower R R' L'] {f : M →ₗ[R] M'} {g : L →ₗ[R] L'} {k : ℕ}

/-- **The Plücker morphism commutes with base change.** Let `f : M → M'` and `g : L → L'` be base
changes along `R → R'`, and let `e : ⋀ᵏ M ≃ L` and `e' : ⋀ᵏ M' ≃ L'` be linear equivalences
through which `g` sends `m₁ ∧ ⋯ ∧ mₖ` to `f m₁ ∧ ⋯ ∧ f mₖ`. Then the Plücker morphisms
`G(k, M) ⟶ G(1, L)` and `G(k, M') ⟶ G(1, L')` are compatible with the base change morphisms
`G(k, M') ⟶ G(k, M)` and `G(1, L') ⟶ G(1, L)`. -/
@[reassoc]
theorem grassmannianSchemeHom_comp_pluckerHom (hf : IsBaseChange R' f) (hg : IsBaseChange R' g)
    (e : ⋀[R]^k M ≃ₗ[R] L) (e' : ⋀[R']^k M' ≃ₗ[R'] L')
    (h : ∀ m : Fin k → M, g (e (exteriorPower.ιMulti R k m)) =
      e' (exteriorPower.ιMulti R' k (f ∘ m))) :
    hf.grassmannianSchemeHom k ≫ pluckerHom R M k ≫ (schemeIsoOfLinearEquiv 1 e).hom =
      pluckerHom R' M' k ≫ (schemeIsoOfLinearEquiv 1 e').hom ≫ hg.grassmannianSchemeHom 1 := by
  refine scheme_hom_ext fun A _ _ N ↦ ?_
  -- make `A` an `R`-algebra through `R'`
  let _ : Algebra R A := ((algebraMap R' A).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' A := .of_algebraMap_eq' rfl
  rw [toSchemeHom_comp_grassmannianSchemeHom_assoc, toSchemeHom_comp_pluckerHom_assoc,
    toSchemeHom_comp_schemeIsoOfLinearEquiv_hom, toSchemeHom_comp_pluckerHom_assoc,
    toSchemeHom_comp_schemeIsoOfLinearEquiv_hom_assoc, toSchemeHom_comp_grassmannianSchemeHom]
  refine congrArg toSchemeHom ?_
  -- `g` is the base change map of exterior powers, through `e` and `e'`
  have hcomm : e'.toLinearMap.restrictScalars R ∘ₗ
      ((hf.exteriorPowerEquiv k).toLinearMap.restrictScalars R ∘ₗ
        TensorProduct.mk R R' (⋀[R]^k M) 1) = g ∘ₗ e.toLinearMap := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m ↦ ?_)
    simpa [Function.comp_def] using (h m).symm
  have key : (((hf.cancelBaseChange A A).exteriorPower k).trans
        (exteriorPower.baseChangeEquiv R M A k).symm).trans (e.baseChange R A _ _) =
      ((exteriorPower.baseChangeEquiv R' M' A k).symm.trans (e'.baseChange R' A _ _)).trans
        (hg.cancelBaseChange A A) := by
    rw [hf.exteriorPower_cancelBaseChange k A]
    exact LinearEquiv.ext fun x ↦
      ((hf.exteriorPower k).cancelBaseChange_lTensor hg A hcomm _).symm
  simpa only [grassmannianEquiv_apply, pluckerBaseChange_def, plucker_grassmannianCongr,
    LinearEquiv.grassmannianCongr_trans, Equiv.trans_apply] using
    congrArg (fun φ ↦ φ.grassmannianCongr (plucker N)) key

end IsBaseChange
