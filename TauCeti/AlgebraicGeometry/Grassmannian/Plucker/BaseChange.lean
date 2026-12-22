/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Congr
public import TauCeti.AlgebraicGeometry.Grassmannian.Plucker.Basic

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

/-- The transports of `⋀ᵏ (A ⊗[R'] M')` to `A ⊗[R] L`, through `⋀ᵏ (A ⊗[R] M)` and through
`A ⊗[R'] L'`, agree. -/
private theorem exteriorPower_cancelBaseChange_trans (hf : IsBaseChange R' f)
    (hg : IsBaseChange R' g) (e : ⋀[R]^k M ≃ₗ[R] L) (e' : ⋀[R']^k M' ≃ₗ[R'] L')
    (h : ∀ m : Fin k → M, g (e (exteriorPower.ιMulti R k m)) =
      e' (exteriorPower.ιMulti R' k (f ∘ m)))
    (A : Type u) [CommRing A] [Algebra R' A] [Algebra R A] [IsScalarTower R R' A] :
    (((hf.cancelBaseChange A A).exteriorPower k).trans
        (exteriorPower.baseChangeEquiv R M A k).symm).trans (e.baseChange R A _ _) =
      ((exteriorPower.baseChangeEquiv R' M' A k).symm.trans (e'.baseChange R' A _ _)).trans
        (hg.cancelBaseChange A A) := by
  have hspan : Submodule.span A (Set.range fun m : M ↦ (1 : A) ⊗ₜ[R'] f m) = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    induction x using hf.tensorProduct_induction A with
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul a m =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  refine LinearEquiv.toLinearMap_injective
    (LinearMap.ext_on (exteriorPower.ιMulti_span_of_span A k _ hspan) ?_)
  rintro _ ⟨v, hv, rfl⟩
  choose m hm using fun i ↦ hv ⟨i, rfl⟩
  obtain rfl : v = fun i ↦ (1 : A) ⊗ₜ[R'] f (m i) := funext fun i ↦ (hm i).symm
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.exteriorPower_apply_ιMulti, Function.comp_def, cancelBaseChange_tmul]
  rw [exteriorPower.baseChangeEquiv_symm_ιMulti_one_tmul (R := R) A m,
    exteriorPower.baseChangeEquiv_symm_ιMulti_one_tmul (R := R') A (fun i ↦ f (m i)),
    LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, ← Function.comp_def (⇑f) m, ← h m,
    cancelBaseChange_tmul]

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
  have key := congrArg (fun φ ↦ φ.grassmannianCongr (plucker N))
    (exteriorPower_cancelBaseChange_trans hf hg e e' h A)
  simpa only [grassmannianEquiv_apply, pluckerBaseChange_def,
    plucker_grassmannianCongr, LinearEquiv.grassmannianCongr_trans, Equiv.trans_apply] using key

end IsBaseChange
