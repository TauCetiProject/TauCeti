/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Congr
public import TauCeti.AlgebraicGeometry.Grassmannian.Plucker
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

* `Module.Grassmannian.plucker_grassmannianCongr`: the Plücker point of the transport of a point
  along a linear equivalence.
* `Module.Grassmannian.pluckerBaseChange_eq_grassmannianCongr`: the Plücker point over an algebra
  is the transport of the Plücker point along the base change isomorphism of exterior powers.
* `IsBaseChange.grassmannianSchemeHom_comp_pluckerHom`: the Plücker morphism commutes with base
  change.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
-/

public section

universe u v w

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

/-- The Plücker point of the transport of `N` along a linear equivalence `e` is the transport of the
Plücker point of `N` along the exterior power of `e`. -/
theorem plucker_grassmannianCongr {R : Type u} [CommRing R] {X X' : Type v} [AddCommGroup X]
    [Module R X] [AddCommGroup X'] [Module R X'] {k : ℕ} (e : X ≃ₗ[R] X') (N : G(k, X; R)) :
    plucker (e.grassmannianCongr N) = (e.exteriorPower k).grassmannianCongr (plucker N) := by
  have hs : Function.Surjective (N.toSubmodule.mkQ ∘ₗ e.symm.toLinearMap) :=
    N.toSubmodule.mkQ_surjective.comp e.symm.surjective
  have he : e.grassmannianCongr N =
      ofSurjective (N.toSubmodule.mkQ ∘ₗ e.symm.toLinearMap) hs N.rankAtStalk_eq := by
    ext : 1
    rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, toSubmodule_ofSurjective,
      LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_equiv_eq_comap_symm]
  ext : 1
  rw [he, toSubmodule_plucker_ofSurjective, LinearEquiv.toSubmodule_grassmannianCongr_apply,
    toSubmodule_plucker, exteriorPower.map_comp, LinearMap.ker_comp,
    Submodule.map_equiv_eq_comap_symm, LinearEquiv.exteriorPower_symm,
    LinearEquiv.exteriorPower_toLinearMap]

/-- The Plücker point over an `R`-algebra `A` is the transport of the Plücker point of `N` along the
base change isomorphism of exterior powers. -/
theorem pluckerBaseChange_eq_grassmannianCongr {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {k : ℕ} {A : Type w} [CommRing A] [Algebra R A]
    (N : G(k, A ⊗[R] M; A)) :
    pluckerBaseChange N =
      (exteriorPower.baseChangeEquiv R M A k).symm.grassmannianCongr (plucker N) := by
  ext : 1
  rw [toSubmodule_pluckerBaseChange, LinearEquiv.toSubmodule_grassmannianCongr_apply,
    toSubmodule_plucker]

end Module.Grassmannian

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
  have h₁ := exteriorPower.baseChangeEquiv_symm_ιMulti_tmul (R := R) (S := A)
    (fun _ : Fin k ↦ (1 : A)) m
  have h₂ := exteriorPower.baseChangeEquiv_symm_ιMulti_tmul (R := R') (S := A)
    (fun _ : Fin k ↦ (1 : A)) (f ∘ m)
  simp only [Finset.prod_const_one, Function.comp_apply] at h₁ h₂
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.exteriorPower_apply_ιMulti, Function.comp_def, cancelBaseChange_tmul]
  rw [h₁, h₂, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, ← h m,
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
  simpa only [grassmannianEquiv_apply, pluckerBaseChange_eq_grassmannianCongr,
    plucker_grassmannianCongr, LinearEquiv.grassmannianCongr_trans, Equiv.trans_apply] using key

end IsBaseChange
