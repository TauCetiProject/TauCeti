/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Comap

/-!
# Base change of the closed immersion of Grassmannians along a surjection

A surjection `p : M → P` of modules over a ring `R` induces the closed immersion
`LinearMap.grassmannianComap : G(k, P) ⟶ G(k, M)`, which sends a quotient of `P` to its composite
with `p`. For a ring map `R → R'` and base changes `M'` of `M` and `P'` of `P` along it, the
morphisms `IsBaseChange.grassmannianSchemeHom` intertwine the closed immersion of `p` with that of
the surjection `p' : M' → P'` it induces.

## Main results

* `IsBaseChange.grassmannianComap_comp_grassmannianSchemeHom`: the base-change square commutes.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Module.Grassmannian

namespace IsBaseChange

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [Module R M']
  [IsScalarTower R R' M'] {P P' : Type u} [AddCommGroup P] [Module R P] [AddCommGroup P']
  [Module R' P'] [Module R P'] [IsScalarTower R R' P']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f) {g : P →ₗ[R] P'} (hg : IsBaseChange R' g)

/-- **The closed immersion along a surjection commutes with base change.** Let `p' : M' → P'` be
the base change along `R → R'` of a surjection `p : M → P` of `R`-modules. The closed immersions
`G(k, P') ⟶ G(k, M')` and `G(k, P) ⟶ G(k, M)` that they induce are compatible with the
comparisons `G(k, M') ⟶ G(k, M)` and `G(k, P') ⟶ G(k, P)`. -/
@[reassoc]
theorem grassmannianComap_comp_grassmannianSchemeHom (p : M →ₗ[R] P)
    (hp : Function.Surjective p) (p' : M' →ₗ[R'] P') (hp' : Function.Surjective p')
    (h : ∀ m, p' (f m) = g (p m)) (k : ℕ) :
    p'.grassmannianComap hp' k ≫ hf.grassmannianSchemeHom k =
      hg.grassmannianSchemeHom k ≫ p.grassmannianComap hp k := by
  refine scheme_hom_ext fun A _ _ N ↦ ?_
  -- make `A` an `R`-algebra through `R'`, so that the comparisons can be computed on points
  let _ : Algebra R A := ((algebraMap R' A).comp (algebraMap R R')).toAlgebra
  have _ : IsScalarTower R R' A := .of_algebraMap_eq' rfl
  rw [toSchemeHom_comp_grassmannianComap_assoc, toSchemeHom_comp_grassmannianSchemeHom,
    toSchemeHom_comp_grassmannianSchemeHom_assoc, toSchemeHom_comp_grassmannianComap]
  congr 1
  ext : 1
  -- the direct image along an isomorphism is the inverse image along its inverse
  simp only [toSubmodule_grassmannianEquiv, toSubmodule_comap,
    Submodule.map_equiv_eq_comap_symm, ← Submodule.comap_comp]
  congr 1
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (hf.cancelBaseChange A A).surjective y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [eq_comm, LinearEquiv.symm_apply_eq]
  -- both sides send `a ⊗ f m` to `a ⊗ p m`
  induction x using hf.tensorProduct_induction A with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    rw [LinearMap.baseChange_tmul, h, cancelBaseChange_tmul, cancelBaseChange_tmul,
      LinearMap.baseChange_tmul]

end IsBaseChange
