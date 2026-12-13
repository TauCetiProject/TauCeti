/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.RingTheory.MatlisDuality.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The Matlis dual on bundled modules over an algebra

Let `R` be a commutative ring and `A` an `R`-algebra. This file packages the Matlis dual
`D_R = Hom_R(-, E)` of `TauCeti/RingTheory/MatlisDuality/Basic.lean` as contravariant
additive functors between `ModuleCat A` and `ModuleCat Aᵐᵒᵖ`, and evaluation as a natural
isomorphism on modules of finite length over `R`, when `E` is injective and `Hom_R(R ⧸ 𝔪, E)` has
length one for every maximal ideal `𝔪`, for instance when `E` is an injective hull of `R ⧸ J(R)`
and `R ⧸ J(R)` is semisimple.

## Main definitions

* `ModuleCat.matlisDual` and `ModuleCat.matlisDualOp`: `D_R` as a contravariant additive functor
  from left to right modules and from right to left modules; `D_R` sends surjections of right
  modules to monomorphisms (`ModuleCat.mono_matlisDualOp_map_of_surjective`).
* `ModuleCat.matlisDualEvalIso` and `ModuleCat.matlisDualEvalIsoOp`: biduality for bundled modules
  of finite length over `R`.

## Implementation notes

A module over an `R`-algebra `A` is bundled in `ModuleCat A`, which remembers only the action of
`A`, so its `R`-action is recovered through the algebra map, by `ModuleCat.moduleOfAlgebra`. On the
dual of a module this equals the `R`-action on the values only propositionally, not definitionally.
The bundled duals `ModuleCat.matlisDualObj` and `ModuleCat.matlisDualOpObj` are therefore not
reducible to `MatlisDual`, and are compared with it by `ModuleCat.matlisDualObjEquiv` and
`ModuleCat.matlisDualOpObjEquiv`, and with the dual of any linearly equivalent right module by
`ModuleCat.matlisDualOpObjEquivOfLinearEquiv`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Section II.3.
-/

public section

noncomputable section

open CategoryTheory Opposite TauCeti TauCeti.MatlisDual

open scoped ModuleCat.Algebra

universe u v t w

namespace ModuleCat

attribute [local instance] moduleOfAlgebra isScalarTower_moduleOfAlgebra

variable (R : Type u) [CommRing R] {A : Type t} [Ring A] [Algebra R A] (E : Type v)
  [AddCommGroup E] [Module R E]

section Left

/-- The Matlis dual of a left `A`-module, as a bundled right `A`-module. -/
def matlisDualObj (M : ModuleCat.{w} A) : ModuleCat.{max w v} Aᵐᵒᵖ :=
  ModuleCat.of Aᵐᵒᵖ (MatlisDual R E M)

/-- The underlying module of the bundled dual of a left module is its Matlis dual. -/
def matlisDualObjEquiv (M : ModuleCat.{w} A) : matlisDualObj R E M ≃ₗ[Aᵐᵒᵖ] MatlisDual R E M :=
  LinearEquiv.refl _ _

/-- The underlying `R`-module of the bundled dual of a left module is the module of linear maps. -/
def matlisDualObjLinearEquiv (M : ModuleCat.{w} A) : matlisDualObj R E M ≃ₗ[R] (M →ₗ[R] E) :=
  ((matlisDualObjEquiv R E M).restrictScalars R).trans (equivLinearMap R E M)

theorem matlisDualObjLinearEquiv_apply (M : ModuleCat.{w} A) (φ : matlisDualObj R E M) :
    matlisDualObjLinearEquiv R E M φ = equivLinearMap R E M (matlisDualObjEquiv R E M φ) :=
  (rfl)

/-- The right action on the bundled dual of a left module is precomposition with the left action. -/
@[simp]
theorem matlisDualObjLinearEquiv_smul (M : ModuleCat.{w} A) (a : Aᵐᵒᵖ) (φ : matlisDualObj R E M)
    (x : M) :
    matlisDualObjLinearEquiv R E M (a • φ) x = matlisDualObjLinearEquiv R E M φ (a.unop • x) := by
  simp [matlisDualObjLinearEquiv_apply]

/-- The dual of a morphism of left modules. -/
def matlisDualMap {M M' : ModuleCat.{w} A} (g : M ⟶ M') :
    matlisDualObj R E M' ⟶ matlisDualObj R E M :=
  ModuleCat.ofHom ((matlisDualObjEquiv R E M).symm.toLinearMap ∘ₗ map g.hom ∘ₗ
    (matlisDualObjEquiv R E M').toLinearMap)

@[simp]
theorem matlisDualObjEquiv_map_apply {M M' : ModuleCat.{w} A} (g : M ⟶ M')
    (φ : matlisDualObj R E M') (x : M) :
    equivLinearMap R E M (matlisDualObjEquiv R E M (matlisDualMap R E g φ)) x =
      equivLinearMap R E M' (matlisDualObjEquiv R E M' φ) (g x) :=
  map_apply g.hom (matlisDualObjEquiv R E M' φ) x

/-- The Matlis dual `D_R = Hom_R(-, E)`, from left to right `A`-modules. -/
@[expose, simps]
def matlisDual : (ModuleCat.{w} A)ᵒᵖ ⥤ ModuleCat.{max w v} Aᵐᵒᵖ where
  obj M := matlisDualObj R E M.unop
  map g := matlisDualMap R E g.unop
  map_id M := by
    ext φ
    apply (matlisDualObjEquiv R E M.unop).injective
    ext x
    simp
  map_comp g h := by
    ext φ
    apply (matlisDualObjEquiv R E _).injective
    ext x
    simp

theorem matlisDualMap_add {M M' : ModuleCat.{w} A} (g h : M ⟶ M') :
    matlisDualMap R E (g + h) = matlisDualMap R E g + matlisDualMap R E h := by
  ext φ
  apply (matlisDualObjEquiv R E _).injective
  ext x
  refine (matlisDualObjEquiv_map_apply R E (g + h) φ x).trans ?_
  simp [ModuleCat.hom_add, map_add]

instance : (matlisDual R E (A := A)).Additive where
  map_add := matlisDualMap_add R E _ _

end Left

section Right

/-- The Matlis dual of a right `A`-module, as a bundled left `A`-module. -/
def matlisDualOpObj (N : ModuleCat.{w} Aᵐᵒᵖ) : ModuleCat.{max w v} A :=
  ModuleCat.of A (MatlisDual R E N)

/-- The underlying module of the bundled dual of a right module is its Matlis dual. -/
def matlisDualOpObjEquiv (N : ModuleCat.{w} Aᵐᵒᵖ) : matlisDualOpObj R E N ≃ₗ[A] MatlisDual R E N :=
  LinearEquiv.refl _ _

/-- The dual of a morphism of right modules. -/
def matlisDualOpMap {N N' : ModuleCat.{w} Aᵐᵒᵖ} (g : N ⟶ N') :
    matlisDualOpObj R E N' ⟶ matlisDualOpObj R E N :=
  ModuleCat.ofHom ((matlisDualOpObjEquiv R E N).symm.toLinearMap ∘ₗ mapOp g.hom ∘ₗ
    (matlisDualOpObjEquiv R E N').toLinearMap)

@[simp]
theorem matlisDualOpObjEquiv_map_apply {N N' : ModuleCat.{w} Aᵐᵒᵖ} (g : N ⟶ N')
    (φ : matlisDualOpObj R E N') (x : N) :
    equivLinearMap R E N (matlisDualOpObjEquiv R E N (matlisDualOpMap R E g φ)) x =
      equivLinearMap R E N' (matlisDualOpObjEquiv R E N' φ) (g x) :=
  mapOp_apply g.hom (matlisDualOpObjEquiv R E N' φ) x

/-- The comparison with the underlying Matlis dual respects the base-ring action. -/
@[simp]
theorem matlisDualOpObjEquiv_smul (N : ModuleCat.{w} Aᵐᵒᵖ) (c : R)
    (φ : matlisDualOpObj R E N) :
    matlisDualOpObjEquiv R E N (c • φ) = c • matlisDualOpObjEquiv R E N φ := by
  rw [← IsScalarTower.algebraMap_smul A c φ, map_smul, IsScalarTower.algebraMap_smul]

/-- The bundled dual of a right module `N` is the Matlis dual of any right module `N'` linearly
equivalent to it, for any action of `R` on `N'` compatible with `Aᵐᵒᵖ`. -/
def matlisDualOpObjEquivOfLinearEquiv {N' : Type*} [AddCommGroup N'] [Module Aᵐᵒᵖ N'] [Module R N']
    [IsScalarTower R Aᵐᵒᵖ N'] (N : ModuleCat.{w} Aᵐᵒᵖ) (e : N' ≃ₗ[Aᵐᵒᵖ] N) :
    matlisDualOpObj R E N ≃ₗ[A] MatlisDual R E N' :=
  (matlisDualOpObjEquiv R E N).trans (congrOp e)

@[simp]
theorem matlisDualOpObjEquivOfLinearEquiv_apply {N' : Type*} [AddCommGroup N'] [Module Aᵐᵒᵖ N']
    [Module R N'] [IsScalarTower R Aᵐᵒᵖ N'] (N : ModuleCat.{w} Aᵐᵒᵖ) (e : N' ≃ₗ[Aᵐᵒᵖ] N)
    (φ : matlisDualOpObj R E N) (x : N') :
    equivLinearMap R E N' (matlisDualOpObjEquivOfLinearEquiv R E N e φ) x =
      equivLinearMap R E N (matlisDualOpObjEquiv R E N φ) (e x) :=
  congrOp_apply e _ x

/-- The Matlis dual `D_R = Hom_R(-, E)`, from right to left `A`-modules. -/
@[expose, simps]
def matlisDualOp : (ModuleCat.{w} Aᵐᵒᵖ)ᵒᵖ ⥤ ModuleCat.{max w v} A where
  obj N := matlisDualOpObj R E N.unop
  map g := matlisDualOpMap R E g.unop
  map_id N := by
    ext φ
    apply (matlisDualOpObjEquiv R E N.unop).injective
    ext x
    simp
  map_comp g h := by
    ext φ
    apply (matlisDualOpObjEquiv R E _).injective
    ext x
    simp

/-- **The Matlis dual of a surjection is a monomorphism**: precomposition with a surjective map
of right modules is injective. -/
theorem mono_matlisDualOp_map_of_surjective {N N' : ModuleCat.{w} Aᵐᵒᵖ} (π : N ⟶ N')
    (hπ : Function.Surjective π) : Mono ((matlisDualOp R E).map π.op) := by
  rw [ModuleCat.mono_iff_injective]
  intro φ ψ h
  rw [matlisDualOp_map, Quiver.Hom.unop_op] at h
  apply (matlisDualOpObjEquiv R E N').injective
  refine (equivLinearMap R E N').injective
    (LinearMap.lcomp_injective_of_surjective (S := R) (N := E) (π.hom.restrictScalars R) hπ
      (LinearMap.ext fun y ↦ ?_))
  rw [LinearMap.lcomp_apply, LinearMap.lcomp_apply]
  exact (matlisDualOpObjEquiv_map_apply R E π φ y).symm.trans
    ((congrArg (fun χ ↦ equivLinearMap R E _ (matlisDualOpObjEquiv R E _ χ) y) h).trans
      (matlisDualOpObjEquiv_map_apply R E π ψ y))

theorem matlisDualOpMap_add {N N' : ModuleCat.{w} Aᵐᵒᵖ} (g h : N ⟶ N') :
    matlisDualOpMap R E (g + h) = matlisDualOpMap R E g + matlisDualOpMap R E h := by
  ext φ
  apply (matlisDualOpObjEquiv R E _).injective
  ext x
  refine (matlisDualOpObjEquiv_map_apply R E (g + h) φ x).trans ?_
  simp [ModuleCat.hom_add, map_add]

/-- Dualizing the identity of a right module gives the identity of its Matlis dual. -/
@[simp]
theorem matlisDualOpMap_id (N : ModuleCat.{w} Aᵐᵒᵖ) :
    matlisDualOpMap R E (𝟙 N) = 𝟙 (matlisDualOpObj R E N) := by
  simpa only [matlisDualOp_map, unop_id, matlisDualOp, unop_op] using
    (matlisDualOp R E).map_id (op N)

/-- Dualizing a composite of right-module maps reverses the order of composition. -/
@[simp]
theorem matlisDualOpMap_comp {N₁ N₂ N₃ : ModuleCat.{w} Aᵐᵒᵖ}
    (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    matlisDualOpMap R E (f ≫ g) = matlisDualOpMap R E g ≫ matlisDualOpMap R E f := by
  simpa only [← op_comp, matlisDualOp_map, Quiver.Hom.unop_op, matlisDualOp, unop_op] using
    (matlisDualOp R E).map_comp g.op f.op

instance : (matlisDualOp R E (A := A)).Additive where
  map_add := matlisDualOpMap_add R E _ _

/-- Dualizing a zero map of right modules gives the zero map between their Matlis duals. -/
@[simp]
theorem matlisDualOpMap_zero (N N' : ModuleCat.{w} Aᵐᵒᵖ) :
    matlisDualOpMap R E (0 : N ⟶ N') = 0 := by
  have h := (matlisDualOp R E).map_zero (op N') (op N)
  simp only [matlisDualOp_map, Limits.unop_zero] at h
  exact h

/-- Dualizing right-module morphisms respects scalar multiplication over the base ring. -/
@[simp]
theorem matlisDualOpMap_smul {N N' : ModuleCat.{w} Aᵐᵒᵖ} (c : R) (f : N ⟶ N') :
    matlisDualOpMap R E (c • f) = c • matlisDualOpMap R E f := by
  ext φ : 2
  apply (matlisDualOpObjEquiv R E N).injective
  ext x
  simp only [matlisDualOpObjEquiv_map_apply, hom_smul, LinearMap.smul_apply,
    matlisDualOpObjEquiv_smul, map_smul]

instance : (matlisDualOp R E (A := A)).Linear R where
  map_smul := fun f c ↦ matlisDualOpMap_smul R E c f.unop

/-- The dual of an endomorphism acting as multiplication by `r : R` is multiplication by `r`. -/
theorem matlisDualOpMap_eq_smul_id {N : ModuleCat.{w} Aᵐᵒᵖ} (r : R) (g : N ⟶ N)
    (hg : ∀ x, g x = r • x) : matlisDualOpMap R E g = r • 𝟙 _ := by
  have h : g = r • 𝟙 N := by
    ext x
    simp [hg]
  rw [h, matlisDualOpMap_smul, matlisDualOpMap_id]

/-- The dual of a finitely generated right module over an `R`-algebra `A` that is finitely
generated as an `R`-module, with values in a Noetherian `R`-module, is finitely generated over
`A`. -/
theorem finite_matlisDualOpObj [IsNoetherian R E] [Module.Finite R A] (N : ModuleCat.{w} Aᵐᵒᵖ)
    [Module.Finite Aᵐᵒᵖ N] : Module.Finite A (matlisDualOpObj R E N) := by
  have : Module.Finite R Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have : Module.Finite R N := Module.Finite.trans Aᵐᵒᵖ N
  have : Module.Finite A (MatlisDual R E N) := Module.Finite.of_restrictScalars_finite R _ _
  exact Module.Finite.equiv (matlisDualOpObjEquiv R E N).symm


end Right

section Eval

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]
  [Module.Injective R E] [Small.{v} R] {A : Type t} [Ring A] [Algebra R A]
  (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)

include hE

/-- Matlis biduality for a left `A`-module `M` of finite length over `R`, as an isomorphism
`M ≅ D_R (D_R M)` of bundled modules. -/
def matlisDualEvalIso (M : ModuleCat.{max v w} A) (hM : IsFiniteLength R M) :
    M ≅ matlisDualOpObj R E (matlisDualObj R E M) :=
  ((MatlisDual.evalEquiv hE hM).trans
    ((MatlisDual.congrOp (matlisDualObjEquiv R E M)).trans
      (matlisDualOpObjEquiv R E (matlisDualObj R E M)).symm)).toModuleIso

/-- The isomorphism `M ≅ D_R (D_R M)` is evaluation. -/
@[simp]
theorem matlisDualEvalIso_hom_apply (M : ModuleCat.{max v w} A)
    (hM : IsFiniteLength R M) (x : M) (φ : matlisDualObj R E M) :
    equivLinearMap R E _ (matlisDualOpObjEquiv R E _ ((matlisDualEvalIso hE M hM).hom x)) φ =
      equivLinearMap R E M (matlisDualObjEquiv R E M φ) x := by
  simp [matlisDualEvalIso]

/-- Matlis biduality for a right `A`-module `N` of finite length over `R`, as an isomorphism
`N ≅ D_R (D_R N)` of bundled modules. -/
def matlisDualEvalIsoOp (N : ModuleCat.{max v w} Aᵐᵒᵖ) (hN : IsFiniteLength R N) :
    N ≅ matlisDualObj R E (matlisDualOpObj R E N) :=
  ((MatlisDual.evalEquivOp (A := A) hE hN).trans
    ((MatlisDual.congr (matlisDualOpObjEquiv R E N)).trans
      (matlisDualObjEquiv R E (matlisDualOpObj R E N)).symm)).toModuleIso

/-- The isomorphism `N ≅ D_R (D_R N)` is evaluation. -/
@[simp]
theorem matlisDualEvalIsoOp_hom_apply (N : ModuleCat.{max v w} Aᵐᵒᵖ)
    (hN : IsFiniteLength R N) (x : N) (φ : matlisDualOpObj R E N) :
    equivLinearMap R E _ (matlisDualObjEquiv R E _ ((matlisDualEvalIsoOp hE N hN).hom x)) φ =
      equivLinearMap R E N (matlisDualOpObjEquiv R E N φ) x := by
  simp [matlisDualEvalIsoOp]

/-- The isomorphism `M ≅ D_R (D_R M)` is natural in `M`. -/
theorem matlisDualEvalIso_hom_naturality {M M' : ModuleCat.{max v w} A} (g : M ⟶ M')
    (hM : IsFiniteLength R M) (hM' : IsFiniteLength R M') :
    g ≫ (matlisDualEvalIso hE M' hM').hom =
      (matlisDualEvalIso hE M hM).hom ≫ matlisDualOpMap R E (matlisDualMap R E g) := by
  ext x
  apply (matlisDualOpObjEquiv R E _).injective
  ext φ
  simp

/-- The isomorphism `N ≅ D_R (D_R N)` is natural in `N`. -/
theorem matlisDualEvalIsoOp_hom_naturality {N N' : ModuleCat.{max v w} Aᵐᵒᵖ}
    (g : N ⟶ N') (hN : IsFiniteLength R N) (hN' : IsFiniteLength R N') :
    g ≫ (matlisDualEvalIsoOp hE N' hN').hom =
      (matlisDualEvalIsoOp hE N hN).hom ≫ matlisDualMap R E (matlisDualOpMap R E g) := by
  ext x
  apply (matlisDualObjEquiv R E _).injective
  ext φ
  simp

/-- Evaluation on the dual `D_R M` of `M` is precomposition with the inverse of evaluation on `M`.
This is the triangle identity of the Matlis duality. -/
theorem matlisDualEvalIsoOp_matlisDualObj_hom (M : ModuleCat.{max v w} A)
    (hM : IsFiniteLength R M) (hM' : IsFiniteLength R (matlisDualObj R E M)) :
    (matlisDualEvalIsoOp hE (A := A) (matlisDualObj R E M) hM').hom =
      matlisDualMap R E (matlisDualEvalIso hE M hM).inv := by
  ext φ
  apply (matlisDualObjEquiv R E _).injective
  ext Ψ
  obtain ⟨x, rfl⟩ : ∃ x, (matlisDualEvalIso hE M hM).hom x = Ψ :=
    ⟨(matlisDualEvalIso hE M hM).inv Ψ, (matlisDualEvalIso hE M hM).inv_hom_id_apply Ψ⟩
  simp

end Eval

end ModuleCat
