/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Internal.Opposite
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings

/-!
# Operations on algebras as operations on monoid objects

Mathlib's equivalence `ModuleCat.monModuleEquivalenceAlgebra` identifies `R`-algebras, not
necessarily commutative, with monoid objects in `R`-modules. Under its inverse

* the base change `S ⊗[R] A` is the image of `A` under the monoidal functor of extension of scalars
  (`AlgCat.extendScalarsMapMonIso`);
* the algebra `R` is the tensor unit (`AlgCat.selfIso`);
* the tensor product `A ⊗[R] B` is the tensor product of monoid objects
  (`AlgCat.tensorObjIso`);
* the opposite algebra `Aᵐᵒᵖ` is the opposite monoid object `CategoryTheory.Mon.opposite`
  (`AlgCat.oppositeIso`).
-/

public section

open CategoryTheory MonoidalCategory ModuleCat
open ModuleCat.MonModuleEquivalenceAlgebra (inverse)
open scoped ChangeOfRings MonObj TensorProduct

universe u

namespace AlgCat

noncomputable section

variable (R : Type u) [CommRing R] (A B : Type u) [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- The comparison of `S ⊗[R] A` with the extension of scalars of `A` takes `1` to the unit of the
image of the monoid object of `A` under extension of scalars. -/
private theorem extendScalarsAlgebraMapIso_inv_one (S : Type u) [CommRing S] [Algebra R S] :
    (extendScalarsAlgebraMapIso (S := S) (inverse.obj (AlgCat.of R A)).X).inv
        (algebraMap S (S ⊗[R] A) 1) =
      (extendScalars.{u, u, u} (algebraMap R S)).map η[(inverse.obj (AlgCat.of R A)).X]
        (Functor.LaxMonoidal.ε (extendScalars.{u, u, u} (algebraMap R S)) (1 : S)) := by
  let A₀ := (inverse.obj (AlgCat.of R A)).X
  rw [map_one, Algebra.TensorProduct.one_def, extendScalars_ε_apply]
  refine (extendScalarsAlgebraMapIso_inv_tmul A₀ 1 (1 : A)).trans (Eq.trans ?_
    (ExtendScalars.map_tmul (algebraMap R S) η[A₀] 1 (1 : R)).symm)
  exact congrArg (fun a : A₀ ↦ (1 : S) ⊗ₜ[R, algebraMap R S] a) (map_one (algebraMap R A)).symm

/-- The comparison of `S ⊗[R] A` with the extension of scalars of `A` takes products to the
multiplication of the image of the monoid object of `A` under extension of scalars. -/
private theorem extendScalarsAlgebraMapIso_inv_mul (S : Type u) [CommRing S] [Algebra R S]
    (x y : S ⊗[R] A) :
    letI A₀ := (inverse.obj (AlgCat.of R A)).X
    letI G := extendScalars.{u, u, u} (algebraMap R S)
    letI e := (extendScalarsAlgebraMapIso (S := S) A₀).symm
    e.hom (x * y) = G.map μ[A₀] (Functor.LaxMonoidal.μ G A₀ A₀
      (TensorProduct.tmul S (M := G.obj A₀) (N := G.obj A₀) (e.hom x) (e.hom y))) := by
  let A₀ := (inverse.obj (AlgCat.of R A)).X
  let G := extendScalars.{u, u, u} (algebraMap R S)
  let e := (extendScalarsAlgebraMapIso (S := S) A₀).symm
  let φ (u v : G.obj A₀) : G.obj A₀ := G.map μ[A₀] (Functor.LaxMonoidal.μ G A₀ A₀
    (TensorProduct.tmul S (M := G.obj A₀) (N := G.obj A₀) u v))
  change e.hom (x * y) = φ (e.hom x) (e.hom y)
  have he (u v : S ⊗[R] A) : e.hom (u + v) = e.hom u + e.hom v := map_add e.hom.hom u v
  have hφ₁ (u v w : G.obj A₀) : φ (u + v) w = φ u w + φ v w :=
    (congrArg (Functor.LaxMonoidal.μ G A₀ A₀ ≫ G.map μ[A₀]).hom
      (TensorProduct.add_tmul u v w)).trans (map_add _ _ _)
  have hφ₂ (u v w : G.obj A₀) : φ u (v + w) = φ u v + φ u w :=
    (congrArg (Functor.LaxMonoidal.μ G A₀ A₀ ≫ G.map μ[A₀]).hom
      (TensorProduct.tmul_add u v w)).trans (map_add _ _ _)
  induction x with
  | tmul s a =>
    induction y with
    | tmul t b =>
      have h₁ := extendScalarsAlgebraMapIso_inv_tmul A₀ s a
      have h₂ := extendScalarsAlgebraMapIso_inv_tmul A₀ t b
      have h₃ := extendScalarsAlgebraMapIso_inv_tmul A₀ (s * t) (a * b)
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      refine h₃.trans ?_
      refine Eq.trans ?_ (congrArg (fun z ↦ G.map μ[A₀] z)
        ((congrArg₂ (fun u v ↦ Functor.LaxMonoidal.μ G A₀ A₀
          (TensorProduct.tmul S (M := G.obj A₀) (N := G.obj A₀) u v)) h₁ h₂).trans
            (extendScalars_μ_tmul (algebraMap R S) A₀ A₀ s t a b))).symm
      exact (ExtendScalars.map_tmul (algebraMap R S) μ[A₀] (s * t)
        (a ⊗ₜ[R] b)).symm
    | add y z hy hz =>
      rw [mul_add, he, he, hφ₂]
      exact congrArg₂ _ hy hz
  | add x z hx hz =>
    rw [add_mul, he, he, hφ₁]
    exact congrArg₂ _ hx hz

/-- Extension of scalars takes the monoid object of an `R`-algebra `A` to the monoid object of the
`S`-algebra `S ⊗[R] A`. -/
def extendScalarsMapMonIso (S : Type u) [CommRing S] [Algebra R S] :
    (extendScalars.{u, u, u} (algebraMap R S)).mapMon.obj (inverse.obj (AlgCat.of R A)) ≅
      inverse.obj (AlgCat.of S (S ⊗[R] A)) :=
  -- The unit and multiplication of the image under `G.mapMon` are `ε G ≫ G.map η` and
  -- `μ G ≫ G.map μ` by definition.
  Iso.symm <| Mon.mkIso
    (extendScalarsAlgebraMapIso (S := S) (inverse.obj (AlgCat.of R A)).X).symm
    (ModuleCat.hom_ext (LinearMap.ext_ring (extendScalarsAlgebraMapIso_inv_one R A S)))
    (ModuleCat.MonoidalCategory.tensor_ext (extendScalarsAlgebraMapIso_inv_mul R A S))

/-- The monoid object of `R`, as an algebra over itself, is the tensor unit. -/
def selfIso : inverse.obj (AlgCat.of R R) ≅ 𝟙_ (Mon (ModuleCat.{u} R)) :=
  Mon.mkIso (Iso.refl (ModuleCat.of R R))
    (ModuleCat.hom_ext (LinearMap.ext_ring rfl))
    (ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl)

/-- The monoid object of the tensor product of two `R`-algebras is the tensor product of their
monoid objects. -/
def tensorObjIso :
    inverse.obj (AlgCat.of R A) ⊗ inverse.obj (AlgCat.of R B) ≅
      inverse.obj (AlgCat.of R (A ⊗[R] B)) :=
  Mon.mkIso (Iso.refl (ModuleCat.of R (A ⊗[R] B)))
    (by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      -- The unit of a tensor product of monoid objects takes `1` to `η 1 ⊗ₜ η 1`.
      change algebraMap R A 1 ⊗ₜ[R] algebraMap R B 1 = algebraMap R (A ⊗[R] B) 1
      rw [map_one, map_one, map_one, Algebra.TensorProduct.one_def])
    (by
      let A₀ := (inverse.obj (AlgCat.of R A)).X
      let B₀ := (inverse.obj (AlgCat.of R B)).X
      let T := (inverse.obj (AlgCat.of R (A ⊗[R] B))).X
      -- The multiplication of a tensor product of monoid objects is `tensorμ ≫ (μ ⊗ₘ μ)`.
      have h : tensorμ A₀ B₀ A₀ B₀ ≫ (μ[A₀] ⊗ₘ μ[B₀]) = μ[T] := by
        rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
        refine ModuleCat.hom_ext (TensorProduct.ext_fourfold' fun (a : A) (b : B) a' b' ↦ ?_)
        exact (Algebra.TensorProduct.tmul_mul_tmul (R := R) a a' b b').symm
      refine (Category.comp_id _).trans (h.trans ?_)
      exact ((congrArg (· ≫ μ[T]) (id_tensorHom_id T T)).trans (Category.id_comp _)).symm)

/-- The monoid object of the opposite of an `R`-algebra is the opposite of its monoid object. -/
def oppositeIso :
    (inverse.obj (AlgCat.of R A)).opposite ≅ inverse.obj (AlgCat.of R Aᵐᵒᵖ) :=
  Mon.mkIso (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toModuleIso
    (ModuleCat.hom_ext (LinearMap.ext_ring rfl))
    (ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl)

end

end AlgCat
