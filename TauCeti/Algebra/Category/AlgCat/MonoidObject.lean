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
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.CategoryTheory.Monoidal.Internal.Opposite
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings

/-!
# Operations on algebras as operations on monoid objects

Mathlib's equivalence `ModuleCat.monModuleEquivalenceAlgebra` identifies `R`-algebras, not
necessarily commutative, with monoid objects in `R`-modules. Under its inverse

* the base change `S ⊗[R] A` is the image of `A` under the monoidal functor of extension of scalars
  (`AlgCat.extendScalarsMapMonIso`);
* the algebra `R` is the tensor unit (`AlgCat.monTensorUnitIso`);
* the tensor product `A ⊗[R] B` is the tensor product of monoid objects
  (`AlgCat.monTensorObjIso`);
* the opposite algebra `Aᵐᵒᵖ` is the opposite monoid object `CategoryTheory.Mon.opposite`
  (`AlgCat.monOppositeIso`).
-/

public section

open CategoryTheory MonoidalCategory ModuleCat
open ModuleCat.MonModuleEquivalenceAlgebra (inverse)
open scoped ChangeOfRings MonObj TensorProduct

universe u

namespace AlgCat

noncomputable section

variable (R : Type u) [CommRing R] (A B : Type u) [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- The unit of the monoid object of an `R`-algebra is its structure map. -/
private theorem one_inverse_apply (r : R) :
    η[(inverse.obj (AlgCat.of R A)).X] r = algebraMap R A r :=
  rfl

/-- The multiplication of the monoid object of an `R`-algebra is that of the algebra. -/
private theorem mul_inverse_tmul (a b : A) :
    μ[(inverse.obj (AlgCat.of R A)).X] (a ⊗ₜ[R] b) = a * b :=
  rfl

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
  exact congrArg (fun a : A₀ ↦ (1 : S) ⊗ₜ[R, algebraMap R S] a)
    ((one_inverse_apply R A 1).trans (map_one (algebraMap R A))).symm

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
  -- This only folds the local definitions `A₀`, `G`, `e` and `φ`.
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
      exact ((ExtendScalars.map_tmul (algebraMap R S) μ[A₀] (s * t) (a ⊗ₜ[R] b)).trans
        (congrArg (fun c : A₀ ↦ (s * t) ⊗ₜ[R, algebraMap R S] c) (mul_inverse_tmul R A a b))).symm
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

/-- On underlying modules `extendScalarsMapMonIso` is `ModuleCat.extendScalarsAlgebraMapIso`, which
sends `s ⊗ a` to `s ⊗ a`. -/
@[simp]
theorem extendScalarsMapMonIso_hom_hom (S : Type u) [CommRing S] [Algebra R S] :
    (extendScalarsMapMonIso R A S).hom.hom =
      (extendScalarsAlgebraMapIso (S := S) (ModuleCat.of R A)).hom :=
  (rfl)

@[simp]
theorem extendScalarsMapMonIso_inv_hom (S : Type u) [CommRing S] [Algebra R S] :
    (extendScalarsMapMonIso R A S).inv.hom =
      (extendScalarsAlgebraMapIso (S := S) (ModuleCat.of R A)).inv :=
  (rfl)

/-- The monoid object of `R`, as an algebra over itself, is the tensor unit. -/
def monTensorUnitIso : inverse.obj (AlgCat.of R R) ≅ 𝟙_ (Mon (ModuleCat.{u} R)) :=
  Mon.mkIso (Iso.refl (ModuleCat.of R R))
    -- On `1 : R` both units are `1`: the structure map of `R` over itself is the identity.
    (ModuleCat.hom_ext (LinearMap.ext_ring rfl))
    -- On `a ⊗ₜ b` this is `a * b = a • b`: the tensor unit multiplies by the left unitor.
    (ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl)

/-- On underlying modules `monTensorUnitIso` is the identity of `R`. -/
@[simp]
theorem monTensorUnitIso_hom_hom :
    (monTensorUnitIso R).hom.hom = 𝟙 (ModuleCat.of R R) :=
  (rfl)

@[simp]
theorem monTensorUnitIso_inv_hom :
    (monTensorUnitIso R).inv.hom = 𝟙 (ModuleCat.of R R) :=
  (rfl)

/-- The unit of the monoid object of `A ⊗[R] B` is `r ↦ r • (1 ⊗ₜ 1)`, the unit of a tensor product
of monoid objects. -/
private theorem leftUnitor_inv_comp_tensorHom_one :
    (λ_ (𝟙_ (ModuleCat.{u} R))).inv ≫
        (η[(inverse.obj (AlgCat.of R A)).X] ⊗ₘ η[(inverse.obj (AlgCat.of R B)).X]) =
      η[(inverse.obj (AlgCat.of R (A ⊗[R] B))).X] := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, one_inverse_apply, one_inverse_apply,
    map_one, map_one]
  exact ((one_inverse_apply R (A ⊗[R] B) 1).trans
    ((map_one (algebraMap R (A ⊗[R] B))).trans Algebra.TensorProduct.one_def)).symm

/-- The multiplication of the monoid object of `A ⊗[R] B` is
`(a ⊗ₜ b) ⊗ₜ (a' ⊗ₜ b') ↦ (a * a') ⊗ₜ (b * b')`, that of a tensor product of monoid objects. -/
private theorem tensorμ_comp_tensorHom_mul :
    tensorμ (inverse.obj (AlgCat.of R A)).X (inverse.obj (AlgCat.of R B)).X
        (inverse.obj (AlgCat.of R A)).X (inverse.obj (AlgCat.of R B)).X ≫
          (μ[(inverse.obj (AlgCat.of R A)).X] ⊗ₘ μ[(inverse.obj (AlgCat.of R B)).X]) =
      μ[(inverse.obj (AlgCat.of R (A ⊗[R] B))).X] := by
  rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
  refine ModuleCat.hom_ext (TensorProduct.ext_fourfold' fun (a : A) (b : B) a' b' ↦ ?_)
  exact (Algebra.TensorProduct.tmul_mul_tmul (R := R) a a' b b').symm

/-- The monoid object of the tensor product of two `R`-algebras is the tensor product of their
monoid objects. -/
def monTensorObjIso :
    inverse.obj (AlgCat.of R A) ⊗ inverse.obj (AlgCat.of R B) ≅
      inverse.obj (AlgCat.of R (A ⊗[R] B)) :=
  Mon.mkIso (Iso.refl (ModuleCat.of R (A ⊗[R] B)))
    (by
      rw [Mon.tensorObj_one, leftUnitor_inv_comp_tensorHom_one, Iso.refl_hom]
      exact Category.comp_id _)
    (by
      rw [Mon.tensorObj_mul, tensorμ_comp_tensorHom_mul, Iso.refl_hom]
      -- Only composites with identities remain.
      exact (Category.comp_id _).trans (by rw [id_tensorHom_id, Category.id_comp] :
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ[(inverse.obj (AlgCat.of R (A ⊗[R] B))).X] = _).symm)

/-- On underlying modules `monTensorObjIso` is the identity of `A ⊗[R] B`. -/
@[simp]
theorem monTensorObjIso_hom_hom :
    (monTensorObjIso R A B).hom.hom = 𝟙 (ModuleCat.of R (A ⊗[R] B)) :=
  (rfl)

@[simp]
theorem monTensorObjIso_inv_hom :
    (monTensorObjIso R A B).inv.hom = 𝟙 (ModuleCat.of R (A ⊗[R] B)) :=
  (rfl)

/-- The monoid object of the opposite of an `R`-algebra is the opposite of its monoid object. -/
def monOppositeIso :
    (inverse.obj (AlgCat.of R A)).opposite ≅ inverse.obj (AlgCat.of R Aᵐᵒᵖ) :=
  Mon.mkIso (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toModuleIso
    -- On `1 : R` this is `op (algebraMap R A 1) = algebraMap R Aᵐᵒᵖ 1`, the definition of the
    -- structure map of `Aᵐᵒᵖ`.
    (ModuleCat.hom_ext (LinearMap.ext_ring rfl))
    -- On `a ⊗ₜ b` this is `op (b * a) = op a * op b`, the definition of the multiplication of
    -- `Aᵐᵒᵖ`: the opposite monoid object multiplies after the braiding `a ⊗ₜ b ↦ b ⊗ₜ a`.
    (ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl)

/-- On underlying modules `monOppositeIso` is `a ↦ op a`. -/
@[simp]
theorem monOppositeIso_hom_hom :
    (monOppositeIso R A).hom.hom =
      (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toModuleIso.hom :=
  (rfl)

@[simp]
theorem monOppositeIso_inv_hom :
    (monOppositeIso R A).inv.hom =
      (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toModuleIso.inv :=
  (rfl)

end

end AlgCat
