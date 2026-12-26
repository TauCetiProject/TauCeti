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
public import TauCeti.CategoryTheory.Monoidal.Mon.Opposite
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
  let G := extendScalars.{u, u, u} (algebraMap R S)
  -- The carriers of `G.obj M` and of `A₀` agree with `S ⊗[R] M` and `A` only after unfolding, which
  -- blocks `rw` with the lemmas on `G`. So the comparison and the pure tensors are named with the
  -- types used here.
  let i (x : S ⊗[R] A) : G.obj A₀ := (extendScalarsAlgebraMapIso (S := S) A₀).inv x
  let T (M : ModuleCat.{u} R) (s : S) (m : M) : G.obj M := s ⊗ₜ[R, algebraMap R S] m
  have hi (s : S) (a : A) : i (s ⊗ₜ[R] a) = T A₀ s a := extendScalarsAlgebraMapIso_inv_tmul A₀ s a
  have hε (s : S) : Functor.LaxMonoidal.ε G s = T (𝟙_ _) s (1 : R) :=
    extendScalars_ε_apply (algebraMap R S) s
  have hη (s : S) (r : R) : G.map η[A₀] (T (𝟙_ _) s r) = T A₀ s (η[A₀] r) :=
    ExtendScalars.map_tmul (algebraMap R S) η[A₀] s r
  change i (algebraMap S (S ⊗[R] A) 1) = G.map η[A₀] (Functor.LaxMonoidal.ε G (1 : S))
  rw [map_one, Algebra.TensorProduct.one_def, hi, hε, hη, one_inverse_apply, map_one]

/-- The comparison of `S ⊗[R] A` with the extension of scalars of `A` is compatible with the
multiplication of the image of the monoid object of `A` under extension of scalars. -/
private theorem mul_comp_extendScalarsAlgebraMapIso_inv (S : Type u) [CommRing S] [Algebra R S] :
    letI A₀ := (inverse.obj (AlgCat.of R A)).X
    letI G := extendScalars.{u, u, u} (algebraMap R S)
    letI e := (extendScalarsAlgebraMapIso (S := S) A₀).symm
    μ[(inverse.obj (AlgCat.of S (S ⊗[R] A))).X] ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ G A₀ A₀ ≫ G.map μ[A₀] := by
  let A₀ := (inverse.obj (AlgCat.of R A)).X
  let G := extendScalars.{u, u, u} (algebraMap R S)
  -- As in `extendScalarsAlgebraMapIso_inv_one`, the maps and pure tensors are named with the types
  -- used here, since `rw` does not see through the carriers of `G.obj M` and `A₀`.
  let i (x : S ⊗[R] A) : G.obj A₀ := (extendScalarsAlgebraMapIso (S := S) A₀).inv x
  let m (u v : G.obj A₀) : G.obj (A₀ ⊗ A₀) := Functor.LaxMonoidal.μ G A₀ A₀
    (TensorProduct.tmul S (M := G.obj A₀) (N := G.obj A₀) u v)
  let T (M : ModuleCat.{u} R) (s : S) (m : M) : G.obj M := s ⊗ₜ[R, algebraMap R S] m
  have hi (s : S) (a : A) : i (s ⊗ₜ[R] a) = T A₀ s a := extendScalarsAlgebraMapIso_inv_tmul A₀ s a
  have hm (s t : S) (a b : A) : m (T A₀ s a) (T A₀ t b) = T (A₀ ⊗ A₀) (s * t) (a ⊗ₜ[R] b) :=
    extendScalars_μ_tmul (algebraMap R S) A₀ A₀ s t a b
  have hμ (s : S) (c : ↑(A₀ ⊗ A₀)) : G.map μ[A₀] (T (A₀ ⊗ A₀) s c) = T A₀ s (μ[A₀] c) :=
    ExtendScalars.map_tmul (algebraMap R S) μ[A₀] s c
  -- The extensionality lemma for `S ⊗[R] A` needs the target as an `R`-module.
  let _ : Module R (G.obj A₀) := Module.compHom _ (algebraMap R S)
  have _ : IsScalarTower R S (G.obj A₀) := .of_algebraMap_smul fun _ _ ↦ rfl
  refine ModuleCat.hom_ext (TensorProduct.ext (TensorProduct.AlgebraTensorModule.ext
    fun s (a : A) ↦ TensorProduct.AlgebraTensorModule.ext fun t (b : A) ↦ ?_))
  -- Evaluate both composites on `(s ⊗ₜ a) ⊗ₜ (t ⊗ₜ b)`.
  change i ((s ⊗ₜ[R] a) * (t ⊗ₜ[R] b)) =
    G.map μ[A₀] (m (i (s ⊗ₜ[R] a)) (i (t ⊗ₜ[R] b)))
  rw [Algebra.TensorProduct.tmul_mul_tmul, hi, hi, hi, hm, hμ, mul_inverse_tmul]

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
    (mul_comp_extendScalarsAlgebraMapIso_inv R A S)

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
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  -- The carriers of `inverse.obj (AlgCat.of R A)` and of `𝟙_ (ModuleCat R)` agree with `A` and `R`
  -- only after unfolding, so `rw` with `one_inverse_apply` fails or leaves a goal that is not
  -- syntactically an equality of the same terms. The three units are evaluated by terms instead.
  change η[(inverse.obj (AlgCat.of R A)).X] (1 : R) ⊗ₜ[R]
      η[(inverse.obj (AlgCat.of R B)).X] (1 : R) =
    η[(inverse.obj (AlgCat.of R (A ⊗[R] B))).X] (1 : R)
  have h (C : Type u) [Ring C] [Algebra R C] :
      @Eq C (η[(inverse.obj (AlgCat.of R C)).X] (1 : R)) 1 :=
    (one_inverse_apply R C 1).trans (map_one (algebraMap R C))
  exact (congrArg₂ (fun (a : A) (b : B) ↦ a ⊗ₜ[R] b) (h A) (h B)).trans
    (Algebra.TensorProduct.one_def.symm.trans (h (A ⊗[R] B)).symm)

/-- The multiplication of the monoid object of `A ⊗[R] B` is
`(a ⊗ₜ b) ⊗ₜ (a' ⊗ₜ b') ↦ (a * a') ⊗ₜ (b * b')`, that of a tensor product of monoid objects. -/
private theorem tensorμ_comp_tensorHom_mul :
    tensorμ (inverse.obj (AlgCat.of R A)).X (inverse.obj (AlgCat.of R B)).X
        (inverse.obj (AlgCat.of R A)).X (inverse.obj (AlgCat.of R B)).X ≫
          (μ[(inverse.obj (AlgCat.of R A)).X] ⊗ₘ μ[(inverse.obj (AlgCat.of R B)).X]) =
      μ[(inverse.obj (AlgCat.of R (A ⊗[R] B))).X] := by
  rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
  refine ModuleCat.hom_ext (TensorProduct.ext_fourfold' fun (a : A) (b : B) a' b' ↦ ?_)
  -- Evaluate both composites on `(a ⊗ₜ b) ⊗ₜ (a' ⊗ₜ b')`. As the carriers agree with `A` and `B`
  -- only after unfolding, `rw` cannot do this with `TensorProduct.tensorTensorTensorComm_tmul` and
  -- `ModuleCat.MonoidalCategory.tensorHom_tmul`, nor evaluate the multiplications afterwards.
  change μ[(inverse.obj (AlgCat.of R A)).X] (a ⊗ₜ[R] a') ⊗ₜ[R]
      μ[(inverse.obj (AlgCat.of R B)).X] (b ⊗ₜ[R] b') =
    μ[(inverse.obj (AlgCat.of R (A ⊗[R] B))).X] ((a ⊗ₜ[R] b) ⊗ₜ[R] (a' ⊗ₜ[R] b'))
  exact (congrArg₂ (fun (a : A) (b : B) ↦ a ⊗ₜ[R] b) (mul_inverse_tmul R A a a')
    (mul_inverse_tmul R B b b')).trans <|
      (Algebra.TensorProduct.tmul_mul_tmul (R := R) a a' b b').symm.trans
        (mul_inverse_tmul R (A ⊗[R] B) (a ⊗ₜ b) (a' ⊗ₜ b')).symm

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
