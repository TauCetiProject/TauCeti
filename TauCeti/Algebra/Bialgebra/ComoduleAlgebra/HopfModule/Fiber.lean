/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.PointHom

/-!
# The action of arrows on the fibres of a relative Hopf module

Let `H` be a bialgebra, let `A` be a commutative right `H`-comodule algebra, and let `N` be a
relative Hopf module over `A`. The fibre of `N` at a point `A → S` is the `S`-module `S ⊗[A] N`. An
arrow `(φ, g)` from the point of `S` to the point of `T` (`TauCeti.ComoduleAlgebra.PointHom`) acts
on the fibres by the `φ`-semilinear map

`S ⊗[A] N → T ⊗[A] N`, `s ⊗ n ↦ ∑ φ (s) * g (n₁) ⊗ n₀`.

This file constructs the map and proves that it respects identities, composition and the morphisms
of relative Hopf modules. If `H` is a Hopf algebra and `φ` is bijective, then the map is
bijective. For `S = T` it is the semilinear action of the stabilizer of a point on the fibre at
this point. The universal arrow `A → A ⊗[R] H` gives back the coaction of `N`
(`TauCeti.IsRelativeHopfModule.fiberMap_universal_one_tmul`).

For `A = R` and `φ = id` this is the action `TauCeti.Comodule.endOfPoint` of the points of a
bialgebra on the scalar extension of a comodule.

## Main definitions

* `TauCeti.IsRelativeHopfModule.evalFiber`: the map `n ⊗ c ↦ l (c) ⊗ n` for a linear map `l`.
* `TauCeti.IsRelativeHopfModule.fiberMap`: the action of an arrow on the fibres.

## Main results

* `TauCeti.IsRelativeHopfModule.fiberMap_refl`, `TauCeti.IsRelativeHopfModule.fiberMap_trans`: the
  action respects identities and composition.
* `TauCeti.IsRelativeHopfModule.baseChange_fiberMap`: the action is natural.
* `TauCeti.IsRelativeHopfModule.fiberMap_bijective`: an arrow with a bijective algebra morphism acts
  by a bijection.

## References

* P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift II, 1990, §§1.6-1.7, for the
  representations of a groupoid.
-/

public section

open scoped TensorProduct
open WithConv Algebra.TensorProduct

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact)
open ComoduleAlgebra (PointHom)

variable {R H A S T U : Type*} [CommSemiring R]

section Eval

variable {C N : Type*} [AddCommMonoid C] [Module R C] [CommSemiring A] [Algebra R A]
  [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

variable (A N) in
/-- The map `N ⊗[R] C → T ⊗[A] N`, `n ⊗ c ↦ l (c) ⊗ n`, for a linear map `l : C → T` into an
`A`-algebra. -/
noncomputable def evalFiber (l : C →ₗ[R] T) : N ⊗[R] C →ₗ[R] T ⊗[A] N :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun n c ↦ l c ⊗ₜ[A] n)
    (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _) (fun _ _ _ ↦ TensorProduct.tmul_smul _ _ _)
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul'])

/-- The value of `evalFiber l` on a pure tensor. -/
@[simp]
theorem evalFiber_tmul (l : C →ₗ[R] T) (n : N) (c : C) :
    evalFiber A N l (n ⊗ₜ c) = l c ⊗ₜ[A] n :=
  (rfl)

/-- Evaluation at a composite `l ∘ f`. -/
theorem evalFiber_comp {D : Type*} [AddCommMonoid D] [Module R D] (l : C →ₗ[R] T) (f : D →ₗ[R] C)
    (w : N ⊗[R] D) : evalFiber A N (l ∘ₗ f) w = evalFiber A N l (f.lTensor N w) := by
  induction w with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n d => simp

/-- Evaluation is natural in the module. -/
theorem baseChange_evalFiber {N' : Type*} [AddCommMonoid N'] [Module R N'] [Module A N']
    [IsScalarTower R A N'] (f : N →ₗ[A] N') (l : C →ₗ[R] T) (w : N ⊗[R] C) :
    f.baseChange T (evalFiber A N l w) =
      evalFiber A N' l ((f.restrictScalars R).rTensor C w) := by
  induction w with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n c => simp

end Eval

section Bialgebra

variable [Semiring H] [Bialgebra R H] [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring S] [Algebra R S] [Algebra A S]
  [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
  [CommSemiring U] [Algebra R U] [Algebra A U] [IsScalarTower R A U]
  {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N]

/-- The evaluation of the coaction at a point `g` is semilinear for `a ↦ ∑ a₀ * g (a₁)`. -/
theorem evalFiber_coact_smul (g : H →ₐ[R] T) (a : A) (n : N) :
    evalFiber A N g.toLinearMap (coact (a • n)) =
      productMap (IsScalarTower.toAlgHom R A T) g (coact (R := R) (C := H) a) •
        evalFiber A N g.toLinearMap (coact n) := by
  rw [coact_smul, Comodule.tensorCoact_tmul]
  induction coact (R := R) (C := H) a with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, add_smul, hx, hy]
  | tmul a h =>
    induction coact (R := R) (C := H) n with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
    | tmul n h' =>
      simp [TensorProduct.smul_tmul', Algebra.smul_def, mul_assoc]

variable (N) in
/-- The additive map underlying the action of an arrow on the fibres. -/
private noncomputable def fiberAddHom (x : PointHom R H A S T) : S ⊗[A] N →+ T ⊗[A] N :=
  TensorProduct.liftAddHom
    { toFun := fun s ↦ (DistribSMul.toAddMonoidHom (T ⊗[A] N) (x.toAlgHom s)).comp
        (evalFiber A N x.point.toLinearMap ∘ₗ coact (R := R) (C := H)).toAddMonoidHom
      map_zero' := AddMonoidHom.ext fun n ↦ by simp
      map_add' := fun s t ↦ AddMonoidHom.ext fun n ↦ by simp [add_smul] }
    fun a s n ↦ by
      -- The compatibility field of `liftAddHom` states the goal for applied composites.
      change x.toAlgHom (a • s) • evalFiber A N x.point.toLinearMap (coact n) =
        x.toAlgHom s • evalFiber A N x.point.toLinearMap (coact (a • n))
      rw [evalFiber_coact_smul, ← x.toAlgHom_algebraMap, smul_smul, ← map_mul, mul_comm,
        Algebra.smul_def]

/-- The value of the additive map on a pure tensor. -/
private theorem fiberAddHom_tmul (x : PointHom R H A S T) (s : S) (n : N) :
    fiberAddHom N x (s ⊗ₜ n) =
      x.toAlgHom s • evalFiber A N x.point.toLinearMap (coact (R := R) (C := H) n) :=
  rfl

variable (N) in
/-- The action `s ⊗ n ↦ ∑ φ (s) * g (n₁) ⊗ n₀` of an arrow `(φ, g)` on the fibres of a relative Hopf
module. -/
noncomputable def fiberMap (x : PointHom R H A S T) :
    S ⊗[A] N →ₛₗ[(x.toAlgHom : S →+* T)] T ⊗[A] N where
  toFun := fiberAddHom N x
  map_add' := map_add _
  map_smul' c z := by
    induction z with
    | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]
    | tmul s n =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, fiberAddHom_tmul, fiberAddHom_tmul, map_mul,
        mul_smul]
      rfl

/-- The action of an arrow on a pure tensor. -/
theorem fiberMap_tmul (x : PointHom R H A S T) (s : S) (n : N) :
    fiberMap N x (s ⊗ₜ n) =
      x.toAlgHom s • evalFiber A N x.point.toLinearMap (coact (R := R) (C := H) n) :=
  (rfl)

/-- The identity arrow acts as the identity. -/
@[simp]
theorem fiberMap_refl [IsScalarTower R A S] (z : S ⊗[A] N) :
    fiberMap N (PointHom.refl R H A S) z = z := by
  have h (w : N ⊗[R] H) :
      evalFiber A N (T := S) (1 : WithConv (H →ₐ[R] S)).ofConv.toLinearMap w =
        1 ⊗ₜ TensorProduct.rid R N ((Coalgebra.counit (R := R) (A := H)).lTensor N w) := by
    induction w with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul n h =>
      rw [evalFiber_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
      rfl
  induction z with
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul s n =>
    have hc := LinearMap.congr_fun
      (Comodule.lTensor_counit_comp_coact (R := R) (C := H) (M := N)) n
    rw [LinearMap.comp_apply] at hc
    rw [fiberMap_tmul, PointHom.refl_point, h, hc]
    simp [TensorProduct.smul_tmul']

/-- The action of an arrow on an evaluated tensor. -/
private theorem fiberMap_evalFiber (y : PointHom R H A T U) (g : H →ₐ[R] T) (w : N ⊗[R] H) :
    fiberMap N y (evalFiber A N g.toLinearMap w) =
      evalFiber A N (productMap y.point (y.toAlgHom.comp g)).toLinearMap
        (TensorProduct.assoc R N H H ((coact (R := R) (C := H)).rTensor H w)) := by
  induction w with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n h =>
    rw [evalFiber_tmul, fiberMap_tmul, LinearMap.rTensor_tmul]
    induction coact (R := R) (C := H) n with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, smul_add, hx, hy]
    | tmul n' h' => simp [TensorProduct.smul_tmul', mul_comm]

/-- **The action respects composition.** The composite of two arrows acts as the composite of their
actions. -/
theorem fiberMap_trans (x : PointHom R H A S T) (y : PointHom R H A T U) (z : S ⊗[A] N) :
    fiberMap N (x.trans y) z = fiberMap N y (fiberMap N x z) := by
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s n =>
    have h : (x.trans y).point.toLinearMap =
        (productMap y.point (y.toAlgHom.comp x.point)).toLinearMap ∘ₗ Coalgebra.comul :=
      LinearMap.ext fun h ↦ AlgHom.convMul_apply _ _ h
    have hc := LinearMap.congr_fun (Comodule.coassoc (R := R) (C := H) (M := N)) n
    rw [fiberMap_tmul, fiberMap_tmul, map_smulₛₗ, fiberMap_evalFiber, h, evalFiber_comp]
    exact congrArg (y.toAlgHom (x.toAlgHom s) • evalFiber A N _ ·) hc.symm

/-- **The action is natural.** It commutes with the scalar extensions of an `A`-linear map that
respects the coactions. -/
theorem baseChange_fiberMap {N' : Type*} [AddCommMonoid N'] [Module R N'] [Module A N']
    [IsScalarTower R A N'] [Comodule R H N'] [IsRelativeHopfModule R H A N'] (f : N →ₗ[A] N')
    (hf : ∀ n, coact (R := R) (C := H) (f n) = (f.restrictScalars R).rTensor H (coact n))
    (x : PointHom R H A S T) (z : S ⊗[A] N) :
    f.baseChange T (fiberMap N x z) = fiberMap N' x (f.baseChange S z) := by
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s n =>
    rw [LinearMap.baseChange_tmul, fiberMap_tmul, fiberMap_tmul, map_smul, baseChange_evalFiber, hf]

end Bialgebra

/-- The universal arrow gives back the coaction: it sends `1 ⊗ n` to `∑ (1 ⊗ n₁) ⊗ n₀`. -/
theorem fiberMap_universal_one_tmul [CommSemiring H] [Bialgebra R H] [CommSemiring A] [Algebra R A]
    [ComoduleAlgebra R H A] {N : Type*} [AddCommMonoid N] [Module R N] [Module A N]
    [IsScalarTower R A N] [Comodule R H N] [IsRelativeHopfModule R H A N] (n : N) :
    fiberMap N (PointHom.universal R A (H := H)) (1 ⊗ₜ n) =
      evalFiber A N (includeRight : H →ₐ[R] A ⊗[R] H).toLinearMap (coact n) := by
  rw [fiberMap_tmul, map_one, one_smul, PointHom.universal_point]

/-- **Invertible arrows act by bijections.** If `H` is a Hopf algebra and the algebra morphism of
an arrow is bijective, then the action on the fibres is bijective. -/
theorem fiberMap_bijective [Semiring H] [HopfAlgebra R H] [CommSemiring A] [Algebra R A]
    [ComoduleAlgebra R H A] [CommSemiring S] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    [CommSemiring T] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
    {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
    [IsRelativeHopfModule R H A N] (x : PointHom R H A S T)
    (hx : Function.Bijective x.toAlgHom) : Function.Bijective (fiberMap N x) :=
  Function.bijective_iff_has_inverse.2 ⟨fiberMap N (x.symm hx),
    fun z ↦ by rw [← fiberMap_trans, PointHom.trans_symm, fiberMap_refl],
    fun z ↦ by rw [← fiberMap_trans, PointHom.symm_trans, fiberMap_refl]⟩

end TauCeti.IsRelativeHopfModule
