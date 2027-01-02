/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.LinearAlgebra.TensorProduct.Retraction

/-!
# Factorizations and retractions of coalgebra homomorphisms

A linear map is a coalgebra homomorphism if its composite with a coalgebra homomorphism
is one and the latter map has injective tensor square.

For linear maps `p` and `q` out of a coalgebra, of which one is a coalgebra homomorphism, the other
is recovered from `(p ⊗ q) ∘ Δ` by the counit (`CoalgHom.lTensor_counit_map_comul`,
`CoalgHom.rTensor_counit_map_comul`).

Linear retractions of two coalgebra homomorphisms give a linear retraction of their tensor product.

Let `f : C → D` be a coalgebra homomorphism. A morphism of left `D`-comodules `j : D → C` that
commutes with the counits is a section of `f`
(`CoalgHom.comp_eq_id_of_rTensor_comp_comul_comp_eq`).
-/

public section

open scoped TensorProduct

namespace CoalgHom

section Counit

variable {R A B C : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]
  [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

/-- Applying the counit to the second factor of `(p ⊗ q)(Δ a)` gives `p a ⊗ 1`, when `q` is a
coalgebra homomorphism. -/
theorem lTensor_counit_map_comul (q : A →ₗc[R] C) (p : A →ₗ[R] B) (a : A) :
    (Coalgebra.counit (R := R)).lTensor B (TensorProduct.map p q.toLinearMap (Coalgebra.comul a)) =
      p a ⊗ₜ[R] 1 := by
  have h : (Coalgebra.counit (R := R)).lTensor B ∘ₗ TensorProduct.map p q.toLinearMap =
      p.rTensor R ∘ₗ (Coalgebra.counit (R := R)).lTensor A := by
    rw [LinearMap.lTensor_comp_map, q.counit_comp, LinearMap.rTensor_comp_lTensor]
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul,
    LinearMap.rTensor_tmul]

/-- Applying the counit to the first factor of `(p ⊗ q)(Δ a)` gives `1 ⊗ q a`, when `p` is a
coalgebra homomorphism. -/
theorem rTensor_counit_map_comul (p : A →ₗc[R] C) (q : A →ₗ[R] B) (a : A) :
    (Coalgebra.counit (R := R)).rTensor B (TensorProduct.map p.toLinearMap q (Coalgebra.comul a)) =
      1 ⊗ₜ[R] q a := by
  have h : (Coalgebra.counit (R := R)).rTensor B ∘ₗ TensorProduct.map p.toLinearMap q =
      q.lTensor R ∘ₗ (Coalgebra.counit (R := R)).rTensor A := by
    rw [LinearMap.rTensor_comp_map, p.counit_comp, LinearMap.lTensor_comp_rTensor]
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
    LinearMap.lTensor_tmul]

end Counit

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
  [AddCommMonoid B] [Module R B] [CoalgebraStruct R B]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

/-- A linear map whose composite with a coalgebra homomorphism is a coalgebra homomorphism
preserves the coalgebra operations if the latter homomorphism has injective tensor square. -/
def ofComp (j : B →ₗc[R] C) (f : A →ₗ[R] B) (h : A →ₗc[R] C)
    (hjj : Function.Injective (TensorProduct.map j.toLinearMap j.toLinearMap))
    (hf : j.toLinearMap ∘ₗ f = h.toLinearMap) : A →ₗc[R] B where
  toLinearMap := f
  counit_comp := by
    calc
      Coalgebra.counit ∘ₗ f = (Coalgebra.counit ∘ₗ j.toLinearMap) ∘ₗ f := by
        rw [j.counit_comp]
      _ = Coalgebra.counit ∘ₗ h.toLinearMap := by rw [LinearMap.comp_assoc, hf]
      _ = Coalgebra.counit := h.counit_comp
  map_comp_comul := by
    ext x
    apply hjj
    simp only [LinearMap.comp_apply]
    rw [TensorProduct.map_map, hf]
    calc
      TensorProduct.map h.toLinearMap h.toLinearMap (Coalgebra.comul x) =
          Coalgebra.comul (h x) := LinearMap.congr_fun h.map_comp_comul x
      _ = Coalgebra.comul (j (f x)) :=
        congrArg (Coalgebra.comul (R := R)) (LinearMap.congr_fun hf x).symm
      _ = TensorProduct.map j.toLinearMap j.toLinearMap (Coalgebra.comul (f x)) :=
        (LinearMap.congr_fun j.map_comp_comul (f x)).symm

/-- The coalgebra homomorphism obtained from a factorization has the original linear map. -/
@[simp]
theorem ofComp_toLinearMap (j : B →ₗc[R] C) (f : A →ₗ[R] B) (h : A →ₗc[R] C)
    (hjj : Function.Injective (TensorProduct.map j.toLinearMap j.toLinearMap))
    (hf : j.toLinearMap ∘ₗ f = h.toLinearMap) :
    (j.ofComp f h hjj hf : A →ₗ[R] B) = f := (rfl)

end CoalgHom

/-- The tensor product of linear retractions of two coalgebra homomorphisms is a retraction of the
tensor product of the homomorphisms. -/
theorem Coalgebra.TensorProduct.leftInverse_map {R S M N P Q : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] [Coalgebra S M]
    [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N] [Coalgebra S N]
    [AddCommMonoid P] [Module R P] [Coalgebra R P] [AddCommMonoid Q] [Module R Q] [Coalgebra R Q]
    {i : M →ₗc[S] N} {r : N →ₗ[S] M} {j : P →ₗc[R] Q} {s : Q →ₗ[R] P}
    (hr : Function.LeftInverse r i) (hs : Function.LeftInverse s j) :
    Function.LeftInverse (_root_.TensorProduct.AlgebraTensorModule.map r s)
      (Coalgebra.TensorProduct.map i j) := fun x ↦ by
  rw [← CoalgHom.coe_linearMapOfClass, Coalgebra.TensorProduct.map_toLinearMap]
  exact _root_.TensorProduct.AlgebraTensorModule.leftInverse_map
    (by rwa [CoalgHom.coe_linearMapOfClass]) (by rwa [CoalgHom.coe_linearMapOfClass]) x

namespace CoalgHom

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Let `f : C → D` be a morphism of coalgebras. A linear map `j : D → C` that commutes with the
left coactions of `D` and with the counits is a section of `f`. -/
theorem comp_eq_id_of_rTensor_comp_comul_comp_eq {f : C →ₗc[R] D} {j : D →ₗ[R] C}
    (hl : (f : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul ∘ₗ j = j.lTensor D ∘ₗ Coalgebra.comul)
    (hc : Coalgebra.counit ∘ₗ j = Coalgebra.counit (R := R) (A := D)) :
    (f : C →ₗ[R] D) ∘ₗ j = LinearMap.id := by
  -- Apply the counit to the second factor of both sides of `hl`.
  have h₁ (c : C) : Coalgebra.counit.lTensor D
      ((f : C →ₗ[R] D).rTensor C (Coalgebra.comul (R := R) c)) = f c ⊗ₜ[R] (1 : R) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]
    simpa using LinearMap.congr_fun
      (CoassocSimps.map_counit_comp_comul_right (f : C →ₗ[R] D)) c
  have h₂ (d : D) : Coalgebra.counit.lTensor D (j.lTensor D (Coalgebra.comul (R := R) d)) =
      d ⊗ₜ[R] (1 : R) := by
    rw [← LinearMap.lTensor_comp_apply, hc, Coalgebra.lTensor_counit_comul]
  ext d
  have h : f (j d) ⊗ₜ[R] (1 : R) = d ⊗ₜ[R] (1 : R) := by
    rw [← h₁, ← h₂]
    exact congrArg _ (by simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hl d)
  simpa using congrArg (TensorProduct.rid R D) h

end CoalgHom
