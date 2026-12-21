/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.Convolution
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Shear maps on tensor products of comodules

Write the coaction of `m` as `∑ m₀ ⊗ m₁`. For a linear map `h : C → End(X)`, the twist
sends `m ⊗ x` to `∑ m₀ ⊗ h(m₁) x`. For an algebra map `φ : C → E`, the shear sends
`m ⊗ (v ⊗ e)` to `∑ (m₀ ⊗ v) ⊗ φ(m₁) e`.

When `C` is a Hopf algebra with antipode `S` and `h` is an algebra morphism, twisting by
`h ∘ S` inverts the twist by `h`. In particular, for `φ = id_C` the shear
identifies `M ⊗ (V ⊗ C)` with `(M ⊗ V) ⊗ C`. This bijection is used to prove the tensor
identity `M ⊗ Ind_f V ≅ Ind_f (M ⊗ V)` for induced comodules.
-/

public section

open scoped TensorProduct
open LinearMap (lTensor rTensor)

namespace TauCeti.Comodule

universe u v w x y z

noncomputable section

section Twist

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {M : Type x} [AddCommMonoid M] [Module R M] [Comodule R C M]
variable {X : Type y} [AddCommMonoid X] [Module R X]

/-- The map `(m ⊗ c) ⊗ x ↦ m ⊗ h c x`. -/
private def actRight (M : Type x) [AddCommMonoid M] [Module R M] (h : C →ₗ[R] Module.End R X) :
    (M ⊗[R] C) ⊗[R] X →ₗ[R] M ⊗[R] X :=
  (TensorProduct.lift h).lTensor M ∘ₗ (TensorProduct.assoc R M C X).toLinearMap

/-- The map `m ⊗ x ↦ ∑ m₀ ⊗ h(m₁) x`. -/
def twist (M : Type x) [AddCommMonoid M] [Module R M] [Comodule R C M]
    (h : C →ₗ[R] Module.End R X) : M ⊗[R] X →ₗ[R] M ⊗[R] X :=
  actRight M h ∘ₗ (coact (R := R) (C := C) (M := M)).rTensor X

omit [Coalgebra R C] [Comodule R C M] in
@[simp]
private theorem actRight_tmul (h : C →ₗ[R] Module.End R X) (m : M) (c : C) (x : X) :
    actRight M h ((m ⊗ₜ c) ⊗ₜ x) = m ⊗ₜ[R] h c x := by
  simp [actRight]

private theorem twist_tmul_aux (h : C →ₗ[R] Module.End R X) (m : M) (x : X) :
    twist M h (m ⊗ₜ x) = actRight M h (coact (R := R) (C := C) m ⊗ₜ[R] x) := by
  simp [twist]

@[simp]
theorem twist_tmul (h : C →ₗ[R] Module.End R X) (m : M) (x : X) :
    twist M h (m ⊗ₜ x) =
      (LinearMap.applyₗ x ∘ₗ h).lTensor M (coact (R := R) (C := C) m) := by
  rw [twist_tmul_aux]
  induction coact (R := R) (C := C) m with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul m c => simp

/-- Two twists compose to the twist by the convolution product. -/
theorem twist_twist (h k : C →ₗ[R] Module.End R X) (t : M ⊗[R] X) :
    twist M h (twist M k t) =
      twist M (LinearMap.mul' R (Module.End R X) ∘ₗ TensorProduct.map h k ∘ₗ
        Coalgebra.comul) t := by
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m x =>
    rw [twist_tmul_aux, twist_tmul_aux]
    let Q : C ⊗[R] C →ₗ[R] X :=
      LinearMap.applyₗ x ∘ₗ LinearMap.mul' R (Module.End R X) ∘ₗ TensorProduct.map h k
    have h₁ (s : M ⊗[R] C) : twist M h (actRight M k (s ⊗ₜ[R] x)) =
        Q.lTensor M (TensorProduct.assoc R M C C ((coact (R := R) (C := C)).rTensor C s)) := by
      induction s with
      | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
      | tmul m c =>
        rw [actRight_tmul, twist_tmul_aux, LinearMap.rTensor_tmul]
        induction coact (R := R) (C := C) m with
        | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
        | tmul m c => simp [actRight_tmul, Q]
    have h₂ (s : M ⊗[R] C) : actRight M
        (LinearMap.mul' R (Module.End R X) ∘ₗ TensorProduct.map h k ∘ₗ Coalgebra.comul)
          (s ⊗ₜ[R] x) = Q.lTensor M (Coalgebra.comul.lTensor M s) := by
      induction s with
      | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
      | tmul m c => simp [actRight_tmul, Q]
    rw [h₁, h₂, coassoc_apply]

/-- Twisting by the counit acts as the identity. -/
theorem twist_counit (t : M ⊗[R] X) :
    twist M (Algebra.linearMap R (Module.End R X) ∘ₗ Coalgebra.counit (R := R) (A := C)) t = t := by
  induction t with
  | add t t' ht ht' => rw [map_add, ht, ht']
  | tmul m x =>
    have h (s : M ⊗[R] C) : actRight M (Algebra.linearMap R (Module.End R X) ∘ₗ
        Coalgebra.counit (R := R) (A := C)) (s ⊗ₜ[R] x) =
          TensorProduct.rid R M (Coalgebra.counit.lTensor M s) ⊗ₜ[R] x := by
      induction s with
      | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
      | tmul m c => simp [actRight_tmul, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    rw [twist_tmul_aux, h, rid_lTensor_counit_coact]

end Twist

section Twist

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [HopfAlgebra R C]
variable {M : Type x} [AddCommMonoid M] [Module R M] [Comodule R C M]
variable {X : Type y} [AddCommMonoid X] [Module R X]

private theorem twist_twist_eq_self_of_conv_eq_one (g : C →ₐ[R] Module.End R X)
    {a b : WithConv (C →ₗ[R] C)} (hab : a * b = 1) (t : M ⊗[R] X) :
    twist M (g.convPostcomp a).ofConv (twist M (g.convPostcomp b).ofConv t) = t := by
  rw [twist_twist]
  have h : (g.convPostcomp a * g.convPostcomp b).ofConv =
      (1 : WithConv (C →ₗ[R] Module.End R X)).ofConv := by
    rw [← map_mul, hab, map_one]
  exact (congrArg (twist M · t) h).trans (twist_counit t)

/-- The twist by an algebra morphism is a linear equivalence. -/
noncomputable def twistEquiv (g : C →ₐ[R] Module.End R X) : M ⊗[R] X ≃ₗ[R] M ⊗[R] X :=
  LinearEquiv.ofLinearMap (twist M g.toLinearMap)
    (twist M (g.toLinearMap ∘ₗ HopfAlgebra.antipode R))
    (LinearMap.ext fun t ↦ twist_twist_eq_self_of_conv_eq_one g
      (LinearMap.id_mul_antipode (R := R) (C := C)) t)
    (LinearMap.ext fun t ↦ twist_twist_eq_self_of_conv_eq_one g
      (LinearMap.antipode_mul_id (R := R) (C := C)) t)

/-- The forward twist acts by the given algebra map. -/
@[simp]
theorem twistEquiv_apply (g : C →ₐ[R] Module.End R X) (t : M ⊗[R] X) :
    twistEquiv (M := M) g t = twist M g.toLinearMap t := (rfl)

/-- The inverse twist uses the antipode. -/
@[simp]
theorem twistEquiv_symm_apply (g : C →ₐ[R] Module.End R X) (t : M ⊗[R] X) :
    (twistEquiv (M := M) g).symm t = twist M (g.toLinearMap ∘ₗ HopfAlgebra.antipode R) t :=
  (rfl)

/-- Twisting by an algebra morphism is bijective. -/
theorem twist_bijective (g : C →ₐ[R] Module.End R X) : Function.Bijective (twist M g.toLinearMap) :=
  (twistEquiv (M := M) g).bijective

end Twist

section Shear

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Bialgebra R C]
variable {M : Type x} [AddCommMonoid M] [Module R M] [Comodule R C M]
variable {V : Type y} [AddCommMonoid V] [Module R V]
variable {E : Type z} [Semiring E] [Algebra R E]

/-- The map `m ⊗ (v ⊗ e) ↦ ∑ (m₀ ⊗ v) ⊗ φ(m₁) e`, for an algebra morphism `φ`. -/
def shear (M : Type x) [AddCommMonoid M] [Module R M] [Comodule R C M] (V : Type y)
    [AddCommMonoid V] [Module R V] (φ : C →ₐ[R] E) : M ⊗[R] (V ⊗[R] E) →ₗ[R] (M ⊗[R] V) ⊗[R] E :=
  (TensorProduct.assoc R M V E).symm.toLinearMap ∘ₗ
    twist M (((Module.End.lTensorAlgHom R E V).comp (Algebra.lmul R E)).comp φ).toLinearMap

theorem shear_tmul (φ : C →ₐ[R] E) (m : M) (v : V) (e : E) :
    shear M V φ (m ⊗ₜ (v ⊗ₜ e)) = TensorProduct.map ((TensorProduct.mk R M V).flip v)
      (LinearMap.mulRight R e ∘ₗ φ.toLinearMap) (coact (R := R) (C := C) m) := by
  rw [shear, LinearMap.comp_apply, twist_tmul_aux]
  induction coact (R := R) (C := C) m with
  | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
  | tmul m c =>
    rw [actRight_tmul]
    simp [Module.End.lTensorAlgHom_apply]

@[simp]
theorem shear_tmul_eq_tensorCombine (φ : C →ₐ[R] E) (m : M) (y : V ⊗[R] E) :
    shear M V φ (m ⊗ₜ[R] y) = tensorCombine
      (TensorProduct.map LinearMap.id φ.toLinearMap (coact (R := R) (C := C) m) ⊗ₜ[R] y) := by
  induction y with
  | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
  | tmul v e =>
    rw [shear_tmul]
    induction coact (R := R) (C := C) m with
    | add s s' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
    | tmul m c => simp

/-- A map of coefficient algebras commutes with the shear. -/
theorem lTensor_shear {E' : Type*} [Semiring E'] [Algebra R E']
    (ψ : E →ₐ[R] E') (φ : C →ₐ[R] E) (x : M ⊗[R] (V ⊗[R] E)) :
    ψ.toLinearMap.lTensor (M ⊗[R] V) (shear M V φ x) =
      shear M V (ψ.comp φ) ((ψ.toLinearMap.lTensor V).lTensor M x) := by
  induction x with
  | add x x' h h' => simp only [map_add, h, h']
  | tmul m y =>
    rw [LinearMap.lTensor_tmul, shear_tmul_eq_tensorCombine, shear_tmul_eq_tensorCombine]
    induction coact (R := R) (C := C) m with
    | add z z' h h' => simp only [map_add, TensorProduct.add_tmul, h, h']
    | tmul m' c =>
      induction y with
      | add y y' h h' => simp only [map_add, TensorProduct.tmul_add, h, h']
      | tmul v e => simp

end Shear

section Shear

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [HopfAlgebra R C]
variable {M : Type x} [AddCommMonoid M] [Module R M] [Comodule R C M]
variable {V : Type y} [AddCommMonoid V] [Module R V]
variable {E : Type z} [Semiring E] [Algebra R E]

/-- The shear is a linear equivalence, with inverse given by the antipode twist. -/
noncomputable def shearEquiv (φ : C →ₐ[R] E) :
    M ⊗[R] (V ⊗[R] E) ≃ₗ[R] (M ⊗[R] V) ⊗[R] E :=
  (twistEquiv (M := M)
    (((Module.End.lTensorAlgHom R E V).comp (Algebra.lmul R E)).comp φ)).trans
      (TensorProduct.assoc R M V E).symm

/-- The forward shear equivalence acts by the shear map. -/
@[simp]
theorem shearEquiv_apply (φ : C →ₐ[R] E) (t : M ⊗[R] (V ⊗[R] E)) :
    shearEquiv (M := M) (V := V) φ t = shear M V φ t := (rfl)

/-- The inverse shear applies the antipode twist after reassociation. -/
@[simp]
theorem shearEquiv_symm_apply (φ : C →ₐ[R] E) (t : (M ⊗[R] V) ⊗[R] E) :
    (shearEquiv (M := M) (V := V) φ).symm t =
      twist M (((((Module.End.lTensorAlgHom R E V).comp (Algebra.lmul R E)).comp φ).toLinearMap) ∘ₗ
        HopfAlgebra.antipode R) ((TensorProduct.assoc R M V E) t) :=
  (rfl)

theorem shear_bijective (φ : C →ₐ[R] E) : Function.Bijective (shear M V φ) :=
  (shearEquiv (M := M) (V := V) φ).bijective

end Shear

end

end TauCeti.Comodule
