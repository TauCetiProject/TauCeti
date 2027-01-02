/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions

/-!
# Sign characters and sign twists of the quantized enveloping algebra

Let `U = QuantizedEnvelopingAlgebra D q`, and let `σ` be a character of the lattice `Y` with values
in `{±1}`. The *sign character* of `σ` is the algebra homomorphism `χ_σ : U → K` that kills every
`Eᵢ` and `Fᵢ` and sends `K_y` to `σ(y)`; it is the action of `U` on a one-dimensional module `k_σ`.
The *sign twist* of `σ` is the algebra automorphism `τ_σ` of `U` with

`τ_σ(Eᵢ) = σ(dᵢ hᵢ) Eᵢ`, `τ_σ(Fᵢ) = Fᵢ`, `τ_σ(K_y) = σ(y) K_y`.

It is `u ↦ χ_σ(u₁) u₂` in Sweedler notation, so a module pulled back along `τ_σ` is the tensor
product of `k_σ` with the module.

When `qᵢ ≠ qᵢ⁻¹`, for `qᵢ = q^(dᵢ)`, the value of `σ` on `dᵢ hᵢ` must be a sign: the commutator
relation for `Eᵢ` and `Fᵢ` then forces a one-dimensional character of `U` to take the same value on
`Kᵢ` and `Kᵢ⁻¹`.
The signs are defined on the whole of `Y`, not only on the coroots. A character `σ` with
`σ(dᵢ hᵢ) = 1` for every `i` fixes all the `Eᵢ`, `Fᵢ` and `Kᵢ`, and is seen only by the other `K_y`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.signCharacter`: the character `χ_σ` of `U`.
* `TauCeti.QuantizedEnvelopingAlgebra.signTwist`: the automorphism `τ_σ` of `U`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.signTwist_apply_eq_lid`: `τ_σ(u) = χ_σ(u₁) u₂`.
* `TauCeti.QuantizedEnvelopingAlgebra.signTwist_mul`: `τ_(σσ') = τ_σ τ_σ'`.
* `TauCeti.QuantizedEnvelopingAlgebra.signTwist_symm`,
  `TauCeti.QuantizedEnvelopingAlgebra.signTwist_signTwist`: `τ_σ` is an involution.
* `TauCeti.QuantizedEnvelopingAlgebra.signTwist_positiveHalf`: on the positive half `τ_σ` is a
  diagonal scaling of the generators.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197, Theorem 1.1, Remark 1.3 and
  Remark 2.2.
* J. C. Jantzen, *Lectures on Quantum Groups*, Chapter 5.
-/

public section

open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

/-- The generators' images under the sign character of `σ`. -/
private noncomputable def signTuple (σ : Multiplicative Y →* ℤˣ) : GeneratorTuple D q K where
  e _ := 0
  f _ := 0
  k y := ((σ (.ofAdd y) : ℤ) : K)
  k_zero := by simp
  k_mul_k y z := by simp [ofAdd_add]
  conjugate_e _ _ := by simp
  conjugate_f _ _ := by simp
  commutator_self _ := by simp [ofAdd_neg]
  commutator_ne _ := by simp
  radical_e _ hx := lift_zero_eq_zero_of_mem_halfRadical hx
  radical_f _ hx := lift_zero_eq_zero_of_mem_halfRadical hx

/-- The **sign character** `χ_σ : U_q(D) →ₐ[K] K` of a character `σ : Y → {±1}`: it sends `Eᵢ` and
`Fᵢ` to `0` and `K_y` to `σ(y)`. -/
noncomputable def signCharacter (σ : Multiplicative Y →* ℤˣ) :
    QuantizedEnvelopingAlgebra D q →ₐ[K] K :=
  lift (signTuple D q σ)

variable (σ τ : Multiplicative Y →* ℤˣ)

@[simp] theorem signCharacter_e (i : ι) : signCharacter D q σ (e D q i) = 0 :=
  lift_e (signTuple D q σ) i

@[simp] theorem signCharacter_f (i : ι) : signCharacter D q σ (f D q i) = 0 :=
  lift_f (signTuple D q σ) i

@[simp] theorem signCharacter_k (y : Y) :
    signCharacter D q σ (k D q y) = ((σ (.ofAdd y) : ℤ) : K) :=
  lift_k (signTuple D q σ) y

@[simp] theorem signCharacter_simpleK (i : ι) :
    signCharacter D q σ (simpleK D q i) = ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K) := by
  rw [simpleK_def, signCharacter_k]

@[simp] theorem signCharacter_simpleKInv (i : ι) :
    signCharacter D q σ (simpleKInv D q i) = ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K) := by
  simp [simpleKInv_def, ofAdd_neg]

/-- The sign character of the trivial character is the counit. -/
@[simp] theorem signCharacter_one : signCharacter D q 1 = counitAlgHom D q :=
  hom_ext (by simp) (by simp) (by simp)

/-- The algebra endomorphism `u ↦ χ_σ(u₁) u₂` underlying the sign twist. -/
private noncomputable def signTwistHom :
    QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  ((Algebra.TensorProduct.lid K (QuantizedEnvelopingAlgebra D q)).toAlgHom.comp
    (Algebra.TensorProduct.map (signCharacter D q σ) (AlgHom.id K _))).comp (comulAlgHom D q)

private theorem signTwistHom_e (i : ι) : signTwistHom D q σ (e D q i) =
    ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K) • e D q i := by
  simp [signTwistHom]

private theorem signTwistHom_f (i : ι) : signTwistHom D q σ (f D q i) = f D q i := by
  simp [signTwistHom]

private theorem signTwistHom_k (y : Y) : signTwistHom D q σ (k D q y) =
    ((σ (.ofAdd y) : ℤ) : K) • k D q y := by
  simp [signTwistHom]

private theorem signTwistHom_comp_self :
    (signTwistHom D q σ).comp (signTwistHom D q σ) = AlgHom.id K _ := by
  refine hom_ext (fun i => ?_) (fun i => ?_) (fun y => ?_)
  · simp only [AlgHom.comp_apply, signTwistHom_e, map_smul, smul_smul, Int.cast_units_mul_self,
      one_smul, AlgHom.id_apply]
  · simp only [AlgHom.comp_apply, signTwistHom_f, AlgHom.id_apply]
  · simp only [AlgHom.comp_apply, signTwistHom_k, map_smul, smul_smul, Int.cast_units_mul_self,
      one_smul, AlgHom.id_apply]

/-- The **sign twist** `τ_σ` of a character `σ : Y → {±1}`: the algebra automorphism of `U_q(D)`
with `Eᵢ ↦ σ(dᵢ hᵢ) Eᵢ`, `Fᵢ ↦ Fᵢ` and `K_y ↦ σ(y) K_y`. -/
noncomputable def signTwist : QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q :=
  AlgEquiv.ofAlgHom (signTwistHom D q σ) (signTwistHom D q σ)
    (signTwistHom_comp_self D q σ) (signTwistHom_comp_self D q σ)

@[simp] theorem signTwist_e (i : ι) :
    signTwist D q σ (e D q i) = ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K) • e D q i :=
  signTwistHom_e D q σ i

@[simp] theorem signTwist_f (i : ι) : signTwist D q σ (f D q i) = f D q i :=
  signTwistHom_f D q σ i

@[simp] theorem signTwist_k (y : Y) :
    signTwist D q σ (k D q y) = ((σ (.ofAdd y) : ℤ) : K) • k D q y :=
  signTwistHom_k D q σ y

@[simp] theorem signTwist_simpleK (i : ι) : signTwist D q σ (simpleK D q i) =
    ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K) • simpleK D q i := by
  rw [simpleK_def, signTwist_k]

@[simp] theorem signTwist_simpleKInv (i : ι) : signTwist D q σ (simpleKInv D q i) =
    ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K) • simpleKInv D q i := by
  simp [simpleKInv_def, ofAdd_neg]

/-- The sign twist is `u ↦ χ_σ(u₁) u₂`: the coproduct, followed by the sign character on the first
factor. -/
theorem signTwist_apply_eq_lid (u : QuantizedEnvelopingAlgebra D q) :
    signTwist D q σ u = Algebra.TensorProduct.lid K (QuantizedEnvelopingAlgebra D q)
      (Algebra.TensorProduct.map (signCharacter D q σ) (AlgHom.id K _) (comulAlgHom D q u)) :=
  (rfl)

/-- The sign twist is an involution. -/
@[simp] theorem signTwist_symm : (signTwist D q σ).symm = signTwist D q σ :=
  (rfl)

/-- The sign twist is an involution: applying it twice gives back every element. -/
@[simp] theorem signTwist_signTwist (u : QuantizedEnvelopingAlgebra D q) :
    signTwist D q σ (signTwist D q σ u) = u := by
  simpa only [signTwist_symm] using (signTwist D q σ).symm_apply_apply u

/-- The sign twist is its own inverse, as a ring homomorphism. -/
instance : RingHomInvPair
    (signTwist D q σ : QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q)
    (signTwist D q σ : QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q) where
  comp_eq := RingHom.ext (signTwist_signTwist D q σ)
  comp_eq₂ := RingHom.ext (signTwist_signTwist D q σ)

/-- The sign twist of the trivial character is the identity. -/
@[simp] theorem signTwist_one : signTwist D q 1 = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective <| hom_ext (by simp) (by simp) (by simp)

/-- The sign twist of a product of characters is the composite of the sign twists. -/
theorem signTwist_mul : signTwist D q (σ * τ) = (signTwist D q σ).trans (signTwist D q τ) :=
  AlgEquiv.coe_toAlgHom_injective <| hom_ext (by simp [smul_smul]) (by simp) (by simp [smul_smul])

/-- The sign twist by `τ`, followed by the sign character of `σ`, is the sign character of the
product. -/
@[simp] theorem signCharacter_signTwist (u : QuantizedEnvelopingAlgebra D q) :
    signCharacter D q σ (signTwist D q τ u) = signCharacter D q (σ * τ) u := by
  have h : (signCharacter D q σ).comp (signTwist D q τ).toAlgHom = signCharacter D q (σ * τ) :=
    hom_ext (by simp) (by simp) (by simp [mul_comm])
  exact DFunLike.congr_fun h u

/-- The diagonal scaling of the generators by the signs `σ(dᵢ hᵢ)` is an involution. With this
lemma, `simp` still proves `τ_σ(τ_σ(x⁺)) = x⁺` after rewriting with `signTwist_positiveHalf`. -/
@[simp]
theorem halfScale_sign_halfScale_sign (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    halfScale _ _ (fun i => ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K))
      (halfScale _ _ (fun i => ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K)) x) = x := by
  rw [← AlgHom.comp_apply, halfScale_comp_halfScale,
    show ((fun i => ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K)) *
      fun i => ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K)) = 1 from
        funext fun _ => Int.cast_units_mul_self _, halfScale_one, AlgHom.id_apply]

/-- On the positive half, the sign twist is the diagonal scaling of the generators by the signs
`σ(dᵢ hᵢ)`. -/
@[simp]
theorem signTwist_positiveHalf (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    signTwist D q σ (positiveHalf D q x) = positiveHalf D q
      (halfScale _ _ (fun i => ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K)) x) := by
  have h : (signTwist D q σ).toAlgHom.comp (positiveHalf D q) = (positiveHalf D q).comp
      (halfScale _ _ fun i => ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K)) :=
    half_algHom_ext_generators _ _ (by simp)
  exact DFunLike.congr_fun h x

/-! ### Checks -/

section Checks

open CartanDatum

/-- Simply connected `A₁` (`Y = ℤh`): the character with `σ(h) = -1` changes the sign of `E` and of
`K = K_h`. So a vector of type-1 weight `k` has the eigenvalue `-q^k` for `K` after twisting. -/
example (q : K) :
    let D := rankOneSimplyConnected
    let σ := zpowersHom ℤˣ (-1)
    signTwist D q σ (e D q ()) = -e D q () ∧
      signTwist D q σ (simpleK D q ()) = -simpleK D q () := by
  simp [simpleTorus_def]

/-- Adjoint `A₁` (`Y = ℤϖ`, `h = 2ϖ`): the character with `σ(ϖ) = -1` has `σ(h) = 1`. Its twist
fixes `E`, `F` and `K_h`, and changes the sign of `K_ϖ`. -/
example (q : K) :
    let D := rankOne (LinearMap.id : Module.Dual ℤ ℤ) 2 rfl
    let σ := zpowersHom ℤˣ (-1)
    signTwist D q σ (e D q ()) = e D q () ∧ signTwist D q σ (f D q ()) = f D q () ∧
      signTwist D q σ (simpleK D q ()) = simpleK D q () ∧ signTwist D q σ (k D q 1) = -k D q 1 := by
  simp [simpleTorus_def]

end Checks

end TauCeti.QuantizedEnvelopingAlgebra
