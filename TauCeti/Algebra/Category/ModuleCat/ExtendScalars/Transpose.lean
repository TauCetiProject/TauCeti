/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Tensors in an extension of scalars and semilinear families of maps

Let `σ : A →+* B` be a ring homomorphism and `P` an `A`-module. A linear form `f` on `P` induces the
`B`-linear form `b ⊗ x ↦ b * σ (f x)` on `B ⊗_{A,σ} P`. If `P` is finite projective, contracting
with these forms determines a `B`-linear map `M → N ⊗ (B ⊗_{A,σ} P)`, and every family of
`B`-linear maps `M → N` that depends `σ`-semilinearly on the linear form `f` arises from exactly one
such map.

For the Frobenius endomorphism of a ring of characteristic `p`, this is the passage between maps
that are `p`-linear in a derivation and tensors with values in the Frobenius pullback of the
differentials.

## Main declarations

* `ModuleCat.ExtendScalars.extendForm`: the linear form on `B ⊗_{A,σ} P` induced by a linear form
  on `P`.
* `ModuleCat.ExtendScalars.existsUnique_lTensor_extendForm_eq`: the transposition.
-/

public section

universe u

open CategoryTheory TensorProduct ChangeOfRings

namespace ModuleCat.ExtendScalars

variable {A B : Type u} [CommRing A] [CommRing B] (σ : A →+* B) {P : ModuleCat.{u} A}

/-- The extension to `B ⊗_{A,σ} P` of a linear form `f` on `P`: the `B`-linear form
with `1 ⊗ x ↦ σ (f x)`. -/
noncomputable def extendForm (f : P →ₗ[A] A) : (extendScalars σ).obj P →ₗ[B] B :=
  ((extendScalarsHomEquivSemilinearMap σ P (.of B B)).symm (σ.toSemilinearMap.comp f)).hom

@[simp]
theorem extendForm_oneTmul (f : P →ₗ[A] A) (x : P) :
    extendForm σ f (oneTmul σ P x) = σ (f x) :=
  extendScalarsHomEquivSemilinearMap_symm_apply_oneTmul σ (N := .of B B) _ x

/-- Two `B`-linear maps out of `B ⊗_{A,σ} P` agree if they agree on the elements `1 ⊗ x`. -/
theorem linearMap_ext {Q : ModuleCat.{u} B} {l l' : (extendScalars σ).obj P →ₗ[B] Q}
    (h : ∀ x, l (oneTmul σ P x) = l' (oneTmul σ P x)) : l = l' := by
  simp only [oneTmul_apply] at h
  exact congrArg ModuleCat.Hom.hom (hom_ext (α := ConcreteCategory.ofHom l)
    (β := ConcreteCategory.ofHom l') h)

variable {M N : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

/-- **Transposition along extension of scalars.** Let `P` be a finite projective `A`-module. A
`σ`-semilinear map `φ` from the dual of `P` to `Hom_B(M, N)` is the same as a `B`-linear map
`M → N ⊗ (B ⊗_{A,σ} P)`: there is exactly one whose contraction with each linear form `f` on `P`
is `φ f`. -/
theorem existsUnique_lTensor_extendForm_eq [Module.Finite A P] [Module.Projective A P]
    (φ : (P →ₗ[A] A) →ₛₗ[σ] (M →ₗ[B] N)) :
    ∃! t : M →ₗ[B] N ⊗[B] (extendScalars σ).obj P,
      ∀ f m, TensorProduct.rid B N ((extendForm σ f).lTensor N (t m)) = φ f m := by
  obtain ⟨n, a, g, -, -, hag⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  let x (i : Fin n) : P := a (Pi.single i 1)
  let y (i : Fin n) : P →ₗ[A] A := (LinearMap.proj i).comp g
  have hx (z : P) : ∑ i, y i z • x i = z := by
    simp only [x, ← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one]
    exact (congrArg a (Finset.univ_sum_single (g z))).trans (LinearMap.congr_fun hag z)
  -- The dual basis `x`, `y` of `P` recovers an element of `N ⊗ (B ⊗ P)` from its contractions.
  have hP : ∑ i, (extendForm σ (y i)).smulRight (oneTmul σ P (x i)) = LinearMap.id := by
    refine linearMap_ext σ fun z ↦ ?_
    conv_rhs => rw [← hx z, map_sum]
    simp [LinearMap.sum_apply]
  have hz (z : N ⊗[B] (extendScalars σ).obj P) :
      ∑ i, TensorProduct.rid B N ((extendForm σ (y i)).lTensor N z) ⊗ₜ[B] (oneTmul σ P (x i)) =
        z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, add_tmul, Finset.sum_add_distrib, hz, hw]
    | tmul n z =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_tmul, ← tmul_sum]
      exact congrArg (n ⊗ₜ[B] ·) (by simpa using LinearMap.congr_fun hP z)
  refine ⟨∑ i, ((TensorProduct.mk B N _).flip (oneTmul σ P (x i))).comp (φ (y i)),
    fun f m ↦ ?_, fun t ht ↦ LinearMap.ext fun m ↦ ?_⟩
  · have hf : ∑ i, f (x i) • y i = f := LinearMap.ext fun z ↦ by
      conv_rhs => rw [← hx z, map_sum]
      simp [mul_comm]
    conv_rhs => rw [← hf]
    simp [LinearMap.sum_apply, map_sum]
  · rw [← hz (t m)]
    simp [ht, LinearMap.sum_apply]

end ModuleCat.ExtendScalars
