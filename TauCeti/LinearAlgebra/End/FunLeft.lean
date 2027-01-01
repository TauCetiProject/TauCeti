/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Polynomials in a translation operator on functions

A self-map `T` of a set `α` acts on functions `f : α → k` by `f ↦ f ∘ T`, the linear map
`LinearMap.funLeft k k T`. This file is about functions `f` that satisfy `P(T) f = 0` for a monic
polynomial `P`, or satisfy it eventually along a filter of `α` that is stable under `T`.

Such functions are closed under products: if `P` and `P'` are monic, then there is one monic `Q`
such that `P(T) f = 0` and `P'(T) f' = 0` imply `Q(T) (f f') = 0`. The roots of `Q` are the products
of the roots of `P` and of `P'`. This holds for every algebra endomorphism of a commutative algebra
in place of `f ↦ f ∘ T`, and modulo every stable ideal, here the ideal of the functions that are
eventually zero. The proof applies the universal case, multiplication by `X ⊗ X` on `k[X] ⊗ k[X]`
modulo `P ⊗ 1` and `1 ⊗ P'`, where `X ⊗ 1` and `1 ⊗ X` are integral, hence so is their product.

## Main results

* `Polynomial.aeval_funLeft_comp_apply`: the action of `P(T)` on the coefficients `ℓ ∘ u` of an
  equivariant map `u : α → V`.
* `Polynomial.eventually_aeval_funLeft_eq_zero`: `P(T)` preserves the functions that are eventually
  zero.
* `Polynomial.exists_monic_forall_aeval_mul_mem`,
  `Polynomial.exists_monic_forall_eventually_aeval_funLeft_mul_eq_zero`: products.
-/

public section

open Filter
open scoped Polynomial TensorProduct

namespace Polynomial

/-- Let `u : α → V` be equivariant for a self-map `T` of `α` and an endomorphism `A` of `V`. Then
`P(T)` maps the function `ℓ ∘ u`, for a linear form `ℓ`, to `x ↦ ℓ (P(A) (u x))`. -/
theorem aeval_funLeft_comp_apply {k V α : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    {A : Module.End k V} {T : α → α} {u : α → V} (h : ∀ x, u (T x) = A (u x)) (ℓ : V →ₗ[k] k)
    (p : k[X]) (x : α) :
    aeval (LinearMap.funLeft k k T) p (fun x ↦ ℓ (u x)) x = ℓ (aeval A p (u x)) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a ih =>
    have h₁ : aeval (LinearMap.funLeft k k T) (C a * X ^ (n + 1)) =
        LinearMap.funLeft k k T * aeval (LinearMap.funLeft k k T) (C a * X ^ n) := by
      rw [pow_succ', ← mul_assoc, mul_right_comm, mul_comm, map_mul, aeval_X]
    have h₂ : aeval A (C a * X ^ (n + 1)) = aeval A (C a * X ^ n) * A := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [h₁, h₂, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.funLeft_apply, ih, h]

/-- If the filter `l` is stable under `T`, then polynomials in `f ↦ f ∘ T` preserve the functions
that vanish eventually along `l`. -/
theorem eventually_aeval_funLeft_eq_zero {k α : Type*} [CommRing k] {T : α → α}
    {l : Filter α}
    (hT : Tendsto T l l) (p : k[X]) {f : α → k} (hf : ∀ᶠ x in l, f x = 0) :
    ∀ᶠ x in l, aeval (LinearMap.funLeft k k T) p f x = 0 := by
  let I : Submodule k (α → k) :=
    { carrier := {f | ∀ᶠ x in l, f x = 0}
      zero_mem' := .of_forall fun _ ↦ rfl
      add_mem' := fun hf hg ↦ by filter_upwards [hf, hg] with x h₁ h₂; simp [h₁, h₂]
      smul_mem' := fun c f hf ↦ by filter_upwards [hf] with x h; simp [h] }
  exact aeval_apply_smul_mem_of_le_comap (q := I) hf p _ fun f hf ↦ hT.eventually hf

universe w

variable {k : Type*} [CommRing k]

/-- **Products of elements annihilated by monic polynomials in an endomorphism.** For monic
polynomials `P` and `P'` there is a monic `Q` such that, for every endomorphism `σ` of a commutative
algebra and every `σ`-stable ideal `I`, if `P(σ) x ∈ I` and `P'(σ) y ∈ I`, then
`Q(σ) (x y) ∈ I`. -/
theorem exists_monic_forall_aeval_mul_mem {P P' : k[X]} (hP : P.Monic) (hP' : P'.Monic) :
    ∃ Q : k[X], Q.Monic ∧ ∀ {R : Type w} [CommRing R] [Algebra k R] (σ : R →ₐ[k] R) {I : Ideal R},
      I ≤ I.comap σ → ∀ {x y : R}, aeval σ.toLinearMap P x ∈ I → aeval σ.toLinearMap P' y ∈ I →
        aeval σ.toLinearMap Q (x * y) ∈ I := by
  let a : k[X] ⊗[k] k[X] := X ⊗ₜ 1
  let b : k[X] ⊗[k] k[X] := 1 ⊗ₜ X
  have ha (p : k[X]) : aeval a p = p ⊗ₜ 1 := by
    simpa using
      aeval_algHom_apply (Algebra.TensorProduct.includeLeft : k[X] →ₐ[k] k[X] ⊗[k] k[X]) X p
  have hb (p : k[X]) : aeval b p = 1 ⊗ₜ p := by
    simpa using
      aeval_algHom_apply (Algebra.TensorProduct.includeRight : k[X] →ₐ[k] k[X] ⊗[k] k[X]) X p
  let J : Ideal (k[X] ⊗[k] k[X]) := Ideal.span {P ⊗ₜ 1, 1 ⊗ₜ P'}
  have hPa : IsIntegral k (Ideal.Quotient.mkₐ k J a) := ⟨P, hP, by
    rw [← aeval_def, aeval_algHom_apply, ha]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))⟩
  have hPb : IsIntegral k (Ideal.Quotient.mkₐ k J b) := ⟨P', hP', by
    rw [← aeval_def, aeval_algHom_apply, hb]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))⟩
  obtain ⟨Q, hQ, hQJ⟩ := IsIntegral.mul (A := (k[X] ⊗[k] k[X]) ⧸ J) hPa hPb
  rw [← aeval_def, ← map_mul, aeval_algHom_apply] at hQJ
  replace hQJ : aeval (a * b) Q ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hQJ
  refine ⟨Q, hQ, fun {R} _ _ σ {I} hI {x y} hx hy ↦ ?_⟩
  let ev (z : R) : k[X] →ₗ[k] R := LinearMap.applyₗ z ∘ₗ (aeval σ.toLinearMap).toLinearMap
  let Θ : k[X] ⊗[k] k[X] →ₗ[k] R := TensorProduct.lift ((LinearMap.mul k R).compl₁₂ (ev x) (ev y))
  have hΘ (p q : k[X]) : Θ (p ⊗ₜ q) = aeval σ.toLinearMap p x * aeval σ.toLinearMap q y := rfl
  have hmul : Θ ∘ₗ Algebra.lmul k _ (a * b) = σ.toLinearMap ∘ₗ Θ := by
    refine TensorProduct.ext' fun p q ↦ ?_
    simp [a, b, hΘ]
  have hJ : ∀ t ∈ J, Θ t ∈ I := by
    intro t ht
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 ht
    rw [map_add]
    refine I.add_mem ?_ ?_
    · clear ht
      induction c with
      | add c₁ c₂ h₁ h₂ => rw [add_mul, map_add]; exact I.add_mem h₁ h₂
      | tmul p q =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hΘ, map_mul, mul_apply_eq_comp]
        exact I.mul_mem_right _
          (aeval_apply_smul_mem_of_le_comap (q := I.restrictScalars k) hx p _ hI)
    · clear ht
      induction d with
      | add c₁ c₂ h₁ h₂ => rw [add_mul, map_add]; exact I.add_mem h₁ h₂
      | tmul p q =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hΘ, map_mul (aeval _) q, mul_apply_eq_comp]
        exact I.mul_mem_left _
          (aeval_apply_smul_mem_of_le_comap (q := I.restrictScalars k) hy q _ hI)
  have := LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq hmul.symm Q) 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, aeval_algHom_apply] at this
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one] at this
  rw [Algebra.TensorProduct.one_def, hΘ, map_one] at this
  exact this ▸ hJ _ hQJ

/-- **Products of functions annihilated by monic polynomials in a translation.** For monic
polynomials `P` and `P'` there is a monic `Q` such that, for every self-map `T` of a set and every
`T`-stable filter `l`, if `P(T) f` and `P'(T) f'` vanish eventually along `l`, then so does
`Q(T) (f f')`. -/
theorem exists_monic_forall_eventually_aeval_funLeft_mul_eq_zero {P P' : k[X]} (hP : P.Monic)
    (hP' : P'.Monic) :
    ∃ Q : k[X], Q.Monic ∧ ∀ {α : Type w} {T : α → α} {l : Filter α}, Tendsto T l l →
      ∀ {f f' : α → k}, (∀ᶠ x in l, aeval (LinearMap.funLeft k k T) P f x = 0) →
        (∀ᶠ x in l, aeval (LinearMap.funLeft k k T) P' f' x = 0) →
          ∀ᶠ x in l, aeval (LinearMap.funLeft k k T) Q (f * f') x = 0 := by
  obtain ⟨Q, hQ, h⟩ := exists_monic_forall_aeval_mul_mem hP hP'
  refine ⟨Q, hQ, fun {α T l} hT f f' hf hf' ↦ ?_⟩
  let I : Ideal (α → k) :=
    { carrier := {f | ∀ᶠ x in l, f x = 0}
      zero_mem' := .of_forall fun _ ↦ rfl
      add_mem' := fun hf hg ↦ by filter_upwards [hf, hg] with x h₁ h₂; simp [h₁, h₂]
      smul_mem' := fun c f hf ↦ by filter_upwards [hf] with x h; simp [h] }
  exact h (AlgHom.ofLinearMap (LinearMap.funLeft k k T) rfl fun _ _ ↦ rfl) (I := I)
    (fun f hf ↦ hT.eventually hf) hf hf'

end Polynomial
