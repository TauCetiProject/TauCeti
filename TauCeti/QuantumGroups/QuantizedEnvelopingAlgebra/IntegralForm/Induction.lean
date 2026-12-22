/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# Induction on the specialized integral form

Let `U_R = R ⊗ U_A` be the specialization of Lusztig's integral form to a commutative
`ℤ[v, v⁻¹]`-algebra `R`. It is generated as an `R`-algebra by the images of the generators of `U_A`:
the divided powers `Eᵢ^(n)`, `Fᵢ^(n)`, the `K_y` and the toral binomials. This file states this as
an induction principle and as an extensionality lemma for algebra homomorphisms.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormBaseChange_induction`: the induction principle.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormBaseChange_algHom_ext`: two algebra homomorphisms
  out of `U_R` that agree on the generators are equal.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- **Induction on the specialized integral form**: a predicate that holds on the images of the
generators of `U_A` and on the scalars, and is closed under addition and multiplication, holds
everywhere. -/
@[elab_as_elim]
theorem integralFormBaseChange_induction {P : IntegralFormBaseChange D R → Prop}
    (dividedE : ∀ i n, P (specializedDividedE D R i n))
    (dividedF : ∀ i n, P (specializedDividedF D R i n))
    (k : ∀ y, P (specializedK D R y))
    (simpleToralBinomial : ∀ i n, P (specializedSimpleToralBinomial D R i n))
    (toralBinomial : ∀ y c n, P (specializedToralBinomial D R y c n))
    (scalar : ∀ r, P (algebraMap R _ r))
    (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ x y, P x → P y → P (x * y))
    (x : IntegralFormBaseChange D R) : P x := by
  have key (x : integralForm D (FractionRing ℤ[T;T⁻¹])) : P (1 ⊗ₜ x) := by
    have h : ∃ hx : (x : QuantizedEnvelopingAlgebra D _) ∈ integralForm D (FractionRing ℤ[T;T⁻¹]),
        P (1 ⊗ₜ ⟨x, hx⟩) := by
      refine integralForm_induction
        (P := fun x => ∃ hx : x ∈ integralForm D (FractionRing ℤ[T;T⁻¹]), P (1 ⊗ₜ ⟨x, hx⟩))
        (fun i n => ⟨quantumDividedPower_e_mem_integralForm i n, ?_⟩)
        (fun i n => ⟨quantumDividedPower_f_mem_integralForm i n, ?_⟩)
        (fun y => ⟨k_mem_integralForm y, ?_⟩)
        (fun i n => ⟨simpleToralBinomial_mem_integralForm i n, ?_⟩)
        (fun y c n => ⟨toralBinomial_mem_integralForm y c n, ?_⟩)
        (fun a => ⟨(integralForm D _).algebraMap_mem a, ?_⟩) ?_ ?_ x.property
      · simpa only [specializedDividedE_def] using dividedE i n
      · simpa only [specializedDividedF_def] using dividedF i n
      · simpa only [specializedK_def] using k y
      · simpa only [specializedSimpleToralBinomial_def] using simpleToralBinomial i n
      · simpa only [specializedToralBinomial_def] using toralBinomial y c n
      · have h := scalar (algebraMap ℤ[T;T⁻¹] R a)
        rw [← IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] R,
          Algebra.TensorProduct.algebraMap_apply'] at h
        exact h
      · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨add_mem ha hb, ?_⟩
        have h := add _ _ ha' hb'
        rwa [← TensorProduct.tmul_add] at h
      · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨mul_mem ha hb, ?_⟩
        have h := mul _ _ ha' hb'
        rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
    exact h.choose_spec
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    have h := mul _ _ (scalar r) (key x)
    rwa [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
  | add a b ha hb => exact add a b ha hb

/-- Two algebra homomorphisms out of the specialized integral form are equal when they agree on the
images of the generators of `U_A`. -/
theorem integralFormBaseChange_algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {f g : IntegralFormBaseChange D R →ₐ[R] B}
    (dividedE : ∀ i n, f (specializedDividedE D R i n) = g (specializedDividedE D R i n))
    (dividedF : ∀ i n, f (specializedDividedF D R i n) = g (specializedDividedF D R i n))
    (k : ∀ y, f (specializedK D R y) = g (specializedK D R y))
    (simpleToralBinomial : ∀ i n, f (specializedSimpleToralBinomial D R i n) =
      g (specializedSimpleToralBinomial D R i n))
    (toralBinomial : ∀ y c n, f (specializedToralBinomial D R y c n) =
      g (specializedToralBinomial D R y c n)) : f = g := by
  ext1 x
  induction x using integralFormBaseChange_induction with
  | dividedE i n => exact dividedE i n
  | dividedF i n => exact dividedF i n
  | k y => exact k y
  | simpleToralBinomial i n => exact simpleToralBinomial i n
  | toralBinomial y c n => exact toralBinomial y c n
  | scalar r => rw [AlgHom.commutes, AlgHom.commutes]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

end TauCeti.QuantizedEnvelopingAlgebra
