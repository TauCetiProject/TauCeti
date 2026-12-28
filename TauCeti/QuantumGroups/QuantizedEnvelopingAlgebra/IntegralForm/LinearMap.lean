/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Subalgebra.LinearMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Generators

/-!
# Linear maps over scalar extensions of the integral form

Let `A = ℤ[v, v⁻¹]`, let `K` be a field over `A` in which `v` is not a root of unity, and let
`U_A = integralForm D K` be Lusztig's integral form of the quantized enveloping algebra. For a
commutative `A`-algebra `R`, an `R`-linear map between modules over `R ⊗_A U_A` is linear over
`R ⊗_A U_A` if it commutes with the elements `1 ⊗ x`, for `x` one of the divided powers `Eᵢ^(m)`,
`Fᵢ^(m)` and the toral binomials `[K_y; c choose m]`. Similarly, an `R`-submodule which is stable
under these elements is stable under `R ⊗_A U_A`. The parameter may be a root of unity in `R`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.linearMapOfGenerators`: the `R ⊗_A U_A`-linear map given by
  an `R`-linear map which commutes with the generators.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.smul_mem_of_forall_generators_smul_mem`: an `R`-submodule
  which is stable under the generators is stable under `R ⊗_A U_A`.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} [Field K] [Algebra ℤ[T;T⁻¹] K]

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

variable (D R) in
/-- The three families of generators of `U_A` generate the `R`-algebra `R ⊗_A U_A`. -/
private theorem adjoin_one_tmul_generators_eq_top
    (hv : IsGenericQuantumParameter (laurentParameter K)) :
    Algebra.adjoin R {u : R ⊗[ℤ[T;T⁻¹]] integralForm D K |
      (∃ i m, u = 1 ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralForm i m⟩) ∨
      (∃ i m, u = 1 ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralForm i m⟩) ∨
      ∃ y c m, u = 1 ⊗ₜ ⟨_, toralBinomial_mem_integralForm y c m⟩} = ⊤ := by
  have hU := integralForm_eq_adjoin D K hv
  have hgen := (Algebra.comap_val_adjoin hU.ge).symm.trans
    (eq_top_iff.mpr fun x _ => hU.le x.property)
  refine top_unique ((Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (R := ℤ[T;T⁻¹]) (A := R) _
    hgen).ge.trans (Algebra.adjoin_mono ?_))
  rintro _ ⟨⟨_, _⟩, (⟨⟨i, m⟩, rfl⟩ | ⟨⟨i, m⟩, rfl⟩) | ⟨⟨y, c, m⟩, rfl⟩, rfl⟩
  exacts [.inl ⟨i, m, rfl⟩, .inr (.inl ⟨i, m, rfl⟩), .inr (.inr ⟨y, c, m, rfl⟩)]

variable {M N : Type*}
  [AddCommMonoid M] [Module R M] [Module (R ⊗[ℤ[T;T⁻¹]] integralForm D K) M]
  [IsScalarTower R (R ⊗[ℤ[T;T⁻¹]] integralForm D K) M]
  [AddCommMonoid N] [Module R N] [Module (R ⊗[ℤ[T;T⁻¹]] integralForm D K) N]
  [IsScalarTower R (R ⊗[ℤ[T;T⁻¹]] integralForm D K) N]

/-- An `R`-linear map between modules over `R ⊗_A U_A` which commutes with `1 ⊗ x`, for `x` in the
three families of generators `Eᵢ^(m)`, `Fᵢ^(m)` and `[K_y; c choose m]` of `U_A`, as an
`R ⊗_A U_A`-linear map. -/
noncomputable def linearMapOfGenerators
    (hv : IsGenericQuantumParameter (laurentParameter K)) (φ : M →ₗ[R] N)
    (he : ∀ i m x, φ (((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
        (⟨_, quantumDividedPower_e_mem_integralForm i m⟩ : integralForm D K)) • x) =
      ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
        (⟨_, quantumDividedPower_e_mem_integralForm i m⟩ : integralForm D K)) • φ x)
    (hf : ∀ i m x, φ (((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
        (⟨_, quantumDividedPower_f_mem_integralForm i m⟩ : integralForm D K)) • x) =
      ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
        (⟨_, quantumDividedPower_f_mem_integralForm i m⟩ : integralForm D K)) • φ x)
    (ht : ∀ y c m x, φ (((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
        (⟨_, toralBinomial_mem_integralForm y c m⟩ : integralForm D K)) • x) =
      ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
        (⟨_, toralBinomial_mem_integralForm y c m⟩ : integralForm D K)) • φ x) :
    M →ₗ[R ⊗[ℤ[T;T⁻¹]] integralForm D K] N where
  toFun := φ
  map_add' := map_add φ
  map_smul' := by
    refine φ.toAddMonoidHom.map_smul_of_adjoin_eq_top (adjoin_one_tmul_generators_eq_top D R hv)
      (fun r x => ?_) ?_
    · rw [algebraMap_smul, algebraMap_smul]
      exact map_smul φ r x
    · rintro _ (⟨i, m, rfl⟩ | ⟨i, m, rfl⟩ | ⟨y, c, m, rfl⟩) x
      exacts [he i m x, hf i m x, ht y c m x]

@[simp]
theorem coe_linearMapOfGenerators (hv) (φ : M →ₗ[R] N) (he hf ht) :
    ⇑(linearMapOfGenerators (D := D) (K := K) hv φ he hf ht) = φ := (rfl)

omit [AddCommMonoid N] [Module R N] [Module (R ⊗[ℤ[T;T⁻¹]] integralForm D K) N]
  [IsScalarTower R (R ⊗[ℤ[T;T⁻¹]] integralForm D K) N] in
/-- An `R`-submodule of a module over `R ⊗_A U_A` which is stable under `1 ⊗ x`, for `x` in the
three families of generators `Eᵢ^(m)`, `Fᵢ^(m)` and `[K_y; c choose m]` of `U_A`, is stable under
`R ⊗_A U_A`. -/
theorem smul_mem_of_forall_generators_smul_mem
    (hv : IsGenericQuantumParameter (laurentParameter K)) {S : Submodule R M}
    (he : ∀ i m, ∀ x ∈ S, ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
      (⟨_, quantumDividedPower_e_mem_integralForm i m⟩ : integralForm D K)) • x ∈ S)
    (hf : ∀ i m, ∀ x ∈ S, ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
      (⟨_, quantumDividedPower_f_mem_integralForm i m⟩ : integralForm D K)) • x ∈ S)
    (ht : ∀ y c m, ∀ x ∈ S, ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
      (⟨_, toralBinomial_mem_integralForm y c m⟩ : integralForm D K)) • x ∈ S)
    (u : R ⊗[ℤ[T;T⁻¹]] integralForm D K) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  refine S.smul_mem_of_mem_adjoin ?_
    ((adjoin_one_tmul_generators_eq_top D R hv).ge Algebra.mem_top) hx
  rintro _ (⟨i, m, rfl⟩ | ⟨i, m, rfl⟩ | ⟨y, c, m, rfl⟩) x hx
  exacts [he i m x hx, hf i m x hx, ht y c m x hx]

end TauCeti.QuantizedEnvelopingAlgebra
