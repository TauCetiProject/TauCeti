/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basic
import TauCeti.Algebra.Algebra.Subalgebra.LinearMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Generators

/-!
# Linear maps over scalar extensions of the integral form

Let `A = ℤ[v, v⁻¹]`, let `K` be a field over `A` in which `v` is not a root of unity, or in which
`v ≠ v⁻¹` if every `dᵢ` is `1`, and let `U_A = integralForm D K` be Lusztig's integral
form of the quantized enveloping algebra. For a commutative `A`-algebra `R`, an `R`-linear map
between modules over `R ⊗_A U_A` is linear over `R ⊗_A U_A` if it commutes with the elements
`1 ⊗ x`, for `x` one of the divided powers `Eᵢ^(m)`, `Fᵢ^(m)` and the toral binomials
`[K_y; c choose m]`. The parameter may be a root of unity in `R`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.linearMapOfGenerators`: the `R ⊗_A U_A`-linear map given by
  an `R`-linear map which commutes with the generators.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} [Field K] [Algebra ℤ[T;T⁻¹] K]

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] {M N : Type*}
  [AddCommMonoid M] [Module R M] [Module (R ⊗[ℤ[T;T⁻¹]] integralForm D K) M]
  [IsScalarTower R (R ⊗[ℤ[T;T⁻¹]] integralForm D K) M]
  [AddCommMonoid N] [Module R N] [Module (R ⊗[ℤ[T;T⁻¹]] integralForm D K) N]
  [IsScalarTower R (R ⊗[ℤ[T;T⁻¹]] integralForm D K) N]

/-- Under the hypotheses of `integralForm_eq_adjoin_of_simpleToralBinomial_mem`, for example if `v`
is not a root of unity in `K`, an `R`-linear map between modules over `R ⊗_A U_A` which commutes
with `1 ⊗ x`, for `x` in the three families of generators `Eᵢ^(m)`, `Fᵢ^(m)` and
`[K_y; c choose m]` of `U_A`, as an `R ⊗_A U_A`-linear map. The hypothesis `hK` holds by
`simpleToralBinomial_mem_integralFormTorus` if `v` is not a root of unity in `K` or if every `dᵢ`
is `1`. -/
noncomputable def linearMapOfGenerators
    (hv : laurentParameter K - (laurentParameter K)⁻¹ ≠ 0)
    (hK : ∀ i m, simpleToralBinomial D (laurentParameter K) i m ∈ integralFormTorus D K)
    (φ : M →ₗ[R] N)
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
    refine φ.toAddMonoidHom.map_smul_of_adjoin_eq_top (adjoin_one_tmul_generators_eq_top D R hv hK)
      (fun r x => ?_) ?_
    · rw [algebraMap_smul, algebraMap_smul]
      exact map_smul φ r x
    · rintro _ (⟨i, m, rfl⟩ | ⟨i, m, rfl⟩ | ⟨y, c, m, rfl⟩) x
      exacts [he i m x, hf i m x, ht y c m x]

@[simp]
theorem coe_linearMapOfGenerators (hv hK) (φ : M →ₗ[R] N) (he hf ht) :
    ⇑(linearMapOfGenerators (D := D) (K := K) hv hK φ he hf ht) = φ := (rfl)

end TauCeti.QuantizedEnvelopingAlgebra
