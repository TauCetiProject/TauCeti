/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# The Chevalley involution of a specialized integral form

Let `U_R = R ⊗_A U_A` be the specialization of Lusztig's integral form over a commutative
`A = ℤ[v, v⁻¹]`-algebra `R`. The Chevalley involution of `U_v` preserves `U_A`, so it gives an
involution of `U_R`, which exchanges the `Eᵢ^(n)` and the `Fᵢ^(n)` and sends `K_y` to `K_(-y)`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormChevalley`: the involution of `U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedChevalley`: the involution of `U_R`.

## Main results

* `specializedChevalley_specializedDividedE`, `specializedChevalley_specializedDividedF`,
  `specializedChevalley_specializedK`, `specializedChevalley_specializedToralBinomial`,
  `specializedChevalley_specializedSimpleToralBinomial`: the values on the generators.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

noncomputable section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v₀" => laurentParameter (FractionRing ℤ[T;T⁻¹])

/-! ### The involution of `U_A` -/

section IntegralForm

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

variable (D K) in
/-- The Chevalley involution of `U_A`, the restriction of the Chevalley involution of `U_v`. -/
def integralFormChevalley : integralForm D K ≃ₐ[ℤ[T;T⁻¹]] integralForm D K :=
  let f : integralForm D K →ₐ[ℤ[T;T⁻¹]] integralForm D K :=
    ((((chevalleyInvolution D (laurentParameter K)).restrictScalars ℤ[T;T⁻¹]).toAlgHom).comp
      (integralForm D K).val).codRestrict (integralForm D K) fun x =>
        chevalleyInvolution_mem_integralForm x.property
  -- On underlying elements `f` is `chevalleyInvolution D (laurentParameter K)`, by definition.
  have h : f.comp f = AlgHom.id _ _ :=
    AlgHom.ext fun x => Subtype.ext
      (chevalleyInvolution_chevalleyInvolution D (laurentParameter K) x)
  AlgEquiv.ofAlgHom f f h h

@[simp]
theorem coe_integralFormChevalley (x : integralForm D K) :
    (integralFormChevalley D K x : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      chevalleyInvolution D (laurentParameter K) x :=
  (rfl)

variable (D K) in
@[simp]
theorem integralFormChevalley_symm :
    (integralFormChevalley D K).symm = integralFormChevalley D K :=
  -- The inverse in the definition is the same map.
  (rfl)

end IntegralForm

/-! ### The involution of `U_R` -/

variable (D R) in
/-- The Chevalley involution of `U_R`, which exchanges the `Eᵢ^(n)` and the `Fᵢ^(n)`. -/
def specializedChevalley : IntegralFormBaseChange D R ≃ₐ[R] IntegralFormBaseChange D R :=
  Algebra.TensorProduct.congr AlgEquiv.refl (integralFormChevalley D K₀)

theorem specializedChevalley_tmul (r : R) (x : integralForm D K₀) :
    specializedChevalley D R (r ⊗ₜ x) =
      r ⊗ₜ ⟨chevalleyInvolution D v₀ x, chevalleyInvolution_mem_integralForm x.property⟩ :=
  -- `Algebra.TensorProduct.congr` acts on pure tensors factor by factor, by definition.
  (rfl)

variable (D R) in
@[simp]
theorem specializedChevalley_symm : (specializedChevalley D R).symm = specializedChevalley D R :=
  -- `integralFormChevalley` is its own inverse, by definition.
  (rfl)

@[simp]
theorem specializedChevalley_specializedChevalley (u : IntegralFormBaseChange D R) :
    specializedChevalley D R (specializedChevalley D R u) = u :=
  (specializedChevalley D R).symm_apply_apply u

@[simp]
theorem specializedChevalley_specializedDividedF (i : ι) (n : ℕ) :
    specializedChevalley D R (specializedDividedF D R i n) = specializedDividedE D R i n := by
  rw [specializedDividedF_def, specializedChevalley_tmul, specializedDividedE_def]
  exact congrArg _ (Subtype.ext (by simp))

@[simp]
theorem specializedChevalley_specializedDividedE (i : ι) (n : ℕ) :
    specializedChevalley D R (specializedDividedE D R i n) = specializedDividedF D R i n := by
  rw [← specializedChevalley_specializedDividedF, specializedChevalley_specializedChevalley]

@[simp]
theorem specializedChevalley_specializedK (y : Y) :
    specializedChevalley D R (specializedK D R y) = specializedK D R (-y) := by
  rw [specializedK_def, specializedChevalley_tmul, specializedK_def]
  exact congrArg _ (Subtype.ext (chevalleyInvolution_k D v₀ y))

@[simp]
theorem specializedChevalley_specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    specializedChevalley D R (specializedToralBinomial D R y c n) =
      specializedToralBinomial D R (-y) c n := by
  rw [specializedToralBinomial_def, specializedChevalley_tmul, specializedToralBinomial_def]
  exact congrArg _ (Subtype.ext (by simp))

/-- The image of `[Kᵢ; 0 choose n]` in the parameter `vᵢ` is `[Kᵢ⁻¹; 0 choose n]` in `vᵢ`. -/
@[simp]
theorem specializedChevalley_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    specializedChevalley D R (specializedSimpleToralBinomial D R i n) =
      1 ⊗ₜ ⟨toralBinomial D v₀ (v₀ ^ D.symmetrizer i) (-D.simpleTorus i) 0 n,
        toralBinomial_neg_simpleTorus_mem_integralForm i n⟩ := by
  rw [specializedSimpleToralBinomial_def, specializedChevalley_tmul]
  exact congrArg _ (Subtype.ext
    (by simp only [simpleToralBinomial_def, chevalleyInvolution_toralBinomial]))

end TauCeti.QuantizedEnvelopingAlgebra
