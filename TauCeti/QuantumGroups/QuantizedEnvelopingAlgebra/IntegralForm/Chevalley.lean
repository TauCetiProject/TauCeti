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
involution of `U_R`, which exchanges the `Eᵢ^(n)` and the `Fᵢ^(n)`, sends `K_y` to `K_(-y)`, and
sends the toral binomial `[K_y; c choose n]` to `[K_(-y); c choose n]`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormChevalleyInvolution`: the involution of `U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedChevalleyInvolution`: the involution of `U_R`.

## Main results

* `specializedChevalleyInvolution_specializedDividedE`,
  `specializedChevalleyInvolution_specializedDividedF`,
  `specializedChevalleyInvolution_specializedK`,
  `specializedChevalleyInvolution_specializedToralBinomial`,
  `specializedChevalleyInvolution_specializedSimpleToralBinomial`: the values on the generators.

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
def integralFormChevalleyInvolution : integralForm D K ≃ₐ[ℤ[T;T⁻¹]] integralForm D K :=
  let f : integralForm D K →ₐ[ℤ[T;T⁻¹]] integralForm D K :=
    ((((chevalleyInvolution D (laurentParameter K)).restrictScalars ℤ[T;T⁻¹]).toAlgHom).comp
      (integralForm D K).val).codRestrict (integralForm D K) fun x =>
        chevalleyInvolution_mem_integralForm x.property
  have h : f.comp f = AlgHom.id _ _ := by
    ext x
    simp [f]
  AlgEquiv.ofAlgHom f f h h

/-- The involution of `U_A` is the Chevalley involution of `U_v` on underlying elements. -/
@[simp]
theorem coe_integralFormChevalleyInvolution (x : integralForm D K) :
    (integralFormChevalleyInvolution D K x : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      chevalleyInvolution D (laurentParameter K) x := by
  simp [integralFormChevalleyInvolution]

variable (D K) in
/-- The Chevalley involution of `U_A` is its own inverse. -/
@[simp]
theorem integralFormChevalleyInvolution_symm :
    (integralFormChevalleyInvolution D K).symm = integralFormChevalleyInvolution D K := by
  rw [integralFormChevalleyInvolution, AlgEquiv.ofAlgHom_symm]

/-- Applying the Chevalley involution of `U_A` twice gives the identity. -/
@[simp]
theorem integralFormChevalleyInvolution_integralFormChevalleyInvolution (x : integralForm D K) :
    integralFormChevalleyInvolution D K (integralFormChevalleyInvolution D K x) = x := by
  simpa only [integralFormChevalleyInvolution_symm] using
    (integralFormChevalleyInvolution D K).symm_apply_apply x

end IntegralForm

/-! ### The involution of `U_R` -/

variable (D R) in
/-- The Chevalley involution of `U_R`, which exchanges the `Eᵢ^(n)` and the `Fᵢ^(n)`. -/
def specializedChevalleyInvolution : IntegralFormBaseChange D R ≃ₐ[R] IntegralFormBaseChange D R :=
  Algebra.TensorProduct.congr AlgEquiv.refl (integralFormChevalleyInvolution D K₀)

/-- The involution of `U_R` sends `r ⊗ x` to `r ⊗ x'`, where `x'` is the image of `x` under the
involution of `U_A`. -/
@[simp]
theorem specializedChevalleyInvolution_tmul (r : R) (x : integralForm D K₀) :
    specializedChevalleyInvolution D R (r ⊗ₜ x) = r ⊗ₜ integralFormChevalleyInvolution D K₀ x := by
  simp [specializedChevalleyInvolution]

variable (D R) in
/-- The Chevalley involution of `U_R` is its own inverse. -/
@[simp]
theorem specializedChevalleyInvolution_symm :
    (specializedChevalleyInvolution D R).symm = specializedChevalleyInvolution D R := by
  rw [specializedChevalleyInvolution, ← Algebra.TensorProduct.congr_symm, AlgEquiv.refl_symm,
    integralFormChevalleyInvolution_symm]

/-- Applying the Chevalley involution of `U_R` twice gives the identity. -/
@[simp]
theorem specializedChevalleyInvolution_specializedChevalleyInvolution
    (u : IntegralFormBaseChange D R) :
    specializedChevalleyInvolution D R (specializedChevalleyInvolution D R u) = u := by
  simpa only [specializedChevalleyInvolution_symm] using
    (specializedChevalleyInvolution D R).symm_apply_apply u

/-- The Chevalley involution of `U_R` sends `Fᵢ^(n)` to `Eᵢ^(n)`. -/
@[simp]
theorem specializedChevalleyInvolution_specializedDividedF (i : ι) (n : ℕ) :
    specializedChevalleyInvolution D R (specializedDividedF D R i n) =
      specializedDividedE D R i n := by
  rw [specializedDividedF_def, specializedChevalleyInvolution_tmul, specializedDividedE_def]
  exact congrArg _ (Subtype.ext (by simp))

/-- The Chevalley involution of `U_R` sends `Eᵢ^(n)` to `Fᵢ^(n)`. -/
@[simp]
theorem specializedChevalleyInvolution_specializedDividedE (i : ι) (n : ℕ) :
    specializedChevalleyInvolution D R (specializedDividedE D R i n) =
      specializedDividedF D R i n := by
  rw [← specializedChevalleyInvolution_specializedDividedF,
    specializedChevalleyInvolution_specializedChevalleyInvolution]

/-- The Chevalley involution of `U_R` sends `K_y` to `K_(-y)`. -/
@[simp]
theorem specializedChevalleyInvolution_specializedK (y : Y) :
    specializedChevalleyInvolution D R (specializedK D R y) = specializedK D R (-y) := by
  rw [specializedK_def, specializedChevalleyInvolution_tmul, specializedK_def]
  exact congrArg _ (Subtype.ext (by simp only [coe_integralFormChevalleyInvolution,
    chevalleyInvolution_k]))

/-- The Chevalley involution of `U_R` sends the toral binomial `[K_y; c choose n]` to
`[K_(-y); c choose n]`: it replaces `y` by `-y` and keeps `c` and `n`. -/
@[simp]
theorem specializedChevalleyInvolution_specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    specializedChevalleyInvolution D R (specializedToralBinomial D R y c n) =
      specializedToralBinomial D R (-y) c n := by
  rw [specializedToralBinomial_def, specializedChevalleyInvolution_tmul,
    specializedToralBinomial_def]
  exact congrArg _ (Subtype.ext (by simp))

/-- The image of `[Kᵢ; 0 choose n]` in the parameter `vᵢ` is `[Kᵢ⁻¹; 0 choose n]` in `vᵢ`. -/
theorem specializedChevalleyInvolution_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    specializedChevalleyInvolution D R (specializedSimpleToralBinomial D R i n) =
      1 ⊗ₜ ⟨toralBinomial D v₀ (v₀ ^ D.symmetrizer i) (-D.simpleTorus i) 0 n,
        toralBinomial_neg_simpleTorus_mem_integralForm i n⟩ := by
  rw [specializedSimpleToralBinomial_def, specializedChevalleyInvolution_tmul]
  exact congrArg _ (Subtype.ext
    (by simp only [coe_integralFormChevalleyInvolution, simpleToralBinomial_def,
      chevalleyInvolution_toralBinomial]))

end TauCeti.QuantizedEnvelopingAlgebra
