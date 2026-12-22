/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# Rescaling the generators of Lusztig's integral form

Let `cᵢ` be units of `ℤ[v, v⁻¹]`. The automorphism `Eᵢ ↦ cᵢ Eᵢ`, `Fᵢ ↦ cᵢ⁻¹ Fᵢ`, `K_y ↦ K_y` of the
quantized enveloping algebra preserves Lusztig's integral form `U_A`. So it induces an automorphism
of each specialization `U_R = R ⊗_A U_A`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormRescale`: the automorphism of `U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedRescale`: the automorphism of `U_R`.
-/

public section

noncomputable section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

/-- Rescaling the generators fixes the toral binomials. -/
@[simp]
theorem rescale_toralBinomial {K : Type*} [Field K] (q : K) (s : ι → Kˣ) (u : K) (y : Y) (b : ℤ)
    (m : ℕ) : rescale D q s (toralBinomial D q u y b m) = toralBinomial D q u y b m := by
  induction m with
  | zero => simp
  | succ m ih => simp [toralBinomial_succ, ih]

@[simp]
theorem rescale_simpleToralBinomial {K : Type*} [Field K] (q : K) (s : ι → Kˣ) (i : ι) (m : ℕ) :
    rescale D q s (simpleToralBinomial D q i m) = simpleToralBinomial D q i m := by
  simp [simpleToralBinomial_def]

/-- Rescaling the generators multiplies `Eᵢ^(n)` by `sᵢⁿ`. -/
theorem rescale_quantumDividedPower_e {K : Type*} [Field K] (q : K) (s : ι → Kˣ) (p : K) (i : ι)
    (n : ℕ) : rescale D q s (quantumDividedPower p (e D q i) n) =
      (s i : K) ^ n • quantumDividedPower p (e D q i) n := by
  rw [map_quantumDividedPower, rescale_e, quantumDividedPower_smul]

/-- Rescaling the generators multiplies `Fᵢ^(n)` by `sᵢ⁻ⁿ`. -/
theorem rescale_quantumDividedPower_f {K : Type*} [Field K] (q : K) (s : ι → Kˣ) (p : K) (i : ι)
    (n : ℕ) : rescale D q s (quantumDividedPower p (f D q i) n) =
      (s i : K)⁻¹ ^ n • quantumDividedPower p (f D q i) n := by
  rw [map_quantumDividedPower, rescale_f, quantumDividedPower_smul]

section Integral

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] (c : ι → ℤ[T;T⁻¹]ˣ)

/-- The images in `K` of units of `ℤ[v, v⁻¹]`. -/
local notation "cK" => fun i => Units.map (algebraMap ℤ[T;T⁻¹] K : ℤ[T;T⁻¹] →* K) (c i)

private theorem rescale_units_e (i : ι) (n : ℕ) :
    rescale D (laurentParameter K) cK
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D _ i) n) =
      ((c i ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D _ i) n := by
  rw [rescale_quantumDividedPower_e,
    ← algebraMap_smul K ((c i ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]), Units.val_pow_eq_pow_val, map_pow]
  rfl

private theorem rescale_units_f (i : ι) (n : ℕ) :
    rescale D (laurentParameter K) cK
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D _ i) n) =
      (((c i)⁻¹ ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D _ i) n := by
  rw [rescale_quantumDividedPower_f,
    ← algebraMap_smul K (((c i)⁻¹ ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]),
    ← Units.val_inv_eq_inv_val, ← map_inv, Units.val_pow_eq_pow_val, map_pow]
  rfl

/-- `U_A` is stable under rescaling the generators by units of `ℤ[v, v⁻¹]`. -/
theorem rescale_mem_integralForm {x : QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hx : x ∈ integralForm D K) : rescale D (laurentParameter K) cK x ∈ integralForm D K := by
  refine integralForm_induction (fun i m => ?_) (fun i m => ?_) (fun y => ?_) (fun i m => ?_)
    (fun y b m => ?_) (fun a => ?_) (fun x y hx hy => ?_) (fun x y hx hy => ?_) hx
  · rw [rescale_units_e]
    exact Subalgebra.smul_mem _ (quantumDividedPower_e_mem_integralForm i m) _
  · rw [rescale_units_f]
    exact Subalgebra.smul_mem _ (quantumDividedPower_f_mem_integralForm i m) _
  · simpa using k_mem_integralForm y
  · simpa using simpleToralBinomial_mem_integralForm i m
  · simpa using toralBinomial_mem_integralForm y b m
  · rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  · rw [map_add]; exact add_mem hx hy
  · rw [map_mul]; exact mul_mem hx hy

variable (D K) in
private def integralFormRescaleHom : integralForm D K →ₐ[ℤ[T;T⁻¹]] integralForm D K :=
  (((rescale D (laurentParameter K) cK).toAlgHom.restrictScalars ℤ[T;T⁻¹]).comp
    (integralForm D K).val).codRestrict _ fun x => rescale_mem_integralForm c x.property

private theorem integralFormRescaleHom_comp (c' : ι → ℤ[T;T⁻¹]ˣ) (h : ∀ i, c i * c' i = 1) :
    (integralFormRescaleHom D K c).comp (integralFormRescaleHom D K c') = AlgHom.id _ _ := by
  have hc : (fun i => (Units.map (algebraMap ℤ[T;T⁻¹] K : ℤ[T;T⁻¹] →* K) (c' i))) =
      fun i => (Units.map (algebraMap ℤ[T;T⁻¹] K : ℤ[T;T⁻¹] →* K) (c i))⁻¹ := by
    funext i
    rw [← map_inv, eq_inv_of_mul_eq_one_right (h i)]
  refine AlgHom.ext fun x => Subtype.ext ?_
  change rescale D (laurentParameter K) cK (rescale D (laurentParameter K) _ (x : _)) = x
  rw [hc, ← rescale_symm, AlgEquiv.apply_symm_apply]

variable (D K) in
/-- The automorphism `Eᵢ^(n) ↦ cᵢⁿ Eᵢ^(n)`, `Fᵢ^(n) ↦ cᵢ⁻ⁿ Fᵢ^(n)`, `K_y ↦ K_y` of Lusztig's
integral form, for units `cᵢ` of `ℤ[v, v⁻¹]`. -/
def integralFormRescale : integralForm D K ≃ₐ[ℤ[T;T⁻¹]] integralForm D K :=
  AlgEquiv.ofAlgHom (integralFormRescaleHom D K c) (integralFormRescaleHom D K fun i => (c i)⁻¹)
    (integralFormRescaleHom_comp _ _ fun i => mul_inv_cancel (c i))
    (integralFormRescaleHom_comp _ _ fun i => inv_mul_cancel (c i))

@[simp]
theorem coe_integralFormRescale (x : integralForm D K) :
    (integralFormRescale D K c x : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      rescale D (laurentParameter K) cK x := (rfl)

@[simp]
theorem integralFormRescale_symm :
    (integralFormRescale D K c).symm = integralFormRescale D K fun i => (c i)⁻¹ := (rfl)

end Integral

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] (c : ι → ℤ[T;T⁻¹]ˣ)

variable (D R) in
/-- The automorphism of the specialized integral form `U_R` that multiplies `Eᵢ^(n)` by `cᵢⁿ` and
`Fᵢ^(n)` by `cᵢ⁻ⁿ` and fixes the toral part, for units `cᵢ` of `ℤ[v, v⁻¹]`. -/
def specializedRescale : IntegralFormBaseChange D R ≃ₐ[R] IntegralFormBaseChange D R :=
  Algebra.TensorProduct.congr AlgEquiv.refl (integralFormRescale D _ c)

@[simp]
theorem specializedRescale_tmul (r : R) (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    specializedRescale D R c (r ⊗ₜ x) = r ⊗ₜ integralFormRescale D _ c x := (rfl)

@[simp]
theorem specializedRescale_symm :
    (specializedRescale D R c).symm = specializedRescale D R fun i => (c i)⁻¹ := (rfl)

@[simp]
theorem specializedRescale_specializedDividedE (i : ι) (n : ℕ) :
    specializedRescale D R c (specializedDividedE D R i n) =
      algebraMap ℤ[T;T⁻¹] R (c i ^ n : ℤ[T;T⁻¹]ˣ) • specializedDividedE D R i n := by
  rw [specializedDividedE_def, specializedRescale_tmul, algebraMap_smul, ← tmul_smul]
  exact congrArg _ (Subtype.ext (rescale_units_e c i n))

@[simp]
theorem specializedRescale_specializedDividedF (i : ι) (n : ℕ) :
    specializedRescale D R c (specializedDividedF D R i n) =
      algebraMap ℤ[T;T⁻¹] R ((c i)⁻¹ ^ n : ℤ[T;T⁻¹]ˣ) • specializedDividedF D R i n := by
  rw [specializedDividedF_def, specializedRescale_tmul, algebraMap_smul, ← tmul_smul]
  exact congrArg _ (Subtype.ext (rescale_units_f c i n))

@[simp]
theorem specializedRescale_specializedK (y : Y) :
    specializedRescale D R c (specializedK D R y) = specializedK D R y := by
  rw [specializedK_def, specializedRescale_tmul]
  exact congrArg _ (Subtype.ext (rescale_k ..))

@[simp]
theorem specializedRescale_specializedToralBinomial (y : Y) (b : ℤ) (n : ℕ) :
    specializedRescale D R c (specializedToralBinomial D R y b n) =
      specializedToralBinomial D R y b n := by
  rw [specializedToralBinomial_def, specializedRescale_tmul]
  exact congrArg _ (Subtype.ext (by simp))

@[simp]
theorem specializedRescale_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    specializedRescale D R c (specializedSimpleToralBinomial D R i n) =
      specializedSimpleToralBinomial D R i n := by
  rw [specializedSimpleToralBinomial_def, specializedRescale_tmul]
  exact congrArg _ (Subtype.ext (by simp))

end TauCeti.QuantizedEnvelopingAlgebra
