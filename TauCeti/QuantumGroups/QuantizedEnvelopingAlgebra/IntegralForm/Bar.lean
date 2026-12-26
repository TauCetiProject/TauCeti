/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Bar.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm

/-!
# Lusztig's bar involution on the integral form

Let `A = ℤ[v, v⁻¹]`, let `K` be a field over `A`, for instance `ℚ(v)`, and let `σ` be an involution
of `K` with `σ v = v⁻¹`. Lusztig's bar involution `ψ` of the quantized enveloping algebra over `K`
fixes the generators `Eᵢ^(n)`, `Fᵢ^(n)`, `[Kᵢ; 0 choose m]` and `[K_y; c choose m]` of the integral
form `U_A` and sends `K_y` to `K_(-y)`. So it preserves `U_A` and its positive and negative parts
`U_A^±`, and it restricts to a ring automorphism of `U_A` which is semilinear for the automorphism
`v ↦ v⁻¹` of `A`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormLusztigBar`: the restriction of `ψ` to `U_A`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.lusztigBar_mem_integralForm_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.lusztigBar_mem_integralFormPositive_iff` and
  `TauCeti.QuantizedEnvelopingAlgebra.lusztigBar_mem_integralFormNegative_iff`: `ψ x` lies in
  `U_A`, `U_A^+` or `U_A^-` exactly when `x` does.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormLusztigBar_smul`: on `U_A`, the bar involution is
  semilinear for `v ↦ v⁻¹`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- A ring endomorphism of `K` which inverts `v` restricts to `v ↦ v⁻¹` on the image of
`ℤ[v, v⁻¹]`. -/
theorem map_algebraMap_laurentPolynomial_int {σ : K →+* K}
    (hσ : σ (laurentParameter K) = (laurentParameter K)⁻¹) (a : ℤ[T;T⁻¹]) :
    σ (algebraMap ℤ[T;T⁻¹] K a) = algebraMap ℤ[T;T⁻¹] K (invert a) := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a => simp [hσ]

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  {σ : K →+* K} (hσ : σ (laurentParameter K) = (laurentParameter K)⁻¹)
  (hσ₂ : Function.Involutive σ)

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)
local notation "ψ" => lusztigBar D (laurentParameter_ne_zero K) hσ hσ₂

/-- On the scalars from `ℤ[v, v⁻¹]`, Lusztig's bar involution is `v ↦ v⁻¹`. -/
@[simp]
theorem lusztigBar_algebraMap_laurentPolynomial_int (a : ℤ[T;T⁻¹]) :
    ψ (algebraMap ℤ[T;T⁻¹] U a) = algebraMap ℤ[T;T⁻¹] U (invert a) := by
  rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K U, lusztigBar_algebraMap,
    map_algebraMap_laurentPolynomial_int hσ, ← IsScalarTower.algebraMap_apply]

private theorem lusztigBar_mem_integralForm {x : U} (hx : x ∈ integralForm D K) :
    ψ x ∈ integralForm D K := by
  refine integralForm_induction (fun i m => ?_) (fun i m => ?_) (fun y => ?_) (fun i m => ?_)
    (fun y c m => ?_) (fun a => ?_) (fun x y hx hy => ?_) (fun x y hx hy => ?_) hx
  · simpa using quantumDividedPower_e_mem_integralForm i m
  · simpa using quantumDividedPower_f_mem_integralForm i m
  · simpa using k_mem_integralForm (-y)
  · simpa using simpleToralBinomial_mem_integralForm i m
  · simpa [lusztigBar_toralBinomial D _ hσ hσ₂ hσ] using toralBinomial_mem_integralForm y c m
  · simp
  · simpa using add_mem hx hy
  · simpa using mul_mem hx hy

private theorem lusztigBar_mem_integralFormPositive {x : U} (hx : x ∈ integralFormPositive D K) :
    ψ x ∈ integralFormPositive D K := by
  refine integralFormPositive_induction (fun i n => ?_) (fun a => ?_) (fun x y hx hy => ?_)
    (fun x y hx hy => ?_) hx
  · simpa using quantumDividedPower_e_mem_integralFormPositive i n
  · simp
  · simpa using add_mem hx hy
  · simpa using mul_mem hx hy

private theorem lusztigBar_mem_integralFormNegative {x : U} (hx : x ∈ integralFormNegative D K) :
    ψ x ∈ integralFormNegative D K := by
  refine integralFormNegative_induction (fun i n => ?_) (fun a => ?_) (fun x y hx hy => ?_)
    (fun x y hx hy => ?_) hx
  · simpa using quantumDividedPower_f_mem_integralFormNegative i n
  · simp
  · simpa using add_mem hx hy
  · simpa using mul_mem hx hy

/-- **Lusztig's bar involution preserves `U_A`.** -/
@[simp]
theorem lusztigBar_mem_integralForm_iff {x : U} : ψ x ∈ integralForm D K ↔ x ∈ integralForm D K :=
  ⟨fun h => by simpa using lusztigBar_mem_integralForm D hσ hσ₂ h,
    lusztigBar_mem_integralForm D hσ hσ₂⟩

/-- **Lusztig's bar involution preserves `U_A^+`.** -/
@[simp]
theorem lusztigBar_mem_integralFormPositive_iff {x : U} :
    ψ x ∈ integralFormPositive D K ↔ x ∈ integralFormPositive D K :=
  ⟨fun h => by simpa using lusztigBar_mem_integralFormPositive D hσ hσ₂ h,
    lusztigBar_mem_integralFormPositive D hσ hσ₂⟩

/-- **Lusztig's bar involution preserves `U_A^-`.** -/
@[simp]
theorem lusztigBar_mem_integralFormNegative_iff {x : U} :
    ψ x ∈ integralFormNegative D K ↔ x ∈ integralFormNegative D K :=
  ⟨fun h => by simpa using lusztigBar_mem_integralFormNegative D hσ hσ₂ h,
    lusztigBar_mem_integralFormNegative D hσ hσ₂⟩

/-- Lusztig's bar involution of `U_A`, the restriction of the one of the quantized enveloping
algebra over `K`. -/
noncomputable def integralFormLusztigBar : integralForm D K ≃+* integralForm D K :=
  { (ψ).toEquiv.subtypeEquiv fun _ => (lusztigBar_mem_integralForm_iff D hσ hσ₂).symm with
    map_mul' := fun _ _ => Subtype.ext (map_mul ψ _ _)
    map_add' := fun _ _ => Subtype.ext (map_add ψ _ _) }

/-- The bar involution of `U_A` is Lusztig's bar involution on underlying elements. -/
@[simp]
theorem coe_integralFormLusztigBar (x : integralForm D K) :
    (integralFormLusztigBar D hσ hσ₂ x : U) = ψ x := (rfl)

/-- The bar involution of `U_A` is semilinear for `v ↦ v⁻¹`. -/
@[simp]
theorem integralFormLusztigBar_smul (a : ℤ[T;T⁻¹]) (x : integralForm D K) :
    integralFormLusztigBar D hσ hσ₂ (a • x) = invert a • integralFormLusztigBar D hσ hσ₂ x :=
  Subtype.ext (by simp [Algebra.smul_def])

/-- Applying the bar involution of `U_A` twice gives the identity. -/
@[simp]
theorem integralFormLusztigBar_integralFormLusztigBar (x : integralForm D K) :
    integralFormLusztigBar D hσ hσ₂ (integralFormLusztigBar D hσ hσ₂ x) = x :=
  Subtype.ext (by simp)

/-- The bar involution of `U_A` is its own inverse. -/
@[simp]
theorem integralFormLusztigBar_symm :
    (integralFormLusztigBar D hσ hσ₂).symm = integralFormLusztigBar D hσ hσ₂ :=
  RingEquiv.ext fun x => (integralFormLusztigBar D hσ hσ₂).symm_apply_eq.2 (by simp)

/-- The bar involution of `U_A` commutes with its Chevalley involution. -/
theorem integralFormLusztigBar_integralFormChevalleyInvolution (x : integralForm D K) :
    integralFormLusztigBar D hσ hσ₂ (integralFormChevalleyInvolution D K x) =
      integralFormChevalleyInvolution D K (integralFormLusztigBar D hσ hσ₂ x) :=
  Subtype.ext (by simp [lusztigBar_chevalleyInvolution])

end QuantizedEnvelopingAlgebra

end TauCeti
