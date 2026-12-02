/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# CM points and conductor lattices of imaginary quadratic orders

For a negative discriminant `D`, the point `cmPoint D` is `i√(-D)/2` when `D ≡ 0 mod 4`
and `(3 + i√(-D))/2` otherwise. For an order discriminant, its integral span with `1` is
the canonical embedded quadratic order. Multiplying the point by a conductor `f` gives the
order of discriminant `f²D`. These identifications also identify the multiplier rings of
the lattices and the complex images of the orders `ℤ + f 𝓞 K`.
-/

public noncomputable section

open Complex
open scoped UpperHalfPlane

namespace TauCeti.QuadraticOrder

/-- The CM point with real part `0` for `D ≡ 0 mod 4`, and `3/2` otherwise, and
imaginary part `√(-D)/2`. For an order discriminant, `1` and this point span its complex order. -/
def cmPoint (D : ℤ) (hD : D < 0) : UpperHalfPlane :=
  ⟨(if D % 4 = 0 then 0 else 3) / 2 + (Real.sqrt (-(D : ℝ)) : ℂ) * I / 2, by
    have hs : 0 < Real.sqrt (-(D : ℝ)) := Real.sqrt_pos.mpr (by exact_mod_cast neg_pos.mpr hD)
    split_ifs <;> simpa using half_pos hs⟩

/-- The complex coordinate of the CM point. -/
@[simp] theorem coe_cmPoint (D : ℤ) (hD : D < 0) :
    (cmPoint D hD : ℂ) =
      (if D % 4 = 0 then 0 else 3) / 2 + (Real.sqrt (-(D : ℝ)) : ℂ) * I / 2 := (rfl)

/-- The height of the CM point is `√(-D)/2`. -/
@[simp] theorem im_cmPoint (D : ℤ) (hD : D < 0) :
    (cmPoint D hD).im = Real.sqrt (-(D : ℝ)) / 2 := by
  simp only [cmPoint, UpperHalfPlane.im]
  split_ifs <;> simp

/-- The horizontal coordinate distinguishes the even and odd discriminant conventions. -/
@[simp] theorem re_cmPoint (D : ℤ) (hD : D < 0) :
    (cmPoint D hD).re = if D % 4 = 0 then 0 else 3 / 2 := by
  simp only [cmPoint, UpperHalfPlane.re]
  split_ifs <;> simp

/-- The CM point satisfies the integral quadratic equation with linear coefficient `0` or `-3`.
Its constant coefficient is `-D/4` or `(9-D)/4`, respectively. -/
theorem cmPoint_sq_add (D : ℤ) (hD : D < 0) (hmod : D % 4 = 0 ∨ D % 4 = 1) :
    (cmPoint D hD : ℂ) ^ 2 + (if D % 4 = 0 then 0 else -3) * (cmPoint D hD : ℂ) +
      ((if D % 4 = 0 then -D / 4 else (9 - D) / 4 : ℤ) : ℂ) = 0 := by
  have hs : (Real.sqrt (-(D : ℝ)) : ℂ) ^ 2 = -(D : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by exact_mod_cast neg_nonneg.mpr hD.le)
  have hi : ((Real.sqrt (-(D : ℝ)) : ℂ) * I) ^ 2 = (D : ℂ) := by
    rw [mul_pow, I_sq, hs]
    ring
  simp only [coe_cmPoint]
  split_ifs with h
  · have he : 4 * (-D / 4) = -D := by omega
    have heC : 4 * ((-D / 4 : ℤ) : ℂ) = -(D : ℂ) := by exact_mod_cast he
    linear_combination hi / 4 + heC / 4
  · have he : 4 * ((9 - D) / 4) = 9 - D := by omega
    have heC : 4 * (((9 - D) / 4 : ℤ) : ℂ) = 9 - (D : ℂ) := by exact_mod_cast he
    linear_combination hi / 4 + heC / 4

/-- The canonical order generator and the CM point differ by an explicit rational integer. -/
theorem complexGenerator_eq_cmPoint_add_intCast (D : ℤ) (hD : D < 0)
    (hmod : D % 4 = 0 ∨ D % 4 = 1) :
    complexGenerator D = (cmPoint D hD : ℂ) +
      ((if D % 4 = 0 then D / 2 else (D - 3) / 2 : ℤ) : ℂ) := by
  rw [complexGenerator_def, coe_cmPoint]
  split_ifs with h
  · have he : D = 2 * (D / 2) := by omega
    have heC : (D : ℂ) = 2 * ((D / 2 : ℤ) : ℂ) := by exact_mod_cast he
    linear_combination heC / 2
  · have he : D = 2 * ((D - 3) / 2) + 3 := by omega
    have heC : (D : ℂ) = 2 * (((D - 3) / 2 : ℤ) : ℂ) + 3 := by exact_mod_cast he
    linear_combination heC / 2

/-- The conductor lattice `ℤ + ℤ fτ_D` is the canonical complex order of discriminant `f²D`.
This also holds for `f = 0`, when both sides are the rational integers. -/
theorem span_one_mul_cmPoint_eq (D : ℤ) (hD : D < 0)
    (hmod : D % 4 = 0 ∨ D % 4 = 1) (f : ℕ) :
    Submodule.span ℤ ({1, (f : ℂ) * (cmPoint D hD : ℂ)} : Set ℂ) =
      (complexOrder ((f : ℤ) ^ 2 * D)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD.le)
        (Int.sq_mul_emod_four_eq_zero_or_one hmod f)).toSubmodule := by
  ext z
  rw [Submodule.mem_span_pair, Subalgebra.mem_toSubmodule,
    mem_complexOrder_sq_mul_iff hD.le hmod f, complexGenerator_eq_cmPoint_add_intCast D hD hmod]
  simp only [zsmul_eq_mul, mul_one]
  set k : ℤ := if D % 4 = 0 then D / 2 else (D - 3) / 2
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m - n * f * k, n, ?_⟩
    rw [← h]
    push_cast
    ring
  · rintro ⟨m, n, h⟩
    refine ⟨m + n * f * k, n, ?_⟩
    rw [h]
    push_cast
    ring

/-- The period lattice of the CM point is the underlying integral lattice of the complex order. -/
theorem lattice_periodPair_cmPoint (D : ℤ) (hD : D < 0)
    (hmod : D % 4 = 0 ∨ D % 4 = 1) :
    (cmPoint D hD).periodPair.lattice = (complexOrder D hD.le hmod).toSubmodule := by
  simpa [PeriodPair.lattice, Set.pair_comm] using span_one_mul_cmPoint_eq D hD hmod 1

/-- The multiplier ring of the conductor lattice `ℤ + ℤ fτ_D` is the order of discriminant
`f²D`, including the rational-integer lattice at conductor zero. -/
theorem leftOrder_span_one_mul_cmPoint (D : ℤ) (hD : D < 0)
    (hmod : D % 4 = 0 ∨ D % 4 = 1) (f : ℕ) :
    (Submodule.span ℤ ({1, (f : ℂ) * (cmPoint D hD : ℂ)} : Set ℂ)).leftOrder =
      complexOrder ((f : ℤ) ^ 2 * D)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD.le)
        (Int.sq_mul_emod_four_eq_zero_or_one hmod f) := by
  rw [span_one_mul_cmPoint_eq D hD hmod f, Subalgebra.leftOrder_toSubmodule]

/-- Under every complex embedding of an imaginary quadratic field, the order `ℤ + f 𝓞 K`
has lattice `ℤ + ℤ fτ_D`, where `D` is the field discriminant and `f > 0`. -/
theorem map_intAddMulOrder_toSubmodule_eq_span_one_mul_cmPoint
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hD : NumberField.discr K < 0) (f : ℕ) [NeZero f] (φ : K →+* ℂ) :
    (((GlobalNumberFields.intAddMulOrder K f).toSubalgebra).map φ.toIntAlgHom).toSubmodule =
      Submodule.span ℤ
        ({1, (f : ℂ) * (cmPoint (NumberField.discr K) hD : ℂ)} : Set ℂ) := by
  rw [map_toSubalgebra_intAddMulOrder_eq_complexOrder hK hD.le f φ,
    span_one_mul_cmPoint_eq (NumberField.discr K) hD
      (TauCeti.NumberField.discr_emod_four_eq_zero_or_one K) f]

/-- An element of the quadratic field preserves the conductor lattice under multiplication
exactly when it belongs to `ℤ + f 𝓞 K`. The complex embedding may have either orientation. -/
theorem mul_mem_span_one_mul_cmPoint_iff
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hD : NumberField.discr K < 0) (f : ℕ) [NeZero f] (φ : K →+* ℂ) (α : K) :
    (∀ z ∈ Submodule.span ℤ
        ({1, (f : ℂ) * (cmPoint (NumberField.discr K) hD : ℂ)} : Set ℂ),
      φ α * z ∈ Submodule.span ℤ
        ({1, (f : ℂ) * (cmPoint (NumberField.discr K) hD : ℂ)} : Set ℂ)) ↔
      α ∈ (GlobalNumberFields.intAddMulOrder K f).toSubalgebra := by
  rw [← Submodule.mem_leftOrder_iff,
    leftOrder_span_one_mul_cmPoint (NumberField.discr K) hD
      (TauCeti.NumberField.discr_emod_four_eq_zero_or_one K) f,
    ← map_toSubalgebra_intAddMulOrder_eq_complexOrder hK hD.le f φ, Subalgebra.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ ↦ φ.injective h ▸ hx, fun h ↦ ⟨α, h, rfl⟩⟩

end TauCeti.QuadraticOrder
