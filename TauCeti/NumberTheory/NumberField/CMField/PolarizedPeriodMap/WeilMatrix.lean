/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.NumberTheory.NumberField.AddChar.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# The matrix of a pairing with adelic phases

Let `E` be a CM field with a CM type `Φ`, and write `(E ⊗ ℝ)ⁿ` in the coordinates `Φ → n → ℂ`,
with `Eⁿ` embedded by `TauCeti.CMType.vecEmbedding`. Let `R` be a real bilinear form on
`(E ⊗ ℝ)ⁿ`, `ξ ≠ 0` in `E` and `M` an `n × n` matrix of finite adeles, and suppose that the phases
`e(R(y, z)) = exp(2πi R(y, z))` for `y, z ∈ Eⁿ` are the values `ψ_f(ξ zᴴ M y)` of the standard
character `ψ_f` of the finite adeles (`TauCeti.GlobalNumberFields.finiteAdeleAddChar`). Then `M`
is the image of a matrix `β` over `E`, and `R(y, z) = Tr_{E/ℚ}(ξ zᴴ β y)` on `Eⁿ`. This is how
the frame of a complex torus is read off the Weil pairing of a full level structure: `R` is the
Riemann form pulled back by a period map, and `M` comes from the pairing.

The values of `ψ_f` on `E` are rational phases, so `R` is rational on `Eⁿ`. Trace duality writes
`t ↦ R(e_i, (ξ⁻¹ t)* e_j)` as `t ↦ Tr(β_{ji} t)`, and `M = β` because only `0` pairs trivially
with all of `E` under `ψ_f`. Then `R - Tr(ξ zᴴ β y)` is an integer on `Eⁿ`; scaling `z` by `1 / N`
divides it by `N`, so it is zero.

## Main results

* `TauCeti.exists_map_eq_and_eq_trace_of_fourierChar_eq`: the matrix `β` over `E` with image `M`
  and `R(y, z) = Tr(ξ zᴴ β y)` on `Eⁿ`.
* `TauCeti.eq_of_forall_trace_eq`: for `ξ ≠ 0` the form `(y, z) ↦ Tr(ξ zᴴ β y)` on `Eⁿ`
  determines `β`.

## Provenance

Adapted from `New.Variety.exists_map_eq_and_eq_polarisationForm_of_fourierChar_eq` in
`src/Lib/Shimura/Uniformisation/ModelExists.lean` and `New.Variety.eq_of_polarisationForm_eq` in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {n : Type*} [Fintype n]

/-- A real number that is an integer multiple of every positive integer is zero. -/
private theorem eq_zero_of_forall_eq_natCast_mul {d : ℝ} (h : ∀ N : ℕ, N ≠ 0 → ∃ k : ℤ, d = N * k) :
    d = 0 := by
  obtain ⟨k₁, hk₁⟩ := h 1 one_ne_zero
  obtain ⟨k, hk⟩ := h (k₁.natAbs + 1) (Nat.succ_ne_zero _)
  have hN : ((k₁.natAbs + 1 : ℕ) : ℤ) = (k₁.natAbs : ℤ) + 1 := by push_cast; rfl
  generalize k₁.natAbs + 1 = N at hk hN
  have hz : k₁ = (N : ℤ) * k := by
    have : (k₁ : ℝ) = (N : ℝ) * k := by rw [← hk, hk₁]; simp
    exact_mod_cast this
  have hk0 : k₁ = 0 := by
    rcases eq_or_ne k 0 with h0 | h0
    · simpa [h0] using hz
    · exfalso
      have h1 : 1 ≤ |k| := Int.one_le_abs h0
      have h2 : |k₁| = (N : ℤ) * |k| := by rw [hz, abs_mul, Nat.abs_cast]
      have h3 : |k₁| = (k₁.natAbs : ℤ) := Int.abs_eq_natAbs k₁
      nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ N by positivity)]
  rw [hk₁, hk0]
  simp

/-- If a real bilinear form differs from `Tr(ξ zᴴ β y)` by integers on `Eⁿ`, the two agree there:
scaling `z` by `1 / N` divides the difference by `N`. -/
private theorem eq_trace_of_forall_sub_eq_intCast (R : LinearMap.BilinForm ℝ (Φ → n → ℂ)) (ξ : E)
    (β : Matrix n n E) (h : ∀ y z : n → E, ∃ k : ℤ, R (Φ.vecEmbedding y) (Φ.vecEmbedding z) -
      Algebra.trace ℚ E (ξ * (star z ⬝ᵥ β *ᵥ y)) = k) (y z : n → E) :
    R (Φ.vecEmbedding y) (Φ.vecEmbedding z) = Algebra.trace ℚ E (ξ * (star z ⬝ᵥ β *ᵥ y)) := by
  refine sub_eq_zero.1 (eq_zero_of_forall_eq_natCast_mul fun N hN ↦ ?_)
  obtain ⟨k, hk⟩ := h y ((N : E)⁻¹ • z)
  refine ⟨k, ?_⟩
  have hz : N • Φ.vecEmbedding ((N : E)⁻¹ • z) = Φ.vecEmbedding z := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul E, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN), one_smul]
  have hR : R (Φ.vecEmbedding y) (Φ.vecEmbedding z) =
      N * R (Φ.vecEmbedding y) (Φ.vecEmbedding ((N : E)⁻¹ • z)) := by
    rw [← hz, map_nsmul, nsmul_eq_mul]
  have hs : ξ * (star ((N : E)⁻¹ • z) ⬝ᵥ β *ᵥ y) = ((N : ℚ)⁻¹ : ℚ) • (ξ * (star z ⬝ᵥ β *ᵥ y)) := by
    rw [star_smul, smul_dotProduct, smul_eq_mul, star_inv₀, star_natCast, Rat.smul_def,
      Rat.cast_inv, Rat.cast_natCast]
    ring
  have hT : (Algebra.trace ℚ E (ξ * (star z ⬝ᵥ β *ᵥ y)) : ℝ) =
      N * Algebra.trace ℚ E (ξ * (star ((N : E)⁻¹ • z) ⬝ᵥ β *ᵥ y)) := by
    rw [hs, LinearMap.map_smul, smul_eq_mul, Rat.cast_mul, ← mul_assoc, Rat.cast_inv,
      Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN), one_mul]
  rw [hR, hT, ← mul_sub, hk]

/-- The adelic pairing of the basis vectors `e_i` and `star (ξ⁻¹ t) e_j` is `t M_{ji}`. -/
private theorem algebraMap_mul_dotProduct_single {ξ : E} (hξ : ξ ≠ 0) (M : Matrix n n 𝔸ᶠ[E])
    [DecidableEq n] (i j : n) (t : E) :
    algebraMap E 𝔸ᶠ[E] ξ * ((fun k ↦ algebraMap E 𝔸ᶠ[E]
      (star ((Pi.single j (star (ξ⁻¹ * t)) : n → E) k))) ⬝ᵥ M *ᵥ
        fun k ↦ algebraMap E 𝔸ᶠ[E] ((Pi.single i (1 : E) : n → E) k)) =
      algebraMap E 𝔸ᶠ[E] t * M j i := by
  have hs : (fun k ↦ algebraMap E 𝔸ᶠ[E] (star ((Pi.single j (star (ξ⁻¹ * t)) : n → E) k))) =
      Pi.single j (algebraMap E 𝔸ᶠ[E] (ξ⁻¹ * t)) := by
    ext k
    rcases eq_or_ne k j with rfl | hk <;> simp [*]
  have hy : (fun k ↦ algebraMap E 𝔸ᶠ[E] ((Pi.single i (1 : E) : n → E) k)) = Pi.single i 1 := by
    ext k
    rcases eq_or_ne k i with rfl | hk <;> simp [*]
  rw [hs, hy, single_dotProduct, mulVec_single_one, ← mul_assoc, ← map_mul,
    mul_inv_cancel_left₀ hξ]
  rfl

/-- **The Weil pairing determines the matrix.** Let `R` be a real bilinear form on `(E ⊗ ℝ)ⁿ`
(coordinates `Φ → n → ℂ`), `ξ ≠ 0` in `E`, and `M` an `n × n` matrix of finite adeles such that
`e(R(y, z)) = ψ_f (ξ zᴴ M y)` for all `y, z ∈ Eⁿ`. Then `M` is the image of a matrix `β` over `E`,
and `R(y, z) = Tr_{E/ℚ} (ξ zᴴ β y)` on `Eⁿ`. -/
theorem exists_map_eq_and_eq_trace_of_fourierChar_eq (R : LinearMap.BilinForm ℝ (Φ → n → ℂ))
    {ξ : E} (hξ : ξ ≠ 0) (M : Matrix n n 𝔸ᶠ[E])
    (h : ∀ y z : n → E, Real.fourierChar (R (Φ.vecEmbedding y) (Φ.vecEmbedding z)) =
      finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] ξ *
        ((fun i ↦ algebraMap E 𝔸ᶠ[E] (star (z i))) ⬝ᵥ M *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (y j)))) :
    ∃ β : Matrix n n E, β.map (algebraMap E 𝔸ᶠ[E]) = M ∧ ∀ y z : n → E,
      R (Φ.vecEmbedding y) (Φ.vecEmbedding z) = Algebra.trace ℚ E (ξ * (star z ⬝ᵥ β *ᵥ y)) := by
  classical
  -- `R` is rational on `Eⁿ`, since the values of `ψ_f` are rational phases
  have h_rat (y z : n → E) : ∃ q : ℚ, (q : ℝ) = R (Φ.vecEmbedding y) (Φ.vecEmbedding z) := by
    obtain ⟨q, hq⟩ := exists_finiteAdeleAddChar_eq_fourierChar (algebraMap E 𝔸ᶠ[E] ξ *
      ((fun i ↦ algebraMap E 𝔸ᶠ[E] (star (z i))) ⬝ᵥ M *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (y j)))
    rw [← h] at hq
    obtain ⟨k, hk⟩ := Real.fourierChar_eq_one_iff.1
      (show Real.fourierChar (R (Φ.vecEmbedding y) (Φ.vecEmbedding z) - q) = 1 by
        rw [AddChar.map_sub_eq_div, hq, div_self'])
    exact ⟨q + k, by push_cast; linarith⟩
  choose r hr using h_rat
  -- trace duality: `t ↦ R(e_i, star(ξ⁻¹ t) e_j)` is `t ↦ Tr (c t)`
  have h_dual (i j : n) : ∃ c : E, ∀ t : E,
      Algebra.trace ℚ E (c * t) = r (Pi.single i 1) (Pi.single j (star (ξ⁻¹ * t))) := by
    let f : E →+ ℚ := AddMonoidHom.mk' (fun t ↦ r (Pi.single i 1) (Pi.single j (star (ξ⁻¹ * t))))
      (fun a b ↦ Rat.cast_injective (α := ℝ) (by
        simp only [Rat.cast_add, hr, mul_add, star_add, Pi.single_add, map_add]))
    obtain ⟨c, hc⟩ := (LinearMap.BilinForm.toDual _
      (traceForm_nondegenerate (K := ℚ) (L := E))).surjective f.toRatLinearMap
    exact ⟨c, fun t ↦ by
      simpa [LinearMap.BilinForm.toDual_def, f] using LinearMap.congr_fun hc t⟩
  choose c h_tr using h_dual
  let β : Matrix n n E := Matrix.of fun j i ↦ c i j
  have hβ : β.map (algebraMap E 𝔸ᶠ[E]) = M := by
    refine Matrix.ext fun j i ↦ ?_
    rw [Matrix.map_apply, ← sub_eq_zero]
    refine eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one (K := E) fun t ↦ ?_
    have h1 := h (Pi.single i 1) (Pi.single j (star (ξ⁻¹ * t)))
    rw [← hr, ← h_tr, mul_comm, ← numberFieldTraceChar_apply, ← finiteAdeleAddChar_algebraMap]
      at h1
    rw [algebraMap_mul_dotProduct_single hξ] at h1
    simp only [of_apply, β]
    rw [mul_sub, AddChar.map_sub_eq_div, ← map_mul]
    exact div_eq_one.2 h1
  refine ⟨β, hβ, fun y z ↦ ?_⟩
  -- `R - Tr(ξ zᴴ β y)` is an integer on `Eⁿ`, and it is divisible by every `N ≥ 1`
  have h_int (y z : n → E) : ∃ k : ℤ, R (Φ.vecEmbedding y) (Φ.vecEmbedding z) -
      Algebra.trace ℚ E (ξ * (star z ⬝ᵥ β *ᵥ y)) = k := by
    refine Real.fourierChar_eq_one_iff.1 ?_
    have hmap : algebraMap E 𝔸ᶠ[E] ξ * ((fun i ↦ algebraMap E 𝔸ᶠ[E] (star (z i))) ⬝ᵥ
        M *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (y j)) =
        algebraMap E 𝔸ᶠ[E] (ξ * (star z ⬝ᵥ β *ᵥ y)) := by
      rw [← hβ]
      simp only [map_mul, dotProduct, mulVec, Matrix.map_apply, map_sum, Pi.star_apply]
    rw [AddChar.map_sub_eq_div, h, hmap, finiteAdeleAddChar_algebraMap,
      numberFieldTraceChar_apply, div_self']
  exact eq_trace_of_forall_sub_eq_intCast R ξ β h_int y z

/-- **The trace form determines the matrix.** For `ξ ≠ 0`, matrices `β`, `β'` over `E` with
`Tr(ξ zᴴ β y) = Tr(ξ zᴴ β' y)` for all `y, z ∈ Eⁿ` are equal (source
`New.Variety.eq_of_polarisationForm_eq`, `Lib/Shimura/IntegralModel/UniversalFamily`). -/
theorem eq_of_forall_trace_eq {ξ : E} (hξ : ξ ≠ 0) {β β' : Matrix n n E}
    (h : ∀ y z : n → E, Algebra.trace ℚ E (ξ * (star z ⬝ᵥ β *ᵥ y)) =
      Algebra.trace ℚ E (ξ * (star z ⬝ᵥ β' *ᵥ y))) : β = β' := by
  classical
  ext i j
  refine sub_eq_zero.1 ((traceForm_nondegenerate (K := ℚ) (L := E)).1 _ fun c ↦ ?_)
  have key (γ : Matrix n n E) : ξ * (star (Pi.single i (star ξ⁻¹) : n → E) ⬝ᵥ
      γ *ᵥ (Pi.single j c : n → E)) = γ i j * c := by
    rw [mulVec_single, ← Pi.single_star, star_star, single_dotProduct, Pi.smul_apply,
      op_smul_eq_mul, col_apply, ← mul_assoc, mul_inv_cancel₀ hξ, one_mul]
  rw [Algebra.traceForm_apply, sub_mul, map_sub, sub_eq_zero, ← key, ← key]
  exact h _ _

end TauCeti
