/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Parity
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# The Riemann theta function under `GL_g(ℤ)` and integral translations of `Ω`

This file proves the laws of the Riemann theta function with characteristics under the two
families of generators of `Sp_{2g}(ℤ)` with lower left block zero.

* For `M = [[A, 0], [0, ᵗA⁻¹]]` with `A ∈ GL_g(ℤ)`:
  `θ[ᵗA⁻¹a, Ab](Az|AΩᵗA) = θ[a, b](z|Ω)`.
* For `M = [[I, B], [0, I]]` with `B` symmetric integral:
  `θ[a, −Ba + b + ½ diag B](z|Ω + B) = exp(πi(a·diag B − a·Ba)) θ[a, b](z|Ω)`, and the factor is an
  eighth root of unity when `2a` is integral.

In both cases the characteristic on the left is
`M♯(a, b) = (Da − Cb + ½ diag(C ᵗD), −Ba + Ab + ½ diag(A ᵗB))` for `M = [[A, B], [C, D]]`.
The laws hold for all real `a`, `b` and all complex matrices `Ω`: each is an identity between the
terms of the two series, for the first after the reindexing `n ↦ ᵗA n` of `ℤ^g`.

## Main results

* `TauCeti.riemannThetaChar_mulVec_mul_mul_transpose`,
  `TauCeti.riemannTheta_mulVec_mul_mul_transpose`: the laws for `A ∈ GL_g(ℤ)`.
* `TauCeti.riemannThetaChar_add_map_intCast`: the law for `Ω ↦ Ω + B`.
* `TauCeti.cexp_pi_mul_I_mul_sub_pow_eight`: its factor is an eighth root of unity for
  half-integer `a`.
* `TauCeti.riemannTheta_add_map_intCast`: `θ(z|Ω + B) = θ(z + ½ diag B|Ω)`.
* `TauCeti.riemannTheta_add_map_intCast_of_even`: `θ(z|Ω + B) = θ(z|Ω)` if `diag B` is even.

The laws for `θ(z|Ω)` follow `DLMF/RiemannTheta/Modular.lean` of B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), see DLMF 21.5.5–21.5.7.

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. II, §5, pp. 189–190.
-/

public section

open Complex Matrix
open scoped Real MatrixGroups

namespace TauCeti

variable {ι : Type*} [Fintype ι]

section GeneralLinear

variable [DecidableEq ι]

/-- **The Riemann theta function under `GL_g(ℤ)`.** For `A ∈ GL_g(ℤ)`, real characteristics `a`, `b`
and any complex matrix `Ω`, `θ[ᵗA⁻¹a, Ab](Az|AΩᵗA) = θ[a, b](z|Ω)`. -/
theorem riemannThetaChar_mulVec_mul_mul_transpose (A : GL ι ℤ) (a b : ι → ℝ) (z : ι → ℂ)
    (Ω : Matrix ι ι ℂ) :
    riemannThetaChar ((A⁻¹.val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ a) (A.val.map (Int.cast : ℤ → ℝ) *ᵥ b)
        (A.val.map (Int.cast : ℤ → ℂ) *ᵥ z)
        (A.val.map (Int.cast : ℤ → ℂ) * Ω * (A.val.map (Int.cast : ℤ → ℂ))ᵀ) =
      riemannThetaChar a b z Ω := by
  set A' : Matrix ι ι ℂ := A.val.map (Int.cast : ℤ → ℂ)
  let e : (ι → ℤ) ≃ (ι → ℤ) :=
    { toFun := fun n ↦ A.valᵀ *ᵥ n
      invFun := fun n ↦ A⁻¹.valᵀ *ᵥ n
      left_inv := fun n ↦ by simp [mulVec_mulVec, ← transpose_mul]
      right_inv := fun n ↦ by simp [mulVec_mulVec, ← transpose_mul] }
  rw [riemannThetaChar_def, riemannThetaChar_def,
    ← e.tsum_eq (riemannThetaCharTerm a b z Ω)]
  refine tsum_congr fun n ↦ ?_
  set v : ι → ℂ := fun i ↦ (n i : ℂ) + ((A⁻¹.val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ a) i
  -- the reindexed summation variable is `ᵗA v`
  have hv : (fun i ↦ ((e n i : ℤ) : ℂ) + a i) = A'ᵀ *ᵥ v := by
    have h1 : (A.val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (A⁻¹.val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ a = a := by
      have h : A⁻¹.val.map (Int.cast : ℤ → ℝ) * A.val.map (Int.cast : ℤ → ℝ) = 1 := by
        have h := congrArg (Int.castRingHom ℝ).mapMatrix A.inv_mul
        rwa [map_mul, map_one] at h
      rw [mulVec_mulVec, ← transpose_mul, h, transpose_one, one_mulVec]
    have h2 : (fun i ↦ (a i : ℂ)) =
        A'ᵀ *ᵥ fun i ↦ (((A⁻¹.val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ a) i : ℂ) := by
      funext i
      rw [← congrFun h1 i]
      simp [A', mulVec, dotProduct]
    have h3 : (fun i ↦ ((e n i : ℤ) : ℂ)) = A'ᵀ *ᵥ fun i ↦ (n i : ℂ) := by
      funext i
      simp [e, A', mulVec, dotProduct]
    have h4 : v = (fun i ↦ (n i : ℂ)) +
        fun i ↦ (((A⁻¹.val.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ a) i : ℂ) := by
      funext i
      simp [v]
    rw [h4, mulVec_add, ← h2, ← h3]
    funext i
    simp
  have hz : (fun i ↦ (A' *ᵥ z) i + ((A.val.map (Int.cast : ℤ → ℝ) *ᵥ b) i : ℂ)) =
      A' *ᵥ fun i ↦ z i + b i := by
    funext i
    simp [A', mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  rw [riemannThetaCharTerm_def, riemannThetaCharTerm_def, hv, hz]
  congr 3
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  · rw [dotProduct_mulVec, ← mulVec_transpose]

/-- For `A ∈ GL_g(ℤ)` and any complex matrix `Ω`, `θ(Az|AΩᵗA) = θ(z|Ω)`. -/
theorem riemannTheta_mulVec_mul_mul_transpose (A : GL ι ℤ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannTheta (A.val.map (Int.cast : ℤ → ℂ) *ᵥ z)
        (A.val.map (Int.cast : ℤ → ℂ) * Ω * (A.val.map (Int.cast : ℤ → ℂ))ᵀ) =
      riemannTheta z Ω := by
  simpa [riemannTheta_def] using riemannThetaChar_mulVec_mul_mul_transpose A 0 0 z Ω

end GeneralLinear

section Translation

variable {B : Matrix ι ι ℤ}

/-- **The Riemann theta function under `Ω ↦ Ω + B`.** For a symmetric integral matrix `B`, real
characteristics `a`, `b` and any complex matrix `Ω`,
`θ[a, −Ba + b + ½ diag B](z|Ω + B) = exp(πi(a·diag B − a·Ba)) θ[a, b](z|Ω)`. -/
theorem riemannThetaChar_add_map_intCast (hB : B.IsSymm) (a b : ι → ℝ) (z : ι → ℂ)
    (Ω : Matrix ι ι ℂ) :
    riemannThetaChar a (-(B.map (Int.cast : ℤ → ℝ) *ᵥ a) + b + fun i ↦ (B i i : ℝ) / 2) z
        (Ω + B.map (Int.cast : ℤ → ℂ)) =
      cexp (π * I * ((a ⬝ᵥ (fun i ↦ (B i i : ℝ)) - a ⬝ᵥ (B.map (Int.cast : ℤ → ℝ) *ᵥ a) : ℝ) : ℂ)) *
        riemannThetaChar a b z Ω := by
  rw [riemannThetaChar_def, riemannThetaChar_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  set B' : Matrix ι ι ℂ := B.map (Int.cast : ℤ → ℂ)
  set α : ι → ℂ := fun i ↦ (a i : ℂ)
  set δ : ι → ℂ := fun i ↦ (B i i : ℂ)
  have hB' : B'.IsSymm := hB.map _
  have hx : (fun i ↦ (n i : ℂ) + a i) = intVec n + α := by
    funext i
    simp [α]
  have hchar : (fun i ↦ z i + ((-(B.map (Int.cast : ℤ → ℝ) *ᵥ a) + b +
      fun i ↦ (B i i : ℝ) / 2) i : ℝ)) = (fun i ↦ z i + b i) - B' *ᵥ α + (1 / 2 : ℂ) • δ := by
    funext i
    simp [B', α, δ, mulVec, dotProduct]
    ring
  have hfac : ((a ⬝ᵥ (fun i ↦ (B i i : ℝ)) - a ⬝ᵥ (B.map (Int.cast : ℤ → ℝ) *ᵥ a) : ℝ) : ℂ) =
      α ⬝ᵥ δ - α ⬝ᵥ (B' *ᵥ α) := by
    simp [B', α, δ, mulVec, dotProduct]
  -- `n·Bn + n·diag B` is an even integer
  obtain ⟨k, hk⟩ : Even (n ⬝ᵥ (B *ᵥ n) + ∑ i, n i * B i i) :=
    Int.even_add.2 (hB.even_sum_mul_diag_iff_even_dotProduct_mulVec n).symm
  have hk' : intVec n ⬝ᵥ (B' *ᵥ intVec n) + intVec n ⬝ᵥ δ = 2 * k := by
    have h := congrArg (Int.cast : ℤ → ℂ) hk
    rw [← two_mul] at h
    simpa [B', δ, mulVec, dotProduct] using h
  have hsymm : α ⬝ᵥ (B' *ᵥ intVec n) = intVec n ⬝ᵥ (B' *ᵥ α) := hB'.dotProduct_mulVec_comm
  rw [riemannThetaCharTerm_def, riemannThetaCharTerm_def, hx, hchar, hfac, ← exp_add,
    exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  simp only [add_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, add_dotProduct,
    dotProduct_smul, smul_eq_mul, hsymm]
  linear_combination (π * I) * hk'

/-- For half-integer `a = k/2`, the factor `exp(πi(a·diag B − a·Ba))` of
`θ[a, −Ba + b + ½ diag B](z|Ω + B)` is an eighth root of unity. -/
theorem cexp_pi_mul_I_mul_sub_pow_eight (B : Matrix ι ι ℤ) (k : ι → ℤ) :
    cexp (π * I * (((fun i ↦ (k i : ℝ) / 2) ⬝ᵥ (fun i ↦ (B i i : ℝ)) -
      (fun i ↦ (k i : ℝ) / 2) ⬝ᵥ
        (B.map (Int.cast : ℤ → ℝ) *ᵥ fun i ↦ (k i : ℝ) / 2) : ℝ) : ℂ)) ^ 8 = 1 := by
  rw [← exp_natCast_mul, exp_eq_one_iff]
  refine ⟨2 * ∑ i, k i * B i i - k ⬝ᵥ (B *ᵥ k), ?_⟩
  have h1 : (fun i ↦ (k i : ℝ) / 2) = (1 / 2 : ℝ) • fun i ↦ (k i : ℝ) := by
    funext i
    simp [div_eq_inv_mul]
  rw [h1, mulVec_smul]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  simp [mulVec, dotProduct]
  ring

/-- For a symmetric integral matrix `B` and any complex matrix `Ω`,
`θ(z|Ω + B) = θ(z + ½ diag B|Ω)`. -/
theorem riemannTheta_add_map_intCast (hB : B.IsSymm) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannTheta z (Ω + B.map (Int.cast : ℤ → ℂ)) =
      riemannTheta (z + fun i ↦ (B i i : ℂ) / 2) Ω := by
  -- the characteristics `−½ diag B` and `½ diag B` differ by an integer vector
  have h1 := riemannThetaChar_add_map_intCast hB 0 (-fun i ↦ (B i i : ℝ) / 2) z Ω
  have h2 := riemannThetaChar_add_int 0 (-fun i ↦ (B i i : ℝ) / 2) 0 (fun i ↦ B i i) z Ω
  have h3 : (fun i ↦ (-fun i ↦ (B i i : ℝ) / 2) i + (B i i : ℝ)) = fun i ↦ (B i i : ℝ) / 2 := by
    funext i
    simp only [Pi.neg_apply]
    ring
  rw [h3] at h2
  have h4 : riemannThetaChar 0 (fun i ↦ (B i i : ℝ) / 2) z Ω =
      riemannTheta (z + fun i ↦ (B i i : ℂ) / 2) Ω := by
    simp [riemannTheta_def, riemannThetaChar_def, riemannThetaCharTerm_def]
  have h5 : riemannThetaChar 0 (-fun i ↦ (B i i : ℝ) / 2) z Ω =
      riemannThetaChar 0 (fun i ↦ (B i i : ℝ) / 2) z Ω := by
    simpa [← Pi.zero_def, dotProduct] using h2.symm
  rw [← h4, ← h5]
  simpa [riemannTheta_def] using h1

/-- For a symmetric integral matrix `B` with even diagonal and any complex matrix `Ω`,
`θ(z|Ω + B) = θ(z|Ω)`. -/
theorem riemannTheta_add_map_intCast_of_even (hB : B.IsSymm) (hdiag : ∀ i, Even (B i i))
    (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannTheta z (Ω + B.map (Int.cast : ℤ → ℂ)) = riemannTheta z Ω := by
  choose m hm using hdiag
  have h : (fun i ↦ (B i i : ℂ) / 2) = intVec m := by
    funext i
    rw [hm i, intVec_apply]
    push_cast
    ring
  rw [riemannTheta_add_map_intCast hB, h]
  simpa using riemannTheta_add_lattice z (Ω := Ω) m 0 (by simp)

end Translation

end TauCeti
