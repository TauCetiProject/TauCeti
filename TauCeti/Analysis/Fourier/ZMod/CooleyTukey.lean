/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.AddMulEquiv

/-!
# The Cooley–Tukey splitting of the discrete Fourier transform

For a composite length `N = N₁ N₂`, write a sample position as `j = j₁ + N₁ j₂` and a frequency
as `k = N₂ k₁ + k₂`, with `j₁, k₁ < N₁` and `j₂, k₂ < N₂`. Both index maps are bijections from
`ZMod N₂ × ZMod N₁` onto `ZMod (N₁ N₂)`, and in these coordinates the kernel of the transform
factors as

`w_N^{jk} = w_{N₁}^{j₁ k₁} · w_N^{j₁ k₂} · w_{N₂}^{j₂ k₂}`,

because the cross term `N j₂ k₁` is a multiple of `N`. The middle factor, the twiddle factor
`w_N^{j₁ k₂}`, couples the two coordinates. Hence a transform of length `N` is computed by `N₁`
transforms of length `N₂`, a pointwise multiplication by the twiddle factors, and `N₂` transforms
of length `N₁`. In matrix form, with pairs of indices ordered (major, minor),

`F(N) = (Id(N₂) ⊗ F(N₁)) · D · (F(N₂) ⊗ Id(N₁))`

after reindexing rows by the output map and columns by the input map, where `D` is the diagonal
matrix of twiddle factors. At `N₂ = 2` this is one radix-2 step: the input is split into its two
halves, and the output is sorted into its even and odd frequencies. Iterating it factors the
Fourier matrix of length `2ᵗ` into sparse butterfly and twiddle matrices.

## Main definitions

* `TauCeti.cooleyTukeyInputIndex N₁ N₂`: the input map `(j₂, j₁) ↦ j₁ + N₁ j₂`.
* `TauCeti.cooleyTukeyOutputIndex N₁ N₂`: the output map `(k₂, k₁) ↦ N₂ k₁ + k₂`.
* `TauCeti.cooleyTukeyTwiddle N₁ N₂`: the twiddle factors `(k₂, j₁) ↦ w_N^{j₁ k₂}`.
* `TauCeti.cooleyTukeyInputEquiv N₁ N₂`, `TauCeti.cooleyTukeyOutputEquiv N₁ N₂`: the index maps
  as equivalences, built from `TauCeti.zmodAddMulEquiv`.

## Main results

* `TauCeti.cooleyTukeyTwiddle_eq_exp`: the twiddle factor is `exp (-2πi j₁ k₂ / N)`.
* `TauCeti.cooleyTukeyInputEquiv_symm_apply`, `TauCeti.cooleyTukeyOutputEquiv_symm_apply`: the
  inverse index maps read off the digits `(j.val / N₁, j.val % N₁)` and `(k.val % N₂, k.val / N₂)`.
* `TauCeti.cooleyTukeyInputIndex_bijective`, `TauCeti.cooleyTukeyOutputIndex_bijective`: the
  index maps are bijections.
* `TauCeti.dftMatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex`: the factorization of an
  entry of the Fourier matrix.
* `TauCeti.dftMatrix_submatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex`: the matrix
  identity `F(N₁ N₂) = (Id(N₂) ⊗ F(N₁)) D (F(N₂) ⊗ Id(N₁))` after reindexing, and
  `TauCeti.reindex_dftMatrix_cooleyTukey`, the same identity with `Matrix.reindex`.
* `TauCeti.dft_cooleyTukeyOutputIndex`: the transform of length `N₁ N₂` as transforms of
  length `N₁` of twiddled transforms of length `N₂`.
* `TauCeti.dftMatrix_submatrix_cooleyTukey`: **the Cooley–Tukey splitting**, the bijectivity
  of both index maps together with the matrix identity.

## References

* J. W. Cooley and J. W. Tukey, *An algorithm for the machine calculation of complex Fourier
  series*, Mathematics of Computation 19 (1965), 297–301.
* G. Plonka, D. Potts, G. Steidl, M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §5.3.2, (5.24)–(5.27) and Algorithm 5.16, pp. 256–259, and (5.30), p. 261.
* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, §2.3.2.
-/

public section

noncomputable section

open Function Matrix
open scoped Kronecker

namespace TauCeti

/-- The Cooley–Tukey input map `(j₂, j₁) ↦ j₁ + N₁ j₂` from `ZMod N₂ × ZMod N₁` to
`ZMod (N₁ * N₂)`, read through the canonical representatives `j₁ < N₁` and `j₂ < N₂`. The
pair is listed as (major, minor): `j₂` selects one of `N₂` blocks of `N₁` consecutive
positions. -/
def cooleyTukeyInputIndex (N₁ N₂ : ℕ) (j : ZMod N₂ × ZMod N₁) : ZMod (N₁ * N₂) :=
  ((j.2.val + N₁ * j.1.val : ℕ) : ZMod (N₁ * N₂))

/-- The Cooley–Tukey output map `(k₂, k₁) ↦ N₂ k₁ + k₂` from `ZMod N₂ × ZMod N₁` to
`ZMod (N₁ * N₂)`, read through the canonical representatives `k₁ < N₁` and `k₂ < N₂`. The
pair is listed as (major, minor): `k₂` is the residue of the frequency modulo `N₂`. -/
def cooleyTukeyOutputIndex (N₁ N₂ : ℕ) (k : ZMod N₂ × ZMod N₁) : ZMod (N₁ * N₂) :=
  ((N₂ * k.2.val + k.1.val : ℕ) : ZMod (N₁ * N₂))

/-- The Cooley–Tukey twiddle factor `w_N^{j₁ k₂} = exp (-2πi j₁ k₂ / N)` at `(k₂, j₁)`, where
`N = N₁ N₂`, `k₂ < N₂` and `j₁ < N₁` (`TauCeti.cooleyTukeyTwiddle_eq_exp`). -/
def cooleyTukeyTwiddle (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (p : ZMod N₂ × ZMod N₁) : ℂ :=
  ZMod.stdAddChar (-((p.2.val * p.1.val : ℕ) : ZMod (N₁ * N₂)))

variable {N₁ N₂ : ℕ}

/-- The input map sends `(j₂, j₁)` to `j₁ + N₁ j₂`. -/
theorem cooleyTukeyInputIndex_apply (j₂ : ZMod N₂) (j₁ : ZMod N₁) :
    cooleyTukeyInputIndex N₁ N₂ (j₂, j₁) = ((j₁.val + N₁ * j₂.val : ℕ) : ZMod (N₁ * N₂)) := by
  rw [cooleyTukeyInputIndex]

/-- The output map sends `(k₂, k₁)` to `N₂ k₁ + k₂`. -/
theorem cooleyTukeyOutputIndex_apply (k₂ : ZMod N₂) (k₁ : ZMod N₁) :
    cooleyTukeyOutputIndex N₁ N₂ (k₂, k₁) = ((N₂ * k₁.val + k₂.val : ℕ) : ZMod (N₁ * N₂)) := by
  rw [cooleyTukeyOutputIndex]

variable [NeZero N₁] [NeZero N₂]

/-- The twiddle factor at `(k₂, j₁)` is the standard character modulo `N₁ N₂` at `-j₁ k₂`. -/
@[simp]
theorem cooleyTukeyTwiddle_apply (k₂ : ZMod N₂) (j₁ : ZMod N₁) :
    cooleyTukeyTwiddle N₁ N₂ (k₂, j₁) =
      ZMod.stdAddChar (-((j₁.val * k₂.val : ℕ) : ZMod (N₁ * N₂))) := by
  rw [cooleyTukeyTwiddle]

/-- The twiddle factor at `(k₂, j₁)` is `exp (-2πi j₁ k₂ / (N₁ N₂))`. -/
theorem cooleyTukeyTwiddle_eq_exp (k₂ : ZMod N₂) (j₁ : ZMod N₁) :
    cooleyTukeyTwiddle N₁ N₂ (k₂, j₁) =
      Complex.exp (-(2 * Real.pi * Complex.I * (j₁.val * k₂.val : ℕ) / (N₁ * N₂ : ℕ))) := by
  rw [cooleyTukeyTwiddle_apply, ← Int.cast_natCast, ← Int.cast_neg, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

variable (N₁ N₂) in
/-- The Cooley–Tukey input map `(j₂, j₁) ↦ j₁ + N₁ j₂` as an equivalence
`ZMod N₂ × ZMod N₁ ≃ ZMod (N₁ * N₂)` (`TauCeti.coe_cooleyTukeyInputEquiv`). -/
def cooleyTukeyInputEquiv : ZMod N₂ × ZMod N₁ ≃ ZMod (N₁ * N₂) :=
  (Equiv.prodComm _ _).trans (zmodAddMulEquiv N₁ N₂)

variable (N₁ N₂) in
/-- The Cooley–Tukey output map `(k₂, k₁) ↦ N₂ k₁ + k₂` as an equivalence
`ZMod N₂ × ZMod N₁ ≃ ZMod (N₁ * N₂)` (`TauCeti.coe_cooleyTukeyOutputEquiv`). -/
def cooleyTukeyOutputEquiv : ZMod N₂ × ZMod N₁ ≃ ZMod (N₁ * N₂) :=
  (zmodAddMulEquiv N₂ N₁).trans (ZMod.ringEquivCongr (mul_comm N₂ N₁)).toEquiv

/-- The equivalence `TauCeti.cooleyTukeyInputEquiv` is the input map. -/
@[simp]
theorem coe_cooleyTukeyInputEquiv :
    ⇑(cooleyTukeyInputEquiv N₁ N₂) = cooleyTukeyInputIndex N₁ N₂ := by
  ext j
  rw [cooleyTukeyInputEquiv, Equiv.trans_apply, Equiv.prodComm_apply, zmodAddMulEquiv_apply,
    Prod.fst_swap, Prod.snd_swap, cooleyTukeyInputIndex]

/-- The equivalence `TauCeti.cooleyTukeyOutputEquiv` is the output map. -/
@[simp]
theorem coe_cooleyTukeyOutputEquiv :
    ⇑(cooleyTukeyOutputEquiv N₁ N₂) = cooleyTukeyOutputIndex N₁ N₂ := by
  ext k
  rw [cooleyTukeyOutputEquiv, Equiv.trans_apply, zmodAddMulEquiv_apply, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, map_natCast, cooleyTukeyOutputIndex, add_comm]

/-- The inverse of the input equivalence undoes the input map. -/
@[simp]
theorem cooleyTukeyInputEquiv_symm_cooleyTukeyInputIndex (j : ZMod N₂ × ZMod N₁) :
    (cooleyTukeyInputEquiv N₁ N₂).symm (cooleyTukeyInputIndex N₁ N₂ j) = j := by
  rw [← coe_cooleyTukeyInputEquiv, Equiv.symm_apply_apply]

/-- The input map undoes the inverse of the input equivalence. -/
@[simp]
theorem cooleyTukeyInputIndex_cooleyTukeyInputEquiv_symm (j : ZMod (N₁ * N₂)) :
    cooleyTukeyInputIndex N₁ N₂ ((cooleyTukeyInputEquiv N₁ N₂).symm j) = j := by
  rw [← coe_cooleyTukeyInputEquiv, Equiv.apply_symm_apply]

/-- The inverse of the output equivalence undoes the output map. -/
@[simp]
theorem cooleyTukeyOutputEquiv_symm_cooleyTukeyOutputIndex (k : ZMod N₂ × ZMod N₁) :
    (cooleyTukeyOutputEquiv N₁ N₂).symm (cooleyTukeyOutputIndex N₁ N₂ k) = k := by
  rw [← coe_cooleyTukeyOutputEquiv, Equiv.symm_apply_apply]

/-- The output map undoes the inverse of the output equivalence. -/
@[simp]
theorem cooleyTukeyOutputIndex_cooleyTukeyOutputEquiv_symm (k : ZMod (N₁ * N₂)) :
    cooleyTukeyOutputIndex N₁ N₂ ((cooleyTukeyOutputEquiv N₁ N₂).symm k) = k := by
  rw [← coe_cooleyTukeyOutputEquiv, Equiv.apply_symm_apply]

/-- The canonical representative of the input index of `(j₂, j₁)` is `j₁.val + N₁ * j₂.val`. -/
@[simp]
theorem val_cooleyTukeyInputIndex (j : ZMod N₂ × ZMod N₁) :
    (cooleyTukeyInputIndex N₁ N₂ j).val = j.2.val + N₁ * j.1.val := by
  rw [← coe_cooleyTukeyInputEquiv, cooleyTukeyInputEquiv, Equiv.trans_apply,
    val_zmodAddMulEquiv, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]

/-- The canonical representative of the output index of `(k₂, k₁)` is `N₂ * k₁.val + k₂.val`. -/
@[simp]
theorem val_cooleyTukeyOutputIndex (k : ZMod N₂ × ZMod N₁) :
    (cooleyTukeyOutputIndex N₁ N₂ k).val = N₂ * k.2.val + k.1.val := by
  rw [← coe_cooleyTukeyOutputEquiv, cooleyTukeyOutputEquiv, Equiv.trans_apply,
    RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ZMod.ringEquivCongr_val, val_zmodAddMulEquiv,
    add_comm]

/-- The inverse of the input map reads off the digits `(j.val / N₁, j.val % N₁)` of the canonical
representative. -/
theorem cooleyTukeyInputEquiv_symm_apply (j : ZMod (N₁ * N₂)) :
    (cooleyTukeyInputEquiv N₁ N₂).symm j =
      (((j.val / N₁ : ℕ) : ZMod N₂), ((j.val % N₁ : ℕ) : ZMod N₁)) := by
  rw [cooleyTukeyInputEquiv, Equiv.symm_trans_apply, zmodAddMulEquiv_symm_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]

/-- The inverse of the output map reads off the digits `(k.val % N₂, k.val / N₂)` of the canonical
representative. -/
theorem cooleyTukeyOutputEquiv_symm_apply (k : ZMod (N₁ * N₂)) :
    (cooleyTukeyOutputEquiv N₁ N₂).symm k =
      (((k.val % N₂ : ℕ) : ZMod N₂), ((k.val / N₂ : ℕ) : ZMod N₁)) := by
  rw [cooleyTukeyOutputEquiv, Equiv.symm_trans_apply, zmodAddMulEquiv_symm_apply,
    RingEquiv.toEquiv_eq_coe, RingEquiv.coe_coe_toEquiv_symm, ZMod.ringEquivCongr_symm,
    ZMod.ringEquivCongr_val]

/-- The input map `(j₂, j₁) ↦ j₁ + N₁ j₂` is a bijection onto `ZMod (N₁ * N₂)`. -/
theorem cooleyTukeyInputIndex_bijective : Bijective (cooleyTukeyInputIndex N₁ N₂) :=
  coe_cooleyTukeyInputEquiv (N₁ := N₁) (N₂ := N₂) ▸ (cooleyTukeyInputEquiv N₁ N₂).bijective

/-- The output map `(k₂, k₁) ↦ N₂ k₁ + k₂` is a bijection onto `ZMod (N₁ * N₂)`. -/
theorem cooleyTukeyOutputIndex_bijective : Bijective (cooleyTukeyOutputIndex N₁ N₂) :=
  coe_cooleyTukeyOutputEquiv (N₁ := N₁) (N₂ := N₂) ▸ (cooleyTukeyOutputEquiv N₁ N₂).bijective

/-- **The Cooley–Tukey factorization of the kernel.** At the output index of `(k₂, k₁)` and
the input index of `(j₂, j₁)`, the entry of the Fourier matrix of length `N₁ N₂` is
`w_{N₁}^{j₁ k₁} · w_N^{j₁ k₂} · w_{N₂}^{j₂ k₂}`: the cross term `N j₂ k₁` drops out. -/
theorem dftMatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex (k₂ j₂ : ZMod N₂)
    (k₁ j₁ : ZMod N₁) :
    dftMatrix (N₁ * N₂) (cooleyTukeyOutputIndex N₁ N₂ (k₂, k₁))
        (cooleyTukeyInputIndex N₁ N₂ (j₂, j₁)) =
      dftMatrix N₁ k₁ j₁ * cooleyTukeyTwiddle N₁ N₂ (k₂, j₁) * dftMatrix N₂ k₂ j₂ := by
  have h₁ : ZMod.stdAddChar (-(j₁ * k₁)) =
      ZMod.stdAddChar (((N₂ * (-(j₁.val * k₁.val : ℕ) : ℤ) : ℤ)) : ZMod (N₁ * N₂)) := by
    rw [ZMod.stdAddChar_intCast_natCast_mul rfl]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have h₂ : ZMod.stdAddChar (-(j₂ * k₂)) =
      ZMod.stdAddChar (((N₁ * (-(j₂.val * k₂.val : ℕ) : ℤ) : ℤ)) : ZMod (N₁ * N₂)) := by
    rw [ZMod.stdAddChar_intCast_natCast_mul (mul_comm N₁ N₂)]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [dftMatrix_apply, dftMatrix_apply, dftMatrix_apply, cooleyTukeyTwiddle_apply, h₁, h₂,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, cooleyTukeyOutputIndex_apply,
    cooleyTukeyInputIndex_apply]
  congr 1
  -- The cross term `N₁ N₂ j₂ k₁` vanishes modulo `N₁ N₂`.
  have hN : ((N₁ * N₂ : ℕ) : ZMod (N₁ * N₂)) = 0 := ZMod.natCast_self _
  push_cast at hN ⊢
  linear_combination (-((j₂.val : ZMod (N₁ * N₂)) * k₁.val)) * hN

/-- **The Cooley–Tukey algorithm.** The transform of length `N₁ N₂` at the output index of
`(k₂, k₁)` is the transform of length `N₁`, at `k₁`, of `j₁ ↦ w_N^{j₁ k₂} b_{j₁}(k₂)`, where
`b_{j₁}` is the transform of length `N₂` of the subsequence `j₂ ↦ a (j₁ + N₁ j₂)`. -/
theorem dft_cooleyTukeyOutputIndex {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a : ZMod (N₁ * N₂) → E) (k₂ : ZMod N₂) (k₁ : ZMod N₁) :
    ZMod.dft a (cooleyTukeyOutputIndex N₁ N₂ (k₂, k₁)) =
      ZMod.dft (fun j₁ ↦ cooleyTukeyTwiddle N₁ N₂ (k₂, j₁) •
        ZMod.dft (fun j₂ ↦ a (cooleyTukeyInputIndex N₁ N₂ (j₂, j₁))) k₂) k₁ := by
  simp only [ZMod.dft_apply, Finset.smul_sum, smul_smul]
  rw [← cooleyTukeyInputIndex_bijective.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have h := dftMatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex k₂ j₂ k₁ j₁
  simp only [dftMatrix_apply] at h
  rw [h, mul_assoc]

/-- **The Cooley–Tukey factorization.** After reindexing the rows by the output map and the
columns by the input map, the Fourier matrix of length `N₁ N₂` is
`(Id(N₂) ⊗ F(N₁)) D (F(N₂) ⊗ Id(N₁))`, with `D` the diagonal matrix of twiddle factors. -/
theorem dftMatrix_submatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex :
    (dftMatrix (N₁ * N₂)).submatrix (cooleyTukeyOutputIndex N₁ N₂)
        (cooleyTukeyInputIndex N₁ N₂) =
      ((1 : Matrix (ZMod N₂) (ZMod N₂) ℂ) ⊗ₖ dftMatrix N₁) *
          diagonal (cooleyTukeyTwiddle N₁ N₂) *
        (dftMatrix N₂ ⊗ₖ (1 : Matrix (ZMod N₁) (ZMod N₁) ℂ)) := by
  ext ⟨k₂, k₁⟩ ⟨j₂, j₁⟩
  rw [submatrix_apply, dftMatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex, Matrix.mul_apply,
    Fintype.sum_eq_single (k₂, j₁)]
  · simp [mul_diagonal, kroneckerMap_apply]
  · rintro ⟨a, b⟩ hab
    simp only [mul_diagonal, kroneckerMap_apply]
    by_cases ha : k₂ = a
    · subst ha
      simp [show b ≠ j₁ from fun hb ↦ hab (by rw [hb])]
    · simp [ha]

/-- **The Cooley–Tukey splitting** of the Fourier matrix of length `N₁ N₂`: the input map
`(j₂, j₁) ↦ j₁ + N₁ j₂` and the output map `(k₂, k₁) ↦ N₂ k₁ + k₂` are bijections, and after
these reindexings `F(N₁ N₂) = (Id(N₂) ⊗ F(N₁)) D (F(N₂) ⊗ Id(N₁))` with the diagonal `D` of
twiddle factors `w_N^{j₁ k₂}` (Plonka et al., (5.27) and (5.30)). -/
theorem dftMatrix_submatrix_cooleyTukey :
    Bijective (cooleyTukeyInputIndex N₁ N₂) ∧ Bijective (cooleyTukeyOutputIndex N₁ N₂) ∧
      (dftMatrix (N₁ * N₂)).submatrix (cooleyTukeyOutputIndex N₁ N₂)
          (cooleyTukeyInputIndex N₁ N₂) =
        ((1 : Matrix (ZMod N₂) (ZMod N₂) ℂ) ⊗ₖ dftMatrix N₁) *
            diagonal (cooleyTukeyTwiddle N₁ N₂) *
          (dftMatrix N₂ ⊗ₖ (1 : Matrix (ZMod N₁) (ZMod N₁) ℂ)) :=
  ⟨cooleyTukeyInputIndex_bijective, cooleyTukeyOutputIndex_bijective,
    dftMatrix_submatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex⟩

/-- **The Cooley–Tukey factorization** with `Matrix.reindex`: reindexing the Fourier matrix of
length `N₁ N₂` along the inverses of the output and input equivalences gives
`(Id(N₂) ⊗ F(N₁)) D (F(N₂) ⊗ Id(N₁))`. -/
theorem reindex_dftMatrix_cooleyTukey :
    reindex (cooleyTukeyOutputEquiv N₁ N₂).symm (cooleyTukeyInputEquiv N₁ N₂).symm
        (dftMatrix (N₁ * N₂)) =
      ((1 : Matrix (ZMod N₂) (ZMod N₂) ℂ) ⊗ₖ dftMatrix N₁) *
          diagonal (cooleyTukeyTwiddle N₁ N₂) *
        (dftMatrix N₂ ⊗ₖ (1 : Matrix (ZMod N₁) (ZMod N₁) ℂ)) := by
  rw [reindex_apply, Equiv.symm_symm, Equiv.symm_symm, coe_cooleyTukeyOutputEquiv,
    coe_cooleyTukeyInputEquiv, dftMatrix_submatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex]

end TauCeti
