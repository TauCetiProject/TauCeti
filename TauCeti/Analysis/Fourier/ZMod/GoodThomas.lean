/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The prime-factor (Good–Thomas) splitting of the discrete Fourier transform

For a length `N = N₁ N₂` with coprime nonzero factors, write a sample position as
`j = N₂ j₁ + N₁ j₂` modulo `N`, with `j₁` modulo `N₁` and `j₂` modulo `N₂`, and read a
frequency `k` modulo `N` through its residues `(k₁, k₂)` modulo `N₁` and `N₂`, that is through
`ZMod.chineseRemainder`. The input map is a bijection from `ZMod N₁ × ZMod N₂` onto
`ZMod (N₁ N₂)`, and in these coordinates the kernel of the transform factors as

`w_N^{jk} = w_{N₁}^{j₁ k₁} · w_{N₂}^{j₂ k₂}`,

because `w_N^{N₂ j₁ k} = w_{N₁}^{j₁ k}` depends on `k` only modulo `N₁`, and likewise for the
other factor. In contrast with the Cooley–Tukey splitting there is no twiddle factor coupling
the two coordinates: a transform of length `N` is a two-dimensional transform of size
`N₁ × N₂`. In matrix form, `F(N) = F(N₁) ⊗ F(N₂)` after reindexing the rows by the inverse of
`ZMod.chineseRemainder` and the columns by the input map.

## Main definitions

* `TauCeti.goodThomasInputIndex N₁ N₂`: the input map `(j₁, j₂) ↦ N₂ j₁ + N₁ j₂`.
* `TauCeti.goodThomasInputEquiv h`: the input map as an equivalence, for coprime nonzero
  `N₁`, `N₂`.

## Main results

* `TauCeti.chineseRemainder_goodThomasInputIndex`: the residues of the input index of
  `(j₁, j₂)` are `(N₂ j₁, N₁ j₂)`.
* `TauCeti.goodThomasInputEquiv_symm_apply`: the inverse of the input map sends `j` to
  `(N₂⁻¹ j, N₁⁻¹ j)`, the inverses taken modulo `N₁` and `N₂`.
* `TauCeti.goodThomasInputIndex_bijective`: the input map is a bijection.
* `TauCeti.dftMatrix_chineseRemainder_symm_goodThomasInputIndex`: the factorization of an entry
  of the Fourier matrix.
* `TauCeti.dft_chineseRemainder_symm_goodThomasInputIndex`: the transform of length `N₁ N₂` as a
  transform of length `N₁` of transforms of length `N₂`.
* `TauCeti.dftMatrix_submatrix_chineseRemainder_symm_goodThomasInputIndex`: the matrix identity
  `F(N₁ N₂) = F(N₁) ⊗ F(N₂)` after reindexing, and `TauCeti.reindex_dftMatrix_goodThomas`, the
  same identity with `Matrix.reindex`.
* `TauCeti.dftMatrix_submatrix_goodThomas`: **the Good–Thomas splitting**, the bijectivity of
  the input map together with the matrix identity.

## References

* I. J. Good, *The interaction algorithm and practical Fourier analysis*, J. Roy. Statist. Soc.
  Ser. B 20 (1958), 361–372.
* L. H. Thomas, *Using a computer to solve problems in physics*, in: Applications of Digital
  Computers, Ginn, 1963.
* G. Plonka, D. Potts, G. Steidl, M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  Theorem 5.13, p. 254 (the Chinese remainder theorem), and §5.3.2, p. 262.
-/

public section

noncomputable section

open Function Matrix
open scoped Kronecker

namespace TauCeti

/-- The Good–Thomas input map `(j₁, j₂) ↦ N₂ j₁ + N₁ j₂` from `ZMod N₁ × ZMod N₂` to
`ZMod (N₁ * N₂)`, read through the canonical representatives of `j₁` and `j₂`. -/
def goodThomasInputIndex (N₁ N₂ : ℕ) (j : ZMod N₁ × ZMod N₂) : ZMod (N₁ * N₂) :=
  ((N₂ * j.1.val + N₁ * j.2.val : ℕ) : ZMod (N₁ * N₂))

variable {N₁ N₂ : ℕ}

/-- The input map sends `(j₁, j₂)` to `N₂ j₁ + N₁ j₂`. -/
theorem goodThomasInputIndex_apply (j₁ : ZMod N₁) (j₂ : ZMod N₂) :
    goodThomasInputIndex N₁ N₂ (j₁, j₂) =
      ((N₂ * j₁.val + N₁ * j₂.val : ℕ) : ZMod (N₁ * N₂)) := by
  rw [goodThomasInputIndex]

/-- For coprime `N₁` and `N₂`, multiply `j₁` by the unit `N₂` modulo `N₁` and `j₂` by
the unit `N₁` modulo `N₂`, then apply the inverse of `ZMod.chineseRemainder`. For nonzero
moduli this is the Good–Thomas input map as an equivalence
(`TauCeti.coe_goodThomasInputEquiv`). -/
def goodThomasInputEquiv (h : N₁.Coprime N₂) : ZMod N₁ × ZMod N₂ ≃ ZMod (N₁ * N₂) :=
  ((ZMod.unitOfCoprime N₂ h.symm).mulLeft.prodCongr (ZMod.unitOfCoprime N₁ h).mulLeft).trans
    (ZMod.chineseRemainder h).symm.toEquiv

/-- The inverse of `TauCeti.goodThomasInputEquiv` sends `j` to `(N₂⁻¹ j, N₁⁻¹ j)`, with `j`
reduced modulo `N₁` and `N₂` and the inverses taken there. For nonzero moduli this is the
inverse of the Good–Thomas input map. -/
theorem goodThomasInputEquiv_symm_apply (h : N₁.Coprime N₂) (j : ZMod (N₁ * N₂)) :
    (goodThomasInputEquiv h).symm j =
      ((N₂ : ZMod N₁)⁻¹ * (ZMod.chineseRemainder h j).1,
        (N₁ : ZMod N₂)⁻¹ * (ZMod.chineseRemainder h j).2) := by
  ext <;> simp [goodThomasInputEquiv, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]

variable [NeZero N₁] [NeZero N₂]

/-- The residues modulo `N₁` and `N₂` of the input index of `(j₁, j₂)` are `N₂ j₁` and
`N₁ j₂`. -/
@[simp]
theorem chineseRemainder_goodThomasInputIndex (h : N₁.Coprime N₂) (j : ZMod N₁ × ZMod N₂) :
    ZMod.chineseRemainder h (goodThomasInputIndex N₁ N₂ j) = (N₂ * j.1, N₁ * j.2) := by
  rw [goodThomasInputIndex, map_natCast]
  ext <;> simp

/-- The equivalence `TauCeti.goodThomasInputEquiv` is the input map. -/
@[simp]
theorem coe_goodThomasInputEquiv (h : N₁.Coprime N₂) :
    ⇑(goodThomasInputEquiv h) = goodThomasInputIndex N₁ N₂ := by
  ext ⟨j₁, j₂⟩
  simp [goodThomasInputEquiv, RingEquiv.symm_apply_eq]

/-- The inverse of the input equivalence undoes the input map. -/
@[simp]
theorem goodThomasInputEquiv_symm_goodThomasInputIndex (h : N₁.Coprime N₂)
    (j : ZMod N₁ × ZMod N₂) :
    (goodThomasInputEquiv h).symm (goodThomasInputIndex N₁ N₂ j) = j := by
  rw [← coe_goodThomasInputEquiv h, Equiv.symm_apply_apply]

/-- The input map undoes the inverse of the input equivalence. -/
@[simp]
theorem goodThomasInputIndex_goodThomasInputEquiv_symm (h : N₁.Coprime N₂)
    (j : ZMod (N₁ * N₂)) :
    goodThomasInputIndex N₁ N₂ ((goodThomasInputEquiv h).symm j) = j := by
  rw [← coe_goodThomasInputEquiv h, Equiv.apply_symm_apply]

/-- For coprime `N₁` and `N₂`, the input map `(j₁, j₂) ↦ N₂ j₁ + N₁ j₂` is a bijection onto
`ZMod (N₁ * N₂)`. -/
theorem goodThomasInputIndex_bijective (h : N₁.Coprime N₂) :
    Bijective (goodThomasInputIndex N₁ N₂) :=
  coe_goodThomasInputEquiv h ▸ (goodThomasInputEquiv h).bijective

/-- **The Good–Thomas factorization of the kernel.** For coprime `N₁` and `N₂`, at the
frequency with residues `(k₁, k₂)` and the input index of `(j₁, j₂)`, the entry of the Fourier
matrix of length `N₁ N₂` is `w_{N₁}^{j₁ k₁} · w_{N₂}^{j₂ k₂}`. -/
theorem dftMatrix_chineseRemainder_symm_goodThomasInputIndex (h : N₁.Coprime N₂)
    (k₁ j₁ : ZMod N₁) (k₂ j₂ : ZMod N₂) :
    dftMatrix (N₁ * N₂) ((ZMod.chineseRemainder h).symm (k₁, k₂))
        (goodThomasInputIndex N₁ N₂ (j₁, j₂)) =
      dftMatrix N₁ k₁ j₁ * dftMatrix N₂ k₂ j₂ := by
  -- Lift the frequency to an integer `k`, whose residues are `k₁` and `k₂`.
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((ZMod.chineseRemainder h).symm (k₁, k₂))
  have hk' : ((k : ℤ) : ZMod N₁ × ZMod N₂) = (k₁, k₂) := by
    rw [← map_intCast (ZMod.chineseRemainder h), hk, RingEquiv.apply_symm_apply]
  obtain rfl : (k : ZMod N₁) = k₁ := (Prod.fst_intCast k).symm.trans (congrArg Prod.fst hk')
  obtain rfl : (k : ZMod N₂) = k₂ := (Prod.snd_intCast k).symm.trans (congrArg Prod.snd hk')
  have h₁ : ZMod.stdAddChar (-(j₁ * (k : ZMod N₁))) =
      ZMod.stdAddChar (((N₂ * (-(j₁.val * k)) : ℤ)) : ZMod (N₁ * N₂)) := by
    simpa using
      (ZMod.stdAddChar_intCast_natCast_mul (m := N₁) (n := N₂) rfl (-(j₁.val * k))).symm
  have h₂ : ZMod.stdAddChar (-(j₂ * (k : ZMod N₂))) =
      ZMod.stdAddChar (((N₁ * (-(j₂.val * k)) : ℤ)) : ZMod (N₁ * N₂)) := by
    simpa using
      (ZMod.stdAddChar_intCast_natCast_mul (mul_comm N₁ N₂) (-(j₂.val * k))).symm
  rw [dftMatrix_apply, dftMatrix_apply, dftMatrix_apply, h₁, h₂, ← AddChar.map_add_eq_mul,
    goodThomasInputIndex_apply, ← hk]
  congr 1
  push_cast
  ring

/-- **The Good–Thomas algorithm.** For coprime `N₁` and `N₂`, the transform of length `N₁ N₂`
at the frequency with residues `(k₁, k₂)` is the two-dimensional transform of the array
`(j₁, j₂) ↦ a (N₂ j₁ + N₁ j₂)`: the transform of length `N₁`, at `k₁`, of the transforms of
length `N₂`, at `k₂`, of its rows. -/
theorem dft_chineseRemainder_symm_goodThomasInputIndex {E : Type*} [AddCommGroup E] [Module ℂ E]
    (h : N₁.Coprime N₂) (a : ZMod (N₁ * N₂) → E) (k₁ : ZMod N₁) (k₂ : ZMod N₂) :
    ZMod.dft a ((ZMod.chineseRemainder h).symm (k₁, k₂)) =
      ZMod.dft (fun j₁ ↦ ZMod.dft (fun j₂ ↦ a (goodThomasInputIndex N₁ N₂ (j₁, j₂))) k₂) k₁ := by
  simp only [ZMod.dft_apply, Finset.smul_sum, smul_smul]
  rw [← (goodThomasInputIndex_bijective h).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hjk := dftMatrix_chineseRemainder_symm_goodThomasInputIndex h k₁ j₁ k₂ j₂
  simp only [dftMatrix_apply] at hjk
  rw [hjk]

/-- **The Good–Thomas factorization.** For coprime `N₁` and `N₂`, after reindexing the rows by
the inverse of `ZMod.chineseRemainder` and the columns by the input map, the Fourier matrix of
length `N₁ N₂` is the Kronecker product `F(N₁) ⊗ F(N₂)`. -/
theorem dftMatrix_submatrix_chineseRemainder_symm_goodThomasInputIndex (h : N₁.Coprime N₂) :
    (dftMatrix (N₁ * N₂)).submatrix (ZMod.chineseRemainder h).symm
        (goodThomasInputIndex N₁ N₂) =
      dftMatrix N₁ ⊗ₖ dftMatrix N₂ := by
  ext ⟨k₁, k₂⟩ ⟨j₁, j₂⟩
  rw [submatrix_apply, dftMatrix_chineseRemainder_symm_goodThomasInputIndex, kroneckerMap_apply]

/-- **The Good–Thomas splitting** of the Fourier matrix of length `N₁ N₂` for coprime `N₁` and
`N₂`: the input map `(j₁, j₂) ↦ N₂ j₁ + N₁ j₂` is a bijection, and after reindexing the rows
by the inverse of `ZMod.chineseRemainder` and the columns by the input map,
`F(N₁ N₂) = F(N₁) ⊗ F(N₂)`, without twiddle factors (Plonka et al., §5.3.2). -/
theorem dftMatrix_submatrix_goodThomas (h : N₁.Coprime N₂) :
    Bijective (goodThomasInputIndex N₁ N₂) ∧
      (dftMatrix (N₁ * N₂)).submatrix (ZMod.chineseRemainder h).symm
          (goodThomasInputIndex N₁ N₂) =
        dftMatrix N₁ ⊗ₖ dftMatrix N₂ :=
  ⟨goodThomasInputIndex_bijective h,
    dftMatrix_submatrix_chineseRemainder_symm_goodThomasInputIndex h⟩

/-- **The Good–Thomas factorization** with `Matrix.reindex`: for coprime `N₁` and `N₂`,
reindexing the Fourier matrix of length `N₁ N₂` along `ZMod.chineseRemainder` on the rows and
the inverse of the input equivalence on the columns gives `F(N₁) ⊗ F(N₂)`. -/
theorem reindex_dftMatrix_goodThomas (h : N₁.Coprime N₂) :
    reindex (ZMod.chineseRemainder h).toEquiv (goodThomasInputEquiv h).symm
        (dftMatrix (N₁ * N₂)) =
      dftMatrix N₁ ⊗ₖ dftMatrix N₂ := by
  rw [reindex_apply]
  simpa using dftMatrix_submatrix_chineseRemainder_symm_goodThomasInputIndex h

end TauCeti
