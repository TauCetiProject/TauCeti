/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.InnerInverse
import TauCeti.LinearAlgebra.Matrix.Lagrangian
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Short cusp frames of adelically framed Hermitian spaces

A cusp frame of a framed Hermitian space with Gram matrix `J` is a pair of square matrices `X`
and `Y` of lattice vectors whose columns span a nonzero totally isotropic subspace `A` and its
orthogonal complement `A^⊥`. In matrix terms, `Xᴴ J X = 0`, `Xᴴ J Y = 0` and
`Y * e + f * (Xᴴ * J) = 1` for some matrices `e` and `f`; the last identity says that the kernel of
`Xᴴ J`, which is `A^⊥`, lies in the column space of `Y`. These are the hypotheses under which
rational points cover the adelic unipotent radical of `A`, up to a small box.

The isotropic subspace comes from `FramedHermitianSpace.exists_short_isotropic_subspace`, which
spans `A` and `A^⊥` by lattice vectors of lengths at most `r ≤ R` with `r * R < δ`. Their columns
are chosen among the spanning vectors, padded with zero columns
(`Matrix.exists_col_mem_insert_zero_and_span_range_col_eq`), and `e`, `f` come from an inner
inverse of `Xᴴ J` (`Matrix.exists_mul_add_mul_eq_one_of_ker_le_range`), since the kernel of `Xᴴ J`
is the orthogonal complement of the column space of `X` (`Matrix.orthogonalBilin_range_mulVecLin`).

## Main results

* `FramedHermitianSpace.exists_col_mem_lattice_and_span_range_col_eq`: a subspace spanned by short
  lattice vectors is the column space of a square matrix of short lattice vectors.
* `FramedHermitianSpace.ker_mulVecLin_conjTranspose_mul_gram`: the kernel of `Xᴴ J` is the
  orthogonal complement of the column space of `X`.
* `FramedHermitianSpace.orthogonalBilin_span_range_col_eq`: if `Xᴴ J Y = 0` and
  `Y * e + f * (Xᴴ * J) = 1`, the orthogonal complement of the column space of `X` is the column
  space of `Y`.
* `FramedHermitianSpace.span_short_eq_span_range_col`: the column space of a matrix of short
  lattice vectors is spanned by the short lattice vectors in it.
* `FramedHermitianSpace.exists_short_isotropic_matrix`: a short lattice basis gives a cusp frame
  `X`, `Y` with `X ≠ 0`, columns of lengths at most `r` and `R`, `r ≤ R` and `r * R < δ`.

## Attribution

Adapted from `New.Space.nonempty_cuspFrame` in `src/Lib/Adelic/AutomorphicForms/Cuspidality.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the columns of `X` and `Y` are initial segments of a
short basis, and the spanning identity is proved by a rank count; here they are chosen among the
short spanning vectors produced by `exists_short_isotropic_subspace`.
-/

public section

open Matrix Module NumberField Submodule

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- A nonzero subspace `C` spanned by lattice vectors of length at most `t` is the column space of
a square matrix whose columns are lattice vectors in `C` of length at most `t`. -/
theorem exists_col_mem_lattice_and_span_range_col_eq {C : Submodule E (ι → E)} {t : ℝ}
    (hC : span E {x ∈ C | x ∈ V.lattice ∧ V.vectorLength x ≤ t} = C) (hC0 : C ≠ ⊥) :
    ∃ X : Matrix ι ι E, (∀ j, X.col j ∈ C) ∧ (∀ j, X.col j ∈ V.lattice) ∧
      (∀ j, V.vectorLength (X.col j) ≤ t) ∧ span E (Set.range X.col) = C := by
  obtain ⟨X, hX, hXs⟩ := exists_col_mem_insert_zero_and_span_range_col_eq
    {x ∈ C | x ∈ V.lattice ∧ V.vectorLength x ≤ t}
  -- The spanning set is nonempty, so `0 ≤ t`.
  have ht : 0 ≤ t := by
    by_contra! ht
    refine hC0 ?_
    rw [← hC, span_eq_bot]
    exact fun x hx ↦ absurd (hx.2.2.trans_lt ht) (V.vectorLength_nonneg x).not_gt
  refine ⟨X, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, hXs.trans hC⟩ <;> obtain h | h := hX j
  · exact h ▸ C.zero_mem
  · exact h.1
  · exact h ▸ V.lattice.zero_mem
  · exact h.2.1
  · rw [h, vectorLength_zero]
    exact ht
  · exact h.2.2

/-- The kernel of `Xᴴ J` is the orthogonal complement of the column space of `X` for the form
`⟨w, v⟩ = w* J v`. -/
theorem ker_mulVecLin_conjTranspose_mul_gram {p : Type*} [Finite p] (X : Matrix ι p E) :
    LinearMap.ker (Xᴴ * V.gram).mulVecLin =
      (span E (Set.range X.col)).orthogonalBilin V.gramForm := by
  have := Fintype.ofFinite p
  ext v
  rw [← orthogonalBilin_range_mulVecLin, range_mulVecLin]
  simp only [mem_orthogonalBilin, toLinearMap₂'Aux_star_apply, gramForm_apply]

/-- If `X* J Y = 0` and `Y e + f X* J = 1`, the orthogonal of the span of the columns of `X` is
the span of the columns of `Y`. -/
theorem orthogonalBilin_span_range_col_eq {p q : Type*} [Fintype p] [Fintype q]
    {X : Matrix ι p E} {Y : Matrix ι q E} {e : Matrix q ι E} {f : Matrix ι p E}
    (hXY : Xᴴ * V.gram * Y = 0) (hsplit : Y * e + f * (Xᴴ * V.gram) = 1) :
    (span E (Set.range X.col)).orthogonalBilin V.gramForm = span E (Set.range Y.col) := by
  refine le_antisymm (fun v hv ↦ ?_) (span_le.2 ?_)
  · rw [← V.ker_mulVecLin_conjTranspose_mul_gram, LinearMap.mem_ker, mulVecLin_apply] at hv
    have : v = Y *ᵥ (e *ᵥ v) := by
      have hf : (f * (Xᴴ * V.gram)) *ᵥ v = 0 := by rw [← mulVec_mulVec, hv, mulVec_zero]
      conv_lhs => rw [← one_mulVec v, ← hsplit]
      rw [add_mulVec, hf, add_zero, mulVec_mulVec]
    rw [this, ← range_mulVecLin]
    exact ⟨_, rfl⟩
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, ← V.ker_mulVecLin_conjTranspose_mul_gram, LinearMap.mem_ker,
      mulVecLin_apply, ← col_mul_eq_mulVec_col, hXY, col_zero, Pi.zero_apply]

/-- The lattice vectors of length at most `r` in the span of the columns of `X` span it, if the
columns of `X` are such vectors. -/
theorem span_short_eq_span_range_col {p : Type*} {X : Matrix ι p E} {r : ℝ}
    (hXL : ∀ j, X.col j ∈ V.lattice) (hXr : ∀ j, V.vectorLength (X.col j) ≤ r) :
    span E {y ∈ span E (Set.range X.col) | y ∈ V.lattice ∧ V.vectorLength y ≤ r} =
      span E (Set.range X.col) :=
  le_antisymm (span_le.2 fun _ hy ↦ hy.1) (span_mono (by
    rintro _ ⟨j, rfl⟩
    exact ⟨subset_span ⟨j, rfl⟩, hXL j, hXr j⟩))

/-- If a rational lattice basis `b` of size `n + 2` is ordered by length `ℓ`, and
`(ℓ (b 0) * ∏ j, ℓ (b j)) ^ 2 < δ ^ (n + 3)` with `0 ≤ δ ≤ 1`, there are square matrices `X ≠ 0`
and `Y` of lattice vectors with `Xᴴ J X = 0`, `Xᴴ J Y = 0` and `Y * e + f * (Xᴴ * J) = 1` for some
matrices `e` and `f`, the columns of `X` of length at most `r` and those of `Y` of length at most
`R`, where `r ≤ R` and `r * R < δ`. -/
theorem exists_short_isotropic_matrix {n : ℕ} (b : Basis (Fin (n + 2)) E (ι → E))
    (hb : ∀ i, b i ∈ V.lattice) (hs : Monotone (V.vectorLength ∘ b))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < δ ^ (n + 3)) :
    ∃ (X Y e f : Matrix ι ι E) (r R : ℝ), X ≠ 0 ∧ Xᴴ * V.gram * X = 0 ∧
      Xᴴ * V.gram * Y = 0 ∧ Y * e + f * (Xᴴ * V.gram) = 1 ∧
      (∀ j, X.col j ∈ V.lattice) ∧ (∀ j, Y.col j ∈ V.lattice) ∧
      (∀ j, V.vectorLength (X.col j) ≤ r) ∧ (∀ j, V.vectorLength (Y.col j) ≤ R) ∧
      r ≤ R ∧ r * R < δ := by
  obtain ⟨A, r, R, hA, hAA, hrR, hrRδ, hXspan, hYspan⟩ :=
    V.exists_short_isotropic_subspace b hb hs hδ hδ₁ hsmall
  set B := A.orthogonalBilin V.gramForm
  obtain ⟨X, hXA, hXL, hXr, hXs⟩ := V.exists_col_mem_lattice_and_span_range_col_eq hXspan hA
  have hB0 : B ≠ ⊥ := fun h ↦ hA (eq_bot_iff.2 (hAA.trans h.le))
  obtain ⟨Y, hYB, hYL, hYR, hYs⟩ := V.exists_col_mem_lattice_and_span_range_col_eq hYspan hB0
  obtain ⟨e, f, h_split⟩ := exists_mul_add_mul_eq_one_of_ker_le_range (x := Xᴴ * V.gram)
    (y := Y) (by rw [V.ker_mulVecLin_conjTranspose_mul_gram, hXs, range_mulVecLin, hYs])
  refine ⟨X, Y, e, f, r, R, ?_, ?_, ?_, h_split, hXL, hYL, hXr, hYR, hrR, hrRδ⟩
  · rintro rfl
    refine hA ?_
    rw [← hXs, span_eq_bot]
    rintro _ ⟨j, rfl⟩
    simp
  · ext i j
    rw [conjTranspose_mul_mul_apply, ← V.gramForm_apply]
    exact hAA (hXA j) _ (hXA i)
  · ext i j
    rw [conjTranspose_mul_mul_apply, ← V.gramForm_apply]
    exact hYB j _ (hXA i)

end TauCeti.FramedHermitianSpace
