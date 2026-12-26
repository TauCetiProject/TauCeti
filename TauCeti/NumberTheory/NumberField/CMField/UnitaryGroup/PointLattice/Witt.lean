/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralWitt
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Frame.Saturation

/-!
# Point lattices with the same intersection with a subspace

Let `V = (J, x)` be a hermitian space with adelic frame over a CM field `E` containing a primitive
fourth and a primitive seventh root of unity, and let `W` be the span of the columns of a matrix
`B` over the finite adeles `𝔸ᶠ` with a left inverse over `𝔸ᶠ`. If the point lattices of two
finite unitary points `g` and `g'` have the same intersection with `W`, then some finite unitary
point `a` fixes `W` pointwise and carries the lattice of `g` to the lattice of `g'`:
`Λ_{a g} = Λ_{g'}`.

The proof first changes the basis `B` to `B * U` so that its coordinates `(x_f g)⁻¹ B U` in the
frame of `g` are primitive: integral with an integral left inverse. This uses that `Ô` is a
valuation pair in `𝔸ᶠ`. Equality of the intersections makes the coordinates `(x_f g')⁻¹ B U` in
the frame of `g'` integral and saturated, hence primitive as well
(`Matrix.exists_integral_mul_eq_one_of_reflects_integrality`). Both coordinate matrices of `B * U`
have the Gram matrix `(B * U)ᴴ J (B * U)`, so Witt's theorem over `Ô` gives `k` in the integral
subgroup `K₀` carrying the first to the second, and `a = g' k g⁻¹` is the point sought.

## Main results

* `TauCeti.FramedHermitianSpace.exists_mul_eq_and_finiteLattice_mul_eq`: if `Λ_g ∩ W = Λ_{g'} ∩ W`,
  some finite unitary point `a` fixes `W` and satisfies `Λ_{a g} = Λ_{g'}`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Weil/Periods/PointLattice.lean`, declarations
`New.Grading.exists_lattice_inclXFin_mul_eq` and `New.Grading.exists_isPrimitiveMatrix_basis`.
Here `W` is any subspace with a basis that has a left inverse, in place of the complement `X^⊥` of
a graded space, and the last step of the source, which identifies a point fixing `X^⊥` with a point
of `U(X)`, is left out.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace E s)

/-- The Gram matrix of the coordinates `(x_f u)⁻¹ C` of a matrix `C` in the frame of `u` is the
matrix of finite pairings of the columns of `C`. -/
private theorem conjTranspose_mul_apply_eq_finiteForm {κ : Type*} (u : finiteAdelicUnitaryGroup E ι)
    (C : Matrix ι κ 𝔸ᶠ[E]) (i j : κ) :
    (((↑(V.frame.2 * u)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * C)ᴴ * ((↑(V.frame.2 * u)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * C))
      i j = V.finiteForm (C.col i) (C.col j) := by
  rw [V.finiteForm_eq_dotProduct u, ← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col]
  simp only [Matrix.mul_apply (M := (_ : Matrix ι κ 𝔸ᶠ[E])ᴴ), dotProduct, col_apply,
    conjTranspose_apply, Pi.star_apply]

/-- If `k` carries the coordinates of `B` in the frame of `g` to those in the frame of `g'`, then
`g' k g⁻¹` fixes `B`, read in rational coordinates. -/
private theorem frame_mul_mul_inv_mul_eq {κ : Type*} {g g' k : finiteAdelicUnitaryGroup E ι}
    {B : Matrix ι κ 𝔸ᶠ[E]} (hk : ((k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *
      ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * B) =
        (↑(V.frame.2 * g')⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * B) :
    (↑(V.frame.2 * (g' * k * g⁻¹ : finiteAdelicUnitaryGroup E ι) * V.frame.2⁻¹) :
      Matrix ι ι 𝔸ᶠ[E]) * B = B := by
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, Units.val_mul,
    Matrix.mul_assoc] at hk ⊢
  rw [hk]
  simp [← Matrix.mul_assoc]

/-- **Lattices with the same intersection with a subspace are conjugate by a point fixing it.**
Let `E` contain a primitive fourth and a primitive seventh root of unity, and let `B` have a left
inverse over `𝔸ᶠ`. If the point lattices of `g` and `g'` have the same preimage under `B`, then
some finite unitary point `a`, read in rational coordinates as `x_f a x_f⁻¹`, fixes the columns of
`B` and carries the lattice of `g` to the lattice of `g'`. `B` is assumed to have a left inverse
`M` over `𝔸ᶠ`. -/
theorem exists_mul_eq_and_finiteLattice_mul_eq {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g g' : finiteAdelicUnitaryGroup E ι} {B : Matrix ι κ 𝔸ᶠ[E]} {M : Matrix κ ι 𝔸ᶠ[E]}
    (hMB : M * B = 1)
    (h : (V.finiteLattice g).comap (B.mulVecLin.restrictScalars (integralAdeles (𝓞 E) E)) =
      (V.finiteLattice g').comap (B.mulVecLin.restrictScalars (integralAdeles (𝓞 E) E))) :
    ∃ a : finiteAdelicUnitaryGroup E ι,
      (↑(V.frame.2 * a * V.frame.2⁻¹) : Matrix ι ι 𝔸ᶠ[E]) * B = B ∧
        V.finiteLattice (a * g) = V.finiteLattice g' := by
  replace h (c : κ → 𝔸ᶠ[E]) : B *ᵥ c ∈ V.finiteLattice g ↔ B *ᵥ c ∈ V.finiteLattice g' := by
    simpa using SetLike.ext_iff.1 h c
  -- The coordinates `T u` of `B` in the frame of `u`, made primitive for `g` by a change `U`.
  let T (u : finiteAdelicUnitaryGroup E ι) : Matrix ι κ 𝔸ᶠ[E] :=
    (↑(V.frame.2 * u)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * B
  have hLT : M * (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) * T g = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ B, Units.mul_inv, Matrix.one_mul, hMB]
  obtain ⟨U, N, hTU, hN, hNTU⟩ :=
    (isValuationPair_integralAdeles (𝓞 E) E).exists_mul_apply_mem_and_mul_mul_eq_one hLT
  have hmem (u : finiteAdelicUnitaryGroup E ι) (c : κ → 𝔸ᶠ[E]) :
      B *ᵥ (U.val *ᵥ c) ∈ V.finiteLattice u ↔
        ∀ i, ((T u * U.val) *ᵥ c) i ∈ integralAdeles (𝓞 E) E := by
    rw [V.mem_finiteLattice_iff, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  -- `T g' * U` is saturated, since `T g * U` is and the lattices have the same vectors `B c`.
  have hsat (c : κ → 𝔸ᶠ[E])
      (hc : ∀ i, ((T g' * U.val) *ᵥ c) i ∈ integralAdeles (𝓞 E) E) :
      ∀ j, c j ∈ integralAdeles (𝓞 E) E := by
    rw [← hmem, ← h, hmem] at hc
    intro j
    simpa [mulVec_mulVec, hNTU] using Matrix.mulVec_apply_mem hN hc j
  have hint (i j) : (T g' * U.val) i j ∈ integralAdeles (𝓞 E) E := by
    have hg : ∀ i, ((T g * U.val) *ᵥ Pi.single j 1) i ∈ integralAdeles (𝓞 E) E := fun i ↦ by
      rw [mulVec_single_one]; exact hTU i j
    simpa only [mulVec_single_one, col_apply] using (hmem g' _).1 ((h _).1 ((hmem g _).2 hg)) i
  obtain ⟨N', hN', hN'T⟩ := exists_integral_mul_eq_one_of_reflects_integrality _ hint hsat
  -- Witt's theorem over `Ô` for the two coordinate matrices of `B * U`, which have the Gram
  -- matrix `(B * U)ᴴ J (B * U)`.
  have hgram (u : finiteAdelicUnitaryGroup E ι) (i j : κ) : ((T u * U.val)ᴴ * (T u * U.val)) i j =
      V.finiteForm ((B * U.val).col i) ((B * U.val).col j) := by
    simpa only [T, Matrix.mul_assoc] using V.conjTranspose_mul_apply_eq_finiteForm u (B * U.val) i j
  obtain ⟨k, hk, hkXY⟩ := exists_mem_integralAdelicUnitaryGroup_mul_eq_of_forall_mem h₄ h₇ hTU
    hint hN hN' hNTU hN'T (Matrix.ext fun i j ↦ (hgram g i j).trans (hgram g' i j).symm)
  -- `a = g' k g⁻¹` fixes `B` and moves the lattice of `g` to that of `g' k`, which is `Λ_{g'}`.
  refine ⟨g' * k * g⁻¹, ?_, by
    rw [inv_mul_cancel_right, V.finiteLattice_mul_of_mem_integralAdelicUnitaryGroup _ _ hk]⟩
  refine V.frame_mul_mul_inv_mul_eq ?_
  have := congrArg (· * ((U⁻¹ : GL κ 𝔸ᶠ[E]) : Matrix κ κ 𝔸ᶠ[E])) hkXY
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using this

end TauCeti.FramedHermitianSpace
