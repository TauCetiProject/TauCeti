/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FrameDilation
public import TauCeti.NumberTheory.SecondMoment.Filling
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The normalised basis at an infinite place of filling data

Fix filling data `S` over a CM field `E`, with `ϱ` hyperbolic planes, index set `κ`, level primes
`p₀, p₁` with product `M`, prime `N`, and a CM type `Φ`. At an infinite place `v` the real number
`κ_v = M v(ϖ)/(2πi)` (`TauCeti.SecondMoment.Filling.kappa`) is nonzero.

The split Hermitian form of the unitary group is `splitGram ϱ T` with middle block
`T = middleGram N = diag(1_κ, -N)` in the lattice basis. The diagonal change of coordinates
`S.basisScaleGL Φ v` rescales the frame vector `eₐ` by `κ_v^{ϱ-a}/√N`, its dual by the inverse, and
the negative line `z` by `1/√N`, leaving the positive middle vectors fixed. It carries the lattice
form `diag(1_κ, -N)` to the normalised form `diag(1_κ, -1)`: this is what identifies the unitary
group of the data with the standard split group at `v`, the input at each infinite place to the
Poincaré map of the data.

## Main definitions

* `TauCeti.SecondMoment.Filling.frameScaleUnit`: the scale `κ_v^{ϱ-a}/√N` of the `a`-th frame
  vector at `v`, as a unit, the family defining `basisScaleGL`.
* `TauCeti.SecondMoment.Filling.basisScaleGL`: the diagonal change of coordinates normalising the
  split form at `v`, built from `TauCeti.besselFrameDilation`.
* `TauCeti.SecondMoment.Filling.basisScale`: the scale of each basis vector at `v`.

## Main results

* `TauCeti.SecondMoment.Filling.coe_basisScaleGL`: `basisScaleGL` is the diagonal matrix with
  entries `basisScale`, and `TauCeti.SecondMoment.Filling.inv_coe_basisScaleGL`: its inverse is the
  diagonal matrix of the inverse scales.
* `TauCeti.SecondMoment.Filling.star_coe_frameScaleUnit`,
  `mul_coe_frameScaleUnit`, `star_frameScaleUnit_last_mul_mul`: the frame scales are real, the
  product of two of them is `κ_v^{ϱ-a} κ_v^{ϱ-b} / N`, and that of `z` normalises `N` to `1`.
* `TauCeti.SecondMoment.Filling.conjTranspose_basisScaleGL_mul_splitGram_mul`: the normalisation
  `Dᴴ · splitGram ϱ (middleGram N) · D = splitGram ϱ (middleGram 1)`, `D = S.basisScaleGL Φ v`.
* `TauCeti.SecondMoment.Filling.basisScale_inl`, `basisScale_inr_inr`, `basisScale_inr_inl_inl`,
  `basisScale_z`: the scale on each kind of basis vector.

## References

Adapted from `New.Filling.basisScale`, `New.Filling.basisScaleGL` and
`New.Filling.conjTranspose_basisScaleGL_mul_splitGram_mul` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Setup.lean#L218-L324),
Apache 2.0, Copyright 2026 Anthropic PBC.
-/

public section

open Matrix NumberField MeasureTheory

namespace TauCeti.SecondMoment

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ϱ : ℕ)
  (κ : Type*) [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  (μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))))

namespace Filling

variable {E ϱ κ μ μq} (S : Filling E ϱ κ μ μq) (Φ : CMType E)

/-- The scale `κ_v^{ϱ-a}/√N` of the `a`-th frame vector at `v`, as a nonzero complex number.
This is the diagonal of `TauCeti.SecondMoment.Filling.basisScaleGL` on the frame vectors. -/
noncomputable def frameScaleUnit (v : InfinitePlace E) (a : Fin (ϱ + 1)) : ℂˣ :=
  Units.mk0 ((S.kappa Φ v ^ (ϱ - (a : ℕ)) / Real.sqrt S.N : ℝ) : ℂ) <| by
    have hN : (0 : ℝ) < Real.sqrt S.N :=
      Real.sqrt_pos.2 (by exact_mod_cast S.prime_N.pos)
    simpa [Complex.ofReal_ne_zero] using
      div_ne_zero (pow_ne_zero _ (S.kappa_ne_zero Φ v)) hN.ne'

/-- The value of `frameScaleUnit` is `κ_v^{ϱ-a}/√N`. -/
@[simp] theorem coe_frameScaleUnit (v : InfinitePlace E) (a : Fin (ϱ + 1)) :
    (S.frameScaleUnit Φ v a : ℂ) = ((S.kappa Φ v ^ (ϱ - (a : ℕ)) / Real.sqrt S.N : ℝ) : ℂ) := by
  rw [frameScaleUnit, Units.val_mk0]

/-- The frame scales are real, hence self-adjoint. -/
theorem star_coe_frameScaleUnit (v : InfinitePlace E) (a : Fin (ϱ + 1)) :
    star (S.frameScaleUnit Φ v a : ℂ) = S.frameScaleUnit Φ v a := by
  rw [coe_frameScaleUnit, Complex.star_def, Complex.conj_ofReal]

/-- The product of the scales of the `a`-th and `b`-th frame vectors at `v` is
`κ_v^{ϱ-a} κ_v^{ϱ-b} / N`. -/
theorem mul_coe_frameScaleUnit (v : InfinitePlace E) (a b : Fin (ϱ + 1)) :
    (S.frameScaleUnit Φ v a : ℂ) * S.frameScaleUnit Φ v b =
      ((S.kappa Φ v ^ (ϱ - (a : ℕ)) * S.kappa Φ v ^ (ϱ - (b : ℕ)) / S.N : ℝ) : ℂ) := by
  have hN : Real.sqrt S.N * Real.sqrt S.N = S.N := Real.mul_self_sqrt (Nat.cast_nonneg S.N)
  rw [coe_frameScaleUnit, coe_frameScaleUnit, ← Complex.ofReal_mul, div_mul_div_comm, hN]

/-- The scale `1/√N` of the negative line `z` normalises the parameter `N` of the form to `1`. -/
theorem star_frameScaleUnit_last_mul_mul (v : InfinitePlace E) :
    star (S.frameScaleUnit Φ v (Fin.last ϱ) : ℂ) * S.N * S.frameScaleUnit Φ v (Fin.last ϱ) = 1 := by
  have hsc : ((Real.sqrt S.N : ℝ) : ℂ) ≠ 0 := by
    simpa using (Real.sqrt_pos.2 (show (0 : ℝ) < S.N by exact_mod_cast S.prime_N.pos)).ne'
  have hsq : ((Real.sqrt S.N : ℝ) : ℂ) ^ 2 = (S.N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; norm_cast
  have hx : (S.frameScaleUnit Φ v (Fin.last ϱ) : ℂ) = ((Real.sqrt S.N : ℝ) : ℂ)⁻¹ := by
    simp [frameScaleUnit, Fin.val_last, Complex.ofReal_inv]
  rw [star_coe_frameScaleUnit, hx, ← hsq]
  field_simp

/-- The diagonal change of coordinates at the infinite place `v` normalising the split Hermitian
form of the data: it rescales the frame vector `eₐ` by `κ_v^{ϱ-a}/√N`, its dual by the inverse, the
negative line `z` by `1/√N`, and fixes the positive middle vectors. -/
noncomputable def basisScaleGL (v : InfinitePlace E) : GL (BesselIndex ϱ κ) ℂ :=
  besselFrameDilation (S.frameScaleUnit Φ v)

/-- `basisScaleGL` is the frame dilation with scales `frameScaleUnit`. -/
theorem basisScaleGL_def (v : InfinitePlace E) :
    S.basisScaleGL Φ v = besselFrameDilation (S.frameScaleUnit Φ v) :=
  (rfl)

/-- The scale of the basis vector `i` at `v`, read off the diagonal of `S.basisScaleGL Φ v`. -/
noncomputable def basisScale (v : InfinitePlace E) (i : BesselIndex ϱ κ) : ℂ :=
  (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i i

/-- `basisScaleGL` is the diagonal matrix whose entries are `basisScale`. In particular its
off-diagonal entries vanish, which `basisScale` alone does not record. -/
theorem coe_basisScaleGL (v : InfinitePlace E) :
    (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      diagonal (S.basisScale Φ v) := by
  have hd : (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).IsDiag := by
    rw [basisScaleGL, besselFrameDilation_coe]; exact isDiag_diagonal _
  conv_lhs => rw [← hd.diagonal_diag]
  congr 1

/-- The scale on the frame vector of index `a` is `κ_v^{ϱ-a}/√N`. -/
theorem basisScale_besselFrame (v : InfinitePlace E) (a : Fin (ϱ + 1)) :
    S.basisScale Φ v (besselFrame a) =
      ((S.kappa Φ v ^ (ϱ - (a : ℕ)) / Real.sqrt S.N : ℝ) : ℂ) := by
  have h := mul_besselFrameDilation_apply (S.frameScaleUnit Φ v)
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (besselFrame a) a
  rw [Matrix.one_mul, Matrix.one_apply_eq, one_mul] at h
  rw [basisScale, basisScaleGL, h, coe_frameScaleUnit]

/-- The scale on the positive isotropic frame vector `eₐ` is `κ_v^{ϱ-a}/√N`. -/
@[simp] theorem basisScale_inl (v : InfinitePlace E) (a : Fin ϱ) :
    S.basisScale Φ v (Sum.inl a) = ((S.kappa Φ v ^ (ϱ - (a : ℕ)) / Real.sqrt S.N : ℝ) : ℂ) := by
  have h := S.basisScale_besselFrame Φ v a.castSucc
  rwa [besselFrame_castSucc, Fin.val_castSucc] at h

/-- The scale on the negative line `z` is `1/√N`. -/
@[simp] theorem basisScale_z (v : InfinitePlace E) :
    S.basisScale Φ v (BesselIndex.z ϱ κ) = ((1 / Real.sqrt S.N : ℝ) : ℂ) := by
  have h := S.basisScale_besselFrame Φ v (Fin.last ϱ)
  rwa [besselFrame_last, Fin.val_last, Nat.sub_self, pow_zero] at h

/-- The scale on a positive middle vector is `1`: those vectors are fixed. -/
@[simp] theorem basisScale_inr_inl_inl (v : InfinitePlace E) (i : κ) :
    S.basisScale Φ v (Sum.inr (Sum.inl (Sum.inl i))) = 1 := by
  rw [basisScale, basisScaleGL, besselFrameDilation_coe, diagonal_apply_eq]
  simp

/-- The scale on the dual frame vector `e*ₐ` is the inverse of the scale on `eₐ`. -/
@[simp] theorem basisScale_inr_inr (v : InfinitePlace E) (a : Fin ϱ) :
    S.basisScale Φ v (Sum.inr (Sum.inr a)) = (S.basisScale Φ v (Sum.inl a))⁻¹ := by
  rw [basisScale, basisScaleGL, besselFrameDilation_coe, diagonal_apply_eq, basisScale_inl]
  simp [Fin.val_castSucc]

/-- The scale of any basis vector at `v` is nonzero. -/
@[simp] theorem basisScale_ne_zero (v : InfinitePlace E) (i : BesselIndex ϱ κ) :
    S.basisScale Φ v i ≠ 0 :=
  (isUnit_apply_of_isDiag (g := S.basisScaleGL Φ v)
    (by rw [basisScaleGL, besselFrameDilation_coe]; exact isDiag_diagonal _) i).ne_zero

/-- The inverse of the matrix of `basisScaleGL` is the diagonal matrix of the inverse scales. -/
theorem inv_coe_basisScaleGL (v : InfinitePlace E) :
    (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)⁻¹ =
      diagonal (S.basisScale Φ v)⁻¹ := by
  rw [coe_basisScaleGL, inv_diagonal_of_ne_zero (S.basisScale_ne_zero Φ v)]

/-- **Normalisation of the split form.** The diagonal change of coordinates `S.basisScaleGL Φ v`
carries the lattice split form `splitGram ϱ (middleGram N)`, with middle block `diag(1_κ, -N)`, to
the normalised split form `splitGram ϱ (middleGram 1)`, with middle block `diag(1_κ, -1)`. -/
theorem conjTranspose_basisScaleGL_mul_splitGram_mul (v : InfinitePlace E) :
    (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)ᴴ *
        splitGram ϱ (middleGram (κ := κ) (S.N : ℂ)) *
        (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) := by
  rw [basisScaleGL, besselFrameDilation_conjTranspose_mul_mul _
    fun i ↦ S.star_coe_frameScaleUnit Φ v i.castSucc, S.star_frameScaleUnit_last_mul_mul Φ v]

end Filling

end TauCeti.SecondMoment
