/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FrameDilation
public import TauCeti.NumberTheory.SecondMoment.Filling

/-!
# The normalised basis at a real place of filling data

Fix filling data `S` over a CM field `E`, with `ϱ` hyperbolic planes, index set `κ`, level primes
`p₀, p₁` with product `M`, prime `N`, and a CM type `Φ`. At an infinite place `v` the real number
`κ_v = M v(ϖ)/(2πi)` (`TauCeti.SecondMoment.Filling.kappa`) is nonzero.

The split Hermitian form of the unitary group is `splitGram ϱ T` with middle block
`T = middleGram N = diag(1_κ, -N)` in the lattice basis. The diagonal change of coordinates
`S.basisScaleGL Φ v` rescales the frame vector `eₐ` by `κ_v^{ϱ-a}/√N`, its dual by the inverse, and
the negative line `z` by `1/√N`, leaving the positive middle vectors fixed. It carries the lattice
form `diag(1_κ, -N)` to the normalised form `diag(1_κ, -1)`: this is what identifies the unitary
group of the data with the standard split group at `v`, the input at each real place to the
Poincaré map of the data.

## Main definitions

* `TauCeti.SecondMoment.Filling.basisScaleGL`: the diagonal change of coordinates normalising the
  split form at `v`, built from `TauCeti.besselFrameDilation`.
* `TauCeti.SecondMoment.Filling.basisScale`: the scale of each basis vector at `v`.

## Main results

* `TauCeti.SecondMoment.Filling.kappa_ne_zero`: `κ_v ≠ 0`.
* `TauCeti.SecondMoment.Filling.conjTranspose_basisScaleGL_mul_splitGram_mul`: the normalisation
  `Dᴴ · splitGram ϱ (middleGram N) · D = splitGram ϱ (middleGram 1)`, `D = S.basisScaleGL Φ v`.
* `TauCeti.SecondMoment.Filling.basisScale_besselFrame`: the scale on the frame vector of index `a`.

## References

Adapted from `New.Filling.realM_ne_zero`, `New.Filling.basisScale`, `New.Filling.basisScaleGL` and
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

/-- The number `κ_v = M v(ϖ)/(2πi)` is nonzero: `M ≠ 0`, and `v(ϖ) ≠ 0` as `ϖ` generates the
different of `E`. -/
theorem kappa_ne_zero (v : InfinitePlace E) : S.kappa Φ v ≠ 0 := by
  rw [← Complex.ofReal_ne_zero, S.coe_kappa]
  have hϖ : (S.ϖ : E) ≠ 0 := by
    have hne : Ideal.span {S.ϖ} ≠ (⊥ : Ideal (𝓞 E)) := S.differentIdeal_eq ▸ differentIdeal_ne_bot
    simp only [ne_eq, Ideal.span_singleton_eq_bot] at hne
    exact_mod_cast hne
  have hM : (S.M : ℂ) ≠ 0 := by
    simp only [Filling.M, Nat.cast_mul, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or]
    exact ⟨(S.prime_p 0).ne_zero, (S.prime_p 1).ne_zero⟩
  refine div_ne_zero (mul_ne_zero hM ((map_ne_zero _).mpr hϖ)) ?_
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- The scale `κ_v^{ϱ-a}/√N` of the `a`-th frame vector at `v`, as a nonzero complex number.
This is the diagonal of `TauCeti.SecondMoment.Filling.basisScaleGL` on the frame vectors. -/
private noncomputable def frameScaleUnit (v : InfinitePlace E) (a : Fin (ϱ + 1)) : ℂˣ :=
  Units.mk0 ((S.kappa Φ v ^ (ϱ - (a : ℕ)) / Real.sqrt S.N : ℝ) : ℂ) <| by
    have hN : (0 : ℝ) < Real.sqrt S.N :=
      Real.sqrt_pos.2 (by exact_mod_cast S.prime_N.pos)
    simpa [Complex.ofReal_ne_zero] using
      div_ne_zero (pow_ne_zero _ (S.kappa_ne_zero Φ v)) hN.ne'

/-- The diagonal change of coordinates at the infinite place `v` normalising the split Hermitian
form of the data: it rescales the frame vector `eₐ` by `κ_v^{ϱ-a}/√N`, its dual by the inverse, the
negative line `z` by `1/√N`, and fixes the positive middle vectors. -/
noncomputable def basisScaleGL (v : InfinitePlace E) : GL (BesselIndex ϱ κ) ℂ :=
  besselFrameDilation (S.frameScaleUnit Φ v)

/-- The scale of the basis vector `i` at `v`, read off the diagonal of `S.basisScaleGL Φ v`. -/
noncomputable def basisScale (v : InfinitePlace E) (i : BesselIndex ϱ κ) : ℂ :=
  (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i i

/-- The scale on the frame vector of index `a` is `κ_v^{ϱ-a}/√N`. -/
theorem basisScale_besselFrame (v : InfinitePlace E) (a : Fin (ϱ + 1)) :
    S.basisScale Φ v (besselFrame a) =
      ((S.kappa Φ v ^ (ϱ - (a : ℕ)) / Real.sqrt S.N : ℝ) : ℂ) := by
  rw [basisScale, basisScaleGL, besselFrameDilation_coe, diagonal_apply_eq]
  induction a using Fin.lastCases with
  | last => simp [besselFrame_last, BesselIndex.z, frameScaleUnit]
  | cast i => simp [besselFrame_castSucc, frameScaleUnit]

/-- The scale of any basis vector at `v` is nonzero. -/
theorem basisScale_ne_zero (v : InfinitePlace E) (i : BesselIndex ϱ κ) :
    S.basisScale Φ v i ≠ 0 := by
  rw [basisScale, basisScaleGL, besselFrameDilation_coe, diagonal_apply_eq]
  rcases i with a | (i | ⟨⟩) | a <;> simp [Units.ne_zero]

/-- **Normalisation of the split form.** The diagonal change of coordinates `S.basisScaleGL Φ v`
carries the lattice split form `splitGram ϱ (middleGram N)`, with middle block `diag(1_κ, -N)`, to
the normalised split form `splitGram ϱ (middleGram 1)`, with middle block `diag(1_κ, -1)`. -/
theorem conjTranspose_basisScaleGL_mul_splitGram_mul (v : InfinitePlace E) :
    (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)ᴴ *
        splitGram ϱ (middleGram (κ := κ) (S.N : ℂ)) *
        (S.basisScaleGL Φ v : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) := by
  have hself (i : Fin ϱ) :
      star ((S.frameScaleUnit Φ v) i.castSucc : ℂ) = ((S.frameScaleUnit Φ v) i.castSucc : ℂ) := by
    simp [frameScaleUnit, Complex.conj_ofReal]
  rw [basisScaleGL, besselFrameDilation_conjTranspose_mul_mul _ hself]
  have hsc : ((Real.sqrt S.N : ℝ) : ℂ) ≠ 0 := by
    simpa using (Real.sqrt_pos.2 (show (0 : ℝ) < S.N by exact_mod_cast S.prime_N.pos)).ne'
  have hsq : ((Real.sqrt S.N : ℝ) : ℂ) ^ 2 = (S.N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; norm_cast
  have hlast : star ((S.frameScaleUnit Φ v (Fin.last ϱ)) : ℂ) * (S.N : ℂ) *
      ((S.frameScaleUnit Φ v (Fin.last ϱ)) : ℂ) = 1 := by
    have hx : (S.frameScaleUnit Φ v (Fin.last ϱ) : ℂ) = ((Real.sqrt S.N : ℝ) : ℂ)⁻¹ := by
      simp [frameScaleUnit, Fin.val_last, Complex.ofReal_inv]
    rw [hx, star_inv₀, ← starRingEnd_apply, Complex.conj_ofReal, ← hsq]
    field_simp
  rw [hlast]

end Filling

end TauCeti.SecondMoment
