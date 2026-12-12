/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.Landherr
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace

/-!
# Landherr's theorem for hermitian spaces with an adelic frame

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity. Two
hermitian spaces `V = (J, x)` and `W = (J', x')` over `E` with adelic frames of the same signs `s`
(`TauCeti.FramedHermitianSpace`) are isometric over `E`: there is `a ∈ GL_n(E)` with
`a* J a = J'`.

Comparing the frame of `V` with that of `TauCeti.FramedHermitianSpace.signed` gives an adelic `X`
with `X* J X = diag(s)`, and Landherr's theorem in matrix form
(`NumberField.IsCMField.exists_conjTranspose_mul_mul_eq_diagonal`) gives a rational one.

## Main results

* `TauCeti.FramedHermitianSpace.exists_star_mul_gram_mul_eq`: **Landherr's theorem** for spaces
  with an adelic frame of the same signs.

## Provenance

Adapted from `New.Space.landherr` in grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/Lib/Adelic/Landherr.lean`, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the field contains a primitive `5040`-th root of unity.

## References

* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  Abh. Math. Sem. Univ. Hamburg 11 (1936), 245–248.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

/-- If `x* A x = D` and `y* B y = D` for units `x` and `y`, then `(x y⁻¹)* A (x y⁻¹) = B`. -/
private theorem star_mul_inv_mul_eq {R : Type*} [Monoid R] [StarMul R] {x y : Rˣ} {A B D : R}
    (hx : star (x : R) * A * x = D) (hy : star (y : R) * B * y = D) :
    star (↑(x * y⁻¹) : R) * A * ↑(x * y⁻¹) = B := by
  calc _ = star (↑y⁻¹ : R) * (star ↑x * A * ↑x) * ↑y⁻¹ := by
        simp only [Units.val_mul, star_mul, mul_assoc]
    _ = B := by rw [hx, Units.star_inv_mul_eq_of_star_mul_mul_eq hy, Units.mul_inv_cancel_right]

/-- For two spaces `V`, `W` with adelic frames of the same signs, `x_V x_W⁻¹`, written over
`𝔸_∞ × 𝔸_f`, carries the form of `J_W` to that of `J_V`. -/
private theorem exists_conjTranspose_mul_gram_mul_eq (V W : FramedHermitianSpace E s) :
    ∃ X : Matrix ι ι (InfiniteAdeleRing E × 𝔸ᶠ[E]),
      Xᴴ * V.gram.map (algebraMap E _) * X = W.gram.map (algebraMap E _) := by
  let P₁ : Matrix ι ι (InfiniteAdeleRing E) := ↑(V.frame.1 * W.frame.1⁻¹)
  let P₂ : Matrix ι ι 𝔸ᶠ[E] := ↑(V.frame.2 * W.frame.2⁻¹)
  have h₁ : star P₁ * V.gram.map (algebraMap E _) * P₁ = W.gram.map (algebraMap E _) :=
    star_mul_inv_mul_eq V.star_mul_gram_mul_fst W.star_mul_gram_mul_fst
  have h₂ : star P₂ * V.gram.map (algebraMap E _) * P₂ = W.gram.map (algebraMap E _) :=
    star_mul_inv_mul_eq V.star_mul_gram_mul_snd W.star_mul_gram_mul_snd
  refine ⟨of fun i j ↦ (P₁ i j, P₂ i j), ?_⟩
  ext i j : 1
  refine Prod.ext ?_ ?_
  · simpa [Matrix.mul_apply, Prod.fst_sum, star_eq_conjTranspose] using congrFun₂ h₁ i j
  · simpa [Matrix.mul_apply, Prod.snd_sum, star_eq_conjTranspose] using congrFun₂ h₂ i j

/-- **Landherr's theorem for spaces with an adelic frame.** Let `E` be a CM field containing a
primitive fourth and a primitive seventh root of unity. Two hermitian spaces `V = (J, x)` and
`W = (J', x')` over `E` with adelic frames of the same signs `s` are isometric over `E`: there is
`a ∈ GL_n(E)` with `a* J a = J'`. -/
theorem exists_star_mul_gram_mul_eq {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (V W : FramedHermitianSpace E s) :
    ∃ a : GL ι E, star (a : Matrix ι ι E) * V.gram * a = W.gram := by
  obtain ⟨ν, hν⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  let S := signed E _ (IsCMField.coe_star_mul_self_eq_neg_one hν) s
  -- The Gram matrix of every space is rationally equivalent to `diag(s)`.
  have h_diag (Y : FramedHermitianSpace E s) :
      ∃ a : GL ι E, star (a : Matrix ι ι E) * Y.gram * a = diagonal fun i ↦ ((s i : ℤ) : E) := by
    obtain ⟨X, hX⟩ := exists_conjTranspose_mul_gram_mul_eq Y S
    obtain ⟨A, hA⟩ := IsCMField.exists_conjTranspose_mul_mul_eq_diagonal h₄ h₇ s (X := X)
      (by simpa [S, diagonal_map] using hX)
    have hu : IsUnit (Aᴴ * Y.gram * A) :=
      hA ▸ isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ (s i).isUnit.map (Int.castRingHom E))
    exact ⟨(isUnit_of_mul_isUnit_right hu).unit, hA⟩
  obtain ⟨a, ha⟩ := h_diag V
  obtain ⟨b, hb⟩ := h_diag W
  exact ⟨a * b⁻¹, star_mul_inv_mul_eq ha hb⟩

end TauCeti.FramedHermitianSpace
