/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Transport
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.Landherr
import TauCeti.LinearAlgebra.Matrix.Hermitian.Diagonalization
import TauCeti.NumberTheory.NumberField.CMField.HasseRepresentation
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace

/-!
# Landherr's theorem for hermitian spaces with an adelic frame

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity. Two
hermitian spaces `V = (J, x)` and `W = (J', x')` over `E` with adelic frames of the same signs `s`
(`TauCeti.FramedHermitianSpace`) are isometric over `E`: there is `a ∈ GL_n(E)` with
`a* J a = J'`. Such an isometry gives an element `g ∈ G(s)` carrying the rational vectors of one
space into those of the other.

Comparing the frame of `V` with that of `TauCeti.FramedHermitianSpace.signed` gives an adelic `X`
with `X* J X = diag(s)`, and Landherr's theorem in matrix form
(`NumberField.IsCMField.exists_conjTranspose_mul_mul_eq_diagonal`) gives a rational one.

Over every CM field `E : Type` the same conclusion holds without roots of unity
(`TauCeti.FramedHermitianSpace.exists_star_mul_gram_mul_eq_of_isCMField`). Comparing the frames of
`V` and `W` gives an adelic `X` with `X* J X = J'`; a rational diagonalisation `B* J' B = diag(d)`
(`Matrix.IsHermitian.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal`) turns it into
`(X B)* J (X B) = diag(d)`, and Landherr's theorem in matrix form for nonzero self-adjoint `d`
(`NumberField.IsCMField.exists_conjTranspose_mul_mul_eq_diagonal_of_isSelfAdjoint`) gives a
rational `A` with `A* J A = diag(d) = B* J' B`.

In the first proof, for CM fields in any universe, the roots of unity enter twice: they give the
finite idele `ν` with `conj ν * ν = -1` from which `TauCeti.FramedHermitianSpace.signed` is built
(`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`), and they make `E / E⁺` unramified at
every finite place (`NumberField.IsCMField.isUnramifiedAt_of_isPrimitiveRoot`), which the matrix
form uses to find local norms.

## Main results

* `TauCeti.FramedHermitianSpace.exists_star_mul_gram_mul_eq`: **Landherr's theorem** for spaces
  with an adelic frame of the same signs, over a CM field containing a primitive fourth and a
  primitive seventh root of unity.
* `TauCeti.FramedHermitianSpace.exists_mapsTo_rationalVectors`: for two such spaces `V`, `W` there
  is `g ∈ G(s)` carrying the rational vectors `Λ_V` into `Λ_W`.
* `TauCeti.FramedHermitianSpace.exists_star_mul_gram_mul_eq_of_isCMField` and
  `TauCeti.FramedHermitianSpace.exists_mapsTo_rationalVectors_of_isCMField`: the same over every CM
  field `E : Type`.

## Provenance

Adapted from `New.Space.landherr` in grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/Lib/Adelic/Landherr.lean`, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the field contains a primitive `5040`-th root of unity.

`exists_mapsTo_rationalVectors` is adapted from `New.Space.exists_mapsTo_ratVectors` in
`src/Lib/Weil/Construction/CanonicalTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis (revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

## References

* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  Abh. Math. Sem. Univ. Hamburg 11 (1936), 245–248.
* M. Kirschmer, *Definite quadratic and hermitian forms with small class number*, Habilitation,
  RWTH Aachen University (2016), Theorem 2.4.1: hermitian spaces over a quadratic extension of a
  number field are isometric if and only if they are isometric at every place.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

/-- For two spaces `V`, `W` with adelic frames of the same signs, `x_V x_W⁻¹`, written over
`𝔸_∞ × 𝔸_f`, carries the form of `J_W` to that of `J_V`. -/
private theorem exists_conjTranspose_mul_gram_mul_eq (V W : FramedHermitianSpace E s) :
    ∃ X : Matrix ι ι (InfiniteAdeleRing E × 𝔸ᶠ[E]),
      Xᴴ * V.gram.map (algebraMap E _) * X = W.gram.map (algebraMap E _) := by
  let P₁ : Matrix ι ι (InfiniteAdeleRing E) := ↑(V.frame.1 * W.frame.1⁻¹)
  let P₂ : Matrix ι ι 𝔸ᶠ[E] := ↑(V.frame.2 * W.frame.2⁻¹)
  have h₁ : star P₁ * V.gram.map (algebraMap E _) * P₁ = W.gram.map (algebraMap E _) :=
    Units.star_mul_inv_mul_eq_of_star_mul_mul_eq V.star_mul_gram_mul_fst W.star_mul_gram_mul_fst
  have h₂ : star P₂ * V.gram.map (algebraMap E _) * P₂ = W.gram.map (algebraMap E _) :=
    Units.star_mul_inv_mul_eq_of_star_mul_mul_eq V.star_mul_gram_mul_snd W.star_mul_gram_mul_snd
  refine ⟨of fun i j ↦ (P₁ i j, P₂ i j), ?_⟩
  ext i j : 1
  refine Prod.ext ?_ ?_
  · simpa [Matrix.mul_apply, Prod.fst_sum, star_eq_conjTranspose] using congrFun₂ h₁ i j
  · simpa [Matrix.mul_apply, Prod.snd_sum, star_eq_conjTranspose] using congrFun₂ h₂ i j

/-- **Landherr's theorem for spaces with an adelic frame**, for CM fields with fourth and seventh
roots of unity. Let `E` be a CM field containing a primitive fourth and a primitive seventh root of
unity. Two hermitian spaces `V = (J, x)` and `W = (J', x')` over `E` with adelic frames of the same
signs `s` are isometric over `E`: there is `a ∈ GL_n(E)` with `a* J a = J'`. Over every CM field
`E : Type` this holds without roots of unity, `exists_star_mul_gram_mul_eq_of_isCMField`; this
version is for CM fields in any universe (see the module documentation). -/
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
    have hu : IsUnit (Aᴴ * Y.gram * A) := hA ▸ isUnit_diagonal_intCast_units s
    exact ⟨(isUnit_of_mul_isUnit_right hu).unit, hA⟩
  obtain ⟨a, ha⟩ := h_diag V
  obtain ⟨b, hb⟩ := h_diag W
  exact ⟨a * b⁻¹, Units.star_mul_inv_mul_eq_of_star_mul_mul_eq ha hb⟩

/-- For two hermitian spaces `V`, `W` of the same signs `s` over a CM field containing primitive
fourth and seventh roots of unity, there is `g ∈ G(s)` carrying the rational vectors `Λ_V` into
`Λ_W`. -/
theorem exists_mapsTo_rationalVectors {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (V W : FramedHermitianSpace E s) :
    ∃ g : adelicUnitaryGroup E s,
      Set.MapsTo (g • ·) (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
        W.rationalVectors.range := by
  obtain ⟨a, ha⟩ := exists_star_mul_gram_mul_eq h₄ h₇ W V
  exact exists_mapsTo_rationalVectors_of_star_mul_gram_mul_eq ha

section Type0

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

/-- **Landherr's theorem for spaces with an adelic frame**, over every CM field. Two hermitian
spaces `V = (J, x)` and `W = (J', x')` over a CM field `E` with adelic frames of the same signs `s`
are isometric over `E`: there is `a ∈ GL_n(E)` with `a* J a = J'`. -/
theorem exists_star_mul_gram_mul_eq_of_isCMField (V W : FramedHermitianSpace E s) :
    ∃ a : GL ι E, star (a : Matrix ι ι E) * V.gram * a = W.gram := by
  let R := InfiniteAdeleRing E × 𝔸ᶠ[E]
  obtain ⟨X, hX⟩ := exists_conjTranspose_mul_gram_mul_eq V W
  -- A rational diagonalisation `B* J' B = diag(d)` of `J'`.
  obtain ⟨θ, hθ, hθ0⟩ := IsCMField.exists_complexConj_eq_neg_ne_zero (E := E)
  have hstar : ∃ z : E, star z ≠ z := ⟨θ, by
    rw [IsCMField.star_eq_complexConj, hθ, ne_eq, neg_eq_iff_add_eq_zero, ← two_mul]
    exact mul_ne_zero two_ne_zero hθ0⟩
  obtain ⟨B, hB, d, hBd⟩ := W.isHermitian_gram.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal
    hstar
  have hdu : IsUnit (diagonal d) := hBd ▸ (hB.star.mul W.isUnit_gram).mul hB
  have hd (i : ι) : d i ≠ 0 := ((Pi.isUnit_iff.1 (isUnit_diagonal.1 hdu)) i).ne_zero
  have hd_star (i : ι) : star (d i) = d i := by
    have h := congrFun₂ (congrArg conjTranspose hBd) i i
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, W.isHermitian_gram.eq,
      ← Matrix.mul_assoc, conjTranspose_apply, hBd, diagonal_apply_eq] at h
    exact h.symm
  -- `X B` carries `J` to `diag(d)` over the adeles, hence `A` does over `E`.
  have hBd' : (B.map (algebraMap E R))ᴴ * W.gram.map (algebraMap E R) * B.map (algebraMap E R) =
      diagonal fun i ↦ algebraMap E R (d i) := by
    rw [← conjTranspose_map _ algebraMap_star_comm, ← Matrix.map_mul, ← Matrix.map_mul, hBd,
      diagonal_map (map_zero _)]
  obtain ⟨A, hA⟩ := IsCMField.exists_conjTranspose_mul_mul_eq_diagonal_of_isSelfAdjoint hd_star hd
    (J := V.gram) (X := X * B.map (algebraMap E R)) (by
      rw [← hBd', ← hX, conjTranspose_mul]
      simp only [Matrix.mul_assoc])
  have hA' : IsUnit A := isUnit_of_mul_isUnit_right (hA ▸ hdu)
  rw [← star_eq_conjTranspose] at hA hBd
  exact ⟨hA'.unit * hB.unit⁻¹, Units.star_mul_inv_mul_eq_of_star_mul_mul_eq hA hBd⟩

/-- For two hermitian spaces `V`, `W` of the same signs `s` over a CM field, there is `g ∈ G(s)`
carrying the rational vectors `Λ_V` into `Λ_W`. -/
theorem exists_mapsTo_rationalVectors_of_isCMField (V W : FramedHermitianSpace E s) :
    ∃ g : adelicUnitaryGroup E s,
      Set.MapsTo (g • ·) (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
        W.rationalVectors.range := by
  obtain ⟨a, ha⟩ := exists_star_mul_gram_mul_eq_of_isCMField W V
  exact exists_mapsTo_rationalVectors_of_star_mul_gram_mul_eq ha

end Type0

end TauCeti.FramedHermitianSpace
