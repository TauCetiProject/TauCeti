/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Transport
import TauCeti.NumberTheory.NumberField.CMField.Landherr

/-!
# Landherr's theorem for hermitian spaces with an adelic frame

Let `E` be a CM field. Two hermitian spaces `V = (J, x)` and `W = (J', x')` over `E` with adelic
frames of the same signs `s` (`TauCeti.FramedHermitianSpace`) are isometric over `E`: there is
`a ∈ GL_n(E)` with `a* J a = J'`. Such an isometry gives an element `g ∈ G(s)` carrying the
rational vectors of one space into those of the other.

Comparing the frames of `V` and `W` gives an adelic `X` with `X* J X = J'`, and Landherr's theorem
in matrix form (`NumberField.IsCMField.exists_conjTranspose_mul_mul_eq`) gives a rational one.

## Main results

* `TauCeti.FramedHermitianSpace.exists_star_mul_gram_mul_eq`: **Landherr's theorem** for spaces
  with an adelic frame of the same signs.
* `TauCeti.FramedHermitianSpace.exists_mapsTo_rationalVectors`: for two such spaces `V`, `W` there
  is `g ∈ G(s)` carrying the rational vectors `Λ_V` into `Λ_W`.

## Provenance

Adapted from `New.Space.landherr` in grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/Lib/Adelic/Landherr.lean`, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the field contains a primitive `5040`-th root of unity.

`exists_mapsTo_rationalVectors` is adapted from
`New.Space.exists_mapsTo_ratVectors` in `src/Lib/Weil/Construction/CanonicalTheta.lean` of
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

/-- **Landherr's theorem for spaces with an adelic frame.** Two hermitian spaces `V = (J, x)` and
`W = (J', x')` over a CM field `E` with adelic frames of the same signs `s` are isometric over `E`:
there is `a ∈ GL_n(E)` with `a* J a = J'`. -/
theorem exists_star_mul_gram_mul_eq (V W : FramedHermitianSpace E s) :
    ∃ a : GL ι E, star (a : Matrix ι ι E) * V.gram * a = W.gram := by
  obtain ⟨X, hX⟩ := exists_conjTranspose_mul_gram_mul_eq V W
  obtain ⟨A, hA⟩ := IsCMField.exists_conjTranspose_mul_mul_eq W.isHermitian_gram W.isUnit_gram hX
  have hA' : IsUnit A := isUnit_of_mul_isUnit_right (hA ▸ W.isUnit_gram)
  refine ⟨hA'.unit, ?_⟩
  rw [IsUnit.unit_spec, star_eq_conjTranspose]
  exact hA

/-- For two hermitian spaces `V`, `W` of the same signs `s` over a CM field, there is `g ∈ G(s)`
carrying the rational vectors `Λ_V` into `Λ_W`. -/
theorem exists_mapsTo_rationalVectors (V W : FramedHermitianSpace E s) :
    ∃ g : adelicUnitaryGroup E s,
      Set.MapsTo (g • ·) (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
        W.rationalVectors.range := by
  obtain ⟨a, ha⟩ := exists_star_mul_gram_mul_eq W V
  exact exists_mapsTo_rationalVectors_of_star_mul_gram_mul_eq ha

end TauCeti.FramedHermitianSpace
