/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# Laurent `q`-expansions with rational coefficients

Let `f` be a function on the upper half-plane whose Laurent `q`-expansion
`TauCeti.UpperHalfPlane.laurentQExpansion h f` in `q = exp (2 π i τ / h)` has rational
coefficients. Its *rational Laurent expansion* `TauCeti.UpperHalfPlane.ratLaurentQExpansion h f`
is the Laurent series over `ℚ` with the same coefficients. The period `h` is an arbitrary real
number, so this applies at a cusp of any width.

Functions whose cusp functions are meromorphic at `0` and whose expansions have rational
coefficients are closed under sums, negatives and products, and on them the rational expansion is
additive and multiplicative. If moreover `h > 0` and the functions are holomorphic with period `h`,
then they are determined by their rational expansions.

## Main definitions

* `TauCeti.UpperHalfPlane.ratLaurentQExpansion h f`: the rational Laurent expansion.

## Main results

* `TauCeti.UpperHalfPlane.mapRingHom_ratLaurentQExpansion`,
  `TauCeti.UpperHalfPlane.coeff_ratLaurentQExpansion`: when the Laurent expansion has rational
  coefficients, it is the image of the rational expansion.
  `TauCeti.UpperHalfPlane.ratLaurentQExpansion_eq_of_mapRingHom_eq` is the converse: a rational
  series mapping to the Laurent expansion is the rational expansion.
* `TauCeti.UpperHalfPlane.mapRingHom_ratLaurentQExpansion_of_analyticAt`,
  `TauCeti.UpperHalfPlane.mapRingHom_ratLaurentQExpansion_of_isBoundedAtImInfty`: comparison with
  Mathlib's `q`-expansion, when the cusp function is analytic at `0`.
* `TauCeti.UpperHalfPlane.coeff_laurentQExpansion_add_mem_range`,
  `TauCeti.UpperHalfPlane.coeff_laurentQExpansion_neg_mem_range`,
  `TauCeti.UpperHalfPlane.coeff_laurentQExpansion_mul_mem_range`: sums, negatives and products of
  functions with rational expansions have rational expansions.
* `TauCeti.UpperHalfPlane.ratLaurentQExpansion_add`,
  `TauCeti.UpperHalfPlane.ratLaurentQExpansion_neg`,
  `TauCeti.UpperHalfPlane.ratLaurentQExpansion_sub`,
  `TauCeti.UpperHalfPlane.ratLaurentQExpansion_mul`: the rational expansion respects the ring
  operations.
* `TauCeti.UpperHalfPlane.eq_of_ratLaurentQExpansion_eq`: a holomorphic function is determined by
  its rational expansion.
-/

public noncomputable section

open UpperHalfPlane Function
open scoped Manifold

namespace TauCeti.UpperHalfPlane

variable {h : ℝ} {f g : ℍ → ℂ}

/-! ### The rational expansion -/

/-- The *rational Laurent expansion* at period `h`: the coefficientwise lift to `ℚ((q))` of the
formal Laurent series `TauCeti.UpperHalfPlane.laurentQExpansion h f` in `q = exp (2 π i τ / h)`,
when its coefficients are rational (`TauCeti.UpperHalfPlane.mapRingHom_ratLaurentQExpansion`), and
a junk value when it has an irrational coefficient. It is an expansion of the function `f` itself
when `h > 0`, `f` has period `h` and its cusp function is meromorphic at `0`. -/
def ratLaurentQExpansion (h : ℝ) (f : ℍ → ℂ) : LaurentSeries ℚ :=
  Function.invFun (HahnSeries.mapRingHom (algebraMap ℚ ℂ) : LaurentSeries ℚ →+* LaurentSeries ℂ)
    (laurentQExpansion h f)

/-- **The rational expansion.** When the Laurent expansion of `f` at period `h` has rational
coefficients, it is the image of the rational Laurent expansion. -/
@[simp]
theorem mapRingHom_ratLaurentQExpansion
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range) :
    HahnSeries.mapRingHom (algebraMap ℚ ℂ) (ratLaurentQExpansion h f) = laurentQExpansion h f :=
  Function.invFun_eq <| RingHom.mem_fieldRange.mp <|
    (HahnSeries.mem_fieldRange_mapRingHom_iff _).mpr hf

/-- A rational Laurent series that maps to the Laurent expansion of `f` at period `h` is the
rational expansion of `f`. -/
theorem ratLaurentQExpansion_eq_of_mapRingHom_eq {φ : LaurentSeries ℚ}
    (hφ : HahnSeries.mapRingHom (algebraMap ℚ ℂ) φ = laurentQExpansion h f) :
    ratLaurentQExpansion h f = φ := by
  rw [ratLaurentQExpansion, ← hφ]
  exact Function.leftInverse_invFun
    (HahnSeries.mapRingHom_injective (algebraMap ℚ ℂ).injective) φ

/-- When the Laurent expansion of `f` at period `h` has rational coefficients, they are the
coefficients of the rational expansion. -/
@[simp]
theorem coeff_ratLaurentQExpansion
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range) (n : ℤ) :
    ((ratLaurentQExpansion h f).coeff n : ℂ) = (laurentQExpansion h f).coeff n := by
  rw [← mapRingHom_ratLaurentQExpansion hf, HahnSeries.coeff_mapRingHom, eq_ratCast]

/-- When the cusp function of `f` at period `h` is analytic at `0` and the expansion of `f` has
rational coefficients, the rational expansion maps to Mathlib's `q`-expansion. -/
theorem mapRingHom_ratLaurentQExpansion_of_analyticAt
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hf₀ : AnalyticAt ℂ (cuspFunction h f) 0) :
    HahnSeries.mapRingHom (algebraMap ℚ ℂ) (ratLaurentQExpansion h f) =
      (qExpansion h f : LaurentSeries ℂ) := by
  rw [mapRingHom_ratLaurentQExpansion hf, laurentQExpansion_of_analyticAt hf₀]

/-- When `f` is holomorphic, has period `h > 0`, is bounded at `i∞` and has an expansion with
rational coefficients, the rational expansion maps to Mathlib's `q`-expansion. -/
theorem mapRingHom_ratLaurentQExpansion_of_isBoundedAtImInfty (hh : 0 < h)
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hper : Periodic (f ∘ ofComplex) h) (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    HahnSeries.mapRingHom (algebraMap ℚ ℂ) (ratLaurentQExpansion h f) =
      (qExpansion h f : LaurentSeries ℂ) :=
  mapRingHom_ratLaurentQExpansion_of_analyticAt hf
    (analyticAt_cuspFunction_zero hh hper hhol hbdd)

/-! ### Constants -/

/-- The rational expansion of a rational constant is the constant Laurent series. -/
@[simp]
theorem ratLaurentQExpansion_ratCast (h : ℝ) (q : ℚ) :
    ratLaurentQExpansion h (fun _ ↦ (q : ℂ)) = HahnSeries.C q :=
  ratLaurentQExpansion_eq_of_mapRingHom_eq <| by
    rw [HahnSeries.mapRingHom_apply, HahnSeries.map_C, laurentQExpansion_const, eq_ratCast]

/-- The rational expansion of `0` is `0`. -/
@[simp]
theorem ratLaurentQExpansion_zero (h : ℝ) : ratLaurentQExpansion h (0 : ℍ → ℂ) = 0 :=
  ratLaurentQExpansion_eq_of_mapRingHom_eq <| by rw [map_zero, laurentQExpansion_zero]

/-- The rational expansion of `1` is `1`. -/
@[simp]
theorem ratLaurentQExpansion_one (h : ℝ) : ratLaurentQExpansion h (1 : ℍ → ℂ) = 1 :=
  ratLaurentQExpansion_eq_of_mapRingHom_eq <| by rw [map_one, laurentQExpansion_one]

/-! ### Ring operations -/

/-- If the cusp functions of `f` and `g` at period `h` are meromorphic at `0` and their expansions
have rational coefficients, so does the expansion of `f + g`. -/
theorem coeff_laurentQExpansion_add_mem_range
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hg : ∀ n, (laurentQExpansion h g).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hfm : MeromorphicAt (cuspFunction h f) 0) (hgm : MeromorphicAt (cuspFunction h g) 0)
    (n : ℤ) : (laurentQExpansion h (f + g)).coeff n ∈ (algebraMap ℚ ℂ).range := by
  rw [laurentQExpansion_add hfm hgm, HahnSeries.coeff_add]
  exact add_mem (hf n) (hg n)

/-- If the cusp function of `f` at period `h` is meromorphic at `0` and the expansion of `f` has
rational coefficients, so does the expansion of `-f`. -/
theorem coeff_laurentQExpansion_neg_mem_range
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hfm : MeromorphicAt (cuspFunction h f) 0) (n : ℤ) :
    (laurentQExpansion h (-f)).coeff n ∈ (algebraMap ℚ ℂ).range := by
  rw [laurentQExpansion_neg hfm, HahnSeries.coeff_neg]
  exact neg_mem (hf n)

/-- If the cusp functions of `f` and `g` at period `h` are meromorphic at `0` and their expansions
have rational coefficients, so does the expansion of `f * g`. -/
theorem coeff_laurentQExpansion_mul_mem_range
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hg : ∀ n, (laurentQExpansion h g).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hfm : MeromorphicAt (cuspFunction h f) 0) (hgm : MeromorphicAt (cuspFunction h g) 0)
    (n : ℤ) : (laurentQExpansion h (f * g)).coeff n ∈ (algebraMap ℚ ℂ).range := by
  revert n
  rw [← HahnSeries.mem_fieldRange_mapRingHom_iff, laurentQExpansion_mul hfm hgm]
  exact mul_mem ((HahnSeries.mem_fieldRange_mapRingHom_iff _).mpr hf)
    ((HahnSeries.mem_fieldRange_mapRingHom_iff _).mpr hg)

/-- The rational expansion is additive on functions whose cusp functions at period `h` are
meromorphic at `0` and whose expansions have rational coefficients. -/
theorem ratLaurentQExpansion_add
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hg : ∀ n, (laurentQExpansion h g).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hfm : MeromorphicAt (cuspFunction h f) 0) (hgm : MeromorphicAt (cuspFunction h g) 0) :
    ratLaurentQExpansion h (f + g) = ratLaurentQExpansion h f + ratLaurentQExpansion h g :=
  ratLaurentQExpansion_eq_of_mapRingHom_eq <| by
    rw [map_add, mapRingHom_ratLaurentQExpansion hf, mapRingHom_ratLaurentQExpansion hg,
      laurentQExpansion_add hfm hgm]

/-- The rational expansion commutes with negation on functions whose cusp function at period `h`
is meromorphic at `0` and whose expansion has rational coefficients. -/
theorem ratLaurentQExpansion_neg
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hfm : MeromorphicAt (cuspFunction h f) 0) :
    ratLaurentQExpansion h (-f) = -ratLaurentQExpansion h f :=
  ratLaurentQExpansion_eq_of_mapRingHom_eq <| by
    rw [map_neg, mapRingHom_ratLaurentQExpansion hf, laurentQExpansion_neg hfm]

/-- The rational expansion commutes with subtraction on functions whose cusp functions at period
`h` are meromorphic at `0` and whose expansions have rational coefficients. -/
theorem ratLaurentQExpansion_sub
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hg : ∀ n, (laurentQExpansion h g).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hfm : MeromorphicAt (cuspFunction h f) 0) (hgm : MeromorphicAt (cuspFunction h g) 0) :
    ratLaurentQExpansion h (f - g) = ratLaurentQExpansion h f - ratLaurentQExpansion h g :=
  ratLaurentQExpansion_eq_of_mapRingHom_eq <| by
    rw [map_sub, mapRingHom_ratLaurentQExpansion hf, mapRingHom_ratLaurentQExpansion hg,
      laurentQExpansion_sub hfm hgm]

/-- The rational expansion is multiplicative on functions whose cusp functions at period `h` are
meromorphic at `0` and whose expansions have rational coefficients. -/
theorem ratLaurentQExpansion_mul
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hg : ∀ n, (laurentQExpansion h g).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hfm : MeromorphicAt (cuspFunction h f) 0) (hgm : MeromorphicAt (cuspFunction h g) 0) :
    ratLaurentQExpansion h (f * g) = ratLaurentQExpansion h f * ratLaurentQExpansion h g :=
  ratLaurentQExpansion_eq_of_mapRingHom_eq <| by
    rw [map_mul, mapRingHom_ratLaurentQExpansion hf, mapRingHom_ratLaurentQExpansion hg,
      laurentQExpansion_mul hfm hgm]

/-! ### Injectivity -/

/-- **Functions are determined by their rational expansions.** Two holomorphic functions of
period `h > 0`, with cusp functions meromorphic at `0` and expansions with rational coefficients,
that have the same rational expansion are equal. -/
theorem eq_of_ratLaurentQExpansion_eq (hh : 0 < h)
    (hf : ∀ n, (laurentQExpansion h f).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hg : ∀ n, (laurentQExpansion h g).coeff n ∈ (algebraMap ℚ ℂ).range)
    (hfper : Periodic (f ∘ ofComplex) h) (hgper : Periodic (g ∘ ofComplex) h)
    (hfm : MeromorphicAt (cuspFunction h f) 0) (hgm : MeromorphicAt (cuspFunction h g) 0)
    (hfhol : MDiff f) (hghol : MDiff g)
    (hfg : ratLaurentQExpansion h f = ratLaurentQExpansion h g) : f = g :=
  eq_of_laurentQExpansion_eq hh hfper hgper hfm hgm hfhol hghol
    (by rw [← mapRingHom_ratLaurentQExpansion hf, ← mapRingHom_ratLaurentQExpansion hg, hfg])

end TauCeti.UpperHalfPlane
