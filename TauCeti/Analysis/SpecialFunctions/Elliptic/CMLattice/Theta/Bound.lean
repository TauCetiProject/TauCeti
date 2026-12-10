/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Finite

/-!
# Uniform bounds for translated theta functions of CM lattices

The translated theta function `PeriodPair.translatedTheta L t` of a period pair `L` and a point
`t ∈ ℂ` is the normalised twisted translate of the reduced sigma function `L.reducedSigma` by `t`.
Using its invariance under changes of period basis and lattice translates of `t` and its
uniform bound over the torsion points of finitely many lattices
(`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le_of_finite`, in
`Weierstrass/TranslatedTheta/Basic.lean`), this file shows that at a CM point it depends only on the
lattice, and proves a uniform archimedean bound over all normalised CM lattices for a fixed
discriminant `-d` with `d ≡ 7 mod 8`.

## Main results

* `PeriodPair.IsCMPoint.translatedTheta_eq_of_lattice_eq`: for `d ≡ 7 mod 8`, the translated theta
  function at a CM point depends only on the underlying lattice.
* `PeriodPair.exists_norm_twistedTranslate_translatedTheta_le_of_leftOrder_eq` and
  `PeriodPair.exists_norm_twistedTranslate_translatedTheta_le`: for `d ≡ 7 mod 8` (and fixed
  multiplier order `ℤ[ω]`, or `d` squarefree), the values
  `‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0‖` are bounded
  uniformly in the normalised CM lattice `(L, t, a₁)` and in `u ∈ ℂ`.

## Provenance

`PeriodPair.IsCMPoint.translatedTheta_eq_of_lattice_eq` and
`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le` are adapted from
`New.CMLattice.theta_eq_of_latticeModule_eq` and
`New.CMLattice.exists_norm_twistedTranslate_theta_le` (file `grh/src/Lib/CM/FiniteLattices.lean`)
in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The fixed-order bound without squarefreeness is stated in greater generality
here.
-/

public noncomputable section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace PeriodPair

/-- For `d ≡ 7 mod 8`, the translated theta function at a CM point depends only on the underlying
lattice: the CM point is unique modulo the lattice (`PeriodPair.IsCMPoint.sub_mem_lattice`). -/
theorem IsCMPoint.translatedTheta_eq_of_lattice_eq {d : ℕ} (hd : d % 8 = 7)
    {L L' : PeriodPair} {t t' : ℂ} (h : L.IsCMPoint d t) (h' : L'.IsCMPoint d t')
    (hL : L.lattice = L'.lattice) : L.translatedTheta t = L'.translatedTheta t' :=
  translatedTheta_eq_of_lattice_eq_of_sub_mem hL (h.sub_mem_lattice hd (h'.of_lattice_eq hL.symm))

/-! ### Uniform archimedean bounds -/

/-- **Uniform bound for CM lattices of a fixed multiplier order.** For `d ≡ 7 mod 8`, the values
`‖(T_u (L.translatedTheta t))(0)‖` are bounded uniformly over all normalised CM lattices
`(L, t, a₁)` whose multiplier order is the quadratic order of discriminant `-d` and all `u ∈ ℂ`. -/
theorem exists_norm_twistedTranslate_translatedTheta_le_of_leftOrder_eq {d : ℕ} (hd : d % 8 = 7)
    {hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1} :
    ∃ M : ℝ, ∀ (L : PeriodPair) (t a₁ : ℂ), L.IsCMLattice d t a₁ →
      L.lattice.leftOrder = TauCeti.QuadraticOrder.complexOrder (-d)
        (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hD →
      ∀ u : ℂ, ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u
        (L.translatedTheta t) 0‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_twistedTranslate_translatedTheta_le_of_finite
    (finite_lattices_isCMLattice_of_leftOrder_eq hd (hD := hD)) two_ne_zero
  exact ⟨M, fun L t a₁ hL hord u ↦
    hM L t ⟨L, t, a₁, hL, rfl, hord⟩ (by simpa using hL.isNormalizedPointed.two_mul_mem) u⟩

/-- **Uniform bound for CM lattices.** For squarefree `d ≡ 7 mod 8`, the values
`‖(T_u (L.translatedTheta t))(0)‖` are bounded uniformly over all normalised CM lattices
`(L, t, a₁)` and all `u ∈ ℂ`. -/
theorem exists_norm_twistedTranslate_translatedTheta_le {d : ℕ} (hd : d % 8 = 7)
    (hs : Squarefree d) :
    ∃ M : ℝ, ∀ (L : PeriodPair) (t a₁ : ℂ), L.IsCMLattice d t a₁ →
      ∀ u : ℂ, ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u
        (L.translatedTheta t) 0‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_twistedTranslate_translatedTheta_le_of_finite
    (finite_lattices_isCMLattice hd hs) two_ne_zero
  exact ⟨M, fun L t a₁ hL u ↦
    hM L t ⟨L, t, a₁, hL, rfl⟩ (by simpa using hL.isNormalizedPointed.two_mul_mem) u⟩

end PeriodPair
