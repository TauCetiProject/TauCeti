/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic

/-!
# Green's class functions `Ξ_c` attached to polynomials

Let `k` be a finite field, `K` a field extension of `k` and `T : MulChar K ℂ` a multiplicative
character. **Green's class function** `Ξ_c ∈ HallAlgebra k` of a polynomial `c ∈ k[X]` is the
product, under parabolic induction, of Green's cuspidal functions `τ_P`
(`TauCeti.HallAlgebra.greenTau`) over the monic irreducible factors `P` of `c`, counted with
multiplicity, with `Ξ_0 = 0`. This is meaningful when `K` is algebraically closed so that each
`τ_P` is well defined (`TauCeti.HallAlgebra.greenTau_eq`). When in addition `T` is injective on
`Kˣ` and `c` is a label (a monic squarefree polynomial with nonzero constant term), the
restriction of `Ξ_c` to `GL_{deg c}(k)` is an irreducible character. Since `τ_P` lives in
dimension `deg P`, the function `Ξ_c` lives in dimension `deg c`.

## Main definitions

* `TauCeti.HallAlgebra.labelChar`: the monoid homomorphism `c ↦ Ξ_c` from `k[X]` to `HallAlgebra k`.

## Main results

* `TauCeti.HallAlgebra.labelChar_apply_of_ne_zero`, `TauCeti.HallAlgebra.labelChar_zero`:
  unfolding of `Ξ_c` for `c ≠ 0` and `c = 0`.
* `TauCeti.HallAlgebra.labelChar_C`, `TauCeti.HallAlgebra.labelChar_C_mul`,
  `TauCeti.HallAlgebra.labelChar_normalize`: `Ξ_c` sends nonzero constants to `1` and is invariant
  under nonzero scalar multiples and normalization.
* `TauCeti.HallAlgebra.labelChar_eq_greenTau`: for monic irreducible `P`, `Ξ_P = τ_P`.
* `TauCeti.HallAlgebra.rankPart_labelChar`, `TauCeti.HallAlgebra.labelChar_eq_zero_of_dim_ne`:
  `Ξ_c` is supported on the classes of dimension `deg c` and vanishes off that dimension.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/TauFunctions.lean` and
  `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.labelChar`, `New.labelChar_eq_greenTau`, and `New.rankPart_labelChar`, the last generalised
  from labels to arbitrary polynomials.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace TauCeti.HallAlgebra

open TauCeti.SimilarityClass

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]

open scoped Classical in
/-- Green's class function `Ξ_c` of a polynomial `c ∈ k[X]`: the product in `HallAlgebra k` of
`greenTau T P` over the monic irreducible factors `P` of `c` with multiplicity, and `0` for
`c = 0`. Meaningful when `K` is algebraically closed (so each `τ_P` is well defined by
`greenTau_eq`); when `T` is also injective on `Kˣ` and `c` is a label (monic, squarefree, with
nonzero constant term), its restriction to `GL_{deg c}(k)` is an irreducible character. -/
noncomputable def labelChar (T : MulChar K ℂ) : k[X] →* HallAlgebra k where
  toFun c := if c = 0 then 0 else ((normalizedFactors c).map (greenTau T)).prod
  map_one' := by simp
  map_mul' c d := by
    by_cases hc : c = 0
    · simp [hc]
    by_cases hd : d = 0
    · simp [hd]
    simp [hc, hd, normalizedFactors_mul hc hd]

variable (T : MulChar K ℂ)

open scoped Classical in
/-- For `c ≠ 0`, `Ξ_c` is the product of `τ_P` over `normalizedFactors c`. -/
theorem labelChar_apply_of_ne_zero {c : k[X]} (hc : c ≠ 0) :
    labelChar T c = ((normalizedFactors c).map (greenTau T)).prod :=
  by simp [labelChar, hc]

/-- For `c = 0`, `Ξ_0 = 0`. -/
@[simp]
theorem labelChar_zero : labelChar T (0 : k[X]) = 0 :=
  by simp [labelChar]

/-- On a nonzero constant polynomial, `Ξ_{C a} = 1`. -/
@[simp]
theorem labelChar_C {a : k} (ha : a ≠ 0) : labelChar T (C a) = 1 := by
  classical
  have h : IsUnit (C a) := isUnit_C.mpr ha.isUnit
  simp [labelChar_apply_of_ne_zero T h.ne_zero, normalizedFactors_of_isUnit h]

/-- Scaling a polynomial by a nonzero constant does not change `Ξ_c`. -/
theorem labelChar_C_mul {a : k} (ha : a ≠ 0) (c : k[X]) :
    labelChar T (C a * c) = labelChar T c := by
  rw [map_mul, labelChar_C T ha, one_mul]

/-- Normalizing a polynomial does not change `Ξ_c`. -/
@[simp]
theorem labelChar_normalize [DecidableEq k] (c : k[X]) :
    labelChar T (normalize c) = labelChar T c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [normalize_apply, Polynomial.coe_normUnit, mul_comm, labelChar_C_mul T (by simp [hc])]

/-- For a monic irreducible `P`, Green's class function `Ξ_P` equals `τ_P`. -/
@[simp]
theorem labelChar_eq_greenTau {P : k[X]} (hP : Irreducible P) (hP_monic : P.Monic) :
    labelChar T P = greenTau T P := by
  classical
  simp [labelChar_apply_of_ne_zero T hP.ne_zero, normalizedFactors_irreducible hP,
    hP_monic.normalize_eq_self]

/-- Green's class function `Ξ_c` of a polynomial `c` is supported on the classes of dimension
`deg c`. -/
@[simp]
theorem rankPart_labelChar (c : k[X]) : rankPart c.natDegree (labelChar T c) = labelChar T c := by
  classical
  obtain rfl | hc := eq_or_ne c 0
  · simp
  have h_prod (s : Multiset k[X]) :
      rankPart (s.map natDegree).sum ((s.map (greenTau T)).prod) = (s.map (greenTau T)).prod := by
    induction s using Multiset.induction with
    | empty =>
      simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero]
      rw [one_eq_rankPart, rankPart_rankPart_self]
    | cons a s ih =>
      simpa [rankPart_greenTau_self, ih] using
        rankPart_mul_rankPart a.natDegree (s.map natDegree).sum (greenTau T a)
          ((s.map (greenTau T)).prod)
  rw [labelChar_apply_of_ne_zero T hc, ← sum_natDegree_normalizedFactors c]
  exact h_prod _

/-- Green's class function `Ξ_c` vanishes on classes whose dimension differs from `deg c`. -/
@[simp]
theorem labelChar_eq_zero_of_dim_ne (c : k[X]) {x : SimilarityClass k}
    (hx : x.dim ≠ c.natDegree) : labelChar T c x = 0 :=
  (rankPart_eq_self_iff _ _).mp (rankPart_labelChar T c) x hx

end TauCeti.HallAlgebra
