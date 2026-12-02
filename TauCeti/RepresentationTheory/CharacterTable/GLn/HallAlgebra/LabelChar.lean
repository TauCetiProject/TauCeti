/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau

/-!
# Green's characters `Ξ_c` attached to polynomials

Let `k` be a finite field, `K` a field extension of `k` and `T : MulChar K ℂ` a multiplicative
character. The **label character** `Ξ_c ∈ HallAlgebra k` of a polynomial `c ∈ k[X]` is the product,
under parabolic induction, of Green's cuspidal functions `τ_P` (`TauCeti.HallAlgebra.greenTau`) over
the monic irreducible factors `P` of `c`, counted with multiplicity; `Ξ_0 = 0`. Since `τ_P` lives
in dimension `deg P`, the function `Ξ_c` lives in dimension `deg c`.

## Main definitions

* `TauCeti.HallAlgebra.labelChar`: the monoid homomorphism `c ↦ Ξ_c` from `k[X]` to `HallAlgebra k`.

## Main results

* `TauCeti.HallAlgebra.labelChar_eq_greenTau`: for monic irreducible `P`, `Ξ_P = τ_P`.
* `TauCeti.HallAlgebra.labelChar_zero`, `TauCeti.HallAlgebra.labelChar_apply_of_ne_zero`:
  unfolding of `Ξ_c` for `c = 0` and `c ≠ 0`.
* `TauCeti.HallAlgebra.rankPart_greenTau`: `τ_P` is supported on the classes of dimension `deg P`.
* `TauCeti.HallAlgebra.rankPart_labelChar`: `Ξ_c` is supported on the classes of dimension
  `deg c`.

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
/-- Green's character `Ξ_c` of a polynomial `c ∈ k[X]`: the product in `HallAlgebra k` of
`greenTau T P` over the monic irreducible factors `P` of `c` with multiplicity, and `0` for
`c = 0`. -/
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
theorem labelChar_apply_of_ne_zero {c : k[X]} (hc : c ≠ 0) :
    labelChar T c = ((normalizedFactors c).map (greenTau T)).prod :=
  by simp [labelChar, hc]

@[simp]
theorem labelChar_zero : labelChar T (0 : k[X]) = 0 :=
  by simp [labelChar]

/-- For a monic irreducible `P`, the label character `Ξ_P` is Green's function `τ_P`. -/
@[simp]
theorem labelChar_eq_greenTau {P : k[X]} (hP : Irreducible P) (hP_monic : P.Monic) :
    labelChar T P = greenTau T P := by
  classical
  simp [labelChar_apply_of_ne_zero T hP.ne_zero, normalizedFactors_irreducible hP,
    hP_monic.normalize_eq_self]

/-- Green's function `τ_P` is supported on the classes of dimension `deg P`. -/
theorem rankPart_greenTau (P : k[X]) : rankPart P.natDegree (greenTau T P) = greenTau T P :=
  (rankPart_eq_self_iff _ _).mpr fun _ hc ↦ greenTau_eq_zero_of_dim_ne T P hc

/-- Green's character `Ξ_c` of a polynomial `c` is supported on the classes of dimension
`deg c`. -/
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
      simpa [rankPart_greenTau, ih] using
        rankPart_mul_rankPart a.natDegree (s.map natDegree).sum (greenTau T a)
          ((s.map (greenTau T)).prod)
  rw [labelChar_apply_of_ne_zero T hc, ← sum_natDegree_normalizedFactors c]
  exact h_prod _

end TauCeti.HallAlgebra
