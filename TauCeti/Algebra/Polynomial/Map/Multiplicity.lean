/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Multiplicities of irreducible factors under coefficient maps

Let `f : K →+* L` be a ring homomorphism from a field to a domain, and let a prime `q` over `L`
divide the image of an irreducible `p` over `K` with multiplicity `e`. Then the multiplicity of `q`
in the image of any polynomial `g` is `e` times the multiplicity of `p` in `g`
(`Polynomial.multiplicity_map_of_dvd_map`); over a field `L` every irreducible `q` is prime. This
is Mathlib's `multiplicity_map_eq_mul` for the coefficient map, whose hypothesis holds because `q`
divides the image of a polynomial `x` only if `p ∣ x`: otherwise `p` and `x` are coprime, and so
are their images.

For a linear factor `X - C a` and an injective coefficient map between commutative rings, the
multiplicity does not change (`Polynomial.multiplicity_X_sub_C_map`). In particular, along a
scalar tower `R → K → L` of domains with `K → L` injective, a point of `K` has the same multiplicity
as a root of `P ∈ R[X]` in `L` as in `K` (`Polynomial.count_aroots_algebraMap`).
-/

public section

namespace Polynomial

/-- **Multiplicities under a coefficient map.** Let `f : K →+* L` be a ring homomorphism from a
field to a domain. If a prime `q` over `L` divides the image of an irreducible `p` over `K`, then
the multiplicity of `q` in the image of any polynomial `g` is the multiplicity of `p` in `g` times
that of `q` in the image of `p`. -/
theorem multiplicity_map_of_dvd_map {K L : Type*} [Field K] [CommRing L] [IsDomain L]
    (f : K →+* L) {p : K[X]} {q : L[X]} (hp : Irreducible p) (hq : Prime q) (hqp : q ∣ p.map f)
    (g : K[X]) :
    multiplicity q (g.map f) = multiplicity p g * multiplicity q (p.map f) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp only [Polynomial.map_zero, multiplicity_zero_right, zero_mul]
  -- If `p ∤ x`, then `p` and `x` are coprime, so are their images, and `q` divides only the
  -- first; so `q` divides the image of `x` only if `p ∣ x`.
  have hdvd (x : K[X]) (hx : q ∣ mapRingHom f x) : p ∣ x := by
    by_contra hpx
    exact hq.not_isUnit (((hp.coprime_iff_not_dvd.2 hpx).map (mapRingHom f)).isUnit_of_dvd' hqp hx)
  rw [mul_comm]
  simpa only [MonoidHom.coe_ofClass, coe_mapRingHom] using multiplicity_map_eq_mul hq
    (.of_not_isUnit hp.not_isUnit hg) (mapRingHom f : K[X] →* L[X]) hdvd

/-- **Root multiplicities along a scalar tower.** If `R → K → L` is a scalar tower of commutative
rings with `K` and `L` domains and `K → L` injective, then a point of `K` is a root of `P ∈ R[X]` in
`L` with the same multiplicity as in `K`. -/
theorem count_aroots_algebraMap {R K L : Type*} [CommRing R] [CommRing K] [IsDomain K]
    [CommRing L] [IsDomain L] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [FaithfulSMul K L] [DecidableEq K] [DecidableEq L] (P : R[X]) (x : K) :
    (P.aroots L).count (algebraMap K L x) = (P.aroots K).count x := by
  rw [aroots_def, aroots_def, count_roots, count_roots, IsScalarTower.algebraMap_eq R K L,
    ← map_map, ← eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective K L)]

end Polynomial
