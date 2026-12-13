/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.RootLocation

/-!
# Irreducibility from a single root outside the open unit disc

Let `f` be monic over a commutative semiring without zero divisors and let `φ : R →+* K` map
its coefficients into a seminormed commutative domain. Suppose `f.map φ` splits and every
divisor of `f.coeff 0` maps to an element of norm at least one.

For every nonconstant monic factor `g` of `f`, the polynomial `g.map φ` also splits and its
constant coefficient has norm at least one. Applying `Polynomial.Monic.exists_mem_roots_one_le_norm`
to this mapped factor gives a root of `g.map φ` of norm at least one. Since multiplicities add,
a single such root of `f.map φ`, counted with multiplicity, forces `f` to be irreducible.

## References

* V. V. Prasolov, *Polynomials* (Russian edition, 2003), Chapter 2, §7.2, Theorem 7.2(a),
  integral-factor argument, pp. 68–69.
-/

public section

namespace Polynomial

/-- A monic polynomial `f` over a commutative semiring without zero divisors is irreducible if its
image under a ring homomorphism `φ : R →+* K` into a seminormed commutative domain splits, every
divisor of `f.coeff 0` in `R` maps to an element of norm at least one, and `f.map φ` has
precisely one root of norm at least one, counted with multiplicity.

The root-count hypothesis already implies `f ≠ 1`, and `hnorm` implies `f.coeff 0 ≠ 0`. In
particular, this applies to degree-one polynomials, and counts repeated roots with their full
multiplicity. -/
theorem Monic.irreducible_of_card_filter_roots_map_one_le_norm_eq_one
    {R K : Type*} [CommSemiring R] [NoZeroDivisors R]
    [SeminormedCommRing K] [IsDomain K] {φ : R →+* K} {f : R[X]}
    (hf : f.Monic) (hsplit : (f.map φ).Splits)
    (hnorm : ∀ a : R, a ∣ f.coeff 0 → 1 ≤ ‖φ a‖)
    (hcount : ((f.map φ).roots.filter fun z ↦ 1 ≤ ‖z‖).card = 1) :
    Irreducible f := by
  have hpos {g : R[X]} (hg : g.Monic) (hdvd : g ∣ f) (hdeg : g.natDegree ≠ 0) :
      0 < ((g.map φ).roots.filter fun z ↦ 1 ≤ ‖z‖).card := by
    have hgsplit : (g.map φ).Splits :=
      hsplit.of_dvd (hf.map φ).ne_zero (Polynomial.map_dvd φ hdvd)
    have hg0 : 1 ≤ ‖(g.map φ).coeff 0‖ := by
      rw [coeff_map]
      exact hnorm _ (_root_.map_dvd Polynomial.constantCoeff hdvd)
    obtain ⟨z, hz, hznorm⟩ := (hg.map φ).exists_mem_roots_one_le_norm hgsplit
      (by rwa [hg.natDegree_map]) hg0
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨z, Multiset.mem_filter.mpr ⟨hz, hznorm⟩⟩
  refine hf.irreducible_iff_natDegree.mpr ⟨?_, fun g h hg hh hmul ↦ ?_⟩
  · rintro rfl
    simp at hcount
  · by_contra! hdeg
    have hgcount := hpos hg ⟨h, hmul.symm⟩ hdeg.1
    have hhcount := hpos hh ⟨g, by rw [mul_comm, hmul]⟩ hdeg.2
    rw [← hmul, Polynomial.map_mul, roots_mul ((hg.map φ).mul (hh.map φ)).ne_zero,
      Multiset.filter_add, Multiset.card_add] at hcount
    omega

end Polynomial
