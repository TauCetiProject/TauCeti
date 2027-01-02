/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
public import TauCeti.Algebra.Polynomial.Cubic.DiscriminantLocus
public import TauCeti.RingTheory.MvPolynomial.StronglyDvd
import Mathlib.RingTheory.Ideal.Quotient.Defs
import TauCeti.Algebra.Polynomial.Cubic.Basic

/-!
# Strong divisibility of the binary cubic discriminant

Strong and weak divisibility are invariant under invertible changes of variables
over a commutative ring. This lets us test strong square divisibility at a regular
prime element `π` in coordinates where `π` divides the first two coefficients.
In these coordinates it suffices to test whether `π` divides `2` or the third coefficient.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, §3.3, equations (23)–(24).
-/

public section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace TauCeti.Cubic

section Substitution

variable {R : Type*} [CommRing R] {P : Cubic R} {p q : R}

/-- Strong divisibility tests all cubics with the same reduction under a map
that identifies exactly the elements congruent modulo `p`. -/
theorem stronglyDvdAt_discrPoly_iff_forall_map_eq {S : Type*} [Semiring S] {φ : R →+* S}
    (hφ : ∀ x y : R, φ x = φ y ↔ p ∣ y - x) :
    (discrPoly R).StronglyDvdAt p q ![P.a, P.b, P.c, P.d] ↔
      ∀ Q : Cubic R, P.map φ = Q.map φ → q ∣ Q.discr := by
  rw [stronglyDvdAt_iff]
  constructor
  · intro h Q hQ
    have hsub : ∀ i, p ∣ ![Q.a, Q.b, Q.c, Q.d] i - ![P.a, P.b, P.c, P.d] i := by
      simp only [Cubic.ext_iff, Cubic.map_a, Cubic.map_b, Cubic.map_c, Cubic.map_d, hφ] at hQ
      intro i
      fin_cases i <;> simp_all
    simpa using h _ hsub
  · intro h v hv
    rw [eval_discrPoly]
    apply h
    ext
    · simpa [hφ] using hv 0
    · simpa [hφ] using hv 1
    · simpa [hφ] using hv 2
    · simpa [hφ] using hv 3

/-- Strong divisibility of the cubic discriminant is invariant under invertible substitutions. -/
@[simp↓]
theorem stronglyDvdAt_discrPoly_smul_iff (g : GL (Fin 2) R) :
    (discrPoly R).StronglyDvdAt p q ![(g • P).a, (g • P).b, (g • P).c, (g • P).d] ↔
      (discrPoly R).StronglyDvdAt p q ![P.a, P.b, P.c, P.d] := by
  let φ := Ideal.Quotient.mk (Ideal.span {p})
  have hφ (x y : R) : φ x = φ y ↔ p ∣ y - x := by
    rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  simp only [stronglyDvdAt_discrPoly_iff_forall_map_eq hφ]
  constructor
  · intro h Q hQ
    apply (Cubic.dvd_discr_smul_iff g Q).mp
    apply h
    rw [← Cubic.smul_map, ← Cubic.smul_map, hQ]
  · intro h Q hQ
    apply (Cubic.dvd_discr_smul_iff g⁻¹ Q).mp
    apply h
    rw [← Cubic.smul_map, ← hQ, ← Cubic.smul_map, map_inv, inv_smul_smul]

/-- Weak divisibility of the cubic discriminant is invariant under invertible substitutions. -/
@[simp↓]
theorem weaklyDvdAt_discrPoly_smul_iff (g : GL (Fin 2) R) :
    (discrPoly R).WeaklyDvdAt p q ![(g • P).a, (g • P).b, (g • P).c, (g • P).d] ↔
      (discrPoly R).WeaklyDvdAt p q ![P.a, P.b, P.c, P.d] := by
  rw [weaklyDvdAt_iff, weaklyDvdAt_iff, stronglyDvdAt_discrPoly_smul_iff]
  have he (Q : Cubic R) : eval ![Q.a, Q.b, Q.c, Q.d] (discrPoly R) = Q.discr := by simp
  rw [he, he, Cubic.dvd_discr_smul_iff]

end Substitution

/-- If a regular prime element `π` divides `P.a` and `P.b`, then `π²` strongly divides
the discriminant of `P` modulo `π` if and only if `π ∣ 2` or `π ∣ P.c`. The latter
condition means that the reduction is zero or has a triple zero at infinity. -/
theorem stronglyDvdAt_discrPoly_sq_iff_of_dvd_a_of_dvd_b {R : Type*} [CommRing R]
    {P : Cubic R} {π : R} (hπ : Prime π) (hreg : IsLeftRegular π)
    (ha : π ∣ P.a) (hb : π ∣ P.b) :
    (discrPoly R).StronglyDvdAt π (π ^ 2) ![P.a, P.b, P.c, P.d] ↔ π ∣ 2 ∨ π ∣ P.c := by
  rw [stronglyDvdAt_iff]
  constructor
  · -- Test the lift whose leading coefficient is exactly π.
    intro h
    let Q : Cubic R := ⟨π, P.b, P.c, P.d⟩
    have hQ : π ^ 2 ∣ Q.discr := by
      simpa [Q] using h ![π, P.b, P.c, P.d] (by
        intro i
        fin_cases i <;> simp [ha])
    have hn : ¬ π ^ 2 ∣ π := by
      simpa only [sq, mul_one] using mt (hreg.dvd_cancel_left (b := π) (c := 1)).mp
        hπ.not_dvd_one
    simpa only [Q, hn, or_false] using
      (Cubic.sq_dvd_discr_iff_of_dvd_a_of_dvd_b (P := Q) hπ hreg dvd_rfl hb).mp hQ
  · intro h v hv
    rw [eval_discrPoly]
    have hv' (i : Fin 4) := dvd_iff_dvd_of_dvd_sub (hv i)
    apply (Cubic.sq_dvd_discr_iff_of_dvd_a_of_dvd_b hπ hreg ((hv' 0).mpr ha) ((hv' 1).mpr hb)).mpr
    exact h.imp_right fun hc ↦ Or.inl ((hv' 2).mpr hc)

end TauCeti.Cubic
