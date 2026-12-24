/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Lifting polynomials along ring maps

Let `f : A →+* B` be a ring map and `S` a set of endomorphisms of `B` whose common fixed points
lie in the image of `f`. A polynomial over `B` whose coefficients are fixed by every member of
`S` then lifts along `f`. This is the coefficient step of Galois descent, stated without any
algebraicity or Galois hypothesis on `B` over `A`.

Lifts also exist modulo an ideal: if `φ : D →+* O` is surjective modulo an ideal `I`, every monic
polynomial over `O` is congruent modulo `I` to the image of a monic polynomial over `D` of the same
degree.

Integral lifts also control denominators of divided derivatives: if the rescaled translate
`P(x + L X)` of a rational polynomial lifts to `ℤ[X]`, then its coefficients
`L ^ m (1 / m!) P⁽ᵐ⁾(x)` are integers. Such integrality of rational numbers transfers to every
subring of a field of characteristic zero.

## Main results

* `Polynomial.exists_leadingCoeff_sub_notMem_range_of_notMem_lifts`: subtracting a lift
  exposes the highest coefficient that does not lift.
* `Polynomial.mem_lifts_of_eq_map_mul`: the quotient of a lifted polynomial by a lifted monic
  polynomial lifts.
* `Polynomial.mem_lifts_of_forall_map_eq`: a polynomial over `B` fixed by `Polynomial.map σ` for
  every `σ ∈ S` lifts along `f`.
* `Polynomial.Monic.exists_monic_map_sub_mem_map_C`: monic lifts of the same degree modulo an
  ideal.
* `Polynomial.pow_mul_eval_hasseDeriv_mem_range_intCast_of_comp_mem_lifts`: if `P(x + L X)` has
  integral coefficients, then `L ^ m (1 / m!) P⁽ᵐ⁾(x)` is an integer.
* `Subring.pow_mul_eval_hasseDeriv_map_mem`: transfer a rational Hasse-derivative denominator
  bound to any subring of a characteristic-zero field, allowing a larger denominator exponent.
-/

public section

namespace Polynomial

variable {A B : Type*} [Semiring A] [Semiring B] {f : A →+* B}

/-- **Polynomials fixed by a set of endomorphisms lift.** Let `S` be a set of endomorphisms of
`B` whose common fixed points lie in the image of `f`. A polynomial over `B` fixed by
`Polynomial.map σ` for every `σ ∈ S` lifts along `f`. -/
theorem mem_lifts_of_forall_map_eq {S : Set (B →+* B)}
    (hS : ∀ c : B, (∀ σ ∈ S, σ c = c) → c ∈ Set.range f) {p : B[X]}
    (hp : ∀ σ ∈ S, p.map σ = p) : p ∈ lifts f :=
  (lifts_iff_coeff_lifts p).mpr fun n ↦ hS _ fun σ hσ ↦ by
    simpa only [coeff_map] using congr($(hp σ hσ).coeff n)

/-- If `F = g.map f * H` for a monic `g` and `F` lifts along `f`, then so does `H`: the quotient
of a lifted polynomial by a lifted monic polynomial lifts. -/
theorem mem_lifts_of_eq_map_mul {R S : Type*} [Ring R] [Ring S] {f : R →+* S} {g : R[X]}
    (hg : g.Monic) {F H : S[X]} (hF : F ∈ lifts f) (hFH : F = g.map f * H) : H ∈ lifts f := by
  obtain ⟨F', rfl⟩ := (mem_lifts _).1 hF
  refine (mem_lifts H).2 ⟨F' /ₘ g, ?_⟩
  rw [map_divByMonic f hg, hFH, mul_divByMonic_cancel_left H (hg.map f)]

/-- If a polynomial does not lift, subtracting a polynomial that lifts can expose a leading
coefficient outside the image. The remainder has minimal degree among all such differences. -/
theorem exists_leadingCoeff_sub_notMem_range_of_notMem_lifts {R S : Type*} [Semiring R] [Ring S]
    {φ : R →+* S} {p : S[X]} (hp : p ∉ lifts φ) :
    ∃ q ∈ lifts φ, (p - q).leadingCoeff ∉ Set.range φ ∧
      ∀ r ∈ lifts φ, (p - q).degree ≤ (p - r).degree := by
  obtain ⟨q, hq⟩ := exists_minimalFor_of_wellFoundedLT (fun q ↦ q ∈ lifts φ)
    (fun q ↦ (p - q).degree) ⟨0, (lifts φ).zero_mem⟩
  refine ⟨q, hq.1, ?_, fun _ hr ↦ hq.le hr⟩
  intro hc
  have hn : p - q ≠ 0 := sub_ne_zero.mpr fun e ↦ hp (e ▸ hq.1)
  have ht := (lifts φ).mul_mem (C'_mem_lifts hc) (X_pow_mem_lifts φ (p - q).natDegree)
  have hle := hq.le ((lifts φ).add_mem hq.1 ht)
  rw [← sub_sub, ← eq_sub_iff_add_eq.mpr (p - q).eraseLead_add_C_mul_X_pow] at hle
  exact (degree_eraseLead_lt hn).not_ge hle

section Ideal

variable {D O : Type*} [Semiring D] [CommRing O]

/-- **Monic lifts modulo an ideal.** Let `φ : D →+* O` be surjective modulo an ideal `I`. Every
monic polynomial over `O` is congruent modulo `I` to the image of a monic polynomial over `D` of
the same degree. -/
theorem Monic.exists_monic_map_sub_mem_map_C {T : O[X]} (hT : T.Monic) (φ : D →+* O)
    {I : Ideal O} (hφ : ∀ o : O, ∃ d : D, o - φ d ∈ I) :
    ∃ ψ : D[X], ψ.Monic ∧ ψ.natDegree = T.natDegree ∧ ψ.map φ - T ∈ I.map C := by
  rcases eq_or_ne I ⊤ with rfl | hI
  · -- the congruence is empty, and `X ^ deg T` works unless `D`, hence `O`, is zero
    rw [Ideal.map_top]
    cases subsingleton_or_nontrivial D with
    | inl _ =>
      have : Subsingleton O := φ.codomain_trivial
      exact ⟨1, monic_one, by simp [natDegree_of_subsingleton], Submodule.mem_top⟩
    | inr _ => exact ⟨X ^ T.natDegree, monic_X_pow _, natDegree_X_pow _, Submodule.mem_top⟩
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hsurj : Function.Surjective ((Ideal.Quotient.mk I).comp φ) := by
    intro x
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, hd⟩ := hφ o
    exact ⟨d, (Ideal.Quotient.eq.mpr hd).symm⟩
  obtain ⟨ψ, hψ, hdeg, hmonic⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (map_surjective _ hsurj (T.map (Ideal.Quotient.mk I)))) (hT.map _)
  refine ⟨ψ, hmonic, hdeg.trans (hT.natDegree_map _), Ideal.mem_map_C_iff.mpr fun k ↦ ?_⟩
  simpa [Ideal.Quotient.eq] using congr(($hψ).coeff k)

end Ideal

/-- **Denominators of divided derivatives from an integral rescaled translate.** If the
polynomial `P(x + L X)` has integral coefficients, then for every `m` the number
`L ^ m (1 / m!) (d / dX) ^ m P` at `x` is an integer: it is the coefficient of `X ^ m` in
`P(x + L X)`. -/
theorem pow_mul_eval_hasseDeriv_mem_range_intCast_of_comp_mem_lifts {P : ℚ[X]} {x L : ℚ}
    (hP : P.comp (C x + C L * X) ∈ lifts (Int.castRingHom ℚ)) (m : ℕ) :
    L ^ m * (hasseDeriv m P).eval x ∈ Set.range (Int.cast : ℤ → ℚ) := by
  have e : P.comp (C x + C L * X) = (taylor x P).comp (C L * X) := by
    simp [taylor_apply, comp_assoc, add_comm]
  rw [e, lifts_iff_coeff_lifts] at hP
  obtain ⟨z, hz⟩ := hP m
  rw [comp_C_mul_X_coeff, taylor_coeff, eq_intCast] at hz
  exact ⟨z, hz.trans (mul_comm _ _)⟩

end Polynomial

namespace Subring

variable {K : Type*} [Field K] [CharZero K] (A : Subring K)

/-- Transfer a rational Hasse-derivative denominator bound to a subring of a field of
characteristic zero. If `L ^ κ P^{[κ]}(t)` is an integer and `κ ≤ T`, then
`L ^ T (P.map (algebraMap ℚ K))^{[κ]}(t)` belongs to every subring of `K`. -/
theorem pow_mul_eval_hasseDeriv_map_mem {P : Polynomial ℚ} {L t : ℤ} {κ T : ℕ}
    (hP : (L : ℚ) ^ κ * (Polynomial.hasseDeriv κ P).eval (t : ℚ) ∈
      Set.range (Int.cast : ℤ → ℚ)) (hκ : κ ≤ T) :
    (L : K) ^ T * (Polynomial.hasseDeriv κ (P.map (algebraMap ℚ K))).eval (t : K) ∈ A := by
  obtain ⟨z, hz⟩ := hP
  have hz' : (L : K) ^ κ * algebraMap ℚ K
      ((Polynomial.hasseDeriv κ P).eval (t : ℚ)) = z := by
    rw [← map_intCast (algebraMap ℚ K) z, hz, map_mul, map_pow, map_intCast]
  rw [Polynomial.hasseDeriv_map, Polynomial.eval_map, ← map_intCast (algebraMap ℚ K) t,
    Polynomial.eval₂_at_apply, ← Nat.sub_add_cancel hκ, pow_add, mul_assoc, hz']
  exact mul_mem (pow_mem (intCast_mem A _) _) (intCast_mem A _)

end Subring
