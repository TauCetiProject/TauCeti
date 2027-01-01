/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Monic

/-!
# Lifting polynomials along ring maps

Let `f : A →+* B` be a ring map and `S` a set of endomorphisms of `B` whose common fixed points
lie in the image of `f`. A polynomial over `B` whose coefficients are fixed by every member of
`S` then lifts along `f`. This is the coefficient step of Galois descent, stated without any
algebraicity or Galois hypothesis on `B` over `A`.

Lifts also exist modulo an ideal: if `φ : D →+* O` is surjective modulo an ideal `I`, every monic
polynomial over `O` is congruent modulo `I` to the image of a monic polynomial over `D` of the same
degree.

Monic `n`-th roots descend along ring maps when `n` is a unit of the source: if `q` is monic and
`q ^ n` lifts along `f`, then so does `q`. The proof corrects a monic lift of `q`, one coefficient
at a time from the top, starting from `X ^ g`.

Integral lifts also control denominators of divided derivatives: if the rescaled translate
`P(x + L X)` of a rational polynomial lifts to `ℤ[X]`, then its coefficients
`L ^ m (1 / m!) P⁽ᵐ⁾(x)` are integers. Such integrality of rational numbers transfers to every
subring of a field of characteristic zero.

## Main results

* `Polynomial.exists_leadingCoeff_sub_notMem_range_of_notMem_lifts`: subtracting a lift
  exposes the highest coefficient that does not lift.
* `Polynomial.mem_lifts_of_eq_map_mul`: the quotient of a lifted polynomial by a lifted monic
  polynomial lifts.
* `Polynomial.divByMonic_mem_lifts`, `Polynomial.modByMonic_mem_lifts`: division of a lifted
  polynomial by a lifted monic polynomial has lifted quotient and remainder.
* `Polynomial.taylor_mem_lifts`: the Taylor shift of a lifted polynomial by a lifted scalar lifts.
* `Polynomial.mem_lifts_of_forall_map_eq`: a polynomial over `B` fixed by `Polynomial.map σ` for
  every `σ ∈ S` lifts along `f`.
* `Polynomial.exists_map_eq_and_eval_eq`: a polynomial with coefficients in the image of `f` has a
  lift whose values, and those of its derivative, map to the original ones.
* `Polynomial.Monic.exists_monic_map_sub_mem_map_C`: monic lifts of the same degree modulo an
  ideal.
* `Polynomial.Monic.mem_lifts_of_pow_mem_lifts`: monic `n`-th roots descend along ring maps when
  `n` is a unit of the source.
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

/-- A polynomial `p` whose coefficients lie in the image of a ring map `f` is the image of a
polynomial `q` over the source, and the values of `p` and of its derivative at `f a` are the images
of the values of `q` and of its derivative at `a`. -/
theorem exists_map_eq_and_eval_eq {p : B[X]} (hp : ∀ n, p.coeff n ∈ Set.range f) :
    ∃ q : A[X], q.map f = p ∧ ∀ a, p.eval (f a) = f (q.eval a) ∧
      p.derivative.eval (f a) = f (q.derivative.eval a) := by
  obtain ⟨q, rfl⟩ := (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr hp)
  exact ⟨q, rfl, fun a ↦ ⟨eval_map_apply f a, by rw [derivative_map, eval_map_apply]⟩⟩

/-- If `F = g.map f * H` for a monic `g` and `F` lifts along `f`, then so does `H`: the quotient
of a lifted polynomial by a lifted monic polynomial lifts. -/
theorem mem_lifts_of_eq_map_mul {R S : Type*} [Ring R] [Ring S] {f : R →+* S} {g : R[X]}
    (hg : g.Monic) {F H : S[X]} (hF : F ∈ lifts f) (hFH : F = g.map f * H) : H ∈ lifts f := by
  obtain ⟨F', rfl⟩ := (mem_lifts _).1 hF
  refine (mem_lifts H).2 ⟨F' /ₘ g, ?_⟩
  rw [map_divByMonic f hg, hFH, mul_divByMonic_cancel_left H (hg.map f)]

/-- The quotient of a lifted polynomial by a lifted monic polynomial lifts. (If `q` is not monic,
then `p /ₘ q = 0`.) -/
theorem divByMonic_mem_lifts {R S : Type*} [Ring R] [Ring S] {f : R →+* S} {p q : S[X]}
    (hp : p ∈ lifts f) (hq : q ∈ lifts f) : p /ₘ q ∈ lifts f := by
  by_cases hqm : q.Monic
  swap
  · rw [divByMonic_eq_of_not_monic p hqm]
    exact zero_mem _
  obtain ⟨q', rfl, -, hq'm⟩ := lifts_and_natDegree_eq_and_monic hq hqm
  obtain ⟨p', rfl⟩ := (mem_lifts p).1 hp
  exact (mem_lifts _).2 ⟨p' /ₘ q', map_divByMonic f hq'm⟩

/-- The remainder of a lifted polynomial modulo a lifted monic polynomial lifts. (If `q` is not
monic, then `p %ₘ q = p`.) -/
theorem modByMonic_mem_lifts {R S : Type*} [Ring R] [Ring S] {f : R →+* S} {p q : S[X]}
    (hp : p ∈ lifts f) (hq : q ∈ lifts f) : p %ₘ q ∈ lifts f := by
  by_cases hqm : q.Monic
  swap
  · rwa [modByMonic_eq_of_not_monic p hqm]
  obtain ⟨q', rfl, -, hq'm⟩ := lifts_and_natDegree_eq_and_monic hq hqm
  obtain ⟨p', rfl⟩ := (mem_lifts p).1 hp
  exact (mem_lifts _).2 ⟨p' %ₘ q', map_modByMonic f hq'm⟩

/-- The Taylor shift `p(X + r)` of a lifted polynomial `p` by a scalar `r` in the image lifts. -/
theorem taylor_mem_lifts {p : B[X]} (hp : p ∈ lifts f) {r : B} (hr : r ∈ Set.range f) :
    taylor r p ∈ lifts f := by
  obtain ⟨p', rfl⟩ := (mem_lifts p).1 hp
  obtain ⟨r', rfl⟩ := hr
  exact (mem_lifts _).2 ⟨taylor r' p', map_taylor p' r' f⟩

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
  have ht := monomial_mem_lifts (p - q).natDegree hc
  have hle := hq.le ((lifts φ).add_mem hq.1 ht)
  rw [← sub_sub, self_sub_monomial_natDegree_leadingCoeff] at hle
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

section PowLifts

variable {R S : Type*} [Ring R] [CommRing S] {f : R →+* S}

/-- **Monic `n`-th roots descend along ring maps.** Let `f : R →+* S` and let `n` be a unit of `R`.
If `q` is a monic polynomial over `S` whose `n`-th power has coefficients in the image of `f`,
then so has `q`. -/
theorem Monic.mem_lifts_of_pow_mem_lifts {n : ℕ} (hn : IsUnit (n : R)) {q : S[X]} (hq : q.Monic)
    (hqn : q ^ n ∈ lifts f) : q ∈ lifts f := by
  nontriviality S
  -- Lift `q` from the top down: starting from `X ^ g`, a monic lift `r` of the same degree as `q`
  -- is corrected by `c X ^ d`, where `c` and `d` are the leading coefficient and the degree of
  -- `q - r`. The coefficient `n c` of `q ^ n - r ^ n` lies in the image of `f`, hence so does `c`.
  have key (d : ℕ) : ∀ r : S[X], r.Monic → r ∈ lifts f → r.natDegree = q.natDegree →
      (q - r).natDegree = d → q ∈ lifts f := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro r hr hrl hrq hd
    by_cases hqr : q - r = 0
    · rwa [sub_eq_zero.1 hqr]
    set c := (q - r).leadingCoeff with hc
    have hc0 : c ≠ 0 := leadingCoeff_ne_zero.2 hqr
    -- The leading coefficient `c` of `q - r` lies in the image of `f`.
    have hcf : c ∈ Set.range f := by
      have hsub : q ^ n - r ^ n ∈ lifts f := by
        rw [lifts_iff_liftsRing] at hqn hrl ⊢
        exact sub_mem hqn (pow_mem hrl n)
      obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).1 hsub ((n - 1) * q.natDegree + d)
      rw [← hd, hq.coeff_pow_sub_pow_mul_natDegree_add_natDegree_sub hr hrq.symm n] at ha
      obtain ⟨u, hu⟩ := hn
      refine ⟨↑u⁻¹ * a, ?_⟩
      rw [map_mul, ha, ← mul_assoc, ← map_natCast f n, ← hu, ← map_mul, Units.inv_mul, map_one,
        one_mul]
    -- `q - r` has degree less than `q`, so adding `c X ^ d` to `r` keeps it monic.
    have hdeg : (q - r).degree < r.degree := by
      have hqr' : q.degree = r.degree := by
        rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hr.ne_zero, hrq]
      exact (degree_sub_lt_left hqr' hq.ne_zero
        (by rw [hq.leadingCoeff, hr.leadingCoeff])).trans_eq hqr'
    have hmono : (C c * X ^ d).degree < r.degree := by
      rwa [degree_C_mul_X_pow d hc0, ← hd, ← degree_eq_natDegree hqr]
    have hr' : (r + C c * X ^ d).Monic := hr.add_of_left hmono
    have hrl' : r + C c * X ^ d ∈ lifts f :=
      add_mem hrl (mul_mem (C'_mem_lifts hcf) (X_pow_mem_lifts f d))
    have hrq' : (r + C c * X ^ d).natDegree = q.natDegree := by
      rw [natDegree_add_eq_left_of_degree_lt hmono, hrq]
    by_cases hqr' : q - (r + C c * X ^ d) = 0
    · rwa [sub_eq_zero.1 hqr']
    refine ih _ ?_ _ hr' hrl' hrq' rfl
    have hlt : (q - (r + C c * X ^ d)).degree < (q - r).degree := by
      rw [← sub_sub]
      refine degree_sub_lt_left ?_ hqr ?_
      · rw [degree_C_mul_X_pow d hc0, degree_eq_natDegree hqr, hd]
      · rw [leadingCoeff_C_mul_X_pow]
    exact (natDegree_lt_natDegree hqr' hlt).trans_eq hd
  exact key _ (X ^ q.natDegree) (monic_X_pow _) (X_pow_mem_lifts f _) (natDegree_X_pow _) rfl

end PowLifts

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

/-- The monic factor cut out by a nonempty proper selection of roots of an irreducible
polynomial does not descend to the base field. -/
theorem prod_X_sub_C_notMem_lifts_of_irreducible {K Ω : Type*} [Field K] [CommRing Ω] [IsDomain Ω]
    [Algebra K Ω] {G : K[X]} (hirr : Irreducible G) {S : Multiset Ω} (hS : S ≤ G.aroots Ω)
    (h0 : 0 < S.card) (hlt : S.card < G.natDegree) :
    (S.map fun a ↦ X - C a).prod ∉ lifts (algebraMap K Ω) := by
  rintro ⟨q, hq⟩
  rw [coe_mapRingHom] at hq
  have hdeg : q.natDegree = S.card := by
    rw [← natDegree_map (algebraMap K Ω), hq, natDegree_multiset_prod_X_sub_C_eq_card]
  have hdvd : q ∣ G := by
    have hinj := (algebraMap K Ω).injective
    have hqm : q.Monic := monic_of_injective hinj (hq ▸ monic_multisetProd_X_sub_C S)
    rw [← map_dvd_map _ hinj hqm, hq,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (map_ne_zero hirr.ne_zero)]
    exact hS
  rcases hirr.dvd_iff.1 hdvd with hu | ha
  · exact h0.ne' (hdeg ▸ natDegree_eq_zero_of_isUnit hu)
  · exact hlt.ne (hdeg ▸ (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)).symm)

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
