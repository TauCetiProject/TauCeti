/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.RingTheory.MvPolynomial.KMSHypersurface
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.NthRoot
import TauCeti.RingTheory.AdjoinRoot.Lift
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Monic.Prime
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Polynomials vanishing near a point of the complex KMS hypersurface

Let `V ⊆ ℂ³` be the Kashaev–Mangazeev–Stroganov hypersurface `(1 - yⁿ) zⁿ = 1 - xⁿ`, the zero set
of `TauCeti.kmsRelation ℂ n`. A polynomial `g` which vanishes at every point of `V` near one
point `p ∈ V` is divisible by `xⁿ - 1 + zⁿ - yⁿ zⁿ`. Thus a polynomial identity which holds on a
single analytic neighbourhood in `V` holds in the coordinate algebra `ℂ[x, y, z] ⧸ (xⁿ - 1 + zⁿ -
yⁿ zⁿ)`, and then on all of `V`.

For `n = 0` the relation is zero, and the statement says that a polynomial vanishing near `p` is
zero. For `n > 0` the proof combines three facts. The coordinate algebra is a domain which is
integral over `ℂ[y, z]` (`TauCeti.isDomain_quotient_span_kmsRelation`); so if `g` were not
divisible by the relation, some nonzero `c ∈ ℂ[y, z]` would be congruent to a multiple of `g`
(`Polynomial.Monic.exists_ne_zero_dvd_mul_sub_C`). Every `(y, z)` near the projection of `p` lifts
to a point of `V` near `p`, by a convergent choice of `n`-th roots of `1 - zⁿ + yⁿ zⁿ`
(`TauCeti.exists_tendsto_pow_eq`); hence `c` vanishes near a point of `ℂ²`. Finally, a polynomial
vanishing on a neighbourhood is zero (`MvPolynomial.eq_C_of_eventually_eval_eq`).

If `g` has coefficients in a subring `A` of `ℂ`, the quotient by the relation also has coefficients
in `A`, because the relation is monic in `x`. So the identity `g = 0` holds on the hypersurface
over every ring receiving a homomorphism from `A`, in any characteristic. For
`A = ℤ[t] ⧸ (Φ_n)`, embedded in `ℂ` by one primitive `n`-th root of unity, this carries an identity
between polynomials in a root of unity and `x, y, z` from one complex neighbourhood to all roots of
`Φ_n` in all commutative rings.

## Main results

* `TauCeti.kmsRelation_dvd_of_eventually_eval_eq_zero`: a polynomial vanishing on the hypersurface
  near one of its points is divisible by the relation, so its class in the coordinate algebra is
  zero.
* `TauCeti.eval₂_eq_zero_of_eval_kmsRelation_eq_zero_of_eventually`: descent for polynomials
  over a ring `A` with an injective homomorphism to `ℂ`.
* `TauCeti.eval₂_aeval_eq_zero_of_eval_kmsRelation_eq_zero_of_eventually`: descent for
  polynomials over `ℤ[t]`, with `t` specialized to roots of the cyclotomic polynomial `Φ_n`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238, Appendix A: the generic-locus argument following (56), p. 236.
-/

public section

open Filter MvPolynomial Topology

namespace TauCeti

variable {n : ℕ} {p : Fin 3 → ℂ}

/-- Every point `(y, z)` near the projection of a point `p` of the hypersurface lifts to a point
`(x, y, z)` of the hypersurface, with `x` depending on `(y, z)` and tending to the first
coordinate of `p`. -/
private theorem exists_tendsto_finCons_kmsRelation (hn : n ≠ 0)
    (hp : eval p (kmsRelation ℂ n) = 0) :
    ∃ x : (Fin 2 → ℂ) → ℂ, (∀ s, eval (Fin.cons (x s) s : Fin 3 → ℂ) (kmsRelation ℂ n) = 0) ∧
      Tendsto (fun s ↦ (Fin.cons (x s) s : Fin 3 → ℂ)) (𝓝 (Fin.tail p)) (𝓝 p) := by
  set a : MvPolynomial (Fin 2) ℂ := 1 - X 1 ^ n + X 0 ^ n * X 1 ^ n
  have hpa : p 0 ^ n = eval (Fin.tail p) a := by
    rw [eval_kmsRelation_eq_zero_iff] at hp
    simp only [a, map_add, map_sub, map_mul, map_pow, map_one, eval_X, Fin.tail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    linear_combination hp
  obtain ⟨x, hx, hxt⟩ :=
    exists_tendsto_pow_eq hn ((continuous_eval a).tendsto (Fin.tail p)) hpa
  refine ⟨x, fun s ↦ ?_, ?_⟩
  · rw [eval_kmsRelation_eq_zero_iff]
    have := hx s
    simp only [a, map_add, map_sub, map_mul, map_pow, map_one, eval_X] at this
    rw [← Fin.succ_one_eq_two, Fin.cons_succ, Fin.cons_one, Fin.cons_zero]
    linear_combination this
  · simpa only [Fin.cons_self_tail, id_eq] using
      Filter.Tendsto.finCons (A := fun _ : Fin 3 ↦ ℂ) hxt tendsto_id

/-- **Density on the KMS hypersurface.** A complex polynomial which vanishes at every point of
the hypersurface `(1 - yⁿ) zⁿ = 1 - xⁿ` near one of its points `p` is divisible by
`xⁿ - 1 + zⁿ - yⁿ zⁿ`. -/
theorem kmsRelation_dvd_of_eventually_eval_eq_zero (hp : eval p (kmsRelation ℂ n) = 0)
    {g : MvPolynomial (Fin 3) ℂ}
    (hg : ∀ᶠ v in 𝓝 p, eval v (kmsRelation ℂ n) = 0 → eval v g = 0) :
    kmsRelation ℂ n ∣ g := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [kmsRelation_zero, map_zero, forall_const, zero_dvd_iff] at hg ⊢
    simpa using eq_C_of_eventually_eval_eq hg
  obtain ⟨x, hx, hxt⟩ := exists_tendsto_finCons_kmsRelation hn hp
  have hvan : ∀ᶠ s in 𝓝 (Fin.tail p), eval (Fin.cons (x s) s : Fin 3 → ℂ) g = 0 :=
    (hxt.eventually hg).mono fun s hs ↦ hs (hx s)
  -- Pass to polynomials in `x` over `ℂ[y, z]`, where the relation is monic and prime.
  set e := finSuccEquiv ℂ 2
  have hprime : Prime (e (kmsRelation ℂ n)) :=
    (MulEquiv.prime_iff e.toMulEquiv).mpr (prime_kmsRelation (Nat.cast_ne_zero.mpr hn))
  by_contra hdvd
  obtain ⟨c, hc, H, hH⟩ := Polynomial.Monic.exists_ne_zero_dvd_mul_sub_C
    (monic_finSuccEquiv_kmsRelation (Nat.pos_of_ne_zero hn)) hprime (by rwa [map_dvd_iff e])
  -- Evaluating the congruence `G * H ≡ c` at the lifted point over `s` shows that `c` vanishes
  -- near the projection of `p`.
  have hc0 : ∀ᶠ s in 𝓝 (Fin.tail p), eval s c = 0 := hvan.mono fun s hs ↦ by
    have hψ (f : MvPolynomial (Fin 3) ℂ) :
        (e f).eval₂ (eval s) (x s) = eval (Fin.cons (x s) s : Fin 3 → ℂ) f := by
      rw [eval_eq_eval_mv_eval', Polynomial.eval_map]
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hH ((hψ _).trans (hx s))
    simpa [hψ, hs] using this
  exact hc (by simpa using eq_C_of_eventually_eval_eq hc0)

/-- **Descent from one complex neighbourhood.** Let `φ : A → ℂ` be an injective ring homomorphism
and let `g` be a polynomial over `A` which vanishes, through `φ`, at every point of the complex
hypersurface near one of its points `p`. Then `g` vanishes at every point of the hypersurface over
every commutative ring `B` receiving a homomorphism `ψ` from `A`, which need not be injective. -/
theorem eval₂_eq_zero_of_eval_kmsRelation_eq_zero_of_eventually {A B : Type*} [CommRing A]
    [CommRing B] {φ : A →+* ℂ} (hφ : Function.Injective φ) (hp : eval p (kmsRelation ℂ n) = 0)
    {g : MvPolynomial (Fin 3) A}
    (hg : ∀ᶠ v in 𝓝 p, eval v (kmsRelation ℂ n) = 0 → eval₂ φ v g = 0)
    (ψ : A →+* B) {v : Fin 3 → B} (hv : eval v (kmsRelation B n) = 0) :
    eval₂ ψ v g = 0 := by
  have hdvd : kmsRelation A n ∣ g := (kmsRelation_dvd_map_iff hφ).mp <|
    kmsRelation_dvd_of_eventually_eval_eq_zero hp <| by simpa only [eval_map] using hg
  have h := map_dvd (eval v) (map_dvd (MvPolynomial.map ψ) hdvd)
  rwa [map_kmsRelation, hv, zero_dvd_iff, eval_map] at h

/-- **Integral cyclotomic descent.** Let `g` be a polynomial in `x, y, z` with coefficients in
`ℤ[t]`. Suppose that for one primitive `n`-th root of unity `ζ₀ ∈ ℂ` the specialization `t = ζ₀` of
`g` vanishes at every point of the complex hypersurface near one of its points `p`. Then for every
root `ζ` of the `n`-th cyclotomic polynomial in a commutative ring `B`, the specialization `t = ζ`
of `g` vanishes at every point of the hypersurface over `B`. -/
theorem eval₂_aeval_eq_zero_of_eval_kmsRelation_eq_zero_of_eventually {ζ₀ : ℂ}
    (hζ₀ : IsPrimitiveRoot ζ₀ n) (hp : eval p (kmsRelation ℂ n) = 0)
    {g : MvPolynomial (Fin 3) (Polynomial ℤ)}
    (hg : ∀ᶠ v in 𝓝 p, eval v (kmsRelation ℂ n) = 0 →
      eval₂ (Polynomial.aeval ζ₀ : Polynomial ℤ →ₐ[ℤ] ℂ).toRingHom v g = 0)
    {B : Type*} [CommRing B] {ζ : B} (hζ : Polynomial.aeval ζ (Polynomial.cyclotomic n ℤ) = 0)
    {v : Fin 3 → B} (hv : eval v (kmsRelation B n) = 0) :
    eval₂ (Polynomial.aeval ζ : Polynomial ℤ →ₐ[ℤ] B).toRingHom v g = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · -- The polynomial `Φ_0 = 1` has a root only in the zero ring.
    rw [Polynomial.cyclotomic_zero, map_one] at hζ
    exact eq_zero_of_zero_eq_one hζ.symm _
  have h₀ : (Polynomial.cyclotomic n ℤ).eval₂ (Int.castRingHom ℂ) ζ₀ = 0 := by
    rw [← algebraMap_int_eq, ← Polynomial.aeval_def, Polynomial.cyclotomic_eq_minpoly hζ₀ hn,
      minpoly.aeval]
  rw [Polynomial.aeval_def, algebraMap_int_eq] at hζ
  -- Specializing `t` to a root of `Φ_n` factors through `ℤ[t] ⧸ (Φ_n)`.
  have key := eval₂_eq_zero_of_eval_kmsRelation_eq_zero_of_eventually
    (Polynomial.lift_adjoinRoot_cyclotomic_injective h₀) hp (g := map (AdjoinRoot.mk _) g)
    (hg.mono fun w hw hw₀ ↦ by
      rw [eval₂_map, AdjoinRoot.lift_comp_mk]
      exact hw hw₀)
    (AdjoinRoot.lift (Int.castRingHom B) ζ hζ) hv
  rw [eval₂_map, AdjoinRoot.lift_comp_mk] at key
  exact key

end TauCeti
