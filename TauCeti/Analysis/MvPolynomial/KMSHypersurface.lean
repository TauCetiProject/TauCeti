/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.MvPolynomial.KMSHypersurface
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.NthRoot
import TauCeti.RingTheory.Polynomial.Monic.Prime
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Polynomials vanishing near a point of the complex KMS hypersurface

Let `V ⊆ ℂ³` be the Kashaev–Mangazeev–Stroganov hypersurface `(1 - yⁿ) zⁿ = 1 - xⁿ`, the zero set
of `TauCeti.kmsRelation ℂ n`. A polynomial `g` which vanishes at every point of `V` near one
point `p ∈ V` is divisible by `xⁿ - 1 + zⁿ - yⁿ zⁿ`. Thus a polynomial identity which holds on a
single analytic neighbourhood in `V` holds in the coordinate algebra `ℂ[x, y, z] ⧸ (xⁿ - 1 + zⁿ -
yⁿ zⁿ)`, and then on all of `V`.

The proof combines three facts. The coordinate algebra is a domain which is integral over
`ℂ[y, z]` (`TauCeti.isDomain_quotient_span_kmsRelation`); so if `g` were not divisible by the
relation, some nonzero `c ∈ ℂ[y, z]` would be congruent to a multiple of `g`
(`Polynomial.Monic.exists_ne_zero_dvd_mul_sub_C`). Every `(y, z)` near the projection of `p` lifts
to a point of `V` near `p`, by a convergent choice of `n`-th roots of `1 - zⁿ + yⁿ zⁿ`
(`TauCeti.exists_tendsto_pow_eq`); hence `c` vanishes near a point of `ℂ²`. Finally, a polynomial
vanishing on a neighbourhood is zero (`MvPolynomial.eq_C_of_eventually_eval_eq`).

## Main results

* `TauCeti.kmsRelation_dvd_of_eventually_eval_eq_zero`: a polynomial vanishing on the hypersurface
  near one of its points is divisible by the relation, so its class in the coordinate algebra is
  zero.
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
    let ψ : Polynomial (MvPolynomial (Fin 2) ℂ) →+* ℂ :=
      (Polynomial.evalRingHom (x s)).comp (Polynomial.mapRingHom (eval s))
    have hψ (f : MvPolynomial (Fin 3) ℂ) : ψ (e f) = eval (Fin.cons (x s) s : Fin 3 → ℂ) f :=
      (eval_eq_eval_mv_eval' s (x s) f).symm
    have := map_dvd ψ hH
    rw [hψ, hx s, zero_dvd_iff, map_sub, map_mul, hψ, hs, zero_mul, zero_sub, neg_eq_zero] at this
    simpa [ψ] using this
  exact hc (by simpa using eq_C_of_eventually_eval_eq hc0)

end TauCeti
