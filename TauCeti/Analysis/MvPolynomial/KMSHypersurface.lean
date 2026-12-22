/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Algebra.Ring.CyclicDilog.KMS
public import TauCeti.RingTheory.MvPolynomial.KMSHypersurface
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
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
`Φ_n` in all commutative rings. The identity of Kashaev, Mangazeev and Stroganov for the cyclic
dilogarithm becomes of this kind once denominators are cleared (`TauCeti.kms_iff_cleared`). It
therefore holds over every field if it holds near one complex point; that local statement is a
hypothesis here.

## Main results

* `TauCeti.kmsRelation_dvd_of_eventually_eval_eq_zero`: a polynomial vanishing on the hypersurface
  near one of its points is divisible by the relation, so its class in the coordinate algebra is
  zero.
* `TauCeti.eval₂_eq_zero_of_eventually_eval₂_eq_zero`: descent for polynomials over a ring `A` with
  an injective homomorphism to `ℂ`.
* `TauCeti.eval₂_aeval_eq_zero_of_eventually`: descent for polynomials over `ℤ[t]`, with `t`
  specialized to roots of the cyclotomic polynomial `Φ_n`.
* `TauCeti.kms_of_eventually`: the Kashaev–Mangazeev–Stroganov identity over every field follows
  from the identity near one complex point, for one primitive `n`-th root of unity.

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
theorem eval₂_eq_zero_of_eventually_eval₂_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    {φ : A →+* ℂ} (hφ : Function.Injective φ) (hp : eval p (kmsRelation ℂ n) = 0)
    {g : MvPolynomial (Fin 3) A}
    (hg : ∀ᶠ v in 𝓝 p, eval v (kmsRelation ℂ n) = 0 → eval₂ φ v g = 0)
    (ψ : A →+* B) {v : Fin 3 → B} (hv : eval v (kmsRelation B n) = 0) :
    eval₂ ψ v g = 0 := by
  have hdvd : kmsRelation A n ∣ g := (map_kmsRelation_dvd_map_iff hφ).mp <|
    kmsRelation_dvd_of_eventually_eval_eq_zero hp <| by simpa only [eval_map] using hg
  have h := map_dvd (eval v) (map_dvd (MvPolynomial.map ψ) hdvd)
  rwa [map_kmsRelation, hv, zero_dvd_iff, eval_map] at h

/-- For a primitive `n`-th root of unity `ζ ∈ ℂ`, the homomorphism `ℤ[t] ⧸ (Φ_n) → ℂ` with `t ↦ ζ`
is injective. -/
private theorem injective_adjoinRootLift_cyclotomic {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (h : (Polynomial.cyclotomic n ℤ).eval₂ (algebraMap ℤ ℂ) ζ = 0) :
    Function.Injective (AdjoinRoot.lift (algebraMap ℤ ℂ) ζ h) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.lift_mk, ← Polynomial.aeval_def] at ha
  rw [AdjoinRoot.mk_eq_zero, Polynomial.cyclotomic_eq_minpoly hζ hn]
  exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) ha

/-- Specializing `t` to a root `ζ` of `f` factors through `ℤ[t] ⧸ (f)`. -/
private theorem eval₂_adjoinRootLift_map_mk {B : Type*} [CommRing B] {f : Polynomial ℤ} {ζ : B}
    (h : f.eval₂ (algebraMap ℤ B) ζ = 0) (v : Fin 3 → B)
    (g : MvPolynomial (Fin 3) (Polynomial ℤ)) :
    eval₂ (AdjoinRoot.lift (algebraMap ℤ B) ζ h) v (map (AdjoinRoot.mk f) g) =
      eval₂ (Polynomial.aeval ζ : Polynomial ℤ →ₐ[ℤ] B).toRingHom v g := by
  have hcomp : (AdjoinRoot.lift (algebraMap ℤ B) ζ h).comp (AdjoinRoot.mk f) =
      (Polynomial.aeval ζ : Polynomial ℤ →ₐ[ℤ] B).toRingHom := RingHom.ext fun q ↦ by
    rw [RingHom.comp_apply, AdjoinRoot.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.aeval_def]
  rw [eval₂_map, hcomp]

/-- **Integral cyclotomic descent.** Let `g` be a polynomial in `x, y, z` with coefficients in
`ℤ[t]`. Suppose that for one primitive `n`-th root of unity `ζ₀ ∈ ℂ` the specialization `t = ζ₀` of
`g` vanishes at every point of the complex hypersurface near one of its points `p`. Then for every
root `ζ` of the `n`-th cyclotomic polynomial in a commutative ring `B`, the specialization `t = ζ`
of `g` vanishes at every point of the hypersurface over `B`. -/
theorem eval₂_aeval_eq_zero_of_eventually {ζ₀ : ℂ} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (hp : eval p (kmsRelation ℂ n) = 0) {g : MvPolynomial (Fin 3) (Polynomial ℤ)}
    (hg : ∀ᶠ v in 𝓝 p, eval v (kmsRelation ℂ n) = 0 →
      eval₂ (Polynomial.aeval ζ₀ : Polynomial ℤ →ₐ[ℤ] ℂ).toRingHom v g = 0)
    {B : Type*} [CommRing B] {ζ : B} (hζ : Polynomial.aeval ζ (Polynomial.cyclotomic n ℤ) = 0)
    {v : Fin 3 → B} (hv : eval v (kmsRelation B n) = 0) :
    eval₂ (Polynomial.aeval ζ : Polynomial ℤ →ₐ[ℤ] B).toRingHom v g = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · -- The polynomial `Φ_0 = 1` has a root only in the zero ring.
    rw [Polynomial.cyclotomic_zero, map_one] at hζ
    exact eq_zero_of_zero_eq_one hζ.symm _
  have h₀ : (Polynomial.cyclotomic n ℤ).eval₂ (algebraMap ℤ ℂ) ζ₀ = 0 := by
    rw [← Polynomial.aeval_def, Polynomial.cyclotomic_eq_minpoly hζ₀ hn, minpoly.aeval]
  rw [Polynomial.aeval_def] at hζ
  rw [← eval₂_adjoinRootLift_map_mk hζ]
  refine eval₂_eq_zero_of_eventually_eval₂_eq_zero (injective_adjoinRootLift_cyclotomic hζ₀ hn h₀)
    hp ?_ _ hv
  simpa only [eval₂_adjoinRootLift_map_mk] using hg

/-- The difference of the two sides of the Kashaev–Mangazeev–Stroganov identity with denominators
cleared (`TauCeti.kms_iff_cleared`), as a polynomial in `x, y, z` over `ℤ[t]`, with `t` in place of
the root of unity. -/
private noncomputable def kmsCleared (n : ℕ) : MvPolynomial (Fin 3) (Polynomial ℤ) :=
  let ζ := C Polynomial.X
  cyclicHypergeomNumerator n ζ (X 0) (X 1) (X 2) ^ n * cyclicDilogHomog n ζ (X 0) 1 *
      cyclicDilog n ζ (ζ * X 1) * cyclicDilogHomog n ζ (X 2) ζ -
    ζ ^ (n * (n - 1) / 2) * (1 - X 0 ^ n) ^ n * cyclicDilog n ζ 1 *
      cyclicDilogHomog n ζ (X 0) (ζ * X 1) * cyclicDilogHomog n ζ (X 1 * X 2) (X 0)

/-- The specializations of `kmsCleared n` vanish exactly where the cleared identity holds. -/
private theorem eval₂_kmsCleared_eq_zero_iff {B : Type*} [CommRing B] (n : ℕ) (ζ : B)
    (v : Fin 3 → B) :
    eval₂ (Polynomial.aeval ζ : Polynomial ℤ →ₐ[ℤ] B).toRingHom v (kmsCleared n) = 0 ↔
      cyclicHypergeomNumerator n ζ (v 0) (v 1) (v 2) ^ n * cyclicDilogHomog n ζ (v 0) 1 *
          cyclicDilog n ζ (ζ * v 1) * cyclicDilogHomog n ζ (v 2) ζ =
        ζ ^ (n * (n - 1) / 2) * (1 - v 0 ^ n) ^ n * cyclicDilog n ζ 1 *
          cyclicDilogHomog n ζ (v 0) (ζ * v 1) * cyclicDilogHomog n ζ (v 1 * v 2) (v 0) := by
  rw [← coe_eval₂Hom, kmsCleared, map_sub, sub_eq_zero]
  simp only [map_mul, map_pow, map_sub, map_one, map_cyclicHypergeomNumerator,
    map_cyclicDilogHomog, map_cyclicDilog, eval₂Hom_X', eval₂Hom_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Polynomial.aeval_X]

/-- At a point of the hypersurface with `xⁿ ≠ 1` the coordinate `z` is nonzero. -/
private theorem ne_zero_of_one_sub_pow_mul_pow_eq {R : Type*} [Ring R] {x y z : R}
    (hx : x ^ n ≠ 1) (h : (1 - y ^ n) * z ^ n = 1 - x ^ n) : z ≠ 0 := by
  rintro rfl
  rw [zero_pow fun hn ↦ hx (by rw [hn, pow_zero]), mul_zero] at h
  exact hx (sub_eq_zero.mp h.symm).symm

/-- **The Kashaev–Mangazeev–Stroganov identity descends from one complex neighbourhood to every
field.** Suppose that for one primitive `n`-th root of unity `ζ₀ ∈ ℂ` the identity holds at the
points `(x, y, z)` with `x, y ≠ 0` and `xⁿ ≠ 1` of the hypersurface `(1 - yⁿ) zⁿ = 1 - xⁿ` which
lie near one point `p` of the hypersurface. Then it holds at all such points over every field `K`,
for every primitive `n`-th root of unity `ζ ∈ K`. At these points `z ≠ 0`. The field `K` may have
positive characteristic; that `n` is invertible in `K` follows from the existence of `ζ`. -/
theorem kms_of_eventually {ζ₀ : ℂ} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (hp : (1 - p 1 ^ n) * p 2 ^ n = 1 - p 0 ^ n)
    (H : ∀ᶠ v in 𝓝 p, v 0 ≠ 0 → v 1 ≠ 0 → v 0 ^ n ≠ 1 →
      (1 - v 1 ^ n) * v 2 ^ n = 1 - v 0 ^ n →
      cyclicHypergeom n ζ₀ (v 0) (v 1) (v 2) ^ n * cyclicDilog n ζ₀ (v 0)⁻¹ *
          cyclicDilog n ζ₀ (ζ₀ * v 1) * cyclicDilog n ζ₀ (ζ₀ / v 2) =
        (ζ₀ * v 1) ^ (n * (n - 1) / 2) * cyclicDilog n ζ₀ 1 * cyclicDilog n ζ₀ (ζ₀ * v 1 / v 0) *
          cyclicDilog n ζ₀ (v 0 / (v 1 * v 2)))
    {K : Type*} [Field K] {ζ x y z : K} (hζ : IsPrimitiveRoot ζ n) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxn : x ^ n ≠ 1) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicHypergeom n ζ x y z ^ n * cyclicDilog n ζ x⁻¹ * cyclicDilog n ζ (ζ * y) *
        cyclicDilog n ζ (ζ / z) =
      (ζ * y) ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y / x) *
        cyclicDilog n ζ (x / (y * z)) := by
  have hn : n ≠ 0 := fun h ↦ hxn (by rw [h, pow_zero])
  have hζ' : Polynomial.aeval ζ (Polynomial.cyclotomic n ℤ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero hn)
  -- The factor `x y (1 - xⁿ)` removes the points at which nothing is assumed.
  have key := eval₂_aeval_eq_zero_of_eventually hζ₀ ((eval_kmsRelation_eq_zero_iff n p).mpr hp)
    (g := X 0 * X 1 * (1 - X 0 ^ n) * kmsCleared n) ?_ hζ' (v := ![x, y, z])
    ((eval_kmsRelation_eq_zero_iff n _).mpr hrel)
  · rw [kms_iff_cleared hζ.pow_eq_one hx hy (ne_zero_of_one_sub_pow_mul_pow_eq hxn hrel) hxn]
    refine (eval₂_kmsCleared_eq_zero_iff n ζ ![x, y, z]).mp ?_
    rw [eval₂_mul] at key
    refine (mul_eq_zero.mp key).resolve_left ?_
    simpa [hx, hy, sub_eq_zero] using hxn.symm
  · filter_upwards [H] with v hv hvrel
    rw [eval_kmsRelation_eq_zero_iff] at hvrel
    rw [eval₂_mul, mul_eq_zero, or_iff_not_imp_left]
    intro h
    obtain ⟨⟨h0, h1⟩, h0n⟩ : (v 0 ≠ 0 ∧ v 1 ≠ 0) ∧ 1 ≠ v 0 ^ n := by
      simpa [sub_eq_zero] using h
    exact (eval₂_kmsCleared_eq_zero_iff n ζ₀ v).mpr <|
      (kms_iff_cleared hζ₀.pow_eq_one h0 h1 (ne_zero_of_one_sub_pow_mul_pow_eq h0n.symm hvrel)
        h0n.symm).mp (hv h0 h1 h0n.symm hvrel)

end TauCeti
