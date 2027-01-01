/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.Kummer.Pairing
public import TauCeti.NumberTheory.Padics.PadicVal.Rat

/-!
# Radicals of primes over abelian extensions of `ℚ`

Let `K` be an abelian extension of `ℚ` which contains a primitive `n`-th root of unity, with
`n ≠ 0`. Roots `α p ^ n = p` of finitely many primes in a normal extension of `K` can be moved
simultaneously: for all `n`-th roots of unity `ξ p` of `K`, some automorphism over `K` sends every
`α p` to `ξ p ^ 2 * α p`. The squares are needed: over `ℚ(ζ₈)` the number `2` is a square.

The reason is that a rational number `a` with an `E`-th root in an abelian extension of `ℚ`
satisfies `a ^ 2 = b ^ E` for a rational `b`.

## Main results

* `NumberField.exists_rat_pow_eq_sq_of_pow_eq`: that description of the rationals with an `E`-th
  root.
* `NumberField.exists_algEquiv_forall_apply_eq_sq_mul_of_pow_eq_prime`: the automorphism.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, arXiv:2205.06510, Theorem 13.3,
  pp. 39–41. The results here are the Kummer step of a route to the divisibility of the orders of
  finitely many primes modulo further primes.
-/

public section

open ComplexConjugate

namespace NumberField

/-- Let `K` be an abelian extension of `ℚ`. If a rational number `a` is an `E`-th power in `K`,
then `a ^ 2` is an `E`-th power in `ℚ`. -/
theorem exists_rat_pow_eq_sq_of_pow_eq {K : Type*} [Field K] [CharZero K] [IsAbelianGalois ℚ K]
    {E : ℕ} [NeZero E] {a : ℚ} {g : K} (hg : g ^ E = algebraMap ℚ K a) :
    ∃ b : ℚ, b ^ E = a ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by rw [zero_pow (NeZero.ne E), zero_pow two_ne_zero]⟩
  have hg0 : g ≠ 0 := fun h ↦ ha <| (algebraMap ℚ K).injective <| by
    rw [← hg, h, zero_pow (NeZero.ne E), map_zero]
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hf : Function.Injective f := f.toRingHom.injective
  -- Complex conjugation restricts to `K` along `f`, so `ℂ` is given the algebra structure of `f`.
  let := f.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℂ := .of_algebraMap_eq' f.comp_algebraMap.symm
  have halg (x : K) : algebraMap K ℂ x = f x := rfl
  set c : K ≃ₐ[ℚ] K := (Complex.conjAe.restrictScalars ℚ).restrictNormal K
  have hc (x : K) : f (c x) = conj (f x) := by
    rw [← halg, ← halg]
    exact AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) K x
  have hcroot (ω : K) (hω : ω ^ E = 1) : c ω = ω⁻¹ := hf <| by
    rw [hc, map_inv₀, Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hω, map_one]) (NeZero.ne E))]
  -- The Galois group is abelian, so every automorphism fixes the "norm" `g * c g`.
  have hfix (t : K ≃ₐ[ℚ] K) : t (g * c g) = g * c g := by
    set ω : K := t g / g with hωdef
    have hω : ω ^ E = 1 := by
      rw [hωdef, div_pow, ← map_pow, hg, t.commutes, div_self]
      exact (map_ne_zero _).mpr ha
    have htg : t g = ω * g := (div_mul_cancel₀ _ hg0).symm
    have hω0 : ω ≠ 0 := div_ne_zero ((map_ne_zero t).mpr hg0) hg0
    have h : t (c g) = c (t g) := by
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_comm' c t]
    rw [map_mul, h, htg, map_mul, hcroot ω hω]
    field_simp
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (g * c g)).mpr hfix
  refine ⟨b, (algebraMap ℚ K).injective ?_⟩
  rw [map_pow, map_pow, hb, mul_pow, ← map_pow c, hg, c.commutes, sq]

/-- **Simultaneous moving of radicals of primes.** Let `K` be an abelian extension of `ℚ`
containing a primitive `n`-th root of unity, with `n ≠ 0`, and let `α p` be `n`-th roots of the
primes `p` of a finite set `S` in a normal extension `F` of `K`. For all `n`-th roots of unity
`ξ p` of `K`, some automorphism of `F` over `K` sends every `α p` to `ξ p ^ 2 * α p`. -/
theorem exists_algEquiv_forall_apply_eq_sq_mul_of_pow_eq_prime {K F : Type*} [Field K]
    [CharZero K] [IsAbelianGalois ℚ K] [Field F] [Algebra K F] [Normal K F] {n : ℕ} [NeZero n]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {α : ℕ → F}
    (hα : ∀ p ∈ S, α p ^ n = p) {ξ : ℕ → K} (hξ : ∀ p ∈ S, ξ p ^ n = 1) :
    ∃ σ : F ≃ₐ[K] F, ∀ p ∈ S, σ (α p) = algebraMap K F (ξ p ^ 2) * α p := by
  have : HasEnoughRootsOfUnity K n := ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic K n⟩
  let u (p : S) : Kˣ := Units.mk0 ((p : ℕ) : K) (Nat.cast_ne_zero.mpr (hS p p.property).ne_zero)
  let ξu (p : S) : rootsOfUnity n K := rootsOfUnity.mkOfPowEq (ξ p) (hξ p p.property)
  have hξu (p : S) : ξu p ^ n = 1 := by
    ext
    simpa [ξu] using hξ p p.property
  have hu (p : S) : α p ^ n = algebraMap K F (u p) := by simpa [u] using hα p p.property
  -- A monomial which is an `n`-th power in `K` has `n` dividing twice every exponent.
  have hrel (e : S → ℤ) (y : Kˣ) (hy : y ^ n = ∏ p, u p ^ e p) :
      ∏ p, (ξu p ^ 2) ^ e p = 1 := by
    let e' (p : ℕ) : ℤ := if h : p ∈ S then e ⟨p, h⟩ else 0
    have he' (p : S) : e' p = e p := dite_eq_left p.property
    have hya : (y : K) ^ n = algebraMap ℚ K (∏ p ∈ S, (p : ℚ) ^ e' p) := by
      have := congrArg Units.val hy
      rw [Units.val_pow_eq_pow_val] at this
      rw [this, ← Finset.prod_coe_sort S]
      simp [u, he']
    obtain ⟨b, hb⟩ := exists_rat_pow_eq_sq_of_pow_eq hya
    have hb' : b ^ n = ∏ p ∈ S, (p : ℚ) ^ (e' p * 2) := by
      rw [hb, ← Finset.prod_pow]
      simp_rw [zpow_mul, zpow_two, sq]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    obtain ⟨m, hm⟩ := he' p ▸ Rat.dvd_of_pow_eq_prod_zpow hS _ hb' p.property
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm, hm, zpow_mul, zpow_natCast, hξu,
      one_zpow]
  obtain ⟨σ, hσ⟩ := TauCeti.exists_algEquiv_forall_apply_eq_mul_of_forall_pow_eq_prod_zpow u
    (α := fun p : S ↦ α p) hu (fun p ↦ ξu p ^ 2) hrel
  exact ⟨σ, fun p hp ↦ by simpa [ξu] using hσ ⟨p, hp⟩⟩

end NumberField
