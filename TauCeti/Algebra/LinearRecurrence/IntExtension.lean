/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import TauCeti.Algebra.LinearRecurrence.IntShift
import TauCeti.Algebra.LinearRecurrence.NatShift
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Extending sequences annihilated by a polynomial in the shift from `ℕ` to `ℤ`

Let `M` be a module over a commutative ring `R` and let `p` be a polynomial over `R`. A sequence `f`
with values in `M`, indexed by `ℕ` or by `ℤ`, is annihilated by `p` if `p`, evaluated at the shift
`f ↦ (n ↦ f (n + 1))`, sends `f` to `0`, that is, if `∑ pᵢ • f (n + i) = 0` for all `n`. The
restriction to `ℕ` of a sequence on `ℤ` annihilated by `p` is annihilated by `p`. If the constant
coefficient `p₀` is a unit, then conversely each sequence on `ℕ` annihilated by `p` is the
restriction of exactly one sequence on `ℤ` annihilated by `p`: the values at `-1, -2, …` are found
one after another by solving the relation for its lowest term.

For `M = R`, an exponential polynomial `n ↦ ∑ θ, P θ (n) * θ ^ n`, with units `θ` and `deg (P θ)`
less than the multiplicity of `θ` as a root of `p`, is annihilated by `p` on all of `ℤ`. So if `p₀`
is not a zero divisor, a formula of this kind for a sequence on `ℤ` annihilated by `p` holds at all
integers as soon as it holds on `ℕ`.

For the existence of the extension, the condition that `p₀` is a unit cannot be dropped: `p = X`
annihilates the sequence `1, 0, 0, …` on `ℕ`, but the only sequence on `ℤ` annihilated by `X` is
`0`.

## Main results

* `Polynomial.aeval_funLeft_succ_add_natCast`: evaluating polynomials at the shift commutes with
  restricting a sequence on `ℤ` to the integers `a, a + 1, …`.
* `TauCeti.aeval_funLeft_succ_natCast_eq_zero`: restriction to `ℕ` preserves annihilation by `p`.
* `TauCeti.eq_zero_of_aeval_funLeft_add_one_eq_zero`: if `p₀` kills no nonzero element of `M`, a
  sequence on `ℤ` annihilated by `p` that vanishes for all large `n` is zero.
* `TauCeti.eq_of_aeval_funLeft_add_one_eq_zero`: under the same condition on `p₀`, sequences on `ℤ`
  annihilated by `p` that agree for all large `n` are equal.
* `TauCeti.existsUnique_int_extension`: the unique extension to `ℤ`, for `p₀` a unit.
* `TauCeti.aeval_funLeft_add_one_sum_eval_mul_zpow_eq_zero`: exponential polynomials on `ℤ` are
  annihilated by `p`.
* `TauCeti.eq_sum_eval_mul_zpow_of_aeval_funLeft_add_one_eq_zero`: a closed form valid on `ℕ` is
  valid on `ℤ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Section 4.2, p. 540
  of the author's version.
* M. Beck and R. Sanyal, *Combinatorial Reciprocity Theorems* (2018), Section 4.1, pp. 110–111.
* The statements are adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/RationalSeries/RecurrenceIntExtension.lean`: there
  `eq_of_satisfiesRecurrenceInt`, `existsUnique_int_extension_of_satisfiesRecurrence` and
  `satisfiesRecurrenceInt_expPolySum` are proved for functions with values in a field, with the
  recurrence written in terms of the reversed polynomial.
-/

public section

open Polynomial

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Let `g` be a sequence on `ℤ` and `a : ℤ`. Applying a polynomial in the shift to the sequence
`k ↦ g (a + k)` on `ℕ` is the same as applying it to `g` and evaluating at the integers `a + k`. -/
theorem Polynomial.aeval_funLeft_succ_add_natCast (p : R[X]) (g : ℤ → M) (a : ℤ) :
    aeval (LinearMap.funLeft R M Nat.succ) p (fun k : ℕ ↦ g (a + k)) =
      fun k : ℕ ↦ aeval (LinearMap.funLeft R M fun j : ℤ ↦ j + 1) p g (a + k) := by
  have hF (h : ℤ → M) : LinearMap.funLeft R M (fun k : ℕ ↦ a + (k : ℤ)) h =
      fun k : ℕ ↦ h (a + k) := _root_.funext fun k ↦ LinearMap.funLeft_apply R M _ h k
  -- Restriction to `a, a + 1, …` intertwines the two shifts.
  have h := Module.End.aeval_comp_of_comp_eq (g₂ := LinearMap.funLeft R M Nat.succ)
    (g := LinearMap.funLeft R M fun j : ℤ ↦ j + 1)
    (f := LinearMap.funLeft R M fun k : ℕ ↦ a + (k : ℤ))
    (by ext; simp [LinearMap.funLeft_apply, add_assoc]) p
  simpa only [LinearMap.comp_apply, hF] using LinearMap.congr_fun h g

namespace TauCeti

/-- If a polynomial in the shift annihilates a sequence on `ℤ`, then it annihilates its restriction
to `ℕ`. -/
theorem aeval_funLeft_succ_natCast_eq_zero {p : R[X]} {g : ℤ → M}
    (h : aeval (LinearMap.funLeft R M fun j : ℤ ↦ j + 1) p g = 0) :
    aeval (LinearMap.funLeft R M Nat.succ) p (fun n : ℕ ↦ g n) = 0 := by
  simpa [h, Pi.zero_def] using aeval_funLeft_succ_add_natCast p g 0

/-- Let `p` be a polynomial over `R` whose constant coefficient `p₀` kills no nonzero element of the
`R`-module `M`. If `p`, evaluated at the shift, annihilates a sequence `ℤ → M` that is zero for all
large `n`, then the sequence is zero. This is the analogue on `ℤ` of
`TauCeti.eq_zero_of_aeval_funLeft_succ_eq_zero`. -/
theorem eq_zero_of_aeval_funLeft_add_one_eq_zero {p : R[X]}
    (hp : ∀ x : M, p.coeff 0 • x = 0 → x = 0) {g : ℤ → M} {n₀ : ℤ} (hg : ∀ n, n₀ ≤ n → g n = 0)
    (h : aeval (LinearMap.funLeft R M fun j : ℤ ↦ j + 1) p g = 0) : g = 0 := by
  ext m
  have key : (fun k : ℕ ↦ g (m + k)) = 0 :=
    eq_zero_of_aeval_funLeft_succ_eq_zero hp (n₀ := (n₀ - m).toNat)
      (fun n hn ↦ hg _ (by omega)) (by simp [aeval_funLeft_succ_add_natCast, h, Pi.zero_def])
  simpa using congrFun key 0

end TauCeti

end Semiring

namespace TauCeti

section Extension

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Let `p` be a polynomial over `R` whose constant coefficient `p₀` kills no nonzero element of the
`R`-module `M`. Two sequences `ℤ → M` annihilated by `p`, evaluated at the shift, that agree for all
large `n` are equal. -/
theorem eq_of_aeval_funLeft_add_one_eq_zero {p : R[X]} (hp : ∀ x : M, p.coeff 0 • x = 0 → x = 0)
    {g₁ g₂ : ℤ → M} (h₁ : aeval (LinearMap.funLeft R M fun j : ℤ ↦ j + 1) p g₁ = 0)
    (h₂ : aeval (LinearMap.funLeft R M fun j : ℤ ↦ j + 1) p g₂ = 0) {n₀ : ℤ}
    (h : ∀ n, n₀ ≤ n → g₁ n = g₂ n) : g₁ = g₂ :=
  sub_eq_zero.1 (eq_zero_of_aeval_funLeft_add_one_eq_zero hp
    (fun n hn ↦ by rw [Pi.sub_apply, h n hn, sub_self]) (by rw [map_sub, h₁, h₂, sub_zero]))

/-- **Unique extension to `ℤ`.** Let `p` be a polynomial whose constant coefficient is a unit. Every
sequence on `ℕ` annihilated by `p`, evaluated at the shift, is the restriction of exactly one
sequence on `ℤ` annihilated by `p`. -/
theorem existsUnique_int_extension {p : R[X]} (hp : IsUnit (p.coeff 0)) {f : ℕ → M}
    (hf : aeval (LinearMap.funLeft R M Nat.succ) p f = 0) :
    ∃! g : ℤ → M, aeval (LinearMap.funLeft R M fun j : ℤ ↦ j + 1) p g = 0 ∧
      ∀ n : ℕ, g n = f n := by
  set S := LinearMap.funLeft R M Nat.succ
  -- `X` is invertible modulo `p`, so the shift is invertible on the sequences annihilated by `p`.
  have hcop : IsCoprime p X := by
    rw [coeff_zero_eq_eval_zero] at hp
    simpa using ((isCoprime_X_sub_C_iff_isUnit_eval p).2 hp).symm
  obtain ⟨u, hu⟩ : IsUnit (S.restrict (Module.End.mapsTo_ker_aeval S p)) := by
    simpa using isUnit_aeval_of_isCoprime (Module.End.aeval_restrict_ker_aeval S p) hcop
  -- The value at `m` is the value at `0` of the `m`-th power of the shift applied to `f`.
  let v (m : ℤ) : LinearMap.ker (aeval S p) := (u ^ m).val ⟨f, LinearMap.mem_ker.2 hf⟩
  let g (m : ℤ) : M := (v m : ℕ → M) 0
  have hg (m : ℤ) : (fun k : ℕ ↦ g (m + k)) = v m := by
    ext k
    have hk : (v (m + k) : ℕ → M) = (S ^ k) (v m) := by
      simp only [v, add_comm m, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, hu,
        mul_apply_eq_comp]
      rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply]
    simp [g, hk, S]
  have hgp : aeval (LinearMap.funLeft R M fun j : ℤ ↦ j + 1) p g = 0 := by
    ext m
    have h := congrFun (aeval_funLeft_succ_add_natCast p g m) 0
    rw [hg, LinearMap.mem_ker.1 (v m).property] at h
    simpa using h.symm
  have hgf (n : ℕ) : g n = f n := by simpa [v] using congrFun (hg 0) n
  exact ⟨g, ⟨hgp, hgf⟩, fun g' ⟨hg'p, hg'f⟩ ↦ eq_of_aeval_funLeft_add_one_eq_zero
    (fun _ ↦ hp.smul_eq_zero.1) hg'p hgp fun n hn ↦ by lift n to ℕ using hn; rw [hg'f, hgf]⟩

end Extension

section ExponentialPolynomial

variable {R : Type*} [CommRing R]

/-- **Exponential polynomials on `ℤ`.** Let `s` be a finite set of units and, for `θ ∈ s`, let `P θ`
be a polynomial of degree less than the multiplicity of `θ` as a root of `p`. Then `p`, evaluated at
the shift, annihilates the function `n ↦ ∑ θ ∈ s, P θ (n) * θ ^ n` on `ℤ`. -/
theorem aeval_funLeft_add_one_sum_eval_mul_zpow_eq_zero {p : R[X]} {s : Finset Rˣ} {P : Rˣ → R[X]}
    (hP : ∀ θ ∈ s, (P θ).degree < p.rootMultiplicity (θ : R)) :
    aeval (LinearMap.funLeft R R fun j : ℤ ↦ j + 1) p
      (fun n : ℤ ↦ ∑ θ ∈ s, (P θ).eval (n : R) * ((θ ^ n : Rˣ) : R)) = 0 := by
  rw [← Finset.sum_fn, map_sum]
  refine Finset.sum_eq_zero fun θ hθ ↦ ?_
  refine Module.End.aeval_apply_eq_zero_of_dvd (p.pow_rootMultiplicity_dvd (θ : R)) ?_
  rw [← LinearMap.mem_ker, ← Module.End.genEigenspace_nat_eq_ker_aeval]
  exact eval_intCast_mul_zpow_mem_genEigenspace θ (hP θ hθ)

/-- Let `p` be a polynomial whose constant coefficient is not a zero divisor, and let `g` be a
sequence on `ℤ` annihilated by `p`, evaluated at the shift. If `g n = ∑ θ ∈ s, P θ (n) * θ ^ n` for
all `n ≥ 0`, with units `θ` and `deg (P θ)` less than the multiplicity of `θ` as a root of `p`, then
this holds for all integers `n`. -/
theorem eq_sum_eval_mul_zpow_of_aeval_funLeft_add_one_eq_zero {p : R[X]}
    (hp : p.coeff 0 ∈ nonZeroDivisors R) {s : Finset Rˣ} {P : Rˣ → R[X]}
    (hP : ∀ θ ∈ s, (P θ).degree < p.rootMultiplicity (θ : R)) {g : ℤ → R}
    (hg : aeval (LinearMap.funLeft R R fun j : ℤ ↦ j + 1) p g = 0)
    (h : ∀ n : ℕ, g n = ∑ θ ∈ s, (P θ).eval (n : R) * (θ : R) ^ n) (n : ℤ) :
    g n = ∑ θ ∈ s, (P θ).eval (n : R) * ((θ ^ n : Rˣ) : R) := by
  have hp' (x : R) (hx : p.coeff 0 • x = 0) : x = 0 := by
    rwa [smul_eq_mul, mul_left_mem_nonZeroDivisors_eq_zero_iff hp] at hx
  refine congrFun (eq_of_aeval_funLeft_add_one_eq_zero hp' hg
    (aeval_funLeft_add_one_sum_eval_mul_zpow_eq_zero hP) (n₀ := 0) fun k hk ↦ ?_) n
  lift k to ℕ using hk
  simp [h]

end ExponentialPolynomial

end TauCeti
