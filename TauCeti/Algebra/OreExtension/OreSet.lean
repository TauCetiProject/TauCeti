/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OreLocalization.OreSet
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.GroupTheory.OreLocalization.OreSet

/-!
# Left Ore sets in Ore extensions

A submonoid `S` of a ring is a left Ore set (Mathlib's `OreSet S`) when every `r` and `s ∈ S` have
a common left multiple `s' * r = r' * s` with `s' ∈ S`, and right factors from `S` can be cancelled
on the left by an element of `S`. A domain whose nonzero elements form a left Ore set is a left
Ore domain: when it is nontrivial, Mathlib's `OreLocalization` of it at its non-zero-divisors is
a division ring, its left quotient skew field. This file transfers both properties from a ring
`R` to its Ore extensions.

* For zero skew derivation, a left Ore set `M ⊆ R` with `σ M ⊆ M` stays a left Ore set in
  `R[X; σ]` (`TauCeti.OreExtension.oreSetMapC`), over any semiring `R`. With left coefficients,
  `(∑ dᵢ Xⁱ) * C a = ∑ dᵢ σⁱ(a) Xⁱ`, so the Ore condition for `a ∈ M` and a polynomial reduces to
  the Ore condition in `R` for its coefficients and the elements `σⁱ(a) ∈ M`.
* If `R` is a left Ore domain and `σ` is injective, then `R[X; σ, δ]` is a left Ore domain for
  every skew derivation `δ` (`TauCeti.OreExtension.oreSetNonZeroDivisors`). The proof is a
  Euclidean algorithm: the left Ore condition in `R` makes leading coefficients agree after a
  constant left factor, which gives division with remainder up to a nonzero constant
  (`TauCeti.OreExtension.exists_C_mul_eq_mul_add`), and induction on the degree of the divisor
  produces common left multiples (`TauCeti.OreExtension.exists_mul_eq_mul`).

Ore extensions with zero skew derivation are Jategaonkar's left twisted polynomial extensions
`D[x, ρ]`. Transfinite iterates of these extensions are the building blocks of Jategaonkar's
principal left ideal domains of prescribed right global dimension, which are constructed as Ore
localizations of such iterates.

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Propositions 2.3 and 2.4, pp. 421–422. Proposition 2.4 is the case `δ = 0`
  of `TauCeti.OreExtension.oreSetNonZeroDivisors`; Jategaonkar proves it through the left
  quotient skew field of `R` instead of division with remainder.
-/

public section

namespace TauCeti.OreExtension

open OreLocalization
open scoped nonZeroDivisors

variable {k R : Type*} [CommSemiring k]

/-! ### Left Ore sets of constants -/

section ZeroDerivation

variable [Semiring R] [Algebra k R] {σ : R →ₐ[k] R} {M : Submonoid R} [OreSet M]

/-- **The left Ore condition for constants in `R[X; σ]`.** If `M` is a left Ore set of `R` with
`σ M ⊆ M`, then every `f : R[X; σ]` and `a ∈ M` have a common left multiple
`C a' * f = h * C a` with `a' ∈ M`. -/
theorem exists_C_mul_eq_mul_C (hM : Set.MapsTo σ M M) (f : OreExtension σ 0) (a : M) :
    ∃ (a' : M) (h : OreExtension σ 0), C (a' : R) * f = h * C (a : R) := by
  induction f using induction_on with
  | zero => exact ⟨1, 0, by simp⟩
  | add n b p _ _ ih =>
    obtain ⟨a₁, h₁, h₁eq⟩ := ih
    -- The monomial `b Xⁿ`: the Ore condition in `R` for `b` and `σⁿ a ∈ M`.
    let s : M := ⟨(σ : R → R)^[n] a, hM.iterate n a.property⟩
    have h₂eq : (C (oreDenom b s : R) * monomial n b : OreExtension σ 0) =
        monomial n (oreNum b s) * C (a : R) := by
      rw [C_mul_monomial, monomial_mul_C, ore_eq]
    -- A common left multiple `t * a₁ = u * oreDenom b s` of `a₁` and `oreDenom b s`, with
    -- `t ∈ M`, is a left multiple for the sum.
    set t := oreDenom (a₁ : R) (oreDenom b s)
    set u := oreNum (a₁ : R) (oreDenom b s)
    refine ⟨t * a₁, C (t : R) * h₁ + C u * monomial n (oreNum b s), ?_⟩
    have e₁ : C ((t * a₁ : M) : R) * p = C (t : R) * h₁ * C (a : R) := by
      rw [Submonoid.coe_mul, C_mul, mul_assoc, h₁eq, mul_assoc]
    have e₂ : (C ((t * a₁ : M) : R) * monomial n b : OreExtension σ 0) =
        C u * monomial n (oreNum b s) * C (a : R) := by
      rw [Submonoid.coe_mul, ore_eq, C_mul, mul_assoc, h₂eq, mul_assoc]
    rw [mul_add, add_mul, e₁, e₂, add_comm]

/-- Right factors `C a` with `a ∈ M` can be cancelled on the left by a constant from `M`: if
`p * C a = q * C a` then `C a' * p = C a' * q` for some `a' ∈ M`. -/
private theorem exists_C_mul_eq_C_mul (hM : Set.MapsTo σ M M) {p q : OreExtension σ 0} {a : R}
    (ha : a ∈ M) (hpq : p * C a = q * C a) : ∃ a' : M, C (a' : R) * p = C (a' : R) * q := by
  -- The coefficients satisfy `pᵢ * σⁱ(a) = qᵢ * σⁱ(a)`, so `sᵢ * pᵢ = sᵢ * qᵢ` for some `sᵢ ∈ M`,
  -- and a common left multiple of the finitely many relevant `sᵢ` cancels all of them.
  have hcoeff (i : ℕ) : ∃ s : M, (s : R) * coeff p i = s * coeff q i := by
    have hi := congr_arg (coeff · i) hpq
    simp only [coeff_mul_C] at hi
    exact ore_right_cancel (coeff p i) (coeff q i) ⟨(σ : R → R)^[i] a, hM.iterate i ha⟩ hi
  choose s hs using hcoeff
  obtain ⟨a', ha'⟩ := exists_forall_eq_mul (Finset.range (max p.natDegree q.natDegree + 1)) s
  refine ⟨a', ext fun i ↦ ?_⟩
  rw [coeff_C_mul, coeff_C_mul]
  by_cases hi : i ≤ max p.natDegree q.natDegree
  · obtain ⟨r, hr⟩ := ha' i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [hr, mul_assoc, mul_assoc, hs]
  · rw [not_le, max_lt_iff] at hi
    rw [coeff_eq_zero_of_natDegree_lt hi.1, coeff_eq_zero_of_natDegree_lt hi.2]

/-- **Left Ore sets of constants in `R[X; σ]`.** For zero skew derivation, the image under `C` of
a left Ore set `M` of `R` with `σ M ⊆ M` is a left Ore set of `R[X; σ]`. This is Jategaonkar's
Proposition 2.3. -/
@[instance_reducible]
noncomputable def oreSetMapC (hM : Set.MapsTo σ M M) :
    OreSet (M.map (CRingHom (σ := σ) (δ := 0))) :=
  (nonempty_oreSet_iff.2
    ⟨fun r₁ r₂ s h ↦ by
      obtain ⟨a, ha, has⟩ := Submonoid.mem_map.mp s.property
      rw [← has, CRingHom_eq_C] at h
      obtain ⟨a', ha'⟩ := exists_C_mul_eq_C_mul hM ha h
      exact ⟨⟨CRingHom (a' : R), Submonoid.mem_map_of_mem _ a'.property⟩, by simpa using ha'⟩,
    fun f s ↦ by
      obtain ⟨a, ha, has⟩ := Submonoid.mem_map.mp s.property
      obtain ⟨a', h, heq⟩ := exists_C_mul_eq_mul_C hM f ⟨a, ha⟩
      exact ⟨h, ⟨CRingHom (a' : R), Submonoid.mem_map_of_mem _ a'.property⟩, by
        rw [← has]; simpa using heq⟩⟩).some

end ZeroDerivation

/-! ### Left Ore domains -/

section Domain

variable [Ring R] [Algebra k R] {σ : R →ₐ[k] R} [NoZeroDivisors R] [OreSet R⁰]
  {δ : SigmaDerivation σ}

/-- **Division with remainder up to a nonzero constant.** If `R` is a left Ore domain and `σ` is
injective, then for every `f` and `g ≠ 0` in `R[X; σ, δ]` there are a nonzero `c : R` and
`q`, `r` with `C c * f = q * g + r`, where `r = 0` or `r` has smaller degree than `g`. -/
theorem exists_C_mul_eq_mul_add (hσ : Function.Injective σ) {g : OreExtension σ δ} (hg : g ≠ 0)
    (f : OreExtension σ δ) :
    ∃ c : R, c ≠ 0 ∧ ∃ q r : OreExtension σ δ,
      C c * f = q * g + r ∧ (r = 0 ∨ r.natDegree < g.natDegree) := by
  have hlg : g.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hg
  have : Nontrivial R := ⟨⟨_, _, hlg⟩⟩
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  by_cases hf : f = 0 ∨ f.natDegree < g.natDegree
  · exact ⟨1, one_ne_zero, 0, f, by simp, hf⟩
  simp only [not_or, not_lt] at hf
  obtain ⟨hf0, hfg⟩ := hf
  -- Cancel the leading term: with `k = deg f - deg g`, the left Ore condition in `R` gives
  -- `c₀ * lc f = h₀ * σᵏ (lc g)` with `c₀ ≠ 0`, so `C c₀ * f` and `C h₀ * Xᵏ * g` have the same
  -- degree and leading coefficient.
  set k := f.natDegree - g.natDegree
  let s : R⁰ := ⟨(σ : R → R)^[k] g.leadingCoeff, mem_nonZeroDivisors_of_ne_zero fun h ↦
    hlg ((hσ.iterate k).eq_iff.mp (h.trans (iterate_map_zero σ k).symm))⟩
  set c₀ := (oreDenom f.leadingCoeff s : R)
  set h₀ := oreNum f.leadingCoeff s
  have hore : c₀ * f.leadingCoeff = h₀ * (σ : R → R)^[k] g.leadingCoeff := ore_eq _ _
  have hc₀ : c₀ ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hh₀ : h₀ ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hore
    exact mul_ne_zero hc₀ (leadingCoeff_eq_zero.not.mpr hf0) hore
  have hX : (X ^ k : OreExtension σ δ) ≠ 0 := by
    rw [ne_eq, ← leadingCoeff_eq_zero, leadingCoeff_X_pow]
    exact one_ne_zero
  have hdeg : (C h₀ * X ^ k * g).natDegree = (C c₀ * f).natDegree := by
    rw [mul_assoc, natDegree_C_mul hh₀, natDegree_mul hσ hX hg, natDegree_X_pow,
      natDegree_C_mul hc₀]
    omega
  have hlead : (C h₀ * X ^ k * g).leadingCoeff = (C c₀ * f).leadingCoeff := by
    rw [mul_assoc, leadingCoeff_C_mul, leadingCoeff_mul hσ, leadingCoeff_X_pow, natDegree_X_pow,
      one_mul, leadingCoeff_C_mul, hore]
  have hsub := sub_eq_zero_or_natDegree_sub_lt hdeg.symm hlead.symm
  rw [natDegree_C_mul hc₀] at hsub
  rcases hsub with h0 | hlt
  · exact ⟨c₀, hc₀, C h₀ * X ^ k, 0, by rw [add_zero]; exact sub_eq_zero.mp h0, Or.inl rfl⟩
  · obtain ⟨c₁, hc₁, q₁, r₁, h₁, hr₁⟩ := ih _ (hn ▸ hlt) _ rfl
    refine ⟨c₁ * c₀, mul_ne_zero hc₁ hc₀, q₁ + C c₁ * (C h₀ * X ^ k), r₁, ?_, hr₁⟩
    rw [C_mul, mul_assoc, ← sub_add_cancel (C c₀ * f) (C h₀ * X ^ k * g), mul_add, h₁, add_mul,
      add_right_comm, ← mul_assoc, ← mul_assoc]

/-- **The left Ore condition in `R[X; σ, δ]`.** If `R` is a left Ore domain and `σ` is injective,
then every `f` and `g ≠ 0` in `R[X; σ, δ]` have a common left multiple `u * f = v * g` with
`u ≠ 0`. -/
theorem exists_mul_eq_mul (hσ : Function.Injective σ) (f : OreExtension σ δ)
    {g : OreExtension σ δ} (hg : g ≠ 0) : ∃ u v : OreExtension σ δ, u ≠ 0 ∧ u * f = v * g := by
  have := noZeroDivisors (δ := δ) hσ
  induction hn : g.natDegree using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  obtain ⟨c, hc, q, r, hqr, hr⟩ := exists_C_mul_eq_mul_add hσ hg f
  by_cases hr0 : r = 0
  · exact ⟨C c, q, C_eq_zero.not.mpr hc, by rw [hqr, hr0, add_zero]⟩
  -- Otherwise `deg r < deg g`, and a common left multiple `u * g = v * r` of `g` and `r` gives
  -- `(v * C c) * f = (v * q + u) * g`.
  obtain ⟨u, v, hu, huv⟩ := ih _ (hn ▸ hr.resolve_left hr0) g hr0 rfl
  have hv : v ≠ 0 := by
    rintro rfl
    rw [zero_mul] at huv
    exact mul_ne_zero hu hg huv
  exact ⟨v * C c, v * q + u, mul_ne_zero hv (C_eq_zero.not.mpr hc), by
    rw [mul_assoc, hqr, mul_add, ← huv, add_mul, mul_assoc]⟩

/-- **Ore extensions of left Ore domains are left Ore domains.** If the nonzero elements of a
domain `R` form a left Ore set and `σ` is injective, then so do the nonzero elements of
`R[X; σ, δ]`. For zero skew derivation this is Jategaonkar's Proposition 2.4. -/
@[instance_reducible]
noncomputable def oreSetNonZeroDivisors (hσ : Function.Injective σ) :
    OreSet (OreExtension σ δ)⁰ :=
  letI := noZeroDivisors (δ := δ) hσ
  (nonempty_oreSet_iff_of_noZeroDivisors.2 fun f s ↦ by
    cases subsingleton_or_nontrivial (OreExtension σ δ)
    · exact ⟨0, 1, Subsingleton.elim _ _⟩
    obtain ⟨u, v, hu, huv⟩ := exists_mul_eq_mul hσ f (nonZeroDivisors.coe_ne_zero s)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, huv⟩).some

end Domain

end TauCeti.OreExtension
