/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.NumberField.Cyclotomic.SubfieldSplitting
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.InfinitePlace

/-!
# Complete splitting of primes congruent to one modulo `q₁(s) d`

A prime `p ≡ 1 (mod q₁(s) d)` splits completely in any field embedded in the cyclotomic
field of order `q₁(s) d`, in particular in the host `E = K(ζ)`. The level primes are chosen
in the class `1` modulo `q₂(s)²`, and `q₁(s) d` divides `q₂(s)`, so they split completely.

For such `p` this gives the decomposition of `p` in the host: the arithmetic Frobenius is
trivial (`IsArithFrobAt.eq_one_of_ncard_primesOver_eq_finrank` with the splitting theorem), no
automorphism `τ` of `E` over `K` sends a prime `Q` above `p` to its complex
conjugate, and `τ ↦ τ • Q` meets each conjugate pair at most once. If `a * conj a = p * c`
with `c` prime to `p`, the primes above `p` containing `a` are in bijection with the infinite
places (`infinitePlaceEquivPrimesOverMem`, from
`NumberField.InfinitePlace.equivPrimesOverMemOfMulConj`), sending `g • w` to `g • Q` whenever
`g • Q` contains `a`.

These are the facts of `New.Parameters.q_eq_of_modEq_one`, `New.Parameters.frobElem_eq_one`,
`New.Parameters.smul_ne_star`, `New.Parameters.eq_of_smul_eq_or_smul_eq_star` and
`New.Parameters.nonempty_infinitePlace_equiv_finPlace` of `lsernau/grh-lean` (`72fead1`,
`grh/src/New/Derivatives/Field/PrimeDecomposition.lean` and `WeilData.lean`).
-/

public section

open NumberField NumberField.IsCMField Ideal Module IntermediateField Pointwise

namespace TauCeti.OneSidedBound.Parameters

/-- A prime congruent to one modulo `q₁(s) d` has as many primes above it in the cyclotomic
host as the absolute degree of the host. -/
theorem ncard_primesOver_hostField_eq_finrank_of_modEq_one (P : Parameters) (s : ℕ)
    {p : ℕ} [Fact p.Prime] (hp : p ≡ 1 [MOD P.q₁ s * P.d]) :
    ((span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))).ncard = finrank ℚ (P.hostField s) := by
  let n := P.q₁ s * P.d
  let ξ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hξ : IsPrimitiveRoot ξ n :=
    Complex.isPrimitiveRoot_exp n (Nat.mul_ne_zero (P.q₁_pos s).ne' P.prime_d.ne_zero)
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ξ⟯ := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact (IntermediateField.inclusion (P.hostField_le_cyclotomic s hξ)
    ).ncard_primesOver_eq_finrank_of_modEq_one_cyclotomic hp

/-- A prime congruent to one modulo `q₂(s)` has as many primes above it in the cyclotomic
host as the absolute degree of the host. -/
theorem ncard_primesOver_hostField_eq_finrank (P : Parameters) (s : ℕ)
    {p : ℕ} [Fact p.Prime] (hp : p ≡ 1 [MOD P.q₂ s]) :
    ((span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))).ncard = finrank ℚ (P.hostField s) :=
  P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s (hp.of_dvd (P.q₁_mul_d_dvd_q₂ s))

/-- Let `p ≡ 1 (mod q₁(s) d)` be prime and `Q` a prime of the host above `p`. No automorphism
`τ` of the host over `K` sends `Q` to its complex conjugate. -/
theorem smul_ne_complexConj_smul_of_modEq_one (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime]
    (hp : p ≡ 1 [MOD P.q₁ s * P.d]) (τ : P.hostField s ≃ₐ[P.baseField] P.hostField s)
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))) :
    τ.restrictScalars ℚ • Q ≠ (complexConj (P.hostField s)).restrictScalars ℚ • Q := fun h ↦
  P.ne_complexConj_of_apply_baseRoot s (by simp) ((smul_eq_smul_iff_of_ncard_primesOver_eq_finrank
    _ Q (P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hp)).1 h)

/-- Let `p ≡ 1 (mod q₁(s) d)` be prime, `Q` a prime of the host above `p`, and `u`, `v`
automorphisms of the host over `K`. If `v • Q` is `u • Q` or its complex conjugate, then
`u = v`. -/
theorem eq_of_smul_eq_or_eq_complexConj_smul_of_modEq_one (P : Parameters) (s : ℕ) {p : ℕ}
    [Fact p.Prime] (hp : p ≡ 1 [MOD P.q₁ s * P.d])
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s)))
    {u v : P.hostField s ≃ₐ[P.baseField] P.hostField s}
    (h : v.restrictScalars ℚ • Q = u.restrictScalars ℚ • Q ∨ v.restrictScalars ℚ • Q =
      (complexConj (P.hostField s)).restrictScalars ℚ • u.restrictScalars ℚ • Q) : u = v := by
  have hsplit := P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hp
  rcases h with h | h
  · exact (AlgEquiv.restrictScalars_injective ℚ
      ((smul_eq_smul_iff_of_ncard_primesOver_eq_finrank _ Q hsplit).1 h)).symm
  · refine (P.smul_ne_complexConj_smul_of_modEq_one s hp (v * u⁻¹)
      (u.restrictScalars ℚ • Q) ?_).elim
    have e : (v * u⁻¹).restrictScalars ℚ * u.restrictScalars ℚ = v.restrictScalars ℚ := by
      simpa using (map_mul (AlgEquiv.restrictScalarsHom ℚ) (v * u⁻¹) u).symm
    rw [smul_smul, e, h]

/-- Let `p ≡ 1 (mod q₁(s) d)` be prime and let `a * conj a = p * c` in the host, with `c` prime
to `p`. Given an infinite place `w` and a prime `Q` above `p`, this is the bijection of the
infinite places of the host with the primes above `p` that contain `a`, sending `g • w` to
`g • Q` whenever `g • Q` contains `a`. -/
noncomputable def infinitePlaceEquivPrimesOverMem (P : Parameters) (s : ℕ) {p c : ℕ}
    [hp : Fact p.Prime] (hmod : p ≡ 1 [MOD P.q₁ s * P.d])
    {a : 𝓞 (P.hostField s)} (ha : a * ringOfIntegersComplexConj _ a = p * c)
    (hc : p.Coprime c) (w : InfinitePlace (P.hostField s))
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))) :
    InfinitePlace (P.hostField s) ≃
      {R : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s)) | a ∈ R.val} :=
  w.equivPrimesOverMemOfMulConj (c := c) Q
    (P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hmod)
    (by exact_mod_cast hp.out.coprime_iff_not_dvd.1 hc) (by exact_mod_cast ha)

-- Evaluate before simp rewrites the place `g • w`, for instance when `w` is `mk φ`.
/-- If the translate `g • Q` contains `a`, the bijection sends `g • w` to `g • Q`. -/
@[simp↓]
theorem infinitePlaceEquivPrimesOverMem_apply_smul (P : Parameters) (s : ℕ) {p c : ℕ}
    [hp : Fact p.Prime] (hmod : p ≡ 1 [MOD P.q₁ s * P.d])
    {a : 𝓞 (P.hostField s)} (ha : a * ringOfIntegersComplexConj _ a = p * c)
    (hc : p.Coprime c) (w : InfinitePlace (P.hostField s))
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))) (g : Gal(P.hostField s/ℚ))
    (hg : a ∈ g • Q.val) :
    P.infinitePlaceEquivPrimesOverMem s hmod ha hc w Q (g • w) = ⟨g • Q, by simpa using hg⟩ := by
  simpa only [infinitePlaceEquivPrimesOverMem] using
    w.equivPrimesOverMemOfMulConj_apply_smul (c := c) Q
      (P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hmod)
      (by exact_mod_cast hp.out.coprime_iff_not_dvd.1 hc) (by exact_mod_cast ha) g hg

-- Evaluate before simp normalizes the action inside the subtype argument.
/-- If the translate `g • Q` contains `a`, the inverse bijection sends `g • Q` to `g • w`. -/
@[simp↓]
theorem infinitePlaceEquivPrimesOverMem_symm_apply (P : Parameters) (s : ℕ) {p c : ℕ}
    [hp : Fact p.Prime] (hmod : p ≡ 1 [MOD P.q₁ s * P.d])
    {a : 𝓞 (P.hostField s)} (ha : a * ringOfIntegersComplexConj _ a = p * c)
    (hc : p.Coprime c) (w : InfinitePlace (P.hostField s))
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))) (g : Gal(P.hostField s/ℚ))
    (hg : a ∈ (g • Q).val) :
    (P.infinitePlaceEquivPrimesOverMem s hmod ha hc w Q).symm ⟨g • Q, hg⟩ = g • w := by
  simpa only [infinitePlaceEquivPrimesOverMem] using
    w.equivPrimesOverMemOfMulConj_symm_apply (c := c) Q
      (P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hmod)
      (by exact_mod_cast hp.out.coprime_iff_not_dvd.1 hc) (by exact_mod_cast ha) g hg

end TauCeti.OneSidedBound.Parameters
