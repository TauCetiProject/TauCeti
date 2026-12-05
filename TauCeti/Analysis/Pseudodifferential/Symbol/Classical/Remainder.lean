/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic

/-!
# Remainders of classical symbols with finitely many nonzero terms

If every homogeneous term of a classical symbol `a` from index `K` on vanishes, then its remainder
`a - ∑_{j<N} χ(ξ) a_{m-j}` after `N ≥ K` terms equals its remainder after `K` terms
(`TauCeti.ClassicalSymbol.coefficient_remainder_eq_of_term_eq_zero`). Since the remainder after
`N` terms has order `m - N`, these remainders are then smoothing
(`TauCeti.ClassicalSymbol.isSmoothing_remainder_of_term_eq_zero`). In particular, after any
positive number of terms the remainder of the classical symbol
`TauCeti.ClassicalSymbol.ofContDiffHomogeneous f` of a smooth coefficient `f`, homogeneous in the
frequency, is `(1 - χ(ξ)) f(x, ξ)`
(`TauCeti.ClassicalSymbol.coefficient_remainder_ofContDiffHomogeneous`).
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti.ClassicalSymbol

open HomogeneousSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- If every homogeneous term of `a` from index `K` on vanishes, then the remainder after any
`N ≥ K` terms equals the remainder after `K` terms. -/
theorem coefficient_remainder_eq_of_term_eq_zero (a : ClassicalSymbol n V W m)
    (χ : FrequencyCutoff (CoordinateSpace n)) {K N : ℕ} (hK : ∀ k, a.term (k + K) = 0)
    (hN : K ≤ N) (p : CoordinateSpace n × CoordinateSpace n) :
    (a.remainder χ N).coefficient p = (a.remainder χ K).coefficient p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [coefficient_remainder, coefficient_remainder, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range k) fun j _ ↦ by rw [add_comm, hK]; simp, add_zero]

/-- If every homogeneous term of `a` from index `K` on vanishes, then the remainder after any
`N ≥ K` terms is smoothing: it agrees with the remainders after more terms, of arbitrarily
negative order. -/
theorem isSmoothing_remainder_of_term_eq_zero (a : ClassicalSymbol n V W m)
    (χ : FrequencyCutoff (CoordinateSpace n)) {K N : ℕ} (hK : ∀ k, a.term (k + K) = 0)
    (hN : K ≤ N) : (a.remainder χ N).IsSmoothing :=
  Symbol.isSmoothing_iff_forall_nat.2 fun M ↦
    ⟨Symbol.inclusion (by push_cast; linarith) (a.remainder χ (N + M)), funext fun p ↦ by
      rw [Symbol.coefficient_inclusion, coefficient_remainder_eq_of_term_eq_zero a χ hK
        (hN.trans (Nat.le_add_right N M)), coefficient_remainder_eq_of_term_eq_zero a χ hK hN]⟩

/-- After any positive number of terms, the remainder of the classical symbol
`ClassicalSymbol.ofContDiffHomogeneous f` of a smooth coefficient `f`, homogeneous in the frequency,
is `(1 - χ(ξ)) f(x, ξ)`, which vanishes at frequencies of norm at least `2`. -/
theorem coefficient_remainder_ofContDiffHomogeneous
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f)
    (hhom : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ m • f (x, ξ))
    (χ : FrequencyCutoff (CoordinateSpace n)) {N : ℕ} (hN : 1 ≤ N)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ((ofContDiffHomogeneous f hf hhom).remainder χ N).coefficient p = (1 - χ p.2) • f p := by
  rw [coefficient_remainder_eq_of_term_eq_zero _ χ (term_ofContDiffHomogeneous_succ f hf hhom) hN,
    coefficient_remainder]
  obtain ⟨x, ξ⟩ := p
  -- At `ξ = 0` the cutoff vanishes; elsewhere the principal symbol is `f` itself.
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · simp [← coefficient_principal, coefficient_mk'_of_ne_zero _ _ _ hξ, sub_smul]

end TauCeti.ClassicalSymbol
