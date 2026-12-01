/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Different
import TauCeti.NumberTheory.ThetaLift.HostDepthBudget

/-!
# The bad-prime depth budget in terms of normalized differents

Away from the auxiliary conductor factor, the normalized different at each finite place of
an abelian host is bounded by the base-two logarithm of the remaining conductor. Consequently
one can use the actual normalized differents in the depth budget for the local terms of a
theta chain, without a separate bound at each place.
-/

public section

open IsDedekindDomain NumberField Filter Real
open scoped AdicCompletionExtension

namespace TauCeti.ThetaLift

/-- The two depth budgets for an abelian host with finite conductor norm `S * Q`, where
`S = lcm (2^(n+2)) f` and `f` is fixed. The second budget charges each prime of `S` using the
normalized different at a chosen place above it, rather than a common upper bound. The threshold
is independent of the host, the layer, the auxiliary factor and the choices of places. -/
theorem eventually_cyclic_host_normalized_different_budget {ε α C : ℝ}
    (hε : 0 < ε) (hα : ε / 5 < α) (hC : 0 < C) (f : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {E : Type} [Field E] [NumberField E] [IsAbelianGalois ℚ E]
      (n Q : ℕ) (m : ℝ),
      let S := (2 ^ (n + 2)).lcm f
      Ideal.absNorm (ClassFieldTheory.abelianConductor ℚ E).finitePart = S * Q →
      S.Coprime Q → log ((S : ℝ) * Q) ≤ 2 * x ^ (ε / 5) * log x ^ 2 → x ^ α ≤ m →
      ∀ w : S.primeFactors → HeightOneSpectrum (𝓞 E),
        (∀ p, Ideal.absNorm ((w p).under (𝓞 ℚ)).asIdeal = p.val) →
        log Q ≤ m ∧
          (∑ p : S.primeFactors, log p.val *
            (2 + (localRootDiscrExp (((w p).under (𝓞 ℚ)).adicCompletion ℚ)
              ((w p).adicCompletion E) : ℝ))) ≤ C * x ^ ε := by
  by_cases hf : f = 0
  · subst f
    apply Filter.Eventually.of_forall
    intro x E _ _ _ n Q m S hcond
    have hzero : S = 0 := by simp [S]
    rw [hzero, zero_mul] at hcond
    exact (NeZero.ne _ hcond).elim
  filter_upwards [eventually_cyclic_host_depth_budget hε hα hC hf] with x hx
  intro E _ _ _ n Q m S hcond hcop hlog hm w hw
  have hQ : Q ≠ 0 := fun h ↦ (NeZero.ne (Ideal.absNorm
    (ClassFieldTheory.abelianConductor ℚ E).finitePart)) (by simp [hcond, h])
  obtain ⟨hl, hd⟩ := hx n m hQ hlog hm
  refine ⟨hl, le_trans ?_ hd⟩
  rw [Finset.sum_mul, ← Finset.sum_coe_sort S.primeFactors (fun p ↦ log p * (2 + logb 2 S))]
  refine Finset.sum_le_sum fun p _ ↦
    mul_le_mul_of_nonneg_left (add_le_add_right ?_ 2) (log_natCast_nonneg p.val)
  have hp := Nat.mem_primeFactors.mp p.property
  exact ClassFieldTheory.localRootDiscrExp_le_logb_of_conductor_factorization hcond (w p)
    (by rw [hw]; exact fun h ↦ hp.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp.2.1 h))

end TauCeti.ThetaLift
