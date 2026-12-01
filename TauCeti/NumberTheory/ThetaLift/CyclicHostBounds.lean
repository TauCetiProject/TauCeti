/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.FrobeniusRiesz.DyadicConductor
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.NumberTheory.ThetaLift.AuxiliaryPrimeWindows

/-!
# Uniform conductor and root discriminant bounds for cyclic hosts

The auxiliary-prime search bounds the product of the auxiliary primes, while the level
of the dyadic layer grows at most polynomially. Together these yield a conductor
bound for the thin prime-sum cutoff and a root discriminant bound for the theta chain.
The threshold is uniform in the ambient cyclotomic field, the layer and both primes.

The scales are those of Levent Alpöge's `UpperTheory.Top.GChi` in
`Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean` in the [formal proof][source].

[source]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open Filter Real NumberField TauCeti.ClassFieldTheory

namespace TauCeti.FrobeniusRiesz

/-- Fix the base conductor `f`. At large scales `x`, the auxiliary-prime logarithm budget
and the polynomial layer bound give the logarithmic conductor and root discriminant bounds
for the actual two-prime dyadic fixed field. The logarithm budget is the upper bound supplied
by `eventually_auxiliary_prime_window_bounds` at search scales `Y ≤ x`. -/
theorem eventually_log_conductor_rootDiscr_dyadicHost_le {ε : ℝ} (hε : 0 < ε) (f : ℕ) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {N n q d : ℕ} [NeZero N] {L : Type} [Field L] [NumberField L]
        [IsCyclotomicExtension {N} ℚ L] (M : IntermediateField ℚ L),
        Ideal.absNorm (abelianConductor ℚ M).finitePart = f →
        ∀ (_ : 1 ≤ n) (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N),
          q.Prime → d.Prime → q % 4 = 3 → d % 4 = 3 →
          ((2 ^ (n + 2) : ℕ) : ℝ) ≤ x ^ A →
          log (q : ℝ) + log (d : ℝ) ≤ x ^ (ε / 5) * (1 + log x ^ 2) →
          let E := dyadicHost M {q, d} h₂ hQ
          log (Ideal.absNorm (abelianConductor ℚ E).finitePart : ℝ) ≤ 2 * x ^ (ε / 5) * log x ^ 2 ∧
          log (rootDiscr E) ≤ x ^ ε / 8 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_log_cyclic_host_conductor_le hε.le f A,
    eventually_mul_log_pow_le_rpow 16 2 (show 0 < 4 * ε / 5 by positivity)]
    with x hx hcond hlog N n q d _ L _ _ _ M hf hn h₂ hQ hq hd hq₄ hd₄ hlevel hqdlog
  let : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  let E := dyadicHost M {q, d} h₂ hQ
  let S := (2 ^ (n + 2)).lcm f
  have hS : 0 < S := Nat.lcm_pos (by positivity) (hf ▸ NeZero.pos _)
  have heq := absNorm_abelianConductor_finitePart_dyadicHost M hn h₂ hQ hq hd hq₄ hd₄
  rw [hf] at heq
  have hdvd : Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ S * q * d := by
    rw [heq, mul_assoc]
    exact (Nat.lcm_dvd_mul S (q.lcm d)).trans (Nat.mul_dvd_mul_left S (Nat.lcm_dvd_mul q d))
  have hcond' := hcond _ q d _ (Nat.mul_pos (Nat.mul_pos hS hq.pos) hd.pos) hdvd hlevel hqdlog
  refine ⟨hcond', ?_⟩
  have hlogrd := Real.log_le_log (zero_lt_one.trans_le (TauCeti.NumberField.one_le_rootDiscr E))
    (rootDiscr_le_absNorm_abelianConductor_finitePart E)
  refine hlogrd.trans (hcond'.trans ?_)
  calc
    2 * x ^ (ε / 5) * log x ^ 2 = x ^ (ε / 5) * (16 * log x ^ 2) / 8 := by ring
    _ ≤ x ^ (ε / 5) * x ^ (4 * ε / 5) / 8 := by gcongr
    _ = x ^ ε / 8 := by rw [← rpow_add hx, show ε / 5 + 4 * ε / 5 = ε by ring]

end TauCeti.FrobeniusRiesz
