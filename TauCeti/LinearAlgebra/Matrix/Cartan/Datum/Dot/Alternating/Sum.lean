/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dot.Action

/-!
# Functions alternating for the dot action

Let `c : X → S` be a function on the weight lattice of a Cartan datum, with values in a ring `S`,
such that `c (sᵢ ∘ μ) = -c μ` for every simple reflection `sᵢ` and the dot action `∘`. Then
`c (w ∘ μ) = (-1)^ℓ(w) c μ` for every `w` in the Weyl group. Suppose moreover that `S` has no
additive torsion and that `c` is supported on `λ - Q⁺`. Then the dot orbit of every weight in the
support of `c` contains a dominant weight. If the support contains no dominant weight other than
`λ`, then `c` is determined by `c λ`, and the sums `∑_μ c(μ) g(μ)` are alternating sums over the
Weyl group, which may be infinite.

This is the last step of the proof of the Weyl–Kac character formula: there `c μ` is the coefficient
of the character of the Verma module `M(μ)` in the character of an integrable module, and `g μ` is
the dimension of a weight space of `M(μ)`. The hypothesis on `c` is the conclusion of
`TauCeti.CartanDatum.apply_reflection_sub_root_eq_neg`.

## Main results

* `TauCeti.CartanDatum.apply_dotAction_eq_neg_one_pow_length_mul`: `c (w ∘ μ) = (-1)^ℓ(w) c μ`.
* `TauCeti.CartanDatum.exists_isDominant_dotAction_of_apply_ne_zero`: the dot orbit of a weight in
  the support contains a dominant weight.
* `TauCeti.CartanDatum.finsum_mul_eq_finsum_weylGroup`:
  `∑_μ c(μ) g(μ) = ∑_w (-1)^ℓ(w) c(λ) g(w ∘ λ)` for every function `g`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §10.4.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y S : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Ring S]
  {D : CartanDatum ι X Y} {c : X → S}

/-- A function that changes sign under the simple reflections of the dot action changes by
`(-1)^ℓ(w)` under `w`. -/
theorem apply_dotAction_eq_neg_one_pow_length_mul
    (halt : ∀ i μ, c (D.dotReflection i μ) = -c μ) (w : D.weylGroup) (μ : X) :
    c (D.dotAction w μ) = (-1) ^ D.weylCoxeterSystem.length w * c μ := by
  induction w using D.weylCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, Equiv.Perm.mul_apply, dotAction_weylCoxeterSystem_simple, halt, ih, ← neg_mul]
    congr 1
    rcases D.weylCoxeterSystem.length_simple_mul w i with h | h
    · rw [h, pow_succ, mul_neg_one]
    · rw [← h, pow_succ, mul_neg_one, neg_neg]

/-- The support of a function alternating for the dot action is stable under the dot action. -/
theorem apply_dotAction_ne_zero_iff (halt : ∀ i μ, c (D.dotReflection i μ) = -c μ)
    (w : D.weylGroup) (μ : X) : c (D.dotAction w μ) ≠ 0 ↔ c μ ≠ 0 := by
  rw [apply_dotAction_eq_neg_one_pow_length_mul halt, Ne, neg_one_pow_mul_eq_zero_iff]

variable [IsAddTorsionFree S] {lam : X}

/-- If `c` is alternating for the dot action and supported on `λ - Q⁺`, then the dot orbit of every
weight in its support contains a dominant weight. -/
theorem exists_isDominant_dotAction_of_apply_ne_zero
    (halt : ∀ i μ, c (D.dotReflection i μ) = -c μ)
    (hc : ∀ μ, c μ ≠ 0 → ∃ γ : ι →₀ ℕ, μ + Finsupp.linearCombination ℕ D.root γ = lam)
    {μ : X} (hμ : c μ ≠ 0) : ∃ w, D.IsDominant (D.dotAction w μ) := by
  have horb (w : D.weylGroup) : c (D.dotAction w μ) ≠ 0 :=
    (apply_dotAction_ne_zero_iff halt w μ).mpr hμ
  -- Some weight of the orbit has all its coweights at least `-1`.
  obtain ⟨w, hw⟩ := D.exists_forall_neg_one_le_coweight_dotAction fun w => hc _ (horb w)
  refine ⟨w, D.isDominant_iff.mpr fun i => ?_⟩
  -- The coweight `-1` is excluded: there `sᵢ` fixes the weight, so `c` vanishes.
  have hne : D.coweight (D.dotAction w μ) i ≠ -1 := fun h => horb w <| by
    have h1 := halt i (D.dotAction w μ)
    rwa [D.dotReflection_eq_self_iff.mpr h, self_eq_neg] at h1
  have := hw i
  omega

/-- **Sums against an alternating function**: if `c` is alternating for the dot action and supported
on `λ - Q⁺`, and its support contains no dominant weight other than `λ`, then
`∑_μ c(μ) g(μ) = ∑_w (-1)^ℓ(w) c(λ) g(w ∘ λ)`. -/
theorem finsum_mul_eq_finsum_weylGroup
    (halt : ∀ i μ, c (D.dotReflection i μ) = -c μ)
    (hc : ∀ μ, c μ ≠ 0 → ∃ γ : ι →₀ ℕ, μ + Finsupp.linearCombination ℕ D.root γ = lam)
    (hsep : ∀ μ, c μ ≠ 0 → D.IsDominant μ → μ = lam) (g : X → S) :
    ∑ᶠ μ, c μ * g μ =
      ∑ᶠ w : D.weylGroup, (-1) ^ D.weylCoxeterSystem.length w * c lam *
        g (D.dotAction w lam) := by
  -- Every orbit in the support of `c` contains a dominant weight, which is `λ`.
  have horb (μ : X) (hμ : c μ ≠ 0) : ∃ w, D.IsDominant lam ∧ D.dotAction w lam = μ := by
    obtain ⟨w, hw⟩ := exists_isDominant_dotAction_of_apply_ne_zero halt hc hμ
    have hlam := hsep _ ((apply_dotAction_ne_zero_iff halt w μ).mpr hμ) hw
    refine ⟨w⁻¹, hlam ▸ hw, ?_⟩
    rw [← hlam, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply]
  by_cases h0 : ∀ μ, c μ = 0
  · simp [h0]
  obtain ⟨μ₀, hμ₀⟩ := not_forall.mp h0
  obtain ⟨-, hlam, -⟩ := horb μ₀ hμ₀
  -- So the sum runs over the orbit of `λ`, which `w ↦ w ∘ λ` parametrizes bijectively.
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ (Set.range fun w => D.dotAction w lam)
    fun μ hμ => iff_of_true (Set.mem_univ μ) ((horb μ (left_ne_zero_of_mul hμ)).imp fun _ h => h.2),
    finsum_mem_range hlam.dotAction_left_injective]
  exact finsum_congr fun w => by rw [apply_dotAction_eq_neg_one_pow_length_mul halt]

end TauCeti.CartanDatum
