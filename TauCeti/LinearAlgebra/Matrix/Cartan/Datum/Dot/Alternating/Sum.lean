/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dot.Action
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.Coxeter.Length

/-!
# Functions alternating for the dot action

Let `c : X → S` be a function on the weight lattice of a Cartan datum, with values in an additive
group `S`, such that `c (sᵢ ∘ μ) = -c μ` for every simple reflection `sᵢ` and the dot action `∘`.
Then the support of `c` is stable under the dot action of the Weyl group, and if `S` is a ring, then
`c (w ∘ μ) = (-1)^ℓ(w) c μ` for every `w`. Suppose moreover that `S` is additively torsion-free and
that `c` is supported on `λ - Q⁺`. Then the dot orbit of every weight in the support of `c` contains
a dominant weight. If `S` is a ring and the support contains no dominant weight other than `λ`, then
`c` is determined by `c λ`, and for every function `g` on `X` with values in an `S`-module

`∑ᶠ_μ c(μ) g(μ) = ∑ᶠ_w (-1)^ℓ(w) c(λ) g(w ∘ λ)`,

where `w` runs over the Weyl group, which may be infinite. Here `∑ᶠ` is `finsum`: a sum with
infinitely many nonzero terms is `0` by convention, and no convergence is asserted. The two sums
have the same nonzero terms, so one is finite if and only if the other is.

This is the last step of the proof of the Weyl–Kac character formula: there `c μ` is the coefficient
of the character of the Verma module `M(μ)` in the character of an integrable module, and `g μ` is
the dimension of a weight space of `M(μ)`. The hypothesis on `c` is the conclusion of
`TauCeti.CartanDatum.apply_reflection_sub_root_eq_neg`.

## Main results

* `TauCeti.CartanDatum.apply_dotAction_eq_neg_one_pow_length_mul`: `c (w ∘ μ) = (-1)^ℓ(w) c μ`.
* `TauCeti.CartanDatum.exists_isDominant_dotAction_of_apply_ne_zero`: the dot orbit of a weight in
  the support contains a dominant weight.
* `TauCeti.CartanDatum.finsum_smul_eq_finsum_weylGroup`:
  `∑ᶠ_μ c(μ) g(μ) = ∑ᶠ_w (-1)^ℓ(w) c(λ) g(w ∘ λ)` for every function `g`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §10.4.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y S : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {c : X → S} {lam : X}

section AddGroup

variable [AddGroup S]

/-- The support of a function alternating for the dot action is stable under the dot action. -/
theorem apply_dotAction_ne_zero_iff (halt : ∀ i μ, c (D.dotReflection i μ) = -c μ)
    (w : D.weylGroup) (μ : X) : c (D.dotAction w μ) ≠ 0 ↔ c μ ≠ 0 := by
  induction w using D.weylCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, Equiv.Perm.mul_apply, dotAction_weylCoxeterSystem_simple, halt, neg_ne_zero, ih]

/-- If `c` has values in an additively torsion-free group, is alternating for the dot action and is
supported on `λ - Q⁺`, then the dot orbit of every weight in its support contains a dominant
weight. -/
theorem exists_isDominant_dotAction_of_apply_ne_zero [IsAddTorsionFree S]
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

end AddGroup

section Ring

variable [Ring S]

/-- A function with values in a ring that changes sign under the simple reflections of the dot
action changes by `(-1)^ℓ(w)` under `w`. -/
theorem apply_dotAction_eq_neg_one_pow_length_mul
    (halt : ∀ i μ, c (D.dotReflection i μ) = -c μ) (w : D.weylGroup) (μ : X) :
    c (D.dotAction w μ) = (-1) ^ D.weylCoxeterSystem.length w * c μ := by
  induction w using D.weylCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    have h := map_mul (D.weylCoxeterSystem.lengthPowHom (-1 : S) neg_one_sq)
      (D.weylCoxeterSystem.simple i) w
    simp only [CoxeterSystem.lengthPowHom_apply, CoxeterSystem.length_simple, pow_one,
      neg_one_mul] at h
    rw [h, map_mul, Equiv.Perm.mul_apply, dotAction_weylCoxeterSystem_simple, halt, ih, neg_mul]

/-- **Sums against an alternating function**: let `c` have values in an additively torsion-free
ring, be alternating for the dot action and supported on `λ - Q⁺`, with no dominant weight other
than `λ` in its support. Then `∑ᶠ_μ c(μ) g(μ) = ∑ᶠ_w (-1)^ℓ(w) c(λ) g(w ∘ λ)` for every function
`g` with values in a module. If infinitely many terms are nonzero, both sides are `0` by the
convention for `finsum`. -/
theorem finsum_smul_eq_finsum_weylGroup [IsAddTorsionFree S] {M : Type*} [AddCommMonoid M]
    [Module S M] (halt : ∀ i μ, c (D.dotReflection i μ) = -c μ)
    (hc : ∀ μ, c μ ≠ 0 → ∃ γ : ι →₀ ℕ, μ + Finsupp.linearCombination ℕ D.root γ = lam)
    (hsep : ∀ μ, c μ ≠ 0 → D.IsDominant μ → μ = lam) (g : X → M) :
    ∑ᶠ μ, c μ • g μ =
      ∑ᶠ w : D.weylGroup, ((-1) ^ D.weylCoxeterSystem.length w * c lam) •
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
  rw [← finsum_comp_eq_of_injective hlam.dotAction_left_injective fun μ => c μ • g μ]
  · exact finsum_congr fun w => by rw [apply_dotAction_eq_neg_one_pow_length_mul halt]
  · intro μ hμ
    by_contra h
    exact hμ ((horb μ (left_ne_zero_of_smul h)).imp fun _ h => h.2)

end Ring

end TauCeti.CartanDatum
