/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dot.Action

/-!
# Functions determined by the denominator identity

Let `Q⁺` be the positive cone in the weight lattice `X` of a Cartan datum, and let `p : X → M` be a
function supported on `Q⁺`. For `λ` dominant and any weight `ν`, only finitely many terms of the
alternating sum `∑_w (-1)^ℓ(w) p(w ∘ λ - ν)` over the Weyl group are nonzero, where `∘` is the dot
action. For `λ = 0` the term of `w = 1` is `p(-ν)`, and the others are values of `p` at elements of
smaller height. So these sums determine `p`.

One such function is `p(ξ) = dim M(0)_(-ξ)`, which is `dim M(μ)_(μ - ξ)` for every Verma module
`M(μ)`; for the quantized enveloping algebra the parameter `q` has to be generic. Another, in finite
type, is the Kostant partition function. For both, the sum for `λ = 0` is `1` if `ν = 0` and `0`
otherwise, which is the denominator identity.

## Main results

* `TauCeti.CartanDatum.IsDominant.finite_setOf_exists_degreeWeight_eq_dotAction_sub`: for `λ`
  dominant, only finitely many `w ∘ λ` lie in `ν + Q⁺`.
* `TauCeti.CartanDatum.IsDominant.finite_setOf_apply_dotAction_sub_ne_zero`: the alternating sums
  are finite.
* `TauCeti.CartanDatum.eq_of_finsum_dotAction_eq`: two functions supported on `Q⁺` with the same
  alternating sums are equal.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §10.4.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y M : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y}

/-- For `λ` dominant and any weight `ν`, only finitely many `w ∘ λ` lie in `ν + Q⁺`. -/
theorem IsDominant.finite_setOf_exists_degreeWeight_eq_dotAction_sub {lam : X}
    (hlam : D.IsDominant lam) (ν : X) :
    {w : D.weylGroup | ∃ γ : ι →₀ ℕ, D.degreeWeight γ = D.dotAction w lam - ν}.Finite := by
  refine ((D.finite_setOf_exists_add_eq_and_exists_eq_sub lam ν).preimage
    hlam.dotAction_left_injective.injOn).subset fun w ⟨δ, hδ⟩ => ⟨?_, δ, ?_⟩
  · obtain ⟨γ, -, hγ⟩ := hlam.exists_dotAction_add_eq w
    exact ⟨γ, D.degreeWeight_def γ ▸ hγ⟩
  · exact D.degreeWeight_def δ ▸ hδ

/-- For `λ` dominant and `p` supported on `Q⁺`, only finitely many `p(w ∘ λ - ν)` are nonzero. -/
theorem IsDominant.finite_setOf_apply_dotAction_sub_ne_zero [Zero M] {p : X → M} {lam : X}
    (hlam : D.IsDominant lam) (hp : ∀ ξ, p ξ ≠ 0 → ∃ γ : ι →₀ ℕ, D.degreeWeight γ = ξ) (ν : X) :
    {w : D.weylGroup | p (D.dotAction w lam - ν) ≠ 0}.Finite :=
  (hlam.finite_setOf_exists_degreeWeight_eq_dotAction_sub ν).subset fun _ hw => hp _ hw

/-- **A function supported on `Q⁺` is determined by its alternating sums**
`∑_w (-1)^ℓ(w) p(w ∘ 0 + ξ)`, by induction on the height of `ξ`. -/
theorem eq_of_finsum_dotAction_eq [AddCommGroup M] {p p' : X → M}
    (hp : ∀ ξ, p ξ ≠ 0 → ∃ γ : ι →₀ ℕ, D.degreeWeight γ = ξ)
    (hp' : ∀ ξ, p' ξ ≠ 0 → ∃ γ : ι →₀ ℕ, D.degreeWeight γ = ξ)
    (h : ∀ ξ, ∑ᶠ w : D.weylGroup, (-1 : ℤ) ^ D.weylCoxeterSystem.length w •
        p (D.dotAction w 0 + ξ) =
      ∑ᶠ w : D.weylGroup, (-1 : ℤ) ^ D.weylCoxeterSystem.length w •
        p' (D.dotAction w 0 + ξ)) : p = p' := by
  -- It suffices to consider `ξ ∈ Q⁺`.
  suffices key : ∀ γ : ι →₀ ℕ, p (D.degreeWeight γ) = p' (D.degreeWeight γ) by
    funext ξ
    by_cases hξ : ∃ γ : ι →₀ ℕ, D.degreeWeight γ = ξ
    · obtain ⟨γ, rfl⟩ := hξ
      exact key γ
    · rw [not_ne_iff.mp fun h0 => hξ (hp ξ h0), not_ne_iff.mp fun h0 => hξ (hp' ξ h0)]
  intro γ
  induction hn : γ.degree using Nat.strong_induction_on generalizing γ with
  | _ n ih
  subst hn
  -- In the sums at `γ`, the terms with `w ≠ 1` have smaller height.
  have hterm (w : D.weylGroup) (hw : w ≠ 1) :
      p (D.dotAction w 0 + D.degreeWeight γ) = p' (D.dotAction w 0 + D.degreeWeight γ) := by
    obtain ⟨c, hc, hcw⟩ := D.isDominant_zero.exists_dotAction_add_eq w
    have hc0 : 0 < c.degree :=
      (Nat.pos_of_ne_zero (D.weylCoxeterSystem.length_eq_zero_iff.not.mpr hw)).trans_le hc
    by_cases hδ : ∃ δ : ι →₀ ℕ, D.degreeWeight δ = D.dotAction w 0 + D.degreeWeight γ
    · obtain ⟨δ, hδ⟩ := hδ
      have hsum : γ = δ + c := D.degreeWeight_injective <| by
        rw [map_add, hδ, add_right_comm, hcw, zero_add]
      rw [← hδ]
      exact ih _ (by rw [hsum, map_add]; omega) δ rfl
    · rw [not_ne_iff.mp fun h0 => hδ (hp _ h0), not_ne_iff.mp fun h0 => hδ (hp' _ h0)]
  have hfin {r : X → M} (hr : ∀ ξ, r ξ ≠ 0 → ∃ γ : ι →₀ ℕ, D.degreeWeight γ = ξ) :
      (Function.support fun w : D.weylGroup => (-1 : ℤ) ^ D.weylCoxeterSystem.length w •
        r (D.dotAction w 0 + D.degreeWeight γ)).Finite := by
    have h0 := D.isDominant_zero.finite_setOf_apply_dotAction_sub_ne_zero hr (-D.degreeWeight γ)
    simp only [sub_neg_eq_add] at h0
    exact h0.subset fun w hw h0 => hw (by simp only [h0, smul_zero])
  have h := h (D.degreeWeight γ)
  rw [← sub_eq_zero, ← finsum_sub_distrib (hfin hp) (hfin hp'),
    finsum_eq_single _ (1 : D.weylGroup) fun w hw => by rw [hterm w hw, sub_self]] at h
  simpa [sub_eq_zero] using h

end TauCeti.CartanDatum
