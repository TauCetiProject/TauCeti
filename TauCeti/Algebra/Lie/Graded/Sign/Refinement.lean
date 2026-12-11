/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Sign.Factorization

/-!
# Changes of signs in truncated BCH factorizations

A character determines the three factors of a group element via the signs on the retained
degrees. Moving the zero degrees to one side absorbs the middle factor into the corresponding
outer factor. In particular, the ratio of the two negative factors gives the middle factor
at a wall.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Algebra/Lie/BCH/Sign/WallCrossing.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace TauCeti.PositiveDegrees

open SignType

variable {N R L A : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [AddCommMonoid A] [LinearOrder A] [IsOrderedAddMonoid A]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {θ φ : N →+ A} {k : ℕ}

local notation "G" => BCHGroup (d.truncatedLie ℒ k)

/-- If every retained degree of sign `s` for `θ` has sign `t` for `φ`,
then the `s`-factor for `θ` belongs to the sign-`t` subgroup for `φ`. -/
theorem signFactor_mem_of_sign_imp (g : G) {s t : SignType}
    (hst : ∀ n ∈ d.cutoff k \ {0}, sign (θ n) = s → sign (φ n) = t) :
    ((d.signFactorizationEquiv ℒ θ k).symm g s : G) ∈ d.truncatedSignSubgroup ℒ φ k t := by
  refine (d.mem_truncatedSignSubgroup ℒ φ).mpr
    (signSubalgebra_le_of_sign_imp _ _ _ _ _
      (fun n hn => hst n (d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒ hn)) ?_)
  exact (d.mem_truncatedSignSubgroup ℒ θ).mp ((d.signFactorizationEquiv ℒ θ k).symm g s).property

/-- Two characters with the same retained signs give the same three factors. -/
theorem signFactorizationEquiv_symm_eq_of_sign_eq (g : G)
    (h : ∀ n ∈ d.cutoff k \ {0}, sign (θ n) = sign (φ n)) (s : SignType) :
    ((d.signFactorizationEquiv ℒ θ k).symm g s : G) =
      ((d.signFactorizationEquiv ℒ φ k).symm g s : G) := by
  let a := (d.signFactorizationEquiv ℒ θ k).symm g
  let b (t : SignType) : d.truncatedSignSubgroup ℒ φ k t :=
    ⟨a t, d.signFactor_mem_of_sign_imp ℒ g fun n hn hs => (h n hn).symm.trans hs⟩
  have hb : b = (d.signFactorizationEquiv ℒ φ k).symm g := by
    apply (d.signFactorizationEquiv ℒ φ k).eq_symm_apply.mpr
    simpa only [signFactorizationEquiv_apply, b, a] using
      (d.signFactorizationEquiv ℒ θ k).apply_symm_apply g
  exact congrArg (fun c => (c s : G)) hb

private theorem signFactor_mem_of_refinement (g : G) (ε s : SignType)
    (h : ∀ n ∈ d.cutoff k \ {0}, sign (φ n) = if θ n = 0 then ε else sign (θ n)) :
    ((d.signFactorizationEquiv ℒ θ k).symm g s : G) ∈
      d.truncatedSignSubgroup ℒ φ k (if s = .zero then ε else s) := by
  apply d.signFactor_mem_of_sign_imp ℒ g
  intro n hn hs
  rw [h n hn, hs]
  by_cases hz : θ n = 0
  · simp [hz, ← hs]
  · have hsne : s ≠ .zero := fun hs0 => hz (sign_eq_zero_iff.mp (hs.trans hs0))
    simp only [ite_eq_right hz, ite_eq_right hsne]

/-- Moving zero degrees to the positive side multiplies the positive factor on the right
by the middle factor. The negative factor is unchanged. -/
theorem signFactorizationEquiv_symm_of_pos_refinement (g : G)
    (h : ∀ n ∈ d.cutoff k \ {0}, sign (φ n) = if θ n = 0 then .pos else sign (θ n))
    (s : SignType) :
    ((d.signFactorizationEquiv ℒ φ k).symm g s : G) =
      match s with
      | .pos => ((d.signFactorizationEquiv ℒ θ k).symm g .pos : G) *
          (d.signFactorizationEquiv ℒ θ k).symm g .zero
      | .zero => 1
      | .neg => (d.signFactorizationEquiv ℒ θ k).symm g .neg := by
  let a := (d.signFactorizationEquiv ℒ θ k).symm g
  have hm := fun t => d.signFactor_mem_of_refinement ℒ g .pos t h
  let b : ∀ t, d.truncatedSignSubgroup ℒ φ k t
    | .pos => ⟨(a .pos : G) * a .zero, mul_mem (by simpa using hm .pos) (by simpa using hm .zero)⟩
    | .zero => 1
    | .neg => ⟨a .neg, by simpa using hm .neg⟩
  have hb : (d.signFactorizationEquiv ℒ φ k).symm g = b := by
    apply (d.signFactorizationEquiv ℒ φ k).symm_apply_eq.mpr
    simpa only [signFactorizationEquiv_apply, b, OneMemClass.coe_one, mul_one, a] using
      ((d.signFactorizationEquiv ℒ θ k).apply_symm_apply g).symm
  rw [hb]
  cases s <;> rfl

/-- Moving zero degrees to the negative side multiplies the negative factor on the left
by the middle factor. The positive factor is unchanged. -/
theorem signFactorizationEquiv_symm_of_neg_refinement (g : G)
    (h : ∀ n ∈ d.cutoff k \ {0}, sign (φ n) = if θ n = 0 then .neg else sign (θ n))
    (s : SignType) :
    ((d.signFactorizationEquiv ℒ φ k).symm g s : G) =
      match s with
      | .pos => (d.signFactorizationEquiv ℒ θ k).symm g .pos
      | .zero => 1
      | .neg => ((d.signFactorizationEquiv ℒ θ k).symm g .zero : G) *
          (d.signFactorizationEquiv ℒ θ k).symm g .neg := by
  let a := (d.signFactorizationEquiv ℒ θ k).symm g
  have hm := fun t => d.signFactor_mem_of_refinement ℒ g .neg t h
  let b : ∀ t, d.truncatedSignSubgroup ℒ φ k t
    | .pos => ⟨a .pos, by simpa using hm .pos⟩
    | .zero => 1
    | .neg => ⟨(a .zero : G) * a .neg, mul_mem (by simpa using hm .zero) (by simpa using hm .neg)⟩
  have hb : (d.signFactorizationEquiv ℒ φ k).symm g = b := by
    apply (d.signFactorizationEquiv ℒ φ k).symm_apply_eq.mpr
    simpa only [signFactorizationEquiv_apply, b, OneMemClass.coe_one, mul_one, mul_assoc, a] using
      ((d.signFactorizationEquiv ℒ θ k).apply_symm_apply g).symm
  rw [hb]
  cases s <;> rfl

/-- The negative factor for `ψ` times the inverse of the negative factor for `φ`
is the middle factor for `θ` when `ψ` sends zero signs to `.neg`, `φ` sends them to
`.pos`, and both preserve the nonzero signs. -/
theorem signFactorizationEquiv_neg_mul_inv_eq_middle {ψ : N →+ A} (g : G)
    (hpos : ∀ n ∈ d.cutoff k \ {0}, sign (φ n) = if θ n = 0 then .pos else sign (θ n))
    (hneg : ∀ n ∈ d.cutoff k \ {0}, sign (ψ n) = if θ n = 0 then .neg else sign (θ n)) :
    ((d.signFactorizationEquiv ℒ ψ k).symm g .neg : G) *
        ((d.signFactorizationEquiv ℒ φ k).symm g .neg : G)⁻¹ =
      ((d.signFactorizationEquiv ℒ θ k).symm g .zero : G) := by
  rw [d.signFactorizationEquiv_symm_of_neg_refinement ℒ g hneg .neg,
    d.signFactorizationEquiv_symm_of_pos_refinement ℒ g hpos .neg]
  exact mul_inv_cancel_right _ _

end TauCeti.PositiveDegrees
