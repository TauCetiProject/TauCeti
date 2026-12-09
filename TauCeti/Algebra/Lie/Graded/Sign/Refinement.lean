/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Sign.Factorization

/-!
# Change of character in finite sign factorizations

At a fixed cutoff, the factors depend only on the signs of the retained degrees. When all
retained degrees on which a character vanishes move to one side, that side absorbs the
middle factor. The ratio of negative factors on the two sides recovers the middle factor
in the order used by scattering path products.

The crossing identity follows T. Bridgeland, *Scattering diagrams, Hall algebras and
stability conditions*, [§3.4](https://arxiv.org/html/1603.00416v4#S3.SS4).
Adapted from `Mei/Algebra/Lie/BCH/Sign/WallCrossing.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace TauCeti.PositiveDegrees

variable {N L A : Type*} [AddCommMonoid N] [DecidableEq N] [LieRing L] [LieAlgebra ℚ L]
  [AddCommMonoid A] [LinearOrder A] [IsOrderedAddMonoid A]
  (d : PositiveDegrees N) (ℒ : N → Submodule ℚ L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {k : ℕ} {θ φ ψ : N →+ A}

local notation "G" => BCHGroup (d.truncatedLie ℒ k)

/-- Agreement of signs on the nonzero degrees through order `k` gives the same factors. -/
theorem signFactorizationEquiv_symm_eq_of_sign_eq
    (h : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (θ n) = SignType.sign (φ n))
    (g : G) (s : SignType) :
    ((d.signFactorizationEquiv ℒ θ k).symm g s : G) =
      ((d.signFactorizationEquiv ℒ φ k).symm g s : G) := by
  let a := (d.signFactorizationEquiv ℒ θ k).symm g
  let b (t : SignType) : d.truncatedSignSubgroup ℒ φ k t := ⟨a t, by
    rw [d.mem_truncatedSignSubgroup, ← signSubalgebra_eq_of_sign_eq _ θ φ
      (fun n hn => h n (d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒ hn)) t]
    exact (d.mem_truncatedSignSubgroup ℒ θ).mp (a t).property⟩
  have hb : b = (d.signFactorizationEquiv ℒ φ k).symm g := by
    apply (d.signFactorizationEquiv ℒ φ k).eq_symm_apply.mpr
    simpa only [signFactorizationEquiv_apply, b, a] using
      (d.signFactorizationEquiv ℒ θ k).apply_symm_apply g
  exact congrArg (fun c => (c s : G)) hb

private theorem signFactor_mem_of_refinement (ε : SignType)
    (h : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (φ n) =
      if θ n = 0 then ε else SignType.sign (θ n))
    (g : G) (s : SignType) : (↑((d.signFactorizationEquiv ℒ θ k).symm g s) : G) ∈
      d.truncatedSignSubgroup ℒ φ k (if s = .zero then ε else s) := by
  rw [d.mem_truncatedSignSubgroup]
  refine signSubalgebra_le_of_sign_imp _ θ φ _ _ (fun n hn hs => ?_)
    ((d.mem_truncatedSignSubgroup ℒ θ).mp ((d.signFactorizationEquiv ℒ θ k).symm g s).property)
  rw [h n (d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒ hn), ← hs]
  by_cases hz : θ n = 0 <;> simp [hz]

/-- Moving the retained degrees of sign zero to the positive side absorbs the middle factor into
the positive factor, leaving the negative factor fixed. -/
theorem signFactorizationEquiv_symm_of_pos_refinement
    (h : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (φ n) =
      if θ n = 0 then .pos else SignType.sign (θ n)) (g : G) (s : SignType) :
    ((d.signFactorizationEquiv ℒ φ k).symm g s : G) =
      match s with
      | .pos => ((d.signFactorizationEquiv ℒ θ k).symm g .pos : G) *
          ((d.signFactorizationEquiv ℒ θ k).symm g .zero : G)
      | .zero => 1
      | .neg => ((d.signFactorizationEquiv ℒ θ k).symm g .neg : G) := by
  let a := (d.signFactorizationEquiv ℒ θ k).symm g
  have hm := d.signFactor_mem_of_refinement ℒ .pos h g
  let b : ∀ t, d.truncatedSignSubgroup ℒ φ k t
    | .pos => ⟨(a .pos : G) * a .zero, Subgroup.mul_mem _ (hm .pos) (hm .zero)⟩
    | .zero => 1
    | .neg => ⟨a .neg, hm .neg⟩
  have hb : (d.signFactorizationEquiv ℒ φ k).symm g = b := by
    apply (d.signFactorizationEquiv ℒ φ k).symm_apply_eq.mpr
    simpa only [signFactorizationEquiv_apply, b, OneMemClass.coe_one, mul_one, a] using
      (d.signFactorizationEquiv ℒ θ k).apply_symm_apply g |>.symm
  rw [hb]
  cases s <;> rfl

/-- Moving the retained degrees of sign zero to the negative side absorbs the middle factor into
the negative factor, leaving the positive factor fixed. -/
theorem signFactorizationEquiv_symm_of_neg_refinement
    (h : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (φ n) =
      if θ n = 0 then .neg else SignType.sign (θ n)) (g : G) (s : SignType) :
    ((d.signFactorizationEquiv ℒ φ k).symm g s : G) =
      match s with
      | .pos => ((d.signFactorizationEquiv ℒ θ k).symm g .pos : G)
      | .zero => 1
      | .neg => ((d.signFactorizationEquiv ℒ θ k).symm g .zero : G) *
          ((d.signFactorizationEquiv ℒ θ k).symm g .neg : G) := by
  let a := (d.signFactorizationEquiv ℒ θ k).symm g
  have hm := d.signFactor_mem_of_refinement ℒ .neg h g
  let b : ∀ t, d.truncatedSignSubgroup ℒ φ k t
    | .pos => ⟨a .pos, hm .pos⟩
    | .zero => 1
    | .neg => ⟨(a .zero : G) * a .neg, Subgroup.mul_mem _ (hm .zero) (hm .neg)⟩
  have hb : (d.signFactorizationEquiv ℒ φ k).symm g = b := by
    apply (d.signFactorizationEquiv ℒ φ k).symm_apply_eq.mpr
    simpa only [signFactorizationEquiv_apply, b, OneMemClass.coe_one, mul_one, mul_assoc, a] using
      (d.signFactorizationEquiv ℒ θ k).apply_symm_apply g |>.symm
  rw [hb]
  cases s <;> rfl

/-- The quotient of the negative factors, with the negative side on the left, equals the
middle factor at the original character. -/
theorem signFactorizationEquiv_neg_mul_inv_eq_middle
    (hpos : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (φ n) =
      if θ n = 0 then .pos else SignType.sign (θ n))
    (hneg : ∀ n ∈ d.cutoff k \ {0}, SignType.sign (ψ n) =
      if θ n = 0 then .neg else SignType.sign (θ n)) (g : G) :
    ((d.signFactorizationEquiv ℒ ψ k).symm g .neg : G) *
        ((d.signFactorizationEquiv ℒ φ k).symm g .neg : G)⁻¹ =
      ((d.signFactorizationEquiv ℒ θ k).symm g .zero : G) := by
  rw [d.signFactorizationEquiv_symm_of_neg_refinement ℒ hneg g .neg,
    d.signFactorizationEquiv_symm_of_pos_refinement ℒ hpos g .neg]
  exact mul_inv_cancel_right _ _

end TauCeti.PositiveDegrees
