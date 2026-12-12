/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
import TauCeti.RepresentationTheory.Coinduced.Pairing

/-!
# The class-sum inner product on coinduced character levels

On a fixed character level, the weighted sum of coefficient pairings is an inner product
when the double coset set and the stabilizers are finite. Both covariance laws are retained:
the inducing representation acts on the left, while the level character acts on the right.
For unitary actions, any class representatives may be used. At a free level the weights
are all one, giving the class-coordinate pairing used for Gram determinants of algebraic
modular forms.

The mass normalization is that of Gross, *Algebraic modular forms*, §4, and
`New.LevelPlaces.LevelForm.inner_eq_stdClassSum` in `Lib/Adelic/AutomorphicForms/PAdicGauge.lean`
of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open TauCeti
open scoped InnerProductSpace

namespace Representation

variable {𝕜 H G V : Type*} [RCLike 𝕜] [Group H] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  (ρ : Representation 𝕜 H V) (φ : H →* G) {K : Subgroup G} (χ : K →* 𝕜)

local notation "C" => (DoubleCoset.Quotient (MonoidHom.range φ : Set G) K)
local notation "S" => (weightSpace (MonoidHom.comp (coind φ ρ) (Subgroup.subtype K)) χ)

section Finite

variable [Finite (DoubleCoset.Quotient (φ.range : Set G) K)]

/-- The mass-weighted inner product on a coinduced character level, in the chosen double
coset representatives. Use `InnerProductSpace.ofCore` to install this inner product locally,
without specifying a global norm on the underlying space of functions. -/
@[instance_reducible]
noncomputable def weightSpaceCoindClassSumInnerCore
    (hstab : ∀ q : C, Finite (mackeySubgroup q.out K φ.range)) : InnerProductSpace.Core 𝕜 S := by
  letI := Fintype.ofFinite C
  let e := weightSpaceCoindEval ρ φ χ (fun q : C ↦ q.out)
  let w (q : C) : ℝ := (Nat.card (mackeySubgroup q.out K φ.range) : ℝ)⁻¹
  have hw (q : C) : 0 < w q := by
    have := hstab q
    exact inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  refine
    { inner := fun f g ↦ ∑ q, (w q : 𝕜) * ⟪e f q, e g q⟫_𝕜
      conj_inner_symm := ?_
      re_inner_nonneg := ?_
      add_left := ?_
      smul_left := ?_
      definite := ?_ }
  · intro f g
    simp only [map_sum, map_mul, RCLike.conj_ofReal, inner_conj_symm]
  · intro f
    simp only [map_sum, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q).le (sq_nonneg _)
  · intro f g h
    simp only [map_add, Pi.add_apply, inner_add_left, mul_add, Finset.sum_add_distrib]
  · intro f g r
    simp only [map_smul, Pi.smul_apply, inner_smul_left]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ mul_left_comm _ _ _
  · intro f hf
    have hs : ∑ q, w q * ‖e f q‖ ^ 2 = 0 := by
      simpa only [map_sum, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, map_zero] using
        congrArg RCLike.re hf
    have hq := (Finset.sum_eq_zero_iff_of_nonneg
      (fun q (_ : q ∈ Finset.univ) ↦ mul_nonneg (hw q).le (sq_nonneg ‖e f q‖))).mp hs
    apply weightSpaceCoindEval_injective ρ φ χ _ DoubleCoset.out_eq'
    rw [map_zero]
    funext q
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (Or.resolve_left
      (mul_eq_zero.mp (hq q (Finset.mem_univ q))) (hw q).ne'))

/-- The inner product of the core is the standard stabilizer-weighted class sum. -/
@[simp]
theorem weightSpaceCoindClassSumInnerCore_inner
    (hstab : ∀ q : C, Finite (mackeySubgroup q.out K φ.range)) (f g : S) :
    (weightSpaceCoindClassSumInnerCore ρ φ χ hstab).inner f g =
      doubleCosetClassSum φ.range K (fun x ↦ ⟪f.val.val x, g.val.val x⟫_𝕜) := by
  let := Fintype.ofFinite C
  rw [doubleCosetClassSum_def, finsum_eq_sum_of_fintype]
  let e := weightSpaceCoindEval ρ φ χ (fun q : C ↦ q.out)
  -- Reduce the core projection, keeping the opaque evaluation map folded.
  change (∑ q : C, (((Nat.card (mackeySubgroup q.out K φ.range) : ℝ)⁻¹ : ℝ) : 𝕜) *
    ⟪e f q, e g q⟫_𝕜) = _
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [e, Algebra.smul_def]

/-- For unitary coefficient actions and a unitary level character, evaluation of the
inner product may use any family of double coset representatives. -/
theorem weightSpaceCoindClassSumInnerCore_inner_eq_finsum
    (hstab : ∀ q : C, Finite (mackeySubgroup q.out K φ.range))
    (hρ : IsInvariantSesqForm ρ (innerₛₗ 𝕜)) (hχ : ∀ k, ‖χ k‖ = 1)
    (c : C → G) (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q) (f g : S) :
    (weightSpaceCoindClassSumInnerCore ρ φ χ hstab).inner f g =
      ∑ᶠ q : C, (Nat.card (mackeySubgroup (c q) K φ.range) : ℚ)⁻¹ •
        ⟪f.val.val (c q), g.val.val (c q)⟫_𝕜 := by
  rw [weightSpaceCoindClassSumInnerCore_inner]
  refine doubleCosetClassSum_eq_finsum (fun _ hx x ↦ ?_) (fun k hk x ↦ ?_) c hc
  · simpa only [innerₛₗ_apply_apply] using hρ.apply_coindV_mul f.val g.val hx x
  · rw [mem_weightSpace_coind_comp_subtype_iff.mp f.property ⟨k, hk⟩ x,
      mem_weightSpace_coind_comp_subtype_iff.mp g.property ⟨k, hk⟩ x,
      inner_smul_left, inner_smul_right, ← mul_assoc]
    have h : (starRingEnd 𝕜) (χ ⟨k, hk⟩) * χ ⟨k, hk⟩ = 1 := by
      simpa only [hχ, RCLike.ofReal_one, one_pow] using RCLike.conj_mul (χ ⟨k, hk⟩)
    rw [h, one_mul]

end Finite

/-- At a free character level the pairing is the ordinary sum of pairings of values at the
class representatives; no stabilizer denominators remain. -/
theorem weightSpaceCoindClassSumInnerCore_inner_eq_sum_of_free [Fintype C]
    (hfree : ∀ x : G, mackeySubgroup x K φ.range = ⊥)
    (hρ : IsInvariantSesqForm ρ (innerₛₗ 𝕜)) (hχ : ∀ k, ‖χ k‖ = 1)
    (c : C → G) (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q) (f g : S) :
    (weightSpaceCoindClassSumInnerCore ρ φ χ
      (fun q ↦ by rw [hfree]; infer_instance)).inner f g =
      ∑ q, ⟪f.val.val (c q), g.val.val (c q)⟫_𝕜 := by
  rw [weightSpaceCoindClassSumInnerCore_inner_eq_finsum ρ φ χ _ hρ hχ c hc,
    finsum_eq_sum_of_fintype]
  simp [hfree]

end Representation
