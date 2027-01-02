/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Field.NegOnePow
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finset.Range
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.Twist
import TauCeti.Algebra.Vertex.Module.Identities
public import TauCeti.RingTheory.Binomial.Convolution

/-!
# P(1) compatible logarithmic reconstruction: Stability

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

@[expose] public section

open Finset

namespace TauCeti.VertexOperator.P1

private theorem choose_flag (a : ℤ) (b c : ℕ) :
    Ring.choose a b * Ring.choose (a - b) c =
      Ring.choose a (b + c) * (Nat.choose (b + c) b : ℤ) := by
  have h := Ring.choose_smul_choose a (n := b + c) (k := b) (by omega)
  rw [nsmul_eq_mul, Nat.add_sub_cancel_left] at h
  rw [mul_comm (Ring.choose a (b + c))]
  exact h.symm

private theorem choose_flag_swap (a : ℤ) (b c : ℕ) :
    Ring.choose a b * Ring.choose (a - b) c =
      Ring.choose a c * Ring.choose (a - c) b := by
  rw [choose_flag, choose_flag, Nat.choose_symm_add, Nat.add_comm c b]

/-- The expansion at infinity of the divided derivative of a Laurent monomial
x^m (x - 1)^l, before its common sign at depth r. -/
theorem stability_infinity_coefficient (m l : ℤ) (i r : ℕ) :
    Ring.choose l r * Ring.choose (m + l - r) i =
      ∑ ab ∈ antidiagonal i,
        Ring.choose m ab.1 * Ring.choose l ab.2 * Ring.choose (l - ab.2) r := by
  rw [show m + l - r = m + (l - r) by ring,
    Ring.add_choose_eq i (Commute.all m (l - (r : ℤ))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [mul_assoc (Ring.choose m ab.1), ← choose_flag_swap l r ab.2]
  ring

/-- The factor from the right chart vanishes when the chosen derivative order exceeds
the allocated order of its original Taylor term. -/
private theorem right_chart_flag (l : ℤ) (r b : ℕ) :
    Ring.choose l r * Ring.choose (r : ℤ) b =
      if b ≤ r then Ring.choose l b * Ring.choose (l - b) (r - b) else 0 := by
  by_cases h : b ≤ r
  · rw [ite_eq_left h, Ring.choose_natCast]
    have h' := Ring.choose_smul_choose l h
    rw [nsmul_eq_mul] at h'
    simpa only [mul_comm (Ring.choose l r)] using h'
  · rw [ite_eq_right h, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
      mul_zero]

/-- The expansion at zero of the same divided derivative, before its common sign.
Terms below the derivative order are interpreted as zero Taylor coefficients. -/
theorem stability_right_coefficient (m l : ℤ) (i r : ℕ) :
    Ring.choose l r * Ring.choose (m + r) i =
      ∑ ab ∈ antidiagonal i, Ring.choose m ab.1 *
        (if ab.2 ≤ r then Ring.choose l ab.2 * Ring.choose (l - ab.2) (r - ab.2) else 0) := by
  classical
  rw [Ring.add_choose_eq i (Commute.all m (r : ℤ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [← right_chart_flag]
  ring

/-- Weighted Vandermonde in the left coordinate. Its extra natural upper index also
accounts for the zero Taylor coefficients below the derivative order. -/
private theorem stability_left_weighted (m n : ℤ) (s a : ℕ) :
    (∑ jk ∈ antidiagonal s,
      Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (jk.1 : ℤ) a) =
      if a ≤ s then Ring.choose m a * Ring.choose (m + n - a) (s - a) else 0 := by
  classical
  by_cases ha : a ≤ s
  · rw [ite_eq_left ha]
    exact TauCeti.Ring.sum_antidiagonal_choose_mul_choose_mul_choose m n s a ha
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun jk hjk ↦ ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- The expansion at one, including the translated input mode with coefficient
choose n k. The full derivative order is retained for every signed upper index. -/
theorem stability_left_coefficient (m n l : ℤ) (i s : ℕ) :
    (∑ jk ∈ antidiagonal s,
      Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (l + jk.1) i) =
      ∑ ab ∈ antidiagonal i, Ring.choose l ab.2 *
        (if ab.1 ≤ s then Ring.choose m ab.1 * Ring.choose (m + n - ab.1) (s - ab.1) else 0) := by
  classical
  calc
    _ = ∑ jk ∈ antidiagonal s, ∑ ab ∈ antidiagonal i,
        Ring.choose l ab.2 *
          (Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (jk.1 : ℤ) ab.1) := by
      refine Finset.sum_congr rfl fun jk _ ↦ ?_
      rw [add_comm l, Ring.add_choose_eq i (Commute.all (jk.1 : ℤ) l), Finset.mul_sum]
      exact Finset.sum_congr rfl fun ab _ ↦ by ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [← Finset.mul_sum, stability_left_weighted]

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- Uniform raw lower truncation in every state is a linear condition on the dual. -/
def rawTruncatedSubmodule : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N)) where
  carrier := {f | ∀ u : V, RhoTruncated B C u f}
  zero_mem' u := ⟨0, fun i _ ↦ map_zero _⟩
  add_mem' {f g} hf hg u := by
    obtain ⟨P, hP⟩ := hf u
    obtain ⟨Q, hQ⟩ := hg u
    exact ⟨min P Q, fun i hi ↦ by
      rw [map_add, hP i (hi.trans (min_le_left _ _)), hQ i (hi.trans (min_le_right _ _)), add_zero]⟩
  smul_mem' z f hf u := by
    obtain ⟨P, hP⟩ := hf u
    exact ⟨P, fun i hi ↦ by rw [map_smul, hP i hi, smul_zero]⟩

private theorem localizationSigned_zero_upper (i : ℤ) (hi : i ≠ 0) :
    localizationSigned 0 i = 0 := by
  by_cases hn : 0 ≤ i
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.toNat ≠ 0)
    simp [localizationSigned, localizationChoose, hn, hk, Ring.choose_zero_succ]
  · simp [localizationSigned, localizationChoose, hn]

/-- Raw lower truncation is preserved by a raw mode on every compatible,
all-state truncated input. The signed raw Jacobi commutator gives an operator-valued bound. -/
theorem coproductDual_preserves_raw_truncation (v : V) (n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : ∀ z : V, RhoTruncated B C z f) :
    coproductDual B C v n f ∈ rawTruncatedSubmodule B C := by
  classical
  intro u
  obtain ⟨K, hK⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨P, hP⟩ := ht u
  choose Q hQ using fun i : ℕ ↦ ht (((A.field u)[[(i : ℤ)]]) v)
  let T := ∑ i ∈ range K, |Q i|
  refine ⟨min P (-n - T), fun m hm ↦ ?_⟩
  have h := raw_reversed_jacobi B C u v 0 m n f hf (ht u) (ht v)
  rw [finsum_eq_single _ (0 : ℤ) (fun i hi ↦ by rw [localizationSigned_zero_upper i hi, zero_smul])] at h
  have h0 : localizationSigned 0 0 = 1 := by simp [localizationSigned, localizationChoose]
  simp only [h0, one_smul, zpow_zero, zero_add, add_zero, sub_zero] at h
  rw [hP m (hm.trans (min_le_left _ _)), map_zero, zero_sub] at h
  have hz (i : ℤ) : localizationChoose m i •
      coproductDual B C (((A.field u)[[i]]) v) (m + n - i) f = 0 := by
    by_cases hn : 0 ≤ i
    · by_cases hi : (K : ℤ) ≤ i
      · simp [hK i hi]
      · have hmem : i.toNat ∈ range K := mem_range.mpr (by omega)
        have hb : |Q i.toNat| ≤ T := Finset.single_le_sum (fun k _ ↦ abs_nonneg (Q k)) hmem
        have hm' := hm.trans (min_le_right _ _)
        have hqi : m + n - i ≤ Q i.toNat := by
          have := neg_abs_le (Q i.toNat)
          omega
        have hq := hQ i.toNat (m + n - i) hqi
        rw [Int.toNat_of_nonneg hn] at hq
        rw [hq, smul_zero]
    · simp [localizationChoose, hn]
  rw [finsum_eq_zero_of_forall_eq_zero hz, neg_eq_zero] at h
  exact h

/-- The actual homogeneous opposite mode inherits raw truncation because it is a finite
linear combination of raw modes. -/
theorem oppositeModeAt_preserves_raw_truncation {p : ℤ} {u : V} (hu : u ∈ A.grading p)
    (n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : ∀ z : V, RhoTruncated B C z f) :
    oppositeModeAt B C p u n f ∈ rawTruncatedSubmodule B C := by
  rw [oppositeModeAt_bounded B C p hu, LinearMap.smul_apply, LinearMap.sum_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (coproductDual_preserves_raw_truncation B C _ _ f hf ht)

/-- Every state preserves the operator-valued lower truncation part of compatibility. -/
theorem oppositeModes_preserves_raw_truncation (u : V) (n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : ∀ z : V, RhoTruncated B C z f) :
    oppositeModes B C n u f ∈ rawTruncatedSubmodule B C := by
  have hu : u ∈ ⨆ d, A.grading d := by rw [A.isInternal_grading.submodule_iSup_eq_top]; trivial
  induction hu using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact (rawTruncatedSubmodule B C).add_mem ha hb
  | mem p u hu =>
    rw [oppositeModes_homogeneous B C n hu]
    exact oppositeModeAt_preserves_raw_truncation B C hu n f hf ht

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

/-- Collect a finite family of Taylor expansions with distinct initial zero strings
against one sequence with finite upper support. -/
private theorem sum_shifted_weighted {X α : Type*} [AddCommGroup X] (A : Finset α)
    (weight : α → ℤ) (shift : α → ℕ) (D : α → ℕ → ℤ) (F : ℕ → X)
    (K : ℕ) (hF : ∀ r ≥ K, F r = 0) :
    (∑ᶠ r : ℕ, (∑ a ∈ A, weight a *
        (if shift a ≤ r then D a (r - shift a) else 0)) • F r) =
      ∑ a ∈ A, weight a • ∑ᶠ j : ℕ, D a j • F (shift a + j) := by
  let G a r := (if shift a ≤ r then D a (r - shift a) else 0) • F r
  have hG (a : α) : (G a).HasFiniteSupport := by
    apply (range K).finite_toSet.subset
    intro r hr
    by_contra hn
    exact hr (by simp [G, hF r (Nat.le_of_not_gt (hn ∘ mem_range.mpr))])
  have hw (a : α) : (fun r ↦ weight a • G a r).HasFiniteSupport :=
    (hG a).subset fun r hr hz ↦ hr (by simp [hz])
  calc
    _ = ∑ᶠ r : ℕ, ∑ a ∈ A, weight a • G a r := by
      refine finsum_congr fun r ↦ ?_
      simp only [G, Finset.sum_smul, mul_smul]
    _ = _ := by
      rw [← sum_finsum_comm A _ (fun a _ ↦ hw a)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← smul_finsum' _ (hG a),
        finsum_shift_nat_of_zero (G a) (shift a) (fun r hr ↦ by
          simp [G, show ¬shift a ≤ r by omega])]
      simp [G]

/-- The complete finite-support correction to the infinity slice. -/
theorem stability_infinity_slice {X : Type*} [AddCommGroup X] (m l : ℤ) (i : ℕ)
    (F : ℕ → X) (K : ℕ) (hF : ∀ r ≥ K, F r = 0) :
    (∑ᶠ r : ℕ, (Ring.choose l r * Ring.choose (m + l - r) i : ℤ) • F r) =
      ∑ ab ∈ antidiagonal i, (Ring.choose m ab.1 * Ring.choose l ab.2 : ℤ) •
        ∑ᶠ r : ℕ, (Ring.choose (l - ab.2) r : ℤ) • F r := by
  simp_rw [stability_infinity_coefficient]
  simpa using sum_shifted_weighted (antidiagonal i)
    (fun ab ↦ Ring.choose m ab.1 * Ring.choose l ab.2) (fun _ ↦ 0)
    (fun ab r ↦ Ring.choose (l - ab.2) r) F K hF

/-- The complete finite-support correction to the right slice, shifting the
Taylor depth by the part of the derivative applied to (x − 1)^l. -/
theorem stability_right_slice {X : Type*} [AddCommGroup X] (m l : ℤ) (i : ℕ)
    (F : ℕ → X) (K : ℕ) (hF : ∀ r ≥ K, F r = 0) :
    (∑ᶠ r : ℕ, (Ring.choose l r * Ring.choose (m + r) i : ℤ) • F r) =
      ∑ ab ∈ antidiagonal i, (Ring.choose m ab.1 * Ring.choose l ab.2 : ℤ) •
        ∑ᶠ j : ℕ, (Ring.choose (l - ab.2) j : ℤ) • F (ab.2 + j) := by
  rw [finsum_congr fun r ↦ ?_]
  · exact sum_shifted_weighted (antidiagonal i)
      (fun ab ↦ Ring.choose m ab.1 * Ring.choose l ab.2) Prod.snd
      (fun ab j ↦ Ring.choose (l - ab.2) j) F K hF
  · rw [stability_right_coefficient]
    congr 1
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    split_ifs <;> ring

/-- The complete finite-support correction to the left slice, collecting the
translated first-slot mode and the original expansion at one by their total depth. -/
theorem stability_left_slice {X : Type*} [AddCommGroup X] (m n l : ℤ) (i : ℕ)
    (F : ℕ → X) (K : ℕ) (hF : ∀ r ≥ K, F r = 0) :
    (∑ᶠ s : ℕ, (∑ jk ∈ antidiagonal s,
      Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (l + jk.1) i : ℤ) • F s) =
      ∑ ab ∈ antidiagonal i, (Ring.choose m ab.1 * Ring.choose l ab.2 : ℤ) •
        ∑ᶠ j : ℕ, (Ring.choose (m + n - ab.1) j : ℤ) • F (ab.1 + j) := by
  rw [finsum_congr fun s ↦ ?_]
  · exact sum_shifted_weighted (antidiagonal i)
      (fun ab ↦ Ring.choose m ab.1 * Ring.choose l ab.2) Prod.fst
      (fun ab j ↦ Ring.choose (m + n - ab.1) j) F K hF
  · rw [stability_left_coefficient]
    congr 1
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    split_ifs <;> ring

end TauCeti.VertexOperator.P1

@[expose] public section

open Finset

namespace TauCeti.VertexOperator.P1

/-- The two natural Taylor depths in the first tensor leg collect on their
antidiagonal whenever the total depth has a cutoff. -/
theorem left_reindex_of_total_cutoff {D : Type*} [AddCommMonoid D]
    (G : ℕ → ℕ → D) (K : ℕ) (hK : ∀ j k, K ≤ j + k → G j k = 0) :
    (∑ᶠ j : ℕ, ∑ᶠ k : ℕ, G j k) =
      ∑ᶠ s : ℕ, ∑ jk ∈ antidiagonal s, G jk.1 jk.2 := by
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K) (fun j hj ↦
    finsum_eq_zero_of_forall_eq_zero fun k ↦ hK j k (by omega))]
  have hrow (j : ℕ) : (∑ᶠ k, G j k) = ∑ k ∈ range K, G j k :=
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (fun k hk ↦ hK j k (by omega))
  simp only [hrow]
  rw [← TauCeti.sum_range_add_antidiagonal_of_support K K (fun jk ↦ G jk.1 jk.2)
    (fun j k h ↦ hK j k (by omega))]
  exact (TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K + K) (fun s hs ↦
    Finset.sum_eq_zero fun jk hjk ↦ hK jk.1 jk.2 (by
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
      omega))).symm

/-- Reorder the actual two first-leg binomial coefficients and their commutator
coefficient to the correction at a single total Taylor depth. -/
theorem left_leg_collect_commutator {D : Type*} [AddCommGroup D]
    (m n l : ℤ) (i K : ℕ) (F : ℕ → D) (hF : ∀ s ≥ K, F s = 0) :
    (∑ᶠ j : ℕ, ∑ᶠ k : ℕ,
      (Ring.choose m j * Ring.choose n k * Ring.choose (l + j) i : ℤ) • F (j + k)) =
      ∑ᶠ s : ℕ, (∑ jk ∈ antidiagonal s,
        Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (l + jk.1) i : ℤ) • F s := by
  rw [left_reindex_of_total_cutoff _ K (fun j k h ↦ by rw [hF _ h, smul_zero])]
  refine finsum_congr fun s ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun jk hjk ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hjk]

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

private theorem stability_outside_identify (z : V) (m n l i : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) (a b : ℕ)
    (F : ℕ → ℂ) (hF : ∀ r, F r = ((-1 : ℂ) ^ r) *
      coproductDual B C z (m + n + l - i - r) f (x ⊗ₜ[ℂ] y))
    (hi : (a : ℤ) + b = i) :
    (∑ᶠ r : ℕ, (Ring.choose (l - b) r : ℤ) • F r) =
      ∑ᶠ r : ℕ, outsideTerm B C z (m + n - a) (l - b) f x y r := by
  refine finsum_congr fun r ↦ ?_
  rw [hF]
  simp only [outsideTerm, ← Int.cast_smul_eq_zsmul ℂ,
    TauCeti.Ring.choose_intCast, smul_eq_mul]
  rw [show m + n - a + (l - b) - r = m + n + l - i - r by omega]
  ring

private theorem stability_left_identify (z : V) (m n l i : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) (a b : ℕ)
    (G : ℕ → ℂ) (hG : ∀ s, G s = f ((((B.field z)[[l + s - i]]) x) ⊗ₜ[ℂ] y))
    (hi : (a : ℤ) + b = i) :
    (∑ᶠ j : ℕ, (Ring.choose (m + n - a) j : ℤ) • G (a + j)) =
      ∑ᶠ j : ℕ, leftTerm B z (m + n - a) (l - b) f x y j := by
  refine finsum_congr fun j ↦ ?_
  rw [hG]
  simp only [leftTerm, ← Int.cast_smul_eq_zsmul ℂ, TauCeti.Ring.choose_intCast,
    smul_eq_mul, Nat.cast_add]
  rw [show l + (↑a + ↑j : ℤ) - i = l - b + j by omega]

private theorem stability_right_identify (z : V) (m n l i : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) (a b : ℕ)
    (H : ℕ → ℂ) (hH : ∀ r, H r = ((-1 : ℂ) ^ (l - (r : ℤ))) *
      f (x ⊗ₜ[ℂ] ((C.field z)[[m + n + r - i]]) y))
    (hi : (a : ℤ) + b = i) :
    (∑ᶠ j : ℕ, (Ring.choose (l - b) j : ℤ) • H (b + j)) =
      ∑ᶠ j : ℕ, rightTerm C z (m + n - a) (l - b) f x y j := by
  refine finsum_congr fun j ↦ ?_
  rw [hH]
  simp only [rightTerm, ← Int.cast_smul_eq_zsmul ℂ, TauCeti.Ring.choose_intCast,
    smul_eq_mul, Nat.cast_add]
  rw [show l - (↑b + ↑j : ℤ) = l - b - j by ring,
    show m + n + (↑b + ↑j : ℤ) - i = m + n - a + j by omega]
  ring

/-- The three actual tensor-dual corrections at a fixed commutator order match
by compatibility of the input functional. The state can be the actual mode product
of the two commutator inputs, with no additional truncation on either tensor factor. -/
theorem stability_iterate_slices (z : V) (m n l : ℤ) (i : ℕ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : RhoTruncated B C z f) (x : M) (y : N) :
    (∑ᶠ r : ℕ, (Ring.choose l r * Ring.choose (m + l - r) i : ℤ) •
      (((-1 : ℂ) ^ r) * coproductDual B C z (m + n + l - i - r) f (x ⊗ₜ[ℂ] y))) =
    (∑ᶠ s : ℕ, (∑ jk ∈ antidiagonal s,
      Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (l + jk.1) i : ℤ) •
      f ((((B.field z)[[l + s - i]]) x) ⊗ₜ[ℂ] y)) +
    (∑ᶠ r : ℕ, (Ring.choose l r * Ring.choose (m + r) i : ℤ) •
      (((-1 : ℂ) ^ (l - (r : ℤ))) * f (x ⊗ₜ[ℂ] ((C.field z)[[m + n + r - i]]) y))) := by
  let F (r : ℕ) := ((-1 : ℂ) ^ r) *
    coproductDual B C z (m + n + l - i - r) f (x ⊗ₜ[ℂ] y)
  let G (s : ℕ) := f ((((B.field z)[[l + s - i]]) x) ⊗ₜ[ℂ] y)
  let H (r : ℕ) := ((-1 : ℂ) ^ (l - (r : ℤ))) *
    f (x ⊗ₜ[ℂ] ((C.field z)[[m + n + r - i]]) y)
  obtain ⟨P, hP⟩ := ht
  let K := (m + n + l - i - P).toNat
  have hF (r : ℕ) (hr : K ≤ r) : F r = 0 := by
    have hr' : m + n + l - i - r ≤ P := by dsimp [K] at hr; omega
    simp [F, hP _ hr']
  obtain ⟨J, hJ⟩ := (B.field z).exists_forall_ncoeff_add_apply_eq_zero x (l - i)
  have hG (s : ℕ) (hs : J ≤ s) : G s = 0 := by
    simp [G, show l + s - i = l - i + s by ring, hJ _ hs]
  obtain ⟨L, hL⟩ := (C.field z).exists_forall_ncoeff_add_apply_eq_zero y (m + n - i)
  have hH (r : ℕ) (hr : L ≤ r) : H r = 0 := by
    simp [H, show m + n + r - i = m + n - i + r by ring, hL _ hr]
  change (∑ᶠ r : ℕ, (Ring.choose l r * Ring.choose (m + l - r) i : ℤ) • F r) =
    (∑ᶠ s : ℕ, (∑ jk ∈ antidiagonal s,
      Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (l + jk.1) i : ℤ) • G s) +
    (∑ᶠ r : ℕ, (Ring.choose l r * Ring.choose (m + r) i : ℤ) • H r)
  rw [stability_infinity_slice m l i F K hF, stability_left_slice m n l i G J hG,
    stability_right_slice m l i H L hH, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [← smul_add]
  congr 1
  have hi : ((ab.1 : ℤ) + (ab.2 : ℤ)) = i := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have ho := stability_outside_identify B C z m n l i f x y ab.1 ab.2 F
    (fun r ↦ by rfl) hi
  have hl := stability_left_identify B z m n l i f x y ab.1 ab.2 G
    (fun s ↦ by rfl) hi
  have hr := stability_right_identify C z m n l i f x y ab.1 ab.2 H
    (fun r ↦ by rfl) hi
  rw [ho, hl, hr]
  exact hf z (m + n - ab.1) (l - ab.2) x y

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

private theorem signed_zero_choose (i : ℤ) (hi : i ≠ 0) : localizationSigned 0 i = 0 := by
  by_cases hn : 0 ≤ i
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.toNat ≠ 0)
    simp [localizationSigned, localizationChoose, hn, hk, Ring.choose_zero_succ]
  · simp [localizationSigned, localizationChoose, hn]

/-- Exchange actual raw modes on a compatible functional, using a common finite bound
on the state product for all choices of the two external mode indices. -/
theorem raw_mode_exchange (u v : V) (p n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (hu : RhoTruncated B C u f) (hv : RhoTruncated B C v f)
    (K : ℕ) (hK : ∀ i : ℕ, K ≤ i → ((A.field u)[[(i : ℤ)]]) v = 0) :
    coproductDual B C u p (coproductDual B C v n f) =
      coproductDual B C v n (coproductDual B C u p f) -
      ∑ i ∈ range K, (Ring.choose p i : ℤ) •
        coproductDual B C (((A.field u)[[(i : ℤ)]]) v) (p + n - i) f := by
  have h := raw_reversed_jacobi B C u v 0 p n f hf hu hv
  rw [finsum_eq_single _ (0 : ℤ) (fun i hi ↦ by rw [signed_zero_choose i hi, zero_smul])] at h
  have h0 : localizationSigned 0 0 = 1 := by simp [localizationSigned, localizationChoose]
  simp only [h0, one_smul, zpow_zero, zero_add, add_zero, sub_zero] at h
  let G (i : ℤ) := localizationChoose p i •
    coproductDual B C (((A.field u)[[i]]) v) (p + n - i) f
  change _ = ∑ᶠ i : ℤ, G i at h
  rw [← TauCeti.finsum_comp_eq_of_injective (g := fun i : ℕ ↦ (i : ℤ))
    (Nat.cast_injective (R := ℤ)) G (fun i hi ↦ by
      have hn : ¬0 ≤ i := fun hn ↦ hi ⟨i.toNat, Int.toNat_of_nonneg hn⟩
      simp [G, localizationChoose, hn]),
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K)
      (fun i hi ↦ by simp [G, hK i hi])] at h
  simp only [G, localizationChoose, Int.natCast_nonneg, ite_true, Int.toNat_natCast,
    Int.cast_smul_eq_zsmul] at h
  rw [← h, sub_sub_cancel]

/-- Signed right-leg exchange summed against the original zero-centered chart, with the
iterate correction in the precise normal form of the stability calculation. -/
theorem right_leg_exchange (u v : V) (m n l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N)
    (K : ℕ) (hK : ∀ i : ℕ, K ≤ i → ((A.field u)[[(i : ℤ)]]) v = 0) :
    (∑ᶠ r : ℕ, rightTerm C u m l (coproductDual B C v n f) x y r) =
      (∑ᶠ r : ℕ, rightTerm C u m l f (translatedMode B v n x) y r) +
      (∑ᶠ r : ℕ, rightTerm C u m l f x (((C.field v)[[n]]) y) r) -
      ∑ i ∈ range K, ∑ᶠ r : ℕ, (Ring.choose l r * Ring.choose (m + r) i : ℤ) •
        (((-1 : ℂ) ^ (l - (r : ℤ))) *
          f (x ⊗ₜ[ℂ] ((C.field (((A.field u)[[(i : ℤ)]]) v))[[m + n + r - i]]) y)) := by
  let z (i : ℕ) := ((A.field u)[[(i : ℤ)]]) v
  let F r := rightTerm C u m l f (translatedMode B v n x) y r
  let G r := rightTerm C u m l f x (((C.field v)[[n]]) y) r
  let H i r := (Ring.choose l r * Ring.choose (m + r) i : ℤ) •
    (((-1 : ℂ) ^ (l - (r : ℤ))) * f (x ⊗ₜ[ℂ] ((C.field (z i))[[m + n + r - i]]) y))
  have hH (i : ℕ) : (H i).HasFiniteSupport := by
    obtain ⟨T, hT⟩ := (C.field (z i)).exists_forall_ncoeff_add_apply_eq_zero y (m + n - i)
    apply (range T).finite_toSet.subset
    intro r hr
    by_contra hn
    have hge := Nat.le_of_not_gt (hn ∘ mem_range.mpr)
    exact hr (by simp [H, show m + n + r - i = m + n - i + r by ring, hT r hge])
  have hsum : (fun r ↦ ∑ i ∈ range K, H i r).HasFiniteSupport := by
    apply ((range K).finite_toSet.biUnion (fun i _ ↦ hH i)).subset
    intro r hr
    by_contra hn
    apply hr
    exact Finset.sum_eq_zero fun i hi ↦ not_not.mp fun hz ↦ hn (Set.mem_iUnion₂.mpr ⟨i, hi, hz⟩)
  have hfg : (fun r ↦ F r + G r).HasFiniteSupport :=
    ((rightTerm_support C u m l f (translatedMode B v n x) y).union
      (rightTerm_support C u m l f x (((C.field v)[[n]]) y))).subset (Function.support_add F G)
  have hterm (r : ℕ) : rightTerm C u m l (coproductDual B C v n f) x y r =
      F r + G r - ∑ i ∈ range K, H i r := by
    have he := congrArg (fun T : Module.End ℂ N ↦ T y)
      (C.lie_ncoeff_field_eq_sum u v (m + r) n hK)
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.sum_apply,
      LinearMap.smul_apply] at he
    have hswap : ((C.field v)[[n]]) (((C.field u)[[m + r]]) y) =
        ((C.field u)[[m + r]]) (((C.field v)[[n]]) y) -
        ∑ i ∈ range K, Ring.choose (m + r) i • ((C.field (z i))[[m + r + n - i]]) y := by
      dsimp only [z]
      rw [← he, sub_sub_cancel]
    simp only [F, G, rightTerm, coproductDual_apply_tmul]
    rw [hswap, TensorProduct.tmul_sub, map_sub, TensorProduct.tmul_sum, map_sum]
    simp only [mul_add, mul_sub, Finset.mul_sum, H, z]
    rw [← add_sub_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [← Int.cast_smul_eq_zsmul ℂ, Int.cast_mul, TauCeti.Ring.choose_intCast, smul_eq_mul]
    rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul]
    rw [show m + ↑r + n - ↑i = m + n + r - i by ring]
    ring
  rw [finsum_congr hterm, finsum_sub_distrib hfg hsum,
    finsum_add_distrib (rightTerm_support C u m l f _ _) (rightTerm_support C u m l f _ _),
    ← sum_finsum_comm _ _ (fun i _ ↦ hH i)]

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- Exchange the two raw modes in the expansion at infinity and collect the
state-iterate corrections at a fixed finite set of iterate orders. -/
theorem outside_leg_exchange (u v : V) (m n l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : ∀ z : V, RhoTruncated B C z f) (x : M) (y : N)
    (K : ℕ) (hK : ∀ i : ℕ, K ≤ i → ((A.field u)[[(i : ℤ)]]) v = 0) :
    (∑ᶠ r : ℕ, outsideTerm B C u m l (coproductDual B C v n f) x y r) =
      (∑ᶠ r : ℕ, outsideTerm B C u m l f (translatedMode B v n x) y r) +
      (∑ᶠ r : ℕ, outsideTerm B C u m l f x (((C.field v)[[n]]) y) r) -
      ∑ i ∈ range K, ∑ᶠ r : ℕ, (Ring.choose l r * Ring.choose (m + l - r) i : ℤ) •
        (((-1 : ℂ) ^ r) *
          coproductDual B C (((A.field u)[[(i : ℤ)]]) v) (m + n + l - i - r) f (x ⊗ₜ[ℂ] y)) := by
  let z (i : ℕ) := ((A.field u)[[(i : ℤ)]]) v
  let F r := outsideTerm B C u m l f (translatedMode B v n x) y r
  let G r := outsideTerm B C u m l f x (((C.field v)[[n]]) y) r
  let H i r := (Ring.choose l r * Ring.choose (m + l - r) i : ℤ) •
    (((-1 : ℂ) ^ r) * coproductDual B C (z i) (m + n + l - i - r) f (x ⊗ₜ[ℂ] y))
  have hH (i : ℕ) : (H i).HasFiniteSupport := by
    obtain ⟨P, hP⟩ := ht (z i)
    let T := (m + n + l - i - P).toNat
    apply (range T).finite_toSet.subset
    intro r hr
    by_contra hn
    have hge : T ≤ r := Nat.le_of_not_gt (hn ∘ mem_range.mpr)
    have hle : m + n + l - i - r ≤ P := by dsimp [T] at hge; omega
    exact hr (by simp [H, hP _ hle])
  have hsum : (fun r ↦ ∑ i ∈ range K, H i r).HasFiniteSupport := by
    apply ((range K).finite_toSet.biUnion (fun i _ ↦ hH i)).subset
    intro r hr
    by_contra hn
    apply hr
    exact Finset.sum_eq_zero fun i hi ↦ not_not.mp fun hz ↦ hn (Set.mem_iUnion₂.mpr ⟨i, hi, hz⟩)
  have hF : F.HasFiniteSupport := outsideTerm_support B C u m l f (ht u) _ _
  have hG : G.HasFiniteSupport := outsideTerm_support B C u m l f (ht u) _ _
  have hfg : (fun r ↦ F r + G r).HasFiniteSupport :=
    (hF.union hG).subset (Function.support_add F G)
  have hterm (r : ℕ) : outsideTerm B C u m l (coproductDual B C v n f) x y r =
      F r + G r - ∑ i ∈ range K, H i r := by
    have he := congrArg (fun h : Module.Dual ℂ (M ⊗[ℂ] N) ↦ h (x ⊗ₜ[ℂ] y))
      (raw_mode_exchange B C u v (m + l - r) n f hf (ht u) (ht v) K hK)
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, ← Int.cast_smul_eq_zsmul ℂ,
      LinearMap.smul_apply, smul_eq_mul] at he
    simp only [outsideTerm, F, G]
    rw [he, coproductDual_apply_tmul, mul_sub, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [H, z, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_mul, TauCeti.Ring.choose_intCast,
      smul_eq_mul]
    rw [show m + l - ↑r + n - ↑i = m + n + l - i - r by ring]
    ring
  rw [finsum_congr hterm, finsum_sub_distrib hfg hsum, finsum_add_distrib hF hG,
    ← sum_finsum_comm _ _ (fun i _ ↦ hH i)]

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- Given the first chart's mode exchange, the actual three chart corrections cancel
at every test monomial. The first chart identity is kept explicit for this checkpoint. -/
theorem compatibility_of_left_leg_exchange (v : V) (n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : ∀ z : V, RhoTruncated B C z f)
    (hleft : ∀ (u : V) (m l : ℤ) (x : M) (y : N) (K : ℕ),
      (∀ i : ℕ, K ≤ i → ((A.field u)[[(i : ℤ)]]) v = 0) →
      (∑ᶠ s : ℕ, leftTerm B u m l (coproductDual B C v n f) x y s) =
        (∑ᶠ s : ℕ, leftTerm B u m l f (translatedMode B v n x) y s) +
        (∑ᶠ s : ℕ, leftTerm B u m l f x (((C.field v)[[n]]) y) s) -
        ∑ i ∈ range K, ∑ᶠ s : ℕ, (∑ jk ∈ antidiagonal s,
          Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (l + jk.1) i : ℤ) •
          f ((((B.field (((A.field u)[[(i : ℤ)]]) v))[[l + s - i]]) x) ⊗ₜ[ℂ] y)) :
    FullRhoCompatibility B C (coproductDual B C v n f) := by
  intro u m l x y
  obtain ⟨K, hK⟩ := (A.field u).exists_forall_ncoeff_add_apply_eq_zero v 0
  simp only [zero_add] at hK
  rw [outside_leg_exchange B C u v m n l f hf ht x y K hK,
    hleft u m l x y K hK, right_leg_exchange B C u v m n l f x y K hK,
    hf u m l (translatedMode B v n x) y, hf u m l x (((C.field v)[[n]]) y)]
  simp only [stability_iterate_slices B C _ _ _ _ _ f hf (ht _) x y,
    Finset.sum_add_distrib]
  abel

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

private theorem linear_translated_sum (u : V) (n : ℤ) (x : M)
    (φ : Module.Dual ℂ M) :
    φ (translatedMode B u n x) =
      ∑ᶠ k : ℕ, (Ring.choose n k : ℂ) * φ (((B.field u)[[(k : ℤ)]]) x) := by
  obtain ⟨K, hK⟩ := (B.field u).exists_forall_ncoeff_add_apply_eq_zero x 0
  simp only [zero_add] at hK
  rw [translatedMode_apply_eq_sum B u n x K hK, map_sum,
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K) (fun k hk ↦ by simp [hK k hk])]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp [← Int.cast_smul_eq_zsmul ℂ, TauCeti.Ring.choose_intCast, smul_eq_mul]

private theorem finsum_columns_finite {X : Type*} [AddCommMonoid X] (K : ℕ)
    (G : ℕ → ℕ → X) (hcol : ∀ k, (fun j ↦ G j k).HasFiniteSupport)
    (hzero : ∀ j k, K ≤ k → G j k = 0) :
    (fun j ↦ ∑ᶠ k, G j k).HasFiniteSupport := by
  apply ((range K).finite_toSet.biUnion fun k _ ↦ hcol k).subset
  intro j hj
  by_contra hn
  apply hj
  apply finsum_eq_zero_of_forall_eq_zero
  intro k
  by_cases hk : k < K
  · by_contra h
    exact hn (Set.mem_iUnion₂.mpr ⟨k, mem_range.mpr hk, h⟩)
  · exact hzero j k (by omega)

private theorem diagonal_column_finite {X : Type*} [Zero X] (T j : ℕ)
    (H : ℕ → ℕ → X) (hcut : ∀ j k, T ≤ j + k → H j k = 0) :
    (H j).HasFiniteSupport := by
  exact (range T).finite_toSet.subset fun k hk ↦ mem_range.mpr
    (lt_of_not_ge fun h ↦ hk (hcut j k (by omega)))

private theorem diagonal_rows_finite {X : Type*} [AddCommMonoid X] (T : ℕ)
    (H : ℕ → ℕ → X) (hcut : ∀ j k, T ≤ j + k → H j k = 0) :
    (fun j ↦ ∑ᶠ k, H j k).HasFiniteSupport := by
  exact (range T).finite_toSet.subset fun j hj ↦ mem_range.mpr
    (lt_of_not_ge fun h ↦ hj (finsum_eq_zero_of_forall_eq_zero
      fun k ↦ hcut j k (by omega)))

private theorem finset_sum_support {ι κ X : Type*} [AddCommMonoid X]
    (S : Finset κ) (F : κ → ι → X) (hF : ∀ k ∈ S, (F k).HasFiniteSupport) :
    (fun i ↦ ∑ k ∈ S, F k i).HasFiniteSupport := by
  apply (S.finite_toSet.biUnion fun k hk ↦ hF k hk).subset
  intro i hi
  by_contra hn
  apply hi
  change (∑ k ∈ S, F k i) = 0
  apply Finset.sum_eq_zero
  intro k hk
  by_contra hki
  exact hn (Set.mem_iUnion₂.mpr ⟨k, hk, hki⟩)

private theorem left_leg_point_exchange (u v : V) (m n l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N)
    (K j k : ℕ) (hK : ∀ i : ℕ, K ≤ i → ((A.field u)[[(i : ℤ)]]) v = 0) :
    let φ : Module.Dual ℂ M := f.comp ((TensorProduct.mk ℂ M N).flip y)
    Ring.choose (m : ℂ) j * Ring.choose (n : ℂ) k *
        φ (((B.field v)[[(k : ℤ)]]) (((B.field u)[[l + j]]) x)) =
      Ring.choose (m : ℂ) j * Ring.choose (n : ℂ) k *
        φ (((B.field u)[[l + j]]) (((B.field v)[[(k : ℤ)]]) x)) -
      ∑ i ∈ range K, (Ring.choose m j * Ring.choose n k * Ring.choose (l + j) i : ℤ) •
        φ (((B.field (((A.field u)[[(i : ℤ)]]) v))[[l + (↑(j + k) : ℤ) - i]]) x) := by
  dsimp only
  have he := congrArg (fun T : Module.End ℂ M ↦ T x)
    (B.lie_ncoeff_field_eq_sum u v (l + j) k hK)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.sum_apply,
    LinearMap.smul_apply] at he
  have hswap : ((B.field v)[[(k : ℤ)]]) (((B.field u)[[l + j]]) x) =
      ((B.field u)[[l + j]]) (((B.field v)[[(k : ℤ)]]) x) -
      ∑ i ∈ range K, Ring.choose (l + j) i •
        ((B.field (((A.field u)[[(i : ℤ)]]) v))[[l + j + k - i]]) x := by
    rw [← he, sub_sub_cancel]
  simp only [hswap, map_sub, map_sum, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← Int.cast_smul_eq_zsmul ℂ, Int.cast_mul, TauCeti.Ring.choose_intCast,
    map_smul, smul_eq_mul]
  rw [show l + ↑j + ↑k - ↑i = l + (↑(j + k) : ℤ) - ↑i by push_cast; ring]
  rw [show l + (↑(j + k) : ℤ) - ↑i = l + ↑j - ↑i + ↑k by push_cast; ring]
  ring

private theorem left_leg_coproduct_row (u v : V) (m n l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) (j : ℕ) :
    leftTerm B u m l (coproductDual B C v n f) x y j =
      (∑ᶠ k : ℕ, Ring.choose (m : ℂ) j * Ring.choose (n : ℂ) k *
        (f.comp ((TensorProduct.mk ℂ M N).flip y))
          (((B.field v)[[(k : ℤ)]]) (((B.field u)[[l + j]]) x))) +
      leftTerm B u m l f x (((C.field v)[[n]]) y) j := by
  simp only [leftTerm, coproductDual_apply_tmul, mul_add]
  congr 1
  change Ring.choose (m : ℂ) j *
    (f.comp ((TensorProduct.mk ℂ M N).flip y))
      (translatedMode B v n (((B.field u)[[l + j]]) x)) = _
  rw [linear_translated_sum B v n (((B.field u)[[l + j]]) x)
    (f.comp ((TensorProduct.mk ℂ M N).flip y)), mul_finsum]
  exact finsum_congr fun k ↦ by simp only [mul_assoc]

private theorem left_leg_translated_rows (u v : V) (m n l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    (∑ᶠ j : ℕ, ∑ᶠ k : ℕ, Ring.choose (m : ℂ) j * Ring.choose (n : ℂ) k *
      (f.comp ((TensorProduct.mk ℂ M N).flip y))
        (((B.field u)[[l + j]]) (((B.field v)[[(k : ℤ)]]) x))) =
    ∑ᶠ j : ℕ, leftTerm B u m l f (translatedMode B v n x) y j := by
  apply finsum_congr
  intro j
  change (∑ᶠ k : ℕ, Ring.choose (m : ℂ) j * Ring.choose (n : ℂ) k *
    (f.comp ((TensorProduct.mk ℂ M N).flip y))
      (((B.field u)[[l + j]]) (((B.field v)[[(k : ℤ)]]) x))) =
    Ring.choose (m : ℂ) j *
      ((f.comp ((TensorProduct.mk ℂ M N).flip y)).comp ((B.field u)[[l + j]]))
        (translatedMode B v n x)
  rw [linear_translated_sum B v n x
    ((f.comp ((TensorProduct.mk ℂ M N).flip y)).comp ((B.field u)[[l + j]])), mul_finsum]
  exact finsum_congr fun k ↦ by simp only [mul_assoc, LinearMap.comp_apply]

private theorem left_leg_finsum_rearrange (K : ℕ) (F G : ℕ → ℕ → ℂ)
    (H : ℕ → ℕ → ℕ → ℂ) (R : ℕ → ℂ)
    (hGout : (fun j ↦ ∑ᶠ k, G j k).HasFiniteSupport)
    (hHk : ∀ i j, (H i j).HasFiniteSupport)
    (hHj : ∀ i, (fun j ↦ ∑ᶠ k, H i j k).HasFiniteSupport)
    (hHsum : ∀ j, (fun k ↦ ∑ i ∈ range K, H i j k).HasFiniteSupport)
    (hHout : (fun j ↦ ∑ i ∈ range K, ∑ᶠ k, H i j k).HasFiniteSupport)
    (hFtoG : ∀ j k, F j k = G j k - ∑ i ∈ range K, H i j k)
    (hgrow : ∀ j, (G j).HasFiniteSupport) (hR : R.HasFiniteSupport) :
    finsum (fun j ↦ finsum (F j) + R j) =
      finsum (fun j ↦ finsum (G j)) + finsum R -
        ∑ i ∈ range K, finsum (fun j ↦ finsum (H i j)) := by
  have hrow (j : ℕ) : (∑ᶠ k, F j k) = (∑ᶠ k, G j k) -
      ∑ i ∈ range K, ∑ᶠ k, H i j k := by
    rw [finsum_congr (hFtoG j), finsum_sub_distrib (hgrow j) (hHsum j),
      ← sum_finsum_comm _ _ (fun i _ ↦ hHk i j)]
  have hfout : (fun j ↦ ∑ᶠ k, F j k).HasFiniteSupport := by
    simp only [hrow]
    exact (hGout.union hHout).subset (Function.support_sub _ _)
  refine (finsum_add_distrib hfout hR).trans ?_
  rw [finsum_congr hrow, finsum_sub_distrib hGout hHout,
    ← sum_finsum_comm _ _ (fun i _ ↦ hHj i)]
  abel

private theorem left_leg_coefficient_cutoff (z : V) (l : ℤ) (i : ℕ)
    (φ : Module.Dual ℂ M) (x : M) :
    ∃ T, ∀ s : ℕ, T ≤ s → φ (((B.field z)[[l + s - i]]) x) = 0 := by
  obtain ⟨T, hT⟩ := (B.field z).exists_forall_ncoeff_add_apply_eq_zero x (l - i)
  exact ⟨T, fun s hs ↦ by
    simp [show l + s - i = l - i + s by ring, hT s hs]⟩

private theorem left_leg_G_column_finite (u v : V) (m n l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) (k : ℕ) :
    (fun j : ℕ ↦ Ring.choose (m : ℂ) j * Ring.choose (n : ℂ) k *
      (f.comp ((TensorProduct.mk ℂ M N).flip y))
        (((B.field u)[[l + j]]) (((B.field v)[[(k : ℤ)]]) x))).HasFiniteSupport := by
  obtain ⟨T, hT⟩ := (B.field u).exists_forall_ncoeff_add_apply_eq_zero
    (((B.field v)[[(k : ℤ)]]) x) l
  exact (range T).finite_toSet.subset fun j hj ↦ mem_range.mpr
    (lt_of_not_ge fun h ↦ hj (by simp [hT j h]))

private theorem left_leg_diagonal (m n l : ℤ) (i : ℕ) (E : ℕ → ℂ)
    (hE : ∃ T, ∀ s : ℕ, T ≤ s → E s = 0) :
    (∑ᶠ j : ℕ, ∑ᶠ k : ℕ,
      (Ring.choose m j * Ring.choose n k * Ring.choose (l + j) i : ℤ) • E (j + k)) =
    ∑ᶠ s : ℕ, (∑ jk ∈ antidiagonal s,
      Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (l + jk.1) i : ℤ) • E s := by
  obtain ⟨T, hT⟩ := hE
  exact left_leg_collect_commutator m n l i T E hT

private theorem left_leg_diagonal_cutoff (m n l : ℤ) (i : ℕ) (E : ℕ → ℂ)
    (hE : ∃ T, ∀ s : ℕ, T ≤ s → E s = 0) :
    ∃ T, ∀ j k, T ≤ j + k →
      (Ring.choose m j * Ring.choose n k * Ring.choose (l + j) i : ℤ) • E (j + k) = 0 := by
  obtain ⟨T, hT⟩ := hE
  exact ⟨T, fun j k h ↦ by rw [hT _ h, smul_zero]⟩

/-- Exchange the actual modes in the one-centered chart and collect the iterate corrections
at the sum of the two nonnegative Taylor depths. -/
theorem left_leg_exchange (u v : V) (m n l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N)
    (K : ℕ) (hK : ∀ i : ℕ, K ≤ i → ((A.field u)[[(i : ℤ)]]) v = 0) :
    (∑ᶠ s : ℕ, leftTerm B u m l (coproductDual B C v n f) x y s) =
      (∑ᶠ s : ℕ, leftTerm B u m l f (translatedMode B v n x) y s) +
      (∑ᶠ s : ℕ, leftTerm B u m l f x (((C.field v)[[n]]) y) s) -
      ∑ i ∈ range K, ∑ᶠ s : ℕ, (∑ jk ∈ antidiagonal s,
        Ring.choose m jk.1 * Ring.choose n jk.2 * Ring.choose (l + jk.1) i : ℤ) •
        f ((((B.field (((A.field u)[[(i : ℤ)]]) v))[[l + s - i]]) x) ⊗ₜ[ℂ] y) := by
  let φ : Module.Dual ℂ M := f.comp ((TensorProduct.mk ℂ M N).flip y)
  let U (j : ℕ) := (B.field u)[[l + j]]
  let W (k : ℕ) := (B.field v)[[(k : ℤ)]]
  let c (j : ℕ) : ℂ := Ring.choose m j
  let d (k : ℕ) : ℂ := Ring.choose n k
  let z (i : ℕ) : V := ((A.field u)[[(i : ℤ)]]) v
  let E i (s : ℕ) := φ (((B.field (z i))[[l + s - i]]) x)
  let F (j k : ℕ) := c j * d k * φ (W k (U j x))
  let G (j k : ℕ) := c j * d k * φ (U j (W k x))
  let H (i j k : ℕ) :=
    (Ring.choose m j * Ring.choose n k * Ring.choose (l + j) i : ℤ) • E i (j + k)
  let R (j : ℕ) := leftTerm B u m l f x (((C.field v)[[n]]) y) j
  have hE (i : ℕ) := left_leg_coefficient_cutoff B (z i) l i φ x
  have hGk (k : ℕ) := left_leg_G_column_finite B u v m n l f x y k
  obtain ⟨Kx, hKx⟩ := (B.field v).exists_forall_ncoeff_add_apply_eq_zero x 0
  simp only [zero_add] at hKx
  have hGout : (fun j ↦ ∑ᶠ k, G j k).HasFiniteSupport := by
    exact finsum_columns_finite Kx G hGk fun j k hk ↦ by simp [G, W, hKx k hk]
  have hHcut (i : ℕ) := left_leg_diagonal_cutoff m n l i (E i) (hE i)
  have hHk (i j : ℕ) : (H i j).HasFiniteSupport := by
    obtain ⟨T, hT⟩ := hHcut i
    exact diagonal_column_finite T j (H i) hT
  have hHj (i : ℕ) : (fun j ↦ ∑ᶠ k, H i j k).HasFiniteSupport := by
    obtain ⟨T, hT⟩ := hHcut i
    exact diagonal_rows_finite T (H i) hT
  have hHsum (j : ℕ) : (fun k ↦ ∑ i ∈ range K, H i j k).HasFiniteSupport :=
    finset_sum_support (range K) (fun i k ↦ H i j k) fun i _ ↦ hHk i j
  have hHout : (fun j ↦ ∑ i ∈ range K, ∑ᶠ k, H i j k).HasFiniteSupport :=
    finset_sum_support (range K) (fun i j ↦ ∑ᶠ k, H i j k) fun i _ ↦ hHj i
  have hFtoG (j k : ℕ) : F j k = G j k - ∑ i ∈ range K, H i j k := by
    simpa only [F, G, H, E, c, d, U, W, z, φ] using
      left_leg_point_exchange B u v m n l f x y K j k hK
  have hdiag (i : ℕ) := left_leg_diagonal m n l i (E i) (hE i)
  have hgrow (j : ℕ) : (G j).HasFiniteSupport := by
    exact (range Kx).finite_toSet.subset (fun k hk ↦ mem_range.mpr
      (lt_of_not_ge (fun h ↦ hk (by simp [G, W, hKx k h]))))
  have hr (j : ℕ) : leftTerm B u m l (coproductDual B C v n f) x y j =
      (∑ᶠ k, F j k) + R j := by
    simpa only [F, R, c, d, U, W, φ] using left_leg_coproduct_row B C u v m n l f x y j
  have hexp : (∑ᶠ j, ∑ᶠ k, G j k) =
      ∑ᶠ j, leftTerm B u m l f (translatedMode B v n x) y j := by
    simpa only [G, c, d, U, W, φ] using left_leg_translated_rows B u v m n l f x y
  rw [finsum_congr hr, left_leg_finsum_rearrange K F G H R hGout hHk hHj hHsum hHout
    hFtoG hgrow (leftTerm_support B u m l f _ _), hexp]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hdiag i

/-- An actual raw mode preserves compatibility on a functional with all-state raw
truncation. All three coordinate changes use the original module fields. -/
theorem raw_mode_preserves_compatibility (v : V) (n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : ∀ z : V, RhoTruncated B C z f) :
    FullRhoCompatibility B C (coproductDual B C v n f) :=
  compatibility_of_left_leg_exchange B C v n f hf ht fun u m l x y K hK ↦
    left_leg_exchange B C u v m n l f x y K hK

end TauCeti.VertexOperator.P1
