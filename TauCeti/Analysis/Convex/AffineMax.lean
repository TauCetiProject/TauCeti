/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Dimension reduction for maxima of affine functions

Over a linearly ordered field, a finite maximum of affine functions on a finite-dimensional
vector space is an integer linear combination of maxima of subfamilies with at most dimension
plus one members. The coefficients depend on the family, and the same identity holds at every
point. This controls the arity of maxima in representations of piecewise affine functions.

The argument follows Christoph Hertrich, Amitabh Basu, Marco Di Summa and Martin Skutella,
*Towards lower bounds on the depth of ReLU neural networks*, arXiv:2105.14835v5, Propositions
4.5–4.6 and Theorem 4.1. An affine dependence of the linear parts yields a subfamily which can
never lie strictly above its complement. Pairing subsets that differ by one member then gives
an alternating identity; induction reduces the cardinality of each maximum.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {𝕜 ι E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- An affine dependence of the linear parts gives nonzero zero-sum coefficients whose
affine combination is everywhere nonpositive. -/
private theorem exists_relation_of_not_affineIndependent [Fintype ι]
    (a : ι → E →ᵃ[𝕜] 𝕜) (ha : ¬ AffineIndependent 𝕜 (fun i => (a i).linear)) :
    ∃ w : ι → 𝕜, (∑ i, w i) = 0 ∧ (∃ i, w i ≠ 0) ∧
      ∀ x, ∑ i, w i * a i x ≤ 0 := by
  rw [affineIndependent_iff_of_fintype] at ha
  push Not at ha
  obtain ⟨w, hw, hlin, i, hi⟩ := ha
  have hlin' : ∑ i, w i • (a i).linear = 0 := by
    simpa [Finset.weightedVSub_eq_linear_combination _ hw] using hlin
  have heval (x : E) : ∑ i, w i * a i x = ∑ i, w i * a i 0 := by
    have hx := congrArg (fun f : E →ₗ[𝕜] 𝕜 => f x) hlin'
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at hx
    have had (i : ι) : a i x = (a i).linear x + a i 0 :=
      congrFun (AffineMap.decomp (a i)) x
    simp_rw [had, mul_add]
    rw [sum_add_distrib, hx, zero_add]
  by_cases h : ∑ i, w i * a i 0 ≤ 0
  · exact ⟨w, hw, ⟨i, hi⟩, fun x => (heval x).le.trans h⟩
  · refine ⟨-w, by simpa using hw, ⟨i, by simpa using hi⟩, fun x => ?_⟩
    simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]
    rw [heval]
    exact neg_nonpos.mpr (le_of_not_ge h)

/-- If the linear parts of a finite family are affinely dependent, some nonempty proper
subfamily can never lie strictly above its complement. The subfamily is independent of the
point where the affine functions are evaluated. -/
theorem exists_subset_ne_univ_forall_exists_affine_le [Fintype ι]
    (a : ι → E →ᵃ[𝕜] 𝕜) (ha : ¬ AffineIndependent 𝕜 (fun i => (a i).linear)) :
    ∃ U : Finset ι, U.Nonempty ∧ U ≠ univ ∧
      ∀ x, ∃ i ∈ U, ∃ j ∉ U, a i x ≤ a j x := by
  classical
  obtain ⟨w, hw, hne, hval⟩ := exists_relation_of_not_affineIndependent a ha
  obtain ⟨i, _, hi⟩ := exists_pos_of_sum_zero_of_exists_nonzero w hw (by simpa using hne)
  obtain ⟨j, _, hj⟩ := exists_neg_of_sum_zero_of_exists_nonzero w hw (by simpa using hne)
  let U := univ.filter fun i => 0 < w i
  have hiU : i ∈ U := by simpa [U] using hi
  have hjU : j ∉ U := by simpa [U] using hj.not_gt
  refine ⟨U, ⟨i, hiU⟩, by aesop, fun x => ?_⟩
  have hV : (univ \ U).Nonempty := ⟨j, by simp [hjU]⟩
  obtain ⟨k, hk, hmax⟩ := exists_mem_eq_sup' hV (fun i => a i x)
  by_contra! h
  have hpos : 0 < ∑ l, w l * (a l x - a k x) := by
    apply sum_pos'
    · intro l _
      by_cases hl : l ∈ U
      · exact mul_nonneg (le_of_lt (by simpa [U] using hl))
          (sub_nonneg.2 (h l hl k (by simpa using hk)).le)
      · exact mul_nonneg_of_nonpos_of_nonpos (by simpa [U] using hl)
          (sub_nonpos.2 (hmax ▸ le_sup' (fun i => a i x) (by simp [hl])))
    · refine ⟨i, mem_univ _, mul_pos hi (sub_pos.2 (h i hiU k (by simpa using hk)))⟩
  have hsum : ∑ l, w l * (a l x - a k x) = ∑ l, w l * a l x := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hw, zero_mul, sub_zero]
  rw [hsum] at hpos
  exact (hval x).not_gt hpos

/-- A family with more than dimension plus one members has a fixed nonempty proper
subfamily which never lies strictly above its complement. -/
theorem _root_.Finset.exists_subset_forall_exists_affine_le [FiniteDimensional 𝕜 E] [DecidableEq ι]
    (s : Finset ι) (a : ι → E →ᵃ[𝕜] 𝕜) (hs : Module.finrank 𝕜 E + 1 < s.card) :
    ∃ U ⊆ s, U.Nonempty ∧ (s \ U).Nonempty ∧
      ∀ x, ∃ i ∈ U, ∃ j ∈ s \ U, a i x ≤ a j x := by
  classical
  have hdep : ¬ AffineIndependent 𝕜 (fun i : s => (a i).linear) := by
    intro h
    have hc := h.card_le_finrank_succ
    have hd := Submodule.finrank_le (vectorSpan 𝕜 (Set.range fun i : s => (a i).linear))
    rw [Subspace.dual_finrank_eq] at hd
    simp only [Fintype.card_coe] at hc
    omega
  obtain ⟨U, hU, hUne, hval⟩ :=
    exists_subset_ne_univ_forall_exists_affine_le (fun i : s => a i) hdep
  have hcomp : ∃ j : s, j ∉ U := by
    by_contra! h
    exact hUne (eq_univ_iff_forall.2 h)
  refine ⟨U.image Subtype.val, ?_, hU.image _, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, _, rfl⟩ := mem_image.1 hk
    exact i.property
  · obtain ⟨j, hj⟩ := hcomp
    exact ⟨j, by simpa using hj⟩
  · intro x
    obtain ⟨i, hi, j, hj, hij⟩ := hval x
    exact ⟨i, by simpa using hi, j, by simpa using hj, hij⟩

/-- The maximum of a subfamily, extended by zero for the empty subfamily. This is only used
internally to keep the powerset sums independent of nonemptiness proofs. -/
private noncomputable def subfamilyMax (a : ι → E →ᵃ[𝕜] 𝕜) (s : Finset ι) (x : E) : 𝕜 :=
  if hs : s.Nonempty then s.sup' hs (fun i => a i x) else 0

omit [IsStrictOrderedRing 𝕜] in
private theorem subfamilyMax_of_nonempty (a : ι → E →ᵃ[𝕜] 𝕜) {s : Finset ι}
    (hs : s.Nonempty) (x : E) : subfamilyMax a s x = s.sup' hs (fun i => a i x) := by
  simp [subfamilyMax, hs]

omit [IsStrictOrderedRing 𝕜] in
/-- Pairing the subsets which differ by one member cancels the alternating sum. -/
private theorem sum_subfamilyMax_sdiff_eq_zero [DecidableEq ι]
    (a : ι → E →ᵃ[𝕜] 𝕜) {s U : Finset ι}
    (hval : ∀ x, ∃ i ∈ U, ∃ j ∈ s \ U, a i x ≤ a j x) :
    ∑ W ∈ U.powerset, (-1 : ℤ) ^ W.card • subfamilyMax a (s \ W) = 0 := by
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
  obtain ⟨i, hi, j, hj, hij⟩ := hval x
  have hpair (W : Finset ι) (hW : W ⊆ U.erase i) :
      subfamilyMax a (s \ insert i W) x = subfamilyMax a (s \ W) x := by
    have hj₁ : j ∈ s \ insert i W := by
      have := mem_sdiff.1 hj
      have : j ≠ i := by aesop
      simp only [mem_sdiff, mem_insert, not_or]
      exact ⟨(mem_sdiff.1 hj).1, this, fun h => (mem_sdiff.1 hj).2 (erase_subset _ _ (hW h))⟩
    have hj₂ : j ∈ s \ W := mem_sdiff.2
      ⟨(mem_sdiff.1 hj).1, fun h => (mem_sdiff.1 hj).2 (erase_subset _ _ (hW h))⟩
    rw [subfamilyMax_of_nonempty a ⟨j, hj₁⟩, subfamilyMax_of_nonempty a ⟨j, hj₂⟩]
    apply le_antisymm
    · exact sup'_le _ _ fun k hk => le_sup' (fun i => a i x) (by aesop)
    · apply sup'_le
      intro k hk
      by_cases hki : k = i
      · subst k
        exact hij.trans (le_sup' (fun i => a i x) hj₁)
      · exact le_sup' (fun i => a i x) (by aesop)
  rw [← insert_erase hi, sum_powerset_insert (notMem_erase i U), ← sum_add_distrib]
  apply sum_eq_zero
  intro W hW
  have hWi : i ∉ W := notMem_mono (mem_powerset.1 hW) (notMem_erase i U)
  rw [hpair W (mem_powerset.1 hW), card_insert_of_notMem hWi, pow_succ]
  simp

private theorem subfamilyMax_mem_span [FiniteDimensional 𝕜 E]
    (a : ι → E →ᵃ[𝕜] 𝕜) (s : Finset ι) :
    subfamilyMax a s ∈ Submodule.span ℤ
      ((fun t => subfamilyMax a t) ''
        {t : Finset ι | t ⊆ s ∧ t.Nonempty ∧ t.card ≤ Module.finrank 𝕜 E + 1}) := by
  classical
  induction s using Finset.strongInduction with | H s ih => ?_
  by_cases hs : s.Nonempty
  · by_cases hc : s.card ≤ Module.finrank 𝕜 E + 1
    · exact Submodule.subset_span ⟨s, ⟨Subset.rfl, hs, hc⟩, rfl⟩
    · obtain ⟨U, hU, _, _, hval⟩ :=
        exists_subset_forall_exists_affine_le s a (by omega)
      let M := Submodule.span ℤ ((fun t => subfamilyMax a t) ''
        {t : Finset ι | t ⊆ s ∧ t.Nonempty ∧ t.card ≤ Module.finrank 𝕜 E + 1})
      have hmem (W : Finset ι) (hW : W ∈ U.powerset.erase ∅) :
          (-1 : ℤ) ^ W.card • subfamilyMax a (s \ W) ∈ M := by
        have hWsub : W ⊆ s := (mem_powerset.1 (mem_erase.1 hW).2).trans hU
        have hWne : W.Nonempty := ne_empty_iff_nonempty.1 (mem_erase.1 hW).1
        apply Submodule.smul_mem
        apply Submodule.span_mono _ (ih _ (sdiff_ssubset hWsub hWne))
        rintro _ ⟨t, ⟨ht, htne, htc⟩, rfl⟩
        exact ⟨t, ⟨ht.trans sdiff_subset, htne, htc⟩, rfl⟩
      have hid := sum_subfamilyMax_sdiff_eq_zero a hval
      rw [← sum_erase_add _ _ (empty_mem_powerset U)] at hid
      simp only [card_empty, pow_zero, one_smul, sdiff_empty] at hid
      have hsum : ∑ W ∈ U.powerset.erase ∅,
          (-1 : ℤ) ^ W.card • subfamilyMax a (s \ W) ∈ M :=
        M.sum_mem hmem
      exact (eq_neg_of_add_eq_zero_right hid) ▸ M.neg_mem hsum
  · have hs' : s = ∅ := not_nonempty_iff_eq_empty.1 hs
    subst s
    have he : subfamilyMax a ∅ = 0 := by
      ext x
      simp [subfamilyMax]
    rw [he]
    exact (Submodule.zero_mem (Submodule.span ℤ ((fun t => subfamilyMax a t) ''
        {t : Finset ι | t ⊆ ∅ ∧ t.Nonempty ∧ t.card ≤ Module.finrank 𝕜 E + 1})))

/-- A finite maximum of affine functions is an integer linear combination of maxima of
nonempty subfamilies with at most dimension plus one members. The coefficients are independent
of the evaluation point, and may be negative. This is the dimension-reduction theorem of
Hertrich, Basu, Di Summa and Skutella, Theorem 4.1.

The coefficients are indexed by the nonempty subsets of `s` satisfying the cardinality bound;
thus no coefficient on an empty or oversized subfamily is needed. -/
theorem _root_.Finset.exists_sup'_affineMap_eq_sum_intCast_mul_sup'
    [FiniteDimensional 𝕜 E] (s : Finset ι) (hs : s.Nonempty) (a : ι → E →ᵃ[𝕜] 𝕜) :
    ∃ c : (s.powerset.filter fun t => t.Nonempty ∧
        t.card ≤ Module.finrank 𝕜 E + 1) → ℤ,
      ∀ x, s.sup' hs (fun i => a i x) =
        ∑ t : (s.powerset.filter fun t => t.Nonempty ∧
            t.card ≤ Module.finrank 𝕜 E + 1),
          (c t : 𝕜) * t.val.sup' (mem_filter.1 t.property).2.1 (fun i => a i x) := by
  classical
  let B := s.powerset.filter fun t => t.Nonempty ∧ t.card ≤ Module.finrank 𝕜 E + 1
  have hspan : subfamilyMax a s ∈ Submodule.span ℤ ((subfamilyMax a) '' (B : Set (Finset ι))) := by
    convert subfamilyMax_mem_span a s using 2
    ext t
    simp [B, and_assoc]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℤ).1 hspan
  refine ⟨c, fun x => ?_⟩
  have hx := congrFun hc x
  simp only [Finset.sum_apply, Pi.smul_apply] at hx
  simp only [zsmul_eq_mul] at hx
  rw [subfamilyMax_of_nonempty a hs] at hx
  rw [← hx]
  exact Fintype.sum_congr _ _ fun t => by
    rw [subfamilyMax_of_nonempty a (mem_filter.1 t.property).2.1]

end TauCeti
