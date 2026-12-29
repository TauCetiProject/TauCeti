/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Normed.Affine.Generic

/-!
# Points in general position are generic

Finitely many points of a real normed space `E` can be moved, each within a prescribed nonempty
open set, into general position: for `k ≤ dim E`, so that every `k` or fewer of them are linearly
independent (`TauCeti.exists_forall_mem_and_linearIndepOn`). The points are chosen one at a time,
each avoiding the spans of fewer than `k` of the points chosen before it. These spans are proper
subspaces, and finitely many of them have open dense common complement
(`AffineSubspace.exists_mem_open_genericLocus`). In particular, taking the open sets to be small
balls, families in general position are dense.

This is the general-position step in approximating maps into `ℝⁿ` by maps missing `0`: a convex
combination of at most `k` points, every `k` of which are linearly independent, is nonzero.

Over a nontrivially normed field `𝕜`, linearly independent pairs of vectors of `𝕜²` are dense
(`TauCeti.dense_setOf_linearIndependent_pair`): moving a pair `(v₁, v₂)` to
`(v₁ + (t, 0), v₂ + (0, t))` makes its determinant a monic quadratic polynomial in `t`, which does
not vanish at three distinct values of `t`.
-/

public section

open Module Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inductive step of `TauCeti.exists_forall_mem_and_linearIndepOn`: if every `k` or fewer of
the points `y i`, `i ∈ t`, are linearly independent, and `z` lies outside the span of every fewer
than `k` of them, then every `k` or fewer of the points of `update y a z` indexed by `insert a t`
are linearly independent. -/
private theorem linearIndepOn_update {ι : Type*} [DecidableEq ι] {k : ℕ} {y : ι → E} {t : Set ι}
    (hy : ∀ s ⊆ t, s.encard ≤ k → LinearIndepOn ℝ y s) {a : ι} {z : E}
    (hz : ∀ s ⊆ t, s.encard < k → z ∉ Submodule.span ℝ (y '' s)) {s : Set ι}
    (hs : s ⊆ insert a t) (hsk : s.encard ≤ k) : LinearIndepOn ℝ (Function.update y a z) s := by
  have hEq {u : Set ι} (hu : a ∉ u) : EqOn (Function.update y a z) y u :=
    fun i hi ↦ Function.update_of_ne (ne_of_mem_of_not_mem hi hu) z y
  by_cases ha : a ∈ s
  · -- Split off the new point `a`; the others are old points, fewer than `k` of them.
    have hsa : s \ {a} ⊆ t := fun i hi ↦ (hs hi.1).resolve_left hi.2
    have hlt : (s \ {a}).encard < k := by
      rw [← encard_sdiff_singleton_add_one ha] at hsk
      have hne : (s \ {a}).encard ≠ ⊤ :=
        ((le_self_add.trans hsk).trans_lt (ENat.natCast_lt_top k)).ne
      exact (ENat.add_one_le_iff hne).1 hsk
    have hnot : a ∉ s \ {a} := fun h ↦ h.2 rfl
    rw [← insert_sdiff_self_of_mem ha, linearIndepOn_insert hnot,
      linearIndepOn_congr (hEq hnot), image_congr (hEq hnot), Function.update_self]
    exact ⟨hy _ hsa hlt.le, hz _ hsa hlt⟩
  · exact (linearIndepOn_congr (hEq ha)).2
      (hy s (fun i hi ↦ (hs hi).resolve_left (ne_of_mem_of_not_mem hi ha)) hsk)

/-- **Points in general position are generic.** Given nonempty open sets `O i` of a real normed
space `E`, indexed by a finite type, and `k ≤ dim E`, there are points `y i ∈ O i` every `k` or
fewer of which are linearly independent. -/
theorem exists_forall_mem_and_linearIndepOn {ι : Type*} [Finite ι] {k : ℕ}
    (hk : k ≤ finrank ℝ E) {O : ι → Set E} (hO : ∀ i, IsOpen (O i)) (hne : ∀ i, (O i).Nonempty) :
    ∃ y : ι → E, (∀ i, y i ∈ O i) ∧ ∀ s : Set ι, s.encard ≤ k → LinearIndepOn ℝ y s := by
  classical
  have := Fintype.ofFinite ι
  choose c hc using hne
  -- With `k = 0` only the empty family must be independent.
  rcases k.eq_zero_or_pos with rfl | hk0
  · refine ⟨c, hc, fun s hs ↦ ?_⟩
    rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at hs
    exact hs ▸ linearIndepOn_empty ℝ c
  have := Module.finite_of_finrank_pos (hk0.trans_le hk)
  -- Choose the points one at a time: the points chosen so far are in general position.
  suffices ∀ t : Finset ι, ∃ y : ι → E, (∀ i, y i ∈ O i) ∧
      ∀ s ⊆ (t : Set ι), s.encard ≤ k → LinearIndepOn ℝ y s by
    obtain ⟨y, hyO, hy⟩ := this Finset.univ
    exact ⟨y, hyO, fun s hs ↦ hy s (by simp) hs⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨c, hc, fun s hs _ ↦ ?_⟩
    rw [Finset.coe_empty, subset_empty_iff] at hs
    exact hs ▸ linearIndepOn_empty ℝ c
  | insert a t _ ih =>
    obtain ⟨y, hyO, hy⟩ := ih
    -- The new point avoids the spans of fewer than `k` old points, which are proper subspaces.
    let S := {s : Set ι // s ⊆ t ∧ s.encard < k}
    have hproper (s : S) : (Submodule.span ℝ (y '' s.val) : AffineSubspace ℝ E) ≠ ⊤ := by
      rw [← Submodule.toAffineSubspace_top, Ne, Submodule.toAffineSubspace_inj]
      have hs : (s.val.ncard : ℕ∞) < k := (toFinite s.val).cast_ncard_eq ▸ s.property.2
      exact (span_lt_top_of_ncard_lt_finrank ((toFinite s.val).image y)
        (((ncard_image_le (toFinite s.val)).trans_lt (by exact_mod_cast hs)).trans_le hk)).ne
    obtain ⟨z, hzO, hzS⟩ := AffineSubspace.exists_mem_open_genericLocus _ hproper (hO a) ⟨c a, hc a⟩
    refine ⟨Function.update y a z, fun i ↦ ?_, fun s hs hsk ↦ ?_⟩
    · rcases eq_or_ne i a with rfl | hi
      · simpa using hzO
      · simpa [hi] using hyO i
    rw [Finset.coe_insert] at hs
    exact linearIndepOn_update hy
      (fun u hut huk ↦ Submodule.mem_toAffineSubspace.not.1 (hzS ⟨u, hut, huk⟩)) hs hsk

/-- **Linearly independent pairs are dense.** Over a nontrivially normed field `𝕜`, the pairs
`(v₁, v₂)` of vectors of `𝕜²` which are linearly independent are dense. -/
theorem dense_setOf_linearIndependent_pair {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    Dense {v : (𝕜 × 𝕜) × 𝕜 × 𝕜 | LinearIndependent 𝕜 ![v.1, v.2]} := by
  -- A pair with nonzero determinant is independent.
  let p (v : (𝕜 × 𝕜) × 𝕜 × 𝕜) : 𝕜 := v.1.1 * v.2.2 - v.1.2 * v.2.1
  have hp (v : (𝕜 × 𝕜) × 𝕜 × 𝕜) (hv : p v ≠ 0) : LinearIndependent 𝕜 ![v.1, v.2] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    have h₁ : s * v.1.1 + t * v.2.1 = 0 := congrArg Prod.fst hst
    have h₂ : s * v.1.2 + t * v.2.2 = 0 := congrArg Prod.snd hst
    constructor
    · refine (mul_eq_zero.1 (?_ : s * p v = 0)).resolve_right hv
      linear_combination v.2.2 * h₁ - v.2.1 * h₂
    · refine (mul_eq_zero.1 (?_ : t * p v = 0)).resolve_right hv
      linear_combination v.1.1 * h₂ - v.1.2 * h₁
  refine dense_iff_inter_open.2 fun N hN ⟨a, haN⟩ ↦ ?_
  -- Along `t ↦ a + ((t, 0), (0, t))` the determinant is a monic quadratic polynomial in `t`, and
  -- there are three distinct such points in `N`.
  let γ (t : 𝕜) : (𝕜 × 𝕜) × 𝕜 × 𝕜 := a + ((t, 0), (0, t))
  have hev : ∀ᶠ t in 𝓝[≠] (0 : 𝕜), γ t ∈ N := by
    have h : Continuous γ := by fun_prop
    refine ((h.tendsto 0).eventually (hN.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simpa only [γ, Prod.mk_zero_zero, add_zero] using haN
  have hex {F : Set 𝕜} (hF : F.Finite) : ∃ t, γ t ∈ N ∧ t ∉ F :=
    (hev.and (nhdsNE_le_cofinite 0 hF.compl_mem_cofinite)).exists
  obtain ⟨t, ht, -⟩ := hex finite_empty
  obtain ⟨s, hs, hst⟩ := hex (finite_singleton t)
  obtain ⟨r, hr, hrts⟩ := hex ((finite_singleton s).insert t)
  simp only [mem_singleton_iff, mem_insert_iff, not_or] at hst hrts
  -- A monic quadratic polynomial does not vanish at three distinct points.
  have key : p (γ t) ≠ 0 ∨ p (γ s) ≠ 0 ∨ p (γ r) ≠ 0 := by
    by_contra! hc
    obtain ⟨e₁, e₂, e₃⟩ := hc
    simp only [p, γ, Prod.fst_add, Prod.snd_add] at e₁ e₂ e₃
    have hs' := (mul_eq_zero.1 (by linear_combination e₂ - e₁ :
      (s - t) * (s + t + a.1.1 + a.2.2) = 0)).resolve_left (sub_ne_zero.2 hst)
    have hr' := (mul_eq_zero.1 (by linear_combination e₃ - e₁ :
      (r - t) * (r + t + a.1.1 + a.2.2) = 0)).resolve_left (sub_ne_zero.2 hrts.1)
    exact hrts.2 (by linear_combination hr' - hs')
  rcases key with h | h | h
  exacts [⟨_, ht, hp _ h⟩, ⟨_, hs, hp _ h⟩, ⟨_, hr, hp _ h⟩]

end TauCeti
