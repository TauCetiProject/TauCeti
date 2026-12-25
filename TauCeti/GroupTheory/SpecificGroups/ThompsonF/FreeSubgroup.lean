/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Dynamics.OrderIso.FreeSubgroup

/-!
# Thompson's group `F` has no nonabelian free subgroup

Brin and Squier proved that a group of piecewise linear homeomorphisms of an interval contains no
free group of rank two. We deduce this for Thompson's group `F` from
`TauCeti.isMulCommutative_of_isFreeGroup_of_injective`. The input is that an element of `F` is
affine on each side of every point, so two elements that fix a point commute near it.

## Main results

* `TauCeti.ThompsonF.exists_eventually_nhdsGE_apply_eq`,
  `TauCeti.ThompsonF.exists_eventually_nhdsLE_apply_eq`: to the right and to the left of every
  point, an element of `F` is affine with slope a power of `2`.
* `TauCeti.ThompsonF.eventually_apply_apply_comm`: two elements of `F` with a common fixed point
  commute near it.
* `TauCeti.ThompsonF.isMulCommutative_of_isFreeGroup_of_injective`: a free group that embeds in `F`
  is commutative.
* `TauCeti.ThompsonF.not_injective_freeGroup_hom`: no homomorphism to `F` from a free group on at
  least two generators is injective.

## References

* M. G. Brin and C. C. Squier, *Groups of piecewise linear homeomorphisms of the real line*,
  Invent. Math. 79 (1985), 485–498, Theorem 3.1.
* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, Corollary 4.9.
-/

public section

open Filter Set Topology

namespace TauCeti.ThompsonF

/-- Every point is the only possible subdivision point in some open interval around it. -/
private theorem exists_Ioo_forall_eq {n : ℕ} (p : Fin n → ℝ) (x : ℝ) :
    ∃ a b, a < x ∧ x < b ∧ ∀ i, p i ∈ Ioo a b → p i = x := by
  have h : (range p \ {x})ᶜ ∈ 𝓝 x :=
    ((finite_range p).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨a, b, hx, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  refine ⟨a, b, hx.1, hx.2, fun i hi ↦ ?_⟩
  by_contra hne
  exact hab hi ⟨mem_range_self i, hne⟩

/-- To the right of every point, an element of `F` is affine with slope a power of `2`. -/
theorem exists_eventually_nhdsGE_apply_eq (f : ThompsonF) (x : ℝ) :
    ∃ k : ℤ, ∀ᶠ t in 𝓝[≥] x, (f : ℝ ≃o ℝ) t = (f : ℝ ≃o ℝ) x + (2 : ℝ) ^ k * (t - x) := by
  rcases lt_or_ge x 0 with h0 | h0
  · refine ⟨0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h0)] with t ht
    simp [apply_of_nonpos f (le_of_lt ht), apply_of_nonpos f h0.le]
  rcases le_or_gt 1 x with h1 | h1
  · refine ⟨0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [apply_of_one_le f (h1.trans ht), apply_of_one_le f h1]
  obtain ⟨n, p, k, hf⟩ := isDyadicPL_iff.1 (isDyadicPL f)
  obtain ⟨a, b, hax, hxb, hp⟩ := exists_Ioo_forall_eq p x
  obtain ⟨k, hk⟩ := hf.exists_zpow_affine h0 (lt_min hxb h1) (min_le_right _ _) fun i hi ↦
    hi.1.ne' (hp i ⟨hax.trans hi.1, hi.2.trans_le (min_le_left _ _)⟩)
  exact ⟨k, mem_of_superset (Icc_mem_nhdsGE (lt_min hxb h1)) hk⟩

/-- To the left of every point, an element of `F` is affine with slope a power of `2`. -/
theorem exists_eventually_nhdsLE_apply_eq (f : ThompsonF) (x : ℝ) :
    ∃ k : ℤ, ∀ᶠ t in 𝓝[≤] x, (f : ℝ ≃o ℝ) t = (f : ℝ ≃o ℝ) x + (2 : ℝ) ^ k * (t - x) := by
  rcases le_or_gt x 0 with h0 | h0
  · refine ⟨0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [apply_of_nonpos f (le_trans ht h0), apply_of_nonpos f h0]
  rcases lt_or_ge 1 x with h1 | h1
  · refine ⟨0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with t ht
    simp [apply_of_one_le f (le_of_lt ht), apply_of_one_le f h1.le]
  obtain ⟨n, p, k, hf⟩ := isDyadicPL_iff.1 (isDyadicPL f)
  obtain ⟨a, b, hax, hxb, hp⟩ := exists_Ioo_forall_eq p x
  have hlt := max_lt hax h0
  obtain ⟨k, hk⟩ := hf.exists_zpow_affine (le_max_right a 0) hlt h1 fun i hi ↦
    hi.2.ne (hp i ⟨(le_max_left _ _).trans_lt hi.1, hi.2.trans hxb⟩)
  refine ⟨k, mem_of_superset (Icc_mem_nhdsLE hlt) fun t ht ↦ ?_⟩
  rw [mem_ofPred_eq, hk t ht, hk x (right_mem_Icc.2 hlt.le)]
  ring

/-- Two elements of `F` that fix a point `x` commute near `x`. -/
theorem eventually_apply_apply_comm {f g : ThompsonF} {x : ℝ} (hf : (f : ℝ ≃o ℝ) x = x)
    (hg : (g : ℝ ≃o ℝ) x = x) :
    ∀ᶠ t in 𝓝 x, (f : ℝ ≃o ℝ) ((g : ℝ ≃o ℝ) t) = (g : ℝ ≃o ℝ) ((f : ℝ ≃o ℝ) t) := by
  -- It is enough to consider one side of `x`, on which both elements are affine.
  have key (s : Set ℝ) (hs : ∀ h : ThompsonF, (h : ℝ ≃o ℝ) x = x → MapsTo (h : ℝ ≃o ℝ) s s)
      (haff : ∀ h : ThompsonF, ∃ k : ℤ, ∀ᶠ t in 𝓝[s] x,
        (h : ℝ ≃o ℝ) t = (h : ℝ ≃o ℝ) x + (2 : ℝ) ^ k * (t - x)) :
      ∀ᶠ t in 𝓝[s] x, (f : ℝ ≃o ℝ) ((g : ℝ ≃o ℝ) t) = (g : ℝ ≃o ℝ) ((f : ℝ ≃o ℝ) t) := by
    have ht (h : ThompsonF) (hx : (h : ℝ ≃o ℝ) x = x) :
        Tendsto (h : ℝ ≃o ℝ) (𝓝[s] x) (𝓝[s] x) := by
      simpa only [hx] using
        ((h : ℝ ≃o ℝ).continuous.continuousWithinAt (x := x)).tendsto_nhdsWithin (hs h hx)
    obtain ⟨k, hk⟩ := haff f
    obtain ⟨l, hl⟩ := haff g
    filter_upwards [hk, hl, (ht f hf).eventually hl, (ht g hg).eventually hk] with t h₁ h₂ h₃ h₄
    rw [h₃, h₄, h₁, h₂, hf, hg]
    ring
  rw [← nhdsLE_sup_nhdsGE, eventually_sup]
  exact ⟨key _ (fun h hx t ht ↦ ((h : ℝ ≃o ℝ).monotone ht).trans_eq hx)
      fun h ↦ exists_eventually_nhdsLE_apply_eq h x,
    key _ (fun h hx t ht ↦ hx.symm.trans_le ((h : ℝ ≃o ℝ).monotone ht))
      fun h ↦ exists_eventually_nhdsGE_apply_eq h x⟩

/-- **Brin–Squier.** A free group that embeds in Thompson's group `F` is commutative, that is,
trivial or infinite cyclic. -/
theorem isMulCommutative_of_isFreeGroup_of_injective {H : Type*} [Group H] [IsFreeGroup H]
    {φ : H →* ThompsonF} (hφ : Function.Injective φ) : IsMulCommutative H := by
  refine TauCeti.isMulCommutative_of_isFreeGroup_of_injective
    (φ := ThompsonF.subtype.comp φ) (ThompsonF.subtype_injective.comp hφ) (fun a b ↦ ?_)
    fun p hp a b ↦ eventually_apply_apply_comm (hp a) (hp b)
  filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Icc (0 : ℝ) 1)] with t ht
  simp [apply_of_notMem _ ht]

/-- **Brin–Squier.** Thompson's group `F` contains no free group on two or more generators. -/
theorem not_injective_freeGroup_hom {ι : Type*} [Nontrivial ι] (φ : FreeGroup ι →* ThompsonF) :
    ¬ Function.Injective φ := fun hφ ↦
  not_subsingleton ι (FreeGroup.isMulCommutative_iff_subsingleton.1
    (isMulCommutative_of_isFreeGroup_of_injective hφ))

end TauCeti.ThompsonF
