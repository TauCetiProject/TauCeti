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
`TauCeti.isMulCommutative_of_isFreeGroup_of_injective_of_eventually_comm`. The input is that near
every point an element of `F` is affine on each side of the point, so two elements that fix a point
commute near it.

## Main results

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
  refine isMulCommutative_of_isFreeGroup_of_injective_of_eventually_comm
    (φ := ThompsonF.subtype.comp φ) (ThompsonF.subtype_injective.comp hφ) (fun a b ↦ ?_)
    fun p hp a b ↦ ?_
  · filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Icc (0 : ℝ) 1)] with t ht
    simp [apply_of_notMem _ ht]
  · simp only [MonoidHom.comp_apply, Subgroup.subtype_apply] at hp ⊢
    exact eventually_apply_apply_comm (hp a) (hp b)

/-- **Brin–Squier.** Thompson's group `F` contains no free group on two or more generators. -/
theorem not_injective_freeGroup_hom {ι : Type*} [Nontrivial ι] (φ : FreeGroup ι →* ThompsonF) :
    ¬ Function.Injective φ := fun hφ ↦
  not_subsingleton ι (FreeGroup.isMulCommutative_iff_subsingleton.1
    (isMulCommutative_of_isFreeGroup_of_injective hφ))

end TauCeti.ThompsonF
