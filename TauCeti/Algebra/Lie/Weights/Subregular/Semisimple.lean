/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Rank
public import TauCeti.Algebra.Lie.Weights.Borel
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.Algebra.Lie.Killing.Regular
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.Algebra.Lie.Weights.Rank
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Subregular semisimple elements

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over a field `K` of
characteristic zero, and let `H` be a splitting Cartan subalgebra. For every root `α` there is an
element `z ∈ H` at which `±α` are the only roots to vanish: over an infinite field, the hyperplane
`ker α` is not the union of its intersections with the hyperplanes `ker β` for `β ≠ ±α`. The
centralizer of `z` is `H ⊕ L_α ⊕ L_{-α}`, so it has dimension `rank L + 2`
(`TauCeti.exists_apply_eq_zero_and_finrank_ker_ad_eq_rank_add_two`), the least dimension of the
centralizer of an element that is not regular
(`LieAlgebra.rank_add_two_le_finrank_ker_ad_of_not_isCentralizerRegular`).

## Main results

* `TauCeti.exists_apply_eq_zero_and_finrank_ker_ad_eq_rank_add_two`: every root vanishes at some
  element of `H` whose centralizer has dimension `rank L + 2`.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §2.1.
-/

public section

open LieAlgebra LieModule LieAlgebra.IsKilling Module

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

namespace TauCeti

/-- For every root `α` there is an element of `H` at which `α` and `-α` are the only roots to
vanish. -/
private theorem exists_root_apply_eq_zero_and_forall_ne_zero (α : H.root) :
    ∃ z : H, (α : Weight K H L) z = 0 ∧
      ∀ β : H.root, β ≠ α → β ≠ -α → (β : Weight K H L) z ≠ 0 := by
  suffices hex : ∀ β : {β : H.root // β ≠ α ∧ β ≠ -α},
      ∃ z ∈ LinearMap.ker (Weight.toLinear K H L α), Weight.toLinear K H L (β : H.root) z ≠ 0 by
    obtain ⟨z, hz, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _ _ hex
    exact ⟨z, hz, fun β h₁ h₂ ↦ h ⟨β, h₁, h₂⟩⟩
  rintro ⟨β, h₁, h₂⟩
  by_contra! hcon
  -- otherwise `ker α ≤ ker β`, so `β` is a multiple of `α`, hence `±α`
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (Module.Dual.mem_span_singleton_of_ker_le_ker (f := Weight.toLinear K H L α)
      (g := Weight.toLinear K H L β) fun x hx ↦ hcon x hx)
  rcases eq_neg_or_eq_of_eq_smul (α : Weight K H L) (β : Weight K H L) (H.isNonZero_coe_root β) c
    (funext fun x ↦ (LinearMap.congr_fun hc x).symm) with h | h
  · exact h₂ (Subtype.val_injective h)
  · exact h₁ (Subtype.val_injective h)

/-- **Subregular semisimple elements.** Every root `α` vanishes at some element `z` of the splitting
Cartan subalgebra `H` whose centralizer has dimension `rank L + 2`. -/
theorem exists_apply_eq_zero_and_finrank_ker_ad_eq_rank_add_two (α : H.root) :
    ∃ z : H, (α : Weight K H L) z = 0 ∧
      finrank K (LinearMap.ker (ad K L (z : L))) = LieAlgebra.rank K L + 2 := by
  obtain ⟨z, hz, h⟩ := exists_root_apply_eq_zero_and_forall_ne_zero α
  refine ⟨z, hz, le_antisymm ?_
    (LieAlgebra.rank_add_two_le_finrank_ker_ad_of_not_isCentralizerRegular fun hreg ↦ ?_)⟩
  · -- the range of `ad z` contains the root spaces of all roots other than `±α`
    have hle : (rootSpaceSpan H ({α, -α}ᶜ : Set H.root)).toSubmodule ≤
        LinearMap.range (ad K L (z : L)) := fun x hx ↦ by
      rw [LieSubmodule.mem_toSubmodule, rootSpaceSpan_eq_iSup] at hx
      refine LieSubmodule.iSup_induction _ (motive := (· ∈ LinearMap.range (ad K L (z : L)))) hx
        (fun β x hx ↦ ?_) (zero_mem _) fun _ _ ↦ add_mem
      have hβ : ((β : H.root) : Weight K H L) z ≠ 0 := h β (fun h ↦ β.property (.inl h))
        fun h ↦ β.property (.inr h)
      have hzx : ⁅(z : L), x⁆ = ((β : H.root) : Weight K H L) z • x :=
        lie_eq_smul_of_mem_rootSpace hx z
      exact ⟨(((β : H.root) : Weight K H L) z)⁻¹ • x, by
        rw [map_smul, ad_apply, hzx, inv_smul_smul₀ hβ]⟩
    have h₁ := Submodule.finrank_mono hle
    rw [LieSubmodule.finrank_toSubmodule, finrank_rootSpaceSpan, Set.ncard_compl] at h₁
    have h₂ := Set.ncard_insert_le α {-α}
    rw [Set.ncard_singleton] at h₂
    have h₃ := finrank_eq_finrank_cartan_add_card_root H
    have h₄ := (ad K L (z : L)).finrank_range_add_finrank_ker
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h₁
    rw [H.rank_eq_finrank_cartan]
    omega
  · -- the centralizer of `z` contains `H` and the root space of `α`
    have hHz : H.toSubmodule = LinearMap.ker (ad K L (z : L)) := by
      refine Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) ?_
      · rw [LinearMap.mem_ker, ad_apply]
        exact congrArg Subtype.val (trivial_lie_zero H H z ⟨x, hx⟩)
      · rw [LieAlgebra.isCentralizerRegular_iff_finrank_ker_ad_eq_rank.mp hreg,
          H.rank_eq_finrank_cartan, LieSubalgebra.finrank_toSubmodule]
    obtain ⟨e, he, he0⟩ := (α : Weight K H L).exists_ne_zero
    have heH : e ∈ H.toSubmodule := hHz ▸ by
      have hze : ⁅(z : L), e⁆ = (α : Weight K H L) z • e := lie_eq_smul_of_mem_rootSpace he z
      rw [LinearMap.mem_ker, ad_apply, hze, hz, zero_smul]
    obtain ⟨w, hw⟩ := Function.ne_iff.mp (H.isNonZero_coe_root α)
    have hwe : ⁅(w : L), e⁆ = (α : Weight K H L) w • e := lie_eq_smul_of_mem_rootSpace he w
    refine smul_ne_zero hw he0 (hwe.symm.trans ?_)
    exact congrArg Subtype.val (trivial_lie_zero H H w ⟨e, heH⟩)

end TauCeti
