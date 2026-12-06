/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Avoiding small sets along several surjective homomorphisms

Let `ρ i : Γ →* H i`, for `i` in a finite index type, be surjective homomorphisms onto finite
groups, and let `B i ⊆ H i`. If the proportions `|B i| / |H i|` add up to less than `1`, then some
`γ ∈ Γ` has `ρ i γ ∉ B i` for every `i` at once
(`TauCeti.exists_forall_apply_notMem_of_sum_ncard_div_lt_one`). No independence of the `ρ i` is
assumed: `Γ` may map onto a diagonal, or any other subdirect product of the `H i`.

The image of `Γ` in `∀ i, H i` is a finite group `K`, and each coordinate projection `K → H i` is
surjective, so all its fibres have the size of its kernel. The elements of `K` whose `i`-th
coordinate lies in `B i` therefore form the proportion `|B i| / |H i|` of `K`, and these sets
cannot cover `K` when their proportions add up to less than `1`.

This is how one finds a single Galois element whose images under several residual representations
with large image are simultaneously regular, as in the proof of Lemma 8.2 of the OpenAI preprint
*Modularity of elliptic curves over imaginary quadratic fields* (4 October 2026), where the
representations are an elliptic curve and its conjugate, whose joint image need not be the whole
product.
-/

public section

namespace TauCeti

/-- **Avoiding small sets along surjective homomorphisms.** Let `ρ i : Γ →* H i` be finitely many
surjective homomorphisms onto finite groups and `B i ⊆ H i`. If `∑ i, |B i| / |H i| < 1`, then
some `γ` has `ρ i γ ∉ B i` for every `i`. The `ρ i` need not be independent. -/
theorem exists_forall_apply_notMem_of_sum_ncard_div_lt_one {Γ ι : Type*} [Group Γ] [Fintype ι]
    {H : ι → Type*} [∀ i, Group (H i)] [∀ i, Finite (H i)] (ρ : ∀ i, Γ →* H i)
    (hρ : ∀ i, Function.Surjective (ρ i)) (B : ∀ i, Set (H i))
    (hB : ∑ i, ((B i).ncard : ℚ) / Nat.card (H i) < 1) :
    ∃ γ, ∀ i, ρ i γ ∉ B i := by
  -- Work in the image `K` of `Γ` in the product, a finite group projecting onto each factor.
  set K := (MonoidHom.pi ρ).range
  let π (i : ι) : K →* H i := (Pi.evalMonoidHom H i).comp K.subtype
  have hπ (i : ι) : Function.Surjective (π i) := fun h ↦ by
    obtain ⟨γ, rfl⟩ := hρ i h
    exact ⟨⟨MonoidHom.pi ρ γ, γ, rfl⟩, rfl⟩
  -- Each fibre of `π i` is a copy of its kernel, which is the proportion `1 / |H i|` of `K`.
  have hker (i : ι) : (Nat.card (π i).ker : ℚ) * Nat.card (H i) = Nat.card K := by
    rw [← (π i).ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.2 (hπ i),
      Subgroup.card_top, Nat.cast_mul]
  have hH (i : ι) : (Nat.card (H i) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  by_contra! hcover
  -- The preimages of the `B i` cover `K`, so `|K| ≤ ∑ i, |B i| |ker π i| = |K| ∑ i, |B i| / |H i|`.
  have hle : Nat.card K ≤ ∑ i, (B i).ncard * Nat.card (π i).ker := calc
    Nat.card K = (⋃ i, π i ⁻¹' B i).ncard := by
      refine (Set.ncard_univ K).symm.trans (congrArg _ (Set.iUnion_eq_univ_iff.2 ?_).symm)
      rintro ⟨_, γ, rfl⟩
      obtain ⟨i, hi⟩ := hcover γ
      exact ⟨i, hi⟩
    _ ≤ ∑ i, (π i ⁻¹' B i).ncard := Set.ncard_iUnion_le_of_fintype _
    _ = ∑ i, (B i).ncard * Nat.card (π i).ker := by
      simp_rw [← Nat.card_coe_set_eq, MonoidHom.natCard_preimage_of_surjective _ (hπ _)]
  have hK : (0 : ℚ) < Nat.card K := by exact_mod_cast Nat.card_pos
  have hsum : (∑ i, (B i).ncard * Nat.card (π i).ker : ℚ) =
      Nat.card K * ∑ i, ((B i).ncard : ℚ) / Nat.card (H i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hker i, mul_assoc, mul_div_cancel₀ _ (hH i), mul_comm]
  have hle' : (Nat.card K : ℚ) ≤ Nat.card K * ∑ i, ((B i).ncard : ℚ) / Nat.card (H i) := by
    rw [← hsum]
    exact_mod_cast hle
  exact (mul_lt_iff_lt_one_right hK).2 hB |>.not_ge hle'

end TauCeti
