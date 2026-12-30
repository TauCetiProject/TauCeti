/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Basic
public import TauCeti.Combinatorics.PosetPolytope.Transfer
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lattice points of the order and chain polytopes

For a finite partial order `P` and a natural number `m`, the dilates `m • orderPolytope P` and
`m • chainPolytope P` contain the same number of points of the lattice `ℤ^P`, namely the number
of monotone maps from `P` to a chain with `m + 1` elements. In Stanley's notation this number is
`Ω(P, m + 1)`, the value of the order polynomial of `P` at `m + 1`.

For the order polytope this is a description of the lattice points: they are the monotone functions
with integer values between `0` and `m`. For the chain polytope it follows from Stanley's transfer
map, which commutes with dilation and preserves integrality in both directions, and so matches the
lattice points of the two dilates.

## Main results

* `TauCeti.mem_smul_orderPolytope`, `TauCeti.mem_smul_chainPolytope`: the inequalities that cut out
  the dilates by a real number `c ≥ 0`, including `c = 0`.
* `TauCeti.comp_mem_smul_chainPolytope_iff`: the dilates of the chain polytope depend only on which
  pairs of elements are comparable.
* `TauCeti.transfer_mem_smul_chainPolytope_iff`: transfer matches the dilates of the two polytopes.
* `TauCeti.ncard_intCast_mem_smul_orderPolytope`: the number of lattice points of
  `m • orderPolytope P` is the number of monotone maps `P →o Fin (m + 1)`.
* `TauCeti.ncard_intCast_mem_smul_chainPolytope_eq_orderPolytope`: the dilates of the two
  polytopes by a real number `c ≥ 0` have equally many lattice points.
* `TauCeti.ncard_intCast_mem_smul_chainPolytope`: the number of lattice points of
  `m • chainPolytope P` is the number of monotone maps `P →o Fin (m + 1)`.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Theorem 4.1.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {P : Type*}

/-! ### Dilates of the two polytopes -/

/-- For `0 ≤ c`, the dilate `c • orderPolytope P` consists of the monotone functions with values in
`[0, c]`. -/
theorem mem_smul_orderPolytope [Preorder P] {c : ℝ} (hc : 0 ≤ c) {f : P → ℝ} :
    f ∈ c • orderPolytope P ↔ (∀ x, 0 ≤ f x ∧ f x ≤ c) ∧ Monotone f := by
  rcases hc.eq_or_lt with rfl | hc
  · have hne : (orderPolytope P).Nonempty :=
      ⟨0, mem_orderPolytope.2 ⟨fun _ ↦ by simp, monotone_const⟩⟩
    rw [Set.zero_smul_set hne, Set.mem_zero]
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ by simp, monotone_const⟩
    · exact fun h ↦ funext fun x ↦ le_antisymm (h.1 x).2 (h.1 x).1
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_orderPolytope]
    simp only [Pi.smul_apply, smul_eq_mul, Monotone, inv_mul_le_iff₀ hc, mul_one,
      mul_inv_cancel_left₀ hc.ne', mul_nonneg_iff_of_pos_left (inv_pos.2 hc)]

/-- For `0 ≤ c`, the dilate `c • chainPolytope P` consists of the nonnegative functions whose sum
over every finite chain is at most `c`. -/
theorem mem_smul_chainPolytope [LE P] {c : ℝ} (hc : 0 ≤ c) {g : P → ℝ} :
    g ∈ c • chainPolytope P ↔
      (∀ x, 0 ≤ g x) ∧ ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ x ∈ s, g x ≤ c := by
  rcases hc.eq_or_lt with rfl | hc
  · have hne : (chainPolytope P).Nonempty := ⟨0, mem_chainPolytope.2 ⟨fun _ ↦ le_rfl, by simp⟩⟩
    rw [Set.zero_smul_set hne, Set.mem_zero]
    constructor
    · rintro rfl
      simp
    · exact fun h ↦ funext fun x ↦ le_antisymm (by simpa using h.2 {x} (by simp)) (h.1 x)
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_chainPolytope]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_le_iff₀ hc, mul_one,
      mul_nonneg_iff_of_pos_left (inv_pos.2 hc)]

/-- **The dilates of the chain polytope depend only on comparability**: relabelling the coordinates
along a bijection that preserves and reflects comparability identifies the dilates of the two chain
polytopes by a real number `c`. -/
theorem comp_mem_smul_chainPolytope_iff {Q : Type*} [LE P] [LE Q] (σ : P ≃ Q)
    (hσ : ∀ x y, Relation.SymmGen (· ≤ ·) (σ x) (σ y) ↔ Relation.SymmGen (· ≤ ·) x y)
    {c : ℝ} {g : Q → ℝ} : g ∘ σ ∈ c • chainPolytope P ↔ g ∈ c • chainPolytope Q := by
  simp only [Set.mem_smul_set]
  refine (σ.arrowCongr (.refl ℝ)).exists_congr fun f ↦ ?_
  rw [← comp_mem_chainPolytope_iff σ hσ, ← σ.surjective.injective_comp_right.eq_iff]
  simp [Function.comp_def, funext_iff]

/-- The transfer map matches the dilates of the two polytopes by a real number `c ≥ 0`. -/
theorem transfer_mem_smul_chainPolytope_iff [PartialOrder P] [Finite P] {c : ℝ} (hc : 0 ≤ c)
    {f : P → ℝ} : transfer f ∈ c • chainPolytope P ↔ f ∈ c • orderPolytope P := by
  have himage : c • chainPolytope P = transfer '' (c • orderPolytope P) := by
    rw [← image_transfer_orderPolytope, ← Set.image_smul, ← Set.image_smul, Set.image_image,
      Set.image_image]
    exact Set.image_congr fun f _ ↦ (transfer_smul hc f).symm
  rw [himage, transfer_injective.mem_set_image]

/-! ### Lattice points -/

/-- The lattice points of `m • orderPolytope P` are the monotone functions with integer values
between `0` and `m`. -/
theorem intCast_mem_smul_orderPolytope_iff [Preorder P] {m : ℕ} {h : P → ℤ} :
    (fun x ↦ (h x : ℝ)) ∈ (m : ℝ) • orderPolytope P ↔
      (∀ x, 0 ≤ h x ∧ h x ≤ m) ∧ Monotone h := by
  rw [mem_smul_orderPolytope m.cast_nonneg]
  simp only [Monotone]
  norm_cast

/-- The lattice points of `m • chainPolytope P` are the functions with nonnegative integer values
whose sum over every finite chain is at most `m`. -/
theorem intCast_mem_smul_chainPolytope_iff [LE P] {m : ℕ} {h : P → ℤ} :
    (fun x ↦ (h x : ℝ)) ∈ (m : ℝ) • chainPolytope P ↔
      (∀ x, 0 ≤ h x) ∧ ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ x ∈ s, h x ≤ m := by
  rw [mem_smul_chainPolytope m.cast_nonneg]
  norm_cast

/-- **Lattice points of the order polytope**: the dilate `m • orderPolytope P` has as many lattice
points as there are monotone maps from `P` to a chain with `m + 1` elements. For infinite `P` there
may be infinitely many of them, and then both sides are `0`. -/
theorem ncard_intCast_mem_smul_orderPolytope [Preorder P] (m : ℕ) :
    {h : P → ℤ | (fun x ↦ (h x : ℝ)) ∈ (m : ℝ) • orderPolytope P}.ncard =
      Nat.card (P →o Fin (m + 1)) := by
  have hinj : Function.Injective fun (φ : P →o Fin (m + 1)) x ↦ ((φ x : ℕ) : ℤ) :=
    fun φ ψ hφψ ↦ OrderHom.ext _ _ <| funext fun x ↦ Fin.ext <| by simpa using congrFun hφψ x
  rw [← Set.ncard_range_of_injective hinj]
  congr 1
  ext h
  rw [Set.mem_ofPred_eq, intCast_mem_smul_orderPolytope_iff]
  constructor
  · rintro ⟨hm, hmono⟩
    exact ⟨⟨fun x ↦ ⟨(h x).toNat, by have := hm x; omega⟩,
      fun x y hxy ↦ Int.toNat_le_toNat (hmono hxy)⟩, funext fun x ↦ Int.toNat_of_nonneg (hm x).1⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨fun x ↦ ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (φ x).is_le⟩,
      fun x y hxy ↦ Int.ofNat_le.2 (φ.monotone hxy)⟩

/-- **The order and chain polytopes have the same lattice-point counts**: for every real `c ≥ 0`,
the dilates of the two polytopes by `c` contain equally many lattice points. -/
theorem ncard_intCast_mem_smul_chainPolytope_eq_orderPolytope [PartialOrder P] [Finite P]
    {c : ℝ} (hc : 0 ≤ c) :
    {h : P → ℤ | (fun x ↦ (h x : ℝ)) ∈ c • chainPolytope P}.ncard =
      {h : P → ℤ | (fun x ↦ (h x : ℝ)) ∈ c • orderPolytope P}.ncard := by
  have hinj : Function.Injective fun (h : P → ℤ) x ↦ (h x : ℝ) := Int.cast_injective.comp_left
  have hrange (f : P → ℝ) :
      f ∈ Set.range (fun (h : P → ℤ) x ↦ (h x : ℝ)) ↔ ∀ x, ∃ z : ℤ, 1 * f x = z := by
    simp only [Set.mem_range, funext_iff, one_mul, Classical.skolem, eq_comm]
  -- Count the lattice points as real functions; transfer is then a bijection between them.
  have hcount (S : Set (P → ℝ)) : {h : P → ℤ | (fun x ↦ (h x : ℝ)) ∈ S}.ncard =
      (S ∩ Set.range fun (h : P → ℤ) x ↦ (h x : ℝ)).ncard := by
    rw [← Set.image_preimage_eq_inter_range, Set.ncard_image_of_injective _ hinj, Set.preimage]
  rw [hcount, hcount, ← Set.ncard_image_of_injective (c • orderPolytope P ∩ _) transfer_injective]
  congr 1
  ext g
  obtain ⟨f, rfl⟩ := transferEquiv.surjective g
  rw [coe_transferEquiv, transfer_injective.mem_set_image, Set.mem_inter_iff, Set.mem_inter_iff,
    transfer_mem_smul_chainPolytope_iff hc, hrange, hrange, transfer_integral 1 f]

/-- **Lattice points of the chain polytope**: the dilate `m • chainPolytope P` has as many lattice
points as there are monotone maps from `P` to a chain with `m + 1` elements. -/
theorem ncard_intCast_mem_smul_chainPolytope [PartialOrder P] [Finite P] (m : ℕ) :
    {h : P → ℤ | (fun x ↦ (h x : ℝ)) ∈ (m : ℝ) • chainPolytope P}.ncard =
      Nat.card (P →o Fin (m + 1)) := by
  rw [ncard_intCast_mem_smul_chainPolytope_eq_orderPolytope m.cast_nonneg,
    ncard_intCast_mem_smul_orderPolytope]

end TauCeti
