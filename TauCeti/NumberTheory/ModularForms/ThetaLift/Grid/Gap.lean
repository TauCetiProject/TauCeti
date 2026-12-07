/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sum
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Centers

/-!
# The full gap of the theta-lift grid parameters

Parameters of both theta-lift grid center systems satisfy `HasGap (2 * g)` for any subset of
inserted blocks. This full gap, stronger than the gap supplied by separation alone, is used to
construct discrete-series cusp types for the spaces of forms, including the target forms on the
base node. The proof compares oppositely signed entries to an omitted center, shifting its
threshold by one on the enlarged grid to match the shift of the doubled stem.

The full-gap statement is `New.Data.hasGap_gridParam` in `New/UpperBound/Objects/Parameters.lean`
of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Parameters.lean
-/

open Finset TauCeti.OneSidedBound

namespace TauCeti.DiscreteSeries

variable {k κ g m t : ℕ} {enlarged : Bool}

local notation "𝒦" => thetaGridCenterSystem k κ g m t enlarged

/-- Moving the doubled threshold by the stem shift puts every stem entry at distance at
least the gap from it. -/
private theorem le_abs_sub_shifted_center_of_mem_stem (hk : k ≤ k / 2 + κ + 2 * g)
    (c : Fin m ⊕ Fin m) {y : ℤ} (hy : y ∈ (𝒦).stem) :
    (2 : ℤ) * g ≤ |y - (2 * (𝒦).center c + enlarged.toNat)| := by
  obtain ⟨i, rfl⟩ := mem_thetaGridCenterSystem_stem.mp hy
  rw [add_sub_add_right_eq_sub]
  have hstep (j : Fin m) : 2 * g ≤ 2 * ((j : ℕ) + 1) * g := by gcongr; omega
  have hcast (j : Fin m) : 2 * (((j : ℕ) + 1 : ℕ) : ℤ) + 1 = 2 * (j : ℤ) + 3 := by omega
  cases c with
  | inl j =>
    have := hstep j
    simpa only [thetaGridCenterSystem_center_inl, ← hcast j] using
      le_abs_two_mul_targetParameter_sub (k := k) (κ := κ) (g := g) (i := (i : ℕ))
        (j := (j : ℕ) + 1) (by omega)
  | inr j =>
    have := hstep j
    simpa only [thetaGridCenterSystem_center_inr, mul_neg, sub_neg_eq_add, ← hcast j] using
      le_abs_two_mul_targetParameter_add (k := k) (κ := κ) (g := g) (i := (i : ℕ))
        (j := (j : ℕ) + 1) (by omega)

/-- The shifted threshold likewise stays a full gap away from entries in any other block. -/
private theorem le_abs_sub_shifted_center_of_mem_block (ht : t < 2 * g)
    {c c' : Fin m ⊕ Fin m} (hne : c' ≠ c) {y : ℤ}
    (hy : y ∈ centeredBlock ((𝒦).center c') ((𝒦).length c')) :
    (2 : ℤ) * g ≤ |y - (2 * (𝒦).center c + enlarged.toNat)| := by
  have hshift := Bool.toNat_le enlarged
  have hlen : (𝒦).length c' ≤ t + 1 := by
    cases c' <;> simp only [thetaGridCenterSystem_length_inl, thetaGridCenterSystem_length_inr] <;>
      omega
  have hy' := (mem_doubledBlock.mp (mem_centeredBlock.mp hy)).1
  have hcent := le_abs_sub_thetaGridCenterSystem_center (k := k) (κ := κ) (t := t)
    (g := g) (enlarged := enlarged) hne
  let z : ℤ := 2 * (𝒦).center c + enlarged.toNat
  have hshifted := abs_sub_le (2 * (𝒦).center c') y z
  have htriangle := abs_sub_le (2 * (𝒦).center c') z (2 * (𝒦).center c)
  rw [abs_sub_comm (2 * (𝒦).center c') y] at hshifted
  have hz : |z - 2 * (𝒦).center c| = enlarged.toNat := by
    simp only [z, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
  rw [hz] at htriangle
  dsimp only [z] at htriangle hshifted
  omega

/-- Entries at distance more than one from the shifted threshold are on the same side
of both thresholds. -/
private theorem flips_iff_shifted (hg : 0 < g) (c : Fin m ⊕ Fin m) {y : ℤ}
    (hy : (2 : ℤ) * g ≤ |y - (2 * (𝒦).center c + enlarged.toNat)|) :
    (𝒦).Flips c y ↔
      (𝒦).kind c = .up ∧ 2 * (𝒦).center c + enlarged.toNat < y ∨
      (𝒦).kind c = .down ∧ y < 2 * (𝒦).center c + enlarged.toNat := by
  have hshift := Bool.toNat_le enlarged
  have hy' := le_abs'.mp hy
  have hup : 2 * (𝒦).center c < y ↔ 2 * (𝒦).center c + enlarged.toNat < y := by omega
  have hdown : y < 2 * (𝒦).center c ↔ y < 2 * (𝒦).center c + enlarged.toNat := by omega
  rw [(𝒦).flips_iff, hup, hdown]

public section

/-- A parameter of either theta-lift grid center system has the full gap `2 * g`, for any
subset of inserted blocks and either overall sign. In doubled coordinates its entries of
opposite signs are at least `4 * g` apart. -/
theorem CenterSystem.IsParam.hasGap_thetaGridCenterSystem {ι : Type*} [Fintype ι]
    {B : Finset (Fin m ⊕ Fin m)} {σ : ℤˣ} {s : ι → ℤˣ} {l : ι → ℤ}
    (hl : (𝒦).IsParam B σ s l) (ht : Odd t) (htg : t < 2 * g) (hr : Odd (k - 1 + m))
    (hk : k ≤ k / 2 + κ + 2 * g) : HasGap (2 * g) s l := by
  have hsep := isSeparated_thetaGridCenterSystem (enlarged := enlarged) ht htg hr hk
  refine { hl.hasGap hsep with gap_le := fun i j hne ↦ ?_ }
  have hmem (i : ι) : l i + (𝒦).lowering B ∈ (𝒦).entries B :=
    hl.image_eq ▸ mem_image_of_mem _ (mem_univ i)
  have hsign : (𝒦).sign B (l i + (𝒦).lowering B) ≠ (𝒦).sign B (l j + (𝒦).lowering B) :=
    fun h ↦ hne (by rw [hl.sign_eq i, hl.sign_eq j, h])
  obtain ⟨c, hc, hflips⟩ := CenterSystem.exists_flips_ne_of_sign_ne hsign
  have hdist {y : ℤ} (hy : y ∈ (𝒦).entries B) :
      (2 : ℤ) * g ≤ |y - (2 * (𝒦).center c + enlarged.toNat)| := by
    rcases (𝒦).mem_entries.mp hy with hs | ⟨c', hc', hs⟩
    · exact le_abs_sub_shifted_center_of_mem_stem (t := t) hk c hs
    · exact le_abs_sub_shifted_center_of_mem_block htg (ne_of_mem_of_not_mem hc' hc) hs
  have hi := hdist (hmem i)
  have hj := hdist (hmem j)
  have hg : 0 < g := by omega
  rw [flips_iff_shifted hg c hi, flips_iff_shifted hg c hj] at hflips
  rw [le_abs'] at hi hj ⊢
  cases hkind : (𝒦).kind c <;>
    simp only [hkind, true_and, reduceCtorEq, false_and, or_false, false_or] at hflips <;> omega

end

end TauCeti.DiscreteSeries
