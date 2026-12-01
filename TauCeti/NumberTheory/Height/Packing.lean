/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.NumberTheory.Height.ScalarSum

import Mathlib.Basic.Rel.Cover
import Mathlib.Order.TeichmullerTukey
import TauCeti.NumberTheory.NumberField.SUnits.FinitelyGenerated
import TauCeti.NumberTheory.NumberField.SUnits.Packing

/-!
# Packing algebraic tuples by the scalar height

In a group of tuples of units of rank at most `r`, a set of algebraic tuples of scalar-sum height
at most `C` with pairwise quotient height at least `δ > 0` has at most `(1 + 2 C / δ) ^ r` elements.
Each finite test family descends to tuples of `S`-units of one number field, where the bound comes
from packing in the real span of the logarithmic images. The ambient group may have infinitely
many generators, and only the tuples in the set under consideration need to be algebraic.

A maximal separated subset gives centres with quotient height strictly less than `δ`. In
particular, torsion does not enlarge the bound: two tuples with torsion quotient cannot be
separated at positive distance.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in
  a multiplicative group*, Annals of Mathematics 155 (2002), §§6–8 and Lemma 11.2.
-/

public section

namespace TauCeti

variable {ι F : Type*} [Fintype ι] [Field F] [CharZero F]

/-- A separated set of algebraic tuples of scalar-sum height at most `C` in a group of rank at
most `r` has at most `(1 + 2 C / δ) ^ r` elements, where `δ > 0` bounds the height of every
quotient of distinct tuples from below. -/
theorem encard_le_floor_of_scalarSumHeight_le {Γ : Subgroup (ι → Fˣ)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {s : Set (ι → Fˣ)} (hsΓ : s ⊆ Γ)
    (hsalg : ∀ x ∈ s, ∀ i, IsAlgebraic ℚ (x i : F)) {C δ : ℝ} (hδ : 0 < δ)
    (hsC : ∀ x ∈ s, scalarSumHeight (fun i ↦ (x i : F)) ≤ C)
    (hsδ : s.Pairwise fun x y ↦ δ ≤ scalarSumHeight (fun i ↦ ((x / y) i : F))) :
    s.encard ≤ ⌊(1 + 2 * C / δ) ^ r⌋₊ := by
  classical
  let k := ⌊(1 + 2 * C / δ) ^ r⌋₊
  by_contra! h
  have hk : ((k + 1 : ℕ) : ℕ∞) ≤ s.encard := by
    rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top k)]
    exact h
  obtain ⟨x, hxs, hxi⟩ := (Set.le_encard_iff_exists_fin_injective s _).mp hk
  have hC : 0 ≤ C := (scalarSumHeight_nonneg _).trans (hsC _ (hxs 0))
  -- Descend the finite test family without increasing the rank.
  obtain ⟨E, hE, S, Δ, x', _, _, hΔr, hΔ, hx', _⟩ :=
    Γ.exists_numberField_subgroup_pi_unit_rank_le (z := (Empty.elim : Empty → ι → Fˣ))
      (fun j ↦ hsΓ (hxs j)) (fun j ↦ hsalg _ (hxs j)) (fun j ↦ j.elim)
  have hx'i : Function.Injective x' := by
    intro a b hab
    apply hxi
    funext i
    apply Units.ext
    rw [← hx' a i, ← hx' b i, hab]
  have hcard := NumberField.SUnit.card_le_of_scalarSumHeight_le S (hΔr.trans hr)
    (s := Finset.univ.image x') (fun y hy ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hΔ]
      exact Subgroup.subset_closure (Set.mem_range_self j)) hC hδ (by
      rintro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [← scalarSumHeight_comp (algebraMap E F)]
      simpa only [Function.comp_def, hx'] using hsC _ (hxs j)) (by
      rintro y hy z hz hyz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
      rw [← scalarSumHeight_comp (algebraMap E F)]
      simpa only [Function.comp_def, Pi.div_apply, Subgroup.coe_div, Units.val_div_eq_div_val,
        map_div₀, hx'] using hsδ (hxs a) (hxs b) (hxi.ne fun hab ↦ hyz (congrArg x' hab)))
  rw [Finset.card_image_of_injective _ hx'i, Finset.card_univ, Fintype.card_fin] at hcard
  exact (Nat.not_succ_le_self k) (Nat.le_floor hcard)

/-- A set of algebraic tuples of scalar-sum height at most `C` in a group of rank at most `r`
admits a set of at most `(1 + 2 C / δ) ^ r` centres drawn from it. Every tuple of the original
set has quotient height strictly less than `δ` from one of these centres. -/
theorem exists_finset_scalarSumHeight_div_lt {Γ : Subgroup (ι → Fˣ)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {s : Set (ι → Fˣ)} (hsΓ : s ⊆ Γ)
    (hsalg : ∀ x ∈ s, ∀ i, IsAlgebraic ℚ (x i : F)) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsC : ∀ x ∈ s, scalarSumHeight (fun i ↦ (x i : F)) ≤ C) :
    ∃ B : Finset (ι → Fˣ), (B : Set (ι → Fˣ)) ⊆ s ∧ (B.card : ℝ) ≤ (1 + 2 * C / δ) ^ r ∧
      ∀ x ∈ s, ∃ b ∈ B, scalarSumHeight (fun i ↦ ((x / b) i : F)) < δ := by
  let R : SetRel (ι → Fˣ) (ι → Fˣ) := {p | scalarSumHeight (fun i ↦ ((p.1 / p.2) i : F)) < δ}
  have hdiag (a : ι → Fˣ) : (fun i ↦ ((a / a) i : F)) = 1 := funext fun i ↦ by simp
  have : R.IsRefl := ⟨fun a ↦ by
    simpa only [R, Set.mem_ofPred_eq, hdiag, scalarSumHeight_one] using hδ⟩
  have : R.IsSymm := ⟨fun a b hab ↦ by
    have heq : (fun i ↦ ((b / a) i : F)) = (fun i ↦ ((a / b) i : F))⁻¹ := by
      funext i
      simp
    simpa only [R, Set.mem_ofPred_eq, heq, scalarSumHeight_inv] using hab⟩
  let A : Set (Set (ι → Fˣ)) := {t | t ⊆ s ∧ R.IsSeparated t}
  have hA : Order.IsOfFiniteCharacter A := by
    intro t
    constructor
    · exact fun ht u hut _ ↦ ⟨hut.trans ht.1, ht.2.mono_right hut⟩
    · intro ht
      refine ⟨fun x hx ↦ (ht {x} (Set.singleton_subset_iff.mpr hx) (Set.finite_singleton x)).1
        (Set.mem_singleton x), fun x hx y hy hxy ↦ ?_⟩
      exact (ht {x, y} (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
        ((Set.finite_singleton y).insert x)).2 (by simp) (by simp) hxy
  obtain ⟨B, _, hB⟩ := hA.exists_maximal (x := ∅) ⟨Set.empty_subset s, SetRel.IsSeparated.empty⟩
  have hcard := encard_le_floor_of_scalarSumHeight_le hr (hB.1.1.trans hsΓ)
    (fun x hx ↦ hsalg x (hB.1.1 hx)) hδ (fun x hx ↦ hsC x (hB.1.1 hx))
    (fun x hx y hy hxy ↦ le_of_not_gt (hB.1.2 hx hy hxy))
  have hfin := Set.finite_of_encard_le_coe hcard
  rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at hcard
  refine ⟨hfin.toFinset, by simpa using hB.1.1, (Nat.le_floor_iff (by positivity)).mp hcard, ?_⟩
  intro x hx
  obtain ⟨b, hb, hxb⟩ := SetRel.IsCover.of_maximal_isSeparated hB hx
  exact ⟨b, hfin.mem_toFinset.mpr hb, hxb⟩

end TauCeti
