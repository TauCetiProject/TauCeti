/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Relrank
public import TauCeti.NumberTheory.Cyclotomic.CompatibleTower
import TauCeti.FieldTheory.IntermediateField.Adjoin.QuadraticDegree
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield

/-!
# Adjoining fourth roots of unity to dyadic hosts

A compositum of a core field `M` with the real dyadic layer becomes the compositum of `M`
with the full dyadic layer after adjoining `i`. The index is at most two, even when `M`
is already imaginary. Over `M(i)` the full layer at cyclotomic order `2^(n+2)` has relative
degree dividing `2^n`.
Taking `M` to contain the auxiliary quadratic fields allows restriction from the real-layer
host to the full cyclotomic tower with a bounded relative degree.

The real cyclotomic field description is the one in Washington, *Introduction to
Cyclotomic Fields*, Chapter 3; the proof uses `IsPrimitiveRoot.adjoin_adjoin_add_inv_eq_top`.
-/

public section

open IntermediateField

namespace TauCeti.CompatibleCyclotomicTower

variable {Ω : Type*} [Field Ω] [CharZero Ω] (T : CompatibleCyclotomicTower Ω)

/-- Adjoining `ℚ(i)` to the compositum of `M` with the real dyadic layer gives the compositum
of `M` with the full dyadic layer. No disjointness between `M` and the layer is required. -/
theorem sup_adjoin_add_inv_two_pow_sup_field_four (M : IntermediateField ℚ Ω) (n : ℕ) :
    (M ⊔ ℚ⟮T.root (2 ^ (n + 2)) + (T.root (2 ^ (n + 2)))⁻¹⟯) ⊔ T.field ℚ 4 =
      M ⊔ T.field ℚ (2 ^ (n + 2)) := by
  let N := 2 ^ (n + 2)
  let : NeZero N := ⟨pow_ne_zero _ (by decide)⟩
  let F := T.field ℚ N
  let ζ := T.zeta ℚ N
  have h4 : 4 ∣ N := by simp [N, pow_add]
  let : NumberField F := IsCyclotomicExtension.numberField {N} ℚ F
  let η : F := inclusion (T.field_le ℚ h4) (T.zeta ℚ 4)
  have hη : IsPrimitiveRoot η 4 :=
    (T.isPrimitiveRoot_zeta ℚ 4).map_of_injective (inclusion_injective _)
  have htop : adjoin ℚ⟮ζ + ζ⁻¹⟯ ({η} : Set F) = ⊤ :=
    (T.isPrimitiveRoot_zeta ℚ N).adjoin_adjoin_add_inv_eq_top (by decide) hη
  -- Return from the extension over the real subfield to subfields of the original ambient field.
  have h := congrArg (fun E : IntermediateField ℚ⟮ζ + ζ⁻¹⟯ F ↦
    (E.restrictScalars ℚ).map F.val) htop
  rw [restrictScalars_adjoin_eq_sup, restrictScalars_top, IntermediateField.map_sup] at h
  simp only [adjoin_map, Set.image_singleton, map_add, map_inv₀,
    IntermediateField.map_top, fieldRange_val] at h
  have hreal : ℚ⟮T.root N + (T.root N)⁻¹⟯ ⊔ T.field ℚ 4 = F := by
    simpa only [ζ, η, coe_val, coe_inclusion, coe_zeta, field_def] using h
  rw [sup_assoc, hreal]

/-- The full dyadic compositum has degree dividing two over the corresponding real-layer
compositum. This applies whether `M` is real or imaginary. -/
theorem relfinrank_sup_field_two_pow_dvd_two (M : IntermediateField ℚ Ω) (n : ℕ) :
    (M ⊔ ℚ⟮T.root (2 ^ (n + 2)) + (T.root (2 ^ (n + 2)))⁻¹⟯).relfinrank
      (M ⊔ T.field ℚ (2 ^ (n + 2))) ∣ 2 := by
  rw [← T.sup_adjoin_add_inv_two_pow_sup_field_four M n, T.field_def ℚ 4]
  apply relfinrank_sup_adjoin_simple_dvd_two
  have hi : T.root 4 ^ 2 = (-1 : Ω) := (T.root_mul_pow 2 2).trans T.root_two
  rw [hi]
  exact neg_mem (one_mem _)

/-- Over `M(i)`, the full dyadic compositum at order `2^(n+2)` has relative degree dividing `2^n`.
No disjointness hypothesis is needed: each successive compositum adjoins a square root. -/
theorem relfinrank_sup_field_four_sup_field_two_pow_dvd (M : IntermediateField ℚ Ω) (n : ℕ) :
    (M ⊔ T.field ℚ 4).relfinrank (M ⊔ T.field ℚ (2 ^ (n + 2))) ∣ 2 ^ n := by
  let F (j : ℕ) := M ⊔ T.field ℚ (2 ^ (j + 2))
  have hmono : Monotone F := fun _ _ hjk ↦ sup_le_sup_left
    (T.field_le ℚ (pow_dvd_pow 2 (Nat.add_le_add_right hjk 2))) M
  have hstep (j : ℕ) : (F j).relfinrank (F (j + 1)) ∣ 2 := by
    let z := T.root (2 ^ (j + 1 + 2))
    have hz : z ^ 2 ∈ F j := by
      have hpow : z ^ 2 = T.root (2 ^ (j + 2)) := T.root_mul_pow (2 ^ (j + 2)) 2
      have hj : T.field ℚ (2 ^ (j + 2)) ≤ F j := le_sup_right
      exact hpow ▸ hj (T.root_mem_field ℚ (2 ^ (j + 2)))
    have hF : F j ⊔ ℚ⟮z⟯ = F (j + 1) := by
      dsimp only [F, z]
      rw [← T.field_def, sup_assoc, sup_eq_right.mpr
        (T.field_le ℚ (pow_dvd_pow 2 (by omega : j + 2 ≤ j + 1 + 2)))]
    rw [← hF]
    exact relfinrank_sup_adjoin_simple_dvd_two _ hz
  have h (j : ℕ) : (F 0).relfinrank (F j) ∣ 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← relfinrank_mul_relfinrank (hmono (Nat.zero_le j)) (hmono j.le_succ), pow_succ]
      exact mul_dvd_mul ih (hstep j)
  exact h n

end TauCeti.CompatibleCyclotomicTower
