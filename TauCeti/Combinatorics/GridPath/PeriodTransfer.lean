/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Nat.Defs
public import TauCeti.Combinatorics.GridPath.TwoGrid

/-!
# Transfer of periods through two grids

A square exchange transfers bounded data across a turn, with a possible change in the bound
and a scalar depending on the twist. The period comparison uses proportionality uniformly in
both the twist and the test vectors, but the proportionality multiplier may depend on the real
point. Composing the exchanges multiplies the bounds and the scalars, using each square once.
This allows the period on the first path to be read from a calculation on the last path.

The period-transfer statement follows `New.Data.exists_transfersPeriods_first_last` in
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/DiagonalTurns.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DiagonalTurns.lean
-/

public section

open Finset

namespace TauCeti.TwoGridPath

variable {m : ℕ} {T G 𝕜 : Type*} {X : T → Type*} [CommMonoid 𝕜]
  {D : TwoGridPath m → (T → ℕ) → Type*}

/-- `TransfersPeriods P Γ Γ' k c` moves any datum of bound `N` on `Γ` to one of bound `k * N`
on `Γ'`. A comparison of the new period with a test family `F` gives a comparison of the
old period with `F / c`. At each real point `g` the comparing scalar is independent of the
twist `t` and the test input `x`. The factors `c t` are units; the comparing scalar may be zero. -/
def TransfersPeriods (P : ∀ Γ {N}, D Γ N → G → ∀ t, X t → 𝕜)
    (Γ Γ' : TwoGridPath m) (k : T → ℕ) (c : T → 𝕜ˣ) : Prop :=
  ∀ (N : T → ℕ) (d : D Γ N), ∃ d' : D Γ' (k * N), ∀ (F : ∀ t, X t → 𝕜),
    (∀ g, ∃ a : 𝕜, ∀ t x, P Γ' d' g t x = a * F t x) →
    ∀ g, ∃ a : 𝕜, ∀ t x, P Γ d g t x = a * (↑((c t)⁻¹) * F t x)

variable {P : ∀ Γ {N}, D Γ N → G → ∀ t, X t → 𝕜} {Γ Γ' Γ'' : TwoGridPath m}
  {k k' : T → ℕ} {c c' : T → 𝕜ˣ}

/-- Transfer is equivalent to finding bounded data on the new path such that every
proportionality there gives a proportionality on the old path after division by `c`. -/
theorem transfersPeriods_iff : TransfersPeriods P Γ Γ' k c ↔
    ∀ (N : T → ℕ) (d : D Γ N), ∃ d' : D Γ' (k * N), ∀ (F : ∀ t, X t → 𝕜),
      (∀ g, ∃ a : 𝕜, ∀ t x, P Γ' d' g t x = a * F t x) →
      ∀ g, ∃ a : 𝕜, ∀ t x, P Γ d g t x = a * (↑((c t)⁻¹) * F t x) := Iff.rfl

/-- Transfer on the same path does not change the bound or scalar. -/
theorem transfersPeriods_refl (Γ : TwoGridPath m) : TransfersPeriods P Γ Γ 1 1 := by
  refine transfersPeriods_iff.mpr fun N d ↦ ?_
  rw [one_mul]
  exact ⟨d, fun F hF ↦ by simpa using hF⟩

/-- Consecutive transfers multiply both the datum bounds and the exchange scalars. -/
theorem TransfersPeriods.trans (h : TransfersPeriods P Γ Γ' k c)
    (h' : TransfersPeriods P Γ' Γ'' k' c') : TransfersPeriods P Γ Γ'' (k * k') (c * c') := by
  refine transfersPeriods_iff.mpr fun N d ↦ ?_
  obtain ⟨d', hd'⟩ := transfersPeriods_iff.mp h N d
  rw [mul_comm k k', mul_assoc]
  obtain ⟨d'', hd''⟩ := transfersPeriods_iff.mp h' (k * N) d'
  refine ⟨d'', fun F hF g ↦ ?_⟩
  obtain ⟨a, ha⟩ := hd' (fun t x ↦ ↑((c' t)⁻¹) * F t x) (hd'' F hF) g
  refine ⟨a, fun t x ↦ (ha t x).trans ?_⟩
  simp only [Pi.mul_apply, mul_inv_rev, Units.val_mul]
  ac_rfl

/-- If every turn transfers periods with bound and scalar factors assigned to its square,
then the first-to-last transfer has factors given by their products over the whole grid. -/
theorem transfersPeriods_first_last (k : ℕ × ℕ → T → ℕ) (c : ℕ × ℕ → T → 𝕜ˣ)
    (h : ∀ {Γ Γ' s}, Γ.Turn s Γ' → TransfersPeriods P Γ Γ' (k s) (c s)) :
    TransfersPeriods P (first m) (last m) (∏ s ∈ range m ×ˢ range m, k s)
      (∏ s ∈ range m ×ˢ range m, c s) := by
  apply turn_induction (motive := fun Γ S ↦
    TransfersPeriods P Γ (last m) (∏ s ∈ S, k s) (∏ s ∈ S, c s))
  · rw [prod_empty, prod_empty]
    exact transfersPeriods_refl (P := P) (last m)
  · intro Γ s Γ' S ht hs hind
    rw [prod_insert hs, prod_insert hs]
    exact TransfersPeriods.trans (h ht) hind

/-- If each turn multiplies the bound by at most the same prescribed factor `k`
(in the sense that it produces data with bound `k * N`), the first-to-last transfer
has bound factor `k ^ (m * m)`. The scalar factor still depends on the individual squares. -/
theorem transfersPeriods_first_last_pow (k : T → ℕ) (c : ℕ × ℕ → T → 𝕜ˣ)
    (h : ∀ {Γ Γ' s}, Γ.Turn s Γ' → TransfersPeriods P Γ Γ' k (c s)) :
    TransfersPeriods P (first m) (last m) (k ^ (m * m))
      (∏ s ∈ range m ×ˢ range m, c s) := by
  have hk : (∏ _s ∈ range m ×ˢ range m, k) = k ^ (m * m) := by
    rw [prod_const, card_product, card_range]
  rw [← hk]
  exact transfersPeriods_first_last (fun _ ↦ k) c h

end TauCeti.TwoGridPath
