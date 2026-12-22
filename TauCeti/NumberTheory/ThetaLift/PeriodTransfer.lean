/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.PowerModulus
public import TauCeti.Combinatorics.GridPath.TwoGrid

/-!
# Transfer of theta periods through two grids

A transfer sends bounded period data to bounded data on a new path. If the new periods are
proportional to a test family, the old periods are proportional to that family divided by the
transfer scalar. Proportionality is at each evaluation point, with one constant for all twists
and all pairs of test forms at that point. The size costs and transfer scalars multiply along
turns. Every square between the paths contributes exactly once in the first-to-last transfer.

This is the composition step of `New.Data.exists_transfersPeriods_first_last` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DiagonalTurns.lean).
-/

public section

open scoped BigOperators

namespace TauCeti.ThetaLift

variable {ι X 𝕜 : Type*} {V : ι → Type*}

/-- `P` is proportional to the test family `F` when at each point `x` one scalar works
for all twists `i` and all tests `v` at twist `i`. The scalar may be zero. -/
def PeriodProportional [Mul 𝕜] (P : X → ∀ i, V i → 𝕜) (F : ∀ i, V i → 𝕜) : Prop :=
  ∀ x, ∃ a : 𝕜, ∀ i v, P x i v = a * F i v

/-- Pointwise characterization of proportionality to a test family. -/
theorem periodProportional_iff [Mul 𝕜] {P : X → ∀ i, V i → 𝕜} {F : ∀ i, V i → 𝕜} :
    PeriodProportional P F ↔ ∀ x, ∃ a : 𝕜, ∀ i v, P x i v = a * F i v := Iff.rfl

section Transfers

variable [Monoid 𝕜] {D E G : (ι → ℕ) → Type*}

/-- Transfer from the period evaluator `P` to `Q`, with twistwise size cost `k` and unit
scalar `c`. Each datum of bound `B` has a new datum of bound `k * B`, independent of the test
family `F`. If the new periods are proportional to `F`, the old periods are proportional to
`F / c` (right multiplication by the inverse unit at each twist). The types `D B` and `E B`
represent the admissible data at bound `B` on the two paths. -/
def TransfersPeriods (P : ∀ B, D B → X → ∀ i, V i → 𝕜) (Q : ∀ B, E B → X → ∀ i, V i → 𝕜)
    (k : ι → ℕ) (c : ι → 𝕜ˣ) : Prop :=
  ∀ B d, ∃ e : E (k * B), ∀ F : ∀ i, V i → 𝕜,
    PeriodProportional (Q (k * B) e) F → PeriodProportional (P B d) (fun i v ↦ F i v * ↑((c i)⁻¹))

variable {P : ∀ B, D B → X → ∀ i, V i → 𝕜} {Q : ∀ B, E B → X → ∀ i, V i → 𝕜}
  {R : ∀ B, G B → X → ∀ i, V i → 𝕜} {k l : ι → ℕ} {c d : ι → 𝕜ˣ}

/-- Characterize a transfer by the existence of bounded data pulling back proportionality. -/
theorem transfersPeriods_iff : TransfersPeriods P Q k c ↔
    ∀ B d, ∃ e : E (k * B), ∀ F : ∀ i, V i → 𝕜,
      PeriodProportional (Q (k * B) e) F →
        PeriodProportional (P B d) (fun i v ↦ F i v * ↑((c i)⁻¹)) := Iff.rfl

/-- Staying on the same path does not change the bound or rescale the periods. -/
theorem TransfersPeriods.refl (P : ∀ B, D B → X → ∀ i, V i → 𝕜) :
    TransfersPeriods P P 1 1 := by
  apply transfersPeriods_iff.mpr
  intro B a
  rw [one_mul]
  exact ⟨a, fun F hF ↦ by simpa only [Pi.one_apply, inv_one, Units.val_one, mul_one] using hF⟩

/-- Successive transfers multiply both their size costs and their scalar families. -/
theorem TransfersPeriods.trans (hPQ : TransfersPeriods P Q k c) (hQR : TransfersPeriods Q R l d) :
    TransfersPeriods P R (k * l) (c * d) := by
  apply transfersPeriods_iff.mpr
  intro B a
  obtain ⟨b, hb⟩ := transfersPeriods_iff.mp hPQ B a
  obtain ⟨e, he⟩ := transfersPeriods_iff.mp hQR (k * B) b
  -- Align the two indices for the final datum before applying the proportionality laws.
  have hB : l * (k * B) = (k * l) * B := by ac_rfl
  rw [← hB]
  refine ⟨e, fun F hF ↦ ?_⟩
  simpa only [Pi.mul_apply, mul_inv_rev, Units.val_mul, mul_assoc] using
    hb _ (he F hF)

/-- A transfer can use a larger cost if enlarging the bound preserves the periods of each
admissible datum on the destination path. -/
theorem TransfersPeriods.mono_cost (h : TransfersPeriods P Q k c) (hk : k ≤ l)
    (hwiden : ∀ {B B' : ι → ℕ}, B ≤ B' → ∀ e : E B, ∃ e' : E B', Q B' e' = Q B e) :
    TransfersPeriods P Q l c := by
  apply transfersPeriods_iff.mpr
  intro B a
  obtain ⟨e, he⟩ := transfersPeriods_iff.mp h B a
  obtain ⟨e', he'⟩ := hwiden (fun i ↦ Nat.mul_le_mul_right (B i) (hk i)) e
  exact ⟨e', fun F hF ↦ he F (he' ▸ hF)⟩

end Transfers

open Finset

/-- If each turn has a common twistwise size cost `k` and its scalar has modulus `f s`
up to a power of the twisting norm `N`, the whole grid costs `k ^ (m * m)`. The scalar
of this transfer has modulus the product over all `m * m` squares, up to a single
power of `N` uniform in the twist. This does not require the transfers themselves to
be independent of the order of the turns. -/
theorem exists_transfersPeriods_first_last {m : ℕ} {ι X 𝕜 : Type*}
    [Monoid 𝕜] [Norm 𝕜] [NormMulClass 𝕜]
    {V : ι → Type*} {D : TwoGridPath m → (ι → ℕ) → Type*}
    (P : ∀ Γ B, D Γ B → X → ∀ i, V i → 𝕜) (k : ι → ℕ) (N : ι → ℕ+)
    (f : ℕ × ℕ → ι → ℝ)
    (hturn : ∀ {Γ Γ' : TwoGridPath m} {s : ℕ × ℕ}, Γ.Turn s Γ' →
      ∃ c : ι → 𝕜ˣ, HasNormUpToPower N (fun i ↦ (c i : 𝕜)) (f s) ∧
        TransfersPeriods (P Γ) (P Γ') k c) :
    ∃ c : ι → 𝕜ˣ, HasNormUpToPower N (fun i ↦ (c i : 𝕜)) (∏ s ∈ range m ×ˢ range m, f s) ∧
      TransfersPeriods (P (TwoGridPath.first m)) (P (TwoGridPath.last m)) (k ^ (m * m)) c := by
  simpa only [card_product, card_range] using
    (TwoGridPath.turn_induction (m := m)
      (motive := fun Γ S ↦ ∃ c : ι → 𝕜ˣ,
        HasNormUpToPower N (fun i ↦ (c i : 𝕜)) (∏ s ∈ S, f s) ∧
        TransfersPeriods (P Γ) (P (TwoGridPath.last m)) (k ^ S.card) c)
      (by
        refine ⟨1, ?_, ?_⟩
        · simpa only [Pi.one_apply, Units.val_one, prod_empty] using
            HasNormUpToPower.const N (1 : 𝕜)
        · simpa only [card_empty, pow_zero] using TransfersPeriods.refl (P (TwoGridPath.last m)))
      (by
        intro Γ s Γ' S ht hs h
        obtain ⟨c, hc, hΓ⟩ := hturn ht
        obtain ⟨d, hd, hΓ'⟩ := h
        refine ⟨c * d, ?_, ?_⟩
        · rw [prod_insert hs]
          exact hc.mul hd
        · simpa only [card_insert_of_notMem hs, pow_succ'] using hΓ.trans hΓ'))

end TauCeti.ThetaLift
