/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Gauge.Basic
public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Regularity

/-!
# Regular gauge and scalar equation coordinates

On an admissible chart the change of coordinates works in every colour and
in the scalar sector simultaneously. It applies to any smooth lower terms
of the specified differential orders. The test counts individual scalar
substitutions, including all components in a coupled block.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

open Matrix DependsOnLowerRanks

variable {σ α τ 𝕜 X : Type*} {m : ℕ} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : WithTop ℕ∞} {s : Set X}
  [DecidableEq α] {g : X → Matrix (Unit ⊕ σ) (Unit ⊕ σ) 𝕜} {H : X → Matrix τ τ 𝕜}

/-- All coefficient entries are smooth in the inverse metric and kinetic matrix. -/
theorem contDiffOn_gaugeSymbol (hg : ∀ i j, ContDiffOn 𝕜 n (fun u ↦ g u i j) s)
    (hh : ∀ a c, ContDiffOn 𝕜 n (fun u ↦ H u a c) s) (i j : α ⊕ (α × σ) ⊕ τ)
    (k l : Option σ) : ContDiffOn 𝕜 n (fun u ↦ gaugeSymbol (g u) (H u) α i j k l) s := by
  have h (a c : Unit ⊕ σ) : ContDiffOn 𝕜 n (fun u ↦ gaugeCoeff (g u) a c k l) s := by
    simp only [gaugeCoeff_apply]
    exact ((hg _ _).mul (hg _ _)).sub ((hg _ _).mul (hg _ _))
  rcases i with a | (⟨a, i⟩ | a) <;> rcases j with c | (⟨c, j⟩ | c) <;>
    simp only [gaugeSymbol] <;> try split_ifs
  all_goals first | exact h _ _ | exact contDiffOn_const | exact (hg _ _).mul (hh _ _)

variable [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype τ] [DecidableEq τ]

/-- With the free coordinates retained, smoothness of the joint equations detects
smoothness of the full jet. In particular the scalar values need not be nonzero. -/
theorem contDiffOn_iff_gaugeEquations {p : σ}
    (hg : ∀ i j, ContDiffOn 𝕜 n (fun u ↦ g u i j) s)
    (hh : ∀ a c, ContDiffOn 𝕜 n (fun u ↦ H u a c) s)
    (ha : ∀ u ∈ s, g u (.inl ()) (.inl ()) ≠ 0)
    (hb : ∀ u ∈ s, (g u).borderedMinors p p ≠ 0)
    (hd : ∀ u ∈ s, (g u).det ≠ 0) (he : ∀ u ∈ s, (H u).det ≠ 0)
    {R : X → (Slot σ α ((α × σ) ⊕ τ) (m + 2) → 𝕜) → Row σ α ((α × σ) ⊕ τ) m → 𝕜}
    (hr : ∀ x : X → Slot σ α ((α × σ) ⊕ τ) (m + 2) → 𝕜, ContDiffOn 𝕜 n x s →
      ContDiffOn 𝕜 n (fun u ↦ R u (x u)) s)
    (hl : ∀ u ∈ s, IsLowerOrder (R u)) (x : X → Slot σ α ((α × σ) ⊕ τ) (m + 2) → 𝕜) :
    ContDiffOn 𝕜 n x s ↔
      (∀ t : Free p α ((α × σ) ⊕ τ) m, ContDiffOn 𝕜 n (fun u ↦ x u t.val) s) ∧
      ContDiffOn 𝕜 n (fun u ↦ equations (gaugeSymbol (g u) (H u) α) (R u) (x u)) s :=
  contDiffOn_iff_free_equations (K := fun u ↦ gaugeSymbol (g u) (H u) α)
    (contDiffOn_gaugeSymbol hg hh) hr
    (fun u hu ↦ ⟨gaugeBlocks α (isUnit_iff_ne_zero.mpr (ha u hu))
      (isUnit_iff_ne_zero.mpr (hb u hu)) (isUnit_iff_ne_zero.mpr (hd u hu))
      (isUnit_iff_ne_zero.mpr (he u hu))⟩) hl x

/-- Exact length of the substitution list in the inverse at field order `m + 2`. -/
theorem length_gauge_order (p : σ) (α τ : Type*) [Fintype α] [Fintype τ] (m : ℕ) :
    (order (rank p (α := α) (β := (α × σ) ⊕ τ) (m := m))).length =
      Fintype.card α * (Fintype.card σ * (m + (Fintype.card σ + 1)).choose
        (Fintype.card σ + 1) + (m + Fintype.card σ).choose (Fintype.card σ)) +
      Fintype.card τ * (m + (Fintype.card σ + 1)).choose (Fintype.card σ + 1) := by
  rw [length_order, ← Nat.card_eq_fintype_card, card_row]

end TauCeti.YangMillsJet.Prolongation
