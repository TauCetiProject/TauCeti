/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Coordinates

/-!
# Compatibility of finite equation coordinates

Restriction to a lower stage commutes with both directions of the change
of coordinates. Only compatibility of the lower-order terms needs to be
supplied. The principal sum always restricts because it appends exactly
two indices.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

variable {σ α β 𝕜 : Type*} {m n : ℕ} {p : σ}

/-- A free coordinate remains free when the stage increases. -/
@[expose] def raiseFree (h : m ≤ n) (s : Free p α β m) : Free p α β n := by
  refine ⟨raiseSlot (Nat.add_le_add_right h 2) s.val, ?_⟩
  obtain ⟨⟨a | b, I⟩, hs⟩ := s
  · rw [mem_range_leader_inl] at hs
    exact fun he ↦ hs ((mem_range_leader_inl p a (raise (Nat.add_le_add_right h 2) I)).mp he)
  rw [mem_range_leader_inr] at hs
  exact fun he ↦ hs ((mem_range_leader_inr p b (raise (Nat.add_le_add_right h 2) I)).mp he)

@[simp] theorem raiseFree_val (h : m ≤ n) (s : Free p α β m) :
    (raiseFree h s).val = raiseSlot (Nat.add_le_add_right h 2) s.val := rfl

@[simp] theorem raiseFree_refl (s : Free p α β m) : raiseFree le_rfl s = s :=
  Subtype.ext rfl

@[simp] theorem raiseFree_raiseFree {l : ℕ} (h : m ≤ n) (g : n ≤ l) (s : Free p α β m) :
    raiseFree g (raiseFree h s) = raiseFree (h.trans g) s :=
  Subtype.ext rfl

/-- Truncate field data to the order of a lower equation stage. -/
@[expose] def truncate (h : m ≤ n) (x : Slot σ α β (n + 2) → 𝕜) : Slot σ α β (m + 2) → 𝕜 :=
  x ∘ raiseSlot (Nat.add_le_add_right h 2)

@[simp] theorem truncate_refl (x : Slot σ α β (m + 2) → 𝕜) : truncate le_rfl x = x := (rfl)

@[simp] theorem truncate_truncate {l : ℕ} (h : m ≤ n) (g : n ≤ l)
    (x : Slot σ α β (l + 2) → 𝕜) :
    truncate h (truncate g x) = truncate (h.trans g) x := (rfl)

@[simp] theorem truncate_apply (h : m ≤ n) (x : Slot σ α β (n + 2) → 𝕜)
    (s : Slot σ α β (m + 2)) : truncate h x s = x (raiseSlot (Nat.add_le_add_right h 2) s) :=
  (rfl)

/-- Agreement of the lower-order parts on each retained row. -/
@[expose] def Compatible (h : m ≤ n)
    (R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜)
    (S : (Slot σ α β (n + 2) → 𝕜) → Row σ α β n → 𝕜) : Prop :=
  ∀ x i, R (truncate h x) i = S x (raiseRow h i)

variable [Fintype σ] [Fintype α] [Fintype β]
  {K : Symbol σ α β 𝕜}
  {R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜}
  {S : (Slot σ α β (n + 2) → 𝕜) → Row σ α β n → 𝕜}

/-- Differentiating slots twice commutes with restriction to a lower jet order. -/
theorem principal_truncate [Semiring 𝕜] (K : Symbol σ α β 𝕜) (h : m ≤ n)
    (x : Slot σ α β (n + 2) → 𝕜) (i : Row σ α β m) :
    principal K (truncate h x) i = principal K x (raiseRow h i) := by
  rw [principal_apply, principal_apply, label_raiseRow]
  rfl

/-- Compatible lower terms make the full equations agree at all retained rows. -/
theorem Compatible.equations_truncate [Semiring 𝕜] {h : m ≤ n} (hs : Compatible h R S)
    (K : Symbol σ α β 𝕜) (x : Slot σ α β (n + 2) → 𝕜) (i : Row σ α β m) :
    equations K R (truncate h x) i = equations K S x (raiseRow h i) := by
  simp only [equations_eq, Pi.add_apply, principal_truncate, hs x i]

namespace Blocks

variable [Ring 𝕜] [DecidableEq σ] [DecidableEq α] [DecidableEq β]
  (D : Blocks p K) (hr : IsLowerOrder R) (hs : IsLowerOrder S)
  {h : m ≤ n} (hc : Compatible h R S)
include hc

/-- Lower-stage coordinates are obtained by restricting both factors of the chart. -/
theorem coordinates_truncate (x : Slot σ α β (n + 2) → 𝕜) :
    D.coordinates hr (truncate h x) =
      ((D.coordinates hs x).1 ∘ raiseFree h, (D.coordinates hs x).2 ∘ raiseRow h) := by
  rw [coordinates_apply, coordinates_apply]
  exact Prod.ext rfl (funext (hc.equations_truncate K x))

/-- The lower-order inverse does not require any additional components
of a higher jet or any additional equations. -/
theorem truncate_coordinates_symm (y : Free p α β n → 𝕜) (v : Row σ α β n → 𝕜) :
    truncate h ((D.coordinates hs).symm (y, v)) =
      (D.coordinates hr).symm (y ∘ raiseFree h, v ∘ raiseRow h) := by
  apply (D.coordinates hr).injective
  rw [D.coordinates_truncate hr hs hc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Blocks

end TauCeti.YangMillsJet.Prolongation
