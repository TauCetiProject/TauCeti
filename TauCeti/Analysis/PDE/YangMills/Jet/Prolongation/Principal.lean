/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Symbol
public import TauCeti.Algebra.Group.Pi.Triangular

/-!
# Extracting a triangular correction

Compare two jets with the same free coordinates and the same earlier leaders.
Their principal difference in a row is exactly the diagonal block applied to
the current difference. Premultiplying the full equations by the inverse
blocks therefore leaves a strictly triangular correction to the identity.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

variable {σ α β 𝕜 : Type*} {m : ℕ} [Fintype σ] [Fintype α] [Fintype β]
  {p : σ} {K : Symbol σ α β 𝕜}

/-- The independent equations with a possibly nonlinear remainder. -/
def equations [Semiring 𝕜] (K : Symbol σ α β 𝕜) (R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜)
    (x : Slot σ α β (m + 2) → 𝕜) : Row σ α β m → 𝕜 :=
  principal K x + R x

/-- Separate the leading and lower terms before comparing two jets. -/
theorem equations_eq [Semiring 𝕜] (K : Symbol σ α β 𝕜)
    (R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜) (x : Slot σ α β (m + 2) → 𝕜) :
    equations K R x = principal K x + R x := (rfl)

namespace Blocks

variable [Ring 𝕜] (D : Blocks p K) (y : Free p α β m → 𝕜) {z w : Row σ α β m → 𝕜}
include D

/-- In a temporal row only the distinguished double spatial shift survives
after subtracting jets that agree on free slots and earlier leaders. -/
theorem principal_inl (a : α) (I : Multi σ m)
    (h : ∀ j, rank p j < rank p (.inl (a, I) : Row σ α β m) → z j = w j) :
    principal K (fill p y z - fill p y w) (.inl (a, I)) =
      D.time (fun c ↦ (z - w) (.inl (c, I))) a := by
  simp only [principal_apply, label_inl, Fintype.sum_sum_type]
  rw [D.time_apply]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem (some p, some p) (Finset.mem_univ _) ?_]
    · rw [← leader_inl (β := β), Pi.sub_apply, fill_leader, fill_leader, Pi.sub_apply]
    rintro ⟨k, l⟩ _ hq
    have he := earlier_inl_inl p (β := β) a k l I c (fun h ↦ hq (Prod.ext h.1 h.2))
    rw [Pi.sub_apply, he.fill_eq y h, sub_self, mul_zero]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero ?_
  rintro ⟨k, l⟩ _
  by_cases ht : k = none ∧ l = none
  · obtain ⟨rfl, rfl⟩ := ht
    rw [D.cancel, zero_mul]
  have he := earlier_inl_inr p a b k l I ht
  rw [Pi.sub_apply, he.fill_eq y h, sub_self, mul_zero]

/-- In an evolution row the two time derivatives give the entire remaining
difference once free slots and earlier leaders agree. -/
theorem principal_inr (b : β) (I : Multi (Option σ) m)
    (h : ∀ j, rank p j < rank p (.inr (b, I) : Row σ α β m) → z j = w j) :
    principal K (fill p y z - fill p y w) (.inr (b, I)) =
      D.evolution (fun c ↦ (z - w) (.inr (c, I))) b := by
  simp only [principal_apply, label_inr, Fintype.sum_sum_type]
  rw [D.evolution_apply]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
  · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero ?_
    rintro ⟨k, l⟩ _
    have he := earlier_inr_inl p a b k l I
    rw [Pi.sub_apply, he.fill_eq y h, sub_self, mul_zero]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (none, none) (Finset.mem_univ _) ?_]
  · rw [← leader_inr (α := α), Pi.sub_apply, fill_leader, fill_leader, Pi.sub_apply]
  rintro ⟨k, l⟩ _ hq
  have he := earlier_inr_inr p (α := α) b k l I c (fun h ↦ hq (Prod.ext h.1 h.2))
  rw [Pi.sub_apply, he.fill_eq y h, sub_self, mul_zero]

variable {R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜}

/-- Earlier ranks suffice to remove all terms except the current diagonal block. -/
theorem equations_sub (hr : IsLowerOrder R) (i : Row σ α β m)
    (h : ∀ j, rank p j < rank p i → z j = w j) :
    (equations K R (fill p y z) - equations K R (fill p y w)) i =
      diagonal D.time D.evolution (z - w) i := by
  simp only [equations, Pi.sub_apply, Pi.add_apply, hr.fill_eq y h, add_sub_add_right_eq_sub]
  rw [← Pi.sub_apply, ← principal_sub, diagonal_apply]
  rcases i with ⟨a, I⟩ | ⟨b, I⟩
  · rw [mix_inl, D.principal_inl y a I h]
  rw [mix_inr, D.principal_inr y b I h]

/-- Subtract the identity after normalizing each row block. -/
def correction (R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜)
    (z : Row σ α β m → 𝕜) : Row σ α β m → 𝕜 :=
  (diagonal D.time D.evolution).symm (equations K R (fill p y z)) - z

theorem correction_apply (R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜)
    (z : Row σ α β m → 𝕜) :
    D.correction y R z =
      (diagonal D.time D.evolution).symm (equations K R (fill p y z)) - z := (rfl)

/-- Normalizing and subtracting the identity leaves only strictly earlier leaders. -/
theorem triangular (hr : IsLowerOrder R) :
    DependsOnLowerRanks (rank p) (D.correction y R) := by
  intro i z w h
  have he := mix_eq_of_eq_on_rank D.time.symm D.evolution.symm p i
    (x := equations K R (fill p y z) - equations K R (fill p y w))
    (y := diagonal D.time D.evolution (z - w)) fun j hj ↦
      D.equations_sub y hr j fun t ht ↦ h t (ht.trans_eq hj)
  rw [← diagonal_symm_apply, ← diagonal_symm_apply, map_sub, LinearEquiv.symm_apply_apply,
    Pi.sub_apply, Pi.sub_apply] at he
  simp only [correction, Pi.sub_apply]
  rw [sub_eq_sub_iff_add_eq_add] at he ⊢
  simpa only [add_comm] using he

end Blocks

end TauCeti.YangMillsJet.Prolongation
