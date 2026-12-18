/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumericalSemigroup.ExtendedSemiModule
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Logic.Equiv.Basic
import TauCeti.Algebra.Group.Basic

/-!
# Central shifts of extended semi-modules

Multiplying the superbasic shift by the `k`-th power of a uniformizer replaces `m` by
`m + k * h` and adds `k` to each Hodge entry. On Viehmann's extended semi-modules
(*The dimension of some affine Deligne–Lusztig varieties*, §§2–4), this raises all finite
values of `φ` by `k` and leaves the leading indices unchanged.

`TauCeti.ExtendedSemiModule.centralShift` gives the resulting equivalence of stratum labels.
In particular, changing the shift used to make the Hodge entries nonnegative leaves the
chart index sets unchanged, even for noncyclic labels.
-/

public section

namespace TauCeti

variable {m h : ℕ} {μ : Fin h → ℕ} {A : Set ℤ} {a : ℤ}

/-- Increasing the shift parameter by `k * h` raises the jump by `k` wherever the
original set of admissible divisibilities is nonempty. -/
theorem semiModuleJump_add_mul_left (hh : 0 < h) (hbdd : BddBelow A)
    (hne : {n : ℕ | a + m - (n : ℤ) * h ∈ A}.Nonempty) (k : ℕ) :
    semiModuleJump (m + k * h) h A a = semiModuleJump m h A a + k := by
  rw [← semiModuleJump_add_mul hh hbdd hne k]
  simp only [semiModuleJump_def, Nat.cast_add, Nat.cast_mul, add_assoc, add_comm (m : ℤ)]

/-- A common increase of the initial values and the heights preserves and reflects
the sequence decomposition, with the very same sequences. -/
@[simp] theorem isSequenceDecomposition_add_iff {φ : ℤ → WithBot ℕ} {seq : Fin h → ℕ → ℤ} (k : ℕ) :
    IsSequenceDecomposition h (fun i => μ i + k) A (fun x => φ x + k) seq ↔
      IsSequenceDecomposition h μ A φ seq := by
  have hk : (k : WithBot ℕ) ≠ ⊥ := by simp
  constructor
  · rintro ⟨hi, hr, hs, he, hl, e, hp⟩
    simp only [add_right_comm _ (k : WithBot ℕ) 1, Nat.cast_add,
      Ne, WithBot.add_right_inj hk] at hs he hl hp
    exact ⟨hi, hr, hs, he, hl, e, hp⟩
  · rintro ⟨hi, hr, hs, he, hl, e, hp⟩
    refine ⟨hi, hr, ?_, ?_, ?_, e, ?_⟩
    all_goals simp only [add_right_comm _ (k : WithBot ℕ) 1, Nat.cast_add,
      Ne, WithBot.add_right_inj hk]
    exacts [hs, he, hl, hp]

namespace ExtendedSemiModule

variable (k : ℕ)

private def raise (E : ExtendedSemiModule m h μ) :
    ExtendedSemiModule (m + k * h) h (fun i => μ i + k) where
  A := E.A
  isNormalizedSemiModule := by
    have H := E.isNormalizedSemiModule
    refine { H with add_m_mem := ?_ }
    intro a ha
    simpa [add_assoc, nsmul_eq_mul] using Set.MapsTo.add_nsmul H.add_h_mem k (H.add_m_mem a ha)
  φ a := E.φ a + k
  φ_eq_bot_iff a := by simp
  φ_add_h a := by
    rw [add_right_comm]
    exact add_le_add_left (E.φ_add_h a) _
  φ_le_semiModuleJump a ha := by
    have H := E.isNormalizedSemiModule
    rw [semiModuleJump_add_mul_left E.h_pos H.bddBelow
      ⟨0, by simpa using H.add_m_mem a ha⟩, Nat.cast_add]
    exact add_le_add_left (E.φ_le_semiModuleJump a ha) _
  φ_eq_semiModuleJump a ha := by
    rw [semiModuleJump_add_mul_left E.h_pos E.isNormalizedSemiModule.bddBelow
      ⟨0, by simpa using E.isNormalizedSemiModule.add_m_mem a (ha Set.self_mem_Ici)⟩,
      E.φ_eq_semiModuleJump a ha, Nat.cast_add]
  exists_isSequenceDecomposition :=
    E.exists_isSequenceDecomposition.imp fun _ hs => (isSequenceDecomposition_add_iff k).2 hs

private theorem exists_lower (F : ExtendedSemiModule (m + k * h) h (fun i => μ i + k)) :
    ∃ ψ : ℤ → WithBot ℕ, F.φ = fun a => ψ a + k := by
  suffices ∀ a, ∃ y : WithBot ℕ, F.φ a = y + k by
    choose ψ hψ using this
    exact ⟨ψ, funext hψ⟩
  intro a
  by_cases ha : a ∈ F.A
  · obtain ⟨seq, hs⟩ := F.exists_isSequenceDecomposition
    obtain ⟨e, he⟩ := hs.exists_perm
    rw [← hs.range_eq] at ha
    obtain ⟨⟨l, j⟩, rfl⟩ := ha
    refine ⟨↑(μ (e l) + j), ?_⟩
    induction j with
    | zero => simp [he]
    | succ j ih =>
      rw [hs.φ_succ, ih, add_right_comm, ← Nat.add_assoc, Nat.cast_succ]
  · exact ⟨⊥, by simp [ha]⟩

private theorem add_m_mem_of_shift (F : ExtendedSemiModule (m + k * h) h (fun i => μ i + k))
    {ψ : ℤ → WithBot ℕ} (hψ : F.φ = fun a => ψ a + k) (ha : a ∈ F.A) :
    a + m ∈ F.A := by
  have H := F.isNormalizedSemiModule
  have hb := F.φ_le_semiModuleJump a ha
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (by
    have := F.φ_ne_bot_iff.mpr ha
    simpa [hψ] using this : ψ a ≠ ⊥)
  simp only [hψ] at hb
  rw [← hn] at hb
  have hnk : n + k ≤ semiModuleJump (m + k * h) h F.A a := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add]
    exact hb
  have hm := (add_sub_mul_mem_iff_le_semiModuleJump F.h_pos H.bddBelow H.add_h_mem
    (H.add_m_mem a ha) k).2 ((Nat.le_add_left k n).trans hnk)
  simpa [← add_assoc] using hm

private theorem surjective_raise : Function.Surjective (raise (m := m) (μ := μ) k) := by
  intro F
  obtain ⟨ψ, hψ⟩ := exists_lower k F
  have H := F.isNormalizedSemiModule
  have hm := fun a (ha : a ∈ F.A) => add_m_mem_of_shift k F hψ ha
  have hj (a) (ha : a ∈ F.A) :=
    semiModuleJump_add_mul_left (m := m) (a := a) F.h_pos H.bddBelow
      ⟨0, by simpa using hm a ha⟩ k
  have hk : (k : WithBot ℕ) ≠ ⊥ := by simp
  refine ⟨{ A := F.A
            isNormalizedSemiModule := { H with add_m_mem := hm }
            φ := ψ
            φ_eq_bot_iff := ?_
            φ_add_h := ?_
            φ_le_semiModuleJump := ?_
            φ_eq_semiModuleJump := ?_
            exists_isSequenceDecomposition := ?_ }, ext hψ.symm⟩
  · intro a
    simpa [hψ] using F.φ_eq_bot_iff a
  · intro a
    simpa only [hψ, add_right_comm _ (k : WithBot ℕ) 1,
      WithBot.add_le_add_iff_right hk] using F.φ_add_h a
  · intro a ha
    simpa only [hψ, hj a ha, Nat.cast_add, WithBot.add_le_add_iff_right hk] using
      F.φ_le_semiModuleJump a ha
  · intro a ha
    simpa only [hψ, hj a (ha Set.self_mem_Ici), Nat.cast_add, WithBot.add_right_inj hk] using
      F.φ_eq_semiModuleJump a ha
  · obtain ⟨seq, hs⟩ := F.exists_isSequenceDecomposition
    rw [hψ] at hs
    exact ⟨seq, (isSequenceDecomposition_add_iff k).1 hs⟩

/-- Central shift by `k` gives a bijection on extended semi-modules. -/
noncomputable def centralShift :
    ExtendedSemiModule m h μ ≃ ExtendedSemiModule (m + k * h) h (fun i => μ i + k) :=
  Equiv.ofBijective (raise k) ⟨by
    intro E F he
    apply ext
    funext a
    exact (WithBot.add_right_inj (z := (k : WithBot ℕ)) (by simp)).1
      (congrArg (fun G => G.φ a) he), surjective_raise k⟩

variable (E : ExtendedSemiModule m h μ)

@[simp] theorem centralShift_A : (centralShift k E).A = E.A := (rfl)

@[simp] theorem centralShift_φ (a : ℤ) : (centralShift k E).φ a = E.φ a + k := (rfl)

@[simp] theorem centralShift_symm_A (F : ExtendedSemiModule (m + k * h) h (fun i => μ i + k)) :
    ((centralShift k).symm F).A = F.A := by
  rw [← centralShift_A k ((centralShift k).symm F), Equiv.apply_symm_apply]

@[simp] theorem centralShift_symm_φ_add
    (F : ExtendedSemiModule (m + k * h) h (fun i => μ i + k)) (a : ℤ) :
    ((centralShift k).symm F).φ a + k = F.φ a := by
  rw [← centralShift_φ, Equiv.apply_symm_apply]

/-- A central shift preserves the full set of chart coordinates. -/
@[simp] theorem chartIndices_centralShift : (centralShift k E).chartIndices = E.chartIndices := by
  ext p
  have hk : (k : WithBot ℕ) ≠ ⊥ := by simp
  simp only [mem_chartIndices, centralShift_A, centralShift_φ, WithBot.add_lt_add_iff_right hk]

/-- Cyclicity is independent of the central shift. -/
@[simp] theorem isCyclic_centralShift_iff : (centralShift k E).IsCyclic ↔ E.IsCyclic := by
  have H := E.isNormalizedSemiModule
  have hk : (k : WithBot ℕ) ≠ ⊥ := by simp
  simp only [isCyclic_iff, centralShift_A, centralShift_φ]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [semiModuleJump_add_mul_left E.h_pos H.bddBelow ⟨0, by simpa using H.add_m_mem a ha⟩,
    Nat.cast_add, WithBot.add_right_inj hk]

variable (F : ExtendedSemiModule (m + k * h) h (fun i => μ i + k))

@[simp] theorem chartIndices_centralShift_symm :
    ((centralShift k).symm F).chartIndices = F.chartIndices := by
  rw [← chartIndices_centralShift k ((centralShift k).symm F), Equiv.apply_symm_apply]

@[simp] theorem isCyclic_centralShift_symm_iff :
    ((centralShift k).symm F).IsCyclic ↔ F.IsCyclic := by
  rw [← isCyclic_centralShift_iff k ((centralShift k).symm F), Equiv.apply_symm_apply]

end ExtendedSemiModule

end TauCeti
