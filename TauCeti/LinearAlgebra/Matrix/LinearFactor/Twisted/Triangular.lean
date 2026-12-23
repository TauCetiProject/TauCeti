/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Triangular
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Twisted.Step
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Triangular discrete Schlesinger steps

The total forward and backward steps preserve block triangularity. For an injective ranking,
admissibility uses the cut in the original tuple at `i` for the forward step and at `i + 1` for
the backward step. The suffix forms the left part of the twisted window and its diagonal entries
are scaled by `q⁻¹`. Diagonal separation within each part and across the split after scaling
suffices for admissibility.
-/

public section

open Matrix TauCeti

namespace Units

variable {n : Type*} [Fintype n] [DecidableEq n]

section Twist

variable {R : Type*} [CommRing R]

/-- A twist by an invertible block triangular matrix preserves block triangularity. -/
theorem blockTriangular_twistMatrix {α : Type*} [LinearOrder α] {r : n → α} {q : Rˣ}
    {L : (Matrix n n R)ˣ} {X : Matrix n n R} (hL : (L : Matrix n n R).BlockTriangular r)
    (hX : X.BlockTriangular r) : (twistMatrix q L X).BlockTriangular r := by
  have hconj := (RingHom.id R).blockTriangular_map_conj (d := L)
    (mem_blockTriangularGroup_iff.mpr hL) hX
  simpa only [twistMatrix_def, RingHom.coe_id, Matrix.map_id] using hconj.smul (q : R)

/-- When `L` and `X` are block triangular for the same injective ranking, the twist of `X`
by `L` scales its diagonal by `q`. -/
theorem twistMatrix_diag_of_blockTriangular {α : Type*} [LinearOrder α] {r : n → α}
    (hr : Function.Injective r) {q : Rˣ} {L : (Matrix n n R)ˣ} {X : Matrix n n R}
    (hL : (L : Matrix n n R).BlockTriangular r)
    (hX : X.BlockTriangular r) (i : n) : twistMatrix q L X i i = (q : R) * X i i := by
  have hLinv := mem_blockTriangularGroup_iff.mp
    ((blockTriangularGroup R r).inv_mem (mem_blockTriangularGroup_iff.mpr hL))
  have h1 := congrFun (BlockTriangular.diag_mul hr (hL.mul hX) hLinv) i
  have h2 := congrFun (BlockTriangular.diag_mul hr hL hX) i
  have hinv : (L : Matrix n n R) i i * (↑L⁻¹ : Matrix n n R) i i = 1 := by
    simpa only [Pi.mul_apply, diag_apply, Pi.one_apply, Matrix.coe_units_inv, mul_comm] using
      congrFun (hL.diag_inv_mul_diag hr ((Matrix.isUnit_iff_isUnit_det _).mp L.isUnit)) i
  simp only [Pi.mul_apply, diag_apply] at h1 h2
  rw [twistMatrix_def, Matrix.smul_apply, smul_eq_mul, h1, h2, mul_right_comm, hinv, one_mul]

variable {d : ℕ} [NeZero d]

/-- Every entry of a twisted sequence preserves the common block triangular form. -/
theorem blockTriangular_twistedSeq {α : Type*} [LinearOrder α] {r : n → α}
    {q : Rˣ} {L : (Matrix n n R)ˣ} {X : Fin d → Matrix n n R}
    (hL : (L : Matrix n n R).BlockTriangular r) (hX : ∀ j, (X j).BlockTriangular r) (a : ℤ) :
    (twistedSeq q L X a).BlockTriangular r := by
  obtain ⟨⟨b, i⟩, rfl⟩ := (Int.divModEquiv d).symm.surjective a
  rw [Int.divModEquiv_symm_apply, add_comm, twistedSeq_add_mul, twistedSeq_coe_fin]
  exact blockTriangular_twistMatrix (mem_blockTriangularGroup_iff.mp
    ((blockTriangularGroup R r).zpow_mem (mem_blockTriangularGroup_iff.mpr hL) b)) (hX i)

/-- Any finite window of a block triangular twisted sequence is block triangular. -/
theorem blockTriangular_twistedWindow {α : Type*} [LinearOrder α] {r : n → α}
    {q : Rˣ} {L : (Matrix n n R)ˣ} {X : Fin d → Matrix n n R} {a : ℤ} {m : ℕ}
    (hL : (L : Matrix n n R).BlockTriangular r) (hX : ∀ j, (X j).BlockTriangular r) (k : Fin m) :
    (twistedWindow q L X a m k).BlockTriangular r := by
  rw [twistedWindow_apply]
  exact blockTriangular_twistedSeq hL hX _

/-- A common block triangular form is visible in any one full window. -/
theorem blockTriangular_twistedWindow_iff {α : Type*} [LinearOrder α] {r : n → α}
    (q : Rˣ) {L : (Matrix n n R)ˣ} (X : Fin d → Matrix n n R) (a : ℤ)
    (hL : (L : Matrix n n R).BlockTriangular r) :
    (∀ k, (twistedWindow q L X a d k).BlockTriangular r) ↔ ∀ j, (X j).BlockTriangular r := by
  refine ⟨fun h j ↦ ?_, fun h ↦ blockTriangular_twistedWindow hL h⟩
  have ht := blockTriangular_twistedWindow (q := q) (a := -a) hL h j
  rwa [twistedWindow_twistedWindow, add_neg_cancel, twistedWindow_zero] at ht

private theorem pairwise_diag_disjoint_twistedWindow {α : Type*} [LinearOrder α]
    {r : n → α} (hr : Function.Injective r) {q : Rˣ} {L : (Matrix n n R)ˣ} {t : ℕ} (ht : t ≤ d)
    {C : Fin d → Matrix n n R} (hL : (L : Matrix n n R).BlockTriangular r)
    (hC : ∀ j, (C j).BlockTriangular r)
    (hdisj : ∀ ⦃a b : Fin d⦄, a ≠ b → (t ≤ (a : ℕ) ↔ t ≤ (b : ℕ)) →
      ∀ i₁ i₂, C a i₁ i₁ ≠ C b i₂ i₂)
    (hcross : ∀ a b : Fin d, t ≤ (a : ℕ) → (b : ℕ) < t →
      ∀ i₁ i₂, ((q⁻¹ : Rˣ) : R) * C a i₁ i₁ ≠ C b i₂ i₂) :
    _root_.Pairwise fun k₁ k₂ ↦ ∀ i₁ i₂,
      twistedWindow q L C ((t : ℤ) - d) d k₁ i₁ i₁ ≠
        twistedWindow q L C ((t : ℤ) - d) d k₂ i₂ i₂ := by
  have hdiag (k : Fin d) (a : n) : twistedWindow q L C ((t : ℤ) - d) d k a a =
      if hlt : (k : ℕ) < d - t then ((q⁻¹ : Rˣ) : R) * C ⟨t + k, by have := k.isLt; omega⟩ a a
      else C ⟨(k : ℕ) - (d - t), by have := k.isLt; omega⟩ a a := by
    rw [twistedWindow_of_le q L ht]; split_ifs with hlt
    · exact twistMatrix_diag_of_blockTriangular hr
        (mem_blockTriangularGroup_iff.mp
          ((blockTriangularGroup R r).inv_mem (mem_blockTriangularGroup_iff.mpr hL))) (hC _) a
    · rfl
  intro k₁ k₂ hne i₁ i₂; rw [hdiag k₁ i₁, hdiag k₂ i₂]
  split_ifs with h1' h2'
  · have hne' : (⟨t + k₁, by omega⟩ : Fin d) ≠ ⟨t + k₂, by omega⟩ :=
      fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    exact fun he ↦ hdisj hne' (by dsimp; omega) i₁ i₂ (q⁻¹.isUnit.mul_left_cancel he)
  · exact hcross _ _ (Nat.le_add_right _ _)
      (show (k₂ : ℕ) - (d - t) < t by have := k₂.isLt; omega) i₁ i₂
  · exact (hcross _ _ (Nat.le_add_right _ _)
      (show (k₁ : ℕ) - (d - t) < t by have := k₁.isLt; omega) i₂ i₁).symm
  · exact hdisj (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      (by dsimp; omega) i₁ i₂

end Twist

variable {K : Type*} [Field K] {d : ℕ} [NeZero d]

/-- If the conjugating matrix and all factors are block triangular for a common injective
ranking, the forward step is admissible when distinct factors on the same side of the cut
`i` have disjoint diagonals and the diagonals at or after the cut, scaled by `q⁻¹`,
are disjoint from those before it. -/
theorem canSchlesingerStep_of_blockTriangular {α : Type*} [LinearOrder α] {r : n → α}
    (hr : Function.Injective r) {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (hL : (L : Matrix n n K).BlockTriangular r)
    (hC : ∀ j, (C j).BlockTriangular r)
    (hdisj : ∀ ⦃a b : Fin d⦄, a ≠ b → ((i : ℕ) ≤ (a : ℕ) ↔ (i : ℕ) ≤ (b : ℕ)) →
      ∀ i₁ i₂, C a i₁ i₁ ≠ C b i₂ i₂)
    (hcross : ∀ a b : Fin d, (i : ℕ) ≤ a → (b : ℕ) < i →
      ∀ i₁ i₂, ((q⁻¹ : Kˣ) : K) * C a i₁ i₁ ≠ C b i₂ i₂) : CanSchlesingerStep q L i C := by
  rw [canSchlesingerStep_iff]
  exact List.canWordFactorSwap_of_blockTriangular hr _ (blockTriangular_twistedWindow hL hC)
    (pairwise_diag_disjoint_twistedWindow hr i.isLt.le hL hC hdisj hcross)

/-- The forward step preserves block triangularity without any separation hypothesis. -/
theorem blockTriangular_schlesingerStep {α : Type*} [LinearOrder α] {r : n → α}
    {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d} {X : Fin d → Matrix n n K}
    (hL : (L : Matrix n n K).BlockTriangular r) (hX : ∀ j, (X j).BlockTriangular r) (j : Fin d) :
    (schlesingerStep q L i X j).BlockTriangular r := by
  refine (blockTriangular_twistedWindow_iff q _ ((i : ℤ) + 1 - d) hL).mp ?_ j
  rw [twistedWindow_schlesingerStep]
  exact List.blockTriangular_wordFactorSwap _ (blockTriangular_twistedWindow hL hX)

/-- If the conjugating matrix and all factors are block triangular for a common injective
ranking, the backward step is admissible when distinct factors on the same side of the cut
`i + 1` have disjoint diagonals and the diagonals at or after the cut, scaled by `q⁻¹`,
are disjoint from those before it. -/
theorem canSchlesingerStepInv_of_blockTriangular {α : Type*} [LinearOrder α] {r : n → α}
    (hr : Function.Injective r) {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d}
    {C : Fin d → Matrix n n K} (hL : (L : Matrix n n K).BlockTriangular r)
    (hC : ∀ j, (C j).BlockTriangular r)
    (hdisj : ∀ ⦃a b : Fin d⦄, a ≠ b → ((i : ℕ) + 1 ≤ (a : ℕ) ↔ (i : ℕ) + 1 ≤ (b : ℕ)) →
      ∀ i₁ i₂, C a i₁ i₁ ≠ C b i₂ i₂)
    (hcross : ∀ a b : Fin d, (i : ℕ) + 1 ≤ a → (b : ℕ) < (i : ℕ) + 1 →
      ∀ i₁ i₂, ((q⁻¹ : Kˣ) : K) * C a i₁ i₁ ≠ C b i₂ i₂) : CanSchlesingerStepInv q L i C := by
  rw [canSchlesingerStepInv_iff,
    show (i : ℤ) + 1 - d = (((i : ℕ) + 1 : ℕ) : ℤ) - d by push_cast; rfl]
  exact List.canWordFactorSwap_of_blockTriangular hr _ (blockTriangular_twistedWindow hL hC)
    (pairwise_diag_disjoint_twistedWindow hr i.isLt hL hC hdisj hcross)

/-- The backward step preserves block triangularity without any separation hypothesis. -/
theorem blockTriangular_schlesingerStepInv {α : Type*} [LinearOrder α] {r : n → α}
    {q : Kˣ} {L : (Matrix n n K)ˣ} {i : Fin d} {X : Fin d → Matrix n n K}
    (hL : (L : Matrix n n K).BlockTriangular r) (hX : ∀ j, (X j).BlockTriangular r) (j : Fin d) :
    (schlesingerStepInv q L i X j).BlockTriangular r := by
  refine (blockTriangular_twistedWindow_iff q _ ((i : ℤ) - d) hL).mp ?_ j
  rw [twistedWindow_schlesingerStepInv]
  exact List.blockTriangular_wordFactorSwap _ (blockTriangular_twistedWindow hL hX)

end Units
