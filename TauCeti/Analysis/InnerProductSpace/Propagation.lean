/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Propagation of operators on square-summable families

The propagation of an operator is the supremum of the distances across which it has a
nonzero matrix block. The support criterion below passes from one-coordinate inputs to
arbitrary vectors by summing their coordinate expansions. It gives subadditivity under
composition without any local finiteness hypothesis on the index space.

For Hilbert spaces the adjoint interchanges the two indices of each block and preserves
propagation. Thus finite propagation defines a star-subalgebra.

## References

* J. Špakula and R. Willett, *On rigidity of Roe algebras*, Definitions 1.3 and 2.1.
-/

@[expose] public section

open scoped ENNReal

namespace lp

variable {X 𝕜 H : Type*} [PseudoEMetricSpace X]

local notation "Sq" => lp (fun _ : X => H) 2

section Normed

variable [NormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

open Classical in
/-- The supremum of distances from input to output over nonzero matrix blocks. -/
noncomputable def propagation (T : Sq →L[𝕜] Sq) : ℝ≥0∞ :=
  ⨆ x : X, ⨆ y : X, ⨆ _ : ∃ v : H, T (lp.single 2 x v) y ≠ 0, edist x y

variable {r : ℝ≥0∞}

open Classical in
/-- A propagation bound amounts to vanishing of the blocks beyond the bound. -/
theorem propagation_le_iff {T : Sq →L[𝕜] Sq} : propagation T ≤ r ↔
    ∀ (x y : X) (v : H), r < edist x y → T (lp.single 2 x v) y = 0 := by
  simp only [propagation, iSup_le_iff]
  constructor
  · intro h x y v hxy
    by_contra hv
    exact hxy.not_ge (h x y ⟨v, hv⟩)
  · rintro h x y ⟨v, hv⟩
    exact le_of_not_gt fun hxy => hv (h x y v hxy)

/-- A propagation bound is equivalent to the support condition that the output at each
point depends only on input coordinates in the corresponding closed ball. -/
theorem propagation_le_iff_forall_eq_zero {T : Sq →L[𝕜] Sq} : propagation T ≤ r ↔
    ∀ (f : Sq) (y : X), (∀ x, edist x y ≤ r → f x = 0) → T f y = 0 := by
  classical
  constructor
  · intro h f y hf
    have hs := (lp.hasSum_single (by norm_num) f).mapL
      ((lp.evalCLM 𝕜 (fun _ : X => H) 2 y).comp T)
    refine hs.unique ?_
    convert! (hasSum_zero : HasSum (fun _ : X => (0 : H)) 0) using 1
    funext x
    change T (lp.single 2 x (f x)) y = 0
    rcases le_or_gt (edist x y) r with hx | hx
    · rw [hf x hx, lp.single_zero, map_zero]
      rfl
    · exact propagation_le_iff.mp h x y _ hx
  · intro h
    refine propagation_le_iff.mpr fun x y v hxy => h _ _ ?_
    intro z hz
    exact lp.single_apply_ne _ _ _ fun he => hxy.not_ge (he ▸ hz)

/-- The propagation of a sum is bounded by the larger of the two propagations. -/
theorem propagation_add_le (T S : Sq →L[𝕜] Sq) :
    propagation (T + S) ≤ max (propagation T) (propagation S) := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  obtain ⟨ht, hs⟩ := max_lt_iff.mp h
  simp [propagation_le_iff.mp (le_refl (propagation T)) x y v ht,
    propagation_le_iff.mp (le_refl (propagation S)) x y v hs]

/-- Scalar multiplication does not enlarge propagation. -/
theorem propagation_smul_le (c : 𝕜) (T : Sq →L[𝕜] Sq) :
    propagation (c • T) ≤ propagation T := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  simp [propagation_le_iff.mp (le_refl (propagation T)) x y v h]

/-- The propagation of a product is at most the sum of the two propagations. -/
theorem propagation_mul_le (T S : Sq →L[𝕜] Sq) :
    propagation (T * S) ≤ propagation T + propagation S := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  refine propagation_le_iff_forall_eq_zero.mp (le_refl (propagation T)) _ y fun z hz => ?_
  apply propagation_le_iff.mp (le_refl (propagation S))
  exact lt_of_not_ge fun hx => h.not_ge ((edist_triangle x z y).trans
    ((add_le_add hx hz).trans_eq (add_comm _ _)))

@[simp]
theorem propagation_zero : propagation (0 : Sq →L[𝕜] Sq) = 0 := by
  exact le_bot_iff.mp (propagation_le_iff.mpr fun _ _ _ _ => rfl)

@[simp]
theorem propagation_one : propagation (1 : Sq →L[𝕜] Sq) = 0 := by
  classical
  refine le_bot_iff.mp (propagation_le_iff.mpr fun x y v h => ?_)
  exact lp.single_apply_ne _ _ _ fun he => by simp [he] at h

end Normed

section Hilbert

variable [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Adjoint blocks vanish wherever the transposed blocks vanish. -/
theorem propagation_adjoint_le (T : Sq →L[𝕜] Sq) :
    propagation (ContinuousLinearMap.adjoint T) ≤ propagation T := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  apply ext_inner_left 𝕜
  intro w
  rw [← lp.inner_single_left (𝕜 := 𝕜) (G := fun _ : X => H) y w,
    ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right (𝕜 := 𝕜),
    propagation_le_iff.mp (le_refl (propagation T)) y x w (by rwa [edist_comm]),
    inner_zero_right, inner_zero_left]

/-- Taking the Hilbert space adjoint preserves propagation. -/
@[simp]
theorem propagation_adjoint (T : Sq →L[𝕜] Sq) :
    propagation (ContinuousLinearMap.adjoint T) = propagation T := by
  refine le_antisymm (propagation_adjoint_le T) ?_
  simpa using propagation_adjoint_le (ContinuousLinearMap.adjoint T)

variable (X 𝕜 H) in
/-- The star-subalgebra of operators of finite propagation on a Hilbert sum. -/
def finitePropagationStarSubalgebra : StarSubalgebra 𝕜 (Sq →L[𝕜] Sq) where
  carrier := {T | propagation T < ⊤}
  add_mem' {T S} hT hS := (propagation_add_le T S).trans_lt (max_lt hT hS)
  mul_mem' {T S} hT hS := (propagation_mul_le T S).trans_lt (ENNReal.add_lt_top.mpr ⟨hT, hS⟩)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (propagation_smul_le c _).trans_lt (by simp)
  star_mem' {T} hT := by
    change propagation (ContinuousLinearMap.adjoint T) < ⊤
    rwa [propagation_adjoint]

@[simp]
theorem mem_finitePropagationStarSubalgebra (T : Sq →L[𝕜] Sq) :
    T ∈ finitePropagationStarSubalgebra X 𝕜 H ↔ propagation T < ⊤ :=
  Iff.rfl

end Hilbert

end lp
