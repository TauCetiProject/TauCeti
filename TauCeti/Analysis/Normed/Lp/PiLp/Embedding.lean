/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Embedding a finite sequence space into an arbitrary sequence space

An injection of index types embeds a finite ℓᵖ sum isometrically into an arbitrary
ℓᵖ sum by extending coordinates by zero, including at exponent infinity. The construction
uses finite sums of Mathlib's single-coordinate inclusions and requires no completeness.
-/

public noncomputable section

open scoped ENNReal

namespace Function.Embedding

variable {ι κ 𝕜 E : Type*} [Fintype ι] [DecidableEq κ] [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Extend a finite ℓᵖ vector by zero along an injection, as a linear isometry into
an ℓᵖ space whose index type may be infinite. -/
def piLpToLpExtendByZero (e : ι ↪ κ) :
    PiLp p (fun _ : ι ↦ E) →ₗᵢ[𝕜] lp (fun _ : κ ↦ E) p where
  toFun x := ∑ i, lp.single p (e i) (x i)
  map_add' x y := by simp [lp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [lp.single_smul, Finset.smul_sum]
  norm_map' x := by
    classical
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hp : p = ∞
    · subst p
      have himage (i : ι) : (∑ j, lp.single ∞ (e j) (x j) : lp (fun _ : κ ↦ E) ∞) (e i) = x i :=
        lp.sum_single_apply_of_injOn_of_mem (E := fun _ : κ ↦ E)
          e.injective.injOn (Finset.mem_univ i)
      apply le_antisymm
      · refine lp.norm_le_of_forall_le (norm_nonneg x) fun j ↦ ?_
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [himage]
          exact PiLp.norm_apply_le x i
        · rw [lp.sum_single_apply_eq_zero_of_forall_ne (fun i _ h ↦ hj ⟨i, h.symm⟩)]
          simpa only [norm_zero] using norm_nonneg x
      · rw [PiLp.norm_eq_ciSup]
        exact Real.iSup_le (fun i ↦ (congrArg norm (himage i)).symm.trans_le
          (lp.norm_apply_le_norm ENNReal.top_ne_zero _ (e i))) (norm_nonneg _)
    have hp₀ : 0 < p.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp₀.ne').mp
    simpa only [LinearMap.coe_mk, AddHom.coe_mk] using
      (lp.norm_sum_single_of_injOn (E := fun _ : κ ↦ E) hp₀ e.injective.injOn (fun i ↦ x i)).trans
        (PiLp.norm_rpow_eq_sum hp₀ x).symm

/-- Zero extension is the finite sum of the corresponding coordinate inclusions. -/
theorem piLpToLpExtendByZero_apply (e : ι ↪ κ) (x : PiLp p (fun _ : ι ↦ E)) :
    e.piLpToLpExtendByZero (𝕜 := 𝕜) x = ∑ i, lp.single p (e i) (x i) := (rfl)

/-- At an index in the image, zero extension retains the original coordinate. -/
@[simp] theorem piLpToLpExtendByZero_apply_apply (e : ι ↪ κ)
    (x : PiLp p (fun _ : ι ↦ E)) (i : ι) : e.piLpToLpExtendByZero (𝕜 := 𝕜) x (e i) = x i := by
  classical
  rw [piLpToLpExtendByZero_apply]
  exact lp.sum_single_apply_of_injOn_of_mem (E := fun _ : κ ↦ E)
    e.injective.injOn (Finset.mem_univ i)

/-- Coordinates outside the image of the injection vanish. -/
@[simp] theorem piLpToLpExtendByZero_apply_eq_zero (e : ι ↪ κ)
    (x : PiLp p (fun _ : ι ↦ E)) {j : κ} (hj : j ∉ Set.range e) :
    e.piLpToLpExtendByZero (𝕜 := 𝕜) x j = 0 := by
  classical
  rw [piLpToLpExtendByZero_apply]
  exact lp.sum_single_apply_eq_zero_of_forall_ne (E := fun _ : κ ↦ E)
    (fun i _ h ↦ hj ⟨i, h.symm⟩)

end Function.Embedding
