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
ℓᵖ sum by extending coordinates by zero. The exponent is finite. The construction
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
def piLpToLp (e : ι ↪ κ) (hp : p ≠ ∞) :
    PiLp p (fun _ : ι ↦ E) →ₗᵢ[𝕜] lp (fun _ : κ ↦ E) p where
  toFun x := ∑ i, lp.single p (e i) (x i)
  map_add' x y := by simp [lp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [lp.single_smul, Finset.smul_sum]
  norm_map' x := by
    have hp₀ : 0 < p.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp₀.ne').mp
    simpa only [LinearMap.coe_mk, AddHom.coe_mk] using
      (lp.norm_sum_single_of_injOn (E := fun _ : κ ↦ E) hp₀ e.injective.injOn (fun i ↦ x i)).trans
        (PiLp.norm_rpow_eq_sum hp₀ x).symm

/-- Zero extension is the finite sum of the corresponding coordinate inclusions. -/
theorem piLpToLp_apply (e : ι ↪ κ) (hp : p ≠ ∞) (x : PiLp p (fun _ : ι ↦ E)) :
    e.piLpToLp (𝕜 := 𝕜) hp x = ∑ i, lp.single p (e i) (x i) := (rfl)

/-- At an index in the image, zero extension retains the original coordinate. -/
@[simp] theorem piLpToLp_apply_image (e : ι ↪ κ) (hp : p ≠ ∞)
    (x : PiLp p (fun _ : ι ↦ E)) (i : ι) : e.piLpToLp (𝕜 := 𝕜) hp x (e i) = x i := by
  classical
  rw [piLpToLp_apply]
  exact lp.sum_single_apply_of_injOn_of_mem (E := fun _ : κ ↦ E)
    e.injective.injOn (Finset.mem_univ i)

/-- Coordinates outside the image of the injection vanish. -/
@[simp] theorem piLpToLp_apply_of_notMem_range (e : ι ↪ κ) (hp : p ≠ ∞)
    (x : PiLp p (fun _ : ι ↦ E)) {j : κ} (hj : j ∉ Set.range e) :
    e.piLpToLp (𝕜 := 𝕜) hp x j = 0 := by
  classical
  rw [piLpToLp_apply]
  exact lp.sum_single_apply_eq_zero_of_forall_ne (E := fun _ : κ ↦ E)
    (fun i _ h ↦ hj ⟨i, h.symm⟩)

end Function.Embedding
