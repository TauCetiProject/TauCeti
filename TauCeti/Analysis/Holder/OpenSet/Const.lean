/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Constant functions in `C^{k,α}(Ω)`

For an open set `Ω` of a real normed space, the constant function with value `c` is an element of
`C^{k,α}(Ω)` (`TauCeti.CkHolderSpaceOn.const`). This assignment is continuous and linear
in `c` (`TauCeti.CkHolderSpaceOn.constL`).

## Main declarations

* `TauCeti.CkHolderSpaceOn.const`: the constant function with value `c`.
* `TauCeti.CkHolderSpaceOn.norm_const`: its norm is `‖c‖` when `Ω` is nonempty.
* `TauCeti.CkHolderSpaceOn.constL`: constants as a continuous linear map.
* `TauCeti.CkHolderSpaceOn.fderiv_extend_const`: the derivative of a constant function vanishes.
-/

public noncomputable section

open TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

section const

variable {k : ℕ} {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (k α Ω) in
/-- The constant function with value `c`, as an element of `C^{k,α}(Ω)`. -/
def const (c : F) : CkHolderSpaceOn k α Ω F :=
  ofContDiffOn (fun _ ↦ c) contDiffOn_const
    (fun i _ ↦ ⟨‖c‖, fun x ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · rw [_root_.norm_iteratedFDeriv_zero]
      · rw [iteratedFDeriv_const_of_ne hi, Pi.zero_apply, norm_zero]
        exact norm_nonneg c⟩)
    (by
      have h : (fun x : Ω ↦ _root_.iteratedFDeriv ℝ k (fun _ : E ↦ c) x) =
          fun _ ↦ _root_.iteratedFDeriv ℝ k (fun _ : E ↦ c) 0 := by
        funext x
        rcases eq_or_ne k 0 with rfl | hk
        · ext
          simp
        · simp [iteratedFDeriv_const_of_ne hk]
      rw [h]
      exact memHolder_const')

/-- The constant function with value `c` takes the value `c` on `Ω`. -/
@[simp]
theorem const_apply (c : F) (x : Ω) : const k α Ω c x = c :=
  ofContDiffOn_apply _ _ _ _ x

/-- The constant function with value zero is zero. -/
@[simp]
theorem const_zero : const k α Ω (0 : F) = 0 := by
  ext x
  simp

/-- Constant functions preserve addition of their values. -/
@[simp]
theorem const_add (c d : F) : const k α Ω (c + d) = const k α Ω c + const k α Ω d := by
  ext x
  simp

/-- Constant functions preserve real scalar multiplication of their values. -/
@[simp]
theorem const_smul (r : ℝ) (c : F) : const k α Ω (r • c) = r • const k α Ω c := by
  ext x
  simp

/-- On a nonempty open set, the constant function with value `c` has norm `‖c‖`. -/
@[simp]
theorem norm_const [Nonempty Ω] (c : F) : ‖const k α Ω c‖ = ‖c‖ :=
  norm_eq_norm_of_forall_apply_eq (const_apply c)

/-- The constant function with value `c` has norm at most `‖c‖`. -/
theorem norm_const_le (c : F) : ‖const k α Ω c‖ ≤ ‖c‖ := by
  rcases isEmpty_or_nonempty Ω with h | h
  · rw [show const k α Ω c = 0 from ext fun x ↦ (h.false x).elim, norm_zero]
    exact norm_nonneg c
  · exact (norm_const c).le

variable (k α Ω) in
/-- The continuous linear map assigning to each value its constant function in `C^{k,α}(Ω)`. -/
def constL : F →L[ℝ] CkHolderSpaceOn k α Ω F :=
  LinearMap.mkContinuous
    { toFun := const k α Ω
      map_add' := const_add
      map_smul' := const_smul } 1 fun c ↦ by simpa using norm_const_le (k := k) (α := α) (Ω := Ω) c

/-- Evaluating the constant-function map gives the constant with the specified value. -/
@[simp]
theorem constL_apply (c : F) : constL k α Ω c = const k α Ω c := (rfl)

/-- The extension by zero of a constant function agrees with the constant near every point of
`Ω`. -/
theorem extend_const_eventuallyEq (c : F) {x : E} (hx : x ∈ Ω) :
    (const k α Ω c).extend =ᶠ[𝓝 x] fun _ ↦ c := by
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  rw [extend_apply_of_mem _ hy, const_apply]

/-- The extension by zero of a constant function has derivative zero at every point of `Ω`. -/
@[simp]
theorem fderiv_extend_const (c : F) {x : E} (hx : x ∈ Ω) :
    fderiv ℝ (const k α Ω c).extend x = 0 := by
  rw [(extend_const_eventuallyEq c hx).fderiv_eq]
  exact fderiv_const_apply c

end const

end TauCeti.CkHolderSpaceOn
