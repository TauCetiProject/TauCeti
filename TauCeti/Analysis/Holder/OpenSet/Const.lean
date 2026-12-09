/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Laplacian

/-!
# Constant functions in `C^{k,α}(Ω)`

For an open set `Ω` of a real normed space, the constant function with value `c` is an element of
`C^{k,α}(Ω)` (`TauCeti.CkHolderSpaceOn.const`). Its Laplacian vanishes
(`TauCeti.CkHolderSpaceOn.laplacianL_const`).

## Main declarations

* `TauCeti.CkHolderSpaceOn.const`: the constant function with value `c`.
* `TauCeti.CkHolderSpaceOn.norm_const`: its norm is `‖c‖` when `Ω` is nonempty.
* `TauCeti.CkHolderSpaceOn.laplacianL_const`: its Laplacian is zero.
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

/-- On a nonempty open set, the constant function with value `c` has norm `‖c‖`. -/
theorem norm_const [Nonempty Ω] (c : F) : ‖const k α Ω c‖ = ‖c‖ :=
  norm_eq_norm_of_forall_apply_eq (const_apply c)

/-- The constant function with value `c` has norm at most `‖c‖`. -/
theorem norm_const_le (c : F) : ‖const k α Ω c‖ ≤ ‖c‖ := by
  rcases isEmpty_or_nonempty Ω with h | h
  · rw [show const k α Ω c = 0 from ext fun x ↦ (h.false x).elim, norm_zero]
    exact norm_nonneg c
  · exact (norm_const c).le

/-- The extension by zero of a constant function agrees with the constant near every point of
`Ω`. -/
theorem extend_const_eventuallyEq (c : F) {x : E} (hx : x ∈ Ω) :
    (const k α Ω c).extend =ᶠ[𝓝 x] fun _ ↦ c := by
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  rw [extend_apply_of_mem _ hy, const_apply]

end const

section laplacian

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplacian of a constant function is zero. -/
@[simp]
theorem laplacianL_const (c : F) : laplacianL α Ω F (const 2 α Ω c) = 0 := by
  ext x
  rw [laplacianL_apply _ x (extend_const_eventuallyEq c x.property)]
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_const_of_ne]

end laplacian

end TauCeti.CkHolderSpaceOn
