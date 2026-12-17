/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Iterated derivatives within a set as linear functionals

The functions of class `C^n` on a set `s` form a submodule, `TauCeti.contDiffOnSubmodule`. On a
set with unique derivatives, the `k`-th derivative within `s` at a point of `s`, for `k ≤ n`, is a
linear functional on that submodule, `TauCeti.iteratedDerivWithinₗ`. Linear algebra then applies to
boundary data such as the values of `f'` and `f''` at the end points of an interval.

## Main definitions

* `TauCeti.contDiffOnSubmodule 𝕜 F n s`: the functions `E → F` of class `C^n` on `s`, with
  `TauCeti.mem_contDiffOnSubmodule`.
* `TauCeti.iteratedDerivWithinₗ`: `f ↦ iteratedDerivWithin k f s t` as a linear functional on
  `contDiffOnSubmodule 𝕜 F n s`, for `k ≤ n`, `t ∈ s` and `s` with unique derivatives, with
  `TauCeti.iteratedDerivWithinₗ_apply`.
-/

@[expose] public section

noncomputable section

namespace TauCeti

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The functions `E → F` of class `C^n` on the set `s`, as a submodule. -/
def contDiffOnSubmodule (n : WithTop ℕ∞) (s : Set E) : Submodule 𝕜 (E → F) where
  carrier := {f | ContDiffOn 𝕜 n f s}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := contDiffOn_const
  smul_mem' c _ h := h.const_smul c

variable {𝕜 F}

/-- Membership in `contDiffOnSubmodule` is smoothness on the set. -/
@[simp]
theorem mem_contDiffOnSubmodule {n : WithTop ℕ∞} {s : Set E} {f : E → F} :
    f ∈ contDiffOnSubmodule 𝕜 F n s ↔ ContDiffOn 𝕜 n f s :=
  Iff.rfl

/-- The `k`-th derivative within `s` at `t ∈ s`, as a linear functional on the functions of class
`C^n` on `s`, for `k ≤ n` and `s` with unique derivatives. -/
def iteratedDerivWithinₗ {n : WithTop ℕ∞} {s : Set 𝕜} (hs : UniqueDiffOn 𝕜 s) {k : ℕ}
    (hk : k ≤ n) {t : 𝕜} (ht : t ∈ s) : contDiffOnSubmodule 𝕜 F n s →ₗ[𝕜] F where
  toFun f := iteratedDerivWithin k f s t
  map_add' f g := iteratedDerivWithin_add ht hs
    ((mem_contDiffOnSubmodule.1 f.property t ht).of_le hk)
    ((mem_contDiffOnSubmodule.1 g.property t ht).of_le hk)
  map_smul' c _ := iteratedDerivWithin_const_smul_field c _

/-- The value of `iteratedDerivWithinₗ` at `f` is `iteratedDerivWithin k f s t`. -/
@[simp]
theorem iteratedDerivWithinₗ_apply {n : WithTop ℕ∞} {s : Set 𝕜} (hs : UniqueDiffOn 𝕜 s) {k : ℕ}
    (hk : k ≤ n) {t : 𝕜} (ht : t ∈ s) (f : contDiffOnSubmodule 𝕜 F n s) :
    iteratedDerivWithinₗ hs hk ht f = iteratedDerivWithin k (f : 𝕜 → F) s t :=
  rfl

end TauCeti
