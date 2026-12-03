/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Checks for the smooth-function module of sections

The smooth sections of a real vector bundle form a module over the smooth real functions, acting
pointwise by `(f • s)(x) = f(x) • s(x)` (`ContMDiffSection.instModuleContMDiffMap`), and the
constant functions act through the real scalar action. These checks compute the action on the
trivial real line `ℝ × ℝ → ℝ` and on bundles of rank zero.

* **The action is pointwise.** For `f(x) = 2 + x` and `s(x) = x`, `(f • s)(3) = 5 · 3 = 15`.
  Multiplying by the constant `2`, the value of `f` at `0`, would give `6` instead.
* **Constant functions act as scalars.** Multiplication by the constant function `2` is the real
  scalar multiplication `(2 : ℝ) • s`, with value `6` at `3`. The restriction to the open
  interval `(2, 4)` (`ContMDiffSection.restrict`) keeps this value at `3`.
* **Rank zero.** If the model fibre has dimension zero, every section and every product of a
  function with a section is zero at every point.
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SectionModuleExample

/-- The section `s(x) = x` of the trivial real line over `ℝ`. -/
def coordSection : Cₛ^∞⟮𝓘(ℝ); ℝ, Bundle.Trivial ℝ ℝ⟯ :=
  ContMDiffSection.trivialEquiv.symm ContMDiffMap.id

@[simp]
theorem coordSection_apply (x : ℝ) : coordSection x = x := by
  simp [coordSection]

/-- The smooth function `f(x) = 2 + x` on `ℝ`. -/
def twoAddCoord : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ :=
  ContMDiffMap.const 2 + ContMDiffMap.id

@[simp]
theorem twoAddCoord_apply (x : ℝ) : twoAddCoord x = 2 + x := by
  simp [twoAddCoord]

/-- The open interval `(2, 4)` of `ℝ`. -/
def twoFour : Opens ℝ :=
  ⟨Set.Ioo 2 4, isOpen_Ioo⟩

theorem three_mem_twoFour : (3 : ℝ) ∈ twoFour := by
  norm_num [twoFour]

/-- Multiplication by the constant function `2` gives `6` at `3`. -/
theorem const_two_smul_coordSection_three :
    ((ContMDiffMap.const 2 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) • coordSection) 3 = 6 := by
  norm_num

end TauCeti.SectionModuleExample

open TauCeti.SectionModuleExample

/-! ### The action is pointwise -/

-- `(f • s)(3) = f(3) s(3) = 5 · 3 = 15`.
example : (twoAddCoord • coordSection) 3 = 15 := by
  norm_num

-- Multiplying by the constant `2` instead gives `6`.
example : (twoAddCoord • coordSection) 3 ≠ ((2 : ℝ) • coordSection) 3 := by
  norm_num

/-! ### Constant functions act as scalars -/

-- The constant function `2` acts as the real scalar `2`.
example :
    (ContMDiffMap.const 2 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) • coordSection = (2 : ℝ) • coordSection :=
  ContMDiffSection.ext fun x ↦ by simp

-- Both give `6` at `3`.
example : ((ContMDiffMap.const 2 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) • coordSection) 3 = 6 ∧
    ((2 : ℝ) • coordSection) 3 = 6 :=
  ⟨const_two_smul_coordSection_three, by norm_num⟩

-- Restricting to the open interval `(2, 4)` keeps the value `6` at `3`.
example : (((ContMDiffMap.const 2 : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) • coordSection).restrict twoFour
    ⟨3, three_mem_twoFour⟩) = (6 : ℝ) := by
  rw [ContMDiffSection.restrict_apply]
  exact const_two_smul_coordSection_three

/-! ### Rank zero -/

-- If the model fibre has dimension zero, then every section and every product vanish.
example {M F : Type*} [TopologicalSpace M] [ChartedSpace ℝ M] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 0) {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (f : C^∞⟮𝓘(ℝ), M; ℝ⟯) (s : Cₛ^∞⟮𝓘(ℝ); F, V⟯) (x : M) : s x = 0 ∧ (f • s) x = 0 := by
  have : Subsingleton F := Module.finrank_zero_iff.1 hF
  -- The fibre over `x` is isomorphic to the model fibre.
  have : Subsingleton (V x) := ((trivializationAt F V x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)).toEquiv.subsingleton
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
