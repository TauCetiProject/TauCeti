/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Extend
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# Complex linear forms with given imaginary part on a lattice

An additive real-valued function on a full lattice `L` of a finite-dimensional complex vector space
`V` is the restriction to `L` of the imaginary part of a complex linear form on `V`
(`AddMonoidHom.exists_continuousLinearMap_im_eq_on_lattice`). It first extends to a real linear form
on `V` (`AddMonoidHom.existsUnique_continuousLinearMap_eq_on_lattice`), and every real linear form is
the imaginary part of a complex linear one.
-/

public section

open Complex

/-- An additive real-valued function on a full lattice of a finite-dimensional complex vector space
is the imaginary part of a complex linear form. -/
theorem AddMonoidHom.exists_continuousLinearMap_im_eq_on_lattice {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {L : Submodule ℤ V} [DiscreteTopology L]
    [IsZLattice ℝ L] (τ : L →+ ℝ) : ∃ φ : V →L[ℂ] ℂ, ∀ l : L, (φ l).im = τ l := by
  have : FiniteDimensional ℝ V := .complexToReal V
  obtain ⟨ψ, hψ, -⟩ := τ.existsUnique_continuousLinearMap_eq_on_lattice
  refine ⟨I • StrongDual.extendRCLike (𝕜 := ℂ) ψ, fun l ↦ ?_⟩
  have hre := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) ψ (l : V)
  rw [RCLike.re_eq_complex_re] at hre
  rw [_root_.smul_apply, smul_eq_mul, I_mul_im, hre, hψ]
