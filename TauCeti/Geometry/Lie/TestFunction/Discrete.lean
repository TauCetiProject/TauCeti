/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Topology
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Test functions on a discrete manifold

On a discrete manifold every function is smooth and compact sets are finite. Thus
`LieTestFunction` identifies linearly with finitely supported functions, so in particular
one can use point masses as convolution kernels on a discrete Lie group.
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

variable [DiscreteTopology G]

variable (I G) in
/-- Test functions on a discrete manifold are exactly the finitely supported functions. -/
def finsuppEquiv : LieTestFunction I G ≃ₗ[ℂ] (G →₀ ℂ) where
  toFun a := Finsupp.ofSupportFinite a
    (a.hasCompactSupport.isCompact.finite_of_discrete.subset (subset_tsupport a))
  invFun f := ⟨f, contMDiff_of_discreteTopology, by
    rw [HasCompactSupport, tsupport, (isClosed_discrete _).closure_eq]
    exact f.hasFiniteSupport.isCompact⟩
  left_inv a := by ext; simp [Finsupp.ofSupportFinite_coe]
  right_inv f := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_add' a b := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_smul' c a := by ext; simp [Finsupp.ofSupportFinite_coe]

@[simp]
theorem finsuppEquiv_apply (a : LieTestFunction I G) (x : G) :
    finsuppEquiv I G a x = a x :=
  (rfl)

@[simp]
theorem finsuppEquiv_symm_apply (f : G →₀ ℂ) (x : G) :
    (finsuppEquiv I G).symm f x = f x :=
  (rfl)

end TauCeti.LieTestFunction
