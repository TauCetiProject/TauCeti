/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Archimedean completions as real normed algebras

The completion `K_w` of a field `K` at an infinite place `w` is `ℝ` or `ℂ`, so it is a
finite-dimensional real normed algebra. The structure map is the embedding
`NumberField.InfinitePlace.Completion.ofReal` of `ℝ` in `K_w`, and the embedding `K_w → ℂ`
attached to `w` is `ℝ`-linear
(`NumberField.InfinitePlace.Completion.extensionEmbedding_real_smul`).

The structure allows real analysis on the points of varieties over `K_w`, uniformly in `w`. It is
a scoped instance in the namespace `NumberField.InfinitePlace.Completion`.

## Main declarations

* `NumberField.InfinitePlace.Completion.instNormedAlgebraReal`: `K_w` is a real normed algebra.
* `NumberField.InfinitePlace.Completion.instFiniteDimensionalReal`: it is finite-dimensional.
* `NumberField.InfinitePlace.Completion.finrank_real`: its dimension is `w.mult`.
-/

public section

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] (w : InfinitePlace K)

/-- The completion at an infinite place is a normed algebra over `ℝ`, along the embedding
`NumberField.InfinitePlace.Completion.ofReal`. -/
noncomputable scoped instance instNormedAlgebraReal : NormedAlgebra ℝ w.Completion where
  __ := (ofReal w).toAlgebra
  norm_smul_le r x := by
    rw [RingHom.smul_toAlgebra, norm_mul, norm_ofReal, Real.norm_eq_abs]

/-- The structure map of the real algebra `K_w` is the embedding of `ℝ` in `K_w`. -/
@[simp]
theorem algebraMap_real_eq_ofReal : algebraMap ℝ w.Completion = ofReal w :=
  (rfl)

/-- The embedding of `K_w` in `ℂ` is linear over `ℝ`. -/
@[simp]
theorem extensionEmbedding_real_smul (r : ℝ) (x : w.Completion) :
    extensionEmbedding w (r • x) = r • extensionEmbedding w x := by
  rw [Algebra.smul_def, algebraMap_real_eq_ofReal, map_mul, extensionEmbedding_ofReal,
    Complex.real_smul]

/-- The completion at an infinite place is finite-dimensional over `ℝ`. -/
scoped instance instFiniteDimensionalReal : FiniteDimensional ℝ w.Completion :=
  .of_injective (LinearMap.mk (extensionEmbedding w).toAddMonoidHom.toAddHom
    (extensionEmbedding_real_smul w)) (extensionEmbedding w).injective

/-- The dimension over `ℝ` of the completion at an infinite place `w` is `w.mult`: it is `1` at a
real place and `2` at a complex place. -/
@[simp]
theorem finrank_real : Module.finrank ℝ w.Completion = w.mult := by
  rcases w.isReal_or_isComplex with hw | hw
  · -- The composite `ℝ → K_w ≃ ℝ` is the identity, the only ring endomorphism of `ℝ`.
    let e : w.Completion ≃ₐ[ℝ] ℝ := .ofCommutes (ringEquivRealOfIsReal hw) fun r ↦
      RingHom.congr_fun (Subsingleton.elim ((ringEquivRealOfIsReal hw : w.Completion →+* ℝ).comp
        (algebraMap ℝ w.Completion)) (.id ℝ)) r
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_self, hw.mult_eq_one]
  · let e : w.Completion ≃ₗ[ℝ] ℂ :=
      { ringEquivComplexOfIsComplex hw with map_smul' := extensionEmbedding_real_smul w }
    rw [e.finrank_eq, Complex.finrank_real_complex, hw.mult_eq_two]

end NumberField.InfinitePlace.Completion
