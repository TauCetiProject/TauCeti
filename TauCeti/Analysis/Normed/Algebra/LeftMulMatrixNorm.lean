/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Topology.Algebra.Algebra.LeftMulMatrix

/-!
# The ultrametric norm of a finite algebra given by a basis

Let `A` be an algebra, not necessarily commutative, with a finite basis `b` over an ultrametric
normed commutative ring `K`. The largest norm of an entry of the matrix of left multiplication by
`a` is an ultrametric submultiplicative norm of `a`, and it induces the module topology of `A`. If
`K` is a field, `A` is a normed algebra for it.

So results on ultrametric normed algebras apply to every finite-dimensional algebra with the module
topology over an ultrametric normed field. The norm depends on the basis, and is not an instance.
For a normable algebra that need not be finite-dimensional, `TauCeti.normedRingOfNormable` is a
submultiplicative norm, which need not be ultrametric.

## Main definitions

* `Module.Basis.leftMulMatrixNormedRing`: the normed ring structure on `A` given by `b`.
* `Module.Basis.leftMulMatrixNormedAlgebra`: over a normed field, it is a normed algebra.

## Main results

* `Module.Basis.isUltrametricDist_leftMulMatrixNormedRing`: the norm is ultrametric.
* `Module.Basis.eq_topologicalSpace_leftMulMatrixNormedRing`: the norm induces the module topology.
-/

public section

open scoped Matrix.Norms.Elementwise

namespace Module.Basis

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [Ring A]

section NormedCommRing

variable [NormedCommRing K] [IsUltrametricDist K] [Algebra K A] (b : Module.Basis ι K A)

-- Reducible, as `Matrix.elementwiseNormedRing`: a proof installs it as a local instance, and its
-- ring structure must agree with the given one by instance unfolding.
/-- The normed ring structure on an algebra with a finite basis `b` in which the norm of `a` is the
largest norm of an entry of the matrix of left multiplication by `a`. Not declared as an instance
because it depends on the basis. -/
noncomputable abbrev leftMulMatrixNormedRing : NormedRing A :=
  let _ : NormedRing (Matrix ι ι K) := Matrix.elementwiseNormedRing
  .induced A _ (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective b)

theorem leftMulMatrixNormedRing_norm_def (a : A) :
    letI := b.leftMulMatrixNormedRing
    ‖a‖ = ‖Algebra.leftMulMatrix b a‖ :=
  rfl

/-- The norm given by a basis is ultrametric. -/
theorem isUltrametricDist_leftMulMatrixNormedRing :
    letI := b.leftMulMatrixNormedRing
    IsUltrametricDist A :=
  letI := b.leftMulMatrixNormedRing
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ by
    simp only [leftMulMatrixNormedRing_norm_def, map_add]
    exact IsUltrametricDist.norm_add_le_max _ _

/-- The norm given by a basis induces the module topology. -/
theorem eq_topologicalSpace_leftMulMatrixNormedRing [TopologicalSpace A] [IsModuleTopology K A] :
    ‹TopologicalSpace A› = b.leftMulMatrixNormedRing.toUniformSpace.toTopologicalSpace :=
  -- By definition, the topology of `NormedRing.induced` is the topology induced by the map, and
  -- that of `Matrix.elementwiseNormedRing` is the product topology on matrices.
  (Algebra.isClosedEmbedding_leftMulMatrix b).isEmbedding.eq_induced

end NormedCommRing

/-- Over an ultrametric normed field, an algebra with a finite basis is a normed algebra for the
norm given by the basis. -/
noncomputable abbrev leftMulMatrixNormedAlgebra [NormedField K] [IsUltrametricDist K] [Algebra K A]
    (b : Module.Basis ι K A) :
    letI := b.leftMulMatrixNormedRing
    NormedAlgebra K A :=
  letI := b.leftMulMatrixNormedRing
  { norm_smul_le r a := by
      simp only [leftMulMatrixNormedRing_norm_def, map_smul]
      exact norm_smul_le r _ }

end Module.Basis
