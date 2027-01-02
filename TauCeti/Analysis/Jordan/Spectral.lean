/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Jordan.Spectral.Basic
import TauCeti.Analysis.InnerProductSpace.PointSpectrum

/-!
# A bound on spectral coefficients in a Jordan algebra

Let `p` be a complete system in a finite-dimensional unital real algebra with bilinear
multiplication. For `x = ∑ i, a i • p i`, `IsCompleteSystem.abs_le_opNorm_mulLeft_sum_smul`
bounds `|a i|` by the operator norm of left multiplication by `x` for any vector space norm.
Each `p i` is a nonzero eigenvector with eigenvalue `a i`, even when several coefficients
coincide. The product need not be commutative or associative.

In a Euclidean Jordan algebra the estimate applies both to a spectral resolution and to an
expansion in a Jordan frame. The norm axioms are supplied as a `NormedSpace.Core` on the module.
In particular, an inner product gives such a core via `InnerProductSpace.Core.toNormedSpaceCore`.

For Euclidean Jordan algebras see Faraut and Korányi, *Analysis on Symmetric Cones*, §III.1.
-/

public section

namespace TauCeti.Jordan

/-- Each coefficient of a linear combination of a complete system is bounded in absolute
value by the operator norm of left multiplication by that combination, for any real
vector space norm. -/
theorem IsCompleteSystem.abs_le_opNorm_mulLeft_sum_smul {ι J : Type*} [Fintype ι]
    [NonAssocRing J] [Module ℝ J] [SMulCommClass ℝ J J] [IsScalarTower ℝ J J]
    [Module.Finite ℝ J] [Norm J]
    {p : ι → J} (hp : IsCompleteSystem p) (core : NormedSpace.Core ℝ J) (a : ι → ℝ) (i : ι) :
    letI := NormedAddCommGroup.ofCore core
    letI := NormedSpace.ofCore core
    |a i| ≤ ‖(LinearMap.mulLeft ℝ (∑ j, a j • p j)).toContinuousLinearMap‖ := by
  let := NormedAddCommGroup.ofCore core
  let := NormedSpace.ofCore core
  refine ContinuousLinearMap.abs_le_norm_of_mem_restrictedPointSpectrum (U := ⊤) ?_
  refine Module.End.mem_restrictedPointSpectrum Submodule.mem_top (hp.nonzero i) ?_
  simpa only [LinearMap.coe_toContinuousLinearMap, RCLike.ofReal_real_eq_id, id_eq] using
    (hp.hasEigenvector_mulLeft_sum_smul a i).apply_eq_smul

end TauCeti.Jordan
