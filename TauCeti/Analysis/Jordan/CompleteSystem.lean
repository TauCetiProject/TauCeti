/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Jordan.Spectral.Basic
import TauCeti.Analysis.Normed.Module.Span
import TauCeti.Topology.Algebra.Algebra.Idempotent.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Limits of expansions in complete systems

Let `J` be a finite-dimensional unital real algebra in which only zero has square zero.
Multiplication need not be associative or commutative. For a fixed finite index type,
the complete systems in `J` form a compact set in any vector space topology. In the
Hausdorff vector space topology the union of their real spans is closed.

In a Euclidean Jordan algebra, a limit of elements with expansions in systems of size
`n` still admits such an expansion, even if some coefficients coincide. This is the limit
step in the argument for the common size of Jordan frames. See J. Faraut and A. Korányi,
*Analysis on Symmetric Cones*, Theorem III.1.2.
-/

public section

namespace TauCeti.Jordan

variable {J : Type*} [NonAssocSemiring J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsScalarTower ℝ J J] [Module.Finite ℝ J] [TopologicalSpace J]
  [ContinuousAdd J] [ContinuousSMul ℝ J]

/-- In a finite-dimensional unital real algebra where only zero has square zero, the complete
systems indexed by a given finite type form a compact set in any vector space topology. -/
theorem isCompact_setOfPred_isCompleteSystem (ι : Type*) [Fintype ι]
    (hsq : ∀ x : J, x * x = 0 → x = 0) :
    IsCompact {p : ι → J | IsCompleteSystem p} := by
  let : AddCommGroup J := Module.addCommMonoidToAddCommGroup ℝ
  -- Impose the equations in the finer, Hausdorff module topology.
  apply IsCompact.of_moduleTopology (R := ℝ)
  let : TopologicalSpace J := moduleTopology ℝ J
  rw [← eq_moduleTopology ℝ (ι → J)]
  have : T2Space J := t2Space_moduleTopology
  have : ContinuousAdd J := ModuleTopology.continuousAdd ℝ J
  have hc := isCompact_setOf_isIdempotentElem_and_ne_zero_of_mul_self_eq_zero_imp_eq_zero hsq
  -- Impose orthogonality and the sum equation on the product of nonzero idempotents.
  refine (congrArg IsCompact ?_).mp ((isCompact_univ_pi fun _ : ι ↦ hc).inter_right
    (t := {p | (Pairwise fun i j ↦ p i * p j = 0) ∧ ∑ i, p i = 1}) ?_)
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi]
    exact ⟨fun h ↦ ⟨fun i ↦ (h.1 i).2, h.2.1, h.2.2⟩,
      fun hp ↦ ⟨fun i ↦ ⟨hp.isIdempotentElem i, hp.nonzero i⟩, hp.orthogonal, hp.sum_eq_one⟩⟩
  · simp only [Pairwise, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
    · simpa only [LinearMap.mul_apply'] using
        (IsModuleTopology.continuous_bilinear_of_finite_left (LinearMap.mul ℝ J)).comp'
          ((continuous_apply (A := fun _ : ι ↦ J) i).prodMk (continuous_apply j))
    · exact continuous_finsetSum _ fun i _ ↦ continuous_apply i

/-- In a finite-dimensional unital real algebra where only zero has square zero, the elements
admitting an expansion in a complete system with a fixed finite index type form a closed set
in the Hausdorff vector space topology. Coefficients may repeat, and the system may vary. -/
theorem isClosed_setOfPred_exists_isCompleteSystem_sum_smul [T0Space J] (ι : Type*) [Fintype ι]
    (hsq : ∀ x : J, x * x = 0 → x = 0) :
    IsClosed {x : J | ∃ p : ι → J, IsCompleteSystem p ∧ ∃ a : ι → ℝ, x = ∑ i, a i • p i} := by
  let : AddCommGroup J := Module.addCommMonoidToAddCommGroup ℝ
  have : ContinuousNeg J := ContinuousNeg.of_continuousConstSMul ℝ J
  have : IsTopologicalAddGroup J := {}
  -- Choose a norm inducing the given topology to apply the closedness theorem for spans.
  have : IsNormableSpace ℝ J := isNormableSpace_of_finiteDimensional
  let : SeminormedAddCommGroup J := IsNormableSpace.toSeminormedAddCommGroup ℝ J
  let : NormedAddCommGroup J :=
    NormedAddCommGroup.ofSeparation fun _ hv ↦ (inseparable_zero_iff_norm.2 hv).eq
  let : NormedSpace ℝ J := IsNormableSpace.toNormedSpace ℝ J
  have hc := isCompact_setOfPred_isCompleteSystem ι hsq
  simpa only [Set.mem_ofPred_eq, Submodule.mem_span_range_iff_exists_fun, eq_comm] using
    hc.isClosed_setOfPred_exists_mem_span_range (𝕜 := ℝ) fun _ hp ↦ hp.linearIndependent

end TauCeti.Jordan
