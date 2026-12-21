/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The graph space of the operator of a common domain

Let `ι : D →L H` be injective and `A : D →L K`, and let `T` be the partial operator
`LinearMap.domainOperator ι A hι` from `H` to `K`, with domain `range ι`, acting by `ι x ↦ A x`.
If `D`, `H` and `K` are Banach spaces and `T` is closed, then `x ↦ (ι x, A x)` is an isomorphism
from `D` onto the graph space of `T` (`ContinuousLinearMap.domainOperatorGraphSpaceEquiv`), by the
open mapping theorem, so the graph norm of `T` is equivalent to the norm of `D`. Read through this
isomorphism, `T` as a bounded operator on its graph space (`LinearPMap.graphSnd`) is `A`
(`ContinuousLinearMap.graphSnd_comp_domainOperatorGraphSpaceEquiv`). In particular it is Fredholm
exactly when `A` is (`ContinuousLinearMap.isFredholm_graphSnd_domainOperator_iff`), with the same
index (`ContinuousLinearMap.index_graphSnd_domainOperator`).
An operator `B` which, read on the graph space through the same isomorphism, differs from `A` by
an operator of norm less than one is closed as well
(`ContinuousLinearMap.isClosed_domainOperator_of_norm_sub_comp_lt_one`).

For a differential or pseudodifferential operator of order `m` realized in `L²` with domain a
Sobolev space `H^m`, this says that the graph norm is equivalent to the `H^m` norm. That a dense
space of smooth functions is a core is `ContinuousLinearMap.hasCore_domainOperator_map`, in
`TauCeti.Topology.Algebra.Module.LinearPMap.CommonDomain`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Section IV.1.1 (the graph norm of a closed
  operator).
-/

public section

noncomputable section

open Function

namespace ContinuousLinearMap

/-! ### The graph space -/

section GraphSpace

variable {𝕜 D H K : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [NormedAddCommGroup K] [NormedSpace 𝕜 K] {ι : D →L[𝕜] H} {A : D →L[𝕜] K} {hι : Injective ι}

/-- The map `x ↦ (ι x, A x)` from `D` to the graph space of `LinearMap.domainOperator ι A hι`. -/
private def toGraphSpaceDomainOperator :
    D →L[𝕜] (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace :=
  (((WithLp.prodContinuousLinearEquiv 2 𝕜 H K).symm : H × K →L[𝕜] WithLp 2 (H × K)) ∘L
      ι.prod A).codRestrict _ fun x ↦ by
    rw [comp_apply, ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      prod_apply, LinearPMap.toLp_mem_graphSpace_iff, LinearMap.mem_graph_domainOperator_iff]
    exact ⟨x, rfl, rfl⟩

private theorem coe_toGraphSpaceDomainOperator_apply (x : D) :
    (toGraphSpaceDomainOperator (ι := ι) (A := A) (hι := hι) x : WithLp 2 (H × K)) =
      WithLp.toLp 2 (ι x, A x) := by
  simp [toGraphSpaceDomainOperator]

private theorem bijective_toGraphSpaceDomainOperator :
    Bijective (toGraphSpaceDomainOperator (ι := ι) (A := A) (hι := hι)) := by
  refine ⟨fun x y h ↦ hι ?_, fun z ↦ ?_⟩
  · simpa [coe_toGraphSpaceDomainOperator_apply] using
      congrArg (fun z : (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace ↦
        (z : WithLp 2 (H × K)).fst) h
  · obtain ⟨x, hx₁, hx₂⟩ := (LinearMap.mem_graph_domainOperator_iff _ _ _).1
      ((LinearPMap.mem_graphSpace_iff _).1 z.property)
    refine ⟨x, Subtype.ext ?_⟩
    rw [coe_toGraphSpaceDomainOperator_apply]
    exact congrArg (WithLp.toLp 2) (Prod.ext hx₁ hx₂)

variable [CompleteSpace D] [CompleteSpace H] [CompleteSpace K]

/-- **The graph norm of a closed operator on a common domain.** If `D`, `H` and `K` are Banach
spaces and `LinearMap.domainOperator ι A hι` is closed, then `x ↦ (ι x, A x)` is an isomorphism
from `D` onto its graph space: the graph norm `(‖ι x‖² + ‖A x‖²)^(1/2)` is equivalent to the norm
of `D`. -/
def domainOperatorGraphSpaceEquiv
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    D ≃L[𝕜] (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace :=
  have := hcl.completeSpace_graphSpace
  .ofBijective toGraphSpaceDomainOperator
    (LinearMap.ker_eq_bot.2 bijective_toGraphSpaceDomainOperator.1)
    (LinearMap.range_eq_top.2 bijective_toGraphSpaceDomainOperator.2)

/-- The isomorphism `ContinuousLinearMap.domainOperatorGraphSpaceEquiv` sends `x` to
`(ι x, A x)`. -/
@[simp]
theorem coe_domainOperatorGraphSpaceEquiv_apply
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) (x : D) :
    (domainOperatorGraphSpaceEquiv hcl x : WithLp 2 (H × K)) = WithLp.toLp 2 (ι x, A x) := by
  have := hcl.completeSpace_graphSpace
  rw [domainOperatorGraphSpaceEquiv, ContinuousLinearEquiv.coeFn_ofBijective]
  exact coe_toGraphSpaceDomainOperator_apply x

/-- The inverse of `ContinuousLinearMap.domainOperatorGraphSpaceEquiv` sends a vector `z` of the
graph space to the point of `D` whose image under `ι` is the first coordinate of `z`. -/
@[simp]
theorem apply_domainOperatorGraphSpaceEquiv_symm_eq_fst
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed)
    (z : (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace) :
    ι ((domainOperatorGraphSpaceEquiv hcl).symm z) = (z : WithLp 2 (H × K)).fst := by
  obtain ⟨x, rfl⟩ := (domainOperatorGraphSpaceEquiv hcl).surjective z
  simp

/-- The image under `A` of the inverse of `ContinuousLinearMap.domainOperatorGraphSpaceEquiv`
applied to a vector `z` of the graph space is the second coordinate of `z`. -/
@[simp]
theorem apply_domainOperatorGraphSpaceEquiv_symm_eq_snd
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed)
    (z : (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace) :
    A ((domainOperatorGraphSpaceEquiv hcl).symm z) = (z : WithLp 2 (H × K)).snd := by
  obtain ⟨x, rfl⟩ := (domainOperatorGraphSpaceEquiv hcl).surjective z
  simp

/-- Read through `ContinuousLinearMap.domainOperatorGraphSpaceEquiv`, the operator
`LinearMap.domainOperator ι A hι` as a bounded operator on its graph space is `A`. -/
@[simp]
theorem graphSnd_comp_domainOperatorGraphSpaceEquiv
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSnd ∘L
      (domainOperatorGraphSpaceEquiv hcl : D →L[𝕜] _) = A := by
  ext x
  simp

/-- Read through `ContinuousLinearMap.domainOperatorGraphSpaceEquiv`, the inclusion of the graph
space of `LinearMap.domainOperator ι A hι` into `H` is `ι`. -/
@[simp]
theorem graphFst_comp_domainOperatorGraphSpaceEquiv
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).graphFst ∘L
      (domainOperatorGraphSpaceEquiv hcl : D →L[𝕜] _) = ι := by
  ext x
  simp

/-- **Closedness survives perturbations that are small on the graph space.** If
`LinearMap.domainOperator ι A hι` is closed and `B - A`, read on its graph space through the
isomorphism `x ↦ (ι x, A x)`, has norm less than one, then `LinearMap.domainOperator ι B hι` is
closed: then `‖B x - A x‖ ≤ c ‖ι x‖ + c ‖A x‖` with `c < 1`
(`ContinuousLinearMap.isClosed_domainOperator_of_norm_sub_le`). -/
theorem isClosed_domainOperator_of_norm_sub_comp_lt_one {B : D →L[𝕜] K}
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed)
    (hB : ‖(B - A) ∘L ((domainOperatorGraphSpaceEquiv hcl).symm :
      (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace →L[𝕜] D)‖ < 1) :
    (ι.toLinearMap.domainOperator B.toLinearMap hι).IsClosed := by
  set ε := domainOperatorGraphSpaceEquiv hcl
  set S : (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace →L[𝕜] D := ↑ε.symm
  refine isClosed_domainOperator_of_norm_sub_le (a := ‖(B - A) ∘L S‖) hcl hB fun x ↦ ?_
  -- The graph norm of `x` is at most `‖ι x‖ + ‖A x‖`.
  have hε : ‖ε x‖ ≤ ‖ι x‖ + ‖A x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), LinearPMap.norm_graphSpace_sq,
      coe_domainOperatorGraphSpaceEquiv_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [norm_nonneg (ι x), norm_nonneg (A x)]
  calc ‖B x - A x‖ = ‖((B - A) ∘L S) (ε x)‖ := by simp [S]
    _ ≤ ‖(B - A) ∘L S‖ * ‖ε x‖ := le_opNorm _ _
    _ ≤ ‖(B - A) ∘L S‖ * (‖ι x‖ + ‖A x‖) := by gcongr
    _ = ‖(B - A) ∘L S‖ * ‖ι x‖ + ‖(B - A) ∘L S‖ * ‖A x‖ := mul_add _ _ _

variable [CompleteSpace 𝕜] in
/-- The operator `LinearMap.domainOperator ι A hι`, as a bounded operator on its graph space, is
Fredholm exactly when `A` is. -/
theorem isFredholm_graphSnd_domainOperator_iff
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSnd.IsFredholm ↔ A.IsFredholm := by
  rw [← isFredholm_comp_equiv (f := domainOperatorGraphSpaceEquiv hcl),
    graphSnd_comp_domainOperatorGraphSpaceEquiv]

/-- The operator `LinearMap.domainOperator ι A hι`, as a bounded operator on its graph space, has
the index of `A`. -/
theorem index_graphSnd_domainOperator
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSnd.index = A.index := by
  rw [← index_comp_equiv _ (domainOperatorGraphSpaceEquiv hcl),
    graphSnd_comp_domainOperatorGraphSpaceEquiv]

end GraphSpace

end ContinuousLinearMap
