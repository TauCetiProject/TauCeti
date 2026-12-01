/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Cores and the graph space of the operator of a common domain

Let `ι : D →L H` be injective and `A : D →L K`, and let `T` be the partial operator
`LinearMap.domainOperator ι A hι` from `H` to `K`, with domain `range ι`, acting by `ι x ↦ A x`.
When `T` is closed, it is determined by `D` in two ways.

* **Cores.** The image under `ι` of a dense submodule `S` of `D` is a core of `T`
  (`ContinuousLinearMap.hasCore_domainOperator_map`): `T` is the closure of its restriction to
  `ι(S)` (`LinearPMap.HasCore`), because `x ↦ (ι x, A x)` is continuous and maps `S` onto the
  graph of that restriction.
* **The graph space.** If `D`, `H` and `K` are Banach spaces, `x ↦ (ι x, A x)` is an isomorphism
  from `D` onto the graph space of `T` (`ContinuousLinearMap.domainOperatorGraphSpaceEquiv`), by
  the open mapping theorem, so the graph norm of `T` is equivalent to the norm of `D`. Read through
  this isomorphism, `T` as a bounded operator on its graph space (`LinearPMap.graphSnd`) is `A`
  (`ContinuousLinearMap.graphSnd_comp_domainOperatorGraphSpaceEquiv`).

For a differential or pseudodifferential operator of order `m` realized in `L²` with domain a
Sobolev space `H^m`, these say that a dense space of smooth functions is a core and that the graph
norm is equivalent to the `H^m` norm.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Section III.5.3 (cores of closed
  operators) and Section IV.1.1 (the graph norm of a closed operator).
-/

public section

noncomputable section

open Function

namespace ContinuousLinearMap

/-! ### Cores -/

section Core

variable {R D H K : Type*} [CommRing R] [TopologicalSpace R] [AddCommGroup D] [Module R D]
  [TopologicalSpace D] [AddCommGroup H] [Module R H] [TopologicalSpace H] [ContinuousAdd H]
  [ContinuousSMul R H] [AddCommGroup K] [Module R K] [TopologicalSpace K] [ContinuousAdd K]
  [ContinuousSMul R K] {ι : D →L[R] H} {A : D →L[R] K} {hι : Injective ι}

/-- **Dense submodules give cores.** If the partial operator `LinearMap.domainOperator ι A hι`,
with domain `range ι` and acting by `ι x ↦ A x`, is closed, then the image under `ι` of a dense
submodule `S` of `D` is a core of it: the operator is the closure of its restriction to `ι(S)`. -/
theorem hasCore_domainOperator_map
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) {S : Submodule R D}
    (hS : Dense (S : Set D)) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).HasCore (S.map ι.toLinearMap) := by
  have hle : (ι.toLinearMap.domainOperator A.toLinearMap hι).domRestrict (S.map ι.toLinearMap) ≤
      ι.toLinearMap.domainOperator A.toLinearMap hι :=
    LinearPMap.domRestrict_le
  refine ⟨(LinearMap.domain_domainOperator ι.toLinearMap A.toLinearMap hι).symm ▸
    LinearMap.map_le_range,
    LinearPMap.eq_of_eq_graph ?_⟩
  rw [← (hcl.isClosable.leIsClosable hle).graph_closure_eq_closure_graph]
  refine le_antisymm
    (Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hle) hcl) ?_
  rintro ⟨_, _⟩ hp
  obtain ⟨x, rfl, rfl⟩ := (LinearMap.mem_graph_domainOperator_iff _ _ _).1 hp
  -- `(ι x, A x)` is a limit of the points `(ι y, A y)`, `y ∈ S`, of the graph of the restriction.
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  have hx : (ι.prod A) x ∈ closure ((ι.prod A) '' S) :=
    mem_closure_image (ι.prod A).continuous.continuousAt (by rw [hS.closure_eq]; trivial)
  rw [prod_apply] at hx
  refine closure_mono ?_ hx
  rintro _ ⟨y, hy, rfl⟩
  rw [prod_apply]
  have hyT := LinearMap.apply_mem_domain_domainOperator ι.toLinearMap A.toLinearMap hι y
  refine (LinearPMap.mem_graph_iff _).2
    ⟨⟨ι y, Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem hy, hyT⟩⟩, rfl, ?_⟩
  exact (LinearPMap.domRestrict_apply (y := ⟨ι y, hyT⟩) rfl).trans
    (LinearMap.domainOperator_apply_mk _ _ _ y hyT)

end Core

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
from `D` onto its graph space: the graph norm `‖ι x‖ + ‖A x‖` is equivalent to the norm of `D`. -/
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

end GraphSpace

end ContinuousLinearMap
