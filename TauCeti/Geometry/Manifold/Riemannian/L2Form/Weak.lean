/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Adjoint
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Density

import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The weak exterior derivative and codifferential on `L²` forms

A linear map `T` between compactly supported smooth forms defines a densely defined partial
linear map `TauCeti.compactlySupportedForms.toL2Operator T` between the spaces `L²Ωᵏ(M)` of
square-integrable forms, whose domain is the image of the compactly supported smooth forms. For
the exterior derivative `d` and the codifferential `d*` these are the unbounded operators of
the `L²` de Rham complex on their smallest natural domain.

Their adjoints are the **weak** operators of distribution theory:

* `TauCeti.L2Form.weakExtDeriv o hkl`, the adjoint of the codifferential on compactly supported
  smooth forms: `dω = η` weakly when `⟪η, β⟫ = ⟪ω, d*β⟫` for every compactly supported smooth
  form `β` (`TauCeti.L2Form.mem_graph_weakExtDeriv_iff`);
* `TauCeti.L2Form.weakCodifferential I M k`, the adjoint of the exterior derivative on
  compactly supported smooth forms: `d*ω = η` weakly when `⟪η, α⟫ = ⟪ω, dα⟫` for every
  compactly supported smooth form `α` (`TauCeti.L2Form.mem_graph_weakCodifferential_iff`).

As adjoints they are closed, and on an oriented boundaryless manifold they are densely defined
and extend `d` and `d*` on compactly supported smooth forms, because `d*` is formally adjoint to
`d` there (`TauCeti.compactlySupportedForms.inner_toL2Form_mextDerivₗ`). In particular `d` on
compactly supported smooth forms is closable (`TauCeti.L2Form.isClosable_toL2Operator_mextDerivₗ`),
and so is `d*` (`TauCeti.L2Form.isClosable_toL2Operator_codifferential`). These facts hold for
any formally adjoint pair `T`, `S` of operators on compactly supported smooth forms: the adjoint
of `toL2Operator T` is densely defined and extends `toL2Operator S`
(`TauCeti.compactlySupportedForms.toL2Operator_le_adjoint_toL2Operator`), and `toL2Operator T` is
closable (`TauCeti.compactlySupportedForms.isClosable_toL2Operator`), and the composite `A† A`
of `A = (toL2Operator T)†` with its adjoint extends `T ∘ S`
(`TauCeti.compactlySupportedForms.toL2Form_mem_graph_adjointComp_adjoint_toL2Operator`).
The weak exterior derivative still squares to zero on smooth exact forms
(`TauCeti.L2Form.range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv`), so these operators form a
Hilbert complex, whose Hodge decomposition is in
`TauCeti.Geometry.Manifold.Riemannian.L2Form.HodgeDecomposition`. A compactly supported smooth
form is weakly closed or weakly coclosed exactly when it is closed or coclosed
(`TauCeti.L2Form.toL2Form_mem_ker_weakExtDeriv_iff`,
`TauCeti.L2Form.toL2Form_mem_ker_weakCodifferential_iff`).

The weak codifferential is defined without an orientation, for a continuous metric; the weak
exterior derivative is defined through the codifferential of an orientation `o`. On a manifold
with boundary the compactly supported test forms need not vanish on the boundary, so there these
adjoints also impose a boundary condition; the results relating them to `d` and `d*` assume a
boundaryless manifold.

## Main definitions

* `TauCeti.compactlySupportedForms.toL2Operator`: the partial linear map on `L²` forms induced
  by a linear map of compactly supported smooth forms.
* `TauCeti.L2Form.weakExtDeriv`: the weak exterior derivative `L²Ωᵏ(M) → L²Ωᵏ⁺¹(M)`.
* `TauCeti.L2Form.weakCodifferential`: the weak codifferential `L²Ωᵏ⁺¹(M) → L²Ωᵏ(M)`.

## References

* K. Kodaira, *Harmonic fields in Riemannian manifolds (generalized potential theory)*, Ann. of
  Math. 50 (1949), 587–665.
* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §3.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace LinearPMap

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {k k' : ℕ}

/-! ### Partial operators on `L²` forms from operators on compactly supported forms -/

namespace compactlySupportedForms

section Operator

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (T : compactlySupportedForms I M k →ₗ[ℝ] compactlySupportedForms I M k')

/-- The partial linear map `L²Ωᵏ(M) → L²Ωᵏ'(M)` induced by a linear map `T` of compactly
supported smooth forms: its domain is the image of the compactly supported smooth `k`-forms in
`L²Ωᵏ(M)`, and it sends the class of `α` to the class of `T α`. -/
def toL2Operator : L2Form I M k →ₗ.[ℝ] L2Form I M k' :=
  (toL2Form I M k).domainOperator (toL2Form I M k' ∘ₗ T) toL2Form_injective

/-- The domain of `toL2Operator T` is the image of the compactly supported smooth forms. -/
@[simp]
theorem domain_toL2Operator : (toL2Operator T).domain = LinearMap.range (toL2Form I M k) :=
  LinearMap.domain_domainOperator _ _ _

/-- The class of a compactly supported smooth form lies in the domain of `toL2Operator T`. -/
theorem toL2Form_mem_domain_toL2Operator (α : compactlySupportedForms I M k) :
    toL2Form I M k α ∈ (toL2Operator T).domain :=
  LinearMap.apply_mem_domain_domainOperator _ _ _ α

/-- `toL2Operator T` sends the class of a compactly supported smooth form `α` to the class
of `T α`. -/
@[simp]
theorem toL2Operator_apply (α : compactlySupportedForms I M k)
    (h : toL2Form I M k α ∈ (toL2Operator T).domain) :
    toL2Operator T ⟨toL2Form I M k α, h⟩ = toL2Form I M k' (T α) :=
  LinearMap.domainOperator_apply_mk _ _ _ α h

/-- The graph of `toL2Operator T` consists of the pairs of classes of `α` and `T α`. -/
theorem mem_graph_toL2Operator_iff {u : L2Form I M k} {v : L2Form I M k'} :
    (u, v) ∈ (toL2Operator T).graph ↔
      ∃ α, toL2Form I M k α = u ∧ toL2Form I M k' (T α) = v :=
  LinearMap.mem_graph_domainOperator_iff _ _ _

/-- The range of `toL2Operator T` is the image of the classes of `T α`. -/
theorem range_toL2Operator :
    LinearMap.range (toL2Operator T).toFun = LinearMap.range (toL2Form I M k' ∘ₗ T) :=
  LinearMap.range_domainOperator _ _ _

/-- If `T` and `S` are formally adjoint for the `L²` inner product on compactly supported smooth
forms, then so are the partial linear maps they induce. -/
theorem isFormalAdjoint_toL2Operator
    {S : compactlySupportedForms I M k' →ₗ[ℝ] compactlySupportedForms I M k}
    (h : ∀ α β, ⟪toL2Form I M k' (T α), toL2Form I M k' β⟫_ℝ =
      ⟪toL2Form I M k α, toL2Form I M k (S β)⟫_ℝ) :
    (toL2Operator T).IsFormalAdjoint (toL2Operator S) :=
  LinearMap.isFormalAdjoint_domainOperator_iff.2 h

end Operator

section Adjoint

variable [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] (T : compactlySupportedForms I M k →ₗ[ℝ] compactlySupportedForms I M k')

/-- `toL2Operator T` is densely defined, since compactly supported smooth forms are dense in
`L²`. -/
theorem dense_domain_toL2Operator :
    Dense ((toL2Operator T).domain : Set (L2Form I M k)) := by
  rw [domain_toL2Operator, LinearMap.coe_range]
  exact denseRange_toL2Form

/-- `(u, v)` lies on the graph of the adjoint of `toL2Operator T` exactly when
`⟪v, α⟫ = ⟪u, T α⟫` for every compactly supported smooth form `α`: the adjoint is the weak, or
distributional, extension of the formal adjoint of `T`. -/
theorem mem_graph_adjoint_toL2Operator_iff {u : L2Form I M k'} {v : L2Form I M k} :
    (u, v) ∈ (toL2Operator T)†.graph ↔ ∀ α : compactlySupportedForms I M k,
      ⟪v, toL2Form I M k α⟫_ℝ = ⟪u, toL2Form I M k' (T α)⟫_ℝ := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (dense_domain_toL2Operator T),
    Submodule.mem_adjoint_iff]
  simp only [mem_graph_toL2Operator_iff, sub_eq_zero]
  constructor
  · intro h α
    simpa only [real_inner_comm] using (h _ _ ⟨α, rfl, rfl⟩).symm
  · intro h a b hab
    obtain ⟨α, rfl, rfl⟩ := hab
    simpa only [real_inner_comm] using (h α).symm

/-- The kernel of the adjoint of `toL2Operator T` is the orthogonal complement of the classes of
`T α`. -/
theorem ker_adjoint_toL2Operator :
    (toL2Operator T)†.ker = (LinearMap.range (toL2Form I M k' ∘ₗ T))ᗮ := by
  rw [← LinearPMap.orthogonal_range_eq_ker_adjoint (dense_domain_toL2Operator T),
    range_toL2Operator]

/-! The following results hold for any pair `T`, `S` of formally adjoint operators on compactly
supported smooth forms, such as the exterior derivative and the codifferential on an oriented
boundaryless manifold. -/

variable {T} {S : compactlySupportedForms I M k' →ₗ[ℝ] compactlySupportedForms I M k}

/-- If `S` is formally adjoint to `T` on compactly supported smooth forms, then the adjoint of
`toL2Operator T` extends `toL2Operator S`. -/
theorem toL2Operator_le_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) :
    toL2Operator S ≤ (toL2Operator T)† :=
  h.le_adjoint (dense_domain_toL2Operator T)

/-- If `S` is formally adjoint to `T`, the class of a compactly supported smooth form lies in the
domain of the adjoint of `toL2Operator T`. -/
theorem toL2Form_mem_domain_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) (β : compactlySupportedForms I M k') :
    toL2Form I M k' β ∈ (toL2Operator T)†.domain :=
  (toL2Operator_le_adjoint_toL2Operator h).1 (toL2Form_mem_domain_toL2Operator S β)

/-- If `S` is formally adjoint to `T`, the adjoint of `toL2Operator T` sends the class of a
compactly supported smooth form `β` to the class of `S β`. -/
theorem adjoint_toL2Operator_toL2Form (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S))
    (β : compactlySupportedForms I M k') (hβ : toL2Form I M k' β ∈ (toL2Operator T)†.domain) :
    (toL2Operator T)† ⟨toL2Form I M k' β, hβ⟩ = toL2Form I M k (S β) := by
  rw [← toL2Operator_apply S β (toL2Form_mem_domain_toL2Operator S β)]
  exact ((toL2Operator_le_adjoint_toL2Operator h).2 rfl).symm

/-- If `T` has a formal adjoint on compactly supported smooth forms, the adjoint of
`toL2Operator T` is densely defined. -/
theorem dense_domain_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) :
    Dense ((toL2Operator T)†.domain : Set (L2Form I M k')) :=
  (dense_domain_toL2Operator S).mono (toL2Operator_le_adjoint_toL2Operator h).1

/-- If `T` has a formal adjoint on compactly supported smooth forms, `toL2Operator T` is extended
by its second adjoint. -/
theorem toL2Operator_le_adjoint_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) :
    toL2Operator T ≤ (toL2Operator T)†† :=
  LinearPMap.le_adjoint_adjoint (dense_domain_toL2Operator T) (dense_domain_adjoint_toL2Operator h)

/-- If `T` has a formal adjoint on compactly supported smooth forms, `toL2Operator T` is
closable, since its adjoint is densely defined. -/
theorem isClosable_toL2Operator (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) :
    (toL2Operator T).IsClosable :=
  LinearPMap.isClosable_of_dense_adjoint_domain (dense_domain_toL2Operator T)
    (dense_domain_adjoint_toL2Operator h)

/-- If `S` is formally adjoint to `T`, the class of a compactly supported smooth form `β` lies in
the kernel of the adjoint of `toL2Operator T` exactly when `S β = 0`. -/
theorem toL2Form_mem_ker_adjoint_toL2Operator_iff
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) (β : compactlySupportedForms I M k') :
    toL2Form I M k' β ∈ (toL2Operator T)†.ker ↔ S β = 0 := by
  rw [LinearPMap.coe_mem_ker_iff (x := ⟨_, toL2Form_mem_domain_adjoint_toL2Operator h β⟩),
    adjoint_toL2Operator_toL2Form h, LinearMap.map_eq_zero_iff _ toL2Form_injective]

/-- If `S` is formally adjoint to `T` and `S ∘ R = 0`, the adjoint of `toL2Operator T` vanishes
on the classes of `R α`. -/
theorem range_toL2Operator_le_ker_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) {k'' : ℕ}
    {R : compactlySupportedForms I M k'' →ₗ[ℝ] compactlySupportedForms I M k'} (hSR : S ∘ₗ R = 0) :
    LinearMap.range (toL2Operator R).toFun ≤ (toL2Operator T)†.ker := by
  rw [range_toL2Operator]
  rintro _ ⟨α, rfl⟩
  rw [LinearMap.comp_apply, toL2Form_mem_ker_adjoint_toL2Operator_iff h, ← LinearMap.comp_apply,
    hSR, LinearMap.zero_apply]

/-- If `S` is formally adjoint to `T`, then for `A` the adjoint of `toL2Operator T`, the operator
`A† A` extends `T ∘ S` on compactly supported smooth forms: `(β, T (S β))` lies on its graph. -/
theorem toL2Form_mem_graph_adjointComp_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) (β : compactlySupportedForms I M k') :
    (toL2Form I M k' β, toL2Form I M k' (T (S β))) ∈ (toL2Operator T)†.adjointComp.graph := by
  refine LinearPMap.mem_graph_adjointComp_iff.2 ⟨toL2Form I M k (S β), ?_, ?_⟩
  · rw [← LinearPMap.exists_apply_eq_iff_mem_graph]
    exact ⟨_, adjoint_toL2Operator_toL2Form h β (toL2Form_mem_domain_adjoint_toL2Operator h β)⟩
  · exact LinearPMap.le_graph_iff.2 (toL2Operator_le_adjoint_adjoint_toL2Operator h)
      ((mem_graph_toL2Operator_iff _).2 ⟨_, rfl, rfl⟩)

end Adjoint

end compactlySupportedForms

/-! ### The weak codifferential -/

namespace L2Form

open compactlySupportedForms

section Codifferential

variable [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I M k) in
/-- The **weak codifferential** `L²Ωᵏ⁺¹(M) → L²Ωᵏ(M)` on a Riemannian manifold: the adjoint of
the exterior derivative of compactly supported smooth `k`-forms. An `L²` form `ω` has weak
codifferential `η` when `⟪η, α⟫ = ⟪ω, dα⟫` for every compactly supported smooth `k`-form `α`. -/
def weakCodifferential : L2Form I M (k + 1) →ₗ.[ℝ] L2Form I M k :=
  (toL2Operator (compactlySupportedForms.mextDerivₗ I M k))†

/-- The weak codifferential is the adjoint of the exterior derivative of compactly supported
smooth forms. -/
theorem weakCodifferential_def :
    weakCodifferential I M k = (toL2Operator (compactlySupportedForms.mextDerivₗ I M k))† :=
  (rfl)

variable [T2Space M]

/-- The weak codifferential is a closed operator. -/
theorem isClosed_weakCodifferential : (weakCodifferential I M k).IsClosed :=
  LinearPMap.adjoint_isClosed (dense_domain_toL2Operator _)

/-- **The weak codifferential**: `(ω, η)` lies on the graph of the weak codifferential exactly
when `⟪η, α⟫ = ⟪ω, dα⟫` for every compactly supported smooth `k`-form `α`. -/
theorem mem_graph_weakCodifferential_iff {u : L2Form I M (k + 1)} {v : L2Form I M k} :
    (u, v) ∈ (weakCodifferential I M k).graph ↔ ∀ α : compactlySupportedForms I M k,
      ⟪v, toL2Form I M k α⟫_ℝ =
        ⟪u, toL2Form I M (k + 1) (compactlySupportedForms.mextDerivₗ I M k α)⟫_ℝ :=
  mem_graph_adjoint_toL2Operator_iff _

/-- An `L²` form is weakly coclosed exactly when it is orthogonal to the exterior derivatives
of all compactly supported smooth forms. -/
theorem ker_weakCodifferential :
    (weakCodifferential I M k).ker = (LinearMap.range
      (toL2Form I M (k + 1) ∘ₗ compactlySupportedForms.mextDerivₗ I M k))ᗮ :=
  ker_adjoint_toL2Operator _

/-- The weakly coclosed forms make up a closed subspace of `L²Ωᵏ⁺¹(M)`, the orthogonal complement
of the exterior derivatives of compactly supported smooth forms, so it has an orthogonal
projection. -/
instance hasOrthogonalProjection_ker_weakCodifferential :
    (weakCodifferential I M k).ker.HasOrthogonalProjection :=
  have h : IsClosed ((weakCodifferential I M k).ker : Set (L2Form I M (k + 1))) := by
    rw [ker_weakCodifferential]
    exact Submodule.isClosed_orthogonal _
  have := h.completeSpace_coe
  inferInstance

/-- The class of the exterior derivative of a compactly supported smooth form is orthogonal to the
weakly coclosed forms. -/
theorem toL2Form_mextDerivₗ_mem_orthogonal_ker_weakCodifferential
    (α : compactlySupportedForms I M k) :
    toL2Form I M (k + 1) (compactlySupportedForms.mextDerivₗ I M k α) ∈
      (weakCodifferential I M k).kerᗮ := by
  rw [ker_weakCodifferential]
  exact Submodule.le_orthogonal_orthogonal _ ⟨α, rfl⟩

end Codifferential

/-! ### The weak exterior derivative -/

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m l : ℕ}

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWeak :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- The **weak exterior derivative** `L²Ωᵏ(M) → L²Ωᵏ⁺¹(M)` on an oriented Riemannian manifold of
dimension `m = k + 1 + l`: the adjoint of the codifferential of compactly supported smooth
`(k + 1)`-forms. An `L²` form `ω` has weak exterior derivative `η` when `⟪η, β⟫ = ⟪ω, d*β⟫` for
every compactly supported smooth `(k + 1)`-form `β`. -/
def weakExtDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    L2Form I M k →ₗ.[ℝ] L2Form I M (k + 1) :=
  (toL2Operator (codifferential o hkl))†

/-- The weak exterior derivative is the adjoint of the codifferential of compactly supported
smooth forms. -/
theorem weakExtDeriv_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    weakExtDeriv o hkl = (toL2Operator (codifferential o hkl))† :=
  (rfl)

variable [T2Space M]

/-- The weak exterior derivative is a closed operator. -/
theorem isClosed_weakExtDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    (weakExtDeriv o hkl).IsClosed :=
  LinearPMap.adjoint_isClosed (dense_domain_toL2Operator _)

/-- **The weak exterior derivative**: `(ω, η)` lies on the graph of the weak exterior derivative
exactly when `⟪η, β⟫ = ⟪ω, d*β⟫` for every compactly supported smooth `(k + 1)`-form `β`. -/
theorem mem_graph_weakExtDeriv_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    {u : L2Form I M k} {v : L2Form I M (k + 1)} :
    (u, v) ∈ (weakExtDeriv o hkl).graph ↔ ∀ β : compactlySupportedForms I M (k + 1),
      ⟪v, toL2Form I M (k + 1) β⟫_ℝ = ⟪u, toL2Form I M k (codifferential o hkl β)⟫_ℝ :=
  mem_graph_adjoint_toL2Operator_iff _

/-- An `L²` form is weakly closed exactly when it is orthogonal to the codifferentials of all
compactly supported smooth forms. -/
theorem ker_weakExtDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    (weakExtDeriv o hkl).ker =
      (LinearMap.range (toL2Form I M k ∘ₗ codifferential o hkl))ᗮ :=
  ker_adjoint_toL2Operator _

/-- The weakly closed forms make up a closed subspace of `L²Ωᵏ(M)`, the orthogonal complement of
the codifferentials of compactly supported smooth forms, so it has an orthogonal projection. -/
instance hasOrthogonalProjection_ker_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : (weakExtDeriv o hkl).ker.HasOrthogonalProjection :=
  have h : IsClosed ((weakExtDeriv o hkl).ker : Set (L2Form I M k)) := by
    rw [ker_weakExtDeriv]
    exact Submodule.isClosed_orthogonal _
  have := h.completeSpace_coe
  inferInstance

/-- The class of the codifferential of a compactly supported smooth form is orthogonal to the
weakly closed forms. -/
theorem toL2Form_codifferential_mem_orthogonal_ker_weakExtDeriv
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (β : compactlySupportedForms I M (k + 1)) :
    toL2Form I M k (codifferential o hkl β) ∈ (weakExtDeriv o hkl).kerᗮ := by
  rw [ker_weakExtDeriv]
  exact Submodule.le_orthogonal_orthogonal _ ⟨β, rfl⟩

variable [BoundarylessManifold I M]

/-- On an oriented boundaryless manifold, the codifferential of compactly supported smooth forms
is formally adjoint in `L²` to their exterior derivative. -/
theorem _root_.TauCeti.compactlySupportedForms.isFormalAdjoint_toL2Operator_mextDerivₗ
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    (toL2Operator (compactlySupportedForms.mextDerivₗ I M k)).IsFormalAdjoint
      (toL2Operator (codifferential o hkl)) :=
  isFormalAdjoint_toL2Operator _ (inner_toL2Form_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the weak exterior derivative extends the exterior
derivative of compactly supported smooth forms. -/
theorem toL2Operator_mextDerivₗ_le_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    toL2Operator (compactlySupportedForms.mextDerivₗ I M k) ≤ weakExtDeriv o hkl :=
  toL2Operator_le_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm

/-- On an oriented boundaryless manifold, the weak codifferential extends the codifferential of
compactly supported smooth forms. -/
theorem toL2Operator_codifferential_le_weakCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    toL2Operator (codifferential o hkl) ≤ weakCodifferential I M k :=
  toL2Operator_le_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the class of a compactly supported smooth form lies in
the domain of the weak exterior derivative. -/
theorem toL2Form_mem_domain_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k) :
    toL2Form I M k α ∈ (weakExtDeriv o hkl).domain :=
  toL2Form_mem_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm α

/-- On an oriented boundaryless manifold, the class of a compactly supported smooth form lies in
the domain of the weak codifferential. -/
theorem toL2Form_mem_domain_weakCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : compactlySupportedForms I M (k + 1)) :
    toL2Form I M (k + 1) β ∈ (weakCodifferential I M k).domain :=
  toL2Form_mem_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl) β

/-- On an oriented boundaryless manifold, the weak exterior derivative of the class of a
compactly supported smooth form is the class of its exterior derivative. -/
@[simp]
theorem weakExtDeriv_toL2Form (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (α : compactlySupportedForms I M k) (h : toL2Form I M k α ∈ (weakExtDeriv o hkl).domain) :
    weakExtDeriv o hkl ⟨toL2Form I M k α, h⟩ =
      toL2Form I M (k + 1) (compactlySupportedForms.mextDerivₗ I M k α) :=
  adjoint_toL2Operator_toL2Form (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm α h

/-- On an oriented boundaryless manifold, the weak codifferential of the class of a compactly
supported smooth form is the class of its codifferential. -/
theorem weakCodifferential_toL2Form (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (β : compactlySupportedForms I M (k + 1))
    (h : toL2Form I M (k + 1) β ∈ (weakCodifferential I M k).domain) :
    weakCodifferential I M k ⟨toL2Form I M (k + 1) β, h⟩ =
      toL2Form I M k (codifferential o hkl β) :=
  adjoint_toL2Operator_toL2Form (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl) β h

/-- On an oriented boundaryless manifold, the weak exterior derivative is densely defined. -/
theorem dense_domain_weakExtDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    Dense ((weakExtDeriv o hkl).domain : Set (L2Form I M k)) :=
  dense_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm

/-- On an oriented boundaryless manifold, the weak codifferential is densely defined. -/
theorem dense_domain_weakCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    Dense ((weakCodifferential I M k).domain : Set (L2Form I M (k + 1))) :=
  dense_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the adjoint of the weak codifferential extends the
exterior derivative of compactly supported smooth forms. -/
theorem toL2Operator_mextDerivₗ_le_adjoint_weakCodifferential
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    toL2Operator (compactlySupportedForms.mextDerivₗ I M k) ≤ (weakCodifferential I M k)† :=
  toL2Operator_le_adjoint_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the adjoint of the weak exterior derivative extends the
codifferential of compactly supported smooth forms. -/
theorem toL2Operator_codifferential_le_adjoint_weakExtDeriv
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    toL2Operator (codifferential o hkl) ≤ (weakExtDeriv o hkl)† :=
  toL2Operator_le_adjoint_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm

/-- On an oriented boundaryless manifold, the exterior derivative of compactly supported smooth
forms is closable as an operator on `L²` forms, since its adjoint, the weak codifferential, is
densely defined. -/
theorem isClosable_toL2Operator_mextDerivₗ (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    (toL2Operator (compactlySupportedForms.mextDerivₗ I M k)).IsClosable :=
  isClosable_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the codifferential of compactly supported smooth forms
is closable as an operator on `L²` forms, since its adjoint, the weak exterior derivative, is
densely defined. -/
theorem isClosable_toL2Operator_codifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : (toL2Operator (codifferential o hkl)).IsClosable :=
  isClosable_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm

/-- On an oriented boundaryless manifold, a compactly supported smooth form is weakly closed
exactly when it is closed. -/
@[simp]
theorem toL2Form_mem_ker_weakExtDeriv_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k) :
    toL2Form I M k α ∈ (weakExtDeriv o hkl).ker ↔
      compactlySupportedForms.mextDerivₗ I M k α = 0 :=
  toL2Form_mem_ker_adjoint_toL2Operator_iff (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm α

/-- On an oriented boundaryless manifold, a compactly supported smooth form is weakly coclosed
exactly when it is coclosed. -/
theorem toL2Form_mem_ker_weakCodifferential_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : compactlySupportedForms I M (k + 1)) :
    toL2Form I M (k + 1) β ∈ (weakCodifferential I M k).ker ↔ codifferential o hkl β = 0 :=
  toL2Form_mem_ker_adjoint_toL2Operator_iff (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl) β

/-- **`d ∘ d = 0` weakly**: on an oriented boundaryless manifold, the weak exterior derivative
vanishes on the exterior derivatives of compactly supported smooth forms. -/
theorem range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 1 + l = m) :
    LinearMap.range (toL2Operator (compactlySupportedForms.mextDerivₗ I M k)).toFun ≤
      (weakExtDeriv o hkl).ker :=
  range_toL2Operator_le_ker_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm
    (compactlySupportedForms.mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (k := k))

end L2Form

end TauCeti
