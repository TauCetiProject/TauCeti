/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.DifferentialOperator.FiniteExpansion.ContinuousFamily
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.DifferentialOperator
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame

/-!
# Rough Laplacians of continuous families of connections

Let `M` be a compact manifold without boundary with a fixed smooth Riemannian metric, `E` a smooth
complex vector bundle over `M` of finite rank, and `∇^y` complex-linear connections on `E`, indexed
by a topological space `Y`. Suppose that for every smooth vector field `X` and every smooth section
`σ` the sections `∇^y_X σ` depend continuously on `y` in the `C^∞` topology
(`ContMDiffSection.frameTopology`); in local frames this says that the connection forms of `∇^y`
depend continuously on `y` in the `C^∞` topology. This file shows that `(∇^y)*∇^y σ` is then
continuous in `y` for every smooth section `σ`
(`CovariantDerivative.continuous_complexSmoothRoughLaplacian_apply`). The connection on the tangent
bundle that enters the second covariant derivative is fixed.

For finitely many smooth vector fields `Gₐ` with `v = ∑ₐ ⟪Gₐ, v⟫ Gₐ` for all tangent vectors `v`,

`∇*∇ σ = -∑ₐ (∇_{Gₐ} ∇_{Gₐ} σ - ∇_{∇ᵀ_{Gₐ} Gₐ} σ)`

(`CovariantDerivative.complexSmoothRoughLaplacian_eq_sum`). The second term is continuous in `y` by
hypothesis. The first is a composite of two first-order differential operators that both depend on
`y`, and continuous families of differential operators can be composed
(`TauCeti.continuous_apply_apply_of_mem_differentialOperators_section`).

## References

* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (connection Laplacians).
-/

public section

open Bundle ContMDiffSection TauCeti TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E I]
  (covT : _root_.CovariantDerivative I EM (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

/-- **The rough Laplacian in a Parseval frame of vector fields.** If `Gₐ` are smooth vector fields
with `v = ∑ₐ ⟪Gₐ, v⟫ Gₐ` for every tangent vector `v`, then
`∇*∇ σ = -∑ₐ (∇_{Gₐ} ∇_{Gₐ} σ - ∇_{∇ᵀ_{Gₐ} Gₐ} σ)`. -/
theorem complexSmoothRoughLaplacian_eq_sum (cov : _root_.CovariantDerivative I V E)
    [ContMDiffCovariantDerivative cov ∞]
    (hJ : ∀ (σ : Cₛ^∞⟮I; V, E⟯) (x : M) (v : TangentSpace I x),
      cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v) {α : Type*} [Fintype α]
    {G : α → Cₛ^∞⟮I; EM, (TangentSpace I : M → Type _)⟯}
    (hG : ∀ x (v : TangentSpace I x), ∑ a, ⟪G a x, v⟫ • G a x = v) (σ : Cₛ^∞⟮I; V, E⟯) :
    cov.complexSmoothRoughLaplacian covT hJ σ =
      -∑ a, (cov.alongVectorField (G a) (cov.alongVectorField (G a) σ) -
        cov.alongVectorField (covT.alongVectorField (G a) (G a)) σ) := by
  ext x
  rw [complexSmoothRoughLaplacian_apply, roughLaplacian_def,
    LinearMap.BilinMap.metricTrace_eq_sum_of_forall_sum_inner_smul_eq _ (hG x)]
  simp only [ContMDiffSection.coe_neg, Pi.neg_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply, alongVectorField_apply]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [cov.secondCovariantDerivative_apply covT σ.contMDiff x (G a).contMDiff]
  exact congrArg (fun τ : Π y : M, E y ↦ cov τ x (G a x) - cov σ x (covT (G a) x (G a x)))
    (funext fun y ↦ (cov.alongVectorField_apply (G a) σ y).symm)

variable [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℂ V]
  {Y : Type*} [TopologicalSpace Y] {cov : Y → _root_.CovariantDerivative I V E}
  [∀ y, ContMDiffCovariantDerivative (cov y) ∞]
  (hJ : ∀ (y : Y) (σ : Cₛ^∞⟮I; V, E⟯) (x : M) (v : TangentSpace I x),
    cov y (Complex.I • ⇑σ) x v = Complex.I • cov y σ x v)
  {ι : Type*} (e : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
include hJ hcover in
/-- For complex-linear connections `∇^y` such that `∇^y_X σ` is continuous in `y` for all smooth `X`
and `σ`, and a continuous family `u y` of smooth sections, `∇^y_X (u y)` is continuous in `y`. -/
private theorem continuous_alongVectorField_apply_apply
    (X : Cₛ^∞⟮I; EM, (TangentSpace I : M → Type _)⟯) {u : Y → Cₛ^∞⟮I; V, E⟯} :
    letI := frameTopology (I := I) (n := ∞) e U hU
    (∀ σ, Continuous fun y ↦ (cov y).alongVectorField X σ) → Continuous u →
      Continuous fun y ↦ (cov y).alongVectorField X (u y) := by
  let := frameTopology (I := I) (n := ∞) e U hU
  intro hc hu
  -- `∇^y_X` as a complex-linear operator.
  let A (y : Y) : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; V, E⟯ :=
    { toFun := (cov y).alongVectorField X
      map_add' := map_add _
      map_smul' := fun c σ ↦ by
        have hc : c • σ = c.re • σ + c.im • (Complex.I • σ) := by
          ext x
          simp
        rw [hc, map_add, map_smul, map_smul]
        ext x
        simp [hJ] }
  exact continuous_apply_apply_of_mem_differentialOperators_section (m := 1) e U hU hcover e U hU
    hcover (A := A) (fun y ↦ restrictScalars_mem_differentialOperators_iff.1
      ((cov y).alongVectorField_mem_differentialOperators_one X)) hc hu

include hcover in
/-- **The rough Laplacian depends continuously on the connection.** Let `∇^y` be complex-linear
smooth connections on a complex vector bundle over a compact Riemannian manifold without boundary,
indexed by a topological space, such that for every smooth vector field `X` and every smooth section
`σ` the sections `∇^y_X σ` depend continuously on `y` in the `C^∞` topology
`ContMDiffSection.frameTopology` of a covering family of smooth frames. Then so do the sections
`(∇^y)*∇^y σ`, for every smooth section `σ` and any fixed smooth connection on the tangent
bundle. -/
theorem continuous_complexSmoothRoughLaplacian_apply
    (hc : letI := frameTopology (I := I) (n := ∞) e U hU
      ∀ (X : Cₛ^∞⟮I; EM, (TangentSpace I : M → Type _)⟯) (σ : Cₛ^∞⟮I; V, E⟯),
        Continuous fun y ↦ (cov y).alongVectorField X σ) (σ : Cₛ^∞⟮I; V, E⟯) :
    letI := frameTopology (I := I) (n := ∞) e U hU
    Continuous fun y ↦ (cov y).complexSmoothRoughLaplacian covT (hJ y) σ := by
  let := frameTopology (I := I) (n := ∞) e U hU
  have := isTopologicalAddGroup_frameTopology (I := I) (n := ∞) e U hU
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨N, G, -, hG⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq (I := I) (n := ∞)
    (F := EM) (V := (TangentSpace I : M → Type _))
  exact (continuous_finsetSum _ fun a _ ↦ (continuous_alongVectorField_apply_apply hJ e U hU hcover
    (G a) (hc (G a)) (hc (G a) σ)).sub (hc _ σ)).neg.congr fun y ↦
      (complexSmoothRoughLaplacian_eq_sum covT (cov y) (hJ y)
        (fun x v ↦ hG x (Set.mem_univ x) v) σ).symm

end CovariantDerivative
