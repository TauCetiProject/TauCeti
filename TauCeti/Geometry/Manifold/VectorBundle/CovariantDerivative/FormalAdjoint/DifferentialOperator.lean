/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The formal adjoint of a connection as an operator on smooth sections

Let `∇` be a smooth connection on a vector bundle `V` over a manifold `M` with a smooth Riemannian
metric, and `∇ᵀ` a smooth connection on the tangent bundle. The connection is a first-order
operator `∇ : Γ(V) → Γ(T*M ⊗ V)` on smooth sections
(`CovariantDerivative.smoothCovariantDerivative`), with values in the sections of the bundle
`Hom(TM, V)` of `V`-valued one-forms, and the negative metric trace `∇*α = -tr_g ∇α`
(`CovariantDerivative.formalAdjoint`) is an operator `∇* : Γ(T*M ⊗ V) → Γ(V)`
(`CovariantDerivative.smoothFormalAdjoint`). The rough Laplacian is their composite,
`∇*∇ = ∇* ∘ ∇` (`CovariantDerivative.smoothRoughLaplacian_eq_smoothFormalAdjoint_comp`).

The operator `∇*` is again of order at most one: its commutator with multiplication by a function
`f` is `α ↦ -α(grad f)`, so its geometric principal symbol is `σ_geom(∇*)(ξ) α = -α(ξ^♯)`, where
`ξ^♯` is the tangent vector metric-dual to `ξ`
(`CovariantDerivative.sectionPrincipalSymbol_smoothFormalAdjoint_apply`). It is minus the
adjoint of `σ_geom(∇)(ξ) v = ξ ⊗ v` for the Hilbert–Schmidt inner product, as the sign
`(-1)^m σ_geom(P)*` of the formal adjoint of an operator of order `m` requires.

When `V` carries a fibre metric, the bundle `T*M ⊗ V` carries the metric induced by those of `TM`
and `V`, the Hilbert–Schmidt inner product `⟪A, B⟫ = ∑ᵢ ⟪A eᵢ, B eᵢ⟫`
(`TauCeti.hilbertSchmidtMetric`), and its copy carrying this metric
(`TauCeti.WithFiberMetric`) is a Riemannian bundle, for which formal adjoints with respect to
the Riemannian volume are defined (`LinearMap.IsFormalAdjoint`) and unique
(`LinearMap.formalAdjoint`). For a metric connection `∇` and the Levi-Civita connection on the
tangent bundle of a manifold without boundary, the integration by parts
`∫ ⟪∇σ, α⟫ dV = ∫ ⟪σ, ∇*α⟫ dV`
(`CovariantDerivative.IsMetricCompatible.integral_inner_formalAdjoint`) says that `∇*` is the
formal adjoint of `∇` for these metrics and the Riemannian volume
(`CovariantDerivative.IsMetricCompatible.isFormalAdjoint_smoothCovariantDerivative`,
`CovariantDerivative.IsMetricCompatible.formalAdjoint_smoothCovariantDerivative`). Hence the
rough Laplacian is the composite `∇^† ∇` of the connection with its formal adjoint `∇^†`, which
the general theory of formal adjoints attaches to `∇`
(`CovariantDerivative.IsMetricCompatible.smoothRoughLaplacian_eq_formalAdjoint_comp`).

## Main definitions

* `CovariantDerivative.smoothFormalAdjoint`: the formal adjoint `∇*` as a linear operator from
  smooth `V`-valued one-forms to smooth sections of `V`.

## Main results

* `CovariantDerivative.smoothRoughLaplacian_eq_smoothFormalAdjoint_comp`: `∇*∇ = ∇* ∘ ∇` on smooth
  sections.
* `CovariantDerivative.smoothFormalAdjoint_mem_differentialOperators_one`: `∇*` has order at most
  one, and `CovariantDerivative.tsupport_smoothFormalAdjoint_apply_subset`: it does not enlarge
  supports.
* `CovariantDerivative.sectionPrincipalSymbol_smoothFormalAdjoint_apply`: its principal symbol is
  `σ_geom(∇*)(ξ) α = -α(ξ^♯)`.
* `CovariantDerivative.IsMetricCompatible.isFormalAdjoint_smoothCovariantDerivative`: for a metric
  connection, `∇*` is a formal adjoint of `∇` for the Hilbert–Schmidt metric on `T*M ⊗ V` and the
  Riemannian volume.
* `IsMetricCompatible.integral_hilbertSchmidtInner_eq_zero_of_smoothFormalAdjoint_eq_zero`: a
  one-form in the kernel of `∇*` is `L²`-orthogonal to the range of `∇`.
* `CovariantDerivative.IsMetricCompatible.formalAdjoint_smoothCovariantDerivative`,
  `CovariantDerivative.IsMetricCompatible.formalAdjoint_smoothFormalAdjoint`: the formal adjoint of
  `∇` is `∇*`, and that of `∇*` is `∇`.
* `CovariantDerivative.IsMetricCompatible.smoothRoughLaplacian_eq_formalAdjoint_comp`: the rough
  Laplacian is the composite of `∇` with its formal adjoint.
* `IsMetricCompatible.disjoint_range_smoothCovariantDerivative_ker_smoothFormalAdjoint`,
  `IsMetricCompatible.disjoint_range_smoothFormalAdjoint_ker_smoothCovariantDerivative`:
  on a compact manifold, the range of `∇` meets the kernel of `∇*` trivially, and the range of `∇*`
  meets the kernel of `∇` trivially.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press (1989),
  Chapter II, §8 (the connection Laplacian `∇*∇` as the composite of `∇` and its adjoint).
* P. Gilkey, *The spectral geometry of operators of Dirac and Laplace type*, in Handbook of Global
  Analysis, Elsevier (2008), §2.
-/

public section

open Bundle FiberBundle MeasureTheory Riemannian.Tensor TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Operator

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

/-- The formal adjoint `∇*α = -tr_g ∇α` (`CovariantDerivative.formalAdjoint`) of a smooth
connection `∇` on `V`, built with a smooth connection `∇ᵀ` on the tangent bundle, as a real-linear
operator from the smooth sections of the bundle `Hom(TM, V)` of `V`-valued one-forms to the smooth
sections of `V`. -/
def smoothFormalAdjoint :
    Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ where
  toFun α := ⟨cov.formalAdjoint covT α, cov.contMDiff_formalAdjoint covT α.contMDiff⟩
  map_add' α β := ContMDiffSection.ext fun x ↦ by
    simpa using cov.formalAdjoint_add covT α.mdifferentiableAt β.mdifferentiableAt
  map_smul' c α := ContMDiffSection.ext fun x ↦ by simp

@[simp]
theorem coe_smoothFormalAdjoint
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    ⇑(cov.smoothFormalAdjoint covT α) = cov.formalAdjoint covT α :=
  (rfl)

theorem smoothFormalAdjoint_apply
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M) :
    cov.smoothFormalAdjoint covT α x = cov.formalAdjoint covT α x :=
  (rfl)

/-- **The Leibniz rule for `∇*`** on smooth one-forms: `∇*(f α) = f ∇*α - α(grad f)` for a smooth
function `f`. -/
theorem smoothFormalAdjoint_smul (f : C^∞⟮I, M; ℝ⟯)
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M) :
    cov.smoothFormalAdjoint covT (f • α) x =
      f x • cov.smoothFormalAdjoint covT α x - α x (TauCeti.Manifold.mgradient I f x) := by
  rw [smoothFormalAdjoint_apply, smoothFormalAdjoint_apply, ContMDiffSection.coe_smul_contMDiffMap,
    cov.formalAdjoint_smul covT (f.contMDiff.mdifferentiableAt (by simp)) α.mdifferentiableAt]

/-- **The rough Laplacian is the composite of the connection and its formal adjoint**:
`∇*∇ = ∇* ∘ ∇` as operators on the smooth sections of `V`. -/
theorem smoothRoughLaplacian_eq_smoothFormalAdjoint_comp :
    cov.smoothRoughLaplacian covT =
      cov.smoothFormalAdjoint covT ∘ₗ cov.smoothCovariantDerivative :=
  LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ by
    simp [roughLaplacian_eq_formalAdjoint cov covT σ.contMDiff]

/-- The formal adjoint `∇*` is a differential operator of order at most one: by the Leibniz rule
`∇*(f α) = f ∇*α - α(grad f)`, its commutator with multiplication by `f` is `α ↦ -α(grad f)`. -/
theorem smoothFormalAdjoint_mem_differentialOperators_one :
    cov.smoothFormalAdjoint covT ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ Cₛ^∞⟮I; F, V⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun a ↦
    mem_differentialOperators_zero_iff.2 fun b α ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, smoothFormalAdjoint_smul, smul_apply]
  module

/-- The formal adjoint `∇*` does not enlarge supports. -/
theorem tsupport_smoothFormalAdjoint_apply_subset
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    (cov.smoothFormalAdjoint covT α).tsupport ⊆ α.tsupport :=
  tsupport_differentialOperators_section_apply_subset
    (cov.smoothFormalAdjoint_mem_differentialOperators_one covT) α

/-- **The principal symbol of `∇*`.** The geometric principal symbol of the formal adjoint
`∇* : Γ(Hom(TM, V)) → Γ(V)` is `σ_geom(∇*)(ξ) α = -α(ξ^♯)`, where `ξ^♯` is the tangent vector
metric-dual to `ξ`. It does not depend on the connections. -/
@[simp]
theorem sectionPrincipalSymbol_smoothFormalAdjoint_apply [FiniteDimensional ℝ F] {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (A : TangentSpace I x →L[ℝ] V x) :
    sectionPrincipalSymbol I hx
        ⟨cov.smoothFormalAdjoint covT, cov.smoothFormalAdjoint_mem_differentialOperators_one covT⟩
        ξ A = -A (rieszDual x ξ) := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨α, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] F)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] V x) ∞ x A
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    smoothFormalAdjoint_smul, TauCeti.Manifold.mgradient_def]
  abel

end Operator

/-! ### The formal adjoint for the Hilbert–Schmidt metric -/

section FormalAdjoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instIsContinuousRiemannianBundleTangentSpaceFormalAdjointSection :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

namespace IsMetricCompatible

/-- **The formal adjoint of a connection.** For a metric connection `∇` on a Riemannian vector
bundle `V` over a Riemannian manifold without boundary, with the Levi-Civita connection on the
tangent bundle, `∇*` is a formal adjoint of `∇` for the Riemannian volume:
`∫ ⟪∇σ, α⟫ dV = ∫ ⟪σ, ∇*α⟫ dV` for smooth sections `σ` of `V` and smooth `V`-valued one-forms `α`,
one of them compactly supported. Here the one-forms carry the Hilbert–Schmidt inner product
induced by the metrics of `TM` and `V` (`TauCeti.hilbertSchmidtMetric`). -/
theorem isFormalAdjoint_smoothCovariantDerivative (hcov : cov.IsMetricCompatible) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
      cov.smoothCovariantDerivative).IsFormalAdjoint
      (cov.smoothFormalAdjoint (leviCivitaConnection I M) ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).symm.toLinearMap)
      (riemannianVolume I M) := by
  refine LinearMap.isFormalAdjoint_iff.2 fun σ α hσα ↦ ?_
  obtain ⟨α, rfl⟩ := (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    (hilbertSchmidtMetric I M F V)).surjective α
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    WithFiberMetric.contMDiffSectionEquiv_apply, WithFiberMetric.inner_toWithFiberMetric,
    coe_smoothCovariantDerivative, coe_smoothFormalAdjoint,
    ContMDiffSection.tsupport_def, EmbeddingLike.map_ne_zero_iff] at hσα ⊢
  -- The copy's inner product is the Hilbert–Schmidt pairing of `∇σ` and `α`.
  have hHS (x : M) : (hilbertSchmidtMetric I M F V).inner x (cov σ x) (α x) =
      (α x).hilbertSchmidtInner (cov σ x) := by
    rw [hilbertSchmidtMetric_inner, ContinuousLinearMap.hilbertSchmidtInner_comm]
  simp_rw [hHS, real_inner_comm _ (σ _)]
  rcases hσα with hσc | hαc
  · exact (hcov.integral_inner_formalAdjoint α.contMDiff σ.contMDiff hσc).symm
  · exact (hcov.integral_inner_formalAdjoint_of_isCompact_left α.contMDiff σ.contMDiff hαc).symm

omit [IsContinuousRiemannianBundle F V] in
/-- **The kernel of `∇*` is orthogonal to the range of `∇`.** For a metric connection `∇` on a
Riemannian vector bundle over a Riemannian manifold without boundary, a smooth one-form `α` with
`∇*α = 0` and a smooth section `σ`, one of them compactly supported, `∫ ⟪α, ∇σ⟫ dV = 0`. -/
theorem integral_hilbertSchmidtInner_eq_zero_of_smoothFormalAdjoint_eq_zero
    (hcov : cov.IsMetricCompatible)
    {α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯}
    (hα : cov.smoothFormalAdjoint (leviCivitaConnection I M) α = 0) (σ : Cₛ^∞⟮I; F, V⟯)
    (hc : IsCompact α.tsupport ∨ IsCompact σ.tsupport) :
    ∫ x, (α x).hilbertSchmidtInner (cov σ x) ∂riemannianVolume I M = 0 := by
  rw [α.tsupport_def, σ.tsupport_def] at hc
  have h : ∫ x, ⟪cov.formalAdjoint (leviCivitaConnection I M) α x, σ x⟫ ∂riemannianVolume I M =
      ∫ x, (α x).hilbertSchmidtInner (cov σ x) ∂riemannianVolume I M :=
    hc.elim (hcov.integral_inner_formalAdjoint_of_isCompact_left α.contMDiff σ.contMDiff)
      (hcov.integral_inner_formalAdjoint α.contMDiff σ.contMDiff)
  rw [← h, ← coe_smoothFormalAdjoint, hα]
  simp

/-- **The formal adjoint of a connection is `∇*`**: for a metric connection on a Riemannian
vector bundle over a Riemannian manifold without boundary, the formal adjoint of
`∇ : Γ(V) → Γ(T*M ⊗ V)`, for the Hilbert–Schmidt metric on `T*M ⊗ V` and the Riemannian volume,
is the negative metric trace `∇*` built with the Levi-Civita connection. -/
theorem formalAdjoint_smoothCovariantDerivative (hcov : cov.IsMetricCompatible) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
      cov.smoothCovariantDerivative).formalAdjoint (riemannianVolume I M) =
      cov.smoothFormalAdjoint (leviCivitaConnection I M) ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).symm.toLinearMap :=
  hcov.isFormalAdjoint_smoothCovariantDerivative.formalAdjoint_eq

/-- **The formal adjoint of `∇*` is `∇`**: for a metric connection on a Riemannian vector bundle
over a Riemannian manifold without boundary, the formal adjoint of `∇* : Γ(T*M ⊗ V) → Γ(V)`, for
the Hilbert–Schmidt metric on `T*M ⊗ V` and the Riemannian volume, is the connection `∇`. -/
theorem formalAdjoint_smoothFormalAdjoint (hcov : cov.IsMetricCompatible) :
    (cov.smoothFormalAdjoint (leviCivitaConnection I M) ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).symm.toLinearMap
      ).formalAdjoint (riemannianVolume I M) =
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
      cov.smoothCovariantDerivative :=
  hcov.isFormalAdjoint_smoothCovariantDerivative.symm.formalAdjoint_eq

/-- **The rough Laplacian is `∇^† ∇`.** For a metric connection `∇` on a Riemannian vector bundle
over a Riemannian manifold without boundary, the rough Laplacian `∇*∇ = -tr_g ∇²`, built with the
Levi-Civita connection, is the composite of `∇ : Γ(V) → Γ(T*M ⊗ V)` with its formal adjoint
`∇^†` for the Hilbert–Schmidt metric on `T*M ⊗ V` and the Riemannian volume. -/
theorem smoothRoughLaplacian_eq_formalAdjoint_comp (hcov : cov.IsMetricCompatible) :
    cov.smoothRoughLaplacian (leviCivitaConnection I M) =
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
        cov.smoothCovariantDerivative).formalAdjoint (riemannianVolume I M) ∘ₗ
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
        cov.smoothCovariantDerivative) := by
  rw [hcov.formalAdjoint_smoothCovariantDerivative,
    smoothRoughLaplacian_eq_smoothFormalAdjoint_comp]
  ext σ : 1
  simp

end IsMetricCompatible

end FormalAdjoint

/-! ### Ranges and kernels on a compact manifold -/

section Disjoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [I.Boundaryless] [CompactSpace M]

namespace IsMetricCompatible

/-- **The range of `∇` meets the kernel of `∇*` trivially.** For a metric connection `∇` on a
Riemannian vector bundle over a compact Riemannian manifold without boundary, `∇*∇σ = 0` forces
`∇σ = 0`, for `∇*` built with the Levi-Civita connection. -/
theorem disjoint_range_smoothCovariantDerivative_ker_smoothFormalAdjoint
    (hcov : cov.IsMetricCompatible) :
    Disjoint (LinearMap.range cov.smoothCovariantDerivative)
      (LinearMap.ker (cov.smoothFormalAdjoint (leviCivitaConnection I M))) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  -- The one-forms are read on the copy of `Hom(TM, V)` carrying the Hilbert–Schmidt metric.
  refine Submodule.disjoint_def.2 ?_
  rintro _ ⟨σ, rfl⟩ hσ
  simpa using Submodule.disjoint_def.1
    hcov.isFormalAdjoint_smoothCovariantDerivative.disjoint_range_ker _ ⟨σ, rfl⟩ (by simpa using hσ)

/-- **The range of `∇*` meets the kernel of `∇` trivially.** For a metric connection `∇` on a
Riemannian vector bundle over a compact Riemannian manifold without boundary, `∇∇*α = 0` forces
`∇*α = 0`, for `∇*` built with the Levi-Civita connection. -/
theorem disjoint_range_smoothFormalAdjoint_ker_smoothCovariantDerivative
    (hcov : cov.IsMetricCompatible) :
    Disjoint (LinearMap.range (cov.smoothFormalAdjoint (leviCivitaConnection I M)))
      (LinearMap.ker cov.smoothCovariantDerivative) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  refine Submodule.disjoint_def.2 ?_
  rintro _ ⟨α, rfl⟩ hα
  exact Submodule.disjoint_def.1
    hcov.isFormalAdjoint_smoothCovariantDerivative.symm.disjoint_range_ker _
    ⟨WithFiberMetric.contMDiffSectionEquiv _ α, by simp⟩ (by simpa using hα)

end IsMetricCompatible

end Disjoint

end CovariantDerivative
