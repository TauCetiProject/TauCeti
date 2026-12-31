/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.OneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.Hodge
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Kuranishi

/-!
# Kuranishi's local model in the Coulomb slice

Let `∇` be a flat metric connection on a Riemannian vector bundle `V` over a compact Riemannian
manifold `M`, and let `Q` be a smooth fibrewise bilinear map from pairs of `V`-valued one-forms to
`V`-valued two-forms. This file describes the solutions near `0` of

`∇* α = 0`,  `d_∇ α + Q (α, α) = 0`,

following Kuranishi. If `V` is the adjoint bundle of a principal bundle, `∇` is induced by a flat
connection `Θ` and `Q (α, α) = ½ [α ∧ α]`, these are the flat connections `Θ + α` in Coulomb gauge
relative to `Θ`.

The linearized equations define the harmonic one-forms, a finite-dimensional space. The weaker
equations `∇* α = 0`, `d_∇* (d_∇ α + Q (α, α)) = 0` define the *thickening*
`CovariantDerivative.kuranishiThickening`. As `∇` is flat, they are equivalent to the single
elliptic equation

`(d_∇* d_∇ + ∇ ∇*) α + d_∇* (Q (α, α)) = 0`,

whose nonlinear term takes values in the range of the elliptic operator. Hence a local analytic
diffeomorphism of the Sobolev space `H^s`, `s > dim M / 2`, tangent to the identity, carries the
thickening to the space of harmonic one-forms: the thickening is smooth, of dimension `dim ℋ¹`. The
original equations are finitely many further equations on it when `ker d_∇*` is finite-dimensional
on two-forms, as over a surface.

## Main definitions

* `CovariantDerivative.kuranishiThickening`: the smooth `α` with `∇* α = 0` and
  `d_∇* (d_∇ α + Q (α, α)) = 0`.
* `CovariantDerivative.kuranishiOperator`: the operator
  `α ↦ (d_∇* d_∇ + ∇ ∇*) α + d_∇* (Q (α, α))`, whose zeros form the thickening.

## Main results

* `CovariantDerivative.IsMetricCompatible.exists_openPartialHomeomorph_preimage_harmonicOneForms`:
  Kuranishi's chart, which straightens the thickening onto the harmonic one-forms and commutes with
  the bundle maps with which Kuranishi's operator commutes.
* `IsMetricCompatible.smoothFormalAdjoint_eq_zero_and_smoothExteriorCovDeriv_add_eq_zero_iff`:
  the solutions of `∇* α = 0` and `d_∇ α + Q (α, α) = 0` are the elements of the thickening for
  which `Q (α, α)` is orthogonal to `ker d_∇*`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Kuranishi models for moduli spaces of connections).
-/

public section

noncomputable section

open Bundle Module MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

/-! ### The thickening -/

section Thickening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (Q : Cₛ^∞⟮I; (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) →L[ℝ] E [⋀^Fin 2]→L[ℝ] F,
    fun x : M ↦ (TangentSpace I x →L[ℝ] V x) →L[ℝ] (TangentSpace I x →L[ℝ] V x) →L[ℝ]
      TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯)
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

/-- **The thickening in the Coulomb slice** of the solutions of `d_∇ α + Q (α, α) = 0`: the smooth
`V`-valued one-forms `α` with `∇* α = 0` which solve only the projected equation
`d_∇* (d_∇ α + Q (α, α)) = 0`. For a flat metric connection `∇` on a compact Riemannian manifold,
with `covT` the Levi-Civita connection, it is near `0` parametrized by the finite-dimensional space
of harmonic one-forms, see
`IsMetricCompatible.exists_openPartialHomeomorph_preimage_harmonicOneForms`. -/
def kuranishiThickening : Set Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ :=
  {α | cov.smoothFormalAdjoint covT α = 0 ∧ cov.smoothExteriorCodifferential covT
    (cov.smoothExteriorCovDeriv α + (Q.clmApply α).clmApply α) = 0}

variable {cov covT Q} in
@[simp]
theorem mem_kuranishiThickening
    {α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯} :
    α ∈ cov.kuranishiThickening Q covT ↔ cov.smoothFormalAdjoint covT α = 0 ∧
      cov.smoothExteriorCodifferential covT
        (cov.smoothExteriorCovDeriv α + (Q.clmApply α).clmApply α) = 0 :=
  .rfl

/-- **Kuranishi's operator** `α ↦ (d_∇* d_∇ + ∇ ∇*) α + d_∇* (Q (α, α))` on smooth `V`-valued
one-forms. For a flat metric connection `∇` on a compact Riemannian manifold, with `covT` the
Levi-Civita connection, its zeros are the elements of the thickening, see
`IsMetricCompatible.kuranishiOperator_eq_zero_iff`. -/
def kuranishiOperator (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ :=
  cov.smoothOneFormLaplacian covT α +
    cov.smoothExteriorCodifferential covT ((Q.clmApply α).clmApply α)

/-- The value of Kuranishi's operator: `(d_∇* d_∇ + ∇ ∇*) α + d_∇* (Q (α, α))`. -/
theorem kuranishiOperator_apply
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    cov.kuranishiOperator Q covT α = cov.smoothOneFormLaplacian covT α +
      cov.smoothExteriorCodifferential covT ((Q.clmApply α).clmApply α) :=
  (rfl)

/-- Kuranishi's operator is `d_∇* (d_∇ α + Q (α, α)) + ∇ (∇* α)`. -/
theorem kuranishiOperator_eq_add_smoothCovariantDerivative
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    cov.kuranishiOperator Q covT α =
      cov.smoothExteriorCodifferential covT
          (cov.smoothExteriorCovDeriv α + (Q.clmApply α).clmApply α) +
        cov.smoothCovariantDerivative (cov.smoothFormalAdjoint covT α) := by
  rw [kuranishiOperator_apply, smoothOneFormLaplacian_def, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, map_add, add_right_comm]

end Thickening

/-! ### The zero locus -/

section ZeroLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (Q : Cₛ^∞⟮I; (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) →L[ℝ] E [⋀^Fin 2]→L[ℝ] F,
    fun x : M ↦ (TangentSpace I x →L[ℝ] V x) →L[ℝ] (TangentSpace I x →L[ℝ] V x) →L[ℝ]
      TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The zero locus in the thickening.** A one-form `α` solves `∇* α = 0` and
`d_∇ α + Q (α, α) = 0` if and only if it lies in the thickening and `Q (α, α)` is `L²`-orthogonal to
all two-forms `η` with `d_∇* η = 0`. On an oriented surface these `η` are the Hodge duals of the
parallel sections of `V`, so that finitely many equations cut the solutions out of the thickening.
-/
theorem IsMetricCompatible.smoothFormalAdjoint_eq_zero_and_smoothExteriorCovDeriv_add_eq_zero_iff
    [MeasurableSpace M] [BorelSpace M] (hcov : cov.IsMetricCompatible)
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    cov.smoothFormalAdjoint (leviCivitaConnection I M) α = 0 ∧
        cov.smoothExteriorCovDeriv α + (Q.clmApply α).clmApply α = 0 ↔
      α ∈ cov.kuranishiThickening Q (leviCivitaConnection I M) ∧
        ∀ η, cov.smoothExteriorCodifferential (leviCivitaConnection I M) η = 0 →
          ∫ x, valuedFormInner (TangentSpace I x) (V x) 2 (η x) ((Q.clmApply α).clmApply α x)
            ∂riemannianVolume I M = 0 := by
  rw [mem_kuranishiThickening, and_assoc]
  refine and_congr_right fun _ ↦ ⟨fun hF ↦ ?_, fun h ↦
    (hcov.smoothExteriorCovDeriv_add_eq_zero_iff h.1).2 h.2⟩
  have hd := (congrArg (cov.smoothExteriorCodifferential (leviCivitaConnection I M)) hF).trans
    (map_zero _)
  exact ⟨hd, (hcov.smoothExteriorCovDeriv_add_eq_zero_iff hd).1 hF⟩

/-- **Kuranishi's equation.** For a flat metric connection the zeros of Kuranishi's operator are the
elements of the thickening. -/
theorem IsMetricCompatible.kuranishiOperator_eq_zero_iff (hcov : cov.IsMetricCompatible)
    (hflat : ∀ x, cov.curvatureTensor x = 0)
    {α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯} :
    cov.kuranishiOperator Q (leviCivitaConnection I M) α = 0 ↔
      α ∈ cov.kuranishiThickening Q (leviCivitaConnection I M) := by
  rw [kuranishiOperator_apply,
    hcov.smoothOneFormLaplacian_add_smoothExteriorCodifferential_eq_zero_iff hflat,
    mem_kuranishiThickening]

end ZeroLocus

/-! ### The chart -/

variable {κ : Type*} [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V}
  [ContMDiffCovariantDerivative cov ∞]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
    (CoordinateSpace n →L[ℝ] F) →L[ℝ] (CoordinateSpace n →L[ℝ] F) →L[ℝ]
      CoordinateSpace n [⋀^Fin 2]→L[ℝ] F,
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
        TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] V x⟯)
  {s : ℝ}

/-- Two smooth coclosed one-forms whose difference is `(d_∇* d_∇ + ∇ ∇*) u` for some `u` of class
`H^(s + 2)` differ by a coexact one-form `d_∇* ζ` with `ζ` smooth. -/
private theorem IsMetricCompatible.exists_eq_add_smoothExteriorCodifferential
    (hcov : cov.IsMetricCompatible) (hflat : ∀ x, cov.curvatureTensor x = 0)
    {α γ : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯}
    (hγ : cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) γ = 0)
    (hα : cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) α = 0)
    (h : B.ofContMDiffSection s γ - B.ofContMDiffSection s α ∈
      (B.sobolevDifferentialOperatorCLM B
        (cov.smoothOneFormLaplacian_mem_differentialOperators_two (leviCivitaConnection I₀ M))
        (le_refl (s + (2 : ℕ)))).range) :
    ∃ ζ, γ = α + cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M) ζ := by
  obtain ⟨u, hu⟩ := h
  rw [← map_sub] at hu
  -- By elliptic regularity `u` is a smooth section `σ`.
  obtain ⟨σ, -, hσ⟩ := (cov.isSectionLaplaceType_smoothOneFormLaplacian
    (leviCivitaConnection I₀ M)).isSectionElliptic.exists_ofContMDiffSection_eq B B _ hu
  have hσ' : cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M)
      (cov.smoothExteriorCovDeriv σ) + cov.smoothCovariantDerivative
        (cov.smoothFormalAdjoint (leviCivitaConnection I₀ M) σ) = γ - α := by
    rw [← hσ, smoothOneFormLaplacian_apply]
  -- As `γ - α = d_∇* d_∇ σ + ∇ ∇* σ` is coclosed and `∇` is flat, `∇ ∇* σ` vanishes.
  have h0 := hcov.smoothCovariantDerivative_eq_zero_of_smoothFormalAdjoint_add_eq_zero hflat
    (by rw [hσ', map_sub, hγ, hα, sub_zero])
  rw [h0, add_zero] at hσ'
  exact ⟨cov.smoothExteriorCovDeriv σ, by rw [hσ', add_sub_cancel]⟩

/-- If a harmonic one-form of class `H^s` differs from a point `α` of the thickening by an element
of the range of the Laplacian, then it is `α + d_∇* ζ` for a smooth two-form `ζ`. -/
private theorem IsMetricCompatible.exists_eq_ofContMDiffSection_add
    (hcov : cov.IsMetricCompatible) (hflat : ∀ x, cov.curvatureTensor x = 0)
    {α : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] F, fun x : M ↦ TangentSpace I₀ x →L[ℝ] V x⟯}
    (hα : α ∈ cov.kuranishiThickening Q (leviCivitaConnection I₀ M)) {a : B.sobolevSpace s}
    (ha : a ∈ (cov.harmonicOneForms (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s))
    (h : a - B.ofContMDiffSection s α ∈
      (B.sobolevDifferentialOperatorCLM B
        (cov.smoothOneFormLaplacian_mem_differentialOperators_two (leviCivitaConnection I₀ M))
        (le_refl (s + (2 : ℕ)))).range) :
    ∃ ζ, a = B.ofContMDiffSection s
      (α + cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M) ζ) := by
  obtain ⟨γ, hγ, rfl⟩ := ha
  obtain ⟨ζ, rfl⟩ := hcov.exists_eq_add_smoothExteriorCodifferential B hflat
    (mem_harmonicOneForms.1 hγ).1 (mem_kuranishiThickening.1 hα).1 h
  exact ⟨ζ, rfl⟩

/-- A map `φ` for which `φ a` is in the kernel of the Laplacian exactly when `a` is a smooth zero of
Kuranishi's operator pulls the harmonic one-forms back to the thickening. -/
private theorem IsMetricCompatible.preimage_harmonicOneForms_eq
    (hcov : cov.IsMetricCompatible) (hflat : ∀ x, cov.curvatureTensor x = 0)
    {φ : B.sobolevSpace s → B.sobolevSpace s}
    (hφ : ∀ a, φ a ∈ (LinearMap.ker (cov.smoothOneFormLaplacian (leviCivitaConnection I₀ M))).map
        (B.ofContMDiffSection s) ↔
      ∃ α, B.ofContMDiffSection s α = a ∧ cov.smoothOneFormLaplacian (leviCivitaConnection I₀ M) α +
        cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M)
          ((Q.clmApply α).clmApply α) = 0) :
    φ ⁻¹' ((cov.harmonicOneForms (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s)) =
      B.ofContMDiffSection s '' cov.kuranishiThickening Q (leviCivitaConnection I₀ M) := by
  refine Set.ext fun a ↦ ?_
  rw [Set.mem_preimage, SetLike.mem_coe, ← hcov.ker_smoothOneFormLaplacian, hφ, Set.mem_image]
  refine exists_congr fun α ↦ and_comm.trans (and_congr_left fun _ ↦ ?_)
  rw [← hcov.kuranishiOperator_eq_zero_iff Q hflat, kuranishiOperator_apply]

/-- **Kuranishi's chart in the Coulomb slice.** Let `∇` be a flat metric connection on a Riemannian
vector bundle `V` over a compact Riemannian manifold `M` and `Q` a smooth fibrewise bilinear map
from pairs of `V`-valued one-forms to `V`-valued two-forms, and let `dim M < 2 s`. There is a local
homeomorphism `φ` of the space of `V`-valued one-forms of class `H^s` at `0`, analytic with analytic
inverse and tangent to the identity, for which the preimage of the harmonic one-forms is the
thickening `kuranishiThickening`. On the thickening it moves points by coexact forms `d_∇* ζ` with
`ζ` smooth, so that it is the harmonic projection there. So the thickening is, near `0`, an analytic
submanifold of the one-forms of class `H^s`, modelled on the finite-dimensional space of harmonic
one-forms (`finiteDimensional_harmonicOneForms`), which is its tangent space at `0`. It consists of
smooth one-forms. The map `φ` commutes with the action on `H^s` of every smooth bundle endomorphism
of `Hom(TM, V)` with which Kuranishi's operator commutes, such as those induced by the parallel
automorphisms of `V` which preserve `Q`. -/
theorem IsMetricCompatible.exists_openPartialHomeomorph_preimage_harmonicOneForms
    (hcov : cov.IsMetricCompatible) (hflat : ∀ x, cov.curvatureTensor x = 0)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    ∃ φ : OpenPartialHomeomorph (B.sobolevSpace s) (B.sobolevSpace s),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ (B.sobolevSpace s)) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧
      (∀ τ : Cₛ^∞⟮I₀; (CoordinateSpace n →L[ℝ] F) →L[ℝ] CoordinateSpace n →L[ℝ] F,
          fun x : M ↦ (TangentSpace I₀ x →L[ℝ] V x) →L[ℝ] TangentSpace I₀ x →L[ℝ] V x⟯,
        (∀ α, cov.kuranishiOperator Q (leviCivitaConnection I₀ M) (τ.clmApply α) =
          τ.clmApply (cov.kuranishiOperator Q (leviCivitaConnection I₀ M) α)) →
        ∀ a, φ (B.sobolevMapCLM B τ.contMDiff s a) = B.sobolevMapCLM B τ.contMDiff s (φ a)) ∧
      φ ⁻¹' ((cov.harmonicOneForms (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s)) =
        B.ofContMDiffSection s '' cov.kuranishiThickening Q (leviCivitaConnection I₀ M) ∧
      ∀ α ∈ cov.kuranishiThickening Q (leviCivitaConnection I₀ M),
        ∃ ζ, φ (B.ofContMDiffSection s α) = B.ofContMDiffSection s
          (α + cov.smoothExteriorCodifferential (leviCivitaConnection I₀ M) ζ) := by
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφr, hφτ, hφk⟩ :=
    (cov.isSectionLaplaceType_smoothOneFormLaplacian
      (leviCivitaConnection I₀ M)).isSectionElliptic.exists_openPartialHomeomorph_add_bilin B
      (cov.smoothExteriorCodifferential_mem_differentialOperators_one (leviCivitaConnection I₀ M))
      Q one_lt_two hs hcov.isCompl_range_ker_smoothOneFormLaplacian
      hcov.range_smoothExteriorCodifferential_le_range_smoothOneFormLaplacian
  have hpre := hcov.preimage_harmonicOneForms_eq B Q hflat hφk
  refine ⟨φ, h0, hφ0, hφ', hφ, hφs, fun τ hτ ↦ hφτ τ fun α ↦ ?_, hpre, fun α hα ↦
    hcov.exists_eq_ofContMDiffSection_add B Q hflat hα (hpre.ge ⟨α, hα, rfl⟩) (hφr _)⟩
  simpa only [kuranishiOperator_apply] using hτ α

end CovariantDerivative
