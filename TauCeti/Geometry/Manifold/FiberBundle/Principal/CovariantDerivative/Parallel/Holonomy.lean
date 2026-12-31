/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Parallel

/-!
# Parallel sections of the adjoint bundle are the holonomy invariants

For the identification with holonomy invariants we assume a finite-dimensional boundaryless
group model.

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a connected
finite-dimensional base without boundary, let `𝔤` be the Lie algebra of `G`, and fix a point `x₀`
of the total space over `b₀`. The parallel sections of the adjoint bundle, the space
`H⁰_A(B; ad P) = ker (d_A : Ω⁰(B; ad P) → Ω¹(B; ad P))`, embed in `𝔤` by evaluation at `x₀`
(`TauCeti.PrincipalBundle.evalKerAdCovariantDeriv`,
`TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_injective`), and their values
are fixed by the adjoint action of every holonomy of `A` along a `C²` loop at `b₀`
(`IsConnectionForm.adjointContinuousLinearMap_holonomy_evalKerAdCovariantDeriv`, in the namespace
`TauCeti.PrincipalBundle`). This file proves the converse: every element of `𝔤` fixed by these
holonomies is the value at `x₀` of a parallel section. So evaluation at `x₀` identifies
`H⁰_A(B; ad P)` with the **holonomy invariants**

`𝔤^Hol = {v ∈ 𝔤 | Ad(h) v = v for every holonomy h based at x₀}`

(`TauCeti.PrincipalBundle.holonomyInvariants`,
`TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv`,
`TauCeti.PrincipalBundle.IsConnectionForm.kerAdCovariantDerivEquivHolonomyInvariants`), and
`dim H⁰_A(B; ad P) = dim 𝔤^Hol`
(`TauCeti.PrincipalBundle.IsConnectionForm.finrank_ker_adCovariantDeriv_eq`).

This is the Lie algebra counterpart of the identification of the stabilizer of `A` in the gauge
group with the centralizer of its holonomy
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`). The converse is the
case of the adjoint representation of the corresponding statement for the associated bundle of any
finite-dimensional representation
(`TauCeti.AssociatedBundle.exists_evalParallelSections_eq_iff`), read through the identification of
the tensorial zero-forms with the sections of `ad P`
(`TauCeti.AssociatedBundle.adTensorialZeroFormsEquivSection`).

For a flat connection the holonomies based at `x₀` are the values of its holonomy representation
`ρ` of the fundamental group `π₁(B, b₀)`, and `𝔤^Hol` is the degree-zero group cohomology
`H⁰(π₁(B, b₀); 𝔤_(Ad ρ))`: in degree zero, the de Rham cohomology of the deformation complex is the
group cohomology of the holonomy representation. The values at `x₀` of the parallel sections are
also the kernel of the coboundary `𝔤 → T_fr` of the framed deformation space
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.ker_coboundary`), where they appear as the image
of `H⁰_A(B; ad P)` under evaluation of all sections of `ad P` at `x₀`; this image is `𝔤^Hol`
(`TauCeti.PrincipalBundle.IsConnectionForm.map_evalAdTensorialForms_ker_adCovariantDeriv`). So the
quotient `𝔤 / ev(H⁰_A)` in the exact sequence `0 → 𝔤 / ev(H⁰_A) → T_fr → H¹_A → 0` is
`𝔤 / 𝔤^Hol`, which for a flat connection is the space of coboundaries `B¹(π₁(B, b₀); 𝔤_(Ad ρ))`.

## Main definitions

* `TauCeti.PrincipalBundle.holonomyInvariants A x₀`: the subspace of the Lie algebra fixed by the
  adjoint action of every holonomy of `A` based at `x₀`.
* `TauCeti.PrincipalBundle.IsConnectionForm.kerAdCovariantDerivEquivHolonomyInvariants`: evaluation
  at `x₀` as a linear isomorphism `H⁰_A(B; ad P) ≃ 𝔤^Hol`.

## Main results

* `TauCeti.PrincipalBundle.mem_holonomyInvariants_iff_forall_mulInvariantExp_smul_mem_centralizer`:
  the holonomy invariants are the elements `v` whose one-parameter group `exp(t v)` centralizes the
  holonomy.
* `TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv`: the values at `x₀` of
  the parallel sections of the adjoint bundle are exactly the holonomy invariants.
* `TauCeti.PrincipalBundle.IsConnectionForm.finrank_ker_adCovariantDeriv_eq`:
  `dim H⁰_A(B; ad P) = dim 𝔤^Hol`.
* `TauCeti.PrincipalBundle.IsConnectionForm.map_evalAdTensorialForms_ker_adCovariantDeriv`: the
  same image, as the values at `x₀` of the parallel sections among all sections of `ad P`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the Lie algebra
  `H⁰_A(ad P)` of the stabilizer and the centralizer of the holonomy).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (parallel sections of the adjoint bundle
  and the holonomy).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §§3–4 (parallel displacement of fibres and the holonomy group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.Lie (AdjointModule)
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### The holonomy invariants -/

variable (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
  (x₀ : ManifoldTotalSpace G P) in
/-- The **holonomy invariants** of a connection form `A` at a point `x₀` of the total space: the
subspace of the Lie algebra fixed by the adjoint action of every holonomy of `A` based at `x₀`
(`TauCeti.PrincipalBundle.holonomySet`). For a flat connection over a connected base it is the
space of invariants of the adjoint action of the holonomy representation of the fundamental
group. -/
def holonomyInvariants : Submodule ℝ (GroupLieAlgebra IG G) where
  carrier := {v | ∀ h ∈ holonomySet A x₀, Lie.adjointContinuousLinearMap (I := IG) h v = v}
  add_mem' hv hw h hh := by rw [map_add, hv h hh, hw h hh]
  zero_mem' _ _ := map_zero _
  smul_mem' r _ hv h hh := by rw [map_smul, hv h hh]

omit [PrincipalBundle G P] in
/-- An element of the Lie algebra is a holonomy invariant at `x₀` when the adjoint action of every
holonomy of `A` based at `x₀` fixes it. -/
@[simp]
theorem mem_holonomyInvariants {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x₀ : ManifoldTotalSpace G P} {v : GroupLieAlgebra IG G} :
    v ∈ holonomyInvariants A x₀ ↔
      ∀ h ∈ holonomySet A x₀, Lie.adjointContinuousLinearMap (I := IG) h v = v :=
  Iff.rfl

omit [PrincipalBundle G P] in
/-- **The holonomy invariants are the Lie algebra of the centralizer of the holonomy**: an element
`v` of the Lie algebra is fixed by the adjoint action of the holonomies of `A` at `x₀` exactly when
the one-parameter group `exp(t v)` commutes with them. -/
theorem mem_holonomyInvariants_iff_forall_mulInvariantExp_smul_mem_centralizer
    [FiniteDimensional ℝ EG]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : ManifoldTotalSpace G P}
    {v : GroupLieAlgebra IG G} :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    v ∈ holonomyInvariants A x₀ ↔
      ∀ t : ℝ, mulInvariantExp (I := IG) (t • v) ∈ Subgroup.centralizer (holonomySet A x₀) :=
  mem_holonomyInvariants.trans Lie.forall_mem_adjointContinuousLinearMap_apply_eq_self_iff

/-! ### Parallel sections with prescribed holonomy-invariant value -/

namespace IsConnectionForm

variable [FiniteDimensional ℝ EG] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- Evaluating a parallel section of the adjoint bundle at `x₀` as a section of the adjoint bundle
(`TauCeti.PrincipalBundle.evalAdTensorialForms`) gives its value as a parallel section
(`TauCeti.PrincipalBundle.evalKerAdCovariantDeriv`). -/
theorem evalAdTensorialForms_coe_eq_evalKerAdCovariantDeriv (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    evalAdTensorialForms IB IG x₀ (ξ : adTensorialForms G P IB IG 0) =
      evalKerAdCovariantDeriv hβ hA x₀ ξ :=
  (evalAdTensorialForms_apply x₀ _).trans (evalKerAdCovariantDeriv_apply hβ hA x₀ ξ).symm

/-- The value of a parallel section of the adjoint bundle at `x₀` is fixed by every holonomy
based at `x₀`. -/
theorem evalKerAdCovariantDeriv_mem_holonomyInvariants (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    evalKerAdCovariantDeriv hβ hA x₀ ξ ∈ holonomyInvariants A x₀ := by
  refine mem_holonomyInvariants.2 fun _ hh ↦ ?_
  obtain ⟨γ, s, t, -, -, -, rfl⟩ := mem_holonomySet.1 hh
  exact hA.adjointContinuousLinearMap_holonomy_evalKerAdCovariantDeriv ξ

variable [PreconnectedSpace B] [IB.Boundaryless] [FiniteDimensional ℝ EB]

/-- **Every holonomy invariant at `x₀` is the value at `x₀` of a parallel section of the adjoint
bundle**: the case of the adjoint representation of
`TauCeti.AssociatedBundle.exists_evalParallelSections_eq_iff`. -/
private theorem exists_evalKerAdCovariantDeriv_eq (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {v : GroupLieAlgebra IG G} (hv : v ∈ holonomyInvariants A x₀) :
    ∃ ξ : LinearMap.ker (adCovariantDeriv hβ hA), evalKerAdCovariantDeriv hβ hA x₀ ξ = v := by
  have := FiniteDimensional.completeSpace ℝ EB
  -- The holonomy group stabilizes `v` in the adjoint module, so `v` is the value of a parallel
  -- section `σ` of the associated bundle of the adjoint module.
  obtain ⟨σ, hσ⟩ := (AssociatedBundle.exists_evalParallelSections_eq_iff (𝕜 := ℝ) hA x₀
    (AdjointModule.of (I := IG) (G := G) v)).2 fun h hh ↦
      MulAction.mem_stabilizer_iff.2 ((AdjointModule.smul_of h v).trans
        (congrArg AdjointModule.of (mem_holonomyInvariants.1 hv h (hA.mem_holonomyGroup.1 hh))))
  -- Read `σ` as a tensorial zero-form `ξ`.
  obtain ⟨ξ, hξ⟩ := AssociatedBundle.adTensorialZeroFormsEquivSection.surjective
    (σ : Cₛ^∞⟮IB; AdjointModule IG G, AdjointBundle IG G P⟯)
  have hd : adCovariantDeriv hβ hA ξ = 0 := by
    have := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
      (F := AdjointModule IG G) hA ⊤
    refine AssociatedBundle.adTensorialOneFormsEquivSection.injective
      (Eq.trans ?_ (LinearEquiv.map_zero _).symm)
    rw [← AssociatedBundle.smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hA ξ, hξ]
    exact (AssociatedBundle.mem_parallelSections_iff_smoothCovariantDerivative_eq_zero hA).1
      σ.property
  refine ⟨⟨ξ, LinearMap.mem_ker.2 hd⟩, ?_⟩
  -- Compare the values of `ξ` and `σ` at `x₀`, a point `p` of the fibre over `b`.
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x₀
  rw [AssociatedBundle.evalParallelSections_apply, Homeomorph.symm_apply_apply,
    AssociatedBundle.sectionFunction_eq_iff, ← hξ,
    AssociatedBundle.adTensorialZeroFormsEquivSection_apply_eq_mk ξ p] at hσ
  exact (evalKerAdCovariantDeriv_apply hβ hA _ _).trans
    (AdjointModule.of.injective ((AssociatedBundle.mk_bijective p).injective hσ)).symm

/-- **The parallel sections of the adjoint bundle are the holonomy invariants.** Over a connected
finite-dimensional base without boundary, the values at a point `x₀` of the total space of the
parallel sections of the adjoint bundle are exactly the elements of the Lie algebra fixed by the
adjoint action of every holonomy of `A` along a `C²` loop based at the base point of `x₀`. -/
theorem range_evalKerAdCovariantDeriv (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    LinearMap.range (evalKerAdCovariantDeriv hβ hA x₀) = holonomyInvariants A x₀ := by
  ext v
  constructor
  · intro hv
    obtain ⟨ξ, rfl⟩ := LinearMap.mem_range.1 hv
    exact hA.evalKerAdCovariantDeriv_mem_holonomyInvariants hβ ξ
  · exact fun hv ↦ LinearMap.mem_range.2 (exists_evalKerAdCovariantDeriv_eq hβ hA hv)

/-- **Evaluation identifies `H⁰_A(B; ad P)` with the holonomy invariants.** Over a connected
finite-dimensional base without boundary, evaluation at a point `x₀` of the total space is a linear
isomorphism from the parallel sections of the adjoint bundle onto the elements of the Lie algebra
fixed by the adjoint action of every holonomy of `A` based at `x₀`. -/
def kerAdCovariantDerivEquivHolonomyInvariants (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) :
    LinearMap.ker (adCovariantDeriv hβ hA) ≃ₗ[ℝ] holonomyInvariants A x₀ :=
  (LinearEquiv.ofInjective _ (hA.evalKerAdCovariantDeriv_injective hβ x₀)).trans
    (LinearEquiv.ofEq _ _ (hA.range_evalKerAdCovariantDeriv hβ x₀))

/-- The isomorphism of `H⁰_A(B; ad P)` with the holonomy invariants is evaluation at `x₀`. -/
@[simp]
theorem kerAdCovariantDerivEquivHolonomyInvariants_apply (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    (hA.kerAdCovariantDerivEquivHolonomyInvariants hβ x₀ ξ : GroupLieAlgebra IG G) =
      evalKerAdCovariantDeriv hβ hA x₀ ξ := by
  simp only [kerAdCovariantDerivEquivHolonomyInvariants, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]

/-- **`dim H⁰_A(B; ad P) = dim 𝔤^Hol`**: over a connected finite-dimensional base without
boundary, the parallel sections of the adjoint bundle form a space of the dimension of the
subspace of the Lie algebra fixed by the adjoint action of the holonomies based at a point. -/
theorem finrank_ker_adCovariantDeriv_eq (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    Module.finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) =
      Module.finrank ℝ (holonomyInvariants A x₀) :=
  (hA.kerAdCovariantDerivEquivHolonomyInvariants hβ x₀).finrank_eq

/-- **The values at `x₀` of the parallel sections are the holonomy invariants**, written as the
image of `H⁰_A(B; ad P)` under evaluation at `x₀` of all sections of the adjoint bundle
(`TauCeti.PrincipalBundle.evalAdTensorialForms`), the form in which it is the kernel of the
coboundary of the framed deformation space
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.ker_coboundary`). -/
theorem map_evalAdTensorialForms_ker_adCovariantDeriv (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) :
    (LinearMap.ker (adCovariantDeriv hβ hA)).map (evalAdTensorialForms IB IG x₀) =
      holonomyInvariants A x₀ := by
  -- The image is the range of evaluation of all sections restricted to the parallel ones, which is
  -- evaluation of the parallel sections.
  have h : evalAdTensorialForms IB IG x₀ ∘ₗ (LinearMap.ker (adCovariantDeriv hβ hA)).subtype =
      evalKerAdCovariantDeriv hβ hA x₀ :=
    LinearMap.ext (hA.evalAdTensorialForms_coe_eq_evalKerAdCovariantDeriv hβ x₀)
  have hmap : (LinearMap.ker (adCovariantDeriv hβ hA)).map (evalAdTensorialForms IB IG x₀) =
      LinearMap.range
        (evalAdTensorialForms IB IG x₀ ∘ₗ (LinearMap.ker (adCovariantDeriv hβ hA)).subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  -- `𝔤` is the model space `EG`, so the chain is written with `Eq.trans` rather than `calc`.
  exact hmap.trans ((congrArg LinearMap.range h).trans (hA.range_evalKerAdCovariantDeriv hβ x₀))

end IsConnectionForm

end TauCeti.PrincipalBundle
