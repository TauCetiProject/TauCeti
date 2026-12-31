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
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`). The parallel section
with value `v` at `x₀` is the horizontal extension
(`TauCeti.PrincipalBundle.horizontalExtension`) of the map `k ↦ Ad(k⁻¹) v`, which takes the value
`Ad(k⁻¹) v` at `z · k` for every parallel transport `z` of `x₀`. This map is invariant under left
multiplication by the holonomies at `x₀` because they fix `v`, so its horizontal extension is a
smooth equivariant map `P → 𝔤`, a section of `ad P`, with derivative zero on horizontal vectors,
hence parallel (`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCovariantDeriv_eq_zero_iff`).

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
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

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
    [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : ManifoldTotalSpace G P}
    {v : GroupLieAlgebra IG G} :
    v ∈ holonomyInvariants A x₀ ↔
      ∀ t : ℝ, mulInvariantExp (I := IG) (t • v) ∈ Subgroup.centralizer (holonomySet A x₀) := by
  have h (g : G) : Lie.adjointContinuousLinearMap (I := IG) g v = v ↔
      ∀ t : ℝ, mulInvariantExp (I := IG) (t • v) * g = g * mulInvariantExp (I := IG) (t • v) := by
    rw [← Lie.adjointRepresentation_apply (𝕜 := ℝ), ← Representation.mem_stabilizer,
      Lie.stabilizer_adjointRepresentation_eq_centralizer, Subgroup.mem_centralizer_iff,
      Set.forall_mem_range]
  simp only [mem_holonomyInvariants, Subgroup.mem_centralizer_iff, h]
  exact ⟨fun H t g hg ↦ (H g hg t).symm, fun H g hg t ↦ (H t g hg).symm⟩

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
bundle**: the horizontal extension of the map `k ↦ Ad(k⁻¹) v`. -/
private theorem exists_evalKerAdCovariantDeriv_eq (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {v : GroupLieAlgebra IG G} (hv : v ∈ holonomyInvariants A x₀) :
    ∃ ξ : LinearMap.ker (adCovariantDeriv hβ hA), evalKerAdCovariantDeriv hβ hA x₀ ξ = v := by
  set c : G → EG := fun k ↦ Lie.adjointContinuousLinearMap (I := IG) k⁻¹ v with hcdef
  -- `c` is invariant under left multiplication by the holonomies, which fix `v`.
  have hc : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k := fun h hh k ↦ by
    have hv' : Lie.adjointContinuousLinearMap (I := IG) h⁻¹ v = v := by
      conv_lhs => rw [← mem_holonomyInvariants.1 hv h hh]
      exact Lie.adjointContinuousLinearMap_inv_adjointContinuousLinearMap h v
    simp only [hcdef]
    rw [mul_inv_rev, Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply, hv']
  have hcs : ContMDiff IG 𝓘(ℝ, EG) ∞ c :=
    (Lie.contMDiff_adjointContinuousLinearMap.comp contMDiff_id.inv).clm_apply contMDiff_const
  -- Its horizontal extension is a smooth section of the adjoint bundle.
  set F : C^∞⟮IB.prod IG, ManifoldTotalSpace G P; 𝓘(ℝ, EG), EG⟯ :=
    ⟨horizontalExtension A x₀ c, hA.contMDiff_horizontalExtension hc le_rfl hcs⟩ with hF
  have hξ (y : ManifoldTotalSpace G P) (w : Fin 0 → TangentSpace (IB.prod IG) y) :
      (SmoothForm.ofFunction F : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y w =
        horizontalExtension A x₀ c y := by
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, hF, ContMDiffMap.coeFn_mk]
  have hten : IsAdTensorialForm
      (SmoothForm.ofFunction F : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) :=
    ⟨fun _ _ i _ ↦ i.elim0, fun g y w ↦ by
      rw [hξ, hξ]
      exact horizontalExtension_op_smul (c := c)
        (fun h u ↦ Lie.adjointContinuousLinearMap (I := IG) h⁻¹ u)
        (fun k h ↦ by
          simp only [hcdef]
          rw [mul_inv_rev, Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply])
        y g⟩
  -- It is constant along horizontal vectors, hence parallel.
  have hd : gaugeCovariantDeriv β A (SmoothForm.ofFunction F) = 0 :=
    (hA.gaugeCovariantDeriv_eq_zero_iff hβ hten).2 fun y w hw ↦ by
      rw [SmoothForm.ofFunction_apply_zero, hF, ContMDiffMap.coeFn_mk]
      exact hA.mfderiv_horizontalExtension_apply_eq_zero hc BoundarylessManifold.isInteriorPoint hw
  refine ⟨⟨⟨_, mem_adTensorialForms.2 hten⟩, (mem_ker_adCovariantDeriv_iff hβ hA).2 hd⟩, ?_⟩
  rw [evalKerAdCovariantDeriv_apply, hξ, horizontalExtension_self hc]
  simp only [hcdef, inv_one, Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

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
