/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Parallel sections of a flat connection are the invariants of its holonomy representation

Let `A` be a flat connection form on a smooth principal `G`-bundle `P → B` over a connected
finite-dimensional base without boundary, with Lie algebra `𝔤`, and fix a point `x₀` of the total
space over `b`. Its holonomy representation `ρ : π₁(B, b) →* G`
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy`) is defined on homotopy classes of
continuous loops, through the covering of the base by the total space with the leaf topology of
`A`. Composed with the adjoint representation it makes `𝔤` a representation `𝔤_(Ad ρ)` of the
fundamental group. This file proves that evaluation at `x₀` identifies the parallel sections of the
adjoint bundle, the space `H⁰_A(B; ad P) = ker (d_A : Ω⁰(B; ad P) → Ω¹(B; ad P))`, with the
invariants of this representation, the degree-zero group cohomology `H⁰(π₁(B, b); 𝔤_(Ad ρ))`:

`H⁰_A(B; ad P) ≃ 𝔤^(Ad ρ)`

(`TauCeti.PrincipalBundle.IsConnectionForm.kerAdCovariantDerivEquivInvariants`). This is the
comparison of the de Rham cohomology of the deformation complex of a flat connection with the
group cohomology of its holonomy representation, in degree zero.

Evaluation at `x₀` already identifies `H⁰_A(B; ad P)` with the holonomy invariants
(`TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv`), the elements of `𝔤`
fixed by the adjoint action of the holonomies along `C²` loops
(`TauCeti.PrincipalBundle.holonomyInvariants`). So it suffices to compare the two ways of fixing
`𝔤`, by the holonomies of `C²` loops and by the holonomy representation of the classes of all
continuous loops.

* **`C²` holonomies are values of the holonomy representation.** A `C²` loop from time `s` to
  time `t`, reparametrized affinely to `[0, 1]`, is a continuous loop whose class the holonomy
  representation sends to the holonomy of the `C²` loop
  (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomySet_subset_range_holonomy`).
* **Parallel sections are locally constant on the leaves.** On the image of a horizontal local
  section `s` over an open set `U`, a parallel section `ξ` has zero derivative along `ds`, so
  `ξ ∘ s` is locally constant; these images form a basis of the leaf topology of a flat
  connection, so `ξ` is locally constant for the leaf topology
  (`WithHorizontalLeafTopology.isLocallyConstant_apply_of_gaugeCovariantDeriv_eq_zero`, in the
  namespace `TauCeti.PrincipalBundle`).
* **Parallel sections are invariant under the holonomy representation.** The lift through `x₀` of a
  continuous loop is continuous for the leaf topology and ends at `x₀ · ρ(γ)`, so
  `ξ(x₀) = ξ(x₀ · ρ(γ)) = Ad(ρ(γ)⁻¹) ξ(x₀)`
  (`TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_mem_invariants`). No `C²`
  representative of the loop is needed.

Together, the holonomy invariants are exactly the invariants of `𝔤_(Ad ρ)`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomyInvariants_eq_invariants`), and
`dim H⁰_A(B; ad P) = dim 𝔤^(Ad ρ)`
(`TauCeti.PrincipalBundle.IsConnectionForm.finrank_ker_adCovariantDeriv_eq_finrank_invariants`).

## Main results

* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomySet_subset_range_holonomy`: every
  holonomy of a `C²` loop is a value of the holonomy representation.
* `TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_mem_invariants`: the value at
  `x₀` of a parallel section is an invariant of `𝔤_(Ad ρ)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomyInvariants_eq_invariants`: the holonomy
  invariants of a flat connection are the invariants of `𝔤_(Ad ρ)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv_eq_invariants`: the
  values at `x₀` of the parallel sections of the adjoint bundle are the invariants of `𝔤_(Ad ρ)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.kerAdCovariantDerivEquivInvariants`: evaluation at
  `x₀` as a linear isomorphism `H⁰_A(B; ad P) ≃ 𝔤^(Ad ρ)`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the deformation complex of a flat
  connection and the cohomology of the fundamental group with coefficients in `𝔤_(Ad ρ)`).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), 737–756, §1 (the de Rham and group cohomology of `𝔤_(Ad ρ)` in low degrees).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set Topology
open scoped ContDiff Manifold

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
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace WithHorizontalLeafTopology

/-! ### `C²` holonomies are values of the holonomy representation -/

section Comparison

variable [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G]

/-- **Every holonomy of a `C²` loop is a value of the holonomy representation.** The holonomy of
`A` along a `C²` loop `γ` from time `s` to time `t`, based at `x₀`, is the image under the holonomy
representation of the class of the continuous loop `τ ↦ γ (s + τ (t - s))`, `τ ∈ [0, 1]`. -/
theorem holonomySet_subset_range_holonomy (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    holonomySet A x₀ ⊆ range (holonomy hp x₀ hx₀) := by
  intro _ hh
  obtain ⟨γ, s, t, hγ, hs, hts, rfl⟩ := mem_holonomySet.1 hh
  -- Reparametrize `γ` affinely so that it runs over `[0, 1]`.
  set φ : ℝ → ℝ := fun τ ↦ s + τ * (t - s) with hφ
  have hφs : ContDiff ℝ 2 φ := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 (γ ∘ φ) := hγ.comp hφs.contMDiff
  have h₀ : φ 0 = s := by simp [hφ]
  have h₁ : φ 1 = t := by simp [hφ]
  let c : Path b b :=
    { toFun := fun τ ↦ γ (φ τ)
      continuous_toFun := hc.continuous.comp continuous_subtypeVal
      source' := by simp [h₀, hs, hx₀]
      target' := by simp [h₁, hts, hs, hx₀] }
  refine ⟨FundamentalGroup.fromPath (.mk c), ?_⟩
  rw [holonomy_fromPath_eq_principalBundle_holonomy hA hp hx₀ hc fun _ ↦ rfl,
    hA.holonomy_comp hγ hφs (by rw [h₀, hs]), h₀, h₁]

end Comparison

/-! ### Parallel sections are locally constant on the leaves -/

section Flat

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]

/-- **A parallel section is locally constant on the leaves of a flat connection**: for a flat
connection form `A` and a zero-form `ξ` with `d_A ξ = 0`, the map `ξ` is locally constant on the
total space with the leaf topology of `A`. On the image of a horizontal local section `s`, the
derivative of `ξ ∘ s` is `dξ` on the horizontal vectors `ds(v)`, which vanishes. -/
theorem isLocallyConstant_apply_of_gaugeCovariantDeriv_eq_zero
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hd : gaugeCovariantDeriv β A ξ = 0) :
    IsLocallyConstant fun x : WithHorizontalLeafTopology A ↦ ξ.val x.toTotalSpace 0 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  obtain ⟨s, U, hU, hs, b, hbU, rfl⟩ := exists_isHorizontalSectionOn_mem_image_mk hβ hA hF x
  have hξ : MDifferentiable (IB.prod IG) 𝓘(ℝ, EG) fun y ↦ ξ.val y 0 :=
    ξ.contMDiff_apply_zero.mdifferentiable (by simp)
  -- `ξ ∘ s` has zero derivative on `U`, so it is constant near `b`.
  have hconst : (fun c ↦ ξ.val (s c) 0) =ᶠ[𝓝 b] fun _ ↦ ξ.val (s b) 0 := by
    refine MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero
      (fun c hc ↦ ((hξ (s c)).comp c (hs.mdifferentiableAt hU hc)).mdifferentiableWithinAt) hU
      (fun c hc ↦ ?_) hbU
    ext v
    rw [mfderiv_comp_apply c (hξ (s c)) (hs.mdifferentiableAt hU hc)]
    exact mfderiv_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero hd (hs.mfderiv_mem c hc v)
  obtain ⟨V, hVc, hV, hbV⟩ := mem_nhds_iff.1 (inter_mem hconst (hU.mem_nhds hbU))
  filter_upwards [(isOpen_image_mk (hs.mono fun c hc ↦ (hVc hc).2) hV).mem_nhds ⟨b, hbV, rfl⟩]
  rintro _ ⟨c, hc, rfl⟩
  exact (hVc hc).1

end Flat

end WithHorizontalLeafTopology

/-! ### The parallel sections are the invariants of `𝔤_(Ad ρ)` -/

namespace IsConnectionForm

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- **A parallel section is invariant under the holonomy representation**: for a flat connection
form `A`, a parallel section `ξ` of the adjoint bundle and a point `x₀` over `b`, the value `ξ(x₀)`
is fixed by the adjoint action of the holonomy `ρ(γ)` of every class `γ ∈ π₁(B, b)`. The lift
through `x₀` of a loop representing `γ` ends at `x₀ · ρ(γ)`, and `ξ` is constant along it, being
locally constant for the leaf topology. -/
theorem evalKerAdCovariantDeriv_mem_invariants (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    evalKerAdCovariantDeriv hβ hA x₀ ξ ∈
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) := by
  set η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0 :=
    ((ξ : adTensorialForms G P IB IG 0) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)
  have hη : IsAdTensorialForm η :=
    mem_adTensorialForms.mp (ξ : adTensorialForms G P IB IG 0).property
  have hd : gaugeCovariantDeriv β A η = 0 := (mem_ker_adCovariantDeriv_iff hβ hA).mp ξ.property
  refine (Representation.mem_invariants _ _).2 fun γ ↦ ?_
  rw [MonoidHom.comp_apply, Lie.adjointRepresentation_apply, evalKerAdCovariantDeriv_apply]
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  -- `FundamentalGroup.fromPath` and `FundamentalGroup.toPath` are inverse by definition, and
  -- Mathlib states no lemma for it, so `rw` closes the goal `γ = fromPath (toPath γ)` by `rfl`.
  have hγ : γ = FundamentalGroup.fromPath (.mk c) := by rw [hc]
  have hc₀ :
      c.toContinuousMap 0 = WithHorizontalLeafTopology.proj (⟨x₀⟩ : WithHorizontalLeafTopology A) :=
    by simp [hx₀]
  -- The lift of `c` through `x₀` ends at `x₀ · ρ(γ)`.
  have hΓ₁ : hp.isCoveringMap.liftPath c.toContinuousMap ⟨x₀⟩ hc₀ 1 =
      ⟨op (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ γ) • x₀⟩ :=
    (WithHorizontalLeafTopology.holonomy_eq_iff hp hx₀ (hp.isCoveringMap.liftPath_lifts _ _ hc₀)
      (hp.isCoveringMap.liftPath_zero _ _ hc₀)).1 (hγ ▸ rfl)
  -- Along the lift, `ξ` is constant.
  have hconst : η.val (hp.isCoveringMap.liftPath c.toContinuousMap ⟨x₀⟩ hc₀ 1).toTotalSpace 0 =
      η.val (hp.isCoveringMap.liftPath c.toContinuousMap ⟨x₀⟩ hc₀ 0).toTotalSpace 0 :=
    ((WithHorizontalLeafTopology.isLocallyConstant_apply_of_gaugeCovariantDeriv_eq_zero hβ hA hF
      hd).comp_continuous (ContinuousMap.continuous _)).apply_eq_of_preconnectedSpace 1 0
  rw [hΓ₁, hp.isCoveringMap.liftPath_zero, hη.apply_op_smul_zero] at hconst
  conv_lhs => rw [← hconst]
  exact Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv _ _

variable [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G]

include hβ in
/-- **The holonomy invariants of a flat connection are the invariants of `𝔤_(Ad ρ)`.** Over a
connected finite-dimensional base without boundary, an element of the Lie algebra is fixed by the
adjoint action of the holonomies of `A` along the `C²` loops based at `x₀` exactly when it is
fixed by the adjoint action of the holonomy representation `ρ` of `π₁(B, b)` based at `x₀`. -/
theorem holonomyInvariants_eq_invariants [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    holonomyInvariants A x₀ =
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ mem_holonomyInvariants.2 fun h hh ↦ ?_⟩
  · -- `v` is the value of a parallel section, which is invariant under the holonomy
    -- representation.
    rw [← hA.range_evalKerAdCovariantDeriv hβ x₀] at hv
    obtain ⟨ξ, rfl⟩ := LinearMap.mem_range.1 hv
    exact hA.evalKerAdCovariantDeriv_mem_invariants hβ hF hp hx₀ ξ
  · -- A `C²` holonomy is a value of the holonomy representation.
    obtain ⟨γ, rfl⟩ :=
      WithHorizontalLeafTopology.holonomySet_subset_range_holonomy hA hp x₀ hx₀ hh
    simpa only [MonoidHom.comp_apply, Lie.adjointRepresentation_apply] using
      (Representation.mem_invariants _ _).1 hv γ

/-- **The values of the parallel sections are the invariants of `𝔤_(Ad ρ)`.** Over a connected
finite-dimensional base without boundary, the values at `x₀` of the parallel sections of the
adjoint bundle of a flat connection are exactly the elements of the Lie algebra fixed by the
adjoint action of its holonomy representation based at `x₀`. -/
theorem range_evalKerAdCovariantDeriv_eq_invariants [PreconnectedSpace B]
    (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    LinearMap.range (evalKerAdCovariantDeriv hβ hA x₀) =
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) :=
  (hA.range_evalKerAdCovariantDeriv hβ x₀).trans
    (hA.holonomyInvariants_eq_invariants hβ hF hp x₀ hx₀)

/-- **`H⁰_A(B; ad P) ≃ H⁰(π₁(B, b); 𝔤_(Ad ρ))`.** Over a connected finite-dimensional base without
boundary, evaluation at `x₀` is a linear isomorphism from the parallel sections of the adjoint
bundle of a flat connection onto the invariants of the adjoint action of its holonomy
representation based at `x₀`. -/
def kerAdCovariantDerivEquivInvariants [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    LinearMap.ker (adCovariantDeriv hβ hA) ≃ₗ[ℝ]
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) :=
  (hA.kerAdCovariantDerivEquivHolonomyInvariants hβ x₀).trans
    (LinearEquiv.ofEq _ _ (hA.holonomyInvariants_eq_invariants hβ hF hp x₀ hx₀))

/-- The isomorphism of `H⁰_A(B; ad P)` with the invariants of `𝔤_(Ad ρ)` is evaluation at
`x₀`. -/
@[simp]
theorem kerAdCovariantDerivEquivInvariants_apply [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    (hA.kerAdCovariantDerivEquivInvariants hβ hF hp x₀ hx₀ ξ : GroupLieAlgebra IG G) =
      evalKerAdCovariantDeriv hβ hA x₀ ξ := by
  rw [kerAdCovariantDerivEquivInvariants, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    kerAdCovariantDerivEquivHolonomyInvariants_apply]

/-- **`dim H⁰_A(B; ad P) = dim 𝔤^(Ad ρ)`**: over a connected finite-dimensional base without
boundary, the parallel sections of the adjoint bundle of a flat connection form a space of the
dimension of the invariants of the adjoint action of its holonomy representation. -/
theorem finrank_ker_adCovariantDeriv_eq_finrank_invariants [PreconnectedSpace B]
    (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Module.finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) =
      Module.finrank ℝ (Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀))) :=
  (hA.kerAdCovariantDerivEquivInvariants hβ hF hp x₀ hx₀).finrank_eq

end IsConnectionForm

end TauCeti.PrincipalBundle
