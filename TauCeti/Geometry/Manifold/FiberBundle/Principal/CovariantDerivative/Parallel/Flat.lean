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
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.UniversalCover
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

* **The `C²` holonomies form the range of the holonomy representation.** Projecting a
  smooth path to a deck translate in the universal cover realizes each representation value
  as a loop holonomy
  (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomySet_eq_range_holonomy`).
* **Parallel sections are locally constant on the leaves.** On the image of a horizontal local
  section `s` over an open set `U`, a parallel section `ξ` has zero derivative along `ds`, so
  `ξ ∘ s` is locally constant. When the leaf projection is continuous, these images cover
  the total space, so `ξ` is locally constant for the leaf topology
  (`WithHorizontalLeafTopology.isLocallyConstant_apply_of_gaugeCovariantDeriv_eq_zero`, in the
  namespace `TauCeti.PrincipalBundle`).
* **Parallel sections are invariant under the holonomy representation.** Their values are
  fixed by all loop holonomies and hence by every value of the representation
  (`TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_mem_invariants`).

Together, the holonomy invariants are exactly the invariants of `𝔤_(Ad ρ)`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomyInvariants_eq_invariants`), and
`dim H⁰_A(B; ad P) = dim 𝔤^(Ad ρ)`
(`TauCeti.PrincipalBundle.IsConnectionForm.finrank_ker_adCovariantDeriv_eq_finrank_invariants`).

## Main results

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

/-! ### Parallel sections are locally constant on the leaves -/

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **A parallel section is locally constant on the leaves** whenever the leaf projection
is continuous. Each point lies in the image of a horizontal section along which the derivative
of `ξ` vanishes. -/
theorem isLocallyConstant_apply_of_gaugeCovariantDeriv_eq_zero
    (hp : Continuous (proj : WithHorizontalLeafTopology A → B))
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hd : gaugeCovariantDeriv β A ξ = 0) :
    IsLocallyConstant fun x : WithHorizontalLeafTopology A ↦ ξ.val x.toTotalSpace 0 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  obtain ⟨s, U, hU, hs, b, hbU, rfl⟩ :=
    exists_isHorizontalSectionOn_mem_image_mk_of_continuous_proj hp x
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

end WithHorizontalLeafTopology

/-! ### The parallel sections are the invariants of `𝔤_(Ad ρ)` -/

namespace IsConnectionForm

/-- The holonomy invariants coincide with the invariants of the holonomy representation. -/
theorem holonomyInvariants_eq_invariants (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    holonomyInvariants A x₀ =
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) := by
  ext v
  rw [mem_holonomyInvariants, WithHorizontalLeafTopology.holonomySet_eq_range_holonomy hA hp x₀ hx₀,
    Representation.mem_invariants]
  simp only [forall_mem_range, MonoidHom.comp_apply, Lie.adjointRepresentation_apply]

variable [FiniteDimensional ℝ EG] [IG.Boundaryless]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- **A parallel section is invariant under the holonomy representation**: for a flat connection
form `A`, a parallel section `ξ` of the adjoint bundle and a point `x₀` over `b`, the value `ξ(x₀)`
is fixed by the adjoint action of the holonomy `ρ(γ)` of every class `γ ∈ π₁(B, b)`. -/
theorem evalKerAdCovariantDeriv_mem_invariants (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    evalKerAdCovariantDeriv hβ hA x₀ ξ ∈
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) := by
  rw [← hA.holonomyInvariants_eq_invariants hp x₀ hx₀]
  refine mem_holonomyInvariants.2 fun _ hh ↦ ?_
  obtain ⟨γ, s, t, -, -, -, rfl⟩ := mem_holonomySet.1 hh
  exact hA.adjointContinuousLinearMap_holonomy_evalKerAdCovariantDeriv ξ

variable [FiniteDimensional ℝ EB] [IB.Boundaryless]

/-- **The values of the parallel sections are the invariants of `𝔤_(Ad ρ)`.** Over a connected
finite-dimensional base without boundary, the values at `x₀` of the parallel sections of the
adjoint bundle of a flat connection are exactly the elements of the Lie algebra fixed by the
adjoint action of its holonomy representation based at `x₀`. -/
theorem range_evalKerAdCovariantDeriv_eq_invariants [PreconnectedSpace B]
    (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    LinearMap.range (evalKerAdCovariantDeriv hβ hA x₀) =
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) :=
  (hA.range_evalKerAdCovariantDeriv hβ x₀).trans
    (hA.holonomyInvariants_eq_invariants hp x₀ hx₀)

/-- **`H⁰_A(B; ad P) ≃ H⁰(π₁(B, b); 𝔤_(Ad ρ))`.** Over a connected finite-dimensional base without
boundary, evaluation at `x₀` is a linear isomorphism from the parallel sections of the adjoint
bundle of a flat connection onto the invariants of the adjoint action of its holonomy
representation based at `x₀`. -/
def kerAdCovariantDerivEquivInvariants [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    LinearMap.ker (adCovariantDeriv hβ hA) ≃ₗ[ℝ]
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) :=
  (hA.kerAdCovariantDerivEquivHolonomyInvariants hβ x₀).trans
    (LinearEquiv.ofEq _ _ (hA.holonomyInvariants_eq_invariants hp x₀ hx₀))

/-- The isomorphism of `H⁰_A(B; ad P)` with the invariants of `𝔤_(Ad ρ)` is evaluation at
`x₀`. -/
@[simp]
theorem kerAdCovariantDerivEquivInvariants_apply [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    (hA.kerAdCovariantDerivEquivInvariants hβ hp x₀ hx₀ ξ : GroupLieAlgebra IG G) =
      evalKerAdCovariantDeriv hβ hA x₀ ξ := by
  rw [kerAdCovariantDerivEquivInvariants, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    kerAdCovariantDerivEquivHolonomyInvariants_apply]

/-- **`dim H⁰_A(B; ad P) = dim 𝔤^(Ad ρ)`**: over a connected finite-dimensional base without
boundary, the parallel sections of the adjoint bundle of a flat connection form a space of the
dimension of the invariants of the adjoint action of its holonomy representation. -/
theorem finrank_ker_adCovariantDeriv_eq_finrank_invariants [PreconnectedSpace B]
    (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Module.finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) =
      Module.finrank ℝ (Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀))) :=
  (hA.kerAdCovariantDerivEquivInvariants hβ hp x₀ hx₀).finrank_eq

end IsConnectionForm

end TauCeti.PrincipalBundle
