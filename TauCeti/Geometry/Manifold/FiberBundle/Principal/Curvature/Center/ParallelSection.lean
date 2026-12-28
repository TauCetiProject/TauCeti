/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Component
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise

/-!
# The parallel sections of the central local system `𝔷_P` as invariants

Let `P → B` be a smooth principal `K`-bundle over a connected base whose structure group `K` is a
compact Lie group, possibly disconnected, with Lie algebra `𝔨`. The parallel sections of the flat
bundle `𝔷_P = P ×_Ad 𝔷`, the closed central zero-forms
(`TauCeti.PrincipalBundle.adCenterClosedForms`), are the locally constant sections of the adjoint
bundle (`TauCeti.PrincipalBundle.mem_adCenterClosedForms_zero_iff_isLocallyConstant`). This file
packages evaluation at a point `x₀` of the total space as a linear isomorphism

`H⁰(B; 𝔷_P) ≃ 𝔨^S`

onto the vectors fixed by the adjoint action of the component stabilizer `S` of `x₀`, the subgroup
of the `s ∈ K` for which `x₀ · s` lies in the connected component of `x₀`
(`TauCeti.PrincipalBundle.adCenterClosedFormsZeroEquivInvariants`). So `H⁰(B; 𝔷_P)` is
finite-dimensional, and it vanishes exactly when `S` fixes no nonzero vector of `𝔨`. The group `S`
contains the identity component of `K`, so the vectors that it fixes are central. The identity
component acts trivially on `𝔷`, so `S` acts on `𝔷` through its component group; this action is the
monodromy of `𝔷_P`.

## Main definitions

* `TauCeti.PrincipalBundle.adCenterClosedFormsZeroEquivInvariants`: evaluation at `x₀`, as an
  isomorphism of `H⁰(B; 𝔷_P)` with the invariants of the component stabilizer.

## Main results

* `TauCeti.PrincipalBundle.finiteDimensional_adCenterClosedForms_zero`: `H⁰(B; 𝔷_P)` is
  finite-dimensional.
* `TauCeti.PrincipalBundle.adCenterClosedForms_zero_eq_bot_iff`: `H⁰(B; 𝔷_P) = 0` exactly when the
  component stabilizer fixes no nonzero vector.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group and
  their Lie algebras `H⁰`).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [PreconnectedSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [PrincipalBundle G P] [IG.Boundaryless]

section Invariants

variable [ContinuousMul G]

omit [CompactSpace G] [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [PreconnectedSpace B]
  [FiniteDimensional ℝ EG] [IG.Boundaryless] in
/-- Membership in the invariants of the component stabilizer, read through the adjoint action. -/
private theorem mem_invariants_componentStabilizer_iff {x₀ : ManifoldTotalSpace G P}
    {X : GroupLieAlgebra IG G} :
    X ∈ Representation.invariants
        ((Lie.adjointRepresentation ℝ IG G).comp (componentStabilizer G x₀).subtype) ↔
      ∀ s ∈ componentStabilizer G x₀, Lie.adjointContinuousLinearMap (I := IG) s X = X := by
  simp only [Representation.mem_invariants, MonoidHom.comp_apply, Subgroup.subtype_apply,
    Lie.adjointRepresentation_apply, Subtype.forall]

variable (IB IG) in
/-- **Evaluation at `x₀` identifies `H⁰(B; 𝔷_P)` with the vectors fixed by the component
stabilizer**: over a preconnected base, the linear isomorphism `ξ ↦ ξ(x₀)` from the parallel
sections of `𝔷_P` onto the invariants of the adjoint action of the component stabilizer of `x₀`. -/
def adCenterClosedFormsZeroEquivInvariants (x₀ : ManifoldTotalSpace G P) :
    adCenterClosedForms G P IB IG 0 ≃ₗ[ℝ] Representation.invariants
      ((Lie.adjointRepresentation ℝ IG G).comp (componentStabilizer G x₀).subtype) :=
  .ofBijective
    { toFun ξ := ⟨((ξ : adTensorialForms G P IB IG 0) :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0,
        mem_invariants_componentStabilizer_iff.2 fun _ hs ↦
          IsAdTensorialForm.adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant
            (mem_adTensorialForms.1 ξ.val.property)
            (mem_adCenterClosedForms_zero_iff_isLocallyConstant.1 ξ.property) hs⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } <| by
    refine ⟨fun ξ η h ↦ Subtype.ext <| Subtype.ext ?_, fun X ↦ ?_⟩
    · exact (mem_adTensorialForms.1 ξ.val.property).eq_of_isLocallyConstant_of_apply_eq
        (mem_adTensorialForms.1 η.val.property)
        (mem_adCenterClosedForms_zero_iff_isLocallyConstant.1 ξ.property)
        (mem_adCenterClosedForms_zero_iff_isLocallyConstant.1 η.property) (congrArg Subtype.val h)
    · obtain ⟨ξ, hξ, hc, hX⟩ :=
        (exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff (P := P) (IB := IB) (IG := IG)
          (x₀ := x₀) (X := X.val)).2 (mem_invariants_componentStabilizer_iff.1 X.property)
      exact ⟨⟨⟨ξ, mem_adTensorialForms.2 hξ⟩,
        mem_adCenterClosedForms_zero_iff_isLocallyConstant.2 hc⟩, Subtype.ext hX⟩

@[simp]
theorem coe_adCenterClosedFormsZeroEquivInvariants_apply (x₀ : ManifoldTotalSpace G P)
    (ξ : adCenterClosedForms G P IB IG 0) :
    (adCenterClosedFormsZeroEquivInvariants IB IG x₀ ξ : GroupLieAlgebra IG G) =
      ((ξ : adTensorialForms G P IB IG 0) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0 :=
  (rfl)

/-- **`H⁰(B; 𝔷_P) = 0` exactly when the component stabilizer fixes no nonzero vector** of the Lie
algebra, over a preconnected base. -/
theorem adCenterClosedForms_zero_eq_bot_iff (x₀ : ManifoldTotalSpace G P) :
    adCenterClosedForms G P IB IG 0 = ⊥ ↔ ∀ X : GroupLieAlgebra IG G,
      (∀ s ∈ componentStabilizer G x₀, Lie.adjointContinuousLinearMap (I := IG) s X = X) →
        X = 0 := by
  rw [← Submodule.subsingleton_iff_eq_bot,
    (adCenterClosedFormsZeroEquivInvariants IB IG x₀).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot, Submodule.eq_bot_iff]
  exact forall_congr' fun X ↦ imp_congr_left mem_invariants_componentStabilizer_iff

end Invariants

variable (G P IB IG) in
/-- **`H⁰(B; 𝔷_P)` is finite-dimensional** over a preconnected base, since it embeds in the Lie
algebra by evaluation at a point. -/
theorem finiteDimensional_adCenterClosedForms_zero :
    FiniteDimensional ℝ (adCenterClosedForms G P IB IG 0) := by
  have := continuousMul_of_contMDiffMul IG ∞ (G := G)
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with hP | ⟨⟨x₀⟩⟩
  · have : Subsingleton (adCenterClosedForms G P IB IG 0) :=
      ⟨fun _ _ ↦ Subtype.ext (adTensorialForms_ext fun x ↦ isEmptyElim x)⟩
    exact Module.Finite.of_finite
  · have : FiniteDimensional ℝ (GroupLieAlgebra IG G) :=
      inferInstanceAs (FiniteDimensional ℝ EG)
    exact (adCenterClosedFormsZeroEquivInvariants IB IG x₀).symm.finiteDimensional

end TauCeti.PrincipalBundle
