/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Operator
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Reparametrization
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# The normal Cauchy–Riemann operator of a branched cover of a curve

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`, and `φ : S' → S` a holomorphic map
from a connected Riemann surface for which `u ∘ φ` is not constant, for instance a branched cover.
The generalized tangent spaces of `u ∘ φ` are those of `u`,

`T_(u ∘ φ)(x) = T_u(φ x)`

(`TauCeti.generalizedTangentSpace_contMDiffMap_comp`), at the critical points of `φ` and of `u` as
well. Hence the generalized normal bundle of `u ∘ φ` is the pullback of that of `u`,

`N_(u ∘ φ) ≃ φ*N_u`, `[v] ↦ [v]`

(`TauCeti.generalizedNormalCompEquiv`), a smooth isomorphism of complex vector bundles
(`TauCeti.contMDiff_generalizedNormalCompEquiv`). This file shows that it carries the normal
Cauchy–Riemann operator of `u ∘ φ` (`TauCeti.generalizedNormalCauchyRiemannOperator`) to the
pullback of that of `u` (`TauCeti.cauchyRiemannOperatorPullback`):

`D_(u ∘ φ)^N = φ*D_u^N`

(`TauCeti.sectionTransport_generalizedNormalCompEquiv_eq_cauchyRiemannOperatorPullback`). So the
normal operator of a multiple cover depends only on the cover and on the normal operator of the
underlying curve.

The operator `φ*D_u^N` is the only real Cauchy–Riemann operator on `φ*N_u` which takes `ν ∘ φ` to
`(D_u^N ν) ∘ dφ` for smooth local sections `ν` of `N_u`
(`TauCeti.IsRealCauchyRiemannOperator.eq_cauchyRiemannOperatorPullback`). The operator of `u ∘ φ`
has this property (`TauCeti.generalizedNormalCauchyRiemannOperator_comp_apply`): if `ξ` is a lift
of `ν` to `u*TN`, then `ξ ∘ φ` is a lift of `ν ∘ φ` to `(u ∘ φ)*TN`, and the linearization of the
Cauchy–Riemann operator satisfies `D_(u ∘ φ) (ξ ∘ φ) = (D_u ξ) ∘ dφ`
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_comp_right`).

## Main definitions

* `TauCeti.generalizedNormalCompEquiv`: the complex linear isomorphisms `N_(u ∘ φ)(x) ≃ N_u(φ x)`.

## Main results

* `TauCeti.fiberEquiv_generalizedNormalCompEquiv_apply`: `N_(u ∘ φ)(x) ≃ N_u(φ x)` is `[v] ↦ [v]`.
* `TauCeti.contMDiff_generalizedNormalCompEquiv`: `N_(u ∘ φ) ≃ φ*N_u` is smooth.
* `TauCeti.generalizedNormalCauchyRiemannOperator_comp_apply`: the normal operator of `u ∘ φ` on
  sections pulled back from `N_u`.
* `TauCeti.sectionTransport_generalizedNormalCompEquiv_eq_cauchyRiemannOperatorPullback`,
  `TauCeti.generalizedNormalCompEquiv_generalizedNormalCauchyRiemannOperator_apply`:
  `D_(u ∘ φ)^N = φ*D_u^N`, on sections of `φ*N_u` and on sections of `N_(u ∘ φ)`.
* `TauCeti.generalizedNormalCauchyRiemannOperator_comp_eq_zero_iff`: the two operators have
  corresponding kernels.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §2 and §3.2 (normal operators and their pullbacks under branched covers).
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S'] [PreconnectedSpace S']
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  {φ : C^∞⟮𝓘(ℝ, ℂ), S'; 𝓘(ℝ, ℂ), S⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
  (hφ : IsPseudoholomorphic (ofComplexManifold ℂ S') (ofComplexManifold ℂ S) φ)
  (hneφ : ∃ x₁ x₂, u.comp φ x₁ ≠ u.comp φ x₂)

/-- The composite `u ∘ φ` is pseudoholomorphic. The `id` records the statement for the bundled map
`u.comp φ`: the type of `hJu.comp hφ` mentions the function `u ∘ φ`, for which the instances on the
normal bundle of `u.comp φ` are not found. -/
local notation "hJuφ" =>
  @id (IsPseudoholomorphic (ofComplexManifold ℂ S') J (u.comp φ)) (hJu.comp hφ)

/-- The complex structure `J_N` of the generalized normal bundle of `u`. -/
local notation "K" => generalizedNormalComplexStructure hJu hne

/-- The complex structure `J_N` of the generalized normal bundle of `u ∘ φ`. -/
local notation "K'" => generalizedNormalComplexStructure hJuφ hneφ

/-- The model fibre `ℝ^(dim N - 2)` of the generalized normal bundles. -/
local notation "R" => Fin (finrank ℝ E - 2) → ℝ

/-! ### The generalized normal bundle -/

/-- The real linear isomorphism `T_{u (φ x)} N ⧸ T_(u ∘ φ)(x) ≃ T_{u (φ x)} N ⧸ T_u(φ x)`,
`[v] ↦ [v]`, underlying `TauCeti.generalizedNormalCompEquiv`. -/
private def quotientCompEquiv (x : S') :
    (((u.comp φ : S' → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I (u.comp φ) x) ≃L[ℝ]
      ((u : S → N) *ᵖ (TangentSpace I)) (φ x) ⧸ generalizedTangentSpace I u (φ x) :=
  (ContinuousLinearEquiv.refl ℝ (TangentSpace I (u (φ x)))).quotientEquiv
    (generalizedTangentSpace I (u.comp φ) x) (generalizedTangentSpace I u (φ x))
    ((Submodule.map_id _).trans (generalizedTangentSpace_contMDiffMap_comp hJu hφ hneφ x))

private theorem quotientCompEquiv_mk (x : S')
    (v : ((u.comp φ : S' → N) *ᵖ (TangentSpace I)) x) :
    quotientCompEquiv hJu hφ hneφ x (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (p := generalizedTangentSpace I u (φ x)) v :=
  ContinuousLinearEquiv.quotientEquiv_mk _ _ _ _ _

private theorem quotientCompEquiv_generalizedNormalComplexStructure (x : S')
    (w : ((u.comp φ : S' → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I (u.comp φ) x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    quotientCompEquiv hJu hφ hneφ x (K' x w) =
      K (φ x) (quotientCompEquiv hJu hφ hneφ x w) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [generalizedNormalComplexStructure_mk]
  exact (quotientCompEquiv_mk hJu hφ hneφ x _).trans
    ((generalizedNormalComplexStructure_mk hJu hne (φ x) v).symm.trans
      (congrArg (K (φ x)) (quotientCompEquiv_mk hJu hφ hneφ x v).symm))

/-- **The generalized normal bundle of a branched cover is the pullback**: the complex linear
isomorphisms `N_(u ∘ φ)(x) ≃ N_u(φ x)`, `[v] ↦ [v]`, for a pseudoholomorphic curve `u` and a
holomorphic map `φ` of connected Riemann surfaces with `u ∘ φ` nonconstant. The target is the
fibre at `x` of the pullback bundle `φ*N_u`. -/
def generalizedNormalCompEquiv (x : S') :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    (generalizedNormalComplexStructure hJuφ hneφ).Fiber x ≃L[ℂ]
      ((φ : S' → S) *ᵖ (generalizedNormalComplexStructure hJu hne).Fiber) x :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  (K').fiberEquivOfIntertwines (K) (f := φ) (quotientCompEquiv hJu hφ hneφ)
    (quotientCompEquiv_generalizedNormalComplexStructure hJu hne hφ hneφ) x

/-- The isomorphism `N_(u ∘ φ)(x) ≃ N_u(φ x)`, read in the quotients of `T_{u (φ x)} N`, is the
identification `[v] ↦ [v]` of the quotients by the equal subspaces `T_(u ∘ φ)(x)` and
`T_u(φ x)`. -/
@[simp]
theorem fiberEquiv_generalizedNormalCompEquiv_apply (x : S')
    (w : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      (generalizedNormalComplexStructure hJuφ hneφ).Fiber x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    (generalizedNormalComplexStructure hJu hne).fiberEquiv (φ x)
        (generalizedNormalCompEquiv hJu hne hφ hneφ x w) =
      Submodule.quotEquivOfEq (generalizedTangentSpace I (u.comp φ) x)
        (generalizedTangentSpace I u (φ x))
        (generalizedTangentSpace_contMDiffMap_comp hJu hφ hneφ x)
        ((generalizedNormalComplexStructure hJuφ hneφ).fiberEquiv x w) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  refine (Bundle.ContinuousComplexStructure.fiberEquiv_fiberEquivOfIntertwines (K') (K)
    (f := φ) _ _ x w).trans ?_
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ ((K').fiberEquiv x w)
  rw [← hv]
  exact quotientCompEquiv_mk hJu hφ hneφ x v

/-- The inverse isomorphism `N_u(φ x) ≃ N_(u ∘ φ)(x)`, read in the quotients of `T_{u (φ x)} N`,
is the identification `[v] ↦ [v]` of the quotients by the equal subspaces `T_u(φ x)` and
`T_(u ∘ φ)(x)`. -/
@[simp]
theorem fiberEquiv_generalizedNormalCompEquiv_symm_apply (x : S')
    (w : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      (generalizedNormalComplexStructure hJu hne).Fiber (φ x)) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    (generalizedNormalComplexStructure hJuφ hneφ).fiberEquiv x
        ((generalizedNormalCompEquiv hJu hne hφ hneφ x).symm w) =
      Submodule.quotEquivOfEq (generalizedTangentSpace I u (φ x))
        (generalizedTangentSpace I (u.comp φ) x)
        (generalizedTangentSpace_contMDiffMap_comp hJu hφ hneφ x).symm
        ((generalizedNormalComplexStructure hJu hne).fiberEquiv (φ x) w) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  have h := fiberEquiv_generalizedNormalCompEquiv_apply hJu hne hφ hneφ x
    ((generalizedNormalCompEquiv hJu hne hφ hneφ x).symm w)
  refine (LinearEquiv.eq_symm_apply _).2 (h.symm.trans (congrArg ((K).fiberEquiv (φ x)) ?_))
  exact (generalizedNormalCompEquiv hJu hne hφ hneφ x).apply_symm_apply w

/-- The isomorphism `N_(u ∘ φ)(x) ≃ N_u(φ x)` is the identity on representatives. -/
theorem fiberEquiv_generalizedNormalCompEquiv {x : S'}
    {w : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      (generalizedNormalComplexStructure hJuφ hneφ).Fiber x}
    {v : TangentSpace I (u (φ x))}
    (hw : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      (generalizedNormalComplexStructure hJuφ hneφ).fiberEquiv x w =
        Submodule.Quotient.mk (p := generalizedTangentSpace I (u.comp φ) x) v) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    (generalizedNormalComplexStructure hJu hne).fiberEquiv (φ x)
        (generalizedNormalCompEquiv hJu hne hφ hneφ x w) =
      Submodule.Quotient.mk (p := generalizedTangentSpace I u (φ x)) v := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  exact (fiberEquiv_generalizedNormalCompEquiv_apply hJu hne hφ hneφ x w).trans
    (congrArg (Submodule.quotEquivOfEq _ _ _) hw)

/-- The inverse isomorphism `N_u(φ x) ≃ N_(u ∘ φ)(x)` is the identity on representatives. -/
theorem fiberEquiv_generalizedNormalCompEquiv_symm {x : S'}
    {w : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      (generalizedNormalComplexStructure hJu hne).Fiber (φ x)}
    {v : TangentSpace I (u (φ x))}
    (hw : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      (generalizedNormalComplexStructure hJu hne).fiberEquiv (φ x) w =
        Submodule.Quotient.mk (p := generalizedTangentSpace I u (φ x)) v) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    (generalizedNormalComplexStructure hJuφ hneφ).fiberEquiv x
        ((generalizedNormalCompEquiv hJu hne hφ hneφ x).symm w) =
      Submodule.Quotient.mk (p := generalizedTangentSpace I (u.comp φ) x) v := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  exact (fiberEquiv_generalizedNormalCompEquiv_symm_apply hJu hne hφ hneφ x w).trans
    (congrArg (Submodule.quotEquivOfEq _ _ _) hw)

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]

/-- **The isomorphism `N_(u ∘ φ) ≃ φ*N_u` is smooth**, as a section of the bundle of real linear
maps from `N_(u ∘ φ)` to the pullback bundle `φ*N_u`. -/
theorem contMDiff_generalizedNormalCompEquiv :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJu hne).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJuφ hneφ).Fiber
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] G)) ∞ (fun x ↦
      TotalSpace.mk' (G →L[ℝ] G)
        (E := fun x ↦ (generalizedNormalComplexStructure hJuφ hneφ).Fiber x →L[ℝ]
          ((φ : S' → S) *ᵖ (generalizedNormalComplexStructure hJu hne).Fiber) x) x
        ((generalizedNormalCompEquiv hJu hne hφ hneφ x).restrictScalars' ℝ :
          (generalizedNormalComplexStructure hJuφ hneφ).Fiber x →L[ℝ]
            ((φ : S' → S) *ᵖ (generalizedNormalComplexStructure hJu hne).Fiber) x)) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  have := FiniteDimensional.completeSpace ℝ G
  -- The identity `(u ∘ φ)*TN → u*TN` over `φ` is smooth, so it induces a smooth map
  -- `N_(u ∘ φ) → N_u` over `φ`.
  have hid : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((u.comp φ : S' → N) *ᵖ (TangentSpace I)) ↦
        (⟨φ p.proj, p.snd⟩ : TotalSpace E ((u : S → N) *ᵖ (TangentSpace I)))) :=
    (Bundle.Pullback.contMDiff_iff u u.contMDiff).2
      ⟨φ.contMDiff.comp (contMDiff_proj _),
        Bundle.Pullback.contMDiff_lift (u.comp φ) (u.comp φ).contMDiff⟩
  have hQ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) ∞
      (fun p : TotalSpace R (fun x ↦ ((u.comp φ : S' → N) *ᵖ (TangentSpace I)) x ⧸
          generalizedTangentSpace I (u.comp φ) x) ↦
        (⟨φ p.proj, quotientCompEquiv hJu hφ hneφ p.proj p.snd⟩ : TotalSpace R
          (fun y ↦ ((u : S → N) *ᵖ (TangentSpace I)) y ⧸ generalizedTangentSpace I u y))) := by
    intro p
    obtain ⟨U, hU, hpU, L, hL, hLs⟩ :=
      exists_contMDiffAt_linearMap_mk_eq_generalizedNormalPrebundle hJuφ hneφ p.proj
    refine (contMDiffAt_totalSpace_generalizedNormalPrebundle_iff_exists_mk_eq hJu hne).2
      ⟨fun q ↦ L q.proj q.snd, hid.contMDiffAt.comp p (hLs p hpU), ?_⟩
    filter_upwards [(FiberBundle.continuous_proj R _).continuousAt.eventually (hU.mem_nhds hpU)]
      with q hq
    exact (quotientCompEquiv_mk hJu hφ hneφ q.proj _).symm.trans
      (congrArg (quotientCompEquiv hJu hφ hneφ q.proj) (hL q.proj hq q.snd))
  -- Read in the complex bundles, this is the claim.
  refine (contMDiff_hom_bundle_iff _).2 ((Bundle.Pullback.contMDiff_iff φ φ.contMDiff).2
    ⟨contMDiff_proj _, ?_⟩)
  refine (((K).contMDiff_totalSpace_fiberEquiv_symm G
    (contMDiff_generalizedNormalComplexStructure hJu hne)).comp (hQ.comp
      ((K').contMDiff_totalSpace_fiberEquiv G
        (contMDiff_generalizedNormalComplexStructure hJuφ hneφ)))).congr fun p ↦ ?_
  obtain ⟨x, w⟩ := p
  refine congrArg (TotalSpace.mk' G (E := (K).Fiber) (φ x)) (((K).fiberEquiv (φ x)).injective ?_)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars']
  exact (Bundle.ContinuousComplexStructure.fiberEquiv_fiberEquivOfIntertwines (K') (K) (f := φ)
    (quotientCompEquiv hJu hφ hneφ)
    (quotientCompEquiv_generalizedNormalComplexStructure hJu hne hφ hneφ) x w).trans
      (((K).fiberEquiv (φ x)).apply_symm_apply _).symm

/-! ### The normal operator -/

/-- **The normal operator of a branched cover on pulled-back sections.** For a section `ν` of the
generalized normal bundle `N_u` that is smooth near `φ x`,
`D_(u ∘ φ)^N (ν ∘ φ) v = D_u^N ν (dφ v)` for `v` tangent at `x`, under the isomorphism
`N_(u ∘ φ) ≃ φ*N_u`. -/
theorem generalizedNormalCauchyRiemannOperator_comp_apply {x : S'}
    {ν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π y, (generalizedNormalComplexStructure hJu hne).Fiber y}
    (hν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      ∀ᶠ y in 𝓝 (φ x), ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) ∞
        (fun y ↦ TotalSpace.mk' G y (ν y)) y)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    generalizedNormalCompEquiv hJu hne hφ hneφ x
        (generalizedNormalCauchyRiemannOperator hJuφ hneφ
          (fun y ↦ (generalizedNormalCompEquiv hJu hne hφ hneφ y).symm (ν (φ y))) x v) =
      generalizedNormalCauchyRiemannOperator hJu hne ν (φ x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x v) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  -- A smooth lift `ξ` of `ν` to `u*TN` on a neighbourhood `U` of `φ x`.
  obtain ⟨W, hWν, hW, hxW⟩ := eventually_nhds_iff.1 hν
  obtain ⟨U, hU, hxU, -, ξ, hξ, hξν⟩ := exists_contMDiffOn_mk_eq_generalizedNormalPrebundle hJu
    hne hW (s := fun y ↦ (K).fiberEquiv y (ν y)) (fun y hy ↦
      (K).contMDiffWithinAt_section_fiberEquiv G
        (contMDiff_generalizedNormalComplexStructure hJu hne y).contMDiffWithinAt
        (hWν y hy).contMDiffWithinAt) hxW
  have hξU (y : S) (hy : y ∈ U) := (hξ.contMDiffAt (hU.mem_nhds hy)).of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hφU : ∀ᶠ y in 𝓝 x, φ y ∈ U :=
    φ.contMDiff.continuous.continuousAt.eventually (hU.mem_nhds hxU)
  -- Then `ξ ∘ φ` is a `C¹` lift of `ν ∘ φ` near `x`.
  have hξφ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := (u.comp φ : S' → N) *ᵖ (TangentSpace I)) y (ξ (φ y))) y := by
    filter_upwards [hφU] with y hy
    have h := ((Bundle.Pullback.contMDiffAt_lift u (u.contMDiff.of_le (by simp)).contMDiffAt).comp
      (φ y) (hξU (φ y) hy)).comp y (φ.contMDiff.of_le (by simp)).contMDiffAt
    exact (Bundle.Pullback.contMDiffAt_iff (u.comp φ)
      ((u.comp φ).contMDiff.of_le (by simp)).contMDiffAt).2 ⟨contMDiffAt_id, h⟩
  have hlift := fiberEquiv_generalizedNormalCauchyRiemannOperator_apply hJuφ hneφ hξφ
    (hφU.mono fun y hy ↦ (fiberEquiv_generalizedNormalCompEquiv_symm hJu hne hφ hneφ
      (hξν (φ y) hy).symm).symm) v
  apply ((K).fiberEquiv (φ x)).injective
  refine (fiberEquiv_generalizedNormalCompEquiv hJu hne hφ hneφ hlift).trans ?_
  rw [fiberEquiv_generalizedNormalCauchyRiemannOperator_apply hJu hne
    (eventually_of_mem (hU.mem_nhds hxU) hξU) (eventually_of_mem (hU.mem_nhds hxU) hξν)]
  exact congrArg _ (normalizedManifoldCauchyRiemannLinearization_comp_right u φ J
    (hφ.isPseudoholomorphicAt x) ((hξU _ hxU).mdifferentiableAt one_ne_zero) v)

/-- **The normal operator of a branched cover is the pullback of the normal operator**:
`D_(u ∘ φ)^N = φ*D_u^N`. Let `u` be a pseudoholomorphic curve and `φ` a holomorphic map of
connected Riemann surfaces, with `u ∘ φ` nonconstant. Transported along the isomorphism
`N_(u ∘ φ) ≃ φ*N_u`, the normal Cauchy–Riemann operator of `u ∘ φ` agrees with the pullback along
`φ` of that of `u`, on every section of `φ*N_u` differentiable at the point. -/
theorem sectionTransport_generalizedNormalCompEquiv_eq_cauchyRiemannOperatorPullback {x : S'}
    {σ : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π y, ((φ : S' → S) *ᵖ (generalizedNormalComplexStructure hJu hne).Fiber) y}
    (hσ : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G))
        (fun y ↦ TotalSpace.mk' G
          (E := (φ : S' → S) *ᵖ (generalizedNormalComplexStructure hJu hne).Fiber) y (σ y)) x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJu hne).Fiber
    letI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    sectionTransport (generalizedNormalCompEquiv hJu hne hφ hneφ)
        (generalizedNormalCauchyRiemannOperator hJuφ hneφ) σ x =
      cauchyRiemannOperatorPullback G (ofComplexManifold ℂ S') φ
        (generalizedNormalCauchyRiemannOperator hJu hne) σ x := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  let := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have hD := (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJuφ hneφ
    G).transport_of_contMDiff (contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G)
  refine hD.eq_cauchyRiemannOperatorPullback (fun s hs ↦ ?_) hσ
  ext v
  refine Eq.trans ?_ (formPullback_apply _ x v).symm
  rw [sectionTransport_apply, funext (sectionPullback_apply φ s)]
  exact generalizedNormalCauchyRiemannOperator_comp_apply hJu hne hφ hneφ G hs v

/-- **The normal operator of a branched cover**, on the sections of its own normal bundle: for a
section `ν` of `N_(u ∘ φ)` differentiable at `x`, with image `σ` in `φ*N_u` under the isomorphism
`N_(u ∘ φ) ≃ φ*N_u`, the image of `D_(u ∘ φ)^N ν` is `(φ*D_u^N) σ` at `x`. -/
theorem generalizedNormalCompEquiv_generalizedNormalCauchyRiemannOperator_apply {x : S'}
    {ν : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      Π y, (generalizedNormalComplexStructure hJuφ hneφ).Fiber y}
    (hν : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJu hne).Fiber
    letI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    generalizedNormalCompEquiv hJu hne hφ hneφ x
        (generalizedNormalCauchyRiemannOperator hJuφ hneφ ν x v) =
      cauchyRiemannOperatorPullback G (ofComplexManifold ℂ S') φ
        (generalizedNormalCauchyRiemannOperator hJu hne)
        (fun y ↦ generalizedNormalCompEquiv hJu hne hφ hneφ y (ν y)) x v := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  let := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G))
      (fun y ↦ TotalSpace.mk' G (E := (φ : S' → S) *ᵖ (K).Fiber) y
        (generalizedNormalCompEquiv hJu hne hφ hneφ y (ν y))) x := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'] using
      ((contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G
        x).mdifferentiableAt (by simp)).clm_bundle_apply hν
  rw [← sectionTransport_generalizedNormalCompEquiv_eq_cauchyRiemannOperatorPullback hJu hne hφ
    hneφ G (σ := fun y ↦ generalizedNormalCompEquiv hJu hne hφ hneφ y (ν y)) hσ,
    sectionTransport_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe]

/-- **The kernel of the normal operator of a branched cover** corresponds to the kernel of
`φ*D_u^N` under `N_(u ∘ φ) ≃ φ*N_u`: a differentiable section `ν` of `N_(u ∘ φ)` satisfies
`D_(u ∘ φ)^N ν = 0` if and only if `φ*D_u^N` vanishes on its image in `φ*N_u`. -/
theorem generalizedNormalCauchyRiemannOperator_comp_eq_zero_iff
    {ν : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      Π y, (generalizedNormalComplexStructure hJuφ hneφ).Fiber y}
    (hν : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y))) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJu hne).Fiber
    letI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    generalizedNormalCauchyRiemannOperator hJuφ hneφ ν = 0 ↔
      cauchyRiemannOperatorPullback G (ofComplexManifold ℂ S') φ
        (generalizedNormalCauchyRiemannOperator hJu hne)
        (fun y ↦ generalizedNormalCompEquiv hJu hne hφ hneφ y (ν y)) = 0 := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have key (x : S') (v : TangentSpace 𝓘(ℝ, ℂ) x) :=
    generalizedNormalCompEquiv_generalizedNormalCauchyRiemannOperator_apply hJu hne hφ hneφ G
      (hν x) v
  refine ⟨fun h ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_,
    fun h ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · rw [← key x v, h]
    exact map_zero _
  · apply (generalizedNormalCompEquiv hJu hne hφ hneφ x).injective
    rw [key x v, h]
    exact (map_zero _).symm

end TauCeti
