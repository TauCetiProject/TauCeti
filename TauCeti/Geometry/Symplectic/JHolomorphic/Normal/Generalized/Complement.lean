/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Operator
public import Mathlib.LinearAlgebra.Projection

/-!
# The normal Cauchy–Riemann operator on a complement of the generalized tangent bundle

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`, with linearization `D_u`, generalized
tangent bundle `T_u ⊆ u*TN` and generalized normal bundle `N_u = u*TN ⧸ T_u`. The normal
Cauchy–Riemann operator `D_u^N` of `TauCeti.generalizedNormalCauchyRiemannOperator` is defined on
the quotient `N_u` and involves no choice. In the literature it is often written on a complement
`W` of `T_u` in `u*TN`, as `π_W ∘ D_u` on the sections of `W`, where `π_W` is the projection onto
`W` along `T_u`. This file compares the two.

For a family of real subspaces `W x` with `u*TN = T_u ⊕ W` in every fibre, the quotient map
restricts to isomorphisms `W x ≃ N_u(x)`
(`TauCeti.complementEquivGeneralizedNormal`), and under these `π_W ∘ D_u` corresponds to `D_u^N`
(`TauCeti.generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal`). Therefore, for
two complements `W` and `W'`, the isomorphism `ψ = π_{W'}|_W : W ≃ W'`
(`TauCeti.generalizedTangentComplementEquiv`) carries one operator to the other,
`π_{W'} ∘ D_u ∘ ψ = ψ ∘ π_W ∘ D_u`
(`TauCeti.generalizedTangentComplementOperator_complementEquiv`).

No regularity of the family `W` is needed for the first comparison, only that of the section. For
the second, `ψ ξ` has to be `C¹` as well, which holds when the projections onto `W'` form a `C¹`
family (`TauCeti.contMDiffAt_generalizedTangentComplementEquiv`). When `W` is invariant under `J`,
the isomorphism `W ≃ N_u` is complex linear
(`TauCeti.complementEquivGeneralizedNormal_apply_complexStructure`). No metric is used: an
orthogonal complement is one example of `W`.

## Main definitions

* `TauCeti.generalizedTangentComplementOperator`: the operator `π_W ∘ D_u` on sections of `W`.
* `TauCeti.complementEquivGeneralizedNormal`: the isomorphism `W x ≃ N_u(x)`.
* `TauCeti.generalizedTangentComplementEquiv`: the isomorphism `π_{W'}|_W : W x ≃ W' x`.

## Main results

* `TauCeti.generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal`: the operator
  `D_u^N` corresponds to `π_W ∘ D_u`.
* `TauCeti.generalizedNormalCauchyRiemannOperator_eq_zero_iff_complementOperator`: the two
  operators have corresponding kernels.
* `TauCeti.generalizedTangentComplementOperator_complementEquiv`: independence of the complement.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), §3.3 (the generalized normal bundle and its operator).
* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §2 (the normal Cauchy–Riemann operator).
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

local notation "V" => ((u : S → N) *ᵖ (TangentSpace I))

variable {W W' : Π x : S, Submodule ℝ (TangentSpace I (u x))}
  (hW : ∀ x, IsCompl (generalizedTangentSpace I u x) (W x))
  (hW' : ∀ x, IsCompl (generalizedTangentSpace I u x) (W' x))

/-! ### Two complements -/

/-- The isomorphism `ψ = π_{W'}|_W : W x ≃ W' x` between two complements of the generalized tangent
space, the restriction to `W x` of the projection onto `W' x` along `T_u(x)`. -/
def generalizedTangentComplementEquiv (x : S) : W x ≃ₗ[ℝ] W' x :=
  (Submodule.quotientEquivOfIsCompl _ _ (hW x)).symm.trans
    (Submodule.quotientEquivOfIsCompl _ _ (hW' x))

theorem generalizedTangentComplementEquiv_apply (x : S) (w : W x) :
    generalizedTangentComplementEquiv hW hW' x w =
      (W' x).projectionOnto (generalizedTangentSpace I u x) (hW' x).symm w :=
  (rfl)

/-- A vector `w` of `W x` and its image `ψ w` in `W' x` have the same class modulo `T_u(x)`. -/
@[simp]
theorem mk_generalizedTangentComplementEquiv (x : S) (w : W x) :
    (Submodule.Quotient.mk (generalizedTangentComplementEquiv hW hW' x w : TangentSpace I (u x)) :
      TangentSpace I (u x) ⧸ generalizedTangentSpace I u x) =
      Submodule.Quotient.mk (w : TangentSpace I (u x)) :=
  Submodule.mk_quotientEquivOfIsCompl_apply (hW' x) _

/-! ### The operator on a complement -/

variable [IsManifold I ∞ N] (J : SmoothAlmostComplexStructure I N)

/-- The operator `π_W ∘ D_u` on the sections of a complement `W` of the generalized tangent bundle
`T_u` in `u*TN`, where `D_u` is the normalized linearization of the Cauchy–Riemann section at `u`
and `π_W` is the projection onto `W` along `T_u`. -/
def generalizedTangentComplementOperator (ξ : Π x, W x) (x : S) :
    TangentSpace 𝓘(ℝ, ℂ) x →ₗ[ℝ] W x :=
  (W x).projectionOnto (generalizedTangentSpace I u x) (hW x).symm ∘ₗ
    (normalizedManifoldCauchyRiemannLinearization u J
      (fun y ↦ (ξ y : TangentSpace I (u y))) x).toLinearMap

theorem generalizedTangentComplementOperator_apply (ξ : Π x, W x) (x : S)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    generalizedTangentComplementOperator hW J ξ x v =
      (W x).projectionOnto (generalizedTangentSpace I u x) (hW x).symm
        (normalizedManifoldCauchyRiemannLinearization u J
          (fun y ↦ (ξ y : TangentSpace I (u y))) x v) :=
  (rfl)

/-- The class of `π_W (D_u ξ)` modulo `T_u` is the class of `D_u ξ`. -/
theorem mk_generalizedTangentComplementOperator (ξ : Π x, W x) (x : S)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (Submodule.Quotient.mk
      (generalizedTangentComplementOperator hW J ξ x v : TangentSpace I (u x)) :
      TangentSpace I (u x) ⧸ generalizedTangentSpace I u x) =
      Submodule.Quotient.mk
        (normalizedManifoldCauchyRiemannLinearization u J
          (fun y ↦ (ξ y : TangentSpace I (u y))) x v) :=
  Submodule.mk_quotientEquivOfIsCompl_apply (hW x) (Submodule.Quotient.mk _)

/-- If the projections `π'` onto `W'` along `T_u` form a family that is `C¹` at `x`, then
`ψ = π_{W'}|_W` sends sections of `W` that are `C¹` at `x` to sections of `W'` that are `C¹` at
`x`. -/
theorem contMDiffAt_generalizedTangentComplementEquiv {ξ : Π x, W x} {x : S}
    {π' : Π y, V y →L[ℝ] V y}
    (hπ' : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ V y →L[ℝ] V y) y (π' y)) x)
    (hπW' : ∀ y (w : TangentSpace I (u y)), π' y w =
      (W' y).projection (generalizedTangentSpace I u y) (hW' y).symm w)
    (hξ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y : TangentSpace I (u y))) x) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y
        (generalizedTangentComplementEquiv hW hW' y (ξ y) : TangentSpace I (u y))) x :=
  (hπ'.clm_bundle_apply hξ).congr_of_eventuallyEq (.of_forall fun y ↦
    congrArg (TotalSpace.mk' E (E := V) y) (hπW' y (ξ y : TangentSpace I (u y))).symm)

/-! ### Comparison with the normal operator -/

variable [IsManifold 𝓘(ℂ) ∞ S] [PreconnectedSpace S] [FiniteDimensional ℝ E] [I.Boundaryless] {J}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-- The complex structure `J_N` of the generalized normal bundle. -/
local notation "K" => generalizedNormalComplexStructure hJu hne

/-- The isomorphism `W x ≃ N_u(x)`, `w ↦ [w]`, of a complement `W` of the generalized tangent bundle
with the generalized normal bundle, the restriction of the quotient map. -/
def complementEquivGeneralizedNormal (x : S) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    W x ≃ₗ[ℝ] (generalizedNormalComplexStructure hJu hne).Fiber x :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  (Submodule.quotientEquivOfIsCompl _ _ (hW x)).symm.trans ((K).fiberEquiv x).symm.toLinearEquiv

@[simp]
theorem fiberEquiv_complementEquivGeneralizedNormal (x : S) (w : W x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (generalizedNormalComplexStructure hJu hne).fiberEquiv x
        (complementEquivGeneralizedNormal hW hJu hne x w) =
      Submodule.Quotient.mk (w : TangentSpace I (u x)) :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  ((K).fiberEquiv x).apply_symm_apply _

/-- The isomorphisms of two complements with `N_u` differ by `ψ = π_{W'}|_W`. -/
@[simp]
theorem complementEquivGeneralizedNormal_complementEquiv (x : S) (w : W x) :
    complementEquivGeneralizedNormal hW' hJu hne x (generalizedTangentComplementEquiv hW hW' x w) =
      complementEquivGeneralizedNormal hW hJu hne x w := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  apply ((K).fiberEquiv x).injective
  rw [fiberEquiv_complementEquivGeneralizedNormal, fiberEquiv_complementEquivGeneralizedNormal,
    mk_generalizedTangentComplementEquiv]

/-- On a complement `W` of `T_u` invariant under `J`, the isomorphism `W ≃ N_u` is complex linear:
it sends `J w` to `i • [w]`. -/
theorem complementEquivGeneralizedNormal_apply_complexStructure {x : S} (w : W x)
    (hw : J.toEndomorphism (u x) (w : TangentSpace I (u x)) ∈ W x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    complementEquivGeneralizedNormal hW hJu hne x
        ⟨J.toEndomorphism (u x) (w : TangentSpace I (u x)), hw⟩ =
      Complex.I • complementEquivGeneralizedNormal hW hJu hne x w := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  apply ((K).fiberEquiv x).injective
  rw [(K).fiberEquiv_I_smul, fiberEquiv_complementEquivGeneralizedNormal,
    fiberEquiv_complementEquivGeneralizedNormal]
  exact (generalizedNormalComplexStructure_mk hJu hne x (w : TangentSpace I (u x))).symm

/-- **The normal operator on a complement.** Let `W` be a complement of the generalized tangent
bundle `T_u` in `u*TN`, and `ξ` a section of `W` that is `C¹` near `x` as a section of `u*TN`. Under
the isomorphism `W ≃ N_u`, the operator `π_W ∘ D_u` corresponds to the normal Cauchy–Riemann
operator: `D_u^N [ξ] = [π_W (D_u ξ)]` at `x`. -/
theorem generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal {ξ : Π x, W x}
    {x : S} (hξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y : TangentSpace I (u y))) y)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    generalizedNormalCauchyRiemannOperator hJu hne
        (fun y ↦ complementEquivGeneralizedNormal hW hJu hne y (ξ y)) x v =
      complementEquivGeneralizedNormal hW hJu hne x
        (generalizedTangentComplementOperator hW J ξ x v) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  apply ((K).fiberEquiv x).injective
  rw [fiberEquiv_complementEquivGeneralizedNormal, mk_generalizedTangentComplementOperator]
  exact fiberEquiv_generalizedNormalCauchyRiemannOperator_apply hJu hne hξ
    (.of_forall fun y ↦ (fiberEquiv_complementEquivGeneralizedNormal hW hJu hne y (ξ y)).symm) v

/-- The operators `D_u^N` and `π_W ∘ D_u` have the same kernel: for a `C¹` section `ξ` of a
complement `W`, `D_u^N [ξ] = 0` if and only if `π_W (D_u ξ) = 0`. -/
theorem generalizedNormalCauchyRiemannOperator_eq_zero_iff_complementOperator {ξ : Π x, W x}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y : TangentSpace I (u y)))) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    generalizedNormalCauchyRiemannOperator hJu hne
        (fun y ↦ complementEquivGeneralizedNormal hW hJu hne y (ξ y)) = 0 ↔
      generalizedTangentComplementOperator hW J ξ = 0 := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  have key (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x) :=
    generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal hW hJu hne (x := x)
      (.of_forall fun y ↦ hξ y) v
  refine ⟨fun h ↦ funext fun x ↦ LinearMap.ext fun v ↦ ?_,
    fun h ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · apply (complementEquivGeneralizedNormal hW hJu hne x).injective
    rw [← key x v, h]
    exact (map_zero _).symm
  · rw [key x v, h]
    exact map_zero _

include hJu hne in
/-- **Independence of the complement.** Let `W` and `W'` be two complements of the generalized
tangent bundle `T_u` in `u*TN` and `ψ = π_{W'}|_W : W ≃ W'`. Then
`π_{W'} (D_u (ψ ξ)) = ψ (π_W (D_u ξ))` at `x`, for every section `ξ` of `W` such that `ξ` and `ψ ξ`
are `C¹` near `x`. -/
theorem generalizedTangentComplementOperator_complementEquiv {ξ : Π x, W x} {x : S}
    (hξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y : TangentSpace I (u y))) y)
    (hψξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y
        (generalizedTangentComplementEquiv hW hW' y (ξ y) : TangentSpace I (u y))) y)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    generalizedTangentComplementOperator hW' J
        (fun y ↦ generalizedTangentComplementEquiv hW hW' y (ξ y)) x v =
      generalizedTangentComplementEquiv hW hW' x
        (generalizedTangentComplementOperator hW J ξ x v) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  -- Both sides correspond to `D_u^N [ξ]` under `W' ≃ N_u`.
  apply (complementEquivGeneralizedNormal hW' hJu hne x).injective
  rw [← generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal hW' hJu hne hψξ,
    complementEquivGeneralizedNormal_complementEquiv,
    ← generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal hW hJu hne hξ]
  simp only [complementEquivGeneralizedNormal_complementEquiv]

end TauCeti
