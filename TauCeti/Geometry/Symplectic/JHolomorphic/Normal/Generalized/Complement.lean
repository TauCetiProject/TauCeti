/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Operator
public import TauCeti.LinearAlgebra.Projection.SplittingEquiv
import TauCeti.Geometry.Manifold.VectorBundle.Complementary.EquivOfIsCompl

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
two complements `W` and `W'`, the isomorphism `ψ = π_{W'}|_W : W ≃ W'` (`Submodule.equivOfIsCompl`)
carries one operator to the other, `π_{W'} ∘ D_u ∘ ψ = ψ ∘ π_W ∘ D_u`
(`TauCeti.generalizedTangentComplementOperator_equivOfIsCompl`).

No regularity of the family `W` is needed for the first comparison, only that of the section. For
the second, `ψ ξ` has to be `C¹` as well, which holds when the projections onto `W'` form a `C¹`
family (`TauCeti.generalizedTangentComplementOperator_equivOfIsCompl_of_projection`). When `W` is
invariant under `J`, the isomorphism `W ≃ N_u` is complex linear
(`TauCeti.complementEquivGeneralizedNormal_toEndomorphism`). No metric is used: an orthogonal
complement is one example of `W`.

## Main definitions

* `TauCeti.generalizedTangentComplementOperator`: the operator `π_W ∘ D_u` on sections of `W`.
* `TauCeti.complementEquivGeneralizedNormal`: the isomorphism `W x ≃ N_u(x)`.

## Main results

* `TauCeti.generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal`: the operator
  `D_u^N` corresponds to `π_W ∘ D_u`.
* `TauCeti.generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal_eq_zero_iff`:
  the two operators have corresponding kernels.
* `TauCeti.generalizedTangentComplementOperator_equivOfIsCompl`,
  `TauCeti.generalizedTangentComplementOperator_equivOfIsCompl_of_projection`: independence of the
  complement.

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
@[simp]
theorem mk_generalizedTangentComplementOperator (ξ : Π x, W x) (x : S)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (Submodule.Quotient.mk
      (generalizedTangentComplementOperator hW J ξ x v : TangentSpace I (u x)) :
      TangentSpace I (u x) ⧸ generalizedTangentSpace I u x) =
      Submodule.Quotient.mk
        (normalizedManifoldCauchyRiemannLinearization u J
          (fun y ↦ (ξ y : TangentSpace I (u y))) x v) :=
  -- `π_W y` is `quotientEquivOfIsCompl [y]`, and `[quotientEquivOfIsCompl q] = q`.
  (congrArg (fun w : W x ↦ Submodule.Quotient.mk (p := generalizedTangentSpace I u x) w.val)
    (Submodule.quotientEquivOfIsCompl_apply_mk (hW x) _).symm).trans
    (Submodule.mk_quotientEquivOfIsCompl_apply (hW x) _)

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

/-- The inverse of `W x ≃ N_u(x)` sends a normal vector to its representative in `W x`, the
projection onto `W x` along `T_u` of any lift. -/
@[simp]
theorem complementEquivGeneralizedNormal_symm_apply (x : S)
    (n : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      (generalizedNormalComplexStructure hJu hne).Fiber x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (complementEquivGeneralizedNormal hW hJu hne x).symm n =
      Submodule.quotientEquivOfIsCompl _ _ (hW x)
        ((generalizedNormalComplexStructure hJu hne).fiberEquiv x n) :=
  (rfl)

/-- The isomorphisms of two complements with `N_u` differ by `ψ = π_{W'}|_W`. -/
theorem complementEquivGeneralizedNormal_equivOfIsCompl (x : S) (w : W x) :
    complementEquivGeneralizedNormal hW' hJu hne x
        (Submodule.equivOfIsCompl (W x) (W' x) (generalizedTangentSpace I u x) (hW x).symm
          (hW' x).symm w) =
      complementEquivGeneralizedNormal hW hJu hne x w := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  apply ((K).fiberEquiv x).injective
  rw [fiberEquiv_complementEquivGeneralizedNormal, fiberEquiv_complementEquivGeneralizedNormal]
  exact (Submodule.Quotient.eq _).2 (Submodule.equivOfIsCompl_apply_sub_mem _ _ _ _ _ w)

/-- On a complement `W` of `T_u` invariant under `J`, the isomorphism `W ≃ N_u` is complex linear:
it sends `J w` to `i • [w]`. -/
theorem complementEquivGeneralizedNormal_toEndomorphism {x : S} (w : W x)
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
theorem generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal_eq_zero_iff
    {ξ : Π x, W x}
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
theorem generalizedTangentComplementOperator_equivOfIsCompl {ξ : Π x, W x} {x : S}
    (hξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y : TangentSpace I (u y))) y)
    (hψξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y
        (Submodule.equivOfIsCompl (W y) (W' y) (generalizedTangentSpace I u y) (hW y).symm
          (hW' y).symm (ξ y) : TangentSpace I (u y))) y)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    generalizedTangentComplementOperator hW' J
        (fun y ↦ Submodule.equivOfIsCompl (W y) (W' y) (generalizedTangentSpace I u y) (hW y).symm
          (hW' y).symm (ξ y)) x v =
      Submodule.equivOfIsCompl (W x) (W' x) (generalizedTangentSpace I u x) (hW x).symm
        (hW' x).symm (generalizedTangentComplementOperator hW J ξ x v) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  -- Both sides correspond to `D_u^N [ξ]` under `W' ≃ N_u`.
  apply (complementEquivGeneralizedNormal hW' hJu hne x).injective
  rw [← generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal hW' hJu hne hψξ,
    complementEquivGeneralizedNormal_equivOfIsCompl hW hW',
    ← generalizedNormalCauchyRiemannOperator_complementEquivGeneralizedNormal hW hJu hne hξ]
  -- The two sections of `N_u` passed to `D_u^N` agree pointwise.
  rw [funext fun y ↦ complementEquivGeneralizedNormal_equivOfIsCompl hW hW' hJu hne y (ξ y)]

include hJu hne in
/-- **Independence of the complement, for a `C¹` complement.** Let `W` and `W'` be two complements
of the generalized tangent bundle `T_u` in `u*TN` and `ψ = π_{W'}|_W : W ≃ W'`. If near `x` the
projections onto `W'` along `T_u` agree with a family `π'` of endomorphisms of `u*TN` that is `C¹`,
then `π_{W'} (D_u (ψ ξ)) = ψ (π_W (D_u ξ))` at `x` for every section `ξ` of `W` that is `C¹` near
`x`. -/
theorem generalizedTangentComplementOperator_equivOfIsCompl_of_projection {ξ : Π x, W x} {x : S}
    {π' : Π y, V y →L[ℝ] V y}
    (hπ' : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y ↦ V y →L[ℝ] V y) y (π' y)) y)
    (hπW' : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I (u y), π' y w =
      (W' y).projection (generalizedTangentSpace I u y) (hW' y).symm w)
    (hξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y : TangentSpace I (u y))) y)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    generalizedTangentComplementOperator hW' J
        (fun y ↦ Submodule.equivOfIsCompl (W y) (W' y) (generalizedTangentSpace I u y) (hW y).symm
          (hW' y).symm (ξ y)) x v =
      Submodule.equivOfIsCompl (W x) (W' x) (generalizedTangentSpace I u x) (hW x).symm
        (hW' x).symm (generalizedTangentComplementOperator hW J ξ x v) := by
  refine generalizedTangentComplementOperator_equivOfIsCompl hW hW' hJu hne hξ ?_ v
  filter_upwards [hπ', hπW'.eventually_nhds, hξ] with y hy hyW hyξ
  exact contMDiffAt_equivOfIsCompl_of_projection (b := id) (E := V) hW hW' hy hyW hyξ

end TauCeti
