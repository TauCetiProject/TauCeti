/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer

/-!
# Curvature pairings with coadjoint-fixed covectors

Let `G` be a finite-dimensional real Lie group with Lie algebra `𝔤`, and let `β` be the bracket of
`𝔤`, read on the model space. A covector `ν ∈ 𝔤*` fixed by the coadjoint action vanishes on all
brackets (`TauCeti.Lie.apply_lie_eq_zero_of_apply_adjointContinuousLinearMap_eq`). So pairing the
curvature `F_α = dα + ½ [α ∧ α]` (`TauCeti.gaugeCurvature`) of a `𝔤`-valued one-form `α` with `ν`
kills the bracket term, and the real two-form `⟨ν, F_α⟩` is the exact form `d⟨ν, α⟩`.

The pairing `⟨ν, A⟩` of a `𝔤`-valued form `A` that transforms by the adjoint action,
`f^* A = Ad(g) ∘ A`, is pulled back by `f` to the pairing `⟨Ad*_(g⁻¹) ν, A⟩` with the moved
covector, so it is preserved by `f` when `g` fixes `ν`. This is the invariance of `⟨ν, A⟩` for a
connection form `A` and a coadjoint-fixed `ν`, which also pairs the fundamental vector field `ξ_M`
with `-ν(ξ)` when `A(ξ_M) = -ξ`.

## Main results

* `TauCeti.Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ`: `⟨ν, F_α⟩ = d⟨ν, α⟩` for a
  coadjoint-fixed `ν` and every `𝔤`-valued one-form `α`.
* `TauCeti.Lie.mpullback_mapCoeff_eq_coadjointRepresentation`: a self-map `f` with
  `f^* A = Ad(g) ∘ A` pulls `⟨ν, A⟩` back to `⟨Ad*_(g⁻¹) ν, A⟩`.
* `TauCeti.Lie.mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq`: such an `f` preserves
  `⟨ν, A⟩` when `Ad*_g ν = ν`.
* `TauCeti.Lie.mapCoeff_apply_eq_neg_of_apply_eq_neg`: if `A(v) = -ξ`, then `⟨ν, A⟩(v) = -ν(ξ)`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (curvature forms and the structure equation).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' 2 M]

/-- **The curvature pairing with a coadjoint-fixed covector is exact.** Let `β` be the bracket of
the Lie algebra `𝔤` of `G`, read on the model space, and let `ν ∈ 𝔤*` be fixed by the coadjoint
action. Then `ν` vanishes on all brackets, so pairing the curvature `F_α = dα + ½ [α ∧ α]` of a
`𝔤`-valued one-form `α` with `ν` gives the exterior derivative: `⟨ν, F_α⟩ = d⟨ν, α⟩`. -/
theorem mapCoeff_gaugeCurvature_eq_mextDerivₗ {β : E →L[ℝ] E →L[ℝ] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hν : ∀ g : G, coadjointRepresentation ℝ I G g ν = ν) (α : SmoothForm I' M E 1) :
    SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) (gaugeCurvature β α) =
      mextDerivₗ I' 1 (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) α) := by
  -- `ν`, read on the model space, is `Ad`-invariant, so it vanishes on `β a b = ⁅a, b⁆`.
  exact TauCeti.mapCoeff_gaugeCurvature_eq_mextDerivₗ β _ (fun a b ↦ (congrArg _ (hβ a b)).trans
    (apply_lie_eq_zero_of_apply_adjointContinuousLinearMap_eq
      (fun g ↦ toContinuousLinearMap_apply_adjointContinuousLinearMap (hν g)) a b)) α

/-! ### Pairings of `Ad`-equivariant forms with covectors -/

section Pairing

variable {k : ℕ} {A : SmoothForm I' M E k}

/-- **A self-map moves the covector paired with an `Ad`-equivariant form.** If a smooth self-map
`f` of `M` pulls a `𝔤`-valued form `A` back to `Ad(g) ∘ A`, then it pulls the real form `⟨ν, A⟩`
back to `⟨ν ∘ Ad(g), A⟩ = ⟨Ad*_(g⁻¹) ν, A⟩`. -/
theorem mpullback_mapCoeff_eq_coadjointRepresentation {f : M → M} {hf : ContMDiff I' I' ∞ f}
    {g : G} (hA : SmoothForm.mpullback f hf A =
      SmoothForm.mapCoeff (F := E) (G := E) (adjointContinuousLinearMap (I := I) g) A)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    SmoothForm.mpullback f hf (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) A) =
      SmoothForm.mapCoeff (F := E)
        (LinearMap.toContinuousLinearMap (coadjointRepresentation ℝ I G g⁻¹ ν)) A := by
  -- `ν ∘ Ad(g) = Ad*_(g⁻¹) ν`, read as continuous linear maps of the model space.
  have hνg : (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ).comp
      (adjointContinuousLinearMap (I := I) g) =
        LinearMap.toContinuousLinearMap (coadjointRepresentation ℝ I G g⁻¹ ν) := by
    ext X
    -- On the model space, `toContinuousLinearMap` of a covector evaluates as the covector. The
    -- goal applies `toContinuousLinearMap`, which expects `E →ₗ[ℝ] ℝ`, to the covector
    -- `ν : Module.Dual ℝ (GroupLieAlgebra I G)`, so it is not type-correct at the transparency of
    -- `rw` and `simp`: neither `ContinuousLinearMap.comp_apply` nor
    -- `toContinuousLinearMap_dual_apply` rewrites it, and `change` reads it through the synonym.
    change ν (adjointContinuousLinearMap (I := I) g X) = coadjointRepresentation ℝ I G g⁻¹ ν X
    rw [coadjointRepresentation_apply, inv_inv]
  rw [SmoothForm.mpullback_mapCoeff, hA, ← LinearMap.comp_apply,
    ← SmoothForm.mapCoeff_comp (F := E) (G := E) (LinearMap.toContinuousLinearMap ν)
      (adjointContinuousLinearMap (I := I) g)]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ SmoothForm.mapCoeff L A) hνg

/-- **The pairing of an `Ad`-equivariant form with a fixed covector is invariant.** If a smooth
self-map `f` of `M` pulls a `𝔤`-valued form `A` back to `Ad(g) ∘ A` and `Ad*_g ν = ν`, then `f`
preserves the real form `⟨ν, A⟩`. -/
theorem mpullback_mapCoeff_eq_self_of_coadjointRepresentation_eq {f : M → M}
    {hf : ContMDiff I' I' ∞ f} {g : G} (hA : SmoothForm.mpullback f hf A =
      SmoothForm.mapCoeff (F := E) (G := E) (adjointContinuousLinearMap (I := I) g) A)
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} (hν : coadjointRepresentation ℝ I G g ν = ν) :
    SmoothForm.mpullback f hf (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) A) =
      SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) A := by
  rw [mpullback_mapCoeff_eq_coadjointRepresentation hA, ← hν, Representation.inv_self_apply, hν]

end Pairing

omit [LieGroup I ∞ G] in
/-- **Pairing a value `-ξ` of a `𝔤`-valued one-form with a covector.** If a `𝔤`-valued one-form
`A` takes the value `-ξ` on a tangent vector `v`, then the real one-form `⟨ν, A⟩` takes the value
`-ν(ξ)` on `v`. For a connection form, `v` is the fundamental vector field `ξ_M`. -/
theorem mapCoeff_apply_eq_neg_of_apply_eq_neg {A : SmoothForm I' M E 1} {x : M}
    {v : TangentSpace I' x} {ξ : GroupLieAlgebra I G} (h : A.val x ![v] = -ξ)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) A).val x ![v] = -ν ξ := by
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, h, toContinuousLinearMap_dual_apply,
    map_neg]

end TauCeti.Lie
