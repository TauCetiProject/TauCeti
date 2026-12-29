/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.OneForm
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior

/-!
# The Hodge star of tensorial one-forms over an oriented surface

Let `P → M` be a principal `G`-bundle over an oriented Riemannian surface. Tensorial one-forms on
`P` with values in the Lie algebra correspond to one-forms on `M` with values in the adjoint bundle
(`TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection`). This file transports the Hodge star
`★ α = -α ∘ J` of the latter (`TauCeti.Manifold.Orientation.oneFormHodgeStar`) to the former.

## Main definitions

* `TauCeti.PrincipalBundle.adOneFormHodgeStar`: the Hodge star of tensorial one-forms over a
  surface.

## Main results

* `TauCeti.PrincipalBundle.adOneFormHodgeStar_adOneFormHodgeStar`: `★ ★ a = -a`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §4 (the star operator on one-forms with values in
  the adjoint bundle over a Riemann surface).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.PrincipalBundle

open AssociatedBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  (o : Manifold.Orientation IB M (Fin 2))

/-- **The Hodge star of tensorial one-forms** over an oriented Riemannian surface, that of the
corresponding one-forms with values in the adjoint bundle. -/
def adOneFormHodgeStar : adTensorialForms G P IB IG 1 →ₗ[ℝ] adTensorialForms G P IB IG 1 :=
  adTensorialOneFormsEquivSection.symm.toLinearMap ∘ₗ o.oneFormHodgeStar ∘ₗ
    adTensorialOneFormsEquivSection.toLinearMap

@[simp]
theorem adTensorialOneFormsEquivSection_adOneFormHodgeStar (a : adTensorialForms G P IB IG 1) :
    adTensorialOneFormsEquivSection (adOneFormHodgeStar o a) =
      o.oneFormHodgeStar (adTensorialOneFormsEquivSection a) :=
  adTensorialOneFormsEquivSection.apply_symm_apply _

/-- The square of the Hodge star on tensorial one-forms over a surface is `-1`. -/
@[simp]
theorem adOneFormHodgeStar_adOneFormHodgeStar (a : adTensorialForms G P IB IG 1) :
    adOneFormHodgeStar o (adOneFormHodgeStar o a) = -a :=
  adTensorialOneFormsEquivSection.injective <| by
    rw [adTensorialOneFormsEquivSection_adOneFormHodgeStar,
      adTensorialOneFormsEquivSection_adOneFormHodgeStar, o.oneFormHodgeStar_oneFormHodgeStar]
    exact (LinearMap.map_neg (adTensorialOneFormsEquivSection (P := P)).toLinearMap a).symm

end TauCeti.PrincipalBundle
