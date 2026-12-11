/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Products of diffeomorphisms in the product charts with values in `E × E'`

Mathlib's product of diffeomorphisms `Diffeomorph.prodCongr` is a diffeomorphism for the product
models `I.prod J`, whose charts take values in the type synonym `ModelProd E E'`. Constructions
defined only for manifolds modelled on a normed space `F` with the model `𝓘(𝕜, F)`, such as
adapted pseudo-gradients and their Morse data, read a product `M × N` in the product charts with
values in the normed space `E × E'` (`TauCeti.chartedSpaceProd`, a local instance). This file
supplies the product of two diffeomorphisms for those charts and the model `𝓘(𝕜, E × E')`
(`Diffeomorph.prodCongrChartedSpaceProd`), and computes its differential and the pullback of
product vector fields along it.

* The underlying map is `Prod.map h₁ h₂` (`Diffeomorph.coe_prodCongrChartedSpaceProd`), and the
  inverse is the product of the inverses (`Diffeomorph.prodCongrChartedSpaceProd_symm`). The body
  of the definition is exposed, so that a function `f ∘ Prod.fst + g ∘ Prod.snd` composed with the
  product of `h₁` and `h₂` reduces to `(f ∘ h₁) ∘ Prod.fst + (g ∘ h₂) ∘ Prod.snd`, and the
  critical points and Morse charts of the two functions have the same types.
* Its differential at `z` is the product of the differentials of `h₁` at `z.1` and of `h₂` at
  `z.2` (`Diffeomorph.mfderiv_prodCongrChartedSpaceProd`).
* The pullback of a product field `(X, Y)` is the product of the pullbacks
  (`TauCeti.Manifold.mpullback_prodCongrChartedSpaceProd_prodVectorField`).
-/

public section

open scoped ContDiff Manifold

attribute [local instance low] TauCeti.chartedSpaceProd

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' F F' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {M N M' N' : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
  [TopologicalSpace M'] [ChartedSpace F M'] [TopologicalSpace N'] [ChartedSpace F' N']
  {n : ℕ∞ω}

/-- The product of two diffeomorphisms, for the product charts with values in `E × E'` and in
`F × F'` (`TauCeti.chartedSpaceProd`) and the models `𝓘(𝕜, E × E')` and `𝓘(𝕜, F × F')`: the
counterpart of Mathlib's `Diffeomorph.prodCongr` for these charts. -/
-- The body is exposed: the composite of a function on `M' × N'` with this diffeomorphism must
-- reduce to the composite with `Prod.map h₁ h₂`, so that the critical points and Morse charts of
-- the two composites have the same types.
@[expose]
def prodCongrChartedSpaceProd (h₁ : M ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ M')
    (h₂ : N ≃ₘ^n⟮𝓘(𝕜, E'), 𝓘(𝕜, F')⟯ N') :
    (M × N) ≃ₘ^n⟮𝓘(𝕜, E × E'), 𝓘(𝕜, F × F')⟯ (M' × N') where
  toEquiv := h₁.toEquiv.prodCongr h₂.toEquiv
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
    exact (h₁.contMDiff.comp contMDiff_fst).prodMk (h₂.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
    exact (h₁.symm.contMDiff.comp contMDiff_fst).prodMk (h₂.symm.contMDiff.comp contMDiff_snd)

variable (h₁ : M ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ M') (h₂ : N ≃ₘ^n⟮𝓘(𝕜, E'), 𝓘(𝕜, F')⟯ N')

/-- The product of two diffeomorphisms acts factorwise. -/
@[simp]
theorem coe_prodCongrChartedSpaceProd : ⇑(h₁.prodCongrChartedSpaceProd h₂) = Prod.map h₁ h₂ :=
  (rfl)

/-- The inverse of the product of two diffeomorphisms is the product of their inverses. -/
@[simp]
theorem prodCongrChartedSpaceProd_symm :
    (h₁.prodCongrChartedSpaceProd h₂).symm = h₁.symm.prodCongrChartedSpaceProd h₂.symm :=
  (rfl)

/-- **The differential of a product of diffeomorphisms** at `z` is the product of the differentials
of the factors at `z.1` and at `z.2`. -/
theorem mfderiv_prodCongrChartedSpaceProd (hn : n ≠ 0) (z : M × N) :
    mfderiv 𝓘(𝕜, E × E') 𝓘(𝕜, F × F') (h₁.prodCongrChartedSpaceProd h₂) z =
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) h₁ z.1).prodMap (mfderiv 𝓘(𝕜, E') 𝓘(𝕜, F') h₂ z.2) := by
  rw [coe_prodCongrChartedSpaceProd, modelWithCornersSelf_prod, modelWithCornersSelf_prod]
  exact mfderiv_prodMap (h₁.mdifferentiable hn _) (h₂.mdifferentiable hn _)

end Diffeomorph

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' F F' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {M N M' N' : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
  [TopologicalSpace M'] [ChartedSpace F M'] [TopologicalSpace N'] [ChartedSpace F' N']
  {n : ℕ∞ω}

/-- **The pullback of a product field along a product of diffeomorphisms** is the product of the
pullbacks: `(h₁ × h₂)^* (X, Y) = (h₁^* X, h₂^* Y)`. -/
theorem mpullback_prodCongrChartedSpaceProd_prodVectorField
    (h₁ : M ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ M') (h₂ : N ≃ₘ^n⟮𝓘(𝕜, E'), 𝓘(𝕜, F')⟯ N') (hn : n ≠ 0)
    (X : (x : M') → TangentSpace 𝓘(𝕜, F) x) (Y : (y : N') → TangentSpace 𝓘(𝕜, F') y) :
    VectorField.mpullback 𝓘(𝕜, E × E') 𝓘(𝕜, F × F') (h₁.prodCongrChartedSpaceProd h₂)
        (prodVectorField X Y) =
      prodVectorField (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, F) h₁ X)
        (VectorField.mpullback 𝓘(𝕜, E') 𝓘(𝕜, F') h₂ Y) := by
  funext z
  -- Both sides are carried to `(X (h₁ z.1), Y (h₂ z.2))` by the invertible differential at `z`.
  refine ((h₁.prodCongrChartedSpaceProd h₂).isInvertible_mfderiv (x := z) hn).injective ?_
  refine ((h₁.prodCongrChartedSpaceProd h₂).mfderiv_apply_mpullback hn _ z).trans ?_
  rw [Diffeomorph.mfderiv_prodCongrChartedSpaceProd _ _ hn]
  refine Prod.ext ?_ ?_
  · refine (prodVectorField_fst X Y _).trans <|
      (h₁.mfderiv_apply_mpullback hn X z.1).symm.trans ?_
    exact (congrArg (fun v : E ↦ mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) h₁ z.1 v)
      (prodVectorField_fst _ _ z)).symm
  · refine (prodVectorField_snd X Y _).trans <|
      (h₂.mfderiv_apply_mpullback hn Y z.2).symm.trans ?_
    exact (congrArg (fun v : E' ↦ mfderiv 𝓘(𝕜, E') 𝓘(𝕜, F') h₂ z.2 v)
      (prodVectorField_snd _ _ z)).symm

end TauCeti.Manifold
