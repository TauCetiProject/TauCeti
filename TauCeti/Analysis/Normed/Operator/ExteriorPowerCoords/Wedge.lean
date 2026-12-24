/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.ExteriorPowerCoords
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic

/-!
# Wedge products in coordinates

For `p + q = n`, the wedge product `⋀ᵖ (𝕜ᵐ) ⊗ ⋀^q (𝕜ᵐ) → ⋀ⁿ (𝕜ᵐ)` is read in the coordinates
`exteriorPower.piEquiv` of the exterior powers and `TauCeti.piTensorEquiv` of the tensor product as
the continuous linear operator `exteriorPower.wedgeCoords 𝕜 m p q n h`. It intertwines the Kronecker
product of the `p`th and `q`th compound matrices of an operator with its `n`th compound matrix
(`exteriorPower.wedgeCoords_comp_kronecker`), so it defines a wedge product on the exterior powers
of vector bundles presented by finite coordinate charts.

When `𝕜ᵐ` is the direct sum of the images of `𝕜ᵃ` and `𝕜ᵇ` under operators `f` and `g`, the wedge
products of the images of `⋀ⁱ (𝕜ᵃ)` and `⋀ⁿ⁻ⁱ (𝕜ᵇ)`, for `i = 0, …, n`, identify
`⨁ᵢ ⋀ⁱ (𝕜ᵃ) ⊗ ⋀ⁿ⁻ⁱ (𝕜ᵇ)` with `⋀ⁿ (𝕜ᵐ)`
(`exteriorPower.bijective_sum_wedgeCoords_kronecker`). This is
`TauCeti.exteriorPower.prodEquivTensor` in coordinates.

## Main definitions

* `exteriorPower.wedgeCoords`: the wedge product of exterior powers of `𝕜ᵐ`, in coordinates.

## Main results

* `exteriorPower.coe_piEquiv_symm_wedgeCoords`: it is the product of the exterior algebra.
* `exteriorPower.wedgeCoords_comp_kronecker`: naturality.
* `exteriorPower.bijective_sum_wedgeCoords_kronecker`: the exterior powers of a direct sum.
-/

public section

open scoped TensorProduct
open TauCeti

namespace exteriorPower

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- The coordinates of `⋀ᵖ (𝕜ᵃ) ⊗ ⋀^q (𝕜ᵇ)`. -/
private noncomputable def tensorCoords (a b p q : ℕ) :
    (⋀[𝕜]^p (Fin a → 𝕜) ⊗[𝕜] ⋀[𝕜]^q (Fin b → 𝕜)) ≃ₗ[𝕜] (Fin (a.choose p * b.choose q) → 𝕜) :=
  TensorProduct.congr (piEquiv 𝕜 a p) (piEquiv 𝕜 b q) ≪≫ₗ piTensorEquiv 𝕜 _ _

/-- The wedge product `⋀ᵖ (𝕜ᵐ) ⊗ ⋀^q (𝕜ᵐ) → ⋀ⁿ (𝕜ᵐ)`, for `p + q = n`, in the coordinates
`exteriorPower.piEquiv` and `TauCeti.piTensorEquiv`. -/
noncomputable def wedgeCoords (m p q n : ℕ) (h : p + q = n) :
    (Fin (m.choose p * m.choose q) → 𝕜) →L[𝕜] (Fin (m.choose n) → 𝕜) :=
  ⟨(piEquiv 𝕜 m n).toLinearMap ∘ₗ map n (LinearMap.id.coprod LinearMap.id) ∘ₗ
    TauCeti.exteriorPower.wedgeTensor 𝕜 (Fin m → 𝕜) (Fin m → 𝕜) p q n h ∘ₗ
      (tensorCoords 𝕜 m m p q).symm.toLinearMap, LinearMap.continuous_on_pi _⟩

variable {𝕜} {a b m m' p q n : ℕ}

private theorem wedgeCoords_apply (h : p + q = n) (v : Fin (m.choose p * m.choose q) → 𝕜) :
    wedgeCoords 𝕜 m p q n h v = piEquiv 𝕜 m n (map n (LinearMap.id.coprod LinearMap.id)
      (TauCeti.exteriorPower.wedgeTensor 𝕜 (Fin m → 𝕜) (Fin m → 𝕜) p q n h
        ((tensorCoords 𝕜 m m p q).symm v))) :=
  (rfl)

/-- `exteriorPower.wedgeCoords` is the product of the exterior algebra: it sends the coordinates of
`x ⊗ y` to those of `x ∧ y`. -/
theorem coe_piEquiv_symm_wedgeCoords (h : p + q = n) (x : ⋀[𝕜]^p (Fin m → 𝕜))
    (y : ⋀[𝕜]^q (Fin m → 𝕜)) :
    ((piEquiv 𝕜 m n).symm (wedgeCoords 𝕜 m p q n h
        (piTensorEquiv 𝕜 _ _ (piEquiv 𝕜 m p x ⊗ₜ piEquiv 𝕜 m q y))) :
      ExteriorAlgebra 𝕜 (Fin m → 𝕜)) = x * y := by
  have hxy : (tensorCoords 𝕜 m m p q).symm
      (piTensorEquiv 𝕜 _ _ (piEquiv 𝕜 m p x ⊗ₜ piEquiv 𝕜 m q y)) = x ⊗ₜ y :=
    (LinearEquiv.symm_apply_eq _).2 (by simp [tensorCoords])
  rw [wedgeCoords_apply, hxy, LinearEquiv.symm_apply_apply, coe_map,
    TauCeti.exteriorPower.coe_wedgeTensor_tmul, map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, LinearMap.coprod_inl,
    LinearMap.coprod_inr, ExteriorAlgebra.map_id, AlgHom.id_apply, AlgHom.id_apply]

private theorem tensorCoords_symm_kronecker (f : (Fin a → 𝕜) →L[𝕜] (Fin m → 𝕜))
    (g : (Fin b → 𝕜) →L[𝕜] (Fin m' → 𝕜)) (v : Fin (a.choose p * b.choose q) → 𝕜) :
    (tensorCoords 𝕜 m m' p q).symm
        ((f.exteriorPowerCoords p).kronecker (g.exteriorPowerCoords q) v) =
      TensorProduct.map (map p (f : (Fin a → 𝕜) →ₗ[𝕜] _)) (map q (g : (Fin b → 𝕜) →ₗ[𝕜] _))
        ((tensorCoords 𝕜 a b p q).symm v) := by
  obtain ⟨t, rfl⟩ := (tensorCoords 𝕜 a b p q).surjective v
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul x y =>
    rw [← (piTensorEquiv 𝕜 _ _).symm.injective.eq_iff,
      ContinuousLinearMap.piTensorEquiv_symm_kronecker_apply]
    simp [tensorCoords]

/-- In coordinates, the wedge product of the images of `⋀ᵖ (𝕜ᵃ)` under `f` and of `⋀^q (𝕜ᵇ)` under
`g` is the image under `(x, y) ↦ f x + g y` of the wedge product in `⋀ⁿ (𝕜ᵃ × 𝕜ᵇ)`. -/
private theorem wedgeCoords_kronecker_apply (h : p + q = n) (f : (Fin a → 𝕜) →L[𝕜] (Fin m → 𝕜))
    (g : (Fin b → 𝕜) →L[𝕜] (Fin m → 𝕜)) (v : Fin (a.choose p * b.choose q) → 𝕜) :
    wedgeCoords 𝕜 m p q n h
        ((f.exteriorPowerCoords p).kronecker (g.exteriorPowerCoords q) v) =
      piEquiv 𝕜 m n (map n ((f : (Fin a → 𝕜) →ₗ[𝕜] _).coprod (g : (Fin b → 𝕜) →ₗ[𝕜] _))
        (TauCeti.exteriorPower.wedgeTensor 𝕜 _ _ p q n h ((tensorCoords 𝕜 a b p q).symm v))) := by
  rw [wedgeCoords_apply, tensorCoords_symm_kronecker,
    ← TauCeti.exteriorPower.map_prodMap_wedgeTensor_apply, ← LinearMap.comp_apply (map n _),
    ← map_comp, LinearMap.coprod_comp_prodMap, LinearMap.id_comp, LinearMap.id_comp]

/-- **Naturality of wedge products.** The wedge product intertwines the Kronecker product of the
compound matrices of `g` in degrees `p` and `q` with the compound matrix of `g` in degree
`p + q`. -/
theorem wedgeCoords_comp_kronecker (h : p + q = n) (g : (Fin m → 𝕜) →L[𝕜] (Fin m' → 𝕜)) :
    (wedgeCoords 𝕜 m' p q n h).comp
        ((g.exteriorPowerCoords p).kronecker (g.exteriorPowerCoords q)) =
      (g.exteriorPowerCoords n).comp (wedgeCoords 𝕜 m p q n h) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hg : (g : (Fin m → 𝕜) →ₗ[𝕜] (Fin m' → 𝕜)).coprod (g : (Fin m → 𝕜) →ₗ[𝕜] (Fin m' → 𝕜)) =
      (g : (Fin m → 𝕜) →ₗ[𝕜] (Fin m' → 𝕜)) ∘ₗ LinearMap.id.coprod LinearMap.id := by
    rw [LinearMap.comp_coprod, LinearMap.comp_id]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, wedgeCoords_kronecker_apply,
    wedgeCoords_apply, ContinuousLinearMap.exteriorPowerCoords_apply,
    LinearMap.exteriorPowerCoords_piEquiv, hg, map_comp, LinearMap.comp_apply]

/-- **Exterior powers of a direct sum, in coordinates.** If `(x, y) ↦ f x + g y` is bijective from
`𝕜ᵃ × 𝕜ᵇ` to `𝕜ᵐ`, then the wedge products of the images of `⋀ⁱ (𝕜ᵃ)` under `f` and of `⋀ⁿ⁻ⁱ (𝕜ᵇ)`
under `g` identify `⨁ᵢ ⋀ⁱ (𝕜ᵃ) ⊗ ⋀ⁿ⁻ⁱ (𝕜ᵇ)` with `⋀ⁿ (𝕜ᵐ)`. -/
theorem bijective_sum_wedgeCoords_kronecker (n : ℕ) (f : (Fin a → 𝕜) →L[𝕜] (Fin m → 𝕜))
    (g : (Fin b → 𝕜) →L[𝕜] (Fin m → 𝕜)) (hfg : Function.Bijective (f.coprod g)) :
    Function.Bijective fun w : ∀ i : Fin (n + 1), Fin (a.choose i * b.choose (n - i)) → 𝕜 ↦
      ∑ i : Fin (n + 1), wedgeCoords 𝕜 m i (n - i) n (by omega)
        ((f.exteriorPowerCoords i).kronecker (g.exteriorPowerCoords (n - i)) (w i)) := by
  let s : ((Fin a → 𝕜) × (Fin b → 𝕜)) ≃ₗ[𝕜] (Fin m → 𝕜) :=
    .ofBijective (f.coprod g : _ →ₗ[𝕜] _) hfg
  let e := LinearEquiv.piCongrRight (fun i : Fin (n + 1) ↦ (tensorCoords 𝕜 a b i (n - i)).symm) ≪≫ₗ
    (DirectSum.linearEquivFunOnFintype 𝕜 _ _).symm ≪≫ₗ
      (TauCeti.exteriorPower.prodEquivTensor 𝕜 (Fin a → 𝕜) (Fin b → 𝕜) n).symm ≪≫ₗ
        s.exteriorPower n ≪≫ₗ piEquiv 𝕜 m n
  convert e.bijective using 1
  funext w
  have hw : (DirectSum.linearEquivFunOnFintype 𝕜 _ _).symm (LinearEquiv.piCongrRight
        (fun i : Fin (n + 1) ↦ (tensorCoords 𝕜 a b i (n - i)).symm) w) =
      ∑ i : Fin (n + 1), DirectSum.lof 𝕜 _ _ i ((tensorCoords 𝕜 a b i (n - i)).symm (w i)) := by
    rw [LinearEquiv.symm_apply_eq, map_sum]
    simp only [DirectSum.linearEquivFunOnFintype_lof, Finset.univ_sum_single]
    exact funext fun i ↦ LinearEquiv.piCongrRight_apply _ _ i
  have hs : s.toLinearMap = (f : (Fin a → 𝕜) →ₗ[𝕜] _).coprod (g : (Fin b → 𝕜) →ₗ[𝕜] _) :=
    ContinuousLinearMap.coe_coprod f g
  simp only [e, LinearEquiv.trans_apply, hw, map_sum, wedgeCoords_kronecker_apply,
    TauCeti.exteriorPower.prodEquivTensor_symm_lof,
    ← LinearEquiv.coe_toLinearMap (s.exteriorPower n), LinearEquiv.exteriorPower_toLinearMap, hs]

end exteriorPower
