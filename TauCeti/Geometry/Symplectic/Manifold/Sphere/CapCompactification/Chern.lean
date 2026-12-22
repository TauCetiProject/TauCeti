/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.Sqrt
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.PartialDiffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.CapCompactification.Seed
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Chern

/-!
# The seed spheres of the capped manifold have first Chern number `2`

Let `X′` be the capped manifold `TauCeti.IsStandardEnd.CapCompactification` of a four-manifold `X`
with a standard end and a nondegenerate two-form, glued from a core of `X` and the cap of
`S²(a) × S²(a)` outside a closed polydisc of radius `r`. The leaves `S² × {w}` and `{w} × S²` of
the cap, for `w` outside the closed disc of radius `r`, and in particular the two spheres at
infinity, seed the moduli spaces of holomorphic spheres in the two ruling classes of `X′`. This
file shows that they have first Chern number `2` for the two-form of `X′`
(`TauCeti.IsStandardEnd.firstChernHom_capCompactificationForm_map_capMap_prodMk_const` and
`TauCeti.IsStandardEnd.firstChernHom_capCompactificationForm_map_capMap_const_prodMk`). This is
the value `c₁ = 2` of the two ruling classes, which gives their one-marked moduli spaces the
expected dimension `2n + 2 c₁ - 4 = 4`, the dimension of `X′`.

The inclusion of the cap into `X′` is symplectic for the product form
(`TauCeti.IsStandardEnd.eval₂_capCompactificationForm_capMap`), so it preserves the first Chern
numbers of spheres in the cap
(`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_eval₂_mfderiv_eq`,
`TauCeti.IsStandardEnd.firstChernHom_capCompactificationForm_map_capMap`), and the leaves
of `S²(a) × S²(a)` have first Chern number `2`
(`TauCeti.firstChernHom_smul_fubiniStudyForm_prod_map_prodMk_const`).

## Main results

* `TauCeti.IsStandardEnd.firstChernHom_capCompactificationForm_map_capMap`: the inclusion of the
  cap into `X′` preserves first Chern numbers of spheres in the cap.
* `TauCeti.IsStandardEnd.firstChernHom_capCompactificationForm_map_capMap_prodMk_const`: the
  horizontal leaves `S² × {w}` of the cap have first Chern number `2` in `X′`.
* `TauCeti.IsStandardEnd.firstChernHom_capCompactificationForm_map_capMap_const_prodMk`: the
  vertical leaves `{w} × S²` of the cap have first Chern number `2` in `X′`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347 (the recognition of the standard symplectic `ℝ⁴`).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
-/

public section

open scoped Manifold ContDiff Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti

namespace IsStandardEnd

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ModelProd ℂ ℂ) X] [T2Space X]
  [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X]
  {φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞}
  (hφ : IsStandardEnd φ) {r R a : ℝ} (hr : ∀ z : ℂ × ℂ, r < ‖z‖ → z ∈ φ.source) (hR₀ : 0 < R)
  (hrR : r < R) (hRa : R < √(a / Real.pi))
  {σ : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X}
  (hσ : ∀ z ∈ φ.source, ∀ v w : ℂ × ℂ,
    σ.eval₂ (φ z) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z w) =
      stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)
  (hσn : σ.IsNondegenerate) {w : OnePoint ℂ}
  (hw : w ∈ (OnePoint.areaDiscChart a).source → r < ‖OnePoint.areaDiscChart a w‖)

/-- **The inclusion of the cap preserves first Chern numbers.** Let `f : Y → S²(a) × S²(a)` be
continuous with values in the cap, and `g = capMap ∘ f` its image in `X′`. Then the first Chern
number of the two-form of `X′` on the image under `g` of a class `b ∈ π₂(Y, y)` is that of the
product form of `S²(a) × S²(a)` on its image under `f`. -/
theorem firstChernHom_capCompactificationForm_map_capMap {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, OnePoint ℂ × OnePoint ℂ)) (g : C(Y, hφ.CapCompactification hr hR₀ hrR hRa))
    (hf : ∀ y, f y ∈ polydiscCap (hrR.trans hRa)) (hg : ∀ y, g y = hφ.capMap hr hR₀ hrR hRa (f y))
    (y : Y) (b : HomotopyGroup (Fin 2) Y y) :
    (hφ.isNondegenerate_capCompactificationForm hr hR₀ hrR hRa hσ hσn).firstChernHom (g y)
        (.ofMul (HomotopyGroup.map g rfl b)) =
      (isSymplectic_prod_smul_fubiniStudyForm (Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le
        hRa).ne').isNondegenerate.firstChernHom (f y) (.ofMul (HomotopyGroup.map f rfl b)) :=
  SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_eval₂_mfderiv_eq _ _
    (hφ.capMap hr hR₀ hrR hRa)
    (fun y hy ↦ hφ.eval₂_capCompactificationForm_capMap hr hR₀ hrR hRa hσ
      (by rwa [capMap_source] at hy))
    f g (fun y ↦ by rw [capMap_source]; exact hf y) hg y b

/-- **The horizontal seed spheres have first Chern number `2`.** For `w` outside the closed disc
of radius `r`, the image `z ↦ capMap (z, w)` in `X′` of the leaf `S² × {w}` of the cap, for
instance the sphere `S² × {∞}` at infinity, has first Chern number `2` for the two-form of
`X′`. -/
theorem firstChernHom_capCompactificationForm_map_capMap_prodMk_const :
    (hφ.isNondegenerate_capCompactificationForm hr hR₀ hrR hRa hσ hσn).firstChernHom
        (hφ.capMap hr hR₀ hrR hRa (OnePoint.infty, w))
        (.ofMul (HomotopyGroup.map ⟨fun z ↦ hφ.capMap hr hR₀ hrR hRa (z, w),
            (hφ.contMDiff_capMap_prodMk_const hr hR₀ hrR hRa hw).continuous⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 := by
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  exact (hφ.firstChernHom_capCompactificationForm_map_capMap hr hR₀ hrR hRa hσ hσn
    ⟨(·, w), continuous_id.prodMk continuous_const⟩
    ⟨fun z ↦ hφ.capMap hr hR₀ hrR hRa (z, w),
      (hφ.contMDiff_capMap_prodMk_const hr hR₀ hrR hRa hw).continuous⟩
    (prodMk_mem_polydiscCap_of_snd _ hw) (fun _ ↦ rfl) OnePoint.infty _).trans
      (firstChernHom_smul_fubiniStudyForm_prod_map_prodMk_const ha
        (OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne') w)

/-- **The vertical seed spheres have first Chern number `2`.** For `w` outside the closed disc of
radius `r`, the image `z ↦ capMap (w, z)` in `X′` of the leaf `{w} × S²` of the cap, for instance
the sphere `{∞} × S²` at infinity, has first Chern number `2` for the two-form of `X′`. -/
theorem firstChernHom_capCompactificationForm_map_capMap_const_prodMk :
    (hφ.isNondegenerate_capCompactificationForm hr hR₀ hrR hRa hσ hσn).firstChernHom
        (hφ.capMap hr hR₀ hrR hRa (w, OnePoint.infty))
        (.ofMul (HomotopyGroup.map ⟨fun z ↦ hφ.capMap hr hR₀ hrR hRa (w, z),
            (hφ.contMDiff_capMap_const_prodMk hr hR₀ hrR hRa hw).continuous⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 := by
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  exact (hφ.firstChernHom_capCompactificationForm_map_capMap hr hR₀ hrR hRa hσ hσn
    ⟨(w, ·), continuous_const.prodMk continuous_id⟩
    ⟨fun z ↦ hφ.capMap hr hR₀ hrR hRa (w, z),
      (hφ.contMDiff_capMap_const_prodMk hr hR₀ hrR hRa hw).continuous⟩
    (prodMk_mem_polydiscCap_of_fst _ hw) (fun _ ↦ rfl) OnePoint.infty _).trans
      (firstChernHom_prod_smul_fubiniStudyForm_map_const_prodMk ha
        (OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne') w)

end IsStandardEnd

end TauCeti
