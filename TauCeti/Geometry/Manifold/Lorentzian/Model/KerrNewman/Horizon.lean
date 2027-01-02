/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.KerrStar
public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Region
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# The horizons of the Kerr–Newman–(anti-)de Sitter family as hypersurfaces

In Kerr-star coordinates the level set `{r = r₀}` is the image of the map
`(v, θ, φ_*) ↦ (v, r₀, θ, φ_*)` from the open set `{0 < θ < π, ρ² ≠ 0}` of `ℝ³`. This map is a
smooth embedding in the region over any open set of radii that contains `r₀`. For `Ξ > 0`, where the
Kerr-star metric is defined, it is a null hypersurface of this metric exactly when `Δ_r(r₀) = 0`. So
each zero of `Δ_r`, simple or not, gives a horizon. The zero `r₀ = 0` is excluded for `a = 0`, where
`ρ² = 0` on all of the level.

## Main definitions

* `TauCeti.Manifold.knadsLevelDomain`: the coordinate domain `{0 < θ < π, ρ²(r₀, θ) ≠ 0}` of
  `{r = r₀}`.
* `TauCeti.Manifold.knadsLevelMap`: its parametrization `(v, θ, φ_*) ↦ (v, r₀, θ, φ_*)`.

## Main results

* `TauCeti.Manifold.isSmoothEmbedding_knadsLevelMap` and `TauCeti.Manifold.range_knadsLevelMap`: the
  parametrization is a smooth embedding with image `{r = r₀}`.
* `TauCeti.Manifold.isNullHypersurface_knadsLevelMap_iff`: for `Ξ > 0` the level set is a
  null hypersurface exactly when `Δ_r(r₀) = 0`.

## References

* P. Hintz, *Non-linear stability of the Kerr–Newman–de Sitter family of charged black holes*,
  Ann. PDE **4** (2018), §3.2.
* B. O'Neill, *The Geometry of Kerr Black Holes*, A K Peters (1995), Ch. 2.
-/

public section

noncomputable section

open Real Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-- The domain `{0 < θ < π, ρ²(r₀, θ) ≠ 0}` of the coordinates `(v, θ, φ_*)` of the level set
`{r = r₀}`. -/
def knadsLevelDomain (a r₀ : ℝ) : Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {y | y 1 ∈ Ioo 0 π ∧ knadsRhoSq a r₀ (y 1) ≠ 0}
  is_open' := (isOpen_Ioo.preimage (by fun_prop)).inter <| isOpen_ne_fun
    (((contDiff_knadsRhoSq (k := 0)).continuous).comp (by fun_prop :
      Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ (r₀, y 1))) continuous_const

variable {a r₀ : ℝ} {J : Opens ℝ}

@[simp]
theorem mem_knadsLevelDomain {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ knadsLevelDomain a r₀ ↔ y 1 ∈ Ioo 0 π ∧ knadsRhoSq a r₀ (y 1) ≠ 0 :=
  Iff.rfl

/-- The point with coordinates `v, θ, φ` is in the domain exactly when `0 < θ < π` and
`ρ²(r₀, θ) ≠ 0`. -/
theorem toLp_mem_knadsLevelDomain {v θ φ : ℝ} :
    !₂[v, θ, φ] ∈ knadsLevelDomain a r₀ ↔ θ ∈ Ioo 0 π ∧ knadsRhoSq a r₀ θ ≠ 0 := by
  simp [mem_knadsLevelDomain]

/-- The parametrization `(v, θ, φ_*) ↦ (v, r₀, θ, φ_*)` of the level set `{r = r₀}` in the region
over an open set of radii that contains `r₀`. -/
def knadsLevelMap (a : ℝ) (hr : r₀ ∈ J) (y : knadsLevelDomain a r₀) : knadsRegion a J :=
  ⟨!₂[(y : EuclideanSpace ℝ (Fin 3)) 0, r₀, (y : EuclideanSpace ℝ (Fin 3)) 1,
    (y : EuclideanSpace ℝ (Fin 3)) 2], toLp_mem_knadsRegion.mpr
      ⟨hr, mem_knadsLevelDomain.mp y.property⟩⟩

@[simp]
theorem coe_knadsLevelMap (hr : r₀ ∈ J) (y : knadsLevelDomain a r₀) :
    (knadsLevelMap a hr y : EuclideanSpace ℝ (Fin 4)) =
      !₂[(y : EuclideanSpace ℝ (Fin 3)) 0, r₀, (y : EuclideanSpace ℝ (Fin 3)) 1,
        (y : EuclideanSpace ℝ (Fin 3)) 2] :=
  (rfl)

/-- The image of the parametrization is the level set `{r = r₀}`. -/
theorem range_knadsLevelMap (hr : r₀ ∈ J) :
    range (knadsLevelMap a hr) = {x : knadsRegion a J | (x : EuclideanSpace ℝ (Fin 4)) 1 = r₀} := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    simp
  · have hx' : (x : EuclideanSpace ℝ (Fin 4)) 1 = r₀ := hx
    refine ⟨⟨!₂[(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 2,
      (x : EuclideanSpace ℝ (Fin 4)) 3],
      toLp_mem_knadsLevelDomain.mpr (hx' ▸ (mem_knadsRegion.mp x.property).2)⟩,
      Subtype.ext ?_⟩
    ext i
    fin_cases i <;> simp [hx']

/-- The level set is nonempty, except for `r₀ = 0` when `a = 0`. -/
theorem nonempty_knadsLevelDomain (h : a ≠ 0 ∨ r₀ ≠ 0) : Nonempty (knadsLevelDomain a r₀) := by
  obtain ⟨x, hx, hr⟩ := exists_mem_knadsRegion (I := ⊤) (Opens.mem_top r₀) h
  exact ⟨⟨!₂[x 0, x 2, x 3],
    toLp_mem_knadsLevelDomain.mpr (hr ▸ (mem_knadsRegion.mp hx).2)⟩⟩

/-- **The level set `{r = r₀}` is smoothly embedded.** -/
theorem isSmoothEmbedding_knadsLevelMap (hr : r₀ ∈ J) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (knadsLevelMap a hr) := by
  have hA : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) ↦ !₂[y 0, r₀, y 1, y 2] := by
    have h (j : Fin 3) : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) ↦ y j := by fun_prop
    refine contDiff_euclidean.mpr fun i ↦ ?_
    fin_cases i
    exacts [h 0, contDiff_const, h 1, h 2]
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (knadsLevelMap a hr) :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp hA.contDiffOn.contMDiff_comp_subtypeVal
  -- Forgetting the coordinate `r` is a smooth left inverse, up to the inclusion in `ℝ³`.
  have hB : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) ↦ !₂[x 0, x 2, x 3] := by
    have h (j : Fin 4) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) ↦ x j := by fun_prop
    refine contDiff_euclidean.mpr fun i ↦ ?_
    fin_cases i
    exacts [h 0, h 2, h 3]
  have hg := hB.contDiffOn.contMDiff_comp_subtypeVal (U := knadsRegion a J)
  have hgf : ((fun x : EuclideanSpace ℝ (Fin 4) ↦ !₂[x 0, x 2, x 3]) ∘ Subtype.val) ∘
      knadsLevelMap a hr = Subtype.val := by
    ext y i
    fin_cases i <;> simp
  have hemb := Manifold.IsSmoothEmbedding.of_opens (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞)
    (knadsLevelDomain a r₀)
  exact ⟨hf.isImmersion_of_isImmersion_comp (by simp) (fun _ ↦ hg.mdifferentiableAt (by simp))
    (hgf ▸ hemb.isImmersion), .of_comp hf.continuous hg.continuous (hgf ▸ hemb.isEmbedding)⟩

variable {M e Λ : ℝ} {k : ℕ∞ω}

/-- **The horizons are the level sets of `r` at the zeros of `Δ_r`**: the level set `{r = r₀}` is a
null hypersurface of the Kerr-star metric exactly when `Δ_r(r₀) = 0`. The zero need not be simple.
For `a = 0` the level `r₀ = 0` is empty and is excluded. -/
theorem isNullHypersurface_knadsLevelMap_iff (hΞ : 0 < knadsXi a Λ) (hr : r₀ ∈ J)
    (h : a ≠ 0 ∨ r₀ ≠ 0) :
    (kerrStarLorentzianMetric (knadsRegion a J) M a e Λ hΞ
      (fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion) k).val.IsNullHypersurface
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (knadsLevelMap a hr) ↔ knadsDeltaR M a e Λ r₀ = 0 :=
  have := nonempty_knadsLevelDomain h
  isNullHypersurface_kerrStarLorentzianMetric_iff hΞ _
    ((isSmoothEmbedding_knadsLevelMap hr).isImmersion.of_le (by simp)) (by simp) (by simp)

end TauCeti.Manifold
