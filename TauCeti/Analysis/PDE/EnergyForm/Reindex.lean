/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Dynamics.Ergodic.MeasurePreserving

/-!
# Relabelling the coordinates of a divergence-form equation

Let `ι` and `κ` be finite types and let `σ : κ ≃ ι`. Relabelling the coordinates by `σ` is a linear
isometry `L : ℝ^κ → ℝ^ι` (Mathlib's `LinearIsometryEquiv.piLpCongrLeft`). It carries a
divergence-form equation on an open `Ω ⊆ ℝ^ι` to one on `L⁻¹(Ω) ⊆ ℝ^κ`, whose principal coefficient
is `a ∘ L` with rows and columns relabelled by `σ`. The new coefficient is uniformly elliptic with
the same constants (`TauCeti.PDE.UniformlyEllipticOn.submatrix`).

The change of variables of `TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables` keeps the index type.
The lemmas here change it. They transfer a theorem proved for `EuclideanSpace ℝ (Fin n)`, such as an
interior Schauder estimate, to `EuclideanSpace ℝ ι` for every finite `ι`.

## Main declarations

* `TauCeti.PDE.energyFormH1_submatrix_compAffineIsometryEquivL`: the energy form is invariant under
  relabelling the coordinates.
* `TauCeti.PDE.energyFormH1_submatrix_compAffineIsometryEquivL_eq_setIntegral`: a weak solution
  tested against test functions stays a weak solution.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace TauCeti

namespace PDE

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : κ ≃ ι)

/-- The isometry `ℝ^κ → ℝ^ι` which relabels the coordinates by `σ`. -/
local notation "L" => LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

variable {Ω : Opens (EuclideanSpace ℝ ι)} {Ω' : Opens (EuclideanSpace ℝ κ)}

/-- **The energy form is invariant under relabelling the coordinates.** Let `L : ℝ^κ → ℝ^ι` relabel
the coordinates by `σ : κ ≃ ι`, and let `Ω' = L⁻¹(Ω)`. The energy form on `Ω` with coefficients `a`,
`b`, `c` of `u, v ∈ H¹(Ω)` equals the energy form on `Ω'` of `u ∘ L` and `v ∘ L`, whose principal
coefficient is `a ∘ L` with rows and columns relabelled by `σ`, and whose lower-order coefficients
are `L⁻¹ (b ∘ L)` and `c ∘ L`. -/
theorem energyFormH1_submatrix_compAffineIsometryEquivL
    (hΩ : (Ω' : Set (EuclideanSpace ℝ κ)) = L ⁻¹' Ω) (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (u v : W1p volume Ω 2) :
    energyFormH1 (fun y ↦ (a (L y)).submatrix σ σ) (fun y ↦ (L).symm (b (L y)))
        (fun y ↦ c (L y)) (W1p.compAffineIsometryEquivL (L).toAffineIsometryEquiv hΩ u)
        (W1p.compAffineIsometryEquivL (L).toAffineIsometryEquiv hΩ v) =
      energyFormH1 a b c u v := by
  rw [energyFormH1_def, energyFormH1_def,
    ← (L).measurePreserving.setIntegral_preimage_emb (L).toHomeomorph.measurableEmbedding, ← hΩ]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae (L).toAffineIsometryEquiv hΩ u,
    W1p.value_compAffineIsometryEquivL_ae (L).toAffineIsometryEquiv hΩ v,
    W1p.gradient_compAffineIsometryEquivL_ae (L).toAffineIsometryEquiv hΩ u,
    W1p.gradient_compAffineIsometryEquivL_ae (L).toAffineIsometryEquiv hΩ v] with y hu hv hgu hgv
  simp only [energyIntegrand_apply, jetField_apply, hu, hv, hgu, hgv,
    matrixBilinearForm_submatrix_apply, driftForm_apply, massForm_apply,
    LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.inner_map_map]

/-- **Weak solutions are carried to weak solutions by relabelling the coordinates.** Let
`L : ℝ^κ → ℝ^ι` relabel the coordinates by `σ : κ ≃ ι`, and let `Ω' = L⁻¹(Ω)`. If `u ∈ H¹(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f` in `Ω` against test functions, then `u ∘ L ∈ H¹(Ω')` solves the
relabelled equation, with right-hand side `f ∘ L`, in `Ω'` against test functions. -/
theorem energyFormH1_submatrix_compAffineIsometryEquivL_eq_setIntegral
    (hΩ : (Ω' : Set (EuclideanSpace ℝ κ)) = L ⁻¹' Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ}
    {u : W1p volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, f x * φ x) (φ : 𝓓(Ω', ℝ)) :
    energyFormH1 (fun y ↦ (a (L y)).submatrix σ σ) (fun y ↦ (L).symm (b (L y)))
        (fun y ↦ c (L y)) (W1p.compAffineIsometryEquivL (L).toAffineIsometryEquiv hΩ u)
        (W1p.ofTestFunctionₗ volume Ω' 2 φ) =
      ∫ y in Ω', f (L y) * φ y := by
  -- `φ = ψ ∘ L` for the transported test function `ψ` on `Ω`.
  let ψ : 𝓓(Ω, ℝ) := (L).toContinuousLinearEquiv.transportTestFunction ℝ
    (mapsTo_iff_subset_preimage.2 hΩ.subset) φ
  have hψ (y : EuclideanSpace ℝ κ) : ψ (L y) = φ y :=
    (ContinuousLinearEquiv.transportTestFunction_apply ..).trans
      (congrArg φ ((L).symm_apply_apply y))
  have hφ : W1p.ofTestFunctionₗ volume Ω' 2 φ = W1p.compAffineIsometryEquivL
      (L).toAffineIsometryEquiv hΩ (W1p.ofTestFunctionₗ volume Ω 2 ψ) := by
    refine W1p.ext_value_ae ?_
    have h := (L).measurePreserving.restrict_of_preimage_eq Ω.isOpen.measurableSet hΩ
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ,
      W1p.value_compAffineIsometryEquivL_ae (L).toAffineIsometryEquiv hΩ
        (W1p.ofTestFunctionₗ volume Ω 2 ψ),
      h.quasiMeasurePreserving.ae (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ)]
      with y h₁ h₂ h₃
    rw [h₁, h₂, LinearIsometryEquiv.coe_toAffineIsometryEquiv, h₃, hψ]
  rw [hφ, energyFormH1_submatrix_compAffineIsometryEquivL, hu,
    ← (L).measurePreserving.setIntegral_preimage_emb (L).toHomeomorph.measurableEmbedding, ← hΩ]
  simp only [hψ]

end PDE

end TauCeti
