/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CommonGraph.ManifoldSource
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.ApplyEq
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# An adapted chart for two touching hypersurfaces

Let `E` be a finite-dimensional real inner product space and `P = E × ℝ` with the `L²` product
norm. Consider two immersed hypersurfaces through a point `p` of `P`: the second lies on the side
`{0 ≤ ρ}` of a function `ρ` with nonzero derivative at `p`, and the first lies in `{ρ ≤ 0}`.
Contact and one-sidedness force both tangent hyperplanes to be the kernel of `dρ_p`. After a
linear isometry of `P` sending a vector on which `dρ_p` is positive to the vertical direction, this
common tangent hyperplane is no longer vertical, and both hypersurfaces become graphs of ordered
`Cᵏ` heights over one common open set of `E`, inheriting the regularity of the parametrizations.

## Main declarations

* `TauCeti.exists_linearIsometryEquiv_common_isGraphPresentation_le`: two touching immersed
  hypersurfaces, one on the side `{ρ ≤ 0}` of the other, are graphs of ordered `Cᵏ` heights
  over a common open set after a linear isometry of the ambient space.
-/

public section

open Function Set Filter Module
open scoped Topology

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The horizontal derivative of `R ∘ f` is bijective when `f` is an immersion of the right
dimension, tangent to the kernel of `ρ'`, and `R` maps a vector on which `ρ'` is positive to a
vertical vector. -/
private theorem bijective_fderiv_fst [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdim : finrank ℝ F = finrank ℝ E) {f : F → WithLp 2 (E × ℝ)} {a : F}
    (hinj : Injective (fderiv ℝ f a)) {ρ' : WithLp 2 (E × ℝ) →L[ℝ] ℝ}
    (hker : ρ'.comp (fderiv ℝ f a) = 0) (R : WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ))
    {w : WithLp 2 (E × ℝ)} (hw : 0 < ρ' w) (hR : R w = WithLp.toLp 2 (0, 1)) :
    Bijective fun v ↦ (WithLp.ofLp (fderiv ℝ (R ∘ f) a v)).1 := by
  let T : F →ₗ[ℝ] E := ((ContinuousLinearMap.fst ℝ E ℝ).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ : WithLp 2 (E × ℝ) ≃L[ℝ] E × ℝ) :
      WithLp 2 (E × ℝ) →L[ℝ] E × ℝ)).comp (fderiv ℝ (R ∘ f) a)
  have hT : (T : F → E) = fun v ↦ (WithLp.ofLp (fderiv ℝ (R ∘ f) a v)).1 := by
    ext v
    simp [T]
  have hTinj : Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : (WithLp.ofLp (R (fderiv ℝ f a v))).1 = 0 := by
      rw [← hv, hT]
      simp [R.comp_fderiv]
    set c := (WithLp.ofLp (R (fderiv ℝ f a v))).2
    have hvert : R (fderiv ℝ f a v) = c • R w := by
      rw [hR]
      apply WithLp.ofLp_injective
      ext
      · simpa using hv'
      · simp [c]
    have hdf : fderiv ℝ f a v = c • w := R.injective (by rw [hvert, map_smul])
    have hzero : ρ' (fderiv ℝ f a v) = 0 := by
      simpa using congrArg (fun L : F →L[ℝ] ℝ ↦ L v) hker
    rw [hdf, map_smul, smul_eq_mul] at hzero
    have hc : c = 0 := (mul_eq_zero.mp hzero).resolve_right hw.ne'
    rw [hc, zero_smul] at hdf
    exact (injective_iff_map_eq_zero _).mp hinj v hdf
  rw [← hT]
  exact ⟨hTinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hTinj⟩

/-- **A common graph chart for two touching hypersurfaces.** Let `f₁` and `f₂` be maps into `E ×
ℝ`, `Cᵏ` for `k ≠ 0` on open sets `U₁` and `U₂` of spaces of dimension `dim E`, immersive at `a₁
∈ U₁` and `a₂ ∈ U₂`, with `f₁ a₁ = f₂ a₂ = p`. Assume that `f₂` takes values in `{0 ≤ ρ}` for a
function `ρ` strictly differentiable at `p` with nonzero derivative, and that `f₁` takes values
in `{ρ ≤ 0}`. Then, after a linear isometry `R` of `E × ℝ`, there are an open set `D` containing
the base point of `R p` and open neighbourhoods `Vᵢ ⊆ Uᵢ` of `aᵢ` such that `R ∘ fᵢ` maps `Vᵢ`
bijectively onto the graph of a `Cᵏ` height `uᵢ` over `D`, and `u₁ ≤ u₂` on `D`. -/
theorem exists_linearIsometryEquiv_common_isGraphPresentation_le [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (hdim₁ : finrank ℝ F = finrank ℝ E)
    (hdim₂ : finrank ℝ G = finrank ℝ E) {f₁ : F → WithLp 2 (E × ℝ)}
    {f₂ : G → WithLp 2 (E × ℝ)} {U₁ : Set F} {U₂ : Set G} {a₁ : F} {a₂ : G}
    {k : WithTop ℕ∞} (hk : k ≠ 0) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (ha₁ : a₁ ∈ U₁)
    (ha₂ : a₂ ∈ U₂) (hf₁ : ContDiffOn ℝ k f₁ U₁) (hf₂ : ContDiffOn ℝ k f₂ U₂)
    (hinj₁ : Injective (fderiv ℝ f₁ a₁)) (hinj₂ : Injective (fderiv ℝ f₂ a₂))
    (hp : f₁ a₁ = f₂ a₂) {ρ : WithLp 2 (E × ℝ) → ℝ} {ρ' : WithLp 2 (E × ℝ) →L[ℝ] ℝ}
    (hρ : HasStrictFDerivAt ρ ρ' (f₁ a₁)) (hρ' : ρ' ≠ 0)
    (hρ₁ : ∀ x ∈ U₁, ρ (f₁ x) ≤ 0) (hρ₂ : ∀ x ∈ U₂, 0 ≤ ρ (f₂ x)) :
    ∃ R : WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ),
    ∃ D : Set E, IsOpen D ∧ (WithLp.ofLp (R (f₁ a₁))).1 ∈ D ∧
      ∃ V₁ ⊆ U₁, IsOpen V₁ ∧ a₁ ∈ V₁ ∧ ∃ V₂ ⊆ U₂, IsOpen V₂ ∧ a₂ ∈ V₂ ∧
      ∃ u₁ u₂ : E → ℝ, ContDiffOn ℝ k u₁ D ∧ ContDiffOn ℝ k u₂ D ∧
        IsGraphPresentation (R ∘ f₁) V₁ D u₁ ∧ IsGraphPresentation (R ∘ f₂) V₂ D u₂ ∧
        ∀ y ∈ D, u₁ y ≤ u₂ y := by
  obtain ⟨R, hRpos⟩ := ρ'.exists_linearIsometryEquiv_pos_symm_apply hρ'
    (v := WithLp.toLp 2 (0, 1)) (by
      intro h
      simpa using congrArg (fun q : WithLp 2 (E × ℝ) ↦ q.snd) h)
  have h0 : ρ (f₁ a₁) = 0 := le_antisymm (hρ₁ a₁ ha₁) (hp ▸ hρ₂ a₂ ha₂)
  have hmax₁ : IsLocalMax (ρ ∘ f₁) a₁ := by
    filter_upwards [hU₁.mem_nhds ha₁] with x hx
    simpa only [comp_apply, h0] using hρ₁ x hx
  have hmin₂ : IsLocalMin (ρ ∘ f₂) a₂ := by
    filter_upwards [hU₂.mem_nhds ha₂] with x hx
    simpa only [comp_apply, ← hp, h0] using hρ₂ x hx
  have hd₁ : DifferentiableAt ℝ f₁ a₁ :=
    (hf₁.contDiffAt (hU₁.mem_nhds ha₁)).differentiableAt hk
  have hd₂ : DifferentiableAt ℝ f₂ a₂ :=
    (hf₂.contDiffAt (hU₂.mem_nhds ha₂)).differentiableAt hk
  have hker₁ := hmax₁.hasFDerivAt_eq_zero (hρ.hasFDerivAt.comp a₁ hd₁.hasFDerivAt)
  have hker₂ := hmin₂.hasFDerivAt_eq_zero ((hp ▸ hρ.hasFDerivAt).comp a₂ hd₂.hasFDerivAt)
  have hρR : HasStrictFDerivAt (ρ ∘ R.symm)
      (ρ'.comp (R.symm.toContinuousLinearEquiv : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)))
      ((R ∘ f₁) a₁) := by
    have h : HasStrictFDerivAt ρ ρ' (R.symm ((R ∘ f₁) a₁)) := by
      simpa only [comp_apply, LinearIsometryEquiv.symm_apply_apply] using hρ
    exact h.comp _ R.symm.toContinuousLinearEquiv.hasStrictFDerivAt
  -- `F` and `G` are boundaryless manifolds modelled on themselves, so the manifold-source
  -- common graph presentation applies at `a₁` and `a₂`.
  refine ⟨R, exists_common_isGraphPresentation_le_of_isInteriorPoint
    (ENat.one_le_iff_ne_zero_withTop.mpr hk) hU₁ hU₂ ha₁ ha₂
    (R.contDiff.comp_contDiffOn hf₁).contMDiffOn (R.contDiff.comp_contDiffOn hf₂).contMDiffOn
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint ?_ ?_
    (by simp only [comp_apply, hp]) hρR ?_
    (eventually_of_mem (hU₁.mem_nhds ha₁) fun x hx ↦ ?_)
    (eventually_of_mem (hU₂.mem_nhds ha₂) fun x hx ↦ ?_)⟩
  · simp only [mvfderiv_eq_fderiv_apply]
    exact bijective_fderiv_fst hdim₁ hinj₁ hker₁ R hRpos (R.apply_symm_apply _)
  · simp only [mvfderiv_eq_fderiv_apply]
    exact bijective_fderiv_fst hdim₂ hinj₂ hker₂ R hRpos (R.apply_symm_apply _)
  · exact hRpos
  · simpa only [comp_apply, LinearIsometryEquiv.symm_apply_apply] using hρ₁ x hx
  · simpa only [comp_apply, LinearIsometryEquiv.symm_apply_apply] using hρ₂ x hx

end TauCeti
