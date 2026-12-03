/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Calculus.GraphFlattening.Basic
public import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Group.Prod

/-!
# The shear along a direction preserves volume

For a measurable function `γ` on a finite-dimensional real normed space `E`, invariant under
translation along a vector `ν`, the shear `TauCeti.shearAlong γ ν z = z + γ z • ν` is a bijection
of `E` whose inverse is the shear by `-γ`, and it preserves every additive Haar measure
(`TauCeti.measurePreserving_shearAlong`). No differentiability or continuity of `γ` is needed: in
linear coordinates `E ≃ E' × ℝ` sending `ν` to `(0, 1)`, the shear is the skew product
`(x, t) ↦ (x, t + γ' x)`, which translates each line parallel to `ν`, and Lebesgue measure on each
such line is translation invariant. For a unit vector `ν` in an inner product space the shear
therefore maps the measure on the half-space `{0 < ⟪y, ν⟫}` to the measure on the region
`{γ x < ⟪x, ν⟫}` above the graph of `γ` (`TauCeti.measurePreserving_shearAlong_restrict`).

This is what makes precomposition with the shear that flattens the region above a graph an
isometry of the Lebesgue spaces. Pointwise bounds between a function on one side of the shear and
the composite of another with the shear therefore transfer to `L^q` norms on sets and their
preimages (`TauCeti.eLpNorm_restrict_le_of_ae_norm_comp_shearAlong_le`,
`TauCeti.memLp_and_eLpNorm_restrict_le_of_ae_norm_le_comp_shearAlong`). For a Lipschitz `γ` the
shear and its inverse are Lipschitz (`TauCeti.lipschitzWith_shearAlong`), so precomposition with
the shear is also bounded on the Sobolev space `W^{1,p}`, with the chain rule for the weak gradient
(`TauCeti.W1p.compShearAlongEquivL`, on an inner product space). With
`E = EuclideanSpace ℝ (Fin n)`, `ν` a standard basis vector and `γ` a Lipschitz function of the
other coordinates, this covers the shear that moves one coordinate by a Lipschitz function of the
others. Graph flattening `(t, y) ↦ (t - γ y, y)` of `ℝ × E` is itself such a shear, along the normal
direction `(1, 0)` (`TauCeti.coe_graphFlattening_eq_shearAlong`). For a Lipschitz `γ` the volume
preservation matches the change-of-variables formula: by Rademacher's theorem the Jacobian
determinant of the shear is `1` almost everywhere (`TauCeti.ae_det_fderiv_shearAlong_eq_one`).
-/

public section

open MeasureTheory Measure Module Set
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {γ : E → ℝ} {ν : E}

variable [MeasurableSpace E] [BorelSpace E]

/-- **The shear along a direction preserves volume.** If `γ` is measurable and invariant under
translation along `ν`, the shear `z ↦ z + γ z • ν` preserves every additive Haar measure. -/
theorem measurePreserving_shearAlong (μ : Measure E) [μ.IsAddHaarMeasure]
    (hγ : Measurable γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) :
    MeasurePreserving (shearAlong γ ν) μ μ := by
  rcases eq_or_ne ν 0 with rfl | hν
  · have h : shearAlong γ 0 = id := funext fun z => by simp [shearAlong_def]
    exact h ▸ MeasurePreserving.id μ
  -- Linear coordinates `L : E ≃ E' × ℝ` in which `ν` is the last basis vector `(0, 1)`.
  let E' := Fin (finrank ℝ E - 1) → ℝ
  have : Nontrivial E := nontrivial_iff.2 ⟨ν, 0, hν⟩
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] (E' × ℝ), L ν = (0, 1) :=
    exists_continuousLinearEquiv_prod_apply_eq (by simpa [E'] using Nat.sub_add_cancel finrank_pos)
      hν
  -- In these coordinates the shear is the skew product `S (x, t) = (x, t + g x)`.
  let g : E' → ℝ := fun x => γ (L.symm (x, 0))
  have hg : Measurable g := hγ.comp (L.symm.continuous.comp (Continuous.prodMk_left 0)).measurable
  have hshear (z : E) : shearAlong γ ν z = L.symm ((L z).1, (L z).2 + g (L z).1) := by
    have hz : z = L.symm ((L z).1, 0) + (L z).2 • ν := by
      rw [← L.symm_apply_apply ν, hL, ← map_smul, ← map_add]
      simp
    have hγz : γ z = g (L z).1 := by
      conv_lhs => rw [hz]
      exact hγν _ _
    rw [L.eq_symm_apply, shearAlong_def, map_add, map_smul, hL, hγz]
    ext <;> simp [add_comm]
  -- The skew product preserves the Haar measure `L_* μ`, a multiple of Lebesgue measure.
  have hS : MeasurePreserving (fun p : E' × ℝ => (p.1, p.2 + g p.1)) (μ.map L) (μ.map L) := by
    rw [isAddLeftInvariant_eq_smul (μ.map L) ((volume : Measure E').prod (volume : Measure ℝ))]
    simpa using (measurePreserving_skew_add_right (volume : Measure E') (volume : Measure ℝ) 0
      hg).smul_measure _
  have hL' := L.continuous.measurable.measurePreserving μ
  have hLs := MeasurableEquiv.measurePreserving_symm μ L.toHomeomorph.toMeasurableEquiv
  -- Unfold the measurable-equivalence wrapper back to `L` and `L.symm`.
  simp only [Homeomorph.toMeasurableEquiv_symm_coe, ContinuousLinearEquiv.coe_symm_toHomeomorph,
    Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hLs
  rw [show shearAlong γ ν = L.symm ∘ (fun p : E' × ℝ => (p.1, p.2 + g p.1)) ∘ L from
    funext hshear]
  exact hLs.comp (hS.comp hL')

/-- **Lipschitz shears have Jacobian determinant one.** If `γ` is Lipschitz and invariant along
`ν`, the derivative of the shear `shearAlong γ ν` has determinant `1` almost everywhere: at every
point where `γ` is differentiable, which is almost every point by Rademacher's theorem. -/
theorem ae_det_fderiv_shearAlong_eq_one (μ : Measure E) [μ.IsAddHaarMeasure] {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) :
    ∀ᵐ x ∂μ, (fderiv ℝ (shearAlong γ ν) x).det = 1 := by
  filter_upwards [hγ.ae_differentiableAt (μ := μ)] with x hx
  exact det_fderiv_shearAlong hx
    (fderiv_apply_eq_zero_of_forall_periodic_smul (fun t y => hγν y t) x)

section Lp

variable {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F'] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Norms through the shear, from the curved side.** If `‖f (Φ y)‖ ≤ c ‖g y‖` almost everywhere
on a set `t` containing `Φ⁻¹(S)`, for the shear `Φ = shearAlong γ ν`, then
`‖f‖_{L^q(S)} ≤ c ‖g‖_{L^q(t)}`, since `Φ` preserves every additive Haar measure. -/
theorem eLpNorm_restrict_le_of_ae_norm_comp_shearAlong_le (hγ : Measurable γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) {f : E → F} {g : E → F'} {S t : Set E}
    (hS : MeasurableSet S) (hSt : shearAlong γ ν ⁻¹' S ⊆ t)
    (hf : AEStronglyMeasurable f (μ.restrict S)) {c : ℝ}
    (hfg : ∀ᵐ y ∂μ.restrict t, ‖f (shearAlong γ ν y)‖ ≤ c * ‖g y‖) (q : ℝ≥0∞) :
    eLpNorm f q (μ.restrict S) ≤ ENNReal.ofReal c * eLpNorm g q (μ.restrict t) := by
  have hmp := (measurePreserving_shearAlong μ hγ hγν).restrict_preimage hS
  rw [← eLpNorm_comp_measurePreserving hf hmp]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf.comp_measurePreserving hmp)
    (ae_restrict_of_ae_restrict_of_subset hSt hfg) q).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono hSt le_rfl)) _)

/-- **Norms through the shear, from the flat side.** If `‖g y‖ ≤ c ‖f (Φ y)‖` almost everywhere
on a set `t` contained in `Φ⁻¹(S)`, for the shear `Φ = shearAlong γ ν`, and `f ∈ L^q(S)`, then
`g ∈ L^q(t)` and `‖g‖_{L^q(t)} ≤ c ‖f‖_{L^q(S)}`, since `Φ` preserves every additive Haar
measure. -/
theorem memLp_and_eLpNorm_restrict_le_of_ae_norm_le_comp_shearAlong
    (hγ : Measurable γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) {f : E → F} {g : E → F'}
    {S t : Set E} (hS : MeasurableSet S) (htS : t ⊆ shearAlong γ ν ⁻¹' S) {q : ℝ≥0∞}
    (hf : MemLp f q (μ.restrict S)) (hg : AEStronglyMeasurable g (μ.restrict t)) {c : ℝ}
    (hgf : ∀ᵐ y ∂μ.restrict t, ‖g y‖ ≤ c * ‖f (shearAlong γ ν y)‖) :
    MemLp g q (μ.restrict t) ∧
      eLpNorm g q (μ.restrict t) ≤ ENNReal.ofReal c * eLpNorm f q (μ.restrict S) := by
  have hmp := measurePreserving_shearAlong μ hγ hγν
  exact ⟨((hf.comp_measurePreserving (hmp.restrict_preimage hS)).mono_measure
      (Measure.restrict_mono htS le_rfl)).of_le_mul hg hgf,
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg hgf q).trans
      (mul_le_mul_right (hmp.eLpNorm_comp_restrict_le_of_mapsTo hS htS f q) _)⟩

end Lp

/-- **The shear flattens the measure above a graph.** For a unit vector `ν` and a measurable `γ`
invariant along `ν`, the shear `shearAlong γ ν` maps an additive Haar measure restricted to the
half-space `{0 < ⟪y, ν⟫}` to its restriction to the region `{γ x < ⟪x, ν⟫}` above the graph of
`γ`. -/
theorem measurePreserving_shearAlong_restrict {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {γ : E → ℝ} {ν : E} (μ : Measure E) [μ.IsAddHaarMeasure] (hν : ‖ν‖ = 1)
    (hγ : Measurable γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) :
    MeasurePreserving (shearAlong γ ν) (μ.restrict {y | 0 < ⟪y, ν⟫_ℝ})
      (μ.restrict {x | γ x < ⟪x, ν⟫_ℝ}) := by
  rw [← preimage_shearAlong_setOf_lt_inner hν hγν]
  exact (measurePreserving_shearAlong μ hγ hγν).restrict_preimage
    (measurableSet_lt hγ (continuous_id.inner continuous_const).measurable)

/-- **Graph flattening is a shear.** The map `(t, y) ↦ (t - γ y, y)` of `ℝ × E` is the shear along
the normal direction `(1, 0)` by the height `x ↦ -γ x.snd`, which is invariant along `(1, 0)`. -/
theorem coe_graphFlattening_eq_shearAlong {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] (γ : E → ℝ) (hγ : Continuous γ) :
    ⇑(graphFlattening γ hγ) =
      shearAlong (fun x : WithLp 2 (ℝ × E) => -γ x.snd) (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := by
  funext x
  apply (WithLp.ext_iff 2).2
  apply Prod.ext <;> simp [shearAlong_def, sub_eq_add_neg]

end TauCeti
