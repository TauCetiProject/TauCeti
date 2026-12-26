/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Scattering
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Reflection
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Scattering as an orthogonal reflection

On the Euclidean product, the scattering map is reflection across the hyperplane
orthogonal to the pair of opposite normals. It preserves kinetic energy and
finite-dimensional Haar measure.

See Gallagher, Saint-Raymond and Texier, *From Newton to Boltzmann*, §§2.2 and 4.1.
-/

public section

open scoped InnerProductSpace
open MeasureTheory MeasureTheory.Measure

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pair scattering with the normalized normal `NormedSpace.normalize q` reflects the relative
velocity across the orthogonal complement of the line spanned by `q`. The normalized normal is
zero when `q = 0`, so this includes that case: scattering is then the identity, as is the
reflection across the whole space `(ℝ ∙ 0)ᗮ`. -/
theorem scatter_fst_sub_snd_eq_reflection (q v w : E) :
    (scatter (NormedSpace.normalize q) (v, w)).1 -
        (scatter (NormedSpace.normalize q) (v, w)).2 =
      (ℝ ∙ q)ᗮ.reflection (v - w) := by
  rw [NormedSpace.normalize, scatter_apply,
    TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq, real_inner_smul_right,
    real_inner_comm (v - w) q]
  simp only [smul_smul, div_eq_mul_inv, ← inv_pow]
  module

/-- The scattering along the normal `ε⁻¹ q` undoes the reflection of a relative velocity in the
plane orthogonal to `q`. -/
theorem reflection_sub_two_inner_smul {ε : ℝ} {q : E} (hq : ‖q‖ = ε) (u : E) :
    (ℝ ∙ q)ᗮ.reflection u - (2 * inner ℝ ((ℝ ∙ q)ᗮ.reflection u) (ε⁻¹ • q)) • ε⁻¹ • q = u := by
  have h := scatter_fst_sub_snd_eq_reflection q ((ℝ ∙ q)ᗮ.reflection u) 0
  rw [scatter_apply, NormedSpace.normalize, hq, sub_zero, Submodule.reflection_reflection] at h
  refine Eq.trans ?_ h
  module

/-- In the Euclidean product, scattering reflects across the perpendicular to `(ν, -ν)`. -/
theorem toLp_scatter_eq_reflection (ν : E) (hν : ‖ν‖ = 1) (p : E × E) :
    WithLp.toLp 2 (scatter ν p) =
      (ℝ ∙ WithLp.toLp 2 (ν, -ν))ᗮ.reflection (WithLp.toLp 2 p) := by
  obtain ⟨v, w⟩ := p
  have hn : ‖WithLp.toLp 2 (ν, -ν)‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    -- The L² product projections are the two components of the original pair.
    change ‖ν‖ ^ 2 + ‖-ν‖ ^ 2 = 2
    norm_num [hν]
  have hi : ⟪WithLp.toLp 2 (ν, -ν), WithLp.toLp 2 (v, w)⟫_ℝ = ⟪v - w, ν⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    -- Recover the components after expanding the L² product inner product.
    change ⟪ν, v⟫_ℝ + ⟪-ν, w⟫_ℝ = ⟪v - w, ν⟫_ℝ
    rw [inner_neg_left, inner_sub_left, real_inner_comm ν v, real_inner_comm ν w, sub_eq_add_neg]
  have hscale : (2 : ℕ) • ((⟪v - w, ν⟫_ℝ / 2) • WithLp.toLp 2 (ν, -ν)) =
      ⟪v - w, ν⟫_ℝ • WithLp.toLp 2 (ν, -ν) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id, id_eq, hn, hi, hscale, neg_sub,
    ← WithLp.toLp_smul, ← WithLp.toLp_sub, scatter_apply]
  congr 1
  -- Compare the two components of the ordinary velocity pair.
  change (v - ⟪v - w, ν⟫_ℝ • ν, w + ⟪v - w, ν⟫_ℝ • ν) =
    (v - ⟪v - w, ν⟫_ℝ • ν, w - ⟪v - w, ν⟫_ℝ • -ν)
  rw [smul_neg, sub_neg_eq_add]

/-- Scattering with a unit normal conserves the sum of the squared speeds. -/
theorem scatter_norm_sq_add (ν : E) (hν : ‖ν‖ = 1) (p : E × E) :
    ‖(scatter ν p).1‖ ^ 2 + ‖(scatter ν p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  -- Read the ordinary components as projections of the L² product.
  change ‖(WithLp.toLp 2 (scatter ν p)).fst‖ ^ 2 + ‖(WithLp.toLp 2 (scatter ν p)).snd‖ ^ 2 =
    ‖(WithLp.toLp 2 p).fst‖ ^ 2 + ‖(WithLp.toLp 2 p).snd‖ ^ 2
  rw [← WithLp.prod_norm_sq_eq_of_L2, ← WithLp.prod_norm_sq_eq_of_L2,
    toLp_scatter_eq_reflection ν hν p, LinearIsometryEquiv.norm_map]

/-- In finite dimension the scattering map has determinant `-1`. -/
theorem det_scatter [FiniteDimensional ℝ E] (ν : E) (hν : ‖ν‖ = 1) :
    LinearMap.det (scatter ν) = -1 := by
  have h : ((innerSL ℝ ν).toLinearMap.comp
      (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)) (ν, -ν) = 2 := by
    simp [inner_add_right, hν]
    norm_num
  have hscatter : scatter ν = (Module.reflection h).toLinearMap := by
    apply LinearMap.ext
    intro p
    rcases p with ⟨v, w⟩
    simp [scatter_apply, Module.reflection, Module.preReflection_apply, smul_neg,
      sub_neg_eq_add, real_inner_comm ν]
  rw [hscatter]
  simpa only [LinearEquiv.coe_det, Units.val_neg, Units.val_one]
    using congrArg Units.val (Module.det_reflection h)

/-- In finite dimension scattering preserves every additive Haar measure on the velocity pair. -/
theorem measurePreserving_scatter [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : E) (hν : ‖ν‖ = 1) (μ : Measure (E × E)) [IsAddHaarMeasure μ] :
    MeasurePreserving (scatter ν) μ μ := by
  have hdet := det_scatter ν hν
  have hne : LinearMap.det (scatter ν) ≠ 0 := by simp [hdet]
  refine ⟨(scatter ν).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hne, hdet]
  simp

/-- Scattering preserves the product of two velocity-space Haar measures, including Lebesgue. -/
theorem measurePreserving_scatter_prod [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : E) (hν : ‖ν‖ = 1)
    (μ₁ μ₂ : Measure E) [IsAddHaarMeasure μ₁] [IsAddHaarMeasure μ₂] :
    MeasurePreserving (scatter ν) (μ₁.prod μ₂) (μ₁.prod μ₂) := by
  have : IsAddHaarMeasure (μ₁.prod μ₂) := Measure.prod.instIsAddHaarMeasure μ₁ μ₂
  exact measurePreserving_scatter ν hν _

end TauCeti.HardSphere
