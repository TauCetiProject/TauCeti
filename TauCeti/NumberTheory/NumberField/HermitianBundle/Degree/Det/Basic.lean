/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower

import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# The Arakelov degree of a hermitian vector bundle

The determinant `det Ē = ⋀^{rank Ē} Ē` of a hermitian vector bundle `Ē` over `Spec 𝓞 K` is a
hermitian line (`TauCeti.HermitianBundle.instInvertibleDet`), so it has an Arakelov degree
(`TauCeti.HermitianMetric.lineDegree`). The **Arakelov degree** of `Ē` is that of its determinant,
`deg^(Ē) = deg^(det Ē)`. Dividing by `[K : ℚ]` gives the **normalized degree**, which is
invariant under base change, and dividing by the rank gives the **slope** `μ^(Ē)`.

This file defines the three invariants and proves the properties that do not need further
operations on bundles: isometric bundles have the same degree, on a line the degree is the degree
of the line, a bundle of rank zero has degree zero, and rescaling every norm by `e^{-c}` adds
`rank Ē · [K : ℚ] · c` to the degree, because the determinant norm is rescaled by `e^{-(rank Ē) c}`.

## Main definitions

* `TauCeti.HermitianBundle.degree`: the Arakelov degree `deg^(Ē) = deg^(det Ē)`.
* `TauCeti.HermitianBundle.normalizedDegree`: the normalized degree `deg^(Ē) / [K : ℚ]`.
* `TauCeti.HermitianBundle.slope`: the slope `μ^(Ē) = deg^(Ē) / rank Ē`. It is meaningful for
  bundles of positive rank; for a bundle of rank zero the division gives the junk value `0`, and
  a statement about the slope that fails at this junk value, such as
  `TauCeti.HermitianBundle.slope_rescale`, assumes `Ē.rank ≠ 0`.

## Main results

* `TauCeti.HermitianMetric.IsometryEquiv.degree_eq`: isometric bundles have the same degree.
* `TauCeti.HermitianBundle.degree_eq_lineDegree`: on a bundle of rank one, the degree is the
  degree of the line.
* `TauCeti.HermitianBundle.degree_eq_zero_of_rank_eq_zero`: a bundle of rank zero has degree zero.
* `TauCeti.HermitianBundle.degree_rescale`: `deg^(Ē(c)) = deg^(Ē) + rank Ē · [K : ℚ] · c`.
* `TauCeti.HermitianBundle.slope_rescale`: `μ^(Ē(c)) = μ^(Ē) + [K : ℚ] · c` in positive rank.

## References

* P. Deligne, *Preuves des conjectures de Tate et de Shafarevitch*, Séminaire Bourbaki 616,
  §1.1.
* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. 73,
  §3.
* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.3.
-/

public noncomputable section

open NumberField
open scoped TensorProduct

namespace TauCeti

universe u v w

namespace HermitianBundle

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)

/-- The **Arakelov degree** `deg^(Ē)` of a hermitian vector bundle: the Arakelov degree of its
determinant line `det Ē = ⋀^{rank Ē} Ē`. -/
def degree : ℝ :=
  Ē.det.metric.lineDegree

theorem degree_def : Ē.degree = Ē.det.metric.lineDegree :=
  (rfl)

/-- The **normalized Arakelov degree** `deg^(Ē) / [K : ℚ]`, invariant under base change. -/
def normalizedDegree : ℝ :=
  Ē.degree / Module.finrank ℚ K

theorem normalizedDegree_def : Ē.normalizedDegree = Ē.degree / Module.finrank ℚ K :=
  (rfl)

/-- The **slope** `μ^(Ē) = deg^(Ē) / rank Ē` of a hermitian vector bundle. It is meaningful for
bundles of positive rank; for a bundle of rank zero it takes the junk value `0`. -/
def slope : ℝ :=
  Ē.degree / Ē.rank

theorem slope_def : Ē.slope = Ē.degree / Ē.rank :=
  (rfl)

end HermitianBundle

namespace HermitianMetric.IsometryEquiv

variable {K : Type u} [Field K] [NumberField K]

/-- **Isometric bundles have the same degree**: an isometry `Ē ≅ F` induces an isometry
`det Ē ≅ det F` of the determinant lines. -/
theorem degree_eq {Ē : HermitianBundle.{u, v} K} {F : HermitianBundle.{u, w} K}
    (e : IsometryEquiv Ē.metric F.metric) : Ē.degree = F.degree := by
  have hrank : Ē.rank = F.rank := by
    rw [HermitianBundle.rank_def, HermitianBundle.rank_def]
    exact e.toLinearEquiv.finrank_eq
  exact IsometryEquiv.lineDegree_eq (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] Ē.det))
    ((e.exteriorPower Ē.rank).trans (F.metric.isometryEquivExteriorPowerOfEq hrank))

end HermitianMetric.IsometryEquiv

namespace HermitianBundle

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)

/-- **On a line, the degree is the degree of the line**: if `rank Ē = 1`, then `det Ē = ⋀¹ Ē` is
isometric to `Ē`. -/
theorem degree_eq_lineDegree (hĒ : Ē.rank = 1) : Ē.degree = Ē.metric.lineDegree :=
  HermitianMetric.IsometryEquiv.lineDegree_eq
    (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] Ē.det))
    ((Ē.metric.isometryEquivExteriorPowerOfEq hĒ).trans Ē.metric.isometryEquivExteriorPowerOne)

/-- **A bundle of rank zero has degree zero**: its determinant `⋀⁰ Ē` is the trivial line. -/
theorem degree_eq_zero_of_rank_eq_zero (hĒ : Ē.rank = 0) : Ē.degree = 0 :=
  (HermitianMetric.IsometryEquiv.lineDegree_eq
    (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] Ē.det))
    ((Ē.metric.isometryEquivExteriorPowerOfEq hĒ).trans
      Ē.metric.isometryEquivExteriorPowerZero)).trans HermitianMetric.lineDegree_trivial

variable (K) in
/-- The trivial hermitian line `Ō_K` has degree `0`. -/
@[simp]
theorem degree_trivial : (trivial K).degree = 0 := by
  rw [degree_eq_lineDegree _ (rank_trivial K)]
  exact HermitianMetric.lineDegree_trivial

variable (K) in
/-- The zero bundle has degree `0`. -/
@[simp]
theorem degree_zero : (zero.{u, v} K).degree = 0 :=
  degree_eq_zero_of_rank_eq_zero _ (rank_zero K)

/-- The degree is the rank times the slope. This holds in rank zero too, where both sides
vanish. -/
theorem rank_mul_slope : Ē.rank * Ē.slope = Ē.degree := by
  rcases eq_or_ne Ē.rank 0 with hĒ | hĒ
  · simp [hĒ, Ē.degree_eq_zero_of_rank_eq_zero hĒ]
  · rw [slope_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hĒ)]

/-- On a line, the slope is the degree. -/
theorem slope_eq_degree (hĒ : Ē.rank = 1) : Ē.slope = Ē.degree := by
  rw [slope_def, hĒ, Nat.cast_one, div_one]

/-- **The degree of a rescaled bundle**: multiplying every norm by `e^{-c}` multiplies the norm of
the determinant by `e^{-(rank Ē) c}`, so `deg^(Ē(c)) = deg^(Ē) + rank Ē · [K : ℚ] · c`. For a line
this is `TauCeti.HermitianMetric.lineDegree_rescale`. -/
@[simp]
theorem degree_rescale (c : ℝ) :
    (Ē.rescale c).degree = Ē.degree + Ē.rank * Module.finrank ℚ K * c := by
  -- The determinant of `Ē(c)` is `⋀^{rank Ē(c)}` of the rescaled metric, which is `⋀^{rank Ē}`
  -- since rescaling keeps the rank, and that power is the determinant metric rescaled by
  -- `(rank Ē) c`.
  have : Module.Invertible (𝓞 K) (⋀[𝓞 K]^Ē.rank Ē) := Ē.instInvertibleDet
  have := Module.Invertible.nontrivial (𝓞 K) (⋀[𝓞 K]^Ē.rank Ē)
  have e : HermitianMetric.IsometryEquiv (Ē.rescale c).det.metric
      ((Ē.metric.rescale c).exteriorPower Ē.rank) :=
    (Ē.metric.rescale c).isometryEquivExteriorPowerOfEq (Ē.rank_rescale c)
  rw [degree_def, e.lineDegree_eq (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] (Ē.rescale c).det)),
    HermitianMetric.exteriorPower_rescale, HermitianMetric.lineDegree_rescale]
  -- `Ē.degree` unfolds to the degree of `⋀^{rank Ē}` of `Ē.metric`, with the module instances
  -- stored in the bundle `Ē.det`; `rfl` identifies them with the exterior-power instances.
  have hdeg : (Ē.metric.exteriorPower Ē.rank).lineDegree = Ē.degree := (rfl)
  rw [hdeg]
  ring

/-- **The normalized degree of a rescaled bundle**:
`deg^(Ē(c)) / [K : ℚ] = deg^(Ē) / [K : ℚ] + rank Ē · c`. -/
@[simp]
theorem normalizedDegree_rescale (c : ℝ) :
    (Ē.rescale c).normalizedDegree = Ē.normalizedDegree + Ē.rank * c := by
  have : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [normalizedDegree_def, normalizedDegree_def, degree_rescale]
  field_simp

/-- **The slope of a rescaled bundle**: in positive rank, `μ^(Ē(c)) = μ^(Ē) + [K : ℚ] · c`. -/
theorem slope_rescale (hĒ : Ē.rank ≠ 0) (c : ℝ) :
    (Ē.rescale c).slope = Ē.slope + Module.finrank ℚ K * c := by
  have : (Ē.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hĒ
  rw [slope_def, slope_def, degree_rescale, rank_rescale]
  field_simp

end HermitianBundle

end TauCeti
