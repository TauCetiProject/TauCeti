/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Volume on `L²` products: componentwise maps and Fubini's theorem

The volume of the `L²` product `WithLp 2 (U × V)` of two finite-dimensional real inner product
spaces is the product of the volumes of the factors (Mathlib's `WithLp.volume_preserving_ofLp`).
So the componentwise map `(x, y) ↦ (f x, g y)` of two volume-preserving maps preserves volume
(`MeasureTheory.MeasurePreserving.withLpProdMap`), the measure-theoretic counterpart of Mathlib's
`Isometry.withLpProdMap`. A typical instance is a map of `WithLp 2 (ℝ × E)` that keeps the first
coordinate and moves the second by a volume-preserving map of `E`.

The same identification of volumes gives Fubini's theorem on `WithLp 2 (U × V)`: the integral of
an integrable function is the iterated integral over the two factors, in either order
(`MeasureTheory.Integrable.integral_eq_integral_integral_toLp` and
`MeasureTheory.Integrable.integral_eq_integral_integral_toLp_symm`).
-/

public section

namespace MeasureTheory.MeasurePreserving

variable {U V U' V' : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup U']
  [InnerProductSpace ℝ U'] [FiniteDimensional ℝ U'] [MeasurableSpace U'] [BorelSpace U']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [MeasurableSpace V']
  [BorelSpace V']

/-- On `L²` products of finite-dimensional real inner product spaces, the componentwise map
`(x, y) ↦ (f x, g y)` of two volume-preserving maps preserves volume. -/
theorem withLpProdMap {f : U → U'} {g : V → V'} (hf : MeasurePreserving f)
    (hg : MeasurePreserving g) : MeasurePreserving (WithLp.map 2 (Prod.map f g)) :=
  (WithLp.volume_preserving_toLp U' V').comp
    ((hf.prod hg).comp (WithLp.volume_preserving_ofLp U V))

end MeasureTheory.MeasurePreserving

namespace MeasureTheory.Integrable

open WithLp

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {f : WithLp 2 (U × V) → W}

omit [NormedSpace ℝ W] in
/-- The integrability of `f` on `WithLp 2 (U × V)` is that of `(x, y) ↦ f (x, y)` for the
product of the volumes of the factors. -/
private theorem comp_toLp_prod (hf : Integrable f) :
    Integrable (fun q : U × V ↦ f (toLp 2 q)) (volume.prod volume) :=
  (volume_preserving_toLp U V).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (U × V)).measurableEmbedding |>.mpr hf

/-- **Fubini's theorem on `WithLp 2 (U × V)`**, integrating in the second variable first:
`∫ z, f z = ∫ x, ∫ y, f (x, y)`. -/
theorem integral_eq_integral_integral_toLp (hf : Integrable f) :
    ∫ z, f z = ∫ x, ∫ y, f (toLp 2 (x, y)) := by
  rw [← (volume_preserving_toLp U V).integral_comp
    (MeasurableEquiv.toLp 2 (U × V)).measurableEmbedding, Measure.volume_eq_prod,
    integral_prod _ hf.comp_toLp_prod]

/-- **Fubini's theorem on `WithLp 2 (U × V)`**, integrating in the first variable first:
`∫ z, f z = ∫ y, ∫ x, f (x, y)`. -/
theorem integral_eq_integral_integral_toLp_symm (hf : Integrable f) :
    ∫ z, f z = ∫ y, ∫ x, f (toLp 2 (x, y)) := by
  rw [← (volume_preserving_toLp U V).integral_comp
    (MeasurableEquiv.toLp 2 (U × V)).measurableEmbedding, Measure.volume_eq_prod,
    integral_prod_symm _ hf.comp_toLp_prod]

end MeasureTheory.Integrable
