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

The same identification of volumes transfers integrability between `WithLp 2 (U × V)` and the
product measure on `U × V` (`MeasureTheory.integrable_comp_toLp_prod_iff`). It gives Fubini's
theorem on `WithLp 2 (U × V)`: the integral of an integrable function is the iterated integral
over the two factors, in either order
(`MeasureTheory.Integrable.integral_eq_integral_integral_toLp` and
`MeasureTheory.Integrable.integral_eq_integral_integral_toLp_symm`). The lower integral over the
half-space `{x | a < x.fst}` of `WithLp 2 (ℝ × V)` is the iterated integral over the distance
`r > 0` from its boundary and the tangential variable
(`AEMeasurable.setLIntegral_lt_fst_eq_lintegral_lintegral_toLp`). Through a linear isometry
`e : Z ≃ WithLp 2 (U × V)`, an integral over `Z` is an integral over `U × V` for the product of
the volumes (`LinearIsometryEquiv.integral_eq_integral_prod`). A tensor product
`(x, y) ↦ g x • f y` of almost everywhere strongly measurable functions is almost everywhere
strongly measurable on `WithLp 2 (U × V)` (`MeasureTheory.AEStronglyMeasurable.withLp_prod_smul`).

Finally, the identification `EuclideanSpace.finAddEquivProd` of `ℝⁿ⁺ᵐ` with `ℝⁿ × ℝᵐ` preserves
volume (`EuclideanSpace.volume_preserving_finAddEquivProd`).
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

namespace MeasureTheory

open WithLp
open scoped ENNReal

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
  {f : WithLp 2 (U × V) → W}

/-- A function on `WithLp 2 (U × V)` is integrable exactly when `(x, y) ↦ f (x, y)` is
integrable for the product of the volumes of the factors. -/
theorem integrable_comp_toLp_prod_iff :
    Integrable (fun q : U × V ↦ f (toLp 2 q)) (volume.prod volume) ↔ Integrable f :=
  (volume_preserving_toLp U V).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (U × V)).measurableEmbedding

namespace Integrable

/-- Pulling an integrable function on a product back along the additive equivalence from its
`L²` product preserves integrability. -/
theorem comp_withLp_addEquiv {g : U × V → W} (hg : Integrable g) :
    Integrable (g ∘ WithLp.addEquiv 2 (U × V)) := by
  simpa only [Function.comp_def, WithLp.addEquiv_apply] using
    (volume_preserving_ofLp U V).integrable_comp_of_integrable hg

/-- The integrability of `f` on `WithLp 2 (U × V)` gives that of `(x, y) ↦ f (x, y)` for the
product of the volumes of the factors. -/
theorem comp_toLp_prod (hf : Integrable f) :
    Integrable (fun q : U × V ↦ f (toLp 2 q)) (volume.prod volume) :=
  integrable_comp_toLp_prod_iff.mpr hf

variable [NormedSpace ℝ W]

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

end Integrable

/-- **Tonelli's theorem on a half-space.** The integral over the half-space `(a, ∞) × V` of
`WithLp 2 (ℝ × V)` in normal and tangential coordinates:
`∫_{x₁ > a} F x = ∫_{r > 0} ∫ y, F (a + r, y)`. -/
theorem _root_.AEMeasurable.setLIntegral_lt_fst_eq_lintegral_lintegral_toLp {a : ℝ}
    {F : WithLp 2 (ℝ × V) → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict {x | a < x.fst})) :
    ∫⁻ x in {x | a < x.fst}, F x = ∫⁻ r in Set.Ioi 0, ∫⁻ y, F (toLp 2 (a + r, y)) := by
  have hS : toLp 2 ⁻¹' {x : WithLp 2 (ℝ × V) | a < x.fst} = Set.Ioi a ×ˢ (Set.univ : Set V) := by
    ext z; simp
  have hemb := (MeasurableEquiv.toLp 2 (ℝ × V)).measurableEmbedding
  have hvol := volume_preserving_toLp ℝ V
  have hF' : AEMeasurable (fun z : ℝ × V ↦ F (toLp 2 z))
      ((volume.prod volume).restrict (Set.Ioi a ×ˢ Set.univ)) := by
    simpa only [hS, ← Measure.volume_eq_prod, Function.comp_def] using
      hF.comp_quasiMeasurePreserving (hvol.restrict_preimage_emb hemb _).quasiMeasurePreserving
  have ha : (fun r : ℝ ↦ a + r) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext r; simp
  calc ∫⁻ x in {x | a < x.fst}, F x
      = ∫⁻ z in Set.Ioi a ×ˢ Set.univ, F (toLp 2 z) ∂volume.prod volume := by
        simp only [← hvol.setLIntegral_comp_preimage_emb hemb, hS, Measure.volume_eq_prod]
    _ = ∫⁻ t in Set.Ioi a, ∫⁻ y, F (toLp 2 (t, y)) := by
        simp only [setLIntegral_prod _ hF', Measure.restrict_univ]
    _ = ∫⁻ r in Set.Ioi 0, ∫⁻ y, F (toLp 2 (a + r, y)) := by
        rw [← ha]
        exact ((measurePreserving_add_left volume a).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addLeft a) (fun t ↦ ∫⁻ y, F (toLp 2 (t, y))) _).symm

end MeasureTheory

namespace LinearIsometryEquiv

open MeasureTheory WithLp

variable {U V Z W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup Z]
  [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An integral over `Z` is an integral over `U × V` for the product of the volumes, through a
linear isometry `e : Z ≃ WithLp 2 (U × V)`. -/
theorem integral_eq_integral_prod (e : Z ≃ₗᵢ[ℝ] WithLp 2 (U × V)) (h : Z → W) :
    ∫ ζ, h ζ = ∫ p : U × V, h (e.symm (toLp 2 p)) ∂(volume.prod volume) := by
  rw [← e.symm.measurePreserving.integral_comp e.symm.toHomeomorph.measurableEmbedding,
    ← (volume_preserving_toLp U V).integral_comp
      (MeasurableEquiv.toLp 2 (U × V)).measurableEmbedding, Measure.volume_eq_prod]

end LinearIsometryEquiv

section Tensor

open MeasureTheory WithLp

variable {U V 𝕜 ε : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace 𝕜] [TopologicalSpace ε] [SMul 𝕜 ε] [ContinuousSMul 𝕜 ε]
  {g : U → 𝕜} {f : V → ε}

/-- The tensor product `(x, y) ↦ g x • f y` of almost everywhere strongly measurable functions is
almost everywhere strongly measurable on `WithLp 2 (U × V)`. -/
theorem MeasureTheory.AEStronglyMeasurable.withLp_prod_smul (hg : AEStronglyMeasurable g volume)
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun z : WithLp 2 (U × V) ↦ g z.fst • f z.snd) volume :=
  by simpa only [Function.comp_def, Pi.smul_apply', WithLp.ofLp_fst, WithLp.ofLp_snd] using
    (hg.comp_fst.smul hf.comp_snd).comp_measurePreserving (volume_preserving_ofLp U V)

end Tensor

/-- The identification `EuclideanSpace.finAddEquivProd` of `ℝⁿ⁺ᵐ` with `ℝⁿ × ℝᵐ` preserves volume:
it is a linear isometry onto the `L²` product `WithLp 2 (ℝⁿ × ℝᵐ)`, whose volume is the product of
the volumes of the factors (`WithLp.volume_preserving_ofLp`). -/
theorem EuclideanSpace.volume_preserving_finAddEquivProd {n m : ℕ} :
    MeasureTheory.MeasurePreserving (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)) :=
  (WithLp.volume_preserving_ofLp _ _).comp (LinearIsometryEquiv.measurePreserving
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ ↦ ℝ)))
