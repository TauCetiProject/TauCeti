/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Interpolation of type constants

Let `E` be a complex normed space and let `ν` be a coefficient law on a scalar field `𝕜` whose
action on `E` commutes with the complex one, for instance real signs or complex phases. Finite
synthesis `x ↦ ∑ i, zᵢ • xᵢ`, with independent coefficients `zᵢ` of law `ν`, is complex-linear
from the counting `ℓᵖ` space of `E`-valued tuples to the Bochner space `Lˢ(E)` of the product law.
Its operator norm at length `n` is the type constant `typeAt E ν p s n`. The Riesz–Thorin theorem
therefore interpolates type constants geometrically: for `0 < θ < 1` and

`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / s = (1 - θ) / s₀ + θ / s₁`,

the bounds `τᵛ(p₀; s₀) ≤ M₀` and `τᵛ(p₁; s₁) ≤ M₁` give `τᵛ(p; s) ≤ M₀ ^ (1 - θ) * M₁ ^ θ`, at
each length (`TauCeti.TypeCotype.typeAt_le_rpow_mul_rpow`) and uniformly
(`TauCeti.TypeCotype.tau_le_rpow_mul_rpow`). Real spaces are reached through isometric real
embeddings into complex ones, since type constants for real signs only decrease along them.

Interpolating with the elementary type-one estimate turns logarithmic type-two bounds into
type-`p` bounds for all `1 ≤ p ≤ 2`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 55–56 and 59–62.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §2.2.a.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace 𝕜 E]
  [SMulCommClass 𝕜 ℂ E] {ν : Measure 𝕜} {n : ℕ}

/-- Finite synthesis with coefficients in `𝕜`, on simple functions on `Fin n`, as a complex-linear
map into almost-everywhere classes for the product law. It is the operator to which the
Riesz–Thorin theorem is applied. -/
private noncomputable def synthesis (ν : Measure 𝕜) (n : ℕ) :
    SimpleFunc (Fin n) E →ₗ[ℂ] ((Fin n → 𝕜) →ₘ[Measure.pi fun _ : Fin n ↦ ν] E) where
  toFun x := AEEqFun.mk (fun z ↦ ∑ i, z i • x i)
    (by fun_prop : Continuous fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable
  map_add' x y := by
    rw [AEEqFun.mk_add_mk]
    congr 1
    ext z
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    rw [AEEqFun.smul_mk]
    congr 1
    ext z
    simp [Finset.smul_sum, smul_comm (z _) c]

/-- The `Lˢ` norm of the synthesis of a simple function is its random norm. -/
private theorem eLpNorm_synthesis (x : SimpleFunc (Fin n) E) (s : ℝ≥0∞) :
    eLpNorm (synthesis ν n x) s (Measure.pi fun _ ↦ ν) = lawNorm ν s ⇑x := by
  rw [lawNorm_def]
  exact eLpNorm_congr_ae (AEEqFun.coeFn_mk (μ := Measure.pi fun _ : Fin n ↦ ν)
    (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) _)

variable {p₀ p₁ p s₀ s₁ s : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ} {M₀ M₁ : ℝ≥0}

/-- A fixed-length type bound is a bound for the synthesis operator on the counting `ℓᵖ`
space. -/
private theorem eLpNorm_synthesis_le [Fact (1 ≤ p)] (h : typeAt E ν p s n ≤ M₀)
    (x : SimpleFunc (Fin n) E) :
    eLpNorm (synthesis ν n x) s (Measure.pi fun _ ↦ ν) ≤ M₀ * eLpNorm x p Measure.count := by
  rw [eLpNorm_synthesis, eLpNorm_count_eq_enorm_toLp, ← ofReal_norm]
  exact (lawNorm_le_typeAt_mul _).trans (mul_le_mul_left h _)

variable [SigmaFinite ν]

/-- **Interpolation of type constants at a fixed length.** For a complex normed space and a
coefficient law whose field acts compatibly, type bounds `M₀` at `(p₀, s₀)` and `M₁` at
`(p₁, s₁)` give the bound `M₀ ^ (1 - θ) * M₁ ^ θ` at the interpolated sequence exponent `p`
and moment `s`. -/
theorem typeAt_le_rpow_mul_rpow (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (hθ : θ ∈ Set.Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (h₀ : typeAt E ν p₀ s₀ n ≤ M₀) (h₁ : typeAt E ν p₁ s₁ n ≤ M₁) :
    typeAt E ν p s n ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) := by
  have : Fact (1 ≤ p) :=
    ⟨one_le_of_inv_eq Fact.out Fact.out (Set.Ioo_subset_Icc_self hθ) hp⟩
  refine typeAt_le_iff.mpr fun x ↦ ?_
  -- A tuple on the finite discrete type `Fin n` is a simple function; Mathlib has no coercion
  -- lemma for `SimpleFunc.ofFinite`, whose coercion is the tuple by definition.
  have hx : ⇑(SimpleFunc.ofFinite x) = x := rfl
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm hs₀ hs₁ hθ hp hs
    (eLpNorm_synthesis_le h₀) (eLpNorm_synthesis_le h₁) (SimpleFunc.ofFinite x)
  rwa [eLpNorm_synthesis, eLpNorm_count_eq_enorm_toLp, ← ofReal_norm, hx] at key

/-- **Interpolation of type constants.** For a complex normed space and a coefficient law whose
field acts compatibly, uniform type bounds `M₀` at `(p₀, s₀)` and `M₁` at `(p₁, s₁)` give the
uniform bound `M₀ ^ (1 - θ) * M₁ ^ θ` at the interpolated sequence exponent `p` and moment `s`. -/
theorem tau_le_rpow_mul_rpow (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (hθ : θ ∈ Set.Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (h₀ : tau E ν p₀ s₀ ≤ M₀) (h₁ : tau E ν p₁ s₁ ≤ M₁) :
    tau E ν p s ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) := by
  rw [tau_def]
  exact iSup_le fun n ↦ typeAt_le_rpow_mul_rpow hs₀ hs₁ hθ hp hs
    ((typeAt_le_tau n).trans h₀) ((typeAt_le_tau n).trans h₁)

end TauCeti.TypeCotype
