/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.SelfDualHaar

/-!
# The covolume of a number field in its adeles for the normalized Haar measure

Let `K` be a number field with discriminant `d_K`, and `adeleHaar K = μ_∞ × μ_f` the normalized
Haar measure on `𝔸_K = K_∞ × 𝔸_f`: `dx` at the real places, `2 dx dy` at the complex places and
`μ_f(Ô) = 1` for `Ô = ∏_v 𝒪_v`. The fundamental domain `F × Ô` of `K` in `𝔸_K`
(`TauCeti.GlobalNumberFields.adeleFundamentalDomain`) has `adeleHaar` measure `|d_K|^(1/2)`: the
archimedean factor is `2^{r₂}` times the mixed-space covolume `2^{-r₂} |d_K|^(1/2)` of `𝓞_K`. So
`vol(𝔸_K / K) = |d_K|^(1/2)` for every measurable fundamental domain.

This differs from the value one of the self-dual normalization
(`TauCeti.GlobalNumberFields.adeleSelfDualHaar_adeleFundamentalDomain`) whenever `|d_K| > 1`, and
omitting the factor `2` at the complex places, that is, using Lebesgue measure on the mixed space
for `K_∞`, would give `2^{-r₂} |d_K|^(1/2)` instead.

## Main results

* `TauCeti.GlobalNumberFields.adeleHaar_adeleFundamentalDomain`: `F × Ô` has measure
  `|d_K|^(1/2)`.
* `MeasureTheory.IsAddFundamentalDomain.adeleHaar_eq`: every null-measurable fundamental domain of
  `K` acting on `𝔸_K` has measure `|d_K|^(1/2)`.
* `TauCeti.GlobalNumberFields.adeleHaar_adeleFundamentalDomain_ne_one`: this is not `1` when
  `|d_K| > 1`.
* `TauCeti.GlobalNumberFields.volume_prod_finiteAdeleHaar_adeleFundamentalDomain`: without the
  factor `2` at the complex places, the measure of `F × Ô` is `2^{-r₂} |d_K|^(1/2)`.
-/

public section

noncomputable section

open MeasureTheory Measure NumberField
open scoped NumberField.AdeleRing NNReal ENNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- `|d_K|^(1/2)` is a nonzero real number. -/
private theorem sqrt_nnnorm_discr_ne_zero : NNReal.sqrt ‖discr K‖₊ ≠ 0 := by
  simpa using discr_ne_zero K

open scoped Classical in
/-- **`K` has covolume `|d_K|^(1/2)` for the normalized Haar measure**: the fundamental domain
`F × Ô` of `K` in `𝔸_K` has `adeleHaar` measure `|d_K|^(1/2)`. -/
theorem adeleHaar_adeleFundamentalDomain :
    adeleHaar K (adeleFundamentalDomain K) = NNReal.sqrt ‖discr K‖₊ := by
  have h := adeleSelfDualHaar_adeleFundamentalDomain K
  rw [adeleSelfDualHaar_eq_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv (sqrt_nnnorm_discr_ne_zero K)] at h
  have h0 : (NNReal.sqrt ‖discr K‖₊ : ℝ≥0∞) ≠ 0 := by
    simpa using sqrt_nnnorm_discr_ne_zero K
  calc adeleHaar K (adeleFundamentalDomain K)
      = NNReal.sqrt ‖discr K‖₊ * ((NNReal.sqrt ‖discr K‖₊ : ℝ≥0∞)⁻¹ *
          adeleHaar K (adeleFundamentalDomain K)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.coe_ne_top, one_mul]
    _ = NNReal.sqrt ‖discr K‖₊ := by rw [h, mul_one]

/-- **`𝔸_K / K` has volume `|d_K|^(1/2)` for the normalized Haar measure**: every null-measurable
fundamental domain of `K` acting on `𝔸_K` by translation has `adeleHaar` measure `|d_K|^(1/2)`. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.adeleHaar_eq {s : Set 𝔸[K]}
    (hs : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) s (adeleHaar K)) :
    adeleHaar K s = NNReal.sqrt ‖discr K‖₊ :=
  have : Countable (AdeleRing.principalSubgroup (𝓞 K) K) :=
    (Set.countable_range (algebraMap K 𝔸[K])).to_subtype
  open scoped Classical in
  (hs.measure_eq (isAddFundamentalDomain_adeleFundamentalDomain K _)).trans
    (adeleHaar_adeleFundamentalDomain K)

open scoped Classical in
/-- **The normalized and self-dual covolumes differ when `|d_K| > 1`**: the fundamental domain
`F × Ô` has `adeleHaar` measure `|d_K|^(1/2) ≠ 1`, whereas its self-dual measure is `1`. -/
theorem adeleHaar_adeleFundamentalDomain_ne_one (hK : 1 < |discr K|) :
    adeleHaar K (adeleFundamentalDomain K) ≠ 1 := by
  rw [adeleHaar_adeleFundamentalDomain, ne_eq, ENNReal.coe_eq_one, NNReal.sqrt_eq_one]
  intro h
  have h' : ((‖discr K‖₊ : ℝ≥0) : ℝ) = 1 := by rw [h, NNReal.coe_one]
  rw [coe_nnNorm, Int.norm_eq_abs] at h'
  exact absurd (by exact_mod_cast h' : |discr K| = 1) hK.ne'

open scoped Classical in
/-- **Without the factor `2` at the complex places**: for Lebesgue measure on the mixed space,
transported to `K_∞`, times the normalized measure `μ_f` on the finite adeles, the fundamental
domain `F × Ô` has measure `2^{-r₂} |d_K|^(1/2)`. -/
theorem volume_prod_finiteAdeleHaar_adeleFundamentalDomain :
    ((volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm).prod (finiteAdeleHaar K))
        (adeleFundamentalDomain K) =
      (2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * NNReal.sqrt ‖discr K‖₊ := by
  rw [measure_adeleFundamentalDomain, finiteAdeleHaar_integralAdeles, mul_one]

end TauCeti.GlobalNumberFields
