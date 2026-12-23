/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.OpNorm
public import TauCeti.RingTheory.FractionalIdeal.LinearMap
public import TauCeti.RingTheory.FractionalIdeal.Norm

import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# The height of a linear map between hermitian vector bundles

Let `E` and `F` be finitely generated modules over the ring of integers of a number field `K`, with
hermitian metrics, and let `φ : K ⊗ E → K ⊗ F` be a nonzero `K`-linear map between their generic
fibres. The height of `φ` is

`h(φ) = (log N(I_φ) + ∑_σ log ‖φ‖_σ) / [K : ℚ]`,

where `I_φ` is the fractional ideal of the scalars `a` such that `a φ` maps `E` into `F`
(`TauCeti.FractionalIdeal.ofLinearMap`) and `‖φ‖_σ` is the operator norm at the complex embedding
`σ` (`TauCeti.HermitianMetric.opNorm`).

The term `log N(I_φ)` is the contribution of the finite places. At a prime `𝔭`, let `𝔭^m` be the
smallest power of `𝔭` such that `φ` maps `E_𝔭` into `𝔭^m F_𝔭`. The operator norm of `φ` for the
lattice norms at `𝔭` is `‖φ‖_𝔭 = N(𝔭)^{-m}`, and `-m` is the multiplicity of `𝔭` in `I_φ`:
`TauCeti.FractionalIdeal.count_ofLinearMap_le_iff` says that this multiplicity is at most `a`
exactly when `φ` maps `E_𝔭` into `𝔭^{-a} F_𝔭`. So `log N(I_φ) = ∑_𝔭 log ‖φ‖_𝔭`, a sum over all
primes; `TauCeti.HermitianMetric.height_eq_finsum` states the height in this form.

## Main definitions

* `TauCeti.HermitianMetric.height`: the height `h(φ)` of a nonzero map `φ`. The zero map has no
  height, and all results are for nonzero maps.

## Main results

* `TauCeti.HermitianMetric.height_smul`: `h(a φ) = h(φ)` for `φ ≠ 0` and `a ∈ K`, `a ≠ 0`.
* `TauCeti.HermitianMetric.height_comp_le`: `h(ψ ∘ φ) ≤ h(ψ) + h(φ)` when `ψ ∘ φ ≠ 0`.
* `TauCeti.HermitianMetric.height_le_sum_log_opNorm_div_finrank`: the height of a nonzero map that
  sends `E` into `F` is at most its archimedean part.
* `TauCeti.HermitianMetric.height_comp_baseChange_comap_le`: restriction along an injective map
  `f : G → E`, for the pullback metric on `G`, does not increase the height when the restriction is
  nonzero.
* `TauCeti.HermitianMetric.height_rescale`: the height for the rescaled metrics `Ē(c)` and `F̄(c')`
  is `h(φ) + c - c'` for `φ ≠ 0`.

## References

* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS 93
  (2001), 161–221, (4.10), p. 199.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Sem. Mat. Univ.
  Padova 119 (2008), 21–95, Déf. 6.1, p. 77.
-/

public noncomputable section

open scoped TensorProduct nonZeroDivisors
open IsDedekindDomain NumberField _root_.FractionalIdeal TauCeti.FractionalIdeal

namespace TauCeti.HermitianMetric

variable {K : Type*} [Field K] [NumberField K]
variable {E F G : Type*} [AddCommGroup E] [Module (𝓞 K) E] [Module.Finite (𝓞 K) E]
  [AddCommGroup F] [Module (𝓞 K) F] [Module.Finite (𝓞 K) F]
  [AddCommGroup G] [Module (𝓞 K) G] [Module.Finite (𝓞 K) G]

open scoped Classical in
/-- The **height** `h(φ) = (log N(I_φ) + ∑_σ log ‖φ‖_σ) / [K : ℚ]` of a nonzero `K`-linear map `φ`
between the generic fibres of `E` and `F`, for the hermitian metrics `h` on `E` and `h'` on `F`.
Here `I_φ` is the fractional ideal of the scalars `a` such that `a φ` maps `E` into `F`, and `‖φ‖_σ`
is the operator norm at the complex embedding `σ`. The zero map has no height; the definition
assigns it a junk value, which no result uses. -/
def height (h : HermitianMetric K E) (h' : HermitianMetric K F)
    (φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F) : ℝ :=
  if hφ : φ = 0 then 0 else
    (Real.log (absNorm (ofLinearMap φ hφ)) + ∑ σ : K →+* ℂ, Real.log (h.opNorm h' σ φ)) /
      Module.finrank ℚ K

variable (h : HermitianMetric K E) (h' : HermitianMetric K F) (h'' : HermitianMetric K G)

/-- The height of a nonzero map in terms of its fractional ideal and its operator norms. -/
theorem height_def {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} (hφ : φ ≠ 0) :
    h.height h' φ =
      (Real.log (absNorm (ofLinearMap φ hφ)) + ∑ σ : K →+* ℂ, Real.log (h.opNorm h' σ φ)) /
        Module.finrank ℚ K :=
  dite_eq_right hφ

/-- The height of a nonzero map as a sum over all places: the prime `𝔭` contributes `log N(𝔭)` times
the multiplicity of `𝔭` in the fractional ideal of `φ`, and the complex embedding `σ` contributes
`log ‖φ‖_σ`. A bound of `φ` on the lattices at `𝔭` bounds this multiplicity, by
`TauCeti.FractionalIdeal.count_ofLinearMap_le_iff`. -/
theorem height_eq_finsum {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} (hφ : φ ≠ 0) :
    h.height h' φ =
      (∑ᶠ v : HeightOneSpectrum (𝓞 K),
          (count K v (ofLinearMap φ hφ) : ℝ) * Real.log (Nat.card (𝓞 K ⧸ v.asIdeal)) +
        ∑ σ : K →+* ℂ, Real.log (h.opNorm h' σ φ)) / Module.finrank ℚ K := by
  rw [h.height_def h' hφ, log_absNorm_eq_finsum]

/-- **Product formula.** Multiplying a nonzero map by a nonzero scalar does not change its
height. -/
theorem height_smul {a : K} (ha : a ≠ 0) {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} (hφ : φ ≠ 0) :
    h.height h' (a • φ) = h.height h' φ := by
  have hσ (σ : K →+* ℂ) : ‖σ a‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero σ).2 ha)
  have hN : (|(Algebra.norm ℚ a : ℝ)| : ℝ) ≠ 0 := by
    simpa [Algebra.norm_eq_zero_iff] using ha
  have hI : (absNorm (ofLinearMap φ hφ) : ℝ) ≠ 0 := by
    exact_mod_cast (absNorm_pos (ofLinearMap_ne_zero hφ)).ne'
  have hfin : (absNorm (ofLinearMap (a • φ) (smul_ne_zero ha hφ)) : ℝ) =
      absNorm (ofLinearMap φ hφ) / |(Algebra.norm ℚ a : ℝ)| := by
    rw [ofLinearMap_smul hφ ha, ← spanSingleton_inv, map_mul, map_inv₀, absNorm_span_singleton]
    push_cast
    exact inv_mul_eq_div _ _
  have harch : ∑ σ : K →+* ℂ, Real.log (h.opNorm h' σ (a • φ)) =
      ∑ σ : K →+* ℂ, Real.log (h.opNorm h' σ φ) + Real.log |(Algebra.norm ℚ a : ℝ)| := by
    simp_rw [opNorm_smul, fun σ ↦ Real.log_mul (hσ σ) (h.opNorm_pos h' σ hφ).ne',
      Finset.sum_add_distrib]
    rw [← prod_norm_embedding_eq_abs_norm, Real.log_prod fun σ _ ↦ hσ σ, add_comm]
  rw [h.height_def h' (smul_ne_zero ha hφ), h.height_def h' hφ, hfin, Real.log_div hI hN, harch,
    sub_add_add_cancel]

/-- The height is subadditive along compositions with nonzero composite. -/
theorem height_comp_le {ψ : K ⊗[𝓞 K] F →ₗ[K] K ⊗[𝓞 K] G} {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F}
    (hψφ : ψ ∘ₗ φ ≠ 0) : h.height h'' (ψ ∘ₗ φ) ≤ h'.height h'' ψ + h.height h' φ := by
  have hψ : ψ ≠ 0 := by
    rintro rfl
    exact hψφ (LinearMap.zero_comp φ)
  have hφ : φ ≠ 0 := by
    rintro rfl
    exact hψφ (LinearMap.comp_zero ψ)
  have hI := ofLinearMap_ne_zero hψ
  have hJ := ofLinearMap_ne_zero hφ
  have hfin : Real.log (absNorm (ofLinearMap (ψ ∘ₗ φ) hψφ)) ≤
      Real.log (absNorm (ofLinearMap ψ hψ)) + Real.log (absNorm (ofLinearMap φ hφ)) := by
    rw [← Real.log_mul (Rat.cast_ne_zero.mpr (absNorm_pos hI).ne')
      (Rat.cast_ne_zero.mpr (absNorm_pos hJ).ne')]
    refine Real.log_le_log (Rat.cast_pos.mpr (absNorm_pos (ofLinearMap_ne_zero hψφ))) ?_
    exact_mod_cast (absNorm_le_absNorm_of_le (mul_ne_zero hI hJ)
      (ofLinearMap_mul_ofLinearMap_le hψ hφ hψφ)).trans_eq (map_mul _ _ _)
  have harch : ∑ σ : K →+* ℂ, Real.log (h.opNorm h'' σ (ψ ∘ₗ φ)) ≤
      ∑ σ : K →+* ℂ, Real.log (h'.opNorm h'' σ ψ) + ∑ σ : K →+* ℂ, Real.log (h.opNorm h' σ φ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [← Real.log_mul (h'.opNorm_pos h'' σ hψ).ne' (h.opNorm_pos h' σ hφ).ne']
    exact Real.log_le_log (h.opNorm_pos h'' σ hψφ) (h.opNorm_comp_le h' h'' σ ψ φ)
  rw [h.height_def h'' hψφ, h'.height_def h'' hψ, h.height_def h' hφ, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith

/-- The height of a nonzero map that sends the image of `E` into the image of `F` is at most its
archimedean part `(∑_σ log ‖φ‖_σ) / [K : ℚ]`. -/
theorem height_le_sum_log_opNorm_div_finrank {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} (hφ : φ ≠ 0)
    (hint : ∀ x : E, ∃ y : F, φ (1 ⊗ₜ x) = 1 ⊗ₜ[𝓞 K] y) :
    h.height h' φ ≤ (∑ σ : K →+* ℂ, Real.log (h.opNorm h' σ φ)) / Module.finrank ℚ K := by
  have hle : absNorm (ofLinearMap φ hφ) ≤ 1 := by
    simpa using absNorm_le_absNorm_of_le one_ne_zero ((one_le_ofLinearMap_iff hφ).2 hint)
  have hlog : Real.log (absNorm (ofLinearMap φ hφ)) ≤ 0 :=
    Real.log_nonpos (by exact_mod_cast absNorm_nonneg _) (by exact_mod_cast hle)
  rw [h.height_def h' hφ]
  exact div_le_div_of_nonneg_right (add_le_of_nonpos_left hlog) (Nat.cast_nonneg _)

/-- The identity of a nonzero generic fibre has height `0`. -/
@[simp]
theorem height_id [Nontrivial (K ⊗[𝓞 K] E)] :
    h.height h (LinearMap.id : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] E) = 0 := by
  have hid : (LinearMap.id : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] E) ≠ 0 := by
    rw [← Module.End.one_eq_id]
    exact one_ne_zero
  refine le_antisymm ?_ ?_
  · simpa using
      h.height_le_sum_log_opNorm_div_finrank h hid fun x ↦ ⟨x, LinearMap.id_apply _⟩
  · have hle := h.height_comp_le h h (ψ := LinearMap.id) (φ := LinearMap.id)
      (by rwa [LinearMap.id_comp])
    rwa [LinearMap.id_comp, le_add_iff_nonneg_left] at hle

/-- Let `f : G → E` be an injective `𝓞 K`-linear map, for instance the inclusion of a submodule. For
the pullback metric on `G`, the restriction of `φ` along `f` has height at most that of `φ`, when
this restriction is nonzero. -/
theorem height_comp_baseChange_comap_le {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} (f : G →ₗ[𝓞 K] E)
    (hf : Function.Injective f) (hφ : φ ∘ₗ f.baseChange K ≠ 0) :
    (h.comap f hf).height h' (φ ∘ₗ f.baseChange K) ≤ h.height h' φ := by
  have hf0 : f.baseChange K ≠ 0 := fun h0 ↦ hφ (by rw [h0, LinearMap.comp_zero])
  refine ((h.comap f hf).height_comp_le h h' hφ).trans (add_le_of_nonpos_right ?_)
  refine ((h.comap f hf).height_le_sum_log_opNorm_div_finrank h hf0 fun x ↦
    ⟨f x, LinearMap.baseChange_tmul _ _ _⟩).trans ?_
  exact div_nonpos_of_nonpos_of_nonneg
    (Finset.sum_nonpos fun σ _ ↦ Real.log_nonpos ((h.comap f hf).opNorm_nonneg h σ _)
      (h.opNorm_comap_baseChange_le_one σ f hf)) (Nat.cast_nonneg _)

/-- Rescaling the metrics to `Ē(c)` and `F̄(c')` adds `c - c'` to the height of a nonzero map. -/
theorem height_rescale (c c' : ℝ) {φ : K ⊗[𝓞 K] E →ₗ[K] K ⊗[𝓞 K] F} (hφ : φ ≠ 0) :
    (h.rescale c).height (h'.rescale c') φ = h.height h' φ + c - c' := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hsum : ∑ σ : K →+* ℂ, Real.log ((h.rescale c).opNorm (h'.rescale c') σ φ) =
      Module.finrank ℚ K * (c - c') + ∑ σ : K →+* ℂ, Real.log (h.opNorm h' σ φ) := by
    simp_rw [opNorm_rescale, fun σ ↦ Real.log_mul (Real.exp_ne_zero (c - c'))
      (h.opNorm_pos h' σ hφ).ne', Real.log_exp, Finset.sum_add_distrib]
    simp [← Embeddings.card K ℂ, mul_sub]
  rw [(h.rescale c).height_def (h'.rescale c') hφ, h.height_def h' hφ, hsum]
  field_simp
  ring

end TauCeti.HermitianMetric
