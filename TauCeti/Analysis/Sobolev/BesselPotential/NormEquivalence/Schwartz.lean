/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The `W^{k,p}` and `H^{k,p}` norms of Schwartz functions

Let `E` be a finite-dimensional real inner product space, `1 < p < ∞` and `k` a natural number.
For a complex Schwartz function `u` on `E`, this file compares the norm of `u` in Mathlib's
Bessel-potential space `H^{k,p}(E, ℂ)` with the `Lᵖ` norms of the classical derivatives of orders
`0` through `k` of `u` and of its real and imaginary parts: there are constants `C` and `C'` with

`‖u‖_{H^{k,p}} ≤ C ∑_{i ≤ k} (‖Dⁱ (Re u)‖_{Lᵖ} + ‖Dⁱ (Im u)‖_{Lᵖ})` and
`‖Dⁱ u‖_{Lᵖ} ≤ C' ‖u‖_{H^{k,p}}` for `i ≤ k`

(`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_sum_lpNorm_iteratedFDeriv_re_add_im` and
`SchwartzMap.exists_lpNorm_iteratedFDeriv_le_norm_toBesselPotentialSpaceCLM`). These are the
complex-valued, quantitative forms of Calderón's identification `W^{k,p}(E) = H^{k,p}(E)` of
`TauCeti.Wkp.toBesselPotentialSpace`, which concerns real functions.

The reduction to real functions uses that complex conjugation is isometric on `H^{s,p}`
(`BesselPotentialSpace.norm_conjPostcomp_apply`), so that the real part `(u + conj u) / 2` of a
Schwartz function has `H^{s,p}` norm at most that of `u`
(`SchwartzMap.norm_toBesselPotentialSpaceCLM_postcompCLM_re_le`), for every real order `s` and
every `1 ≤ p ≤ ∞`.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.5.6 (the spaces `H^{k,p}` and
  `W^{k,p}` coincide for `1 < p < ∞`).
-/

public section

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ENNReal FourierTransform SchwartzMap BesselPotentialSpace

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Real parts -/

section RealPart

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The real part does not increase the `H^{s,p}` norm.** For every real order `s` and
`1 ≤ p ≤ ∞`, the real part `x ↦ (u x).re` of a complex Schwartz function `u`, as a complex Schwartz
function, has `H^{s,p}` norm at most that of `u`. -/
theorem norm_toBesselPotentialSpaceCLM_postcompCLM_re_le (u : 𝓢(E, ℂ)) :
    ‖toBesselPotentialSpaceCLM s p (postcompCLM (ofRealCLM ∘L reCLM) u)‖ ≤
      ‖toBesselPotentialSpaceCLM s p u‖ := by
  -- The real part is `(u + conj u) / 2`, and conjugation is isometric on `H^{s,p}`.
  have h : postcompCLM (ofRealCLM ∘L reCLM) u = (2⁻¹ : ℂ) • (u + conjCLM u) := by
    ext1 x
    simp only [postcompCLM_apply, ContinuousLinearMap.comp_apply, reCLM_apply, ofRealCLM_apply,
      smul_apply, add_apply, conjCLM_apply, smul_eq_mul, add_conj]
    push_cast
    ring
  have hconj : ‖toBesselPotentialSpaceCLM s p (conjCLM u)‖ = ‖toBesselPotentialSpaceCLM s p u‖ := by
    rw [conjCLM_eq_conjPostcompCLM, toBesselPotentialSpaceCLM_conjPostcompCLM,
      BesselPotentialSpace.norm_conjPostcomp_apply _ fun z ↦ by simp]
  rw [h, map_smul, map_add, norm_smul]
  calc ‖(2⁻¹ : ℂ)‖ * ‖toBesselPotentialSpaceCLM s p u + toBesselPotentialSpaceCLM s p (conjCLM u)‖
      ≤ 2⁻¹ * (‖toBesselPotentialSpaceCLM s p u‖ +
          ‖toBesselPotentialSpaceCLM s p (conjCLM u)‖) := by
        rw [norm_inv, RCLike.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ = ‖toBesselPotentialSpaceCLM s p u‖ := by
        rw [hconj]
        ring

end RealPart

/-! ### Comparison with the `Lᵖ` norms of the derivatives -/

section Comparison

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)

include hp hp_top

/-- The real part of a complex Schwartz function `v`, as an element of `W^{k,p}(E)`: its image in
`H^{k,p}` is the real part of `v`, as a complex Schwartz function, and its norm is at most the sum
of the `Lᵖ` norms of the derivatives of the real part of `v`. -/
private theorem exists_wkp_re (k : ℕ) (v : 𝓢(E, ℂ)) :
    ∃ w : TauCeti.Wkp (volume : Measure E) ⊤ p k,
      (TauCeti.Wkp.value k w : E → ℝ) =ᵐ[volume] (reCLM ∘ v) ∧
      TauCeti.Wkp.toBesselPotentialSpace hp hp_top k w =
        toBesselPotentialSpaceCLM k p (postcompCLM (ofRealCLM ∘L reCLM) v) ∧
      ‖w‖ ≤ ∑ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i (reCLM ∘ v)) p volume := by
  have hle (i : ℕ) (x : E) : ‖iteratedFDeriv ℝ i (reCLM ∘ v) x‖ ≤ ‖iteratedFDeriv ℝ i v x‖ :=
    (reCLM.norm_iteratedFDeriv_comp_left (v.smooth ⊤).contDiffAt
      (by exact_mod_cast le_top)).trans (by rw [reCLM_norm, one_mul])
  have hre : ContDiff ℝ (⊤ : ℕ∞) (reCLM ∘ v) := reCLM.contDiff.comp (v.smooth ⊤)
  have hmem (i : ℕ) : MemLp (iteratedFDeriv ℝ i (reCLM ∘ v)) p volume :=
    (memLp_iteratedFDeriv v i p volume).of_le
      (hre.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      (ae_of_all _ (hle i))
  obtain ⟨w, hw, hwn⟩ := TauCeti.Wkp.exists_value_ae_eq_and_norm_le (mu := volume) (p := p)
    (hre.of_le (by exact_mod_cast le_top)) fun i _ ↦ hmem i
  refine ⟨w, hw, BesselPotentialSpace.ext ?_, hwn⟩
  ext φ
  rw [TauCeti.Wkp.toDistr_toBesselPotentialSpace_apply, toDistr_toBesselPotentialSpaceCLM,
    toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae (hw.mono fun x hx ↦ ?_)
  simp [hx, postcompCLM_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ p)] hp hp_top in
/-- A complex Schwartz function is the sum of its real part and `i` times the real part of `-i u`,
both read as complex Schwartz functions. -/
private theorem eq_postcompCLM_re_add_I_smul (u : 𝓢(E, ℂ)) :
    u = postcompCLM (ofRealCLM ∘L reCLM) u + I • postcompCLM (ofRealCLM ∘L reCLM) (-I • u) := by
  ext x
  simp only [add_apply, smul_apply, postcompCLM_apply, ContinuousLinearMap.comp_apply,
    reCLM_apply, ofRealCLM_apply, smul_eq_mul]
  rw [neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg, mul_comm I]
  exact (re_add_im (u x)).symm

/-- **The `H^{k,p}` norm of a Schwartz function is bounded by the `Lᵖ` norms of the derivatives of
its real and imaginary parts.** For `1 < p < ∞` and a natural number `k` there is a constant `C`
such that every complex Schwartz function `u` on `E` satisfies
`‖u‖_{H^{k,p}} ≤ C ∑_{i ≤ k} (‖Dⁱ (Re u)‖_{Lᵖ} + ‖Dⁱ (Im u)‖_{Lᵖ})`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_le_sum_lpNorm_iteratedFDeriv_re_add_im (k : ℕ) :
    ∃ C, ∀ u : 𝓢(E, ℂ), ‖toBesselPotentialSpaceCLM k p u‖ ≤
      C * ∑ i ∈ Finset.range (k + 1), (lpNorm (iteratedFDeriv ℝ i (reCLM ∘ u)) p volume +
        lpNorm (iteratedFDeriv ℝ i (imCLM ∘ u)) p volume) := by
  set T := TauCeti.Wkp.toBesselPotentialSpace (E := E) hp hp_top k
  refine ⟨‖T‖, fun u ↦ ?_⟩
  set R : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℂ) := postcompCLM (ofRealCLM ∘L reCLM)
  -- Each of the two real parts in `u = Re u + i Re (-i u)` is bounded through `W^{k,p}`.
  have hR (v : 𝓢(E, ℂ)) : ‖toBesselPotentialSpaceCLM k p (R v)‖ ≤
      ‖T‖ * ∑ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i (reCLM ∘ v)) p volume := by
    obtain ⟨w, -, hwT, hwn⟩ := exists_wkp_re hp hp_top k v
    rw [← hwT]
    exact (T.le_opNorm w).trans (mul_le_mul_of_nonneg_left hwn (norm_nonneg _))
  have hI : reCLM ∘ ⇑(-I • u) = imCLM ∘ u := by
    funext x
    simp
  have h₁ := hR u
  have h₂ := hR (-I • u)
  rw [hI] at h₂
  calc ‖toBesselPotentialSpaceCLM k p u‖
      = ‖toBesselPotentialSpaceCLM k p (R u) + I • toBesselPotentialSpaceCLM k p (R (-I • u))‖ := by
        conv_lhs => rw [eq_postcompCLM_re_add_I_smul u]
        rw [map_add, map_smul]
    _ ≤ ‖toBesselPotentialSpaceCLM k p (R u)‖ + ‖toBesselPotentialSpaceCLM k p (R (-I • u))‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_I, one_mul]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, mul_add]
        linarith

/-- The derivatives through order `k` of the real part of a Schwartz function `v` are bounded in
`Lᵖ` by the `H^{k,p}` norm of `v`, through `W^{k,p}`. -/
private theorem exists_lpNorm_iteratedFDeriv_postcompCLM_re_le (k : ℕ) :
    ∃ C, ∀ v : 𝓢(E, ℂ), ∀ i ≤ k,
      lpNorm (iteratedFDeriv ℝ i (postcompCLM (ofRealCLM ∘L reCLM) v)) p volume ≤
        C * ‖toBesselPotentialSpaceCLM k p v‖ := by
  obtain ⟨K, hK⟩ := TauCeti.Wkp.exists_norm_le_mul_norm_toBesselPotentialSpace (E := E) hp hp_top k
  refine ⟨max K 0, fun v i hi ↦ ?_⟩
  obtain ⟨w, hw, hwT, -⟩ := exists_wkp_re hp hp_top k v
  have hRv : ⇑(postcompCLM (ofRealCLM ∘L reCLM) v) = ofRealCLM ∘ (reCLM ∘ v) :=
    funext fun x ↦ postcompCLM_apply _ v x
  have hre : ContDiff ℝ (⊤ : ℕ∞) (reCLM ∘ v) := reCLM.contDiff.comp (v.smooth ⊤)
  have hres : (volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E) = volume :=
    Measure.restrict_coe_opens_top _
  have h := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k w
    (hre.contDiffOn.of_le (by exact_mod_cast le_top)) (ae_restrict_of_ae hw) i hi
  rw [hres] at h
  have hmem : MemLp (iteratedFDeriv ℝ i (reCLM ∘ v)) p volume :=
    (memLp_iteratedFDeriv v i p volume).of_le
      (hre.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (reCLM.norm_iteratedFDeriv_comp_left (v.smooth ⊤).contDiffAt
        (by exact_mod_cast le_top)).trans (by rw [reCLM_norm, one_mul]))
  calc lpNorm (iteratedFDeriv ℝ i (postcompCLM (ofRealCLM ∘L reCLM) v)) p volume
      ≤ lpNorm (fun x ↦ ‖iteratedFDeriv ℝ i (reCLM ∘ v) x‖) p volume := by
        refine lpNorm_mono_real hmem.norm fun x ↦ ?_
        rw [hRv]
        exact (ofRealCLM.norm_iteratedFDeriv_comp_left hre.contDiffAt
          (by exact_mod_cast le_top)).trans (by rw [ofRealCLM_norm, one_mul])
    _ = lpNorm (iteratedFDeriv ℝ i (reCLM ∘ v)) p volume :=
        lpNorm_norm hmem.aestronglyMeasurable p
    _ ≤ ‖w‖ := h
    _ ≤ K * ‖TauCeti.Wkp.toBesselPotentialSpace hp hp_top k w‖ := hK w
    _ ≤ max K 0 * ‖toBesselPotentialSpaceCLM k p v‖ := by
        rw [hwT]
        gcongr
        · exact le_max_left _ _
        · exact norm_toBesselPotentialSpaceCLM_postcompCLM_re_le v

/-- **The `Lᵖ` norms of the derivatives of a Schwartz function are bounded by its `H^{k,p}`
norm.** For `1 < p < ∞` and a natural number `k` there is a constant `C` such that every complex
Schwartz function `u` on `E` satisfies `‖Dⁱ u‖_{Lᵖ} ≤ C ‖u‖_{H^{k,p}}` for every `i ≤ k`. -/
theorem exists_lpNorm_iteratedFDeriv_le_norm_toBesselPotentialSpaceCLM (k : ℕ) :
    ∃ C, ∀ u : 𝓢(E, ℂ), ∀ i ≤ k,
      lpNorm (iteratedFDeriv ℝ i u) p volume ≤ C * ‖toBesselPotentialSpaceCLM k p u‖ := by
  obtain ⟨C, hR⟩ := exists_lpNorm_iteratedFDeriv_postcompCLM_re_le hp hp_top (E := E) k
  set R : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℂ) := postcompCLM (ofRealCLM ∘L reCLM)
  refine ⟨2 * C, fun u i hi ↦ ?_⟩
  -- Split `u = Re u + i Re (-i u)`.
  have hcoe : ⇑(R u + I • R (-I • u)) = ⇑(R u) + ⇑(I • R (-I • u)) := rfl
  have hcoe' : ⇑(I • R (-I • u)) = I • ⇑(R (-I • u)) := rfl
  have hsplit : iteratedFDeriv ℝ i u =
      iteratedFDeriv ℝ i (R u) + I • iteratedFDeriv ℝ i (R (-I • u)) := by
    conv_lhs => rw [eq_postcompCLM_re_add_I_smul u]
    funext x
    rw [hcoe, iteratedFDeriv_add_apply
        (((R u).smooth ⊤).contDiffAt.of_le (by exact_mod_cast le_top))
        (((I • R (-I • u)).smooth ⊤).contDiffAt.of_le (by exact_mod_cast le_top)),
      hcoe', iteratedFDeriv_const_smul_apply
        (((R (-I • u)).smooth ⊤).contDiffAt.of_le (by exact_mod_cast le_top))]
    rfl
  have h₁ := hR u i hi
  have h₂ := hR (-I • u) i hi
  rw [map_smul (toBesselPotentialSpaceCLM (k : ℝ) p), norm_smul, norm_neg, norm_I, one_mul] at h₂
  rw [hsplit]
  refine (lpNorm_add_le (memLp_iteratedFDeriv (R u) i p volume) hp.le).trans ?_
  rw [lpNorm_const_smul, nnNorm_I, NNReal.coe_one, one_mul]
  linarith

end Comparison

end SchwartzMap
