/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Sobolev.EnergyGroup
public import TauCeti.Analysis.Sobolev.Homogeneous.H1.Conjugation

/-!
# Real waves as complex half-waves

For real wave data `(f, g)` in `\dot H^1 × L²`, one complex profile `z = f + i D⁻¹g` suffices,
where `D = √(-Δ)`. The inverse map `realWaveData` sends `z` to `(Re z, D Im z)` and is a
real-linear isometry onto exactly the real data inside the complex energy space. This
lets one recover real wave profiles from complex half-wave profiles without changing the norm.

The diagonalization in `TauCeti.Analysis.PDE.Wave.Sobolev.EnergyGroup` evolves the two
profiles independently. Conjugation interchanges them and reverses the sign of the half-wave
time. Thus the free wave group commutes with conjugation, and the displacement for real
data is the real part of `exp(-itD) z`.

## References

* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical focusing non-linear wave equation*, Acta Math. 201 (2008), §2, for the
  free evolution of real wave data.
-/

public section

noncomputable section

open MeasureTheory WithLp Complex

namespace TauCeti.HomogeneousH1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Both half-wave profiles together determine arbitrary complex wave data. -/
theorem eq_of_halfWave_profiles_eq
    {x y : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))}
    (hp : x.fst + I • invSqrtNegLaplacian x.snd = y.fst + I • invSqrtNegLaplacian y.snd)
    (hm : x.fst - I • invSqrtNegLaplacian x.snd = y.fst - I • invSqrtNegLaplacian y.snd) :
    x = y := by
  have hf : x.fst = y.fst := by
    apply smul_right_injective _ (two_ne_zero' ℂ)
    simpa only [two_smul, add_add_sub_cancel] using congrArg₂ (· + ·) hp hm
  rw [hf, add_right_inj] at hp
  exact ofLp_injective 2 (Prod.ext hf
    (invSqrtNegLaplacian.injective (smul_right_injective _ I_ne_zero hp)))

/-- Conjugation commutes with the free wave group on the complex energy space. -/
theorem wavePropagator_conj (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    wavePropagator t (toLp 2 (complexificationConj _ x.fst, star x.snd)) =
      toLp 2 (complexificationConj _ (wavePropagator t x).fst, star (wavePropagator t x).snd) := by
  have he : Function.Even (sqrtNegLaplacianSymbol (E := E)) := by intro ξ; simp
  apply eq_of_halfWave_profiles_eq
  · have h := congrArg (complexificationConj _)
      (fst_sub_I_smul_invSqrtNegLaplacian_snd_wavePropagator t x)
    rw [fst_add_I_smul_invSqrtNegLaplacian_snd_wavePropagator]
    simpa only [halfWavePropagator_def, complexificationConj_phasePropagator he,
      map_add, map_neg, RingHom.id_apply, map_sub, map_smulₛₗ, conj_I, neg_smul, sub_neg_eq_add,
      complexificationConj_invSqrtNegLaplacian, toLp_fst, toLp_snd] using h.symm
  · have h := congrArg (complexificationConj _)
      (fst_add_I_smul_invSqrtNegLaplacian_snd_wavePropagator t x)
    rw [fst_sub_I_smul_invSqrtNegLaplacian_snd_wavePropagator]
    simpa only [halfWavePropagator_def, complexificationConj_phasePropagator he,
      map_add, map_neg, RingHom.id_apply, map_smulₛₗ, conj_I, neg_smul, sub_eq_add_neg, neg_neg,
      complexificationConj_invSqrtNegLaplacian, toLp_fst, toLp_snd] using h.symm

variable (E) in
/-- Recover the real displacement and velocity from one complex profile, isometrically.
The image consists precisely of the real pairs (`mem_range_realWaveData_iff`). -/
def realWaveData : HomogeneousH1 E →ₗᵢ[ℝ]
    WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E)) where
  toFun z := toLp 2 (complexificationOfRealₗᵢ _ z.ofLp.re,
    invSqrtNegLaplacian.symm (complexificationOfRealₗᵢ _ z.ofLp.im))
  map_add' z w := by
    apply ofLp_injective 2
    ext1 <;> simp [-complexificationOfRealₗᵢ_apply]
  map_smul' r z := by
    apply ofLp_injective 2
    ext1 <;> simp only [ofLp_smul, Complexification.real_smul_re, Complexification.real_smul_im,
      map_smul, RingHom.id_apply, Prod.smul_mk]
    exact invSqrtNegLaplacian.symm.toLinearEquiv.toLinearMap.map_smul_of_tower r _
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), prod_norm_sq_eq_of_L2,
      complexification_norm_sq_eq z]
    simp

/-- The displacement encoded by a profile is its real part. -/
@[simp]
theorem fst_realWaveData (z : HomogeneousH1 E) :
    (realWaveData E z).fst = complexificationOfRealₗᵢ _ z.ofLp.re := (rfl)

/-- The velocity encoded by a profile is `D` applied to its imaginary part. -/
@[simp]
theorem snd_realWaveData (z : HomogeneousH1 E) :
    (realWaveData E z).snd =
      invSqrtNegLaplacian.symm (complexificationOfRealₗᵢ _ z.ofLp.im) := (rfl)

/-- Encoding the recovered real pair returns the original profile. -/
theorem fst_realWaveData_add_I_smul_invSqrtNegLaplacian_snd (z : HomogeneousH1 E) :
    (realWaveData E z).fst + I • invSqrtNegLaplacian (realWaveData E z).snd = z := by
  rw [fst_realWaveData, snd_realWaveData, LinearIsometryEquiv.apply_symm_apply]
  apply ofLp_injective 2
  simp only [complexificationOfRealₗᵢ_apply, ofLp_add, ofLp_smul,
    Complexification.re_add_I_smul_im]

/-- A real pair is recovered exactly from the single profile `f + i D⁻¹g`. -/
theorem realWaveData_fst_add_I_smul_invSqrtNegLaplacian_snd
    {x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))}
    (hf : complexificationConj _ x.fst = x.fst) (hg : star x.snd = x.snd) :
    realWaveData E (x.fst + I • invSqrtNegLaplacian x.snd) = x := by
  have h := complexificationOfRealₗᵢ_complexificationReCLM_of_complexificationConj_eq hf
  have k := complexificationOfRealₗᵢ_complexificationReCLM_of_complexificationConj_eq
    ((complexificationConj_invSqrtNegLaplacian x.snd).trans (congrArg invSqrtNegLaplacian hg))
  apply ofLp_injective 2
  apply Prod.ext
  · rw [ofLp_fst, fst_realWaveData, ofLp_fst, ← h, ← k]
    simp
  · rw [ofLp_snd, snd_realWaveData, ofLp_snd, ← h, ← k]
    simp only [ofLp_add, ofLp_smul, complexificationOfRealₗᵢ_apply, Complexification.add_im,
      Complexification.ofReal_im, Complexification.smul_im, Complexification.ofReal_re,
      I_re, I_im, one_smul, zero_smul, add_zero, zero_add]
    rw [← complexificationOfRealₗᵢ_apply, k, LinearIsometryEquiv.symm_apply_apply]

/-- The range of `realWaveData` is exactly the real energy space. -/
theorem mem_range_realWaveData_iff
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    x ∈ Set.range (realWaveData E) ↔ complexificationConj _ x.fst = x.fst ∧ star x.snd = x.snd := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [fst_realWaveData, snd_realWaveData, ← invSqrtNegLaplacian_symm_complexificationConj]
    simp
  · rintro ⟨hf, hg⟩
    exact ⟨_, realWaveData_fst_add_I_smul_invSqrtNegLaplacian_snd hf hg⟩

/-- The real wave group in complex coordinates is the negative-time half-wave group.
In particular its displacement is the real part of the evolved profile. -/
theorem wavePropagator_realWaveData (t : ℝ) (z : HomogeneousH1 E) :
    wavePropagator t (realWaveData E z) = realWaveData E (halfWavePropagator (-t) z) := by
  have ⟨hf, hg⟩ := (mem_range_realWaveData_iff (realWaveData E z)).mp ⟨z, rfl⟩
  have h := wavePropagator_conj t (realWaveData E z)
  rw [hf, hg] at h
  have hr := realWaveData_fst_add_I_smul_invSqrtNegLaplacian_snd
    (x := wavePropagator t (realWaveData E z)) (congrArg WithLp.fst h.symm)
    (congrArg WithLp.snd h.symm)
  rw [fst_add_I_smul_invSqrtNegLaplacian_snd_wavePropagator,
    fst_realWaveData_add_I_smul_invSqrtNegLaplacian_snd] at hr
  exact hr.symm

/-- For real initial data `(f, g)`, the displacement at time `t` is the real part of
`exp(-itD) (f + i D⁻¹ g)`. -/
theorem fst_wavePropagator_of_real (t : ℝ)
    {x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))}
    (hf : complexificationConj _ x.fst = x.fst) (hg : star x.snd = x.snd) :
    (wavePropagator t x).fst = complexificationOfRealₗᵢ _
      (halfWavePropagator (-t) (x.fst + I • invSqrtNegLaplacian x.snd)).ofLp.re := by
  rw [← fst_realWaveData, ← wavePropagator_realWaveData,
    realWaveData_fst_add_I_smul_invSqrtNegLaplacian_snd hf hg]

end TauCeti.HomogeneousH1
