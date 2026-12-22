/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Gaussian
public import TauCeti.Analysis.Fourier.STFT.Moyal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Feichtinger's algebra

Feichtinger's algebra `S₀(E)` on a finite-dimensional real inner product space `E` consists of the
square-integrable signals whose short-time Fourier transform against the unit Gaussian window `γ`
is integrable on phase space, with the norm `‖f‖₀ = ∫ |V_γ f(z)| dz`.

The norm identifies `S₀(E)` isometrically with the range of `f ↦ V_γ f` in `L¹(E × E)`
(`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.toL1`). This range is closed in `L¹`: an
`L¹`-convergent sequence of coefficients comes from an `L²`-convergent sequence of signals, and the
coefficients of the `L²` limit agree with the `L¹` limit almost everywhere. Hence `S₀(E)` is a
complex Banach space. Moyal's identity gives `‖f‖₂ ≤ ‖f‖₀`, so the inclusion into `L²(E)` is a
contraction. The unit Gaussian itself lies in `S₀(E)` with norm `2^d`.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra`: the space `S₀(E)`, with its normed space and
  complete space instances.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.norm_eq_integral_norm_stft`: the norm is
  `∫ |V_γ f(z)| dz`.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.toL1`: the isometric coefficient map into
  `L¹(E × E)`, and `isClosed_range_toL1`, closedness of its range.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.toL2CLM`: the contractive injective inclusion
  into `L²(E)`.
* `TauCeti.TimeFrequencyAnalysis.norm_mul_norm_le_integral_norm_stft`: `‖g‖₂ ‖f‖₂ ≤ ‖V_g f‖₁`
  for an arbitrary window `g` whenever the coefficient is integrable.

## References

* Hans G. Feichtinger, *On a new Segal algebra*, Monatsh. Math. 92 (1981).
* Mads S. Jakobsen, *On a (no longer) new Segal algebra*, J. Fourier Anal. Appl. 24 (2018), §4.
* Luís Daniel Abreu, Karlheinz Gröchenig and José Luis Romero, *Harmonic analysis in phase space
  and finite Weyl–Heisenberg ensembles*, (5.1).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Module
open scoped InnerProductSpace

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "γ" => SchwartzMap.toLp (unitGaussian E) 2 (volume : Measure E)

/-- If the coefficient `V_g f` is integrable, its `L¹` norm dominates `‖g‖₂ ‖f‖₂`. This combines
Moyal's identity `‖V_g f‖₂ = ‖g‖₂ ‖f‖₂` with the pointwise bound `|V_g f| ≤ ‖g‖₂ ‖f‖₂`. -/
theorem norm_mul_norm_le_integral_norm_stft {g f : H} (hgf : Integrable (stft g f)) :
    ‖g‖ * ‖f‖ ≤ ∫ z, ‖stft g f z‖ := by
  have hN : 0 ≤ ‖g‖ * ‖f‖ := by positivity
  have hsq : (‖g‖ * ‖f‖) ^ 2 ≤ (‖g‖ * ‖f‖) * ∫ z, ‖stft g f z‖ := by
    rw [← integral_norm_stft_sq, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (hgf.norm.const_mul _)
      (.of_forall fun z ↦ ?_)
    dsimp only
    rw [sq]
    exact mul_le_mul_of_nonneg_right (norm_stft_le g f z) (norm_nonneg _)
  rcases hN.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  · exact le_of_mul_le_mul_left (by rwa [sq] at hsq) hpos

variable (E) in
/-- The signals whose short-time Fourier transform against the unit Gaussian window is integrable
on phase space, as a subspace of `L²(E)`. Its inherited `L²` norm is weaker than the norm of
`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra`. -/
def feichtingerSubmodule : Submodule ℂ H where
  carrier := {f | Integrable (stft γ f)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, show stft γ 0 = 0 from funext (stft_zero_right γ)]
    exact integrable_zero _ _ _
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, show stft γ (f + g) = stft γ f + stft γ g from
      funext (stft_add_right γ f g)]
    exact hf.add hg
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq, show stft γ (c • f) = c • stft γ f from
      funext (stft_smul_right c γ f)]
    exact hf.smul c

/-- Membership in `feichtingerSubmodule` is integrability of the Gaussian coefficient. -/
@[simp]
theorem mem_feichtingerSubmodule_iff (f : H) :
    f ∈ feichtingerSubmodule E ↔ Integrable (stft γ f) := (Iff.rfl)

variable (E) in
/-- **Feichtinger's algebra** `S₀(E)`: the square-integrable signals `f` whose short-time Fourier
transform `V_γ f` against the unit Gaussian window `γ` is integrable on phase space. It carries the
norm `‖f‖₀ = ∫ |V_γ f(z)| dz`
(`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.norm_eq_integral_norm_stft`), for which it is a
complex Banach space. -/
@[ext]
structure FeichtingerAlgebra where
  /-- The underlying square-integrable signal. -/
  toL2 : Lp ℂ 2 (volume : Measure E)
  /-- The Gaussian coefficient of the signal is integrable on phase space. -/
  toL2_mem : toL2 ∈ feichtingerSubmodule E

namespace FeichtingerAlgebra

/-- The Gaussian coefficient of an element of Feichtinger's algebra is integrable. -/
theorem integrable_stft (f : FeichtingerAlgebra E) : Integrable (stft γ f.toL2) :=
  f.toL2_mem

/-- An element of Feichtinger's algebra is determined by its underlying signal. -/
theorem toL2_injective : Function.Injective (toL2 : FeichtingerAlgebra E → H) :=
  fun _ _ ↦ FeichtingerAlgebra.ext

/-- The signals underlying Feichtinger's algebra are exactly those of `feichtingerSubmodule`. -/
theorem range_toL2 :
    Set.range (toL2 : FeichtingerAlgebra E → H) = feichtingerSubmodule E :=
  Set.ext fun f ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.toL2_mem, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

instance : Zero (FeichtingerAlgebra E) := ⟨⟨0, zero_mem _⟩⟩

instance : Add (FeichtingerAlgebra E) :=
  ⟨fun f g ↦ ⟨f.toL2 + g.toL2, add_mem f.toL2_mem g.toL2_mem⟩⟩

instance : Neg (FeichtingerAlgebra E) := ⟨fun f ↦ ⟨-f.toL2, neg_mem f.toL2_mem⟩⟩

instance : Sub (FeichtingerAlgebra E) :=
  ⟨fun f g ↦ ⟨f.toL2 - g.toL2, sub_mem f.toL2_mem g.toL2_mem⟩⟩

instance : SMul ℂ (FeichtingerAlgebra E) :=
  ⟨fun c f ↦ ⟨c • f.toL2, Submodule.smul_mem _ c f.toL2_mem⟩⟩

instance : SMul ℕ (FeichtingerAlgebra E) := ⟨fun n f ↦ ⟨n • f.toL2, nsmul_mem f.toL2_mem n⟩⟩

instance : SMul ℤ (FeichtingerAlgebra E) := ⟨fun n f ↦ ⟨n • f.toL2, zsmul_mem f.toL2_mem n⟩⟩

@[simp] theorem toL2_zero : (0 : FeichtingerAlgebra E).toL2 = 0 := (rfl)

@[simp] theorem toL2_add (f g : FeichtingerAlgebra E) : (f + g).toL2 = f.toL2 + g.toL2 := (rfl)

@[simp] theorem toL2_neg (f : FeichtingerAlgebra E) : (-f).toL2 = -f.toL2 := (rfl)

@[simp] theorem toL2_sub (f g : FeichtingerAlgebra E) : (f - g).toL2 = f.toL2 - g.toL2 := (rfl)

@[simp] theorem toL2_smul (c : ℂ) (f : FeichtingerAlgebra E) : (c • f).toL2 = c • f.toL2 := (rfl)

@[simp] theorem toL2_nsmul (n : ℕ) (f : FeichtingerAlgebra E) : (n • f).toL2 = n • f.toL2 := (rfl)

@[simp] theorem toL2_zsmul (n : ℤ) (f : FeichtingerAlgebra E) : (n • f).toL2 = n • f.toL2 := (rfl)

instance : AddCommGroup (FeichtingerAlgebra E) :=
  toL2_injective.addCommGroup _ toL2_zero toL2_add toL2_neg toL2_sub
    (fun f n ↦ toL2_nsmul n f) (fun f n ↦ toL2_zsmul n f)

instance : Module ℂ (FeichtingerAlgebra E) :=
  toL2_injective.module ℂ
    ({ toFun := toL2, map_zero' := toL2_zero, map_add' := toL2_add } :
      FeichtingerAlgebra E →+ H) toL2_smul

/-- The Gaussian coefficient map into `L¹` of phase space. It is an isometry for the norm of
Feichtinger's algebra (`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.norm_toL1`). -/
def toL1 : FeichtingerAlgebra E →ₗ[ℂ] Lp ℂ 1 (volume : Measure (E × E)) where
  toFun f := f.integrable_stft.toL1 _
  map_add' f g := by
    rw [← Integrable.toL1_add]
    exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (.of_forall fun z ↦ stft_add_right _ _ _ _)
  map_smul' c f := by
    rw [RingHom.id_apply, ← Integrable.toL1_smul']
    exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (.of_forall fun z ↦ stft_smul_right _ _ _ _)

/-- The image under `toL1` is represented by the Gaussian coefficient. -/
theorem coeFn_toL1 (f : FeichtingerAlgebra E) : ⇑(toL1 f) =ᵐ[volume] stft γ f.toL2 :=
  f.integrable_stft.coeFn_toL1

private theorem norm_toL1_eq_integral_norm_stft (f : FeichtingerAlgebra E) :
    ‖toL1 f‖ = ∫ z, ‖stft γ f.toL2 z‖ :=
  L1.norm_of_fun_eq_integral_norm f.integrable_stft

private theorem norm_toL2_le_norm_toL1 (f : FeichtingerAlgebra E) : ‖f.toL2‖ ≤ ‖toL1 f‖ := by
  simpa [norm_toL1_eq_integral_norm_stft] using
    norm_mul_norm_le_integral_norm_stft f.integrable_stft

/-- The coefficient map into `L¹` is injective, since `‖f‖₂ ≤ ‖V_γ f‖₁`. -/
theorem toL1_injective : Function.Injective (toL1 (E := E)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ toL2_injective ?_
  have h := norm_toL2_le_norm_toL1 f
  rw [hf, norm_zero] at h
  exact norm_le_zero_iff.1 h

instance : NormedAddCommGroup (FeichtingerAlgebra E) :=
  NormedAddCommGroup.induced _ _ (toL1 (E := E)) toL1_injective

instance : NormedSpace ℂ (FeichtingerAlgebra E) :=
  NormedSpace.induced ℂ _ _ (toL1 (E := E))

/-- The coefficient map into `L¹` preserves norms. -/
@[simp] theorem norm_toL1 (f : FeichtingerAlgebra E) : ‖toL1 f‖ = ‖f‖ := (rfl)

/-- The coefficient map identifies Feichtinger's algebra isometrically with its range in `L¹`. -/
theorem isometry_toL1 : Isometry (toL1 (E := E)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_toL1

/-- The norm of Feichtinger's algebra is the `L¹` norm of the Gaussian coefficient. -/
theorem norm_eq_integral_norm_stft (f : FeichtingerAlgebra E) :
    ‖f‖ = ∫ z, ‖stft γ f.toL2 z‖ :=
  norm_toL1_eq_integral_norm_stft f

/-- The `L²` norm is at most the norm of Feichtinger's algebra. -/
theorem norm_toL2_le (f : FeichtingerAlgebra E) : ‖f.toL2‖ ≤ ‖f‖ :=
  norm_toL2_le_norm_toL1 f

/-- The inclusion of Feichtinger's algebra into `L²(E)`, a contraction. -/
def toL2CLM : FeichtingerAlgebra E →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := toL2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun f ↦ by simpa using norm_toL2_le f

@[simp] theorem toL2CLM_apply (f : FeichtingerAlgebra E) : toL2CLM f = f.toL2 := (rfl)

/-- The inclusion into `L²(E)` is injective. -/
theorem toL2CLM_injective : Function.Injective (toL2CLM : FeichtingerAlgebra E →L[ℂ] H) :=
  toL2_injective

/-- The inclusion into `L²(E)` has operator norm at most one. -/
theorem norm_toL2CLM_le : ‖(toL2CLM : FeichtingerAlgebra E →L[ℂ] H)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The range of the coefficient map consists of the `L¹` classes represented by the Gaussian
coefficient of some square-integrable signal. -/
theorem range_toL1 :
    Set.range (toL1 (E := E)) =
      {F : Lp ℂ 1 (volume : Measure (E × E)) | ∃ f : H, ⇑F =ᵐ[volume] stft γ f} := by
  refine Set.ext fun F ↦ ⟨fun ⟨a, ha⟩ ↦ ⟨a.toL2, ha ▸ coeFn_toL1 a⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  refine ⟨⟨f, (L1.integrable_coeFn F).congr hf⟩, Lp.ext ?_⟩
  exact (coeFn_toL1 _).trans hf.symm

/-- **The Gaussian coefficient range is closed in `L¹`.** -/
theorem isClosed_range_toL1 : IsClosed (Set.range (toL1 (E := E))) := by
  refine isClosed_of_closure_subset fun F hF ↦ ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hF
  choose a ha using hu
  -- The signals form a Cauchy sequence in `S₀`, hence in `L²`, with some limit `f`.
  have hcauchy : CauchySeq a := by
    have hu' : CauchySeq (toL1 ∘ a) := by
      simpa only [Function.comp_def, ha] using hlim.cauchySeq
    exact isometry_toL1.isUniformInducing.cauchy_map_iff.1 (by rw [Filter.map_map]; exact hu')
  obtain ⟨f, hf⟩ :=
    cauchySeq_tendsto_of_complete (toL2CLM.uniformContinuous.comp_cauchySeq hcauchy)
  -- A subsequence of the coefficients converges to `F` almost everywhere, while all of them
  -- converge pointwise to the coefficient of `f`.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hrep : ∀ᵐ z ∂volume, ∀ n, u n z = stft γ (a n).toL2 z :=
    ae_all_iff.2 fun n ↦ ha n ▸ coeFn_toL1 (a n)
  have hF : ⇑F =ᵐ[volume] stft γ f := by
    filter_upwards [hae, hrep] with z hz hz'
    refine tendsto_nhds_unique hz ?_
    have hcont : Continuous fun h : H ↦ stft γ h z := by
      simp_rw [stft_apply]
      exact continuous_const.inner continuous_id
    simp_rw [hz']
    exact ((hcont.tendsto f).comp hf).comp hns.tendsto_atTop
  rw [range_toL1]
  exact ⟨f, hF⟩

instance : CompleteSpace (FeichtingerAlgebra E) :=
  (completeSpace_iff_isComplete_range isometry_toL1.isUniformInducing).2
    isClosed_range_toL1.isComplete

variable (E) in
/-- The unit Gaussian window as an element of Feichtinger's algebra. -/
def unitGaussian : FeichtingerAlgebra E :=
  ⟨γ, (mem_feichtingerSubmodule_iff _).2 integrable_stft_unitGaussian⟩

@[simp] theorem toL2_unitGaussian :
    (unitGaussian E).toL2 = SchwartzMap.toLp (TimeFrequencyAnalysis.unitGaussian E) 2 :=
  (rfl)

/-- The unit Gaussian window has norm `2^d` in Feichtinger's algebra. -/
theorem norm_unitGaussian : ‖unitGaussian E‖ = 2 ^ finrank ℝ E := by
  rw [norm_eq_integral_norm_stft, toL2_unitGaussian, integral_norm_stft_unitGaussian]

instance : Nontrivial (FeichtingerAlgebra E) :=
  ⟨⟨unitGaussian E, 0, fun h ↦ by simpa [norm_unitGaussian] using congrArg norm h⟩⟩

end FeichtingerAlgebra

end TauCeti.TimeFrequencyAnalysis
