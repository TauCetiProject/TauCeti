/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.ChangeOfWindow
public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Invariance
import TauCeti.MeasureTheory.Function.L1Space.RepresentableOperator
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Synthesis, reconstruction and minimality of Feichtinger's algebra

For a window `g ∈ S₀(E)` the shifts `z ↦ π(z) g` form a continuous bounded orbit in
`S₀(E)`, so every integrable function `F` on phase space can be synthesized as the Bochner
integral

  `S_g F = ∫ F(z) π(z) g dz`

in the norm of `S₀(E)`, with `‖S_g F‖₀ ≤ ‖g‖₀ ‖F‖₁`. Testing against signals in `L²(E)` shows
that `S_g` is the weak synthesis operator: on `L¹ ∩ L²` it agrees with the Hilbert adjoint
`A_g*` of the analysis operator. Analysis with a window in `S₀(E)` maps `S₀(E)` boundedly into
`L¹`, and the mixed reconstruction formula `A_h* A_g = ⟪g, h⟫` becomes the reconstruction formula
in `S₀(E)`

  `f = ‖g‖₂⁻² ∫ V_g f(z) π(z) g dz`,    `f ∈ S₀(E)`, `g ≠ 0`,

with the integral converging in `S₀(E)`. Hence the linear span of the shifts of any nonzero
`g ∈ S₀(E)` is dense in `S₀(E)`.

The same integral gives the minimality of `S₀(E)`: if a Banach space `B` maps continuously
into `L²(E)` and the shifts of some nonzero `g ∈ S₀(E)` lift to an essentially bounded strongly
measurable orbit in `B` (for instance a continuous bounded one), then integrating that orbit
against `V_g f` lifts the inclusion of `S₀(E)` in `L²(E)` to a continuous injective linear map
into `B`.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.synthesis`: synthesis `L¹(E × E) → S₀(E)`,
  with `norm_synthesis_le` and `toL2_synthesis_eq_adjoint_analysis`.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.analysisL1`: analysis `S₀(E) → L¹(E × E)`
  with a window in `S₀(E)`.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.synthesis_analysisL1` and
  `inv_sq_norm_toL2_smul_synthesis_analysisL1`: reconstruction in `S₀(E)`.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.dense_span_range_shift`: density of the span
  of the shifts of a nonzero window.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.exists_injective_comp_eq_toL2CLM`: the
  minimality of `S₀(E)`.

## References

* Hans G. Feichtinger, *On a new Segal algebra*, Monatsh. Math. 92 (1981).
* Markus Faulhuber, *Time-Frequency Analysis*, lecture notes, Theorem 8.22, p. 115.
* Mads S. Jakobsen, *On a (no longer) new Segal algebra*, J. Fourier Anal. Appl. 24 (2018),
  §§4–5.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))
local notation "M" => Lp ℂ 1 (volume : Measure (E × E))

namespace FeichtingerAlgebra

/-! ### Synthesis -/

/-- The orbit of a window under the shifts is essentially bounded in Feichtinger's algebra. -/
theorem memLp_top_shift (g : FeichtingerAlgebra E) : MemLp (fun z ↦ shift z g) ∞ :=
  memLp_top_of_bound (continuous_shift g).aestronglyMeasurable ‖g‖
    (.of_forall fun z ↦ ((shift z).norm_map g).le)

/-- An integrable function on phase space times the shifted window is integrable in
Feichtinger's algebra. -/
theorem integrable_smul_shift {a : E × E → ℂ} (ha : Integrable a) (g : FeichtingerAlgebra E) :
    Integrable (fun z ↦ a z • shift z g) :=
  ha.smul_of_top_left (memLp_top_shift g)

/-- **Synthesis** with a window `g ∈ S₀(E)`: the bounded linear map `L¹(E × E) → S₀(E)` sending
`F` to the Bochner integral `∫ F(z) π(z) g dz` in Feichtinger's algebra. -/
def synthesis (g : FeichtingerAlgebra E) : M →L[ℂ] FeichtingerAlgebra E :=
  representableOperatorMap ℂ ((memLp_top_shift g).toLp _)

/-- Synthesis may be computed with any representative of the coefficient function. -/
theorem synthesis_eq_integral (g : FeichtingerAlgebra E) (F : M) {a : E × E → ℂ}
    (ha : ⇑F =ᵐ[volume] a) : synthesis g F = ∫ z, a z • shift z g := by
  rw [synthesis, representableOperatorMap_apply]
  apply integral_congr_ae
  filter_upwards [ha, (memLp_top_shift g).coeFn_toLp] with z hz hr
  rw [hz, hr]

/-- Synthesis integrates the coefficient function against the shifted window. -/
theorem synthesis_apply (g : FeichtingerAlgebra E) (F : M) :
    synthesis g F = ∫ z, F z • shift z g :=
  synthesis_eq_integral g F (.refl _ _)

/-- Synthesis is bounded by the `L¹` norm of the coefficients times the norm of the window. -/
theorem norm_synthesis_apply_le (g : FeichtingerAlgebra E) (F : M) :
    ‖synthesis g F‖ ≤ ‖g‖ * ‖F‖ := by
  rw [synthesis_apply, L1.norm_eq_integral_norm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn F).norm.const_mul _) (.of_forall ?_)
  intro z
  rw [norm_smul, (shift z).norm_map, mul_comm]

/-- The operator norm of synthesis is at most the norm of the window. -/
theorem norm_synthesis_le (g : FeichtingerAlgebra E) : ‖synthesis g‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) (norm_synthesis_apply_le g)

/-- Synthesis has exactly the norm of its window, since its representing density
has that norm everywhere. -/
@[simp] theorem norm_synthesis (g : FeichtingerAlgebra E) : ‖synthesis g‖ = ‖g‖ := by
  rw [synthesis, norm_representableOperatorMap_of_mem_linftySigma
    (by rw [linftySigma_eq_top]; exact Submodule.mem_top), Lp.norm_toLp,
    ← eLpNorm_norm _ (memLp_top_shift g).aestronglyMeasurable]
  simp_rw [LinearIsometry.norm_map]
  rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ (NeZero.ne _)]
  simp

@[simp] theorem synthesis_zero : synthesis (0 : FeichtingerAlgebra E) = 0 :=
  norm_eq_zero.mp (by simp)

theorem synthesis_add (g h : FeichtingerAlgebra E) :
    synthesis (g + h) = synthesis g + synthesis h := by
  ext1 a
  simp only [FunLike.coe_add, Pi.add_apply, synthesis_apply, map_add, smul_add,
    integral_add (integrable_smul_shift (L1.integrable_coeFn a) g)
      (integrable_smul_shift (L1.integrable_coeFn a) h)]

@[simp] theorem synthesis_smul (c : ℂ) (g : FeichtingerAlgebra E) :
    synthesis (c • g) = c • synthesis g := by
  ext1 a
  simp only [FunLike.coe_smul, Pi.smul_apply, synthesis_apply, map_smul,
    smul_comm _ c, integral_smul]

/-- The underlying signal of a synthesized element is the same integral computed in `L²(E)`. -/
theorem toL2_synthesis (g : FeichtingerAlgebra E) (F : M) :
    (synthesis g F).toL2 = ∫ z, F z • TimeFrequencyAnalysis.shift z g.toL2 := by
  rw [synthesis_apply, ← toL2CLM_apply,
    ← toL2CLM.integral_comp_comm (integrable_smul_shift (L1.integrable_coeFn F) g)]
  simp only [map_smul, toL2CLM_apply, toL2_shift]

/-- **Weak synthesis.** Testing a synthesized element against a signal `k ∈ L²(E)` integrates the
coefficients against the conjugate of `V_g k`. -/
theorem inner_toL2_synthesis (g : FeichtingerAlgebra E) (F : M) (k : H) :
    ⟪k, (synthesis g F).toL2⟫_ℂ = ∫ z, ⟪stft g.toL2 k z, F z⟫_ℂ := by
  have hint := toL2CLM.integrable_comp (integrable_smul_shift (L1.integrable_coeFn F) g)
  simp only [map_smul, toL2CLM_apply, toL2_shift] at hint
  rw [toL2_synthesis, ← integral_inner hint]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [inner_smul_right, stft_apply, inner_conj_symm, RCLike.inner_apply]

/-- On `L¹ ∩ L²` synthesis in Feichtinger's algebra is the Hilbert adjoint of analysis. -/
theorem toL2_synthesis_eq_adjoint_analysis (g : FeichtingerAlgebra E) {F : M} {G : K}
    (hFG : ⇑F =ᵐ[volume] ⇑G) : (synthesis g F).toL2 = (analysis g.toL2).adjoint G := by
  refine ext_inner_left ℂ fun k ↦ ?_
  rw [inner_toL2_synthesis, inner_adjoint_analysis]
  refine integral_congr_ae ?_
  filter_upwards [hFG] with z hz
  rw [hz]

/-! ### Analysis into `L¹` -/

/-- **Analysis** with a window `g ∈ S₀(E)`, as a bounded linear map `S₀(E) → L¹(E × E)`
sending `f` to its coefficient `V_g f`. -/
def analysisL1 (g : FeichtingerAlgebra E) : FeichtingerAlgebra E →L[ℂ] M :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (integrable_stft_toL2 g f).toL1 _
      map_add' := fun f k ↦ by
        rw [← Integrable.toL1_add]
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (.of_forall fun z ↦ stft_add_right _ _ _ _)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← Integrable.toL1_smul']
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2
          (.of_forall fun z ↦ stft_smul_right _ _ _ _) }
    ‖g‖ fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk,
        L1.norm_of_fun_eq_integral_norm (integrable_stft_toL2 g f)] using
        integral_norm_stft_toL2_le g f

/-- Analysis sends `f` to the `L¹` class of its coefficient `V_g f`. -/
theorem analysisL1_apply (g f : FeichtingerAlgebra E) :
    analysisL1 g f = (integrable_stft_toL2 g f).toL1 _ :=
  (rfl)

/-- The image under analysis is represented by the continuous coefficient. -/
theorem coeFn_analysisL1 (g f : FeichtingerAlgebra E) :
    ⇑(analysisL1 g f) =ᵐ[volume] stft g.toL2 f.toL2 := by
  rw [analysisL1_apply]
  exact (integrable_stft_toL2 g f).coeFn_toL1

/-- The `L¹` norm of the analysis of `f` is `∫ |V_g f(z)| dz`. -/
theorem norm_analysisL1 (g f : FeichtingerAlgebra E) :
    ‖analysisL1 g f‖ = ∫ z, ‖stft g.toL2 f.toL2 z‖ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((coeFn_analysisL1 g f).fun_comp norm)

/-- The operator norm of analysis is at most the norm of the window. -/
theorem norm_analysisL1_le (g : FeichtingerAlgebra E) : ‖analysisL1 g‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun f ↦
    (norm_analysisL1 g f).trans_le (integral_norm_stft_toL2_le g f)

@[simp] theorem analysisL1_zero : analysisL1 (0 : FeichtingerAlgebra E) = 0 := by
  apply norm_le_zero_iff.mp
  simpa using norm_analysisL1_le (0 : FeichtingerAlgebra E)

theorem analysisL1_add (g h : FeichtingerAlgebra E) :
    analysisL1 (g + h) = analysisL1 g + analysisL1 h := by
  ext1 f
  rw [FunLike.coe_add, Pi.add_apply]
  apply Lp.ext
  filter_upwards [coeFn_analysisL1 (g + h) f, Lp.coeFn_add (analysisL1 g f) (analysisL1 h f),
    coeFn_analysisL1 g f, coeFn_analysisL1 h f] with z h₁ h₂ h₃ h₄
  simp only [h₁, h₂, Pi.add_apply, h₃, h₄, toL2_add, stft_add_left]

/-- Analysis is conjugate-linear in its window. -/
@[simp] theorem analysisL1_smul (c : ℂ) (g : FeichtingerAlgebra E) :
    analysisL1 (c • g) = conj c • analysisL1 g := by
  ext1 f
  rw [FunLike.coe_smul, Pi.smul_apply]
  apply Lp.ext
  filter_upwards [coeFn_analysisL1 (c • g) f, Lp.coeFn_smul (conj c) (analysisL1 g f),
    coeFn_analysisL1 g f] with z h₁ h₂ h₃
  simp only [h₁, h₂, Pi.smul_apply, h₃, toL2_smul, stft_smul_left, smul_eq_mul]

/-- Analysis with the unit Gaussian window is the isometric coefficient map defining the norm
of Feichtinger's algebra. -/
@[simp]
theorem analysisL1_unitGaussian_apply (f : FeichtingerAlgebra E) :
    analysisL1 (unitGaussian E) f = toL1 f :=
  Lp.ext <| (coeFn_analysisL1 _ f).trans <| by
    rw [toL2_unitGaussian]
    exact (coeFn_toL1 f).symm

/-! ### Reconstruction and density -/

/-- **Mixed-window reconstruction in Feichtinger's algebra.** Synthesizing the coefficients
`V_g f` with the window `h` multiplies `f` by the window pairing `⟪g, h⟫`. -/
@[simp]
theorem synthesis_analysisL1 (g h f : FeichtingerAlgebra E) :
    synthesis h (analysisL1 g f) = ⟪g.toL2, h.toL2⟫_ℂ • f := by
  apply toL2_injective
  rw [toL2_smul, toL2_synthesis_eq_adjoint_analysis h
    ((coeFn_analysisL1 g f).trans (coeFn_analysis g.toL2 f.toL2).symm), adjoint_analysis_analysis]

/-- **Reconstruction from the Gaussian coefficients.** Synthesizing the norm-defining
coefficients `V_γ f` with the window `h` multiplies `f` by the window pairing `⟪γ, h⟫`. -/
@[simp]
theorem synthesis_toL1 (h f : FeichtingerAlgebra E) :
    synthesis h (toL1 f) =
      ⟪SchwartzMap.toLp (TimeFrequencyAnalysis.unitGaussian E) 2, h.toL2⟫_ℂ • f := by
  rw [← analysisL1_unitGaussian_apply, synthesis_analysisL1, toL2_unitGaussian]

/-- **Reconstruction in Feichtinger's algebra.** For a nonzero window `g ∈ S₀(E)` every
`f ∈ S₀(E)` is `‖g‖₂⁻² ∫ V_g f(z) π(z) g dz`, the integral converging in `S₀(E)`. -/
theorem inv_sq_norm_toL2_smul_synthesis_analysisL1 {g : FeichtingerAlgebra E} (hg : g ≠ 0)
    (f : FeichtingerAlgebra E) :
    ((‖g.toL2‖ : ℂ) ^ 2)⁻¹ • synthesis g (analysisL1 g f) = f := by
  have hg' : (‖g.toL2‖ : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
    exact fun h ↦ hg (toL2_injective (h.trans toL2_zero.symm))
  simp [synthesis_analysisL1, inner_self_eq_norm_sq_to_K, smul_smul, hg']

/-- Every synthesized element lies in the closed linear span of the shifts of the window. -/
theorem synthesis_mem_topologicalClosure_span (g : FeichtingerAlgebra E) (F : M) :
    synthesis g F ∈
      (Submodule.span ℂ (Set.range fun z ↦ shift z g)).topologicalClosure := by
  rw [synthesis_apply]
  exact integral_smul_mem_topologicalClosure_span (F ·) (fun z ↦ shift z g) id

/-- **Density of shifts.** The linear span of the time-frequency shifts of a nonzero window
`g ∈ S₀(E)` is dense in Feichtinger's algebra. -/
theorem dense_span_range_shift {g : FeichtingerAlgebra E} (hg : g ≠ 0) :
    Dense (Submodule.span ℂ (Set.range fun z ↦ shift z g) : Set (FeichtingerAlgebra E)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro f _
  rw [← inv_sq_norm_toL2_smul_synthesis_analysisL1 hg f]
  exact Submodule.smul_mem _ _ (synthesis_mem_topologicalClosure_span g _)

/-! ### Minimality -/

/-- **Minimality of Feichtinger's algebra.** Let `B` be a complex Banach space with a continuous
linear map `ι : B → L²(E)`. If the shifts of some nonzero `g ∈ S₀(E)` lift through `ι` to an
essentially bounded strongly measurable orbit `u` in `B` (for instance a continuous bounded one),
`π(z) g = ι (u z)` for almost every `z`, then the inclusion of `S₀(E)` into `L²(E)` lifts through
`ι` to a continuous injective linear map `S₀(E) → B`, namely `f ↦ ‖g‖₂⁻² ∫ V_g f(z) u(z) dz`. -/
theorem exists_injective_comp_eq_toL2CLM {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] (ι : B →L[ℂ] H) {g : FeichtingerAlgebra E} (hg : g ≠ 0) {u : E × E → B}
    (hu : MemLp u ∞) (hιu : ∀ᵐ z, ι (u z) = TimeFrequencyAnalysis.shift z g.toL2) :
    ∃ j : FeichtingerAlgebra E →L[ℂ] B, Function.Injective j ∧ ι ∘L j = toL2CLM := by
  let j : FeichtingerAlgebra E →L[ℂ] B :=
    ((‖g.toL2‖ : ℂ) ^ 2)⁻¹ • (representableOperatorMap ℂ (hu.toLp _) ∘L analysisL1 g)
  have hj : ι ∘L j = toL2CLM := by
    ext1 f
    -- `ι` carries the integral of the lifted orbit to synthesis in `S₀(E)`.
    have hι : ι (representableOperatorMap ℂ (hu.toLp _) (analysisL1 g f)) =
        (synthesis g (analysisL1 g f)).toL2 := by
      have hint : Integrable fun z ↦ analysisL1 g f z • hu.toLp u z :=
        (L1.integrable_coeFn _).smul_of_top_left (Lp.memLp _)
      rw [representableOperatorMap_apply, ← ι.integral_comp_comm hint, toL2_synthesis]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp, hιu] with z hz hιz
      rw [map_smul, hz, hιz]
    simp [-synthesis_analysisL1, j, hι, ← toL2_smul, inv_sq_norm_toL2_smul_synthesis_analysisL1 hg]
  refine ⟨j, fun f₁ f₂ h ↦ toL2CLM_injective ?_, hj⟩
  rw [← hj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]

end FeichtingerAlgebra

end TauCeti.TimeFrequencyAnalysis
