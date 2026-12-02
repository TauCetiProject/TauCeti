/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Duhamel
public import TauCeti.Analysis.PDE.Schrodinger.Strichartz
import TauCeti.Analysis.PDE.Schrodinger.Endpoint
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Bounded

/-!
# Strichartz estimates for the Schrödinger equation in mixed norms

On a finite-dimensional real inner product space `E` of dimension `n ≥ 1`, let `S(t) = exp(itΔ)` be
the Schrödinger propagator. A pair `(q, r)` is admissible when `2 ≤ q ≤ ∞` and
`2 / q + n / r = n / 2`, with `n ≥ 3` when `q = 2`; then `2 ≤ r ≤ ∞`. For `2 < q < ∞` it is a
non-endpoint pair, and `r = ∞` occurs only on the line, at `(4, ∞)`; for `q = 2` it is the
endpoint pair `(2, 2n / (n - 2))` of Keel and Tao; for `q = ∞` it is the energy pair `(∞, 2)`.
The Schrödinger propagator is unitary and satisfies the dispersive estimate
`‖S(t) g‖_∞ ≤ (4π|t|)^{-n/2} ‖g‖₁` (`TauCeti.eLpNorm_schrodingerPropagator_adjoint_le_top`), so
the abstract Strichartz theorems of `TauCeti.Analysis.PDE.Strichartz.Admissible`, with decay rate
`σ = n / 2`, bound the pairings of `S(t) f` and of the retarded Duhamel integral with `L²`-valued
test functions at every admissible pair. Duality for mixed norms
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le`) turns
these weak estimates into bounds in the mixed norm
`‖u‖_{L^q_t L^r_x} = ‖t ↦ ‖u(t)‖_{L^r}‖_{L^q}`. Write `p₁` and `r₁'` for the Hölder conjugates
of `q₁` and `r₁`, so that `L^{p₁}_t L^{r₁'}_x` is the dual Strichartz space of `(q₁, r₁)`.

* the homogeneous estimate `‖S(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂`
  (`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_le`), with its case
  `‖S(t) f‖_{L⁴_t L^∞_x} ≤ C ‖f‖₂` on the line
  (`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_le_of_finrank_eq_one`);
* the retarded estimate, for two admissible pairs `(q, r)` and `(q₁, r₁)`,
  `‖∫_{s < t} S(t - s) F(s) ds‖_{L^q_t L^r_x} ≤ C ‖F‖_{L^{p₁}_t L^{r₁'}_x}` for forcing terms
  `F : ℝ → L²(E)` integrable in time
  (`TauCeti.exists_eLpNorm_eLpNorm_setIntegral_Iio_schrodingerPropagator_sub_le`);
* the Strichartz estimate for the mild solution `u = TauCeti.schrodingerDuhamel f F` of the
  inhomogeneous equation `i ∂ₜu + Δu = F`, `u(0) = f`, for two admissible pairs, on every interval
  of times `I ⊆ [0, ∞)` containing `0`, such as `[0, T]` and the half-line `[0, ∞)`:
  `‖u‖_{L^q(I; L^r)} ≤ C (‖f‖₂ + ‖F‖_{L^{p₁}(I; L^{r₁'})})` with `C` independent of `I`
  (`TauCeti.exists_eLpNorm_eLpNorm_schrodingerDuhamel_le`).

The pairs may coincide, either or both may be the endpoint pair or the energy pair, and on the
line either may be `(4, ∞)`. With the energy pair on both sides the estimate is the energy
estimate `TauCeti.norm_schrodingerDuhamel_le`. The forcing term is assumed integrable on `I` with
values in `L²`, so that Duhamel's formula is a Bochner integral.

The dimension `n = 0` is excluded: there `2 / q + n / r = n / 2` forces only `q = ∞` and leaves
every `r` admissible.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.3.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980,
  Theorem 1.2 and Corollary 1.3.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q q₁ p₁ r r₁ r₁' : ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The endpoint condition `n ≥ 3` in terms of the decay rate `n / 2`. -/
private theorem one_lt_half_finrank_of_eq_two (hn : q = 2 → 2 < Module.finrank ℝ E) :
    q = 2 → 1 < (Module.finrank ℝ E : ℝ) / 2 :=
  fun h ↦ by
    have : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn h
    linarith

/-- The Schrödinger propagator satisfies the hypotheses of the abstract Strichartz theorems of
`TauCeti.Analysis.PDE.Strichartz.Admissible` with decay rate `n / 2`: it is a contraction, it
satisfies the dispersive estimate, and it depends measurably on time. -/
private theorem schrodingerPropagator_dispersive :
    (∀ t, ‖schrodingerPropagator (E := E) ℂ t‖ₑ ≤ (1 : ℝ≥0)) ∧
    (∀ s t, s ≠ t → ∀ g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (schrodingerPropagator ℂ s (((schrodingerPropagator ℂ t)†) g)) ∞ volume ≤
        ((4 * Real.pi) ^ (-((Module.finrank ℝ E : ℝ) / 2))).toNNReal *
          ‖s - t‖ₑ ^ (-((Module.finrank ℝ E : ℝ) / 2)) * eLpNorm g 1 volume) ∧
    (∀ G : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable G →
      AEStronglyMeasurable fun t ↦ ((schrodingerPropagator ℂ t)†) (G t)) := by
  refine ⟨fun t ↦ ?_, fun s t hst g ↦ eLpNorm_schrodingerPropagator_adjoint_le_top hst g,
    fun G hG ↦ ?_⟩
  · rw [ENNReal.coe_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (norm_phasePropagator_le _ _)
  · simp_rw [adjoint_schrodingerPropagator]
    exact aestronglyMeasurable_phasePropagator_apply laplacianSymbol
      continuous_neg.aestronglyMeasurable hG

/-- **The Strichartz estimate for the Schrödinger equation** at every admissible pair, in every
dimension `n ≥ 1`: `2 ≤ q ≤ ∞` and `2 / q + n / r = n / 2`, with `n ≥ 3` when `q = 2`. There is `C`
such that for every `f ∈ L²(E)`,

`‖S(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂`.

For `q = 2` this is the endpoint estimate of Keel and Tao, for `q = ∞` the pair is the energy pair
`(∞, 2)`, and on the line the pairs include `(4, ∞)`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_le (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) r volume) q volume ≤ C * ‖f‖ₑ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun f ↦ by simp [eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]⟩
  have hr2 := two_le_of_admissible_of_finrank_pos hE hr0 hqr
  -- Test against `L^p_t L^{r'}_x` with `p` and `r'` the Hölder conjugates of `q` and `r`.
  have hq' := ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hq)
  have hr' := ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hr2)
  have := hq'.symm
  have := hr'.symm
  obtain ⟨hM, hD, hUm⟩ := schrodingerPropagator_dispersive (E := E)
  obtain ⟨C, hC⟩ := exists_enorm_integral_inner_apply_le_of_dispersive
    (H := Lp ℂ 2 (volume : Measure E)) (μ := (volume : Measure E))
    (σ := (Module.finrank ℝ E : ℝ) / 2) (p := (1 - q⁻¹)⁻¹) (q := q) (r := r)
    (r' := (1 - r⁻¹)⁻¹) (by positivity) hq (one_lt_half_finrank_of_eq_two hn)
    (by linear_combination hqr / 2) _ 1
  refine ⟨C, fun f ↦ (continuous_phasePropagator_apply laplacianSymbol f).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ) (p' := (1 - q⁻¹)⁻¹)
      (q' := (1 - r⁻¹)⁻¹) fun G hG _ ↦ ?_⟩
  refine hC _ hM hD hUm f G hG.aestronglyMeasurable ?_
  simp_rw [adjoint_schrodingerPropagator]
  exact integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hG

/-- **The Strichartz estimate for the Schrödinger equation on the line**, at the admissible pair
`(4, ∞)`. There is `C` such that for every `f ∈ L²(E)` on a one-dimensional space `E`,

`‖S(t) f‖_{L⁴_t L^∞_x} ≤ C ‖f‖₂`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_le_of_finrank_eq_one
    (hE : Module.finrank ℝ E = 1) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) ∞ volume) 4 volume ≤ C * ‖f‖ₑ :=
  exists_eLpNorm_eLpNorm_schrodingerPropagator_le (E := E) (r := ∞) (by simp [hE])
    (by norm_num) (by norm_num) (by simp [hE]; norm_num)

/-- **The retarded Strichartz estimate for the Schrödinger equation** for any two admissible pairs,
in every dimension `n ≥ 1`: `2 ≤ q, q₁ ≤ ∞` with `2 / q + n / r = n / 2` and
`2 / q₁ + n / r₁ = n / 2`, and `n ≥ 3` when `q = 2` or `q₁ = 2`, where `p₁` and `r₁'` are the
Hölder conjugates of `q₁` and `r₁`. There is `C` such that for every forcing term
`F : ℝ → L²(E)` that is integrable in time,

`‖∫_{s < t} S(t - s) F(s) ds‖_{L^q_t L^r_x} ≤ C ‖F‖_{L^{p₁}_t L^{r₁'}_x}`.

The two pairs may coincide, either or both may be the endpoint pair or the energy pair `(∞, 2)`,
and on the line either may be `(4, ∞)`. -/
theorem exists_eLpNorm_eLpNorm_setIntegral_Iio_schrodingerPropagator_sub_le
    [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
      eLpNorm (fun t ↦ eLpNorm ((∫ s in Iio t, schrodingerPropagator ℂ (t - s) (F s) :
          Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun F _ ↦ by simp [eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]⟩
  have hr2 := two_le_of_admissible_of_finrank_pos hE hr0 hqr
  -- Test against `L^p_t L^{r'}_x` with `p` and `r'` the Hölder conjugates of `q` and `r`.
  have hq' := ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hq)
  have hr' := ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hr2)
  have := hq'.symm
  have := hr'.symm
  obtain ⟨hM, hD, hUm⟩ := schrodingerPropagator_dispersive (E := E)
  obtain ⟨C, hC⟩ := exists_enorm_integral_setIntegral_Iio_inner_adjoint_le_of_dispersive
    (H := Lp ℂ 2 (volume : Measure E)) (μ := (volume : Measure E))
    (σ := (Module.finrank ℝ E : ℝ) / 2) (p := (1 - q⁻¹)⁻¹) (q := q) (r := r)
    (r' := (1 - r⁻¹)⁻¹) (p₁ := p₁) (q₁ := q₁) (r₁ := r₁) (r₁' := r₁') (by positivity) hq
    (one_lt_half_finrank_of_eq_two hn) (by linear_combination hqr / 2) hq₁
    (one_lt_half_finrank_of_eq_two hn₁) (by linear_combination hqr₁ / 2) _ 1
  refine ⟨C, fun F hF ↦ (aestronglyMeasurable_setIntegral_Iio_phasePropagator_sub laplacianSymbol
    hF.aestronglyMeasurable
    |>.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ) (p' := (1 - q⁻¹)⁻¹)
      (q' := (1 - r⁻¹)⁻¹) fun G hG _ ↦ ?_)⟩
  -- Move the pairing with `G t` inside the integral over `s < t`, and pull both factors back to
  -- time zero.
  simp_rw [inner_setIntegral_Iio_phasePropagator_sub _ hF, ← schrodingerPropagator_def,
    inner_schrodingerPropagator_sub_apply, ← adjoint_schrodingerPropagator]
  exact hC _ hM hD hUm F G hF hG

/-- **The Strichartz estimate for the inhomogeneous Schrödinger equation** for any two admissible
pairs, in every dimension `n ≥ 1`: `2 ≤ q, q₁ ≤ ∞` with `2 / q + n / r = n / 2` and
`2 / q₁ + n / r₁ = n / 2`, and `n ≥ 3` when `q = 2` or `q₁ = 2`, where `p₁` and `r₁'` are the
Hölder conjugates of `q₁` and `r₁`. There is `C` such that for every interval of times
`I ⊆ [0, ∞)` containing `0`, such as `[0, T]` or `[0, ∞)`, every initial value `f ∈ L²(E)` and
every forcing term `F : ℝ → L²(E)` integrable on `I`, the mild solution
`u = TauCeti.schrodingerDuhamel f F` of `i ∂ₜu + Δu = F`, `u(0) = f`, satisfies

`‖u‖_{L^q(I; L^r)} ≤ C (‖f‖₂ + ‖F‖_{L^{p₁}(I; L^{r₁'})})`.

The constant does not depend on `I`. The two pairs may coincide, either or both may be the
endpoint pair or the energy pair `(∞, 2)`, and on the line either may be `(4, ∞)`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerDuhamel_le
    [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) (F : ℝ → Lp ℂ 2 (volume : Measure E))
      (I : Set ℝ) [I.OrdConnected], 0 ∈ I → I ⊆ Ici 0 → IntegrableOn F I →
      eLpNorm (fun t ↦ eLpNorm (schrodingerDuhamel f F t) r volume) q (volume.restrict I) ≤
        C * (‖f‖ₑ + eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ (volume.restrict I)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun f F I _ _ _ _ ↦ by simp [eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]⟩
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_le hE hq hn hqr
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_eLpNorm_setIntegral_Iio_schrodingerPropagator_sub_le
    (p₁ := p₁) (r₁' := r₁') hE hq hn hqr hq₁ hn₁ hqr₁
  refine ⟨C₁ + C₂, fun f F I hIc hI0 hI hF ↦ ?_⟩
  have hr2 := two_le_of_admissible_of_finrank_pos hE hr0 hqr
  have hIm : MeasurableSet I := hIc.measurableSet
  -- Cut the forcing term off to the positive times of `I`.
  set FJ := (I ∩ Ioi 0).indicator F
  have hFJ : Integrable FJ :=
    (integrable_indicator_iff (hIm.inter measurableSet_Ioi)).2 (hF.mono_set inter_subset_left)
  set Φ := fun t ↦ ∫ s in Iio t, schrodingerPropagator ℂ (t - s) (FJ s)
  -- The `Lʳ` norm of `u(t)` is at most that of `S(t) f` plus that of `Φ(t)`.
  have hle (t : ℝ) : ‖eLpNorm ((schrodingerPropagator ℂ t f - Complex.I • Φ t :
      Lp ℂ 2 (volume : Measure E)) : E → ℂ) r volume‖ₑ ≤
      ‖eLpNorm (schrodingerPropagator ℂ t f) r volume + eLpNorm (Φ t) r volume‖ₑ := by
    simp only [eNorm_eq_self]
    rw [eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
    refine (eLpNorm_sub_le (one_le_two.trans hr2)).trans_eq ?_
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I,
      ENNReal.ofReal_one, one_mul]
  -- The forcing norms of `FJ` on the line are those of `F` on `I ∩ (0, ∞)`, at most those on `I`.
  have hFJnorm : eLpNorm (fun s ↦ eLpNorm (FJ s) r₁' volume) p₁ volume ≤
      eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ (volume.restrict I) :=
    (eLpNorm_eLpNorm_apply_indicator (T := id) rfl
      (hIm.inter measurableSet_Ioi).nullMeasurableSet F).le.trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
  -- On `I`, `u(t)` is `S(t) f` minus `i` times the retarded integral of the cut-off forcing term.
  calc _ = eLpNorm (fun t ↦ eLpNorm ((schrodingerPropagator ℂ t f - Complex.I • Φ t :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) r volume) q (volume.restrict I) :=
        eLpNorm_congr_ae ((ae_restrict_mem hIm).mono fun t ht ↦ by
          rw [schrodingerDuhamel_eq_sub_setIntegral_Iio_indicator_inter_Ioi f F hI0 ht (hI ht)])
    _ ≤ eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) r volume +
          eLpNorm (Φ t) r volume) q (volume.restrict I) :=
        eLpNorm_mono_eNorm (AEStronglyMeasurable.aemeasurable_eLpNorm_Lp
          ((continuous_phasePropagator_apply laplacianSymbol f).aestronglyMeasurable.sub
            ((aestronglyMeasurable_setIntegral_Iio_phasePropagator_sub laplacianSymbol
              hFJ.aestronglyMeasurable).const_smul Complex.I)).restrict .rfl r).aestronglyMeasurable
          hle
    _ ≤ eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) r volume) q volume +
          eLpNorm (fun t ↦ eLpNorm (Φ t) r volume) q volume :=
        (eLpNorm_add_le (one_le_two.trans hq)).trans
          (add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
            (eLpNorm_mono_measure _ Measure.restrict_le_self))
    _ ≤ C₁ * ‖f‖ₑ + C₂ * eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ (volume.restrict I) :=
        add_le_add (hC₁ f) ((hC₂ FJ hFJ).trans (by gcongr))
    _ ≤ _ := by
        rw [ENNReal.coe_add, add_mul, mul_add, mul_add]
        gcongr
        · exact le_self_add
        · exact le_add_self

end TauCeti
