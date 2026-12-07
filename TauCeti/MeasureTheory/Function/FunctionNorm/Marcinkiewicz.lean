/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm.FullySymmetric

/-!
# The Marcinkiewicz norm

For a gauge `ψ : ℝ → ℝ`, the **Marcinkiewicz norm** of a class `f : α →ₘ[μ] ℝ≥0∞` is

`‖f‖_{M_ψ} = sup_{t > 0} ψ(t)⁻¹ ∫₀ᵗ f*`,

where `f*` is the decreasing rearrangement of `f` with respect to `μ`. In `ℝ≥0∞` the quotient is
`(∫₀ᵗ f*) / ψ(t)`, with `ψ(t)` read through `ENNReal.ofReal`. The gauges of interest are positive
and concave on `(0, ∞)`, but no hypothesis on `ψ` is needed for `‖·‖_{M_ψ}` to be a function
norm: at a point where `ψ(t) ≤ 0` the quotient is infinite unless `∫₀ᵗ f* = 0`.

The Marcinkiewicz norm is a fully symmetric function norm with the Fatou property: the
subadditivity `∫₀ᵗ (f + g)* ≤ ∫₀ᵗ f* + ∫₀ᵗ g*` gives the triangle inequality, monotone
convergence of the rearrangement gives the Fatou property, and full symmetry holds by
construction. Hence the Marcinkiewicz space
`M_ψ(μ) = (marcinkiewicz μ ψ).space` is a Banach lattice for every gauge and every measure. The
bound `t f*(t) ≤ ψ(t) ‖f‖_{M_ψ}`, obtained from the monotonicity of `f*`, bounds the weak-type
quantity `sup_{t > 0} t f*(t) / ψ(t)` by `‖f‖_{M_ψ}`; for the power gauge `ψ(t) = t ^ (1 - 1 / p)`
that quantity is the weak `Lᵖ` quasi-norm `sup_{t > 0} t ^ (1 / p) f*(t)`.

## Main declarations

* `TauCeti.FunctionNorm.marcinkiewicz`: the Marcinkiewicz norm `‖·‖_{M_ψ}` on `μ`.
* `TauCeti.FunctionNorm.marcinkiewicz_le_iff`: `‖f‖_{M_ψ} ≤ C` exactly when
  `∫₀ᵗ f* ≤ C ψ(t)` for all `t > 0`, for finite `C`.
* `TauCeti.FunctionNorm.hasFatouProperty_marcinkiewicz`,
  `TauCeti.FunctionNorm.isFullySymmetric_marcinkiewicz`: the Fatou property and full symmetry,
  and the resulting `CompleteSpace` instance on `(marcinkiewicz μ ψ).space`.
* `TauCeti.FunctionNorm.mul_decreasingRearrangement_le_marcinkiewicz_mul`,
  `TauCeti.FunctionNorm.iSup_mul_decreasingRearrangement_div_le_marcinkiewicz`: the comparison
  `sup_{t > 0} t f*(t) / ψ(t) ≤ ‖f‖_{M_ψ}`.

## References

* B. de Pagter and F. A. Sukochev, *The Grothendieck property in Marcinkiewicz spaces*,
  arXiv:1912.01162, §5.
* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Definition 3.28 and Lemma 3.31.
* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, 1988, Chapter 2,
  Definition 5.7.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace TauCeti

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace FunctionNorm

/-- The **Marcinkiewicz norm** `‖f‖_{M_ψ} = sup_{t > 0} ψ(t)⁻¹ ∫₀ᵗ f*` with gauge `ψ`, where `f*`
is the decreasing rearrangement of `f` with respect to `μ`. -/
def marcinkiewicz (μ : Measure α) (ψ : ℝ → ℝ) : FunctionNorm μ where
  toFun f := ⨆ (t : ℝ) (_ : 0 < t),
    (∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s) / ENNReal.ofReal (ψ t)
  eq_zero_iff' f := by
    simp only [ENNReal.iSup_eq_zero, ENNReal.div_eq_zero_iff, ENNReal.ofReal_ne_top, or_false,
      AEEqFun.ext_iff]
    refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
    · exact ((μ.setLIntegral_Ioc_decreasingRearrangement_eq_zero_iff one_pos).1 (h 1 one_pos)).trans
        AEEqFun.coeFn_zero.symm
    · exact (μ.setLIntegral_Ioc_decreasingRearrangement_eq_zero_iff ht).2
        (h.trans AEEqFun.coeFn_zero)
  add_le' f g := by
    refine iSup₂_le fun t ht ↦ ?_
    calc (∫⁻ s in Ioc 0 t, μ.decreasingRearrangement ⇑(f + g) s) / ENNReal.ofReal (ψ t)
        ≤ (∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s) / ENNReal.ofReal (ψ t) +
            (∫⁻ s in Ioc 0 t, μ.decreasingRearrangement g s) / ENNReal.ofReal (ψ t) := by
          rw [μ.decreasingRearrangement_congr_ae (AEEqFun.coeFn_add f g), ← ENNReal.add_div]
          exact ENNReal.div_le_div_right
            (μ.lintegral_decreasingRearrangement_add_le f.aemeasurable g.aemeasurable t) _
      _ ≤ _ := add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl)
  smul' c f := by
    have h (s : ℝ) : μ.decreasingRearrangement ⇑(c • f) s = c * μ.decreasingRearrangement f s := by
      rw [μ.decreasingRearrangement_congr_ae (AEEqFun.coeFn_smul c f),
        ← μ.decreasingRearrangement_const_mul]
      simp [Pi.smul_def, ENNReal.smul_def]
    simp_rw [h, lintegral_const_mul _ (μ.measurable_decreasingRearrangement _), mul_div_assoc,
      ENNReal.mul_iSup]
  mono' f g hfg := iSup₂_mono fun t _ ↦ ENNReal.div_le_div_right
    (lintegral_mono fun s ↦ μ.decreasingRearrangement_mono_ae (AEEqFun.coeFn_le.2 hfg) s) _

variable {ψ : ℝ → ℝ} {f g : α →ₘ[μ] ℝ≥0∞} {t : ℝ}

theorem marcinkiewicz_apply (ψ : ℝ → ℝ) (f : α →ₘ[μ] ℝ≥0∞) :
    marcinkiewicz μ ψ f = ⨆ (t : ℝ) (_ : 0 < t),
      (∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s) / ENNReal.ofReal (ψ t) :=
  (rfl)

/-- For finite `C`, `‖f‖_{M_ψ} ≤ C` exactly when `∫₀ᵗ f* ≤ C ψ(t)` for every `t > 0`. -/
theorem marcinkiewicz_le_iff {C : ℝ≥0∞} (hC : C ≠ ∞) :
    marcinkiewicz μ ψ f ≤ C ↔
      ∀ t : ℝ, 0 < t →
        ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s ≤ C * ENNReal.ofReal (ψ t) := by
  simp only [marcinkiewicz_apply, iSup₂_le_iff,
    ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)]

/-- `∫₀ᵗ f* ≤ ‖f‖_{M_ψ} ψ(t)` wherever `ψ(t) > 0`. -/
theorem setLIntegral_Ioc_decreasingRearrangement_le_marcinkiewicz_mul (f : α →ₘ[μ] ℝ≥0∞)
    (hψ : 0 < ψ t) :
    ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s ≤
      marcinkiewicz μ ψ f * ENNReal.ofReal (ψ t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [Ioc_eq_empty_of_le ht]
  rw [← ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hψ).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  rw [marcinkiewicz_apply]
  exact le_iSup₂_of_le t ht le_rfl

/-- `t f*(t) ≤ ‖f‖_{M_ψ} ψ(t)` wherever `ψ(t) > 0`, since `f*` is antitone. -/
theorem mul_decreasingRearrangement_le_marcinkiewicz_mul (f : α →ₘ[μ] ℝ≥0∞) (hψ : 0 < ψ t) :
    ENNReal.ofReal t * μ.decreasingRearrangement f t ≤
      marcinkiewicz μ ψ f * ENNReal.ofReal (ψ t) :=
  (μ.mul_decreasingRearrangement_le_setLIntegral_Ioc f t).trans
    (setLIntegral_Ioc_decreasingRearrangement_le_marcinkiewicz_mul f hψ)

/-- The weak-type quantity `sup_{t > 0} t f*(t) / ψ(t)` is at most `‖f‖_{M_ψ}`. -/
theorem iSup_mul_decreasingRearrangement_div_le_marcinkiewicz (ψ : ℝ → ℝ) (f : α →ₘ[μ] ℝ≥0∞) :
    ⨆ (t : ℝ) (_ : 0 < t),
        ENNReal.ofReal t * μ.decreasingRearrangement f t / ENNReal.ofReal (ψ t) ≤
      marcinkiewicz μ ψ f :=
  iSup₂_mono fun t _ ↦
    ENNReal.div_le_div_right (μ.mul_decreasingRearrangement_le_setLIntegral_Ioc f t) _

/-- The Marcinkiewicz norm has the Fatou property: if `f n ↑ g` almost everywhere, then
`‖f n‖_{M_ψ} ↑ ‖g‖_{M_ψ}`. -/
theorem hasFatouProperty_marcinkiewicz (μ : Measure α) (ψ : ℝ → ℝ) :
    (marcinkiewicz μ ψ).HasFatouProperty := by
  refine hasFatouProperty_iff.2 fun f g hf hg ↦ ?_
  have hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x := by
    filter_upwards [ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 fun (_ : m ≤ n) ↦
      AEEqFun.coeFn_le.2 (hf ‹_›)] with x hx
    exact fun m n hmn ↦ hx m n hmn
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) :=
    (hmono.and hg).mono fun x hx ↦ hx.2 ▸ tendsto_atTop_iSup hx.1
  -- Monotone convergence of `∫₀ᵗ (f n)*` for each `t`, then exchange the two suprema.
  have key (t : ℝ) : ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement g s =
      ⨆ n, ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (f n) s :=
    tendsto_nhds_unique (μ.tendsto_lintegral_decreasingRearrangement_of_monotone hmono hlim _)
      (tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono fun s ↦
        μ.decreasingRearrangement_mono_ae (AEEqFun.coeFn_le.2 (hf hmn)) s)
  simp only [marcinkiewicz_apply, key, ENNReal.iSup_div]
  rw [iSup_comm]
  exact iSup_congr fun t ↦ iSup_comm

/-- The Marcinkiewicz norm is fully symmetric. -/
theorem isFullySymmetric_marcinkiewicz (μ : Measure α) (ψ : ℝ → ℝ) :
    (marcinkiewicz μ ψ).IsFullySymmetric := isFullySymmetric_iff.2 fun _ _ h ↦
  iSup₂_mono fun t ht ↦ ENNReal.div_le_div_right (h t ht) _

/-- The Marcinkiewicz space `M_ψ(μ)` is complete, by the Fatou property. -/
instance : CompleteSpace (marcinkiewicz μ ψ).space :=
  completeSpace_space (hasFatouProperty_marcinkiewicz μ ψ)

end FunctionNorm

end TauCeti
