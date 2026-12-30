/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Abscissa
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The abscissa of convergence as an exponential growth bound

The exponential growth bound `ω(g) ∈ [-∞, ∞]` of a function `g` on `[0, ∞)` is the infimum of the
real `ω` for which `‖g(t)‖ ≤ C e^{ωt}` for all `t ≥ 0` and some constant `C`. As for the abscissae,
the infimum of the empty set is `⊤`, and `⊥` means that every real `ω` is a growth bound.

The abscissa of convergence `σ_c(f)` of the Laplace integral of a locally integrable function `f` is
determined by the growth of the primitive `Φ(t) = ∫₀^t f(u) du`:

* if `Φ(t) → c` as `t → ∞`, then `σ_c(f) = ω(Φ - c)`;
* if `Φ` has no limit, then `σ_c(f) = ω(Φ)`.

In the first case `σ_c(f) ≤ 0`, since `Φ - c` is bounded; in the second `σ_c(f) ≥ 0`, since
convergence at `0` is the existence of the limit. The subtraction of the limit matters: for
`f(t) = e^{-t}` the primitive `1 - e^{-t}` has growth bound `0`, while `σ_c(f) = -1`.

Both inequalities come from integrations by parts. If `‖Φ(t) - c‖ ≤ C e^{ωt}`, then
`∫₀^T e^{-st} f(t) dt = e^{-sT} (Φ(T) - c) + c + s ∫₀^T e^{-st} (Φ(t) - c) dt`, which converges for
`Re s > ω`. Conversely, convergence at a real `x > 0` bounds `Φ` by a multiple of `e^{xt}`, and
convergence at a real `x < 0` gives the limit `c` of `Φ` together with a bound
`‖Φ(t) - c‖ ≤ C e^{xt}`, by the representation of the Laplace integral through the primitive at
`x`. The two convergence-side bounds are
`MeasureTheory.LocallyIntegrableOn.hasImproperLaplace_of_norm_intervalIntegral_sub_le` and
`TauCeti.HasImproperLaplace.exists_norm_intervalIntegral_sub_le_mul_exp`.

## Main definitions

* `TauCeti.expGrowthBound g`: the exponential growth bound `ω(g)` of `g` on `[0, ∞)`.

## Main results

* `TauCeti.laplaceAbscissaOfConv_le_expGrowthBound_sub`: `σ_c(f) ≤ ω(Φ - c)` for every `c`.
* `TauCeti.laplaceAbscissaOfConv_eq_expGrowthBound_sub`: `σ_c(f) = ω(Φ - c)` when `Φ(t) → c`.
* `TauCeti.laplaceAbscissaOfConv_eq_expGrowthBound`: `σ_c(f) = ω(Φ)` when `Φ` has no limit.

## References

* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser (2011), §1.4, the growth bound `ω(g)` on p. 29 and
  Theorem 1.4.3, pp. 29–30.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-! ### The exponential growth bound -/

section GrowthBound

variable {F G : Type*} [Norm F] [Norm G] {g : ℝ → F} {a : EReal}

/-- The exponential growth bound `ω(g) ∈ [-∞, ∞]` of `g` on `[0, ∞)`: the infimum of the real `ω`
for which `‖g(t)‖ ≤ C e^{ωt}` for all `t ≥ 0` and some constant `C`. It is `⊤` when there is no such
`ω` and `⊥` when every real `ω` is one. -/
def expGrowthBound (g : ℝ → F) : EReal :=
  sInf (Real.toEReal '' {ω : ℝ | ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t)})

/-- The defining formula of `TauCeti.expGrowthBound`. -/
theorem expGrowthBound_def (g : ℝ → F) :
    expGrowthBound g =
      sInf (Real.toEReal '' {ω : ℝ | ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t)}) :=
  (rfl)

/-- `ω(g) < a` exactly when `‖g(t)‖ ≤ C e^{ωt}` on `[0, ∞)` for some real `ω < a` and some `C`. -/
theorem expGrowthBound_lt_iff :
    expGrowthBound g < a ↔ ∃ ω : ℝ,
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t)) ∧ (ω : EReal) < a := by
  rw [expGrowthBound, sInf_lt_iff, exists_mem_image]
  rfl

/-- `a ≤ ω(g)` exactly when `a ≤ ω` for every real `ω` with `‖g(t)‖ ≤ C e^{ωt}` on `[0, ∞)` for
some `C`. -/
theorem le_expGrowthBound_iff :
    a ≤ expGrowthBound g ↔
      ∀ ω : ℝ, (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t)) → a ≤ ω := by
  rw [expGrowthBound, le_sInf_iff, forall_mem_image]
  rfl

/-- A bound `‖g(t)‖ ≤ C e^{ωt}` on `[0, ∞)` gives `ω(g) ≤ ω`. -/
theorem expGrowthBound_le_of_norm_le {C ω : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t)) : expGrowthBound g ≤ ω :=
  sInf_le (mem_image_of_mem _ ⟨C, h⟩)

/-- Every real `ω > ω(g)` is a growth bound: `‖g(t)‖ ≤ C e^{ωt}` on `[0, ∞)` for some `C`. -/
theorem exists_norm_le_mul_exp_of_expGrowthBound_lt {ω : ℝ} (h : expGrowthBound g < ω) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t) := by
  obtain ⟨ω', ⟨C, hC⟩, hω'⟩ := expGrowthBound_lt_iff.mp h
  refine ⟨max C 0, fun t ht ↦ (hC t ht).trans ?_⟩
  calc C * Real.exp (ω' * t) ≤ max C 0 * Real.exp (ω' * t) := by gcongr; exact le_max_left C 0
    _ ≤ max C 0 * Real.exp (ω * t) := by
        gcongr
        exact (EReal.coe_lt_coe_iff.mp hω').le

/-- The exponential growth bound is monotone in the norm: if `‖g(t)‖ ≤ ‖h(t)‖` on `[0, ∞)`, then
`ω(g) ≤ ω(h)`. -/
theorem expGrowthBound_mono {h : ℝ → G} (hgh : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ ‖h t‖) :
    expGrowthBound g ≤ expGrowthBound h :=
  le_expGrowthBound_iff.mpr fun _ ⟨_, hC⟩ ↦
    expGrowthBound_le_of_norm_le fun t ht ↦ (hgh t ht).trans (hC t ht)

end GrowthBound

/-! ### The abscissa of convergence and the growth of the primitive -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}

/-- **The abscissa is at most a growth bound.** If `f` is locally integrable on `[0, ∞)` and
`Φ(t) = ∫₀^t f(u) du`, then `σ_c(f) ≤ ω(Φ - c)` for every `c`. -/
theorem laplaceAbscissaOfConv_le_expGrowthBound_sub (hf : LocallyIntegrableOn f (Ici 0)) (c : E) :
    laplaceAbscissaOfConv f ≤ expGrowthBound fun t : ℝ ↦ (∫ u in (0 : ℝ)..t, f u) - c :=
  le_expGrowthBound_iff.mpr fun _ ⟨_, hC⟩ ↦ EReal.le_of_forall_lt_iff_le.mp fun x hx ↦ by
    simpa using (hf.hasImproperLaplace_of_norm_intervalIntegral_sub_le hC (s := x)
      (by simpa using hx)).improperLaplaceConvergent.laplaceAbscissaOfConv_le

/-- **The abscissa as a growth bound, for a convergent primitive** (Arendt–Batty–Hieber–Neubrander,
Theorem 1.4.3). If `f` is locally integrable on `[0, ∞)` and `Φ(t) = ∫₀^t f(u) du` tends to `c`,
then `σ_c(f) = ω(Φ - c)`. -/
theorem laplaceAbscissaOfConv_eq_expGrowthBound_sub (hf : LocallyIntegrableOn f (Ici 0)) {c : E}
    (hc : Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 c)) :
    laplaceAbscissaOfConv f = expGrowthBound fun t : ℝ ↦ (∫ u in (0 : ℝ)..t, f u) - c := by
  refine (laplaceAbscissaOfConv_le_expGrowthBound_sub hf c).antisymm
    (EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_)
  rcases lt_or_ge 0 z with hz0 | hz0
  · -- convergence at `z > 0` bounds `Φ`, hence `Φ - c`, by a multiple of `e^{zt}`
    obtain ⟨G, hG⟩ := improperLaplaceConvergent_iff.mp
      (improperLaplaceConvergent_of_laplaceAbscissaOfConv_lt (s := z) (by simpa using hz))
    obtain ⟨C, hC⟩ := hG.exists_norm_intervalIntegral_le_mul_exp (by simpa using hz0)
    refine expGrowthBound_le_of_norm_le (C := C + ‖c‖) fun t ht ↦ ?_
    have h1 : 1 ≤ Real.exp (z * t) := Real.one_le_exp (by positivity)
    calc ‖(∫ u in (0 : ℝ)..t, f u) - c‖ ≤ ‖∫ u in (0 : ℝ)..t, f u‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ C * Real.exp (z * t) + ‖c‖ * Real.exp (z * t) := by
          gcongr
          · simpa using hC t ht
          · exact le_mul_of_one_le_right (norm_nonneg _) h1
      _ = (C + ‖c‖) * Real.exp (z * t) := by ring
  · -- convergence at a real `x < z ≤ 0` bounds `Φ - c` by a multiple of `e^{xt}`
    obtain ⟨x, hx, hxz⟩ := laplaceAbscissaOfConv_lt_iff.mp hz
    obtain ⟨G, hG⟩ := improperLaplaceConvergent_iff.mp hx
    have hxz' : x < z := EReal.coe_lt_coe_iff.mp hxz
    obtain ⟨C, hC⟩ := hG.exists_norm_intervalIntegral_sub_le_mul_exp
      (by simpa using hxz'.trans_le hz0)
    have hc0 : HasImproperLaplace f 0 c := hasImproperLaplace_zero_iff.mpr ⟨hf, hc⟩
    rw [hc0.improperLaplace_eq] at hC
    exact (expGrowthBound_le_of_norm_le (by simpa using hC)).trans
      (EReal.coe_le_coe_iff.mpr hxz'.le)

/-- **The abscissa as a growth bound, for a divergent primitive** (Arendt–Batty–Hieber–Neubrander,
Theorem 1.4.3). If `Φ(t) = ∫₀^t f(u) du` has no limit as `t → ∞`, then `σ_c(f) = ω(Φ)`. Local
integrability of `f` on `[0, ∞)` is not assumed: without it `Φ` would eventually be `0`. -/
theorem laplaceAbscissaOfConv_eq_expGrowthBound
    (hc : ¬ ∃ c : E, Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 c)) :
    laplaceAbscissaOfConv f = expGrowthBound fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u := by
  have hf : LocallyIntegrableOn f (Ici 0) := by
    -- otherwise `f` is not integrable on `[0, t]` for large `t`, so `Φ` is eventually `0`
    by_contra hf
    obtain ⟨b, hb0, hb⟩ : ∃ b, 0 ≤ b ∧ ¬ IntegrableOn f (Icc 0 b) := by
      by_contra! h
      exact hf (locallyIntegrableOn_Ici_of_integrableOn_Icc h)
    refine hc ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop b] with t ht
    refine (intervalIntegral.integral_undef fun hi ↦ hb ?_).symm
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (hb0.trans ht)).mp hi).mono_set
      (Icc_subset_Icc_right ht)
  have hle := laplaceAbscissaOfConv_le_expGrowthBound_sub hf 0
  simp only [sub_zero] at hle
  refine hle.antisymm (EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_)
  rcases lt_or_ge 0 z with hz0 | hz0
  · -- convergence at `z > 0` bounds `Φ` by a multiple of `e^{zt}`
    obtain ⟨G, hG⟩ := improperLaplaceConvergent_iff.mp
      (improperLaplaceConvergent_of_laplaceAbscissaOfConv_lt (s := z) (by simpa using hz))
    obtain ⟨C, hC⟩ := hG.exists_norm_intervalIntegral_le_mul_exp (by simpa using hz0)
    exact expGrowthBound_le_of_norm_le (by simpa using hC)
  · -- if `σ_c(f) < 0`, the improper integral converges at `0`, so `Φ` has a limit
    obtain ⟨c, hc'⟩ := improperLaplaceConvergent_iff.mp
      (improperLaplaceConvergent_of_laplaceAbscissaOfConv_lt (s := 0)
        (by simpa using hz.trans_le (EReal.coe_le_coe_iff.mpr hz0)))
    exact absurd ⟨c, (hasImproperLaplace_zero_iff.mp hc').2⟩ hc

end TauCeti
