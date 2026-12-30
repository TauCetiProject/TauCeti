/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.StronglyMeasurable.BoundedFn
public import TauCeti.Probability.Martingale.MaximalInequality.Family
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.Probability.Martingale.TotallyBounded

/-!
# Doob's inequality in the Bochner spaces `Lᵖ(Ω; ℓ^∞)`

Let `f` be a process with values in `ℓ^∞(T) = TauCeti.BoundedFn T`, for an arbitrary coordinate
set `T`, for a filtration indexed by a linear order, and let `n` be a time with countably many times
`j ≤ n`. Suppose that up to time `n`

* the levels `f j` are almost everywhere strongly measurable,
* the coordinate absolute values `|f j · t|` are measurable at time `j` and have σ-finite support in
  the σ-algebra of time `j`, which is automatic on a σ-finite filtration, and
* each coordinate process `j ↦ |f j · t|` is dominated by its value at time `n` in set integrals
  over the sets measurable at time `j`.

The last two conditions hold when the coordinates are martingales on a cover, or submartingales on a
cover that are nonnegative before time `n`. The coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)` need not be almost everywhere strongly measurable, even for bounded
nonnegative submartingales on a probability space
(`TauCeti.BoundedFn.exists_submartingale_not_aestronglyMeasurable_iSupAbs_Iic`), but it is when
almost every path has a totally bounded past
(`TauCeti.BoundedFn.aestronglyMeasurable_iSupAbs_of_totallyBounded`). Under that condition it
satisfies Doob's inequality in the Bochner space `Lᵖ(Ω; ℓ^∞(T))`:

`‖(⨆ j ≤ n, |f j · t|)ₜ‖_{Lᵖ(ℓ^∞)} ≤ p / (p - 1) ‖f n‖_{Lᵖ(ℓ^∞)}` for `1 < p < ∞`,

with constant one for `p = ∞`, where the times need only form a preorder. In particular the
coordinatewise running maximum lies in the Bochner space `Lᵖ(Ω; ℓ^∞(T))` whenever the terminal value
does, for `1 < p ≤ ∞`. The constants do not depend on `T`, on the filtration or on the length of the
past before `n`. This is the `q = ∞` endpoint of Doob's inequality for sequences, in the Bochner
form.

The `Lᵖ` seminorm of the coordinatewise running maximum is that of the scalar running maximum
`ω ↦ ⨆ j ≤ n, ‖f j ω‖`. Countably many coordinates `T₀ ⊆ T` compute the norms of all the levels
almost everywhere (`TauCeti.BoundedFn.exists_countable_ae_eNorm_eq_iSup`), so the scalar running
maximum is the supremum over `t ∈ T₀` of the running maxima of the coordinates, and Doob's
inequality for countable families (`TauCeti.eLpNorm_iSup_biSup_le`,
`TauCeti.eLpNorm_top_iSup_biSup_le`) applies.

If `f` is an `ℓ^∞(T)`-valued martingale on a cover over a σ-finite filtration and `f n ∈ Lᵖ` for
some `1 ≤ p < ∞`, then almost every path has a totally bounded past
(`TauCeti.MartingaleOnCover.ae_totallyBounded_image`). The coordinatewise running maximum is then
almost everywhere strongly measurable, and Doob's inequality holds in `L^∞(Ω; ℓ^∞(T))` with constant
one. For `1 < p < ∞` it holds in `Lᵖ(Ω; ℓ^∞(T))` for every such martingale. No condition on the past
is needed.

## Main results

* `TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le`: Doob's inequality with constant `p / (p - 1)` for
  the coordinatewise running maximum in `Lᵖ(Ω; ℓ^∞(T))`, `1 < p < ∞`.
* `TauCeti.BoundedFn.eLpNorm_top_iSupAbs_Iic_le`: the same estimate with constant one at `p = ∞`.
* `TauCeti.BoundedFn.memLp_iSupAbs_Iic`: the coordinatewise running maximum lies in
  `Lᵖ(Ω; ℓ^∞(T))` whenever the terminal value does, `1 < p ≤ ∞`.
* `TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le_of_submartingaleOnCover`,
  `TauCeti.BoundedFn.eLpNorm_top_iSupAbs_Iic_le_of_submartingaleOnCover` and
  `TauCeti.BoundedFn.memLp_iSupAbs_Iic_of_submartingaleOnCover`: the three results when the
  coordinates are submartingales on a cover that are nonnegative before time `n`.
* `TauCeti.BoundedFn.aestronglyMeasurable_iSupAbs_Iic_of_martingaleOnCover`: the coordinatewise
  running maximum of an `ℓ^∞(T)`-valued martingale with `f n ∈ Lᵖ`, `1 ≤ p < ∞`, is almost
  everywhere strongly measurable.
* `TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le_of_martingaleOnCover`,
  `TauCeti.BoundedFn.eLpNorm_top_iSupAbs_Iic_le_of_martingaleOnCover` and
  `TauCeti.BoundedFn.memLp_iSupAbs_Iic_of_martingaleOnCover`: Doob's inequality for
  `ℓ^∞(T)`-valued martingales, without a condition on the past.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti.BoundedFn

variable {Ω ι T : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {f : ι → Ω → BoundedFn T} {n : ι}

section Preorder

variable [Preorder ι] [Countable (Iic n)]

/-- If the levels up to time `n` are almost everywhere strongly measurable and almost every path has
a totally bounded past, then the coordinatewise running maximum has the `Lᵖ` seminorm of the scalar
running maximum of the norms. -/
private theorem eLpNorm_iSupAbs_Iic_eq (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) p μ =
      eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) p μ :=
  (eLpNorm_iSupAbs_eq_of_totallyBounded (fun j : Iic n ↦ hf j j.property) htb p).trans
    (by simp only [iSup_subtype, mem_Iic])

/-- **Reduction to countably many coordinates.** If the levels up to time `n` are almost
everywhere strongly measurable and almost every path has a totally bounded past, then for some
countable set `T₀` of coordinates the `Lᵖ` seminorms of the coordinatewise running maximum and of
the value at time `n` are those of the suprema over `t ∈ T₀` of the running maxima and of the
values at `n` of the coordinates. -/
private theorem exists_countable_eLpNorm_iSupAbs_Iic_eq
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) :
    ∃ T₀ : Set T, T₀.Countable ∧
      (∀ p, eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) p μ =
        eLpNorm (fun ω ↦ ⨆ t : T₀, ⨆ j ≤ n, ‖f j ω t‖ₑ) p μ) ∧
      ∀ p, eLpNorm (f n) p μ = eLpNorm (fun ω ↦ ⨆ t : T₀, ‖f n ω t‖ₑ) p μ := by
  have hf' (j : Iic n) : AEStronglyMeasurable (f j) μ := hf j j.property
  obtain ⟨T₀, hT₀, hnorm⟩ := exists_countable_ae_eNorm_eq_iSup (x := fun j : Iic n ↦ f j) hf'
  refine ⟨T₀, hT₀, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [eLpNorm_iSupAbs_Iic_eq hf htb]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hnorm] with ω hωn
    rw [iSup_comm]
    refine iSup_congr fun j ↦ ?_
    rw [iSup_comm]
    exact iSup_congr fun hj ↦ hωn ⟨j, hj⟩
  · rw [← eLpNorm_eNorm _ (hf n le_rfl)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hnorm] with ω hωn
    exact hωn ⟨n, mem_Iic.2 le_rfl⟩

omit [Countable (Iic n)] in
/-- If the coordinatewise running maximum satisfies Doob's inequality for every real exponent
`q > 1`, then it lies in `Lᵖ(Ω; ℓ^∞(T))` whenever `f n` does, `1 < p < ∞`. -/
private theorem memLp_iSupAbs_Iic_of_eLpNorm_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hle : ∀ q : ℝ, 1 < q → eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (q / (q - 1)) * eLpNorm (f n) (ENNReal.ofReal q) μ)
    (hfn : MemLp (f n) p μ) : MemLp (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) p μ := by
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)] at hfn ⊢
  have hp' : 1 < p.toReal := by
    rwa [← ENNReal.ofReal_lt_iff_lt_toReal zero_le_one hp_top, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_toReal hp_top] at hfn ⊢
  exact (hle _ hp').trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfn)

variable {ℱ : Filtration ι m0}

/-- **Doob's `L^∞` inequality in `L^∞(Ω; ℓ^∞)`.** For a filtration indexed by a preorder with
countably many times `j ≤ n`, let `f` be a process with values in `ℓ^∞(T)` whose levels up to time
`n` are almost everywhere strongly measurable and whose past is totally bounded on almost every
path. At each time `j ≤ n`, let the coordinates `‖f j · t‖ₑ` be finitely strongly measurable for the
restriction of the measure to `ℱ j`, which on a σ-finite filtration means `ℱ j`-measurable, and
dominated by their values at `n` in set integrals over the sets measurable at time `j`. The
coordinatewise running maximum `ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)` has `L^∞(Ω; ℓ^∞(T))` norm at most that
of `f n`. -/
theorem eLpNorm_top_iSupAbs_Iic_le (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hfin : ∀ t, ∀ j ≤ n, FinStronglyMeasurable (fun ω ↦ ‖f j ω t‖ₑ) (μ.trim (ℱ.le j)))
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) ∞ μ ≤ eLpNorm (f n) ∞ μ := by
  obtain ⟨T₀, hT₀, hmax, hterm⟩ := exists_countable_eLpNorm_iSupAbs_Iic_eq hf htb
  have := hT₀.to_subtype
  rw [hmax, hterm]
  exact eLpNorm_top_iSup_biSup_le (X := fun (t : T₀) j ω ↦ ‖f j ω t‖ₑ) (S := Iic n)
    (fun t ↦ hfin t) (fun t ↦ hsub t) (to_countable _)

/-- **Doob's `L^∞` inequality in `L^∞(Ω; ℓ^∞)` for submartingale coordinates.** For a filtration
indexed by a preorder with countably many times `j ≤ n`, let `f` be a process with values in
`ℓ^∞(T)` whose levels up to time `n` are almost everywhere strongly measurable, whose coordinates
are submartingales on a cover, almost everywhere nonnegative at every time `j < n`, and whose past
is totally bounded on almost every path. The coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)` has `L^∞(Ω; ℓ^∞(T))` norm at most that of `f n`. The filtration need
not be σ-finite. -/
theorem eLpNorm_top_iSupAbs_Iic_le_of_submartingaleOnCover
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hu : ∀ t, SubmartingaleOnCover (fun j ω ↦ f j ω t) ℱ μ)
    (hnn : ∀ t, ∀ j < n, 0 ≤ᵐ[μ] fun ω ↦ f j ω t)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) ∞ μ ≤ eLpNorm (f n) ∞ μ :=
  eLpNorm_top_iSupAbs_Iic_le hf
    (fun t j _ ↦ continuous_eNorm.comp_finStronglyMeasurable
      ((hu t).finStronglyMeasurable j) eNorm_zero)
    (fun t j hj _ hs ↦ (hu t).setLIntegral_eNorm_le hj (fun h ↦ ae_restrict_of_ae (hnn t j h)) hs)
    htb

end Preorder

variable [LinearOrder ι] [Countable (Iic n)] {ℱ : Filtration ι m0}

/-- **Doob's `Lᵖ` inequality in `Lᵖ(Ω; ℓ^∞)`.** For a filtration indexed by a linear order with
countably many times `j ≤ n`, let `f` be a process with values in `ℓ^∞(T)` whose levels up to time
`n` are almost everywhere strongly measurable and whose past is totally bounded on almost every
path. At each time `j ≤ n`, let the coordinates `‖f j · t‖ₑ` be finitely strongly measurable for the
restriction of the measure to `ℱ j`, which on a σ-finite filtration means `ℱ j`-measurable, and
dominated by their values at `n` in set integrals over the sets measurable at time `j`. For
`1 < p < ∞`, the coordinatewise running maximum `ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)` has
`Lᵖ(Ω; ℓ^∞(T))` norm at most `p / (p - 1)` times that of `f n`. -/
theorem eLpNorm_iSupAbs_Iic_le (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hfin : ∀ t, ∀ j ≤ n, FinStronglyMeasurable (fun ω ↦ ‖f j ω t‖ₑ) (μ.trim (ℱ.le j)))
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (f n) (ENNReal.ofReal p) μ := by
  obtain ⟨T₀, hT₀, hmax, hterm⟩ := exists_countable_eLpNorm_iSupAbs_Iic_eq hf htb
  have := hT₀.to_subtype
  rw [hmax, hterm]
  exact eLpNorm_iSup_biSup_le (X := fun (t : T₀) j ω ↦ ‖f j ω t‖ₑ) (S := Iic n)
    (fun t ↦ (hfin t n le_rfl).measurable) (fun t ↦ hfin t) (fun t ↦ hsub t) (to_countable _)
    (fun _ ↦ id) hp

/-- **The coordinatewise running maximum lies in `Lᵖ(Ω; ℓ^∞)`.** In the setting of
`TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le`, if `f n` lies in the Bochner space `Lᵖ(Ω; ℓ^∞(T))`
for some `1 < p ≤ ∞`, then so does the coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)`. -/
theorem memLp_iSupAbs_Iic (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hfin : ∀ t, ∀ j ≤ n, FinStronglyMeasurable (fun ω ↦ ‖f j ω t‖ₑ) (μ.trim (ℱ.le j)))
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) {p : ℝ≥0∞} (hp : 1 < p)
    (hfn : MemLp (f n) p μ) : MemLp (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) p μ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)] at hfn ⊢
    exact (eLpNorm_top_iSupAbs_Iic_le hf hfin hsub htb).trans_lt hfn
  · exact memLp_iSupAbs_Iic_of_eLpNorm_le hp hp_top
      (fun _ ↦ eLpNorm_iSupAbs_Iic_le hf hfin hsub htb) hfn

/-- **Doob's `Lᵖ` inequality in `Lᵖ(Ω; ℓ^∞)` for submartingale coordinates.** For a filtration
indexed by a linear order with countably many times `j ≤ n`, let `f` be a process with values in
`ℓ^∞(T)` whose levels up to time `n` are almost everywhere strongly measurable, whose coordinates
are submartingales on a cover, almost everywhere nonnegative at every time `j < n`, and whose past
is totally bounded on almost every path. For `1 < p < ∞`, the coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)` has `Lᵖ(Ω; ℓ^∞(T))` norm at most `p / (p - 1)` times that of `f n`.
The filtration need not be σ-finite. -/
theorem eLpNorm_iSupAbs_Iic_le_of_submartingaleOnCover
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hu : ∀ t, SubmartingaleOnCover (fun j ω ↦ f j ω t) ℱ μ)
    (hnn : ∀ t, ∀ j < n, 0 ≤ᵐ[μ] fun ω ↦ f j ω t)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (f n) (ENNReal.ofReal p) μ :=
  eLpNorm_iSupAbs_Iic_le hf
    (fun t j _ ↦ continuous_eNorm.comp_finStronglyMeasurable
      ((hu t).finStronglyMeasurable j) eNorm_zero)
    (fun t j hj _ hs ↦ (hu t).setLIntegral_eNorm_le hj (fun h ↦ ae_restrict_of_ae (hnn t j h)) hs)
    htb hp

/-- **The coordinatewise running maximum lies in `Lᵖ(Ω; ℓ^∞)` for submartingale coordinates.**
In the setting of `TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le_of_submartingaleOnCover`, if `f n`
lies in the Bochner space `Lᵖ(Ω; ℓ^∞(T))` for some `1 < p ≤ ∞`, then so does the coordinatewise
running maximum `ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)`. -/
theorem memLp_iSupAbs_Iic_of_submartingaleOnCover (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hu : ∀ t, SubmartingaleOnCover (fun j ω ↦ f j ω t) ℱ μ)
    (hnn : ∀ t, ∀ j < n, 0 ≤ᵐ[μ] fun ω ↦ f j ω t)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) {p : ℝ≥0∞} (hp : 1 < p)
    (hfn : MemLp (f n) p μ) : MemLp (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) p μ :=
  memLp_iSupAbs_Iic hf
    (fun t j _ ↦ continuous_eNorm.comp_finStronglyMeasurable
      ((hu t).finStronglyMeasurable j) eNorm_zero)
    (fun t j hj _ hs ↦ (hu t).setLIntegral_eNorm_le hj (fun h ↦ ae_restrict_of_ae (hnn t j h)) hs)
    htb hp hfn

/-! ### Martingales -/

variable [SigmaFiniteFiltration μ ℱ]

/-- Almost every path of a martingale on a cover with `f n ∈ Lᵖ`, `1 ≤ p < ∞`, has a totally bounded
past. -/
private theorem ae_totallyBounded_range_Iic (hf : MartingaleOnCover f ℱ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω) := by
  simpa only [image_eq_range] using
    hf.ae_totallyBounded_image hp hp_top hfn (Iic n).to_countable fun _ ↦ id

/-- **Coordinatewise running maxima of martingales are strongly measurable.** On a σ-finite
filtration indexed by a linear order with countably many times `j ≤ n`, let `f` be a martingale on a
cover with values in `ℓ^∞(T)` and `f n ∈ Lᵖ` for some `1 ≤ p < ∞`. Then the coordinatewise running
maximum `ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)` is almost everywhere strongly measurable. Unlike for
nonnegative submartingales
(`TauCeti.BoundedFn.exists_submartingale_not_aestronglyMeasurable_iSupAbs_Iic`), no condition on the
past is needed. -/
theorem aestronglyMeasurable_iSupAbs_Iic_of_martingaleOnCover (hf : MartingaleOnCover f ℱ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    AEStronglyMeasurable (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) μ :=
  aestronglyMeasurable_iSupAbs_of_totallyBounded
    (fun _ ↦ hf.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable)
    (ae_totallyBounded_range_Iic hf hp hp_top hfn)

/-- **Doob's `Lᵖ` inequality in `Lᵖ(Ω; ℓ^∞)` for martingales.** On a σ-finite filtration indexed by
a linear order with countably many times `j ≤ n`, let `f` be a martingale on a cover with values in
`ℓ^∞(T)`. For
`1 < p < ∞`, the coordinatewise running maximum `ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)` has
`Lᵖ(Ω; ℓ^∞(T))` norm at most `p / (p - 1)` times that of `f n`. -/
theorem eLpNorm_iSupAbs_Iic_le_of_martingaleOnCover (hf : MartingaleOnCover f ℱ μ) {p : ℝ}
    (hp : 1 < p) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (f n) (ENNReal.ofReal p) μ := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  by_cases hfn : MemLp (f n) (ENNReal.ofReal p) μ
  · rw [eLpNorm_iSupAbs_Iic_eq
      (fun j _ ↦ (hf.stronglyAdapted.stronglyMeasurable (i := j)).aestronglyMeasurable)
      (ae_totallyBounded_range_Iic hf hp1 ENNReal.ofReal_ne_top hfn)]
    exact hf.eLpNorm_biSup_eNorm_le hp
  · rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp1), not_lt_top_iff] at hfn
    rw [hfn, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by bound)).ne']
    exact le_top

/-- **Doob's `L^∞` inequality in `L^∞(Ω; ℓ^∞)` for martingales.** On a σ-finite filtration indexed
by a linear order with countably many times `j ≤ n`, let `f` be a martingale on a cover with values
in `ℓ^∞(T)` and `f n ∈ Lᵖ` for some `1 ≤ p < ∞`. Then the coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)` has `L^∞(Ω; ℓ^∞(T))` norm at most that of `f n`. On a finite measure
space every `f n ∈ L^∞` satisfies the hypothesis, with `p = 1`. -/
theorem eLpNorm_top_iSupAbs_Iic_le_of_martingaleOnCover (hf : MartingaleOnCover f ℱ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) ∞ μ ≤ eLpNorm (f n) ∞ μ := by
  rw [eLpNorm_iSupAbs_Iic_eq
    (fun j _ ↦ (hf.stronglyAdapted.stronglyMeasurable (i := j)).aestronglyMeasurable)
    (ae_totallyBounded_range_Iic hf hp hp_top hfn)]
  have h := hf.eLpNorm_top_biSup_eNorm_withDensity_le (n := n) 1
  simpa only [biSup_condLExp_one, ← Pi.one_def, withDensity_one] using h

/-- **The coordinatewise running maximum of a martingale lies in `Lᵖ(Ω; ℓ^∞)`.** In the setting of
`TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le_of_martingaleOnCover`, if `f n` lies in the Bochner space
`Lᵖ(Ω; ℓ^∞(T))` for some `1 < p < ∞`, then so does the coordinatewise running maximum
`ω ↦ (t ↦ ⨆ j ≤ n, |f j ω t|)`. -/
theorem memLp_iSupAbs_Iic_of_martingaleOnCover (hf : MartingaleOnCover f ℱ μ) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (hfn : MemLp (f n) p μ) :
    MemLp (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) p μ :=
  memLp_iSupAbs_Iic_of_eLpNorm_le hp hp_top
    (fun _ ↦ eLpNorm_iSupAbs_Iic_le_of_martingaleOnCover hf) hfn

end TauCeti.BoundedFn
