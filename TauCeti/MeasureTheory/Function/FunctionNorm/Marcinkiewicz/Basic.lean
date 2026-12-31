/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm.FullySymmetric
import TauCeti.MeasureTheory.Function.DecreasingRearrangement.SetIntegral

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

Conversely, the superadditivity `∑ᵢ ∫₀ᵗ (f i)* ≤ ∫₀^{N t} (∑ᵢ f i)*` of the integrated
rearrangement bounds the norm of a sum of `N` functions from below:
`∑ᵢ ∫₀ᵗ (f i)* ≤ ‖∑ᵢ f i‖_{M_ψ} ψ(N t)`. If `∫₀ᵗ (f i)* ≥ b ψ(t)` for each `i` and
`ψ(N t) ≤ K ψ(t)`, the average `N⁻¹ ∑ᵢ f i` therefore has norm at least `b / K`. For a concave
gauge without a uniform lower dilation gap such `t` exist for every `N`, with `K` arbitrarily
close to one, so that averages of disjoint copies of one function need not become small.

## Main declarations

* `TauCeti.FunctionNorm.marcinkiewicz`: the Marcinkiewicz norm `‖·‖_{M_ψ}` on `μ`.
* `TauCeti.FunctionNorm.marcinkiewicz_le_iff`: `‖f‖_{M_ψ} ≤ C` exactly when
  `∫₀ᵗ f* ≤ C ψ(t)` for all `t > 0`, for finite `C`.
* `TauCeti.FunctionNorm.marcinkiewicz_anti`,
  `TauCeti.FunctionNorm.marcinkiewicz_le_mul_of_le_on_Ioc`: comparison of norms from gauge
  inequalities on the positive half-line or up to the total mass.
* `TauCeti.FunctionNorm.hasFatouProperty_marcinkiewicz`,
  `TauCeti.FunctionNorm.isFullySymmetric_marcinkiewicz`: the Fatou property and full symmetry,
  and the resulting `CompleteSpace` instance on `(marcinkiewicz μ ψ).space`.
* `TauCeti.FunctionNorm.setLIntegral_le_marcinkiewicz_mul`,
  `TauCeti.FunctionNorm.lintegral_le_marcinkiewicz_mul`: the integral over a set `s` is at most
  `‖f‖_{M_ψ} ψ(t)` if `μ s ≤ t` and `ψ(t) > 0`, and the integral over the whole space is at most
  `‖f‖_{M_ψ} L` if `0 < ψ ≤ L` on `(0, ∞)`.
* `TauCeti.FunctionNorm.sum_integratedDecreasingRearrangement_le_marcinkiewicz_sum_mul`: the
  lower bound `∑ᵢ ∫₀ᵗ (f i)* ≤ ‖∑ᵢ f i‖_{M_ψ} ψ(N t)` for a sum of `N` classes.
* `TauCeti.FunctionNorm.mul_decreasingRearrangement_le_marcinkiewicz_mul`,
  `TauCeti.FunctionNorm.iSup_mul_decreasingRearrangement_div_le_marcinkiewicz`: the comparison
  `sup_{t > 0} t f*(t) / ψ(t) ≤ ‖f‖_{M_ψ}`.

## References

* B. de Pagter and F. A. Sukochev, *The Grothendieck property in Marcinkiewicz spaces*,
  arXiv:1912.01162, §5.
* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Definition 3.28, Lemma 3.31, Proposition 5.3 and Lemma 5.4.
* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, 1988, Chapter 2,
  Definition 5.7.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The integrated decreasing rearrangement of a class is homogeneous: `∫₀ᵗ (c • f)* = c ∫₀ᵗ f*`. -/
theorem _root_.MeasureTheory.Measure.integratedDecreasingRearrangement_coeFn_smul (c : ℝ≥0)
    (f : α →ₘ[μ] ℝ≥0∞) (t : ℝ) :
    μ.integratedDecreasingRearrangement ⇑(c • f) t =
      c * μ.integratedDecreasingRearrangement f t := by
  rw [μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_smul c f),
    ← μ.integratedDecreasingRearrangement_const_mul]
  simp [Pi.smul_def, ENNReal.smul_def]

namespace FunctionNorm

/-- The **Marcinkiewicz norm** `‖f‖_{M_ψ} = sup_{t > 0} ψ(t)⁻¹ ∫₀ᵗ f*` with gauge `ψ`, where `f*`
is the decreasing rearrangement of `f` with respect to `μ`. -/
def marcinkiewicz (μ : Measure α) (ψ : ℝ → ℝ) : FunctionNorm μ where
  toFun f := ⨆ (t : ℝ) (_ : 0 < t),
    μ.integratedDecreasingRearrangement f t / ENNReal.ofReal (ψ t)
  eq_zero_iff' f := by
    simp only [ENNReal.iSup_eq_zero, ENNReal.div_eq_zero_iff, ENNReal.ofReal_ne_top, or_false,
      AEEqFun.ext_iff]
    refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
    · exact ((μ.integratedDecreasingRearrangement_eq_zero_iff one_pos).1 (h 1 one_pos)).trans
        AEEqFun.coeFn_zero.symm
    · exact (μ.integratedDecreasingRearrangement_eq_zero_iff ht).2
        (h.trans AEEqFun.coeFn_zero)
  add_le' f g := by
    refine iSup₂_le fun t ht ↦ ?_
    calc μ.integratedDecreasingRearrangement ⇑(f + g) t / ENNReal.ofReal (ψ t)
        ≤ μ.integratedDecreasingRearrangement f t / ENNReal.ofReal (ψ t) +
            μ.integratedDecreasingRearrangement g t / ENNReal.ofReal (ψ t) := by
          rw [μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_add f g),
            ← ENNReal.add_div]
          exact ENNReal.div_le_div_right (μ.integratedDecreasingRearrangement_add_le f g t) _
      _ ≤ _ := add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl)
  smul' c f := by
    simp_rw [μ.integratedDecreasingRearrangement_coeFn_smul, mul_div_assoc, ENNReal.mul_iSup]
  mono' f g hfg := iSup₂_mono fun t _ ↦ ENNReal.div_le_div_right
    (μ.integratedDecreasingRearrangement_mono_ae (AEEqFun.coeFn_le.2 hfg) t) _

variable {ψ : ℝ → ℝ} {f g : α →ₘ[μ] ℝ≥0∞} {t : ℝ}

theorem marcinkiewicz_apply (ψ : ℝ → ℝ) (f : α →ₘ[μ] ℝ≥0∞) :
    marcinkiewicz μ ψ f = ⨆ (t : ℝ) (_ : 0 < t),
      (μ.integratedDecreasingRearrangement f t) / ENNReal.ofReal (ψ t) :=
  (rfl)

/-- For finite `C`, `‖f‖_{M_ψ} ≤ C` exactly when `∫₀ᵗ f* ≤ C ψ(t)` for every `t > 0`. -/
theorem marcinkiewicz_le_iff {C : ℝ≥0∞} (hC : C ≠ ∞) :
    marcinkiewicz μ ψ f ≤ C ↔
      ∀ t : ℝ, 0 < t →
        μ.integratedDecreasingRearrangement f t ≤ C * ENNReal.ofReal (ψ t) := by
  simp only [marcinkiewicz_apply, iSup₂_le_iff,
    ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)]

/-- The Marcinkiewicz norm is antitone in the gauge: if `ψ ≤ φ` on the positive half-line, then
`‖f‖_{M_φ} ≤ ‖f‖_{M_ψ}`. -/
theorem marcinkiewicz_anti {φ : ℝ → ℝ} (h : ∀ t, 0 < t → ψ t ≤ φ t)
    (f : α →ₘ[μ] ℝ≥0∞) : marcinkiewicz μ φ f ≤ marcinkiewicz μ ψ f := by
  rw [marcinkiewicz_apply, marcinkiewicz_apply]
  exact iSup₂_mono fun t ht ↦ ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (h t ht)) _

/-- If `0 < C`, `μ univ ≤ b`, `φ ≤ C ψ` on `(0, b]` and `ψ(b) ≤ ψ(t)` for all `t ≥ b`, then
`‖f‖_{M_ψ} ≤ C ‖f‖_{M_φ}`. No condition on `φ` beyond `b` is needed. -/
theorem marcinkiewicz_le_mul_of_le_on_Ioc {φ : ℝ → ℝ} {b C : ℝ}
    (hμ : μ univ ≤ ENNReal.ofReal b) (hC : 0 < C)
    (htail : ∀ t, b ≤ t → ψ b ≤ ψ t)
    (h : ∀ t ∈ Ioc 0 b, φ t ≤ C * ψ t) (f : α →ₘ[μ] ℝ≥0∞) :
    marcinkiewicz μ ψ f ≤ ENNReal.ofReal C * marcinkiewicz μ φ f := by
  by_cases htop : marcinkiewicz μ φ f = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  apply (marcinkiewicz_le_iff (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop)).2
  intro t ht
  have key : ∀ s ∈ Ioc 0 b, ψ s ≤ ψ t → μ.integratedDecreasingRearrangement f s ≤
      ENNReal.ofReal C * marcinkiewicz μ φ f * ENNReal.ofReal (ψ t) := fun s hs hψ ↦ by
    rw [mul_comm (ENNReal.ofReal C), mul_assoc, ← ENNReal.ofReal_mul hC.le]
    exact ((marcinkiewicz_le_iff htop).1 le_rfl s hs.1).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        ((h s hs).trans (mul_le_mul_of_nonneg_left hψ hC.le))) zero_le)
  rcases le_total t b with htb | hbt
  · exact key t ⟨ht, htb⟩ le_rfl
  -- Beyond the total mass the integrated rearrangement is constant.
  rw [μ.integratedDecreasingRearrangement_eq_lintegral_of_measure_univ_le f.aemeasurable
      (hμ.trans (ENNReal.ofReal_le_ofReal hbt)),
    ← μ.integratedDecreasingRearrangement_eq_lintegral_of_measure_univ_le f.aemeasurable hμ]
  rcases le_or_gt b 0 with hb | hb
  · rw [μ.integratedDecreasingRearrangement_of_nonpos f hb]
    exact zero_le
  · exact key b ⟨hb, le_rfl⟩ (htail t hbt)

/-- `∫₀ᵗ f* ≤ ‖f‖_{M_ψ} ψ(t)` wherever `ψ(t) > 0`. -/
theorem integratedDecreasingRearrangement_le_marcinkiewicz_mul (f : α →ₘ[μ] ℝ≥0∞)
    (hψ : 0 < ψ t) :
    μ.integratedDecreasingRearrangement f t ≤
      marcinkiewicz μ ψ f * ENNReal.ofReal (ψ t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [μ.integratedDecreasingRearrangement_of_nonpos f ht]
    exact zero_le
  rw [← ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hψ).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  rw [marcinkiewicz_apply]
  exact le_iSup₂_of_le t ht le_rfl

/-- `∫⁻ x in s, f x ∂μ ≤ ‖f‖_{M_ψ} ψ(t)` whenever `μ s ≤ t` and `ψ(t) > 0`. -/
theorem setLIntegral_le_marcinkiewicz_mul (f : α →ₘ[μ] ℝ≥0∞) {s : Set α}
    (hs : μ s ≤ ENNReal.ofReal t) (hψ : 0 < ψ t) :
    ∫⁻ x in s, f x ∂μ ≤ marcinkiewicz μ ψ f * ENNReal.ofReal (ψ t) :=
  (μ.setLIntegral_le_integratedDecreasingRearrangement f hs).trans
    (integratedDecreasingRearrangement_le_marcinkiewicz_mul f hψ)

/-- If `0 < ψ ≤ L` on `(0, ∞)`, then `∫⁻ x, f x ∂μ ≤ ‖f‖_{M_ψ} L`. -/
theorem lintegral_le_marcinkiewicz_mul (f : α →ₘ[μ] ℝ≥0∞) (hψ : ∀ t, 0 < t → 0 < ψ t) {L : ℝ}
    (hL : ∀ t, 0 < t → ψ t ≤ L) :
    ∫⁻ x, f x ∂μ ≤ marcinkiewicz μ ψ f * ENNReal.ofReal L := by
  rw [← μ.iSup_integratedDecreasingRearrangement f.aemeasurable]
  refine iSup_le fun n ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, μ.integratedDecreasingRearrangement_of_nonpos f le_rfl]
    exact zero_le
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  exact (integratedDecreasingRearrangement_le_marcinkiewicz_mul f (hψ n hn')).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hL n hn')) _)

/-- `t f*(t) ≤ ‖f‖_{M_ψ} ψ(t)` wherever `ψ(t) > 0`, since `f*` is antitone. -/
theorem mul_decreasingRearrangement_le_marcinkiewicz_mul (f : α →ₘ[μ] ℝ≥0∞) (hψ : 0 < ψ t) :
    ENNReal.ofReal t * μ.decreasingRearrangement f t ≤
      marcinkiewicz μ ψ f * ENNReal.ofReal (ψ t) :=
  (μ.mul_decreasingRearrangement_le_integratedDecreasingRearrangement f t).trans
    (integratedDecreasingRearrangement_le_marcinkiewicz_mul f hψ)

/-- For finitely many classes `f i` with `ψ(N t) > 0`, where `N` is their number,
`∑ᵢ ∫₀ᵗ (f i)* ≤ ‖∑ᵢ f i‖_{M_ψ} ψ(N t)`. -/
theorem sum_integratedDecreasingRearrangement_le_marcinkiewicz_sum_mul {ι : Type*}
    {s : Finset ι} (f : ι → α →ₘ[μ] ℝ≥0∞) (hψ : 0 < ψ (s.card * t)) :
    ∑ i ∈ s, μ.integratedDecreasingRearrangement (f i) t ≤
      marcinkiewicz μ ψ (∑ i ∈ s, f i) * ENNReal.ofReal (ψ (s.card * t)) :=
  calc ∑ i ∈ s, μ.integratedDecreasingRearrangement (f i) t
      ≤ μ.integratedDecreasingRearrangement (∑ i ∈ s, ⇑(f i)) (s.card * t) :=
        μ.sum_integratedDecreasingRearrangement_le_card_mul (fun i _ ↦ (f i).aemeasurable) t
    _ = μ.integratedDecreasingRearrangement ⇑(∑ i ∈ s, f i) (s.card * t) :=
        μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_finsetSum s f).symm _
    _ ≤ marcinkiewicz μ ψ (∑ i ∈ s, f i) * ENNReal.ofReal (ψ (s.card * t)) :=
        integratedDecreasingRearrangement_le_marcinkiewicz_mul _ hψ

/-- The weak-type quantity `sup_{t > 0} t f*(t) / ψ(t)` is at most `‖f‖_{M_ψ}`. -/
theorem iSup_mul_decreasingRearrangement_div_le_marcinkiewicz (ψ : ℝ → ℝ) (f : α →ₘ[μ] ℝ≥0∞) :
    ⨆ (t : ℝ) (_ : 0 < t),
        ENNReal.ofReal t * μ.decreasingRearrangement f t / ENNReal.ofReal (ψ t) ≤
      marcinkiewicz μ ψ f :=
  iSup₂_mono fun t _ ↦
    ENNReal.div_le_div_right
      (μ.mul_decreasingRearrangement_le_integratedDecreasingRearrangement f t) _

/-- The Marcinkiewicz norm has the Fatou property: if `f n ↑ g` almost everywhere, then
`‖f n‖_{M_ψ} ↑ ‖g‖_{M_ψ}`. -/
theorem hasFatouProperty_marcinkiewicz (μ : Measure α) (ψ : ℝ → ℝ) :
    (marcinkiewicz μ ψ).HasFatouProperty := by
  refine hasFatouProperty_iff.2 fun f g hf hg ↦ ?_
  have hdir : Directed (fun u v : α → ℝ≥0∞ ↦ u ≤ᵐ[μ] v) (fun n ↦ ⇑(f n)) :=
    fun i j ↦ ⟨max i j, AEEqFun.coeFn_le.2 (hf (le_max_left _ _)),
      AEEqFun.coeFn_le.2 (hf (le_max_right _ _))⟩
  have key (t : ℝ) : μ.integratedDecreasingRearrangement g t =
      ⨆ n, μ.integratedDecreasingRearrangement (f n) t :=
    (μ.integratedDecreasingRearrangement_congr_ae hg t).trans
      (μ.integratedDecreasingRearrangement_iSup_of_ae_directed hdir t)
  simp only [marcinkiewicz_apply, key, ENNReal.iSup_div]
  rw [iSup_comm]
  exact iSup_congr fun t ↦ iSup_comm

/-- The Marcinkiewicz norm is fully symmetric. -/
theorem isFullySymmetric_marcinkiewicz (μ : Measure α) (ψ : ℝ → ℝ) :
    (marcinkiewicz μ ψ).IsFullySymmetric := isFullySymmetric_iff.2 fun _ _ h ↦
  iSup₂_mono fun t ht ↦ ENNReal.div_le_div_right
    (h t ht) _

/-- The Marcinkiewicz space `M_ψ(μ)` is complete, by the Fatou property. -/
instance : CompleteSpace (marcinkiewicz μ ψ).space :=
  completeSpace_space (hasFatouProperty_marcinkiewicz μ ψ)

end FunctionNorm

end TauCeti
