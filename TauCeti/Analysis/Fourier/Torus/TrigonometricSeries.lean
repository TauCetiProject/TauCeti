/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Absolutely convergent trigonometric series on the torus

Let `c : ℤᵈ → Z` be absolutely summable, with values in a complex Banach space. The trigonometric
series `t ↦ ∑ₙ eₙ(t) cₙ` on the torus `𝕋ᵈ` is then continuous
(`TauCeti.UnitAddTorus.continuous_tsum_mFourier_smul`), its finite partial sums converge to it in
`Lᵖ(𝕋ᵈ; Z)` for `1 ≤ p < ∞`, so their `Lᵖ` norms converge
(`TauCeti.UnitAddTorus.tendsto_eLpNorm_sum_mFourier_smul`), and removing its zero mode subtracts
the constant term `c₀` (`UnitAddTorus.tsum_mFourier_smul_ite_eq_sub`). A single mode
`eₙ z` has `Lᵖ` norm `‖z‖` (`TauCeti.UnitAddTorus.eLpNorm_mFourier_smul`), so a trigonometric
polynomial has `Lᵖ` norm at most the sum of the norms of its coefficients
(`TauCeti.UnitAddTorus.eLpNorm_sum_mFourier_smul_le_sum_eNorm`), and changing its coefficients
changes its `Lᵖ` seminorm by at most the sum of the norms of the changes
(`TauCeti.UnitAddTorus.eLpNorm_sum_mFourier_smul_le_add_sum_eNorm_sub`). Dilating the
frequencies of a trigonometric polynomial by a nonzero integer and translating them does not change
its `Lᵖ` norm (`TauCeti.UnitAddTorus.eLpNorm_sum_mFourier_zsmul_add_smul`).

In one coordinate, finite Fourier sums have exactly the seminorm of the corresponding circle
polynomial (`TauCeti.UnitAddTorus.eLpNorm_sum_mFourier_smul_unique`).

Trigonometric polynomials with coefficients in `Z` are dense in `Lᵖ(𝕋ᵈ; Z)` for `1 ≤ p < ∞`
(`MeasureTheory.MemLp.exists_eLpNorm_sub_sum_mFourier_smul_le`), extending Mathlib's scalar
`UnitAddTorus.span_mFourierLp_closure_eq_top` through the density of simple functions.

These facts pass estimates for Fourier multipliers on trigonometric polynomials to absolutely
convergent trigonometric series, such as the Fourier series of a smooth function, and between
polynomials whose frequency sets differ by a dilation and a translation.
-/

public section

open MeasureTheory Filter UnitAddTorus
open scoped ENNReal Topology

namespace TauCeti.UnitAddTorus

variable {d : Type*} [Fintype d] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {p : ℝ≥0∞}

/-- On a torus with one coordinate, finite Fourier sums have the same seminorm as the
corresponding circle polynomial, with Haar probability measure. Frequencies are reindexed
by evaluation at the unique coordinate. -/
theorem eLpNorm_sum_mFourier_smul_unique [Unique d]
    (s : Finset (d → ℤ)) (c : (d → ℤ) → Z) :
    eLpNorm (fun t : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n t • c n) p volume =
      eLpNorm (fun t : AddCircle (1 : ℝ) ↦
        ∑ n ∈ s.map (Equiv.funUnique d ℤ).toEmbedding,
          AddCircle.fourier n t • c ((Equiv.funUnique d ℤ).symm n))
        p AddCircle.haarAddCircle := by
  have hm : MeasurePreserving (fun t : UnitAddTorus d ↦ t default)
      (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle) AddCircle.haarAddCircle :=
    measurePreserving_piUnique _
  rw [volume_eq_pi_haarAddCircle]
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  simpa only [Function.comp_def, mFourier, ContinuousMap.coe_mk, Fintype.prod_unique,
    Equiv.funUnique_apply] using
    eLpNorm_comp_measurePreserving (by fun_prop : AEStronglyMeasurable
      (fun t : AddCircle (1 : ℝ) ↦ ∑ n ∈ s, AddCircle.fourier (n default) t • c n)
      AddCircle.haarAddCircle) hm

/-- An absolutely convergent trigonometric series is continuous on the torus. -/
theorem continuous_tsum_mFourier_smul [CompleteSpace Z] {b : (d → ℤ) → Z}
    (hb : Summable fun n ↦ ‖b n‖) :
    Continuous fun t : UnitAddTorus d ↦ ∑' n, mFourier n t • b n :=
  continuous_tsum (fun n ↦ by fun_prop) hb fun n t ↦ by simp [norm_smul, norm_mFourier_apply]

/-- A single Fourier mode with amplitude `z` has `Lᵖ` norm `‖z‖` on the torus. -/
@[simp]
theorem eLpNorm_mFourier_smul (hp : p ≠ 0) (n : d → ℤ) (z : Z) :
    eLpNorm (fun t ↦ mFourier n t • z) p volume = ‖z‖ₑ := by
  rw [eLpNorm_congr_norm_ae (g := fun _ ↦ z) (by fun_prop) aestronglyMeasurable_const
      (.of_forall fun t ↦ by simp [norm_smul, norm_mFourier_apply]),
    eLpNorm_const_of_isProbabilityMeasure z hp]

/-- The finite partial sums of an absolutely convergent trigonometric series converge to the
series in `Lᵖ(𝕋ᵈ)`, so their `Lᵖ` norms converge. -/
theorem tendsto_eLpNorm_sum_mFourier_smul [CompleteSpace Z] [Fact (1 ≤ p)]
    {c : (d → ℤ) → Z} (hc : Summable fun n ↦ ‖c n‖) :
    Tendsto (fun s : Finset (d → ℤ) ↦ eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume)
      atTop (𝓝 (eLpNorm (fun t ↦ ∑' n, mFourier n t • c n) p volume)) := by
  let f : (d → ℤ) → C(UnitAddTorus d, Z) := fun n ↦ ⟨fun t ↦ mFourier n t • c n, by fun_prop⟩
  have hf : Summable f := Summable.of_norm_bounded hc fun n ↦
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ by
      simp [f, norm_smul, norm_mFourier_apply]
  have hlim := ((continuous_eNorm.comp (ContinuousMap.toLp (E := Z) p volume ℂ).continuous).tendsto
    _).comp hf.hasSum
  have hnorm (F : C(UnitAddTorus d, Z)) :
      ‖ContinuousMap.toLp (E := Z) p volume ℂ F‖ₑ = eLpNorm F p volume := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae (ContinuousMap.coeFn_toLp volume F)
  have h₁ (s : Finset (d → ℤ)) :
      ⇑(∑ n ∈ s, f n) = fun t ↦ ∑ n ∈ s, mFourier n t • c n := by
    ext t
    simp [f]
  have h₂ : ⇑(∑' n, f n) = fun t ↦ ∑' n, mFourier n t • c n := by
    ext t
    rw [tsum_apply hf]
    simp only [f, ContinuousMap.coe_mk]
  simpa only [Function.comp_def, hnorm, h₁, h₂, SummationFilter.unconditional_filter] using hlim

/-- A trigonometric polynomial has `Lᵖ` norm at most the sum of the norms of its coefficients. -/
theorem eLpNorm_sum_mFourier_smul_le_sum_eNorm (s : Finset (d → ℤ)) (b : (d → ℤ) → Z) :
    eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • b n) p volume ≤ ∑ n ∈ s, ‖b n‖ₑ := by
  have hcont : Continuous fun t : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n t • b n := by fun_prop
  refine (eLpNorm_le_of_ae_bound (C := ∑ n ∈ s, ‖b n‖) hcont.aestronglyMeasurable
    (.of_forall fun t ↦ (norm_sum_le _ _).trans_eq ?_)).trans_eq ?_
  · simp [norm_smul, norm_mFourier_apply]
  · rw [measure_univ, ENNReal.one_rpow, one_mul,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    simp only [ofReal_norm]

/-- Changing the coefficients of a trigonometric polynomial changes its `Lᵖ` seminorm, `1 ≤ p`, by
at most the sum of the norms of the changes. -/
theorem eLpNorm_sum_mFourier_smul_le_add_sum_eNorm_sub (hp : 1 ≤ p) (s : Finset (d → ℤ))
    (b b' : (d → ℤ) → Z) :
    eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • b n) p volume ≤
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • b' n) p volume + ∑ n ∈ s, ‖b n - b' n‖ₑ := by
  have hsplit : (fun t ↦ ∑ n ∈ s, mFourier n t • b n) =
      (fun t ↦ ∑ n ∈ s, mFourier n t • b' n) + fun t ↦ ∑ n ∈ s, mFourier n t • (b n - b' n) := by
    ext t
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  exact (eLpNorm_add_le hp).trans (add_le_add le_rfl (eLpNorm_sum_mFourier_smul_le_sum_eNorm s _))

/-- Dilating the frequencies of a trigonometric polynomial by a nonzero integer `N` and
translating them by a fixed frequency `v` does not change its `Lᵖ` norm on the torus. -/
theorem eLpNorm_sum_mFourier_zsmul_add_smul {N : ℤ} (hN : N ≠ 0) (v : d → ℤ)
    (s : Finset (d → ℤ)) (b : (d → ℤ) → Z) :
    eLpNorm (fun t ↦ ∑ n ∈ s, mFourier (N • n + v) t • b n) p volume =
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • b n) p volume := by
  have hmode (n : d → ℤ) (t : UnitAddTorus d) : mFourier (N • n) t = mFourier n (N • t) := by
    obtain ⟨x, rfl⟩ := surjective_coe t
    have h : (N • fun i ↦ (x i : UnitAddCircle)) = fun i ↦ ((N • x i : ℝ) : UnitAddCircle) := by
      ext i
      simp
    rw [h, mFourier_coe_apply, mFourier_coe_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hF : Continuous fun t : UnitAddTorus d ↦ ∑ n ∈ s, mFourier n t • b n := by fun_prop
  rw [← eLpNorm_comp_measurePreserving hF.aestronglyMeasurable
    (Measure.measurePreserving_zsmul volume hN)]
  refine eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, mFourier_add, hmode, mul_comm _ (mFourier v t), mul_smul,
    ← Finset.smul_sum, norm_smul, norm_mFourier_apply, one_mul]

/-- The indicator of a set of finite measure is approximated in `Lᵖ(𝕋ᵈ)`, `1 ≤ p < ∞`, by scalar
trigonometric polynomials, by Mathlib's `UnitAddTorus.span_mFourierLp_closure_eq_top`. -/
private theorem exists_eLpNorm_sum_mul_mFourier_sub_indicator_le [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {t : Set (UnitAddTorus d)} (ht : MeasurableSet t) (htμ : volume t ≠ ∞) {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset (d → ℤ)) (b : (d → ℤ) → ℂ), eLpNorm (fun x ↦ (∑ n ∈ s, b n * mFourier n x) -
      t.indicator (fun _ ↦ (1 : ℂ)) x) p volume ≤ ENNReal.ofReal η := by
  -- Mathlib's monomials `mFourierLp` live in `Lᵖ` of the product of the Haar measures.
  rw [volume_eq_pi_haarAddCircle] at htμ ⊢
  set μ : Measure (UnitAddTorus d) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hmem : indicatorConstLp p ht htμ (1 : ℂ) ∈
      closure (Submodule.span ℂ (Set.range (mFourierLp (d := d) p)) : Set (Lp ℂ p μ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourierLp_closure_eq_top hp]
    trivial
  obtain ⟨φ, hφ, hdist⟩ := Metric.mem_closure_iff.1 hmem _ hη
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hφ
  refine ⟨b.support, b, ?_⟩
  have h : ∀ n ∈ b.support, ∀ᵐ x ∂μ, (b n • mFourierLp (d := d) p n) x = b n * mFourier n x :=
    fun n _ ↦ by
      filter_upwards [Lp.coeFn_smul (b n) (mFourierLp (d := d) p n),
        coeFn_mFourierLp (d := d) p n] with x hx hx'
      rw [hx, Pi.smul_apply, hx', smul_eq_mul]
  have hae : (fun x ↦ (∑ n ∈ b.support, b n * mFourier n x) -
      t.indicator (fun _ ↦ (1 : ℂ)) x) =ᵐ[μ]
        ⇑((b.sum fun n z ↦ z • mFourierLp (d := d) p n) - indicatorConstLp p ht htμ (1 : ℂ)) := by
    filter_upwards [Lp.coeFn_finsetSum b.support fun n ↦ b n • mFourierLp (d := d) p n,
      (Filter.eventually_all_finset _).2 h, indicatorConstLp_coeFn (hs := ht) (hμs := htμ)
        (c := (1 : ℂ)), Lp.coeFn_sub (b.sum fun n z ↦ z • mFourierLp (d := d) p n)
          (indicatorConstLp p ht htμ (1 : ℂ))] with x h₁ h₂ h₃ h₄
    rw [h₄, Pi.sub_apply, h₃, Finsupp.sum, h₁, Finset.sum_apply, Finset.sum_congr rfl h₂]
  rw [eLpNorm_congr_ae hae]
  refine (Lp.eNorm_def _).symm.trans_le ?_
  rw [← ofReal_norm, ← dist_eq_norm, dist_comm]
  exact ENNReal.ofReal_le_ofReal hdist.le

/-- A vector-valued indicator of a set of finite measure is approximated in `Lᵖ(𝕋ᵈ; Z)`,
`1 ≤ p < ∞`, by trigonometric polynomials: approximate the scalar indicator and multiply by the
vector. -/
private theorem exists_eLpNorm_sum_mFourier_smul_sub_indicator_le [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (c : Z) {t : Set (UnitAddTorus d)} (ht : MeasurableSet t) (htμ : volume t ≠ ∞) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) : ∃ g : UnitAddTorus d → Z, eLpNorm (g - t.indicator fun _ ↦ c) p volume ≤ δ ∧
      ∃ (s : Finset (d → ℤ)) (a : (d → ℤ) → Z), g = fun x ↦ ∑ n ∈ s, mFourier n x • a n := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, by simp, ∅, 0, funext fun _ ↦ by simp⟩
  obtain ⟨r, hr0, hrδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hδ)
  have hη : 0 < (r : ℝ) / ‖c‖ := div_pos (mod_cast hr0) (norm_pos_iff.2 hc)
  obtain ⟨s, b, hb⟩ := exists_eLpNorm_sum_mul_mFourier_sub_indicator_le hp ht htμ hη
  refine ⟨fun x ↦ ∑ n ∈ s, mFourier n x • b n • c, ?_, s, fun n ↦ b n • c, rfl⟩
  have hfun : ((fun x ↦ ∑ n ∈ s, mFourier n x • b n • c) - t.indicator fun _ ↦ c) =
      fun x ↦ ((∑ n ∈ s, b n * mFourier n x) - t.indicator (fun _ ↦ (1 : ℂ)) x) • c := by
    funext x
    by_cases hx : x ∈ t <;>
      simp [hx, sub_smul, Finset.sum_smul, smul_smul, mul_comm (mFourier _ x)]
  rw [hfun, AEStronglyMeasurable.eLpNorm_smul_const (by fun_prop)]
  calc _ ≤ ENNReal.ofReal ((r : ℝ) / ‖c‖) * ‖c‖ₑ := by gcongr
    _ = r := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hη.le,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hc), ENNReal.ofReal_coe_nnreal]
    _ ≤ δ := hrδ.le

/-- **Trigonometric polynomials are dense in `Lᵖ(𝕋ᵈ; Z)`**, `1 ≤ p < ∞`: every `f ∈ Lᵖ` lies
within any `ε > 0` of a trigonometric polynomial `∑ n ∈ s, eₙ • aₙ` with coefficients in `Z`.
The space `Z` need not be complete. -/
theorem _root_.MeasureTheory.MemLp.exists_eLpNorm_sub_sum_mFourier_smul_le [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {f : UnitAddTorus d → Z} (hf : MemLp f p volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Finset (d → ℤ)) (a : (d → ℤ) → Z),
      eLpNorm (f - fun x ↦ ∑ n ∈ s, mFourier n x • a n) p volume ≤ ε := by
  classical
  obtain ⟨g, hfg, s, a, rfl⟩ := hf.induction_dense hp
    (fun g ↦ ∃ (s : Finset (d → ℤ)) (a : (d → ℤ) → Z), g = fun x ↦ ∑ n ∈ s, mFourier n x • a n)
    (fun c t ht htμ δ hδ ↦ exists_eLpNorm_sum_mFourier_smul_sub_indicator_le hp c ht htμ.ne hδ)
    (fun g₁ g₂ ⟨s₁, a₁, h₁⟩ ⟨s₂, a₂, h₂⟩ ↦ ⟨s₁ ∪ s₂,
      fun n ↦ (if n ∈ s₁ then a₁ n else 0) + if n ∈ s₂ then a₂ n else 0, by
        subst h₁ h₂
        funext x
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
          Finset.sum_ite_mem, Finset.union_inter_cancel_left,
          Finset.union_inter_cancel_right]⟩) hε
  exact ⟨s, a, hfg⟩

end TauCeti.UnitAddTorus

namespace UnitAddTorus

variable {d : Type*} [Fintype d] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Removing the zero mode of an absolutely convergent trigonometric series subtracts its
constant term. -/
theorem tsum_mFourier_smul_ite_eq_sub [CompleteSpace Z] {b : (d → ℤ) → Z}
    (hb : Summable fun n ↦ ‖b n‖) (t : UnitAddTorus d) :
    ∑' n, mFourier n t • (if n = 0 then 0 else b n) = (∑' n, mFourier n t • b n) - b 0 := by
  have hs : Summable fun n ↦ mFourier n t • b n := Summable.of_norm <| by
    simpa [norm_smul, norm_mFourier_apply] using hb
  have h := hs.tsum_eq_add_tsum_ite 0
  have h0 : mFourier (0 : d → ℤ) t • b 0 = b 0 := by
    rw [mFourier_zero, one_apply, one_smul]
  rw [h0] at h
  rw [h, add_sub_cancel_left]
  exact tsum_congr fun n ↦ by rw [smul_ite, smul_zero]

end UnitAddTorus
