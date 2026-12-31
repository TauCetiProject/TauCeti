/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.AddCircle.Rescaling
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Trigonometric polynomials and absolutely convergent series on the torus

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
polynomial (`TauCeti.UnitAddTorus.eLpNorm_sum_mFourier_smul_unique`), so a polynomial estimate for
frequency-wise coefficient maps on such a torus holds on the circle of every positive period
(`TauCeti.UnitAddTorus.eLpNorm_sum_fourier_smul_le_of_unique`).

These facts pass estimates for Fourier multipliers on trigonometric polynomials to absolutely
convergent trigonometric series, such as the Fourier series of a smooth function, and between
polynomials whose frequency sets differ by a dilation and a translation.

Trigonometric polynomials with coefficients in `Z` are dense in `Lᵖ(𝕋ᵈ; Z)` for `1 ≤ p < ∞`
(`MeasureTheory.MemLp.exists_eLpNorm_sub_sum_mFourier_smul_le`), extending Mathlib's scalar
`UnitAddTorus.span_mFourierLp_closure_eq_top` through the density of the elementary tensors
`φ(·) z` in `Lᵖ(𝕋ᵈ; Z)`. This extends statements checked on trigonometric polynomials, such as
the convergence of Fejér means, to all of `Lᵖ(𝕋ᵈ; Z)`.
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

/-- A polynomial estimate for frequency-wise coefficient maps on a torus with one coordinate
holds with the same constant on the circle of any positive period, with Haar probability
measure. The map `m` acts on the coefficient of each frequency through that frequency. -/
theorem eLpNorm_sum_fourier_smul_le_of_unique [Unique d] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] {m : ℤ → Z → W} {C : ℝ≥0∞}
    (h : ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → Z),
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (k default) (c k)) p volume ≤
        C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume)
    {P : ℝ} [Fact (0 < P)] (s : Finset ℤ) (c : ℤ → Z) :
    eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t • m k (c k)) p
        AddCircle.haarAddCircle ≤
      C * eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t • c k) p
        AddCircle.haarAddCircle := by
  have hb := h (s.map (Equiv.funUnique d ℤ).symm.toEmbedding) (fun k ↦ c (k default))
  rw [eLpNorm_sum_mFourier_smul_unique, eLpNorm_sum_mFourier_smul_unique] at hb
  simp only [Finset.map_map, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
    Finset.map_refl, Equiv.funUnique_symm_apply, uniqueElim_default] at hb
  have he := AddCircle.measurePreserving_equivAddCircle (T := P) (T' := 1)
  rw [← eLpNorm_comp_measurePreserving (by fun_prop) he,
    ← eLpNorm_comp_measurePreserving (by fun_prop) he] at hb
  simpa only [Function.comp_def, AddCircle.fourier_equivAddCircle] using hb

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

/-- **Trigonometric polynomials are dense in `Lᵖ(𝕋ᵈ; Z)`**, `1 ≤ p < ∞`: every `f ∈ Lᵖ` lies
within any `ε > 0` of a trigonometric polynomial `∑ n ∈ s, eₙ • aₙ` with coefficients in `Z`.
The space `Z` need not be complete. -/
theorem _root_.MeasureTheory.MemLp.exists_eLpNorm_sub_sum_mFourier_smul_le [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {f : UnitAddTorus d → Z} (hf : MemLp f p volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Finset (d → ℤ)) (a : (d → ℤ) → Z),
      eLpNorm (f - fun x ↦ ∑ n ∈ s, mFourier n x • a n) p volume ≤ ε := by
  classical
  -- Mathlib's monomials `mFourierLp` live in `Lᵖ` of the product of the Haar measures.
  rw [volume_eq_pi_haarAddCircle] at hf ⊢
  set μ : Measure (UnitAddTorus d) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  -- The classes of trigonometric polynomials form a submodule of `Lᵖ(𝕋ᵈ; Z)`.
  let S : Submodule ℂ (Lp Z p μ) :=
    { carrier := {F | ∃ (s : Finset (d → ℤ)) (a : (d → ℤ) → Z),
        F =ᵐ[μ] fun x ↦ ∑ n ∈ s, mFourier n x • a n}
      add_mem' := by
        rintro F G ⟨s₁, a₁, h₁⟩ ⟨s₂, a₂, h₂⟩
        refine ⟨s₁ ∪ s₂, fun n ↦ (if n ∈ s₁ then a₁ n else 0) + if n ∈ s₂ then a₂ n else 0, ?_⟩
        filter_upwards [Lp.coeFn_add F G, h₁, h₂] with x hx hx₁ hx₂
        simp only [hx, Pi.add_apply, hx₁, hx₂, smul_add, Finset.sum_add_distrib, smul_ite,
          smul_zero, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
          Finset.union_inter_cancel_right]
      zero_mem' := ⟨∅, 0, by filter_upwards [Lp.coeFn_zero Z p μ] with x hx; exact hx⟩
      smul_mem' := by
        rintro c F ⟨s, a, h⟩
        refine ⟨s, c • a, ?_⟩
        filter_upwards [Lp.coeFn_smul c F, h] with x hx hx'
        simp only [hx, Pi.smul_apply, hx', Finset.smul_sum, smul_comm c] }
  -- Each elementary tensor `φ c` is a limit of trigonometric polynomials, by the scalar case.
  have hS : S.topologicalClosure = ⊤ := by
    refine top_unique ?_
    rw [← Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top (𝕜 := ℂ) (E := Z) (μ := μ) hp]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      S.isClosed_topologicalClosure
    rintro _ ⟨φ, c, rfl⟩
    let J := (ContinuousLinearMap.toSpanSingleton ℂ c).compLpL p μ
    have hJ (n : d → ℤ) : J (mFourierLp p n) ∈ S := by
      refine ⟨{n}, fun _ ↦ c, ?_⟩
      filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ c).coeFn_compLpL (μ := μ)
        (mFourierLp p n), coeFn_mFourierLp (d := d) p n] with x hx hx'
      rw [hx, hx', Finset.sum_singleton, ContinuousLinearMap.toSpanSingleton_apply]
    have hd := Submodule.dense_iff_topologicalClosure_eq_top.2
      (span_mFourierLp_closure_eq_top (d := d) hp)
    refine hd.induction (fun ψ hψ ↦ S.le_topologicalClosure ?_)
      (S.isClosed_topologicalClosure.preimage J.continuous) φ
    refine Submodule.span_induction (fun _ ⟨n, hn⟩ ↦ hn ▸ hJ n) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simpa using S.add_mem h₁ h₂)
      (fun c' _ _ h ↦ by simpa using S.smul_mem c' h) hψ
  have hf' : hf.toLp f ∈ closure (S : Set (Lp Z p μ)) := by
    rw [← Submodule.topologicalClosure_coe, hS]
    trivial
  obtain ⟨F, ⟨s, a, hF⟩, hdist⟩ := EMetric.mem_closure_iff.1 hf' ε (pos_iff_ne_zero.2 hε)
  refine ⟨s, a, (eLpNorm_congr_ae (hf.coeFn_toLp.symm.sub hF.symm)).trans_le ?_⟩
  rw [← Lp.edist_def]
  exact hdist.le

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
