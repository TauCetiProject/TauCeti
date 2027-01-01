/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.AddCircle.Rescaling
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Absolutely convergent trigonometric series on the torus

Let `c : ℤᵈ → Z` be absolutely summable, with values in a complex Banach space. The trigonometric
series `t ↦ ∑ₙ eₙ(t) cₙ` on the torus `𝕋ᵈ` is then continuous
(`TauCeti.UnitAddTorus.continuous_tsum_mFourier_smul`). A scalar series `∑ₙ b(n) eₙ` is continuous
and lies in every `Lᵖ(𝕋ᵈ)` for arbitrary coefficients `b`, since its sum is `0` unless `b` is
absolutely summable (`TauCeti.UnitAddTorus.continuous_tsum_mul_mFourier`,
`TauCeti.UnitAddTorus.memLp_tsum_mul_mFourier`).

For absolutely summable `c`, the finite partial sums of `∑ₙ eₙ(t) cₙ` converge to it in
`Lᵖ(𝕋ᵈ; Z)` for `1 ≤ p < ∞`, so their `Lᵖ` norms converge
(`TauCeti.UnitAddTorus.tendsto_eLpNorm_sum_mFourier_smul`), and removing its zero mode subtracts
the constant term `c₀` (`UnitAddTorus.tsum_mFourier_smul_ite_eq_sub`). A single mode
`eₙ z` has `Lᵖ` norm `‖z‖` (`TauCeti.UnitAddTorus.eLpNorm_mFourier_smul`), so `z ↦ eₙ z` is a linear
isometry `Z → Lᵖ(𝕋ᵈ; Z)` (`TauCeti.UnitAddTorus.mFourierModeLp`), and `eₙ z` is the scalar monomial
`eₙ` tensored with `z` (`TauCeti.UnitAddTorus.mFourierModeLp_apply`). For conjugate exponents,
pairing a mode with a function evaluates a Fourier coefficient of the function
(`MeasureTheory.Lp.bochnerDualMap_mFourierModeLp_right`,
`TauCeti.UnitAddTorus.bochnerDualMap_mFourierModeLp_left`). A trigonometric polynomial has `Lᵖ`
norm at most the sum of the norms of its coefficients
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
-/

public section

open MeasureTheory Filter UnitAddTorus
open scoped ENNReal Topology

namespace TauCeti.UnitAddTorus

variable {d : Type*} [Fintype d] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {p q : ℝ≥0∞}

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

/-- A scalar trigonometric series `∑ₙ b(n) eₙ` is continuous, with no assumption on `b`: since
`|b(n) eₙ(z)| = |b(n)|`, it converges absolutely and uniformly when `b` is absolutely summable, and
otherwise its sum is `0` at every point. -/
theorem continuous_tsum_mul_mFourier (b : (d → ℤ) → ℂ) :
    Continuous fun z ↦ ∑' n, b n * mFourier n z := by
  by_cases hb : Summable fun n ↦ ‖b n‖
  · exact continuous_tsum (fun n ↦ by fun_prop) hb fun n z ↦ by simp [norm_mFourier_apply]
  · have hz (z : UnitAddTorus d) : ¬ Summable fun n ↦ b n * mFourier n z := fun hs ↦
      hb (by simpa [norm_mFourier_apply] using summable_norm_iff.2 hs)
    exact (continuous_const (y := (0 : ℂ))).congr fun z ↦ (tsum_eq_zero_of_not_summable (hz z)).symm

open scoped TauCeti.UnitAddTorus.Haar in
/-- A scalar trigonometric series `∑ₙ b(n) eₙ` lies in every `Lᵖ(𝕋ᵈ)`, with no assumption on `b`:
it is continuous (`TauCeti.UnitAddTorus.continuous_tsum_mul_mFourier`). -/
theorem memLp_tsum_mul_mFourier (b : (d → ℤ) → ℂ) (p : ℝ≥0∞) :
    MemLp (fun z ↦ ∑' n, b n * mFourier n z) p volume :=
  (continuous_tsum_mul_mFourier b).memLp_of_hasCompactSupport (.of_compactSpace _)

/-- A single Fourier mode with amplitude `z` has `Lᵖ` norm `‖z‖` on the torus. -/
@[simp]
theorem eLpNorm_mFourier_smul (hp : p ≠ 0) (n : d → ℤ) (z : Z) :
    eLpNorm (fun t ↦ mFourier n t • z) p volume = ‖z‖ₑ := by
  rw [eLpNorm_congr_norm_ae (g := fun _ ↦ z) (by fun_prop) aestronglyMeasurable_const
      (.of_forall fun t ↦ by simp [norm_smul, norm_mFourier_apply]),
    eLpNorm_const_of_isProbabilityMeasure z hp]

variable (p) in
/-- The mode `z ↦ (t ↦ eₙ(t) z)` of frequency `n`, as a linear isometry from the coefficient space
`Z` into `Lᵖ(𝕋ᵈ; Z)`, `1 ≤ p ≤ ∞`. -/
noncomputable def mFourierModeLp [Fact (1 ≤ p)] (n : d → ℤ) :
    Z →ₗᵢ[ℂ] Lp Z p (volume : Measure (UnitAddTorus d)) where
  toFun z := ContinuousMap.toLp (E := Z) p volume ℂ ⟨fun t ↦ mFourier n t • z, by fun_prop⟩
  map_add' z w := by
    rw [← map_add]
    exact congrArg _ (ContinuousMap.ext fun t ↦ smul_add _ _ _)
  map_smul' a z := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg _ (ContinuousMap.ext fun t ↦ smul_comm _ _ _)
  norm_map' z := by
    have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def,
      eLpNorm_congr_ae (ContinuousMap.coeFn_toLp volume _), ContinuousMap.coe_mk,
      eLpNorm_mFourier_smul hp, toReal_eNorm]

/-- The mode `eₙ z` in `Lᵖ(𝕋ᵈ; Z)` is represented by `t ↦ eₙ(t) z`. -/
theorem coeFn_mFourierModeLp [Fact (1 ≤ p)] (n : d → ℤ) (z : Z) :
    mFourierModeLp p n z =ᵐ[volume] fun t ↦ mFourier n t • z :=
  ContinuousMap.coeFn_toLp volume _

/-- The mode `eₙ z` in `Lᵖ(𝕋ᵈ; Z)` is the scalar monomial `eₙ` in `Lᵖ(𝕋ᵈ)` tensored with `z`. The
monomial is written as `ContinuousMap.toLp p volume ℂ (mFourier n)`, the formula that defines
Mathlib's `mFourierLp p n`, because `mFourierLp` lives on `Lᵖ` for the product of the Haar measures.
That measure equals the volume used here (`TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`), but
not by definition. -/
theorem mFourierModeLp_apply [Fact (1 ≤ p)] (n : d → ℤ) (z : Z) :
    mFourierModeLp p n z = (ContinuousLinearMap.toSpanSingleton ℂ z).compLp
      (ContinuousMap.toLp (E := ℂ) p volume ℂ (mFourier n)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mFourierModeLp (p := p) n z,
    (ContinuousLinearMap.toSpanSingleton ℂ z).coeFn_compLp
      (ContinuousMap.toLp (E := ℂ) p volume ℂ (mFourier n)),
    ContinuousMap.coeFn_toLp (E := ℂ) (p := p) (𝕜 := ℂ) volume (mFourier n)] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContinuousLinearMap.toSpanSingleton_apply]

/-- The scalar mode of amplitude `c` is the multiple `c • eₙ` of the monomial `eₙ` in `Lᵖ(𝕋ᵈ)`,
written as in `TauCeti.UnitAddTorus.mFourierModeLp_apply`. -/
theorem mFourierModeLp_eq_smul_toLp [Fact (1 ≤ p)] (n : d → ℤ) (c : ℂ) :
    mFourierModeLp p n c = c • ContinuousMap.toLp (E := ℂ) p volume ℂ (mFourier n) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mFourierModeLp (p := p) n c,
    Lp.coeFn_smul c (ContinuousMap.toLp (E := ℂ) p volume ℂ (mFourier n)),
    ContinuousMap.coeFn_toLp (E := ℂ) (p := p) (𝕜 := ℂ) volume (mFourier n)] with t h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, smul_eq_mul, mul_comm]

/-- A finite sum of modes in `Lᵖ(𝕋ᵈ; Z)` is represented by the trigonometric polynomial with the
same frequencies and coefficients. The frequencies `k i` may repeat. -/
theorem _root_.Finset.coeFn_sum_mFourierModeLp [Fact (1 ≤ p)] {ι : Type*} (s : Finset ι)
    (k : ι → d → ℤ) (c : ι → Z) :
    ⇑(∑ i ∈ s, mFourierModeLp p (k i) (c i)) =ᵐ[volume]
      fun t ↦ ∑ i ∈ s, mFourier (k i) t • c i := by
  filter_upwards [Lp.coeFn_finsetSum s fun i ↦ mFourierModeLp p (k i) (c i),
    (ae_ball_iff s.countable_toSet).2 fun i _ ↦ coeFn_mFourierModeLp (p := p) (k i) (c i)]
    with t h₁ h₂
  rw [h₁, Finset.sum_apply]
  exact Finset.sum_congr rfl h₂

/-- The Fourier coefficients of the mode `eₙ z` are `z` at `n` and zero elsewhere. -/
@[simp]
theorem mFourierCoeff_mFourierModeLp [DecidableEq (d → ℤ)] [CompleteSpace Z] [Fact (1 ≤ p)]
    (n : d → ℤ) (z : Z) : mFourierCoeff (mFourierModeLp p n z) = Pi.single n z := by
  rw [mFourierCoeff_congr_ae ((coeFn_mFourierModeLp n z).filter_mono
    (ae_mono volume_eq_pi_haarAddCircle.ge))]
  funext m
  simpa [Pi.single_apply] using mFourierCoeff_sum_mFourier_smul {n} (fun _ ↦ z) m

/-- Pairing `g ∈ L^q(𝕋ᵈ; Z⋆)` with the mode `eₙ z` in `Lᵖ(𝕋ᵈ; Z)`, for conjugate exponents,
evaluates the Fourier coefficient `ĝ(-n)` at `z`. -/
theorem _root_.MeasureTheory.Lp.bochnerDualMap_mFourierModeLp_right [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [q.HolderConjugate p] (g : Lp (StrongDual ℂ Z) q (volume : Measure (UnitAddTorus d)))
    (n : d → ℤ) (z : Z) :
    bochnerDualMap ℂ Z volume p q g (mFourierModeLp p n z) = mFourierCoeff g (-n) z := by
  rw [bochnerDualMap_apply_of_ae_eq .rfl (coeFn_mFourierModeLp n z)]
  simpa using ((ContinuousLinearMap.id ℂ (StrongDual ℂ Z)).finsupp_sum_apply_mFourierCoeff
    ((Lp.memLp g).integrable Fact.out) (Finsupp.single (-n) z)).symm

/-- Pairing the mode `eₙ ξ`, `ξ ∈ Z⋆`, in `L^q(𝕋ᵈ; Z⋆)` with `f ∈ Lᵖ(𝕋ᵈ; Z)`, for conjugate
exponents, evaluates `ξ` at the Fourier coefficient `f̂(-n)`. -/
theorem bochnerDualMap_mFourierModeLp_left [CompleteSpace Z] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [q.HolderConjugate p] (n : d → ℤ) (ξ : StrongDual ℂ Z)
    (f : Lp Z p (volume : Measure (UnitAddTorus d))) :
    bochnerDualMap ℂ Z volume p q (mFourierModeLp q n ξ) f = ξ (mFourierCoeff f (-n)) := by
  rw [bochnerDualMap_apply_of_ae_eq (coeFn_mFourierModeLp n ξ) .rfl]
  simpa using ((ContinuousLinearMap.id ℂ (StrongDual ℂ Z)).flip.finsupp_sum_apply_mFourierCoeff
    ((Lp.memLp f).integrable Fact.out) (Finsupp.single (-n) ξ)).symm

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
