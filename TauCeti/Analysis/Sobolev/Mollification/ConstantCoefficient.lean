/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

/-!
# Smooth approximation in the graph norms of constant-coefficient operators

Let `A = ∑ⱼ cⱼ ∂^{vⱼ}` be a scalar constant-coefficient differential operator on a
finite-dimensional real normed space `E`: a finite sum of iterated directional derivatives
`∂^{vⱼ} = ∂_{vⱼ 0} ⋯ ∂_{vⱼ (nⱼ - 1)}` with coefficients `cⱼ` in `𝕜 = ℝ` or `ℂ`. For a function
`f : E → X` with values in a Banach space over `𝕜`, a function `g` is the distributional image
`A f` when

`∫ φ • g = ∑ⱼ (-1) ^ nⱼ cⱼ • ∫ (∂^{vⱼ} φ) • f`

for every real smooth compactly supported test function `φ`. Only the combination `A f` is
assumed to be a function; the individual derivatives `∂^{vⱼ} f` need not be.

* `HasCompactSupport.sum_smul_iteratedFDeriv_convolution_left_apply`: mollification turns this
  weak identity into a classical one. For a smooth compactly supported kernel `ρ`,
  `A (ρ ⋆ f) = ρ ⋆ g` at every point.
* `MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_eLpNorm_sum_sub`: for
  `1 ≤ p < ∞`, if `f ∈ Lᵖ(E; X)` and the distributional images `Aᵢ f` of a family of such operators
  lie in `Lᵖ`, then one sequence of smooth compactly supported functions `uₖ` satisfies `uₖ → f` and
  `Aᵢ uₖ → Aᵢ f` in `Lᵖ` for every `i`. The operators of the family, which may be infinite, are
  combinations of one finite list of iterated directional derivatives. The approximants are
  mollifications of `f` multiplied by expanding cutoffs, the `k`-th cutoff chosen so that all
  derivatives of order at most `k` of the mollification are approximated.

Taking the `Aᵢ` to be the partial derivatives through order `k`, a function in the Bochner–Sobolev
space `W^{k,p}(E; X)` is approximated in its graph norm by smooth compactly supported functions.
For the full first derivative this is
`TauCeti.HasWeakFDerivOn.exists_seq_contDiff_hasCompactSupport_tendsto_eLpNorm_sub`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5 (weak derivatives of Bochner functions and their mollification).
* L. C. Evans, *Partial Differential Equations*, Section 5.3.1 (mollification and cutoff).
-/

public section

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution ENNReal NNReal Topology

variable {E X 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] {ι : Type*} [Fintype ι] {n : ι → ℕ}
  {v : ∀ j, Fin (n j) → E} {c : ι → 𝕜} {f g : E → X}

/-- **Mollifying a weak constant-coefficient identity.** Let `g` be the distributional image of a
locally integrable `f` under `∑ⱼ cⱼ ∂^{vⱼ}`, tested against real smooth compactly supported
functions. Then for a smooth compactly supported kernel `ρ`, the classical image of the
mollification `ρ ⋆ f` is the mollification `ρ ⋆ g`, at every point. -/
theorem HasCompactSupport.sum_smul_iteratedFDeriv_convolution_left_apply [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {ρ : E → ℝ} (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ ∞ ρ) (hf : LocallyIntegrable f μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • g x ∂μ =
        ∑ j, ((-1) ^ n j * c j) • ∫ x, iteratedFDeriv ℝ (n j) φ x (v j) • f x ∂μ)
    (x : E) :
    ∑ j, c j • iteratedFDeriv ℝ (n j) (ρ ⋆[lsmul ℝ ℝ, μ] f) x (v j) =
      (ρ ⋆[lsmul ℝ ℝ, μ] g) x := by
  -- Test the weak identity against the reflected translate `ψ y = ρ (x - y)`.
  have hψ : ContDiff ℝ ∞ fun y ↦ ρ (x - y) := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport fun y ↦ ρ (x - y) := hρc.comp_homeomorph (Homeomorph.subLeft x)
  -- Each derivative of `ψ` is that of `ρ` at the reflected point, up to the sign `(-1) ^ m`.
  have hD (m : ℕ) (y : E) (w : Fin m → E) :
      iteratedFDeriv ℝ m (fun y ↦ ρ (x - y)) y w = (-1) ^ m * iteratedFDeriv ℝ m ρ (x - y) w := by
    have h := TauCeti.iteratedFDeriv_comp_const_smul_apply (fun z ↦ ρ (x + z)) (-1 : ℝ) y m
    simp only [neg_one_smul, iteratedFDeriv_comp_add_left, ← sub_eq_add_neg] at h
    simp [h]
  rw [convolution_eq_swap]
  simp only [lsmul_apply]
  rw [hw _ hψ hψc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hρc.iteratedFDeriv_convolution_left_apply (lsmul ℝ ℝ) hρ le_top hf x (v j),
    convolution_eq_swap]
  simp only [lsmul_apply, hD, mul_smul, integral_smul]
  match_scalars
  ring_nf
  simp [pow_mul']

variable [FiniteDimensional ℝ E] {p : ℝ≥0∞}

omit [IsScalarTower ℝ 𝕜 X] in
/-- If all derivatives of order at most `k` of `u k` and `F k` are `1 / (k + 1)`-close in `Lᵖ`,
then every constant-coefficient operator `∑ⱼ cⱼ ∂^{vⱼ}` takes `u k` and `F k` to sequences whose
difference tends to zero in `Lᵖ`. -/
private theorem tendsto_eLpNorm_sum_smul_iteratedFDeriv_sub (hp1 : 1 ≤ p) {u F : ℕ → E → X}
    (hu : ∀ k, ContDiff ℝ ∞ (u k)) (hF : ∀ k, ContDiff ℝ ∞ (F k))
    (hclose : ∀ k, ∀ i ≤ k, eLpNorm (iteratedFDeriv ℝ i (u k) - iteratedFDeriv ℝ i (F k)) p μ ≤
      ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    Tendsto (fun k ↦ eLpNorm ((fun x ↦ ∑ j, c j • iteratedFDeriv ℝ (n j) (u k) x (v j)) -
      fun x ↦ ∑ j, c j • iteratedFDeriv ℝ (n j) (F k) x (v j)) p μ) atTop (𝓝 0) := by
  -- The `j`-th term is controlled by `‖cⱼ‖ ∏ ‖vⱼ i‖` times the `Lᵖ` distance of the derivatives.
  set C : ι → ℝ≥0 := fun j ↦ ‖c j‖₊ * ∏ i, ‖v j i‖₊
  set e : ι → ℕ → ℝ≥0∞ := fun j k ↦
    eLpNorm (iteratedFDeriv ℝ (n j) (u k) - iteratedFDeriv ℝ (n j) (F k)) p μ
  have hcont (w : E → X) (hw : ContDiff ℝ ∞ w) (j : ι) :
      Continuous fun x ↦ c j • iteratedFDeriv ℝ (n j) w x (v j) :=
    ((continuous_eval_const (v j)).comp
      (hw.continuous_iteratedFDeriv (by exact_mod_cast le_top))).const_smul (c j)
  have hterm (j : ι) (k : ℕ) :
      eLpNorm (fun x ↦ c j • iteratedFDeriv ℝ (n j) (u k) x (v j) -
        c j • iteratedFDeriv ℝ (n j) (F k) x (v j)) p μ ≤ C j • e j k := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((hcont _ (hu k) j).sub (hcont _ (hF k) j)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_) p
    rw [Pi.sub_apply, Pi.sub_apply, ← smul_sub, nnNorm_smul, mul_assoc]
    gcongr
    simpa [mul_comm] using
      (iteratedFDeriv ℝ (n j) (u k) x - iteratedFDeriv ℝ (n j) (F k) x).le_opNNNorm (v j)
  have hsum (k : ℕ) :
      eLpNorm ((fun x ↦ ∑ j, c j • iteratedFDeriv ℝ (n j) (u k) x (v j)) -
        fun x ↦ ∑ j, c j • iteratedFDeriv ℝ (n j) (F k) x (v j)) p μ ≤ ∑ j, C j • e j k := by
    have heq : ((fun x ↦ ∑ j, c j • iteratedFDeriv ℝ (n j) (u k) x (v j)) -
        fun x ↦ ∑ j, c j • iteratedFDeriv ℝ (n j) (F k) x (v j)) =
        ∑ j, fun x ↦ c j • iteratedFDeriv ℝ (n j) (u k) x (v j) -
          c j • iteratedFDeriv ℝ (n j) (F k) x (v j) := by
      funext x
      simp [Finset.sum_sub_distrib]
    rw [heq]
    exact (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun j _ ↦ hterm j k)
  -- Each `e j k` is eventually at most `1 / (k + 1)`, once `k ≥ n j`.
  have he (j : ι) : Tendsto (e j) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (n j)] with k hk using hclose k (n j) hk
  have hlim : Tendsto (fun k ↦ ∑ j, C j • e j k) atTop (𝓝 0) := by
    simpa [ENNReal.smul_def] using tendsto_finsetSum Finset.univ fun j _ ↦
      ENNReal.Tendsto.const_mul (he j) (Or.inr ENNReal.coe_ne_top) (a := (C j : ℝ≥0∞))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) hsum

omit [IsScalarTower ℝ 𝕜 X] in
/-- A smooth function with all derivatives in `Lᵖ`, `p < ∞`, has for each `k` a smooth compactly
supported approximant whose derivatives of order at most `k` are `1 / (k + 1)`-close in `Lᵖ`. -/
private theorem exists_contDiff_hasCompactSupport_eLpNorm_iteratedFDeriv_sub_le (hp : p ≠ ⊤)
    {F : E → X} (hF : ContDiff ℝ ∞ F) (hFmem : ∀ i, MemLp (iteratedFDeriv ℝ i F) p μ) (k : ℕ) :
    ∃ w : E → X, (ContDiff ℝ ∞ w ∧ HasCompactSupport w) ∧ ∀ i ≤ k,
      eLpNorm (iteratedFDeriv ℝ i w - iteratedFDeriv ℝ i F) p μ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨h, hh, -, -, hlim⟩ := TauCeti.exists_contDiff_hasCompactSupport_approximation_norm_le
    (m := ⊤) hp hF k le_top fun i _ ↦ hFmem i
  have hpos : (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  obtain ⟨N, hN⟩ := ((Filter.eventually_all_finset (Finset.range (k + 1))).2
    fun i hi ↦ (hlim i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).eventually
      (gt_mem_nhds hpos)).exists
  exact ⟨h N, hh N, fun i hi ↦ (hN i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).le⟩

variable [μ.IsAddHaarMeasure] [CompleteSpace X]

/-- **Smooth approximation in graph norms.** Let `1 ≤ p < ∞` and `f ∈ Lᵖ(E; X)`. Let
`Aᵢ = ∑ⱼ cᵢⱼ ∂^{vⱼ}` be a family of constant-coefficient operators, and suppose that each
distributional image `Aᵢ f` is a function `gᵢ ∈ Lᵖ`. Then a single sequence `uₖ` of smooth
compactly supported functions satisfies `uₖ → f` and `Aᵢ uₖ → gᵢ` in `Lᵖ` for every `i`. -/
theorem MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_eLpNorm_sum_sub
    (hf : MemLp f p μ) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {κ : Type*} {c : κ → ι → 𝕜} {g : κ → E → X}
    (hg : ∀ i, MemLp (g i) p μ)
    (hw : ∀ i, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • g i x ∂μ =
        ∑ j, ((-1) ^ n j * c i j) • ∫ x, iteratedFDeriv ℝ (n j) φ x (v j) • f x ∂μ) :
    ∃ u : ℕ → E → X, (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k)) ∧
      Tendsto (fun k ↦ eLpNorm (u k - f) p μ) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ eLpNorm
        ((fun x ↦ ∑ j, c i j • iteratedFDeriv ℝ (n j) (u k) x (v j)) - g i) p μ) atTop (𝓝 0) := by
  -- Mollify: `F k = ρₖ ⋆ f` for normalized bumps `ρₖ` of radius `1 / (k + 1)`.
  let phi : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hphi : Tendsto (fun k ↦ (phi k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfl : LocallyIntegrable f μ := hf.locallyIntegrable hp1
  set F : ℕ → E → X := fun k ↦ (phi k).normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hF (k : ℕ) : ContDiff ℝ ∞ (F k) :=
    (phi k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (phi k).contDiff_normed hfl
  -- Every derivative of `F k` is the convolution of `f ∈ Lᵖ` with an integrable kernel.
  have hFmem (k i : ℕ) : MemLp (iteratedFDeriv ℝ i (F k)) p μ := by
    have hρ : ContDiff ℝ ∞ ((phi k).normed μ) := (phi k).contDiff_normed
    have hρc := (phi k).hasCompactSupport_normed (μ := μ)
    rw [show F k = f ⋆[(lsmul ℝ ℝ).flip, μ] (phi k).normed μ from (convolution_flip _).symm,
      hρc.iteratedFDeriv_convolution_right _ hfl hρ (by exact_mod_cast le_top),
      ← convolution_flip]
    exact ((hρ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
      |>.integrable_of_hasCompactSupport (hρc.iteratedFDeriv i)).memLp_convolution _ hf hp1
  -- Cut off: for each `k` choose `u k` whose derivatives of order at most `k` are
  -- `1 / (k + 1)`-close to those of `F k` in `Lᵖ`.
  choose u hu hclose using fun k ↦
    exists_contDiff_hasCompactSupport_eLpNorm_iteratedFDeriv_sub_le hp (hF k) (hFmem k) k
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hu' (k : ℕ) : ContDiff ℝ ∞ (u k) := (hu k).1
  refine ⟨u, hu, ?_, fun i ↦ ?_⟩
  · -- Order zero: the identity operator, as a one-term sum.
    have h0 := tendsto_eLpNorm_sum_smul_iteratedFDeriv_sub (ι := Unit) (n := fun _ ↦ 0)
      (v := fun _ ↦ Fin.elim0) (c := fun _ ↦ (1 : ℝ)) hp1 hu' hF hclose
    simp only [Finset.univ_unique, Finset.sum_singleton, iteratedFDeriv_zero_apply, one_smul]
      at h0
    have hlim := TauCeti.tendsto_eLpNorm_normed_convolution_sub hp hphi hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h0.add hlim) (fun _ ↦ zero_le) fun k ↦ ?_
    rw [← sub_add_sub_cancel (u k) (F k) f]
    exact eLpNorm_add_le hp1
  · -- The classical image of `F k` is `ρₖ ⋆ gᵢ`, which tends to `gᵢ`.
    have hAF (k : ℕ) : (fun x ↦ ∑ j, c i j • iteratedFDeriv ℝ (n j) (F k) x (v j)) =
        (phi k).normed μ ⋆[lsmul ℝ ℝ, μ] g i := funext fun x ↦
      (phi k).hasCompactSupport_normed.sum_smul_iteratedFDeriv_convolution_left_apply
        (phi k).contDiff_normed hfl (hw i) x
    have h1 := tendsto_eLpNorm_sum_smul_iteratedFDeriv_sub (c := c i) (v := v) hp1 hu' hF hclose
    have hlim := TauCeti.tendsto_eLpNorm_normed_convolution_sub hp hphi (hg i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add hlim) (fun _ ↦ zero_le) fun k ↦ ?_
    rw [← hAF k, ← sub_add_sub_cancel _
      (fun x ↦ ∑ j, c i j • iteratedFDeriv ℝ (n j) (F k) x (v j)) (g i)]
    exact eLpNorm_add_le hp1
