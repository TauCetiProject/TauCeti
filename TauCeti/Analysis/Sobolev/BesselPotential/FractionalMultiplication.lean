/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
public import TauCeti.Analysis.Sobolev.BesselPotential.SupercriticalMultiplication
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.FractionalLeibniz
import TauCeti.Analysis.Sobolev.BesselPotential.Holder
import TauCeti.MeasureTheory.Function.Lp.BilinOfAeEq
import TauCeti.MeasureTheory.Function.Lp.Closed

/-!
# Products in Bessel-potential spaces of real order above `n / p`

Let `E` be a real inner product space of dimension `n`, let `1 < p < ∞` and let `s` be a real
number with `s p > n`. This file proves that the Bessel-potential space `H^{s,p}(E)` is closed
under pointwise products of vector-valued functions: if `F` is a finite-dimensional complex normed
space, `G` is a complex Banach space, `K` is a complex Hilbert space,
`B : F →L[ℂ] G →L[ℂ] K` is complex bilinear, and `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)` are
`Lᵖ` functions, then `x ↦ B (u x) (v x)` is again an `Lᵖ` function in `H^{s,p}(E, K)`
(`TemperedDistribution.MemSobolev.exists_memSobolev_complexBilin`). The product is a bounded
bilinear map `H^{s,p}(E, F) × H^{s,p}(E, G) → H^{s,p}(E, K)`
(`BesselPotentialSpace.complexBilinOfFinrankLtL`), so that

`‖B (u, v)‖_{H^{s,p}} ≤ C ‖u‖_{H^{s,p}} ‖v‖_{H^{s,p}}`.

For `B` the multiplication of `ℂ` this is the algebra property of `H^{s,p}(E)` for every order
`s > n / p`, including the orders `0 < s < 1`, which occur when `p > n`.

## The argument

* **The sup bound.** For `s > n / p` an element `u` of `H^{s,p}` is bounded, with
  `‖u‖_∞ ≤ C ‖u‖_{H^{s,p}}`: it is represented by a bounded Hölder continuous function
  (`BesselPotentialSpace.toCkHolderSpace`).
* **Schwartz functions.** For Schwartz functions `f : E → ℂ` and `g : E → K` the fractional
  Leibniz rule (`TauCeti.exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le`)
  `‖J^s (f g)‖_p ≤ C (‖f‖_∞ ‖J^s g‖_p + ‖J^s f‖_p ‖g‖_∞)` and the sup bound give
  `‖f g‖_{H^{s,p}} ≤ C ‖f‖_{H^{s,p}} ‖g‖_{H^{s,p}}`.
* **Density.** Schwartz functions are dense in `H^{s,p}`
  (`SchwartzMap.denseRange_toBesselPotentialSpaceCLM`). If `fₖ → u` and `gₖ → v`, the bilinear
  bound makes `fₖ gₖ` a Cauchy sequence in `H^{s,p}`. Its limit `w` is the product of `u` and
  `v`, since the pointwise product relation between `Lᵖ` classes is closed
  (`TauCeti.isClosed_setOf_ae_eq_apply_apply`).
* **Bilinear maps.** In a basis `(e_j)` of `F` with coordinates `c_j`,
  `B (u, v) = ∑ⱼ c_j (u) · B (e_j, v)`, a sum of products of scalar functions with `K`-valued
  ones, and each factor stays in `H^{s,p}` (`BesselPotentialSpace.postcomp`).

Boundedness of the product needs no further estimate: an element of `H^{s,p}` is determined by its
`Lᵖ` function (`BesselPotentialSpace.inclusionLp`), and the closed graph theorem applies
(`ContinuousLinearMap.bilinOfAeEq`).

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* L. Grafakos and S. Oh, *The Kato–Ponce inequality*, Comm. Partial Differential Equations **39**
  (2014), 1128–1157.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set Topology TauCeti
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An order `s` with `s p > n`, for an exponent `p ≥ 0`, is positive, so that `H^{s,p}(E, F)`
embeds in `Lᵖ` (`BesselPotentialSpace.inclusionLp`). -/
theorem TauCeti.pos_of_finrank_lt_mul {s p : ℝ} (hp : 0 ≤ p) (hsp : (finrank ℝ E : ℝ) < s * p) :
    0 < s :=
  pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hsp) hp

namespace BesselPotentialSpace

open TemperedDistribution

/-! ### The sup bound and products of Schwartz functions -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The condition `s p > n` as `n / p < s`. -/
private theorem finrank_div_lt {s : ℝ} {p : ℝ≥0} (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) :
    finrank ℝ E / (p : ℝ≥0∞).toReal < s := by
  rwa [ENNReal.coe_toReal, div_lt_iff₀ (zero_lt_one.trans (by exact_mod_cast hp))]

/-- **`H^{s,p} ⊆ L^∞` for `s > n / p`.** The `Lᵖ` function of `u ∈ H^{s,p}(E, F)` is almost
everywhere bounded by a constant times `‖u‖`. -/
private theorem exists_forall_ae_norm_inclusionLp_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s)
    (hsp : finrank ℝ E / p.toReal < s) :
    ∃ C, 0 ≤ C ∧ ∀ u : H^{s, p}(E, F), ∀ᵐ x ∂volume, ‖inclusionLp hs u x‖ ≤ C * ‖u‖ := by
  set α : ℝ≥0 := Real.toNNReal (min (s - finrank ℝ E / p.toReal) (1 / 2))
  have hα0 : 0 < α := Real.toNNReal_pos.2 (lt_min (by linarith) (by norm_num))
  have hα1 : α < 1 := Real.toNNReal_lt_one.2 ((min_le_right _ _).trans_lt (by norm_num))
  have h : ((0 : ℕ) : ℝ) + α ≤ s - finrank ℝ E / p.toReal := by
    rw [Nat.cast_zero, zero_add, Real.coe_toNNReal _ (le_min (by linarith) (by norm_num))]
    exact min_le_left _ _
  set T := toCkHolderSpace F 0 hα0 hα1 h
  refine ⟨‖T‖, norm_nonneg T, fun u ↦ ?_⟩
  -- The `Lᵖ` function of `u` is its continuous representative `T u` almost everywhere.
  have hae : inclusionLp hs u =ᵐ[volume] T u := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
      (T u).contDiff.continuous.locallyIntegrable fun φ ↦ ?_
    rw [toTemperedDistribution_inclusionLp, ← toLpTop_toCkHolderSpace (hα0 := hα0) (hα1 := hα1)
      (h := h) u, BoundedContinuousFunction.toTemperedDistribution_toLpTop_apply,
      CkHolderSpace.coe_toBoundedContinuousFunction]
  filter_upwards [hae] with x hx
  rw [hx]
  exact ((T u).norm_apply_le x).trans (T.le_opNorm u)

/-- The sup norm of a Schwartz function is at most a constant times its `H^{s,p}` norm, for
`s > n / p`. -/
private theorem exists_eLpNorm_top_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s)
    (hsp : finrank ℝ E / p.toReal < s) :
    ∃ A, 0 ≤ A ∧ ∀ f : 𝓢(E, F),
      eLpNorm f ∞ volume ≤ ENNReal.ofReal (A * ‖SchwartzMap.toBesselPotentialSpaceCLM s p f‖) := by
  obtain ⟨A, hA, hAu⟩ := exists_forall_ae_norm_inclusionLp_le (F := F) hs hsp
  refine ⟨A, hA, fun f ↦ ?_⟩
  rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [hAu (SchwartzMap.toBesselPotentialSpaceCLM s p f),
    SchwartzMap.coeFn_toLp f p volume] with x hx hfx
  rwa [inclusionLp_toBesselPotentialSpaceCLM, hfx] at hx

/-- The `H^{s,p}` norm of a Schwartz function is the `Lᵖ` norm of its Bessel potential, as an
extended real number. -/
private theorem eLpNorm_fourierMultiplierCLM_eq_ofReal_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : 𝓢(E, F)) :
    eLpNorm (SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f)
      p volume = ENNReal.ofReal ‖SchwartzMap.toBesselPotentialSpaceCLM s p f‖ := by
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM_eq_eLpNorm]
  exact (ENNReal.ofReal_toReal (SchwartzMap.memLp _ p volume).eLpNorm_ne_top).symm

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Products of Schwartz functions.** For `1 < p < ∞` and `s > n / p`, the `H^{s,p}` norm of the
product of Schwartz functions `f : E → ℂ` and `g : E → K` is at most a constant times the product
of their `H^{s,p}` norms. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le {s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 0 < s)
    (hsp : finrank ℝ E / p.toReal < s) :
    ∃ C, ∀ (f : 𝓢(E, ℂ)) (g : 𝓢(E, K)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s p (SchwartzMap.smulLeftCLM K (f : E → ℂ) g)‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM s p f‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s p g‖) := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le (V := E) (F := K) hs hp
    hp_top
  obtain ⟨A, hA, hAf⟩ := exists_eLpNorm_top_le (E := E) (F := ℂ) hs.le hsp
  obtain ⟨A', hA', hAg⟩ := exists_eLpNorm_top_le (E := E) (F := K) hs.le hsp
  refine ⟨C₀ * (A + A'), fun f g ↦ ?_⟩
  set a := ‖SchwartzMap.toBesselPotentialSpaceCLM s p f‖
  set b := ‖SchwartzMap.toBesselPotentialSpaceCLM s p g‖
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM_eq_eLpNorm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hC₀ f g).trans ?_)
  rw [eLpNorm_fourierMultiplierCLM_eq_ofReal_norm, eLpNorm_fourierMultiplierCLM_eq_ofReal_norm]
  calc (C₀ : ℝ≥0∞) * (eLpNorm f ∞ volume * ENNReal.ofReal b +
        ENNReal.ofReal a * eLpNorm g ∞ volume)
      ≤ (C₀ : ℝ≥0∞) * (ENNReal.ofReal (A * a) * ENNReal.ofReal b +
        ENNReal.ofReal a * ENNReal.ofReal (A' * b)) := by
        gcongr
        exacts [hAf f, hAg g]
    _ = ENNReal.ofReal (C₀ * (A + A') * (a * b)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul C₀.coe_nonneg]
        congr 1
        ring

/-! ### Products of a scalar and a vector-valued function -/

/-- Under a bilinear bound for products of Schwartz functions in `H^{s,p}`, the products
`f n · g n` of Schwartz functions converging in `H^{s,p}` form a Cauchy sequence there. -/
private theorem cauchySeq_toBesselPotentialSpaceCLM_smulLeftCLM {s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {C : ℝ} (hC : ∀ (f : 𝓢(E, ℂ)) (g : 𝓢(E, K)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s p (SchwartzMap.smulLeftCLM K (f : E → ℂ) g)‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM s p f‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s p g‖))
    {f : ℕ → 𝓢(E, ℂ)} {g : ℕ → 𝓢(E, K)} {u : H^{s, p}(E, ℂ)} {v : H^{s, p}(E, K)}
    (hf : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (f n)) atTop (𝓝 u))
    (hg : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (g n)) atTop (𝓝 v)) :
    CauchySeq fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p
      (SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g n)) := by
  set T := SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := K) s p
  -- The products are bilinear in the Schwartz factors.
  have hw (k l : ℕ) : T (SchwartzMap.smulLeftCLM K (f k : E → ℂ) (g k)) -
      T (SchwartzMap.smulLeftCLM K (f l : E → ℂ) (g l)) =
      T (SchwartzMap.smulLeftCLM K (⇑(f k - f l)) (g k)) +
        T (SchwartzMap.smulLeftCLM K (f l : E → ℂ) (g k - g l)) := by
    simp only [← map_sub, ← map_add]
    congr 1
    ext x
    rw [add_apply, sub_apply,
      SchwartzMap.smulLeftCLM_apply_apply (f k - f l).hasTemperateGrowth]
    simp only [SchwartzMap.smulLeftCLM_apply_apply (f k).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (f l).hasTemperateGrowth,
      sub_apply, sub_smul, smul_sub]
    abel
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  set a := fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (f n)
  set b := fun n ↦ T (g n)
  have hlim : Tendsto (fun kl : ℕ × ℕ ↦ C * (‖a kl.1 - a kl.2‖ * ‖b kl.1‖) +
      C * (‖a kl.2‖ * ‖b kl.1 - b kl.2‖)) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    have h₁ := ((hf.comp tendsto_fst).sub (hf.comp tendsto_snd)).norm
    have h₂ := ((hg.comp tendsto_fst).sub (hg.comp tendsto_snd)).norm
    simpa using ((h₁.mul (hg.comp tendsto_fst).norm).const_mul C).add
      (((hf.comp tendsto_snd).norm.mul h₂).const_mul C)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun kl ↦ ?_) hlim
  rw [dist_eq_norm, hw]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [a, b] using hC (f kl.1 - f kl.2) (g kl.1)
  · simpa [a, b] using hC (f kl.2) (g kl.1 - g kl.2)

variable {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- **Products of a scalar and a vector-valued function.** For `1 < p` and `s p > n`, the
pointwise product of `u ∈ H^{s,p}(E, ℂ)` and `v ∈ H^{s,p}(E, K)` is the `Lᵖ` function of an
element of `H^{s,p}(E, K)`. -/
private theorem exists_inclusionLp_ae_eq_smul (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (u : H^{s, p}(E, ℂ)) (v : H^{s, p}(E, K)) :
    ∃ w : H^{s, p}(E, K), inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le w =ᵐ[volume]
      fun x ↦ inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le u x •
        inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le v x := by
  have hs := pos_of_finrank_lt_mul p.coe_nonneg hsp
  obtain ⟨C, hC⟩ := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (E := E) (K := K)
    (p := p) (by exact_mod_cast hp) ENNReal.coe_ne_top hs (finrank_div_lt hp hsp)
  -- Approximate `u` and `v` by Schwartz functions `f n` and `g n`.
  obtain ⟨a, ha_mem, ha⟩ := mem_closure_iff_seq_limit.1
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) s ENNReal.coe_ne_top u)
  obtain ⟨b, hb_mem, hb⟩ := mem_closure_iff_seq_limit.1
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := K) s ENNReal.coe_ne_top v)
  choose f hf using ha_mem
  choose g hg using hb_mem
  obtain rfl : (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (f n)) = a := funext hf
  obtain rfl : (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (g n)) = b := funext hg
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_toBesselPotentialSpaceCLM_smulLeftCLM hC ha hb)
  refine ⟨w, ?_⟩
  -- Pass to the limit in the pointwise product relation, which is closed in `Lᵖ`.
  have hclosed := isClosed_setOf_ae_eq_apply_apply (ν := (volume : Measure E)) (p : ℝ≥0∞) p p
    (B := fun (c : ℂ) (y : K) ↦ c • y) continuous_smul
  refine hclosed.mem_of_tendsto (((inclusionLp hs.le).continuous.tendsto u).comp ha |>.prodMk_nhds
      ((((inclusionLp hs.le).continuous.tendsto v).comp hb).prodMk_nhds
        (((inclusionLp hs.le).continuous.tendsto w).comp hw)))
    (Eventually.of_forall fun n ↦ ?_)
  simp only [mem_ofPred_eq, Function.comp_apply, inclusionLp_toBesselPotentialSpaceCLM]
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g n)) p volume,
    SchwartzMap.coeFn_toLp (f n) p volume, SchwartzMap.coeFn_toLp (g n) p volume]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _)]

/-! ### Products for a complex bilinear map -/

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- **Products for a complex bilinear map.** For `1 < p` and `s p > n`, the pointwise application
of `B : F →L[ℂ] G →L[ℂ] K` to `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)` is the `Lᵖ` function of
an element of `H^{s,p}(E, K)`. In a basis `(e_j)` of `F` with coordinates `c_j` it is the sum of
the products of the scalar functions `c_j u` with the functions `B e_j v`. -/
private theorem exists_inclusionLp_ae_eq_bilin (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F)) (v : H^{s, p}(E, G)) :
    ∃ w : H^{s, p}(E, K), inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le w =ᵐ[volume]
      fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le u x)
        (inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le v x) := by
  have hs := (pos_of_finrank_lt_mul p.coe_nonneg hsp).le
  set b := Module.finBasis ℂ F
  choose w hw using fun j ↦ exists_inclusionLp_ae_eq_smul hp hsp
    (postcomp E s p (b.coord j).toContinuousLinearMap u) (postcomp E s p (B (b j)) v)
  refine ⟨∑ j, w j, ?_⟩
  have hu := fun j ↦ ContinuousLinearMap.coeFn_compLp (b.coord j).toContinuousLinearMap
    (inclusionLp hs u) (μ := volume)
  have hv := fun j ↦ ContinuousLinearMap.coeFn_compLp (B (b j)) (inclusionLp hs v) (μ := volume)
  filter_upwards [coeFn_inclusionLp_sum_ae_eq hs Finset.univ fun j _ ↦ hw j,
    ae_all_iff.2 hu, ae_all_iff.2 hv] with x hx hux hvx
  simp only [inclusionLp_postcomp, hux, hvx] at hx
  rw [hx]
  conv_rhs => rw [← b.sum_repr (inclusionLp hs u x), map_sum, _root_.sum_apply]
  simp

end BesselPotentialSpace

namespace TemperedDistribution

open BesselPotentialSpace

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- **Products in Bessel-potential spaces of real order `s > n / p`.** Let `1 < p` and `s p > n`,
where `n` is the dimension of `E`. Let `B` be a complex bilinear map from a finite-dimensional
complex normed space `F` and a complex Banach space `G` to a complex Hilbert space `K`. For `Lᵖ`
functions `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)`, the function `x ↦ B (u x) (v x)` is an `Lᵖ`
function in `H^{s,p}(E, K)`. -/
theorem MemSobolev.exists_memSobolev_complexBilin (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) {u : Lp F p (volume : Measure E)}
    {v : Lp G p (volume : Measure E)} (hu : MemSobolev s p (u : 𝓢'(E, F)))
    (hv : MemSobolev s p (v : 𝓢'(E, G))) :
    ∃ w : Lp K p (volume : Measure E), (w =ᵐ[volume] fun x ↦ B (u x) (v x)) ∧
      MemSobolev s p (w : 𝓢'(E, K)) := by
  have hs := (pos_of_finrank_lt_mul p.coe_nonneg hsp).le
  obtain ⟨w, hw⟩ := exists_inclusionLp_ae_eq_bilin hp hsp B hu.toBesselPotentialSpace
    hv.toBesselPotentialSpace
  refine ⟨inclusionLp hs w, ?_, memSobolev_inclusionLp hs w⟩
  rwa [(inclusionLp_eq_iff hs).2 hu.toBesselPotentialSpace_toDistr.symm,
    (inclusionLp_eq_iff hs).2 hv.toBesselPotentialSpace_toDistr.symm] at hw

end TemperedDistribution

namespace BesselPotentialSpace

open TemperedDistribution

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

variable (s) in
/-- **Multiplication in Bessel-potential spaces of real order `s > n / p`.** Let `1 < p` and
`s p > n`, where `n` is the dimension of `E`. A complex bilinear map `B : F × G → K`, with `F`
finite-dimensional and `K` a Hilbert space, acts on `H^{s,p}(E, F) × H^{s,p}(E, G)` by pointwise
application, `(u, v) ↦ (x ↦ B (u x) (v x))`, as a bounded complex bilinear map into
`H^{s,p}(E, K)`. It is characterized by
`BesselPotentialSpace.coeFn_inclusionLp_complexBilinOfFinrankLtL` and
`BesselPotentialSpace.eq_complexBilinOfFinrankLtL_iff`. -/
def complexBilinOfFinrankLtL (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) : H^{s, p}(E, F) →L[ℂ] H^{s, p}(E, G) →L[ℂ] H^{s, p}(E, K) :=
  ContinuousLinearMap.bilinOfAeEq B (inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le)
    (inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le)
    (inclusionLp_injective (pos_of_finrank_lt_mul p.coe_nonneg hsp).le)
    (exists_inclusionLp_ae_eq_bilin hp hsp B)

/-- The `Lᵖ` function of the product `complexBilinOfFinrankLtL s hp hsp B u v` is the pointwise
application of `B` to the `Lᵖ` functions of `u` and `v`. -/
theorem coeFn_inclusionLp_complexBilinOfFinrankLtL (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F))
    (v : H^{s, p}(E, G)) :
    inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le
        (complexBilinOfFinrankLtL s hp hsp B u v) =ᵐ[volume]
      fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le u x)
        (inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le v x) :=
  ContinuousLinearMap.coeFn_bilinOfAeEq (hiZ := inclusionLp_injective _)
    (h := exists_inclusionLp_ae_eq_bilin hp hsp B) u v

/-- The product `complexBilinOfFinrankLtL s hp hsp B u v` is the unique element of
`H^{s,p}(E, K)` whose `Lᵖ` function is the pointwise application of `B` to those of `u` and
`v`. -/
theorem eq_complexBilinOfFinrankLtL_iff (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) {u : H^{s, p}(E, F)} {v : H^{s, p}(E, G)} {w : H^{s, p}(E, K)} :
    w = complexBilinOfFinrankLtL s hp hsp B u v ↔
      inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le w =ᵐ[volume]
        fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le u x)
          (inclusionLp (pos_of_finrank_lt_mul p.coe_nonneg hsp).le v x) :=
  ContinuousLinearMap.eq_bilinOfAeEq_iff (hiZ := inclusionLp_injective _)
    (h := exists_inclusionLp_ae_eq_bilin hp hsp B)

/-- Exchanging the factors: the product of `v` and `u` for the flipped map `B.flip` is the product
of `u` and `v` for `B`. -/
theorem complexBilinOfFinrankLtL_flip [FiniteDimensional ℂ G] (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F))
    (v : H^{s, p}(E, G)) :
    complexBilinOfFinrankLtL s hp hsp B.flip v u = complexBilinOfFinrankLtL s hp hsp B u v :=
  (eq_complexBilinOfFinrankLtL_iff hp hsp B).2 <| by
    simpa using coeFn_inclusionLp_complexBilinOfFinrankLtL hp hsp B.flip v u

/-- At an integer order `k`, the product `complexBilinOfFinrankLtL k hp hkp B` is the product
`bilinOfFinrankLtL k hp hkp` of the underlying real bilinear map. -/
theorem complexBilinOfFinrankLtL_natCast [FiniteDimensional ℂ G] {k : ℕ} (hp : 1 < p)
    (hkp : (finrank ℝ E : ℝ) < k * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{k, p}(E, F))
    (v : H^{k, p}(E, G)) :
    complexBilinOfFinrankLtL k hp hkp B u v =
      bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ) u v :=
  ((eq_complexBilinOfFinrankLtL_iff hp hkp B).2 <| by
    simpa using coeFn_inclusionLp_bilinOfFinrankLtL hp hkp (B.bilinearRestrictScalars ℝ) u v).symm

/-- The products of two orders and exponents agree: if `u₀ ∈ H^{s₀,p₀}` and `u₁ ∈ H^{s₁,p₁}` are
the same tempered distribution, and so are `v₀` and `v₁`, then so are the products
`complexBilinOfFinrankLtL s₀ hp₀ hsp₀ B u₀ v₀` and
`complexBilinOfFinrankLtL s₁ hp₁ hsp₁ B u₁ v₁`. -/
theorem toDistr_complexBilinOfFinrankLtL_eq_toDistr_complexBilinOfFinrankLtL {s₀ s₁ : ℝ}
    {p₀ p₁ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))] [Fact (1 ≤ (p₁ : ℝ≥0∞))] (hp₀ : 1 < p₀)
    (hsp₀ : (finrank ℝ E : ℝ) < s₀ * p₀) (hp₁ : 1 < p₁) (hsp₁ : (finrank ℝ E : ℝ) < s₁ * p₁)
    (B : F →L[ℂ] G →L[ℂ] K) {u₀ : H^{s₀, p₀}(E, F)} {u₁ : H^{s₁, p₁}(E, F)}
    {v₀ : H^{s₀, p₀}(E, G)} {v₁ : H^{s₁, p₁}(E, G)} (hu : u₀.toDistr = u₁.toDistr)
    (hv : v₀.toDistr = v₁.toDistr) :
    (complexBilinOfFinrankLtL s₀ hp₀ hsp₀ B u₀ v₀).toDistr =
      (complexBilinOfFinrankLtL s₁ hp₁ hsp₁ B u₁ v₁).toDistr := by
  have hs₀ := (pos_of_finrank_lt_mul p₀.coe_nonneg hsp₀).le
  have hs₁ := (pos_of_finrank_lt_mul p₁.coe_nonneg hsp₁).le
  rw [toDistr_eq_toDistr_iff_inclusionLp_ae_eq hs₀ hs₁] at hu hv ⊢
  filter_upwards [coeFn_inclusionLp_complexBilinOfFinrankLtL hp₀ hsp₀ B u₀ v₀,
    coeFn_inclusionLp_complexBilinOfFinrankLtL hp₁ hsp₁ B u₁ v₁, hu, hv] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

end BesselPotentialSpace
