/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.SupercriticalMultiplication
import TauCeti.Analysis.Sobolev.BesselPotential.FractionalLeibniz
import TauCeti.Analysis.Sobolev.BesselPotential.Holder
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.MeasureTheory.Function.Lp.BilinOfAeEq
import TauCeti.MeasureTheory.Function.Lp.Closed

/-!
# Products in Bessel-potential spaces of real order above `n / p`

Let `E` be a real inner product space of dimension `n`, let `1 < p < ∞` and let `s` be a real
order with `s p > n`, so that `s > 0`. This file proves that the Bessel-potential space
`H^{s,p}(E)` is closed under pointwise products of vector-valued functions: if `F` is a
finite-dimensional complex normed space, `G` a complex Banach space, `K` a complex Hilbert space
and `B : F →L[ℂ] G →L[ℂ] K` is complex bilinear, and `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)`
are `Lᵖ` functions, then `x ↦ B (u x) (v x)` is again an `Lᵖ` function in `H^{s,p}(E, K)`
(`TemperedDistribution.MemSobolev.exists_memSobolev_bilin_of_finrank_lt_mul`). The product is a
bounded bilinear map `H^{s,p}(E, F) × H^{s,p}(E, G) → H^{s,p}(E, K)`
(`BesselPotentialSpace.bilinOfFinrankLtMulL`), so that

`‖B (u, v)‖_{H^{s,p}} ≤ C ‖u‖_{H^{s,p}} ‖v‖_{H^{s,p}}`.

For `B` the multiplication of `ℂ` this is the algebra property of `H^{s,p}(E)`. Every order
`s > n / p` is covered, including the orders `0 < s < 1`, which satisfy `s p > n` only for
`p > n`.

## The argument

Write `J^s` for the Bessel potential, so that `‖u‖_{H^{s,p}} = ‖J^s u‖_p`. For Schwartz functions
`f : E → ℂ` and `g : E → K`, the fractional Leibniz rule
(`TauCeti.exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le`) gives

`‖J^s (f g)‖_p ≤ C (‖f‖_∞ ‖J^s g‖_p + ‖J^s f‖_p ‖g‖_∞)`,

and since `s > n / p` the elements of `H^{s,p}` are essentially bounded, with
`‖f‖_∞ ≤ C ‖f‖_{H^{s,p}}` (`BesselPotentialSpace.exists_eLpNorm_inclusionLp_top_le`). Hence
`‖f g‖_{H^{s,p}} ≤ C ‖f‖_{H^{s,p}} ‖g‖_{H^{s,p}}` on Schwartz functions
(`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le`). Schwartz functions are dense
in `H^{s,p}` for `p < ∞`, so for `u ∈ H^{s,p}(E, ℂ)` and `v ∈ H^{s,p}(E, K)` with Schwartz
approximations `fₙ → u` and `gₙ → v`, the products `fₙ gₙ` form a Cauchy sequence in `H^{s,p}`.
Its limit is `u v`, since the relation `w = u v` almost everywhere is closed in `Lᵖ × Lᵖ × Lᵖ`
(`TauCeti.isClosed_setOf_ae_eq_apply_apply`). A general bilinear `B` reduces to this case through
the coordinates `uᵢ` of `u` in a basis `(bᵢ)` of `F`: `B (u, v) = ∑ᵢ uᵢ B (bᵢ, v)`.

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

open MeasureTheory Filter Module TemperedDistribution Topology
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An order `s` with `s p` above the dimension of `E`, for an exponent `p ≥ 0`, is positive, so
that `H^{s,p}(E, F)` embeds in `Lᵖ` (`BesselPotentialSpace.inclusionLp`). -/
theorem TauCeti.pos_of_finrank_lt_mul {s : ℝ} {p : ℝ≥0} (hsp : (finrank ℝ E : ℝ) < s * p) :
    0 < s :=
  pos_of_mul_pos_left ((finrank ℝ E).cast_nonneg.trans_lt hsp) p.coe_nonneg

namespace SchwartzMap

/-- The `Lᵖ` norm of the Bessel potential `J^s u` of a Schwartz function `u` is its `H^{s,p}`
norm. -/
private theorem eLpNorm_fourierMultiplierCLM_eq_enorm {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : 𝓢(E, H)) :
    eLpNorm (fourierMultiplierCLM H (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) u) p
      volume = ‖toBesselPotentialSpaceCLM s p u‖ₑ := by
  rw [← ofReal_norm, norm_toBesselPotentialSpaceCLM_eq_eLpNorm,
    ENNReal.ofReal_toReal ((SchwartzMap.memLp _ p volume).eLpNorm_ne_top)]

/-- A bound `‖w‖_∞ ≤ C ‖w‖_{H^{s,p}}` on `H^{s,p}` holds in particular for Schwartz functions. -/
private theorem eLpNorm_top_le_of_forall {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) {C : ℝ≥0}
    (hC : ∀ w : H^{s, p}(E, H), eLpNorm (BesselPotentialSpace.inclusionLp hs w) ∞ volume ≤
      C * ‖w‖ₑ) (u : 𝓢(E, H)) :
    eLpNorm u ∞ volume ≤ C * ‖toBesselPotentialSpaceCLM s p u‖ₑ := by
  have h := hC (toBesselPotentialSpaceCLM s p u)
  rwa [BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM,
    eLpNorm_congr_ae (u.coeFn_toLp p volume)] at h

/-- **Products of Schwartz functions in `H^{s,p}`.** Let `1 < p < ∞` and `s > n / p`, where `n`
is the dimension of `E`. There is a constant `C` such that for all Schwartz functions `f : E → ℂ`
and `g : E → K`, with `K` a complex Hilbert space,

`‖f g‖_{H^{s,p}} ≤ C ‖f‖_{H^{s,p}} ‖g‖_{H^{s,p}}`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hsp : finrank ℝ E / p.toReal < s) :
    ∃ C : ℝ≥0, ∀ (f : 𝓢(E, ℂ)) (g : 𝓢(E, K)),
      ‖toBesselPotentialSpaceCLM s p (smulLeftCLM K (f : E → ℂ) g)‖ ≤
        C * (‖toBesselPotentialSpaceCLM s p f‖ * ‖toBesselPotentialSpaceCLM s p g‖) := by
  have hs : 0 < s := (div_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg).trans_lt hsp
  obtain ⟨A, hA⟩ := TauCeti.exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le (V := E) (F := K)
    hs hp hp_top
  obtain ⟨Cf, hCf⟩ := BesselPotentialSpace.exists_eLpNorm_inclusionLp_top_le ℂ hs.le hsp
  obtain ⟨Cg, hCg⟩ := BesselPotentialSpace.exists_eLpNorm_inclusionLp_top_le K hs.le hsp
  refine ⟨A * (Cf + Cg), fun f g ↦ ?_⟩
  -- The Kato–Ponce inequality, with the `L^∞` norms bounded by the `H^{s,p}` norms.
  have he : ‖toBesselPotentialSpaceCLM s p (smulLeftCLM K (f : E → ℂ) g)‖ₑ ≤
      ↑(A * (Cf + Cg)) * (‖toBesselPotentialSpaceCLM s p f‖ₑ *
        ‖toBesselPotentialSpaceCLM s p g‖ₑ) := by
    refine (eLpNorm_fourierMultiplierCLM_eq_enorm _).symm.trans_le ((hA f g).trans ?_)
    rw [eLpNorm_fourierMultiplierCLM_eq_enorm g, eLpNorm_fourierMultiplierCLM_eq_enorm f]
    calc (A : ℝ≥0∞) * (eLpNorm f ∞ volume * ‖toBesselPotentialSpaceCLM s p g‖ₑ +
          ‖toBesselPotentialSpaceCLM s p f‖ₑ * eLpNorm g ∞ volume)
        ≤ A * (Cf * ‖toBesselPotentialSpaceCLM s p f‖ₑ * ‖toBesselPotentialSpaceCLM s p g‖ₑ +
          ‖toBesselPotentialSpaceCLM s p f‖ₑ * (Cg * ‖toBesselPotentialSpaceCLM s p g‖ₑ)) := by
          gcongr
          exacts [eLpNorm_top_le_of_forall hs.le hCf f, eLpNorm_top_le_of_forall hs.le hCg g]
      _ = ↑(A * (Cf + Cg)) * (‖toBesselPotentialSpaceCLM s p f‖ₑ *
            ‖toBesselPotentialSpaceCLM s p g‖ₑ) := by
          push_cast
          ring
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he

end SchwartzMap

namespace BesselPotentialSpace

open TauCeti

variable {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ (p : ℝ≥0∞))] in
/-- The condition `s p > n` in the form `n / p < s` of the Hölder embedding. -/
private theorem finrank_div_toReal_lt (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) :
    finrank ℝ E / (p : ℝ≥0∞).toReal < s := by
  rw [ENNReal.coe_toReal, div_lt_iff₀ (NNReal.coe_pos.2 (zero_lt_one.trans hp))]
  exact hsp

/-- Every element of `H^{s,p}(E, H)` is a limit of Schwartz functions, for `p < ∞`. -/
private theorem exists_tendsto_toBesselPotentialSpaceCLM {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (u : H^{s, p}(E, H)) :
    ∃ f : ℕ → 𝓢(E, H), Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (f n)) atTop
      (𝓝 u) := by
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.1
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s ENNReal.coe_ne_top u)
  choose f hf using ha
  exact ⟨f, by simpa only [hf] using hlim⟩

/-- **Products of a scalar and a vector function in `H^{s,p}`.** For `1 < p` and `s p > n`, the
pointwise product of `u ∈ H^{s,p}(E, ℂ)` and `v ∈ H^{s,p}(E, K)` is the `Lᵖ` function of an
element of `H^{s,p}(E, K)`. -/
private theorem exists_inclusionLp_ae_eq_smul (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (u : H^{s, p}(E, ℂ)) (v : H^{s, p}(E, K)) :
    ∃ w : H^{s, p}(E, K), inclusionLp (pos_of_finrank_lt_mul hsp).le w =ᵐ[volume]
      fun x ↦ inclusionLp (pos_of_finrank_lt_mul hsp).le u x •
        inclusionLp (pos_of_finrank_lt_mul hsp).le v x := by
  set hs := (pos_of_finrank_lt_mul hsp).le
  obtain ⟨C, hC⟩ := SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (K := K)
    (by exact_mod_cast hp) ENNReal.coe_ne_top (finrank_div_toReal_lt hp hsp)
  obtain ⟨f, hf⟩ := exists_tendsto_toBesselPotentialSpaceCLM u
  obtain ⟨g, hg⟩ := exists_tendsto_toBesselPotentialSpaceCLM v
  set a := fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (f n)
  set b := fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (g n)
  set w := fun n ↦
    SchwartzMap.toBesselPotentialSpaceCLM s p (SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g n))
  -- The products `f n g n` form a Cauchy sequence in `H^{s,p}`, by the product bound.
  have hdist (n m : ℕ) : dist (w n) (w m) ≤
      C * (‖a n - a m‖ * ‖b n‖ + ‖a m‖ * ‖b n - b m‖) := by
    have hsub : SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g n) -
        SchwartzMap.smulLeftCLM K (f m : E → ℂ) (g m) =
          SchwartzMap.smulLeftCLM K ((f n - f m : 𝓢(E, ℂ)) : E → ℂ) (g n) +
            SchwartzMap.smulLeftCLM K (f m : E → ℂ) (g n - g m) := by
      rw [FunLike.coe_sub, SchwartzMap.smulLeftCLM_sub (f n).hasTemperateGrowth
        (f m).hasTemperateGrowth, _root_.sub_apply, map_sub]
      abel
    rw [dist_eq_norm, ← map_sub, hsub, map_add, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa [a, b, map_sub] using hC (f n - f m) (g n)
    · simpa [a, b, map_sub] using hC (f m) (g n - g m)
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ h.1) fun n ↦ ⟨(n, n), le_rfl⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ h.2) fun n ↦ ⟨(n, n), le_rfl⟩
  have hw : CauchySeq w := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun nm ↦ hdist nm.1 nm.2) ?_
    simpa using (((((hf.comp hfst).sub (hf.comp hsnd)).norm.mul (hg.comp hfst).norm).add
      ((hf.comp hsnd).norm.mul ((hg.comp hfst).sub (hg.comp hsnd)).norm)).const_mul (C : ℝ))
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hw
  -- In `Lᵖ` the limit is the product of the limits, since the relation is closed.
  refine ⟨w₀, (isClosed_setOf_ae_eq_apply_apply (p : ℝ≥0∞) p p
    (B := fun (c : ℂ) (y : K) ↦ c • y) continuous_smul).mem_of_tendsto
      (((inclusionLp hs).continuous.tendsto u).comp hf |>.prodMk_nhds
        ((((inclusionLp hs).continuous.tendsto v).comp hg).prodMk_nhds
          (((inclusionLp hs).continuous.tendsto w₀).comp hw₀))) (.of_forall fun n ↦ ?_)⟩
  simp only [Function.comp_apply, w, a, b, inclusionLp_toBesselPotentialSpaceCLM]
  filter_upwards [(SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g n)).coeFn_toLp p volume,
    (f n).coeFn_toLp p volume, (g n).coeFn_toLp p volume] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.smulLeftCLM_apply_apply (f n).hasTemperateGrowth]

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- **Products in `H^{s,p}`.** For `1 < p` and `s p > n`, the pointwise product `B (u, v)` of
`u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)` is the `Lᵖ` function of an element of
`H^{s,p}(E, K)`. In a basis `(bᵢ)` of `F` it is `∑ᵢ uᵢ B (bᵢ, v)`, a sum of products of the scalar
coordinates `uᵢ` of `u` with the functions `B (bᵢ, v)`. -/
private theorem exists_inclusionLp_ae_eq_bilin (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F)) (v : H^{s, p}(E, G)) :
    ∃ w : H^{s, p}(E, K), inclusionLp (pos_of_finrank_lt_mul hsp).le w =ᵐ[volume]
      fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul hsp).le u x)
        (inclusionLp (pos_of_finrank_lt_mul hsp).le v x) := by
  set hs := (pos_of_finrank_lt_mul hsp).le
  set b := finBasis ℂ F
  set c : Fin (finrank ℂ F) → F →L[ℂ] ℂ := fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  choose w hw using fun i ↦ exists_inclusionLp_ae_eq_smul hp hsp (postcomp E s p (c i) u)
    (postcomp E s p (B (b i)) v)
  refine ⟨∑ i, w i, ?_⟩
  have hu (i : Fin (finrank ℂ F)) := (c i).coeFn_compLp (inclusionLp hs u)
  have hv (i : Fin (finrank ℂ F)) := (B (b i)).coeFn_compLp (inclusionLp hs v)
  simp only [inclusionLp_postcomp] at hw
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ inclusionLp hs (w i), ae_all_iff.2 hw,
    ae_all_iff.2 hu, ae_all_iff.2 hv] with x h₁ h₂ h₃ h₄
  rw [h₁, Finset.sum_apply]
  calc ∑ i, inclusionLp hs (w i) x = ∑ i, b.repr (inclusionLp hs u x) i • B (b i)
        (inclusionLp hs v x) := Finset.sum_congr rfl fun i _ ↦ by
          rw [h₂ i, h₃ i, h₄ i, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
    _ = B (∑ i, b.repr (inclusionLp hs u x) i • b i) (inclusionLp hs v x) := by
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply]
    _ = B (inclusionLp hs u x) (inclusionLp hs v x) := by rw [b.sum_repr]

end BesselPotentialSpace

namespace TemperedDistribution

open BesselPotentialSpace TauCeti

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- **Products in Bessel-potential spaces of real order `s > n / p`.** Let `1 < p` and `s p > n`,
where `n` is the dimension of `E`. Let `B` be a complex bilinear map from a finite-dimensional
complex normed space `F` and a complex Banach space `G` to a complex Hilbert space `K`. For `Lᵖ`
functions `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)`, the function `x ↦ B (u x) (v x)` is an
`Lᵖ` function in `H^{s,p}(E, K)`. -/
theorem MemSobolev.exists_memSobolev_bilin_of_finrank_lt_mul (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) {u : Lp F p (volume : Measure E)}
    {v : Lp G p (volume : Measure E)} (hu : MemSobolev s p (u : 𝓢'(E, F)))
    (hv : MemSobolev s p (v : 𝓢'(E, G))) :
    ∃ w : Lp K p (volume : Measure E), (w =ᵐ[volume] fun x ↦ B (u x) (v x)) ∧
      MemSobolev s p (w : 𝓢'(E, K)) := by
  set hs := (pos_of_finrank_lt_mul hsp).le
  obtain ⟨w, hw⟩ := exists_inclusionLp_ae_eq_bilin hp hsp B hu.toBesselPotentialSpace
    hv.toBesselPotentialSpace
  refine ⟨inclusionLp hs w, ?_, memSobolev_inclusionLp hs w⟩
  rwa [(inclusionLp_eq_iff hs).2 hu.toBesselPotentialSpace_toDistr.symm,
    (inclusionLp_eq_iff hs).2 hv.toBesselPotentialSpace_toDistr.symm] at hw

end TemperedDistribution

namespace BesselPotentialSpace

open TemperedDistribution TauCeti

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

variable (s) in
/-- **Multiplication in Bessel-potential spaces of real order `s > n / p`.** Let `1 < p` and
`s p > n`, where `n` is the dimension of `E`. A complex bilinear map `B : F × G → K`, with `F`
finite-dimensional and `K` a Hilbert space, acts on `H^{s,p}(E, F) × H^{s,p}(E, G)` by pointwise
application, `(u, v) ↦ (x ↦ B (u x) (v x))`, as a bounded complex bilinear map into
`H^{s,p}(E, K)`. It is characterized by
`BesselPotentialSpace.coeFn_inclusionLp_bilinOfFinrankLtMulL` and
`BesselPotentialSpace.eq_bilinOfFinrankLtMulL_iff`. -/
def bilinOfFinrankLtMulL (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) :
    H^{s, p}(E, F) →L[ℂ] H^{s, p}(E, G) →L[ℂ] H^{s, p}(E, K) :=
  ContinuousLinearMap.bilinOfAeEq B (inclusionLp (pos_of_finrank_lt_mul hsp).le)
    (inclusionLp (pos_of_finrank_lt_mul hsp).le)
    (inclusionLp_injective (pos_of_finrank_lt_mul hsp).le) (exists_inclusionLp_ae_eq_bilin hp hsp B)

/-- The `Lᵖ` function of the product `bilinOfFinrankLtMulL s hp hsp B u v` is the pointwise
application of `B` to the `Lᵖ` functions of `u` and `v`. -/
theorem coeFn_inclusionLp_bilinOfFinrankLtMulL (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F)) (v : H^{s, p}(E, G)) :
    inclusionLp (pos_of_finrank_lt_mul hsp).le (bilinOfFinrankLtMulL s hp hsp B u v) =ᵐ[volume]
      fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul hsp).le u x)
        (inclusionLp (pos_of_finrank_lt_mul hsp).le v x) :=
  ContinuousLinearMap.coeFn_bilinOfAeEq (hiZ := inclusionLp_injective _)
    (h := exists_inclusionLp_ae_eq_bilin hp hsp B) u v

/-- The product `bilinOfFinrankLtMulL s hp hsp B u v` is the unique element of `H^{s,p}(E, K)`
whose `Lᵖ` function is the pointwise application of `B` to those of `u` and `v`. -/
theorem eq_bilinOfFinrankLtMulL_iff (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) {u : H^{s, p}(E, F)} {v : H^{s, p}(E, G)} {w : H^{s, p}(E, K)} :
    w = bilinOfFinrankLtMulL s hp hsp B u v ↔
      inclusionLp (pos_of_finrank_lt_mul hsp).le w =ᵐ[volume]
        fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul hsp).le u x)
          (inclusionLp (pos_of_finrank_lt_mul hsp).le v x) :=
  ContinuousLinearMap.eq_bilinOfAeEq_iff (hiZ := inclusionLp_injective _)
    (h := exists_inclusionLp_ae_eq_bilin hp hsp B)

/-- Exchanging the factors: the product of `v` and `u` for the flipped map `B.flip` is the product
of `u` and `v` for `B`. -/
theorem bilinOfFinrankLtMulL_flip [FiniteDimensional ℂ G] (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F))
    (v : H^{s, p}(E, G)) :
    bilinOfFinrankLtMulL s hp hsp B.flip v u = bilinOfFinrankLtMulL s hp hsp B u v :=
  (eq_bilinOfFinrankLtMulL_iff hp hsp B).2 <| by
    simpa using coeFn_inclusionLp_bilinOfFinrankLtMulL hp hsp B.flip v u

/-- At an integer order `k`, the product `bilinOfFinrankLtMulL k hp hkp B` is the product
`bilinOfFinrankLtL k hp hkp` of the underlying real bilinear map. -/
theorem bilinOfFinrankLtMulL_natCast [FiniteDimensional ℂ G] {k : ℕ} (hp : 1 < p)
    (hkp : (finrank ℝ E : ℝ) < k * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{k, p}(E, F))
    (v : H^{k, p}(E, G)) :
    bilinOfFinrankLtMulL k hp hkp B u v =
      bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ) u v :=
  ((eq_bilinOfFinrankLtMulL_iff hp hkp B).2 <| by
    simpa using coeFn_inclusionLp_bilinOfFinrankLtL hp hkp (B.bilinearRestrictScalars ℝ) u v).symm

/-- The products of two orders and exponents agree: if `u₀ ∈ H^{s₀,p₀}` and `u₁ ∈ H^{s₁,p₁}` are
the same tempered distribution, and so are `v₀` and `v₁`, then so are the products
`bilinOfFinrankLtMulL s₀ hp₀ hsp₀ B u₀ v₀` and `bilinOfFinrankLtMulL s₁ hp₁ hsp₁ B u₁ v₁`. -/
theorem toDistr_bilinOfFinrankLtMulL_eq_toDistr_bilinOfFinrankLtMulL {s₀ s₁ : ℝ}
    {p₀ p₁ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))] [Fact (1 ≤ (p₁ : ℝ≥0∞))] (hp₀ : 1 < p₀)
    (hsp₀ : (finrank ℝ E : ℝ) < s₀ * p₀) (hp₁ : 1 < p₁) (hsp₁ : (finrank ℝ E : ℝ) < s₁ * p₁)
    (B : F →L[ℂ] G →L[ℂ] K) {u₀ : H^{s₀, p₀}(E, F)} {u₁ : H^{s₁, p₁}(E, F)}
    {v₀ : H^{s₀, p₀}(E, G)} {v₁ : H^{s₁, p₁}(E, G)} (hu : u₀.toDistr = u₁.toDistr)
    (hv : v₀.toDistr = v₁.toDistr) :
    (bilinOfFinrankLtMulL s₀ hp₀ hsp₀ B u₀ v₀).toDistr =
      (bilinOfFinrankLtMulL s₁ hp₁ hsp₁ B u₁ v₁).toDistr := by
  rw [toDistr_eq_toDistr_iff_inclusionLp_ae_eq (pos_of_finrank_lt_mul hsp₀).le
    (pos_of_finrank_lt_mul hsp₁).le] at hu hv ⊢
  filter_upwards [coeFn_inclusionLp_bilinOfFinrankLtMulL hp₀ hsp₀ B u₀ v₀,
    coeFn_inclusionLp_bilinOfFinrankLtMulL hp₁ hsp₁ B u₁ v₁, hu, hv] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

end BesselPotentialSpace
