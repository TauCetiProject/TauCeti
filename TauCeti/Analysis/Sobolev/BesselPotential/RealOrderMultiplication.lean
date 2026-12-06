/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Holder
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
public import TauCeti.Analysis.Sobolev.BesselPotential.SupercriticalMultiplication
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Group.Cauchy
import TauCeti.Analysis.Sobolev.BesselPotential.FractionalLeibniz
import TauCeti.MeasureTheory.Function.Lp.BilinOfAeEq
import TauCeti.MeasureTheory.Function.Lp.Closed

/-!
# Products in Bessel-potential spaces of real order above `n / p`

Let `E` be a real inner product space of dimension `n`, let `1 < p < ∞` and let `s` be a real
number with `s p > n`. This file proves that the Bessel-potential space `H^{s,p}(E)` is closed
under pointwise products of vector-valued functions: if `F` is a finite-dimensional complex normed
space, `G` a complex Banach space, `K` a complex Hilbert space, `B : F →L[ℂ] G →L[ℂ] K` is complex
bilinear, and `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)` are `Lᵖ` functions, then
`x ↦ B (u x) (v x)` is again an `Lᵖ` function in `H^{s,p}(E, K)`
(`TemperedDistribution.MemSobolev.exists_memSobolev_bilin_of_finrank_lt_mul`). The product is a
bounded bilinear map `H^{s,p}(E, F) × H^{s,p}(E, G) → H^{s,p}(E, K)`
(`BesselPotentialSpace.bilinOfFinrankLtMulL`), so that

`‖B (u, v)‖_{H^{s,p}} ≤ C ‖u‖_{H^{s,p}} ‖v‖_{H^{s,p}}`.

For `B` the multiplication of `ℂ` this is the algebra property of `H^{s,p}(E)` for every order
`s > n / p`, including the orders `0 < s < 1`, which satisfy `s p > n` only when `p > n`.

## The argument

Two estimates for Schwartz functions `f : E → ℂ` and `g : E → K` combine:

* the **fractional Leibniz rule** `‖f g‖_{H^{s,p}} ≤ C (‖f‖_∞ ‖g‖_{H^{s,p}} + ‖f‖_{H^{s,p}} ‖g‖_∞)`,
  valid for every `s > 0` (`TauCeti.exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le`);
* the **Sobolev embedding** `‖f‖_∞ ≤ C ‖f‖_{H^{s,p}}` for `s p > n`
  (`SchwartzMap.exists_eLpNorm_top_le_enorm_toBesselPotentialSpaceCLM`), read off the Hölder
  embedding `BesselPotentialSpace.toCkHolderSpace` at order zero.

Together they bound the product of Schwartz functions bilinearly,
`‖f g‖_{H^{s,p}} ≤ C ‖f‖_{H^{s,p}} ‖g‖_{H^{s,p}}`
(`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le`). Schwartz functions are dense
in `H^{s,p}`, so for `u` and `v` in `H^{s,p}` approximated by Schwartz functions `fₖ` and `gₖ`,
the products `fₖ gₖ` form a Cauchy sequence in `H^{s,p}`
(`CauchySeq.of_norm_sub_le_mul_add_mul`). Its limit `w` lies in `H^{s,p}`, and
since the pointwise product relation is closed in `Lᵖ` (`TauCeti.isClosed_setOf_ae_eq_apply_apply`),
`w` is the product `u v` (`BesselPotentialSpace.exists_inclusionLp_ae_eq_smul`). A bilinear map
`B` is reduced to these scalar products through the coordinates of a basis of `F`, and
boundedness of the product then follows from the closed graph theorem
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

open Filter MeasureTheory Module Set TauCeti
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace Topology

/-! ### Products of Schwartz functions -/

namespace SchwartzMap

variable {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- **The sup norm of a Schwartz function is bounded by its `H^{s,p}` norm** when `s p > n`, where
`n` is the dimension of `E`: there is a constant `C` with `‖u‖_∞ ≤ C ‖u‖_{H^{s,p}}`. -/
theorem exists_eLpNorm_top_le_enorm_toBesselPotentialSpaceCLM
    (hsp : (finrank ℝ E : ℝ) < s * p) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(E, F),
      eLpNorm u ∞ volume ≤ C * ‖toBesselPotentialSpaceCLM s p u‖ₑ := by
  have hp₀ : (0 : ℝ) < p :=
    pos_of_mul_pos_right ((Nat.cast_nonneg _).trans_lt hsp) (pos_of_finrank_lt_mul hsp).le
  have hgap : 0 < s - finrank ℝ E / (p : ℝ≥0∞).toReal := by
    rw [ENNReal.coe_toReal, sub_pos, div_lt_iff₀ hp₀]
    exact hsp
  -- A Hölder exponent `0 < α < 1` with `α ≤ s - n / p`.
  set α : ℝ≥0 := Real.toNNReal (min (s - finrank ℝ E / (p : ℝ≥0∞).toReal) (1 / 2))
  have hα : (α : ℝ) = min (s - finrank ℝ E / (p : ℝ≥0∞).toReal) (1 / 2) :=
    Real.coe_toNNReal _ (le_min hgap.le (by norm_num))
  have hα0 : 0 < α := by
    rw [← NNReal.coe_pos, hα]
    exact lt_min hgap (by norm_num)
  have hα1 : α < 1 := by
    rw [← NNReal.coe_lt_coe, hα, NNReal.coe_one]
    exact (min_le_right _ _).trans_lt (by norm_num)
  have h : ((0 : ℕ) : ℝ) + α ≤ s - finrank ℝ E / (p : ℝ≥0∞).toReal := by
    rw [Nat.cast_zero, zero_add, hα]
    exact min_le_left _ _
  set T := BesselPotentialSpace.toCkHolderSpace F 0 hα0 hα1 h
  refine ⟨‖T‖₊, fun u ↦ ?_⟩
  -- The bounded continuous representative of `u` given by `T` is `u` itself, in `L^∞`.
  have hT : u.toLp ∞ volume = BoundedContinuousFunction.toLpTop volume ℂ
      (T (toBesselPotentialSpaceCLM s p u)).toBoundedContinuousFunction :=
    Lp.toTemperedDistribution_injective (by
      -- The injectivity statement is about `fun f ↦ (f : 𝓢'(E, F))`; reduce its applications.
      beta_reduce
      rw [Lp.toTemperedDistribution_toLp_eq, BesselPotentialSpace.toLpTop_toCkHolderSpace,
        toDistr_toBesselPotentialSpaceCLM])
  calc eLpNorm u ∞ volume = ‖u.toLp ∞ volume‖ₑ := by
        rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_toLp u ∞ volume)]
    _ = ‖(T (toBesselPotentialSpaceCLM s p u)).toBoundedContinuousFunction‖ₑ := by
        rw [hT, ← ofReal_norm, BoundedContinuousFunction.norm_toLpTop, ofReal_norm]
    _ ≤ ‖T (toBesselPotentialSpaceCLM s p u)‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (CkHolderSpace.norm_toBoundedContinuousFunction_le _)
    _ ≤ ‖T‖₊ * ‖toBesselPotentialSpaceCLM s p u‖ₑ := T.le_opENorm _

/-- **Products of Schwartz functions in `H^{s,p}`.** Let `1 < p < ∞` and `s p > n`, where `n` is
the dimension of `E`. There is a constant `C` such that for all Schwartz functions `f : E → ℂ` and
`g : E → K`,

`‖f g‖_{H^{s,p}} ≤ C ‖f‖_{H^{s,p}} ‖g‖_{H^{s,p}}`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) :
    ∃ C : ℝ≥0, ∀ (f : 𝓢(E, ℂ)) (g : 𝓢(E, K)),
      ‖toBesselPotentialSpaceCLM s p (smulLeftCLM K (f : E → ℂ) g)‖ ≤
        C * (‖toBesselPotentialSpaceCLM s p f‖ * ‖toBesselPotentialSpaceCLM s p g‖) := by
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le (V := E) (F := K)
    (pos_of_finrank_lt_mul hsp) (p := p) (by exact_mod_cast hp) ENNReal.coe_ne_top
  obtain ⟨Cf, hCf⟩ := exists_eLpNorm_top_le_enorm_toBesselPotentialSpaceCLM (F := ℂ) hsp
  obtain ⟨Cg, hCg⟩ := exists_eLpNorm_top_le_enorm_toBesselPotentialSpaceCLM (F := K) hsp
  refine ⟨C₁ * (Cf + Cg), fun f g ↦ ?_⟩
  have key : ‖toBesselPotentialSpaceCLM s p (smulLeftCLM K (f : E → ℂ) g)‖ₑ ≤
      ↑(C₁ * (Cf + Cg)) *
        (‖toBesselPotentialSpaceCLM s p f‖ₑ * ‖toBesselPotentialSpaceCLM s p g‖ₑ) := by
    rw [enorm_toBesselPotentialSpaceCLM_eq_eLpNorm]
    refine (hC₁ f g).trans ?_
    rw [← enorm_toBesselPotentialSpaceCLM_eq_eLpNorm,
      ← enorm_toBesselPotentialSpaceCLM_eq_eLpNorm]
    calc (C₁ : ℝ≥0∞) * (eLpNorm f ∞ volume * ‖toBesselPotentialSpaceCLM s p g‖ₑ +
          ‖toBesselPotentialSpaceCLM s p f‖ₑ * eLpNorm g ∞ volume)
        ≤ C₁ * (Cf * ‖toBesselPotentialSpaceCLM s p f‖ₑ * ‖toBesselPotentialSpaceCLM s p g‖ₑ +
          ‖toBesselPotentialSpaceCLM s p f‖ₑ * (Cg * ‖toBesselPotentialSpaceCLM s p g‖ₑ)) := by
          gcongr
          exacts [hCf f, hCg g]
      _ = _ := by
          push_cast
          ring
  have := (ENNReal.toReal_le_toReal (by simp) (by finiteness)).2 key
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add] using this

end SchwartzMap

/-! ### Scalar products in `H^{s,p}` -/

namespace BesselPotentialSpace

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Every element of `H^{s,p}`, `p < ∞`, is a limit of Schwartz functions. -/
private theorem exists_tendsto_toBesselPotentialSpaceCLM {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (u : H^{s, p}(E, F)) :
    ∃ f : ℕ → 𝓢(E, F), Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s p (f n)) atTop
      (𝓝 u) := by
  obtain ⟨x, hx, hxu⟩ := mem_closure_iff_seq_limit.1
    ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := F) (p := p) s
      ENNReal.coe_ne_top).closure_range ▸ mem_univ u)
  choose f hf using hx
  exact ⟨f, by simpa only [hf] using hxu⟩

/-- **Scalar products in `H^{s,p}`.** Let `1 < p < ∞` and `s p > n`, where `n` is the dimension of
`E`. For `u ∈ H^{s,p}(E)` and `v ∈ H^{s,p}(E, K)`, the pointwise product of their `Lᵖ` functions
is the `Lᵖ` function of an element of `H^{s,p}(E, K)`. -/
private theorem exists_inclusionLp_ae_eq_smul (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (u : H^{s, p}(E)) (v : H^{s, p}(E, K)) :
    ∃ w : H^{s, p}(E, K), inclusionLp (pos_of_finrank_lt_mul hsp).le w =ᵐ[volume]
      fun x ↦ inclusionLp (pos_of_finrank_lt_mul hsp).le u x •
        inclusionLp (pos_of_finrank_lt_mul hsp).le v x := by
  have hs := (pos_of_finrank_lt_mul hsp).le
  obtain ⟨C, hC⟩ :=
    SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (K := K) (p := p) hp hsp
  obtain ⟨f, hf⟩ := exists_tendsto_toBesselPotentialSpaceCLM (p := p) u
  obtain ⟨g, hg⟩ := exists_tendsto_toBesselPotentialSpaceCLM (p := p) v
  set J₁ := SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) s p
  set J₂ := SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := K) s p
  -- The products `fₙ gₙ` form a Cauchy sequence in `H^{s,p}`.
  set z : ℕ → H^{s, p}(E, K) := fun n ↦ J₂ (SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g n))
  have hz : CauchySeq z := by
    refine hf.cauchySeq.of_norm_sub_le_mul_add_mul hg.cauchySeq C.coe_nonneg fun m n ↦ ?_
    have hsub : SchwartzMap.smulLeftCLM K (f m : E → ℂ) (g m) -
        SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g n) =
          SchwartzMap.smulLeftCLM K ((f m - f n : 𝓢(E, ℂ)) : E → ℂ) (g m) +
            SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g m - g n) := by
      have hc : ((f m - f n : 𝓢(E, ℂ)) : E → ℂ) = f m - f n := by ext; simp
      rw [hc, SchwartzMap.smulLeftCLM_sub (f m).hasTemperateGrowth
        (f n).hasTemperateGrowth, map_sub, sub_apply]
      abel
    calc ‖z m - z n‖
        = ‖J₂ (SchwartzMap.smulLeftCLM K ((f m - f n : 𝓢(E, ℂ)) : E → ℂ) (g m)) +
            J₂ (SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g m - g n))‖ := by
          simp only [z, ← map_sub, hsub, map_add]
      _ ≤ C * (‖J₁ (f m - f n)‖ * ‖J₂ (g m)‖) + C * (‖J₁ (f n)‖ * ‖J₂ (g m - g n)‖) :=
          (norm_add_le _ _).trans (add_le_add (hC _ _) (hC _ _))
      _ = C * (‖J₁ (f m) - J₁ (f n)‖ * ‖J₂ (g m)‖ + ‖J₁ (f n)‖ * ‖J₂ (g m) - J₂ (g n)‖) := by
          rw [map_sub, map_sub]
          ring
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hz
  refine ⟨w, ?_⟩
  -- The product relation holds for the approximations, and it is closed in `Lᵖ`.
  have hzn (n : ℕ) : inclusionLp hs (z n) =ᵐ[volume]
      fun x ↦ inclusionLp hs (J₁ (f n)) x • inclusionLp hs (J₂ (g n)) x := by
    simp only [z, J₁, J₂, inclusionLp_toBesselPotentialSpaceCLM]
    filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM K (f n : E → ℂ) (g n)) p,
      SchwartzMap.coeFn_toLp (f n) p, SchwartzMap.coeFn_toLp (g n) p] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, SchwartzMap.smulLeftCLM_apply_apply (f n).hasTemperateGrowth]
  exact (isClosed_setOf_ae_eq_apply_apply (p : ℝ≥0∞) p p (B := fun (a : ℂ) (b : K) ↦ a • b)
    continuous_smul).mem_of_tendsto
    ((((inclusionLp hs).continuous.tendsto u).comp hf).prodMk_nhds
      ((((inclusionLp hs).continuous.tendsto v).comp hg).prodMk_nhds
        (((inclusionLp hs).continuous.tendsto w).comp hw)))
    (.of_forall hzn)

end BesselPotentialSpace

/-! ### Bilinear products in `H^{s,p}` -/

namespace TemperedDistribution

open BesselPotentialSpace

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

omit [FiniteDimensional ℂ F] in
/-- Scalar products of `Lᵖ` functions in `H^{s,p}`, for `1 < p` and `s p > n`, lie in
`H^{s,p}`. -/
private theorem MemSobolev.exists_memSobolev_smul_of_finrank_lt_mul (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) {u : Lp ℂ p (volume : Measure E)}
    {v : Lp K p (volume : Measure E)} (hu : MemSobolev s p (u : 𝓢'(E, ℂ)))
    (hv : MemSobolev s p (v : 𝓢'(E, K))) :
    ∃ w : Lp K p (volume : Measure E), (w =ᵐ[volume] fun x ↦ u x • v x) ∧
      MemSobolev s p (w : 𝓢'(E, K)) := by
  have hs := (pos_of_finrank_lt_mul hsp).le
  obtain ⟨w, hw⟩ := exists_inclusionLp_ae_eq_smul hp hsp hu.toBesselPotentialSpace
    hv.toBesselPotentialSpace
  refine ⟨inclusionLp hs w, ?_, memSobolev_inclusionLp hs w⟩
  rwa [(inclusionLp_eq_iff hs).2 hu.toBesselPotentialSpace_toDistr.symm,
    (inclusionLp_eq_iff hs).2 hv.toBesselPotentialSpace_toDistr.symm] at hw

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
  set b := Module.finBasis ℂ F
  -- `B (u x) (v x) = ∑ᵢ (b.coord i (u x)) • B (b i) (v x)`, a sum of scalar products.
  choose w hw hwS using fun i ↦ exists_memSobolev_smul_of_finrank_lt_mul hp hsp
    (hu.compLp (b.coord i).toContinuousLinearMap) (hv.compLp (B (b i)))
  refine ⟨∑ i, w i, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ w, ae_all_iff.2 hw,
      ae_all_iff.2 fun i ↦ (b.coord i).toContinuousLinearMap.coeFn_compLp u,
      ae_all_iff.2 fun i ↦ (B (b i)).coeFn_compLp v] with x h₁ h₂ h₃ h₄
    conv_rhs => rw [← b.sum_repr (u x)]
    simp only [h₁, Finset.sum_apply, h₂, h₃, h₄, map_sum, map_smul,
      FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
  rw [Lp.toTemperedDistribution_sum]
  exact MemSobolev.sum fun i _ ↦ hwS i

end TemperedDistribution

namespace BesselPotentialSpace

open TemperedDistribution

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The products of elements of `H^{s,p}(E, F)` and `H^{s,p}(E, G)` lie in `H^{s,p}(E, K)`, read
through their `Lᵖ` functions. -/
private theorem exists_inclusionLp_ae_eq_bilin (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F)) (v : H^{s, p}(E, G)) :
    ∃ w : H^{s, p}(E, K), inclusionLp (pos_of_finrank_lt_mul hsp).le w =ᵐ[volume]
      fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul hsp).le u x)
        (inclusionLp (pos_of_finrank_lt_mul hsp).le v x) := by
  have hs := (pos_of_finrank_lt_mul hsp).le
  obtain ⟨w, hw, hwS⟩ := (memSobolev_inclusionLp hs u).exists_memSobolev_bilin_of_finrank_lt_mul
    hp hsp B (memSobolev_inclusionLp hs v)
  refine ⟨hwS.toBesselPotentialSpace, ?_⟩
  rw [(inclusionLp_eq_iff hs).2 hwS.toBesselPotentialSpace_toDistr.symm]
  exact hw

variable (s) in
/-- **Multiplication in Bessel-potential spaces of real order `s > n / p`.** Let `1 < p` and
`s p > n`, where `n` is the dimension of `E`. A complex bilinear map `B : F × G → K`, with `F`
finite-dimensional, acts on `H^{s,p}(E, F) × H^{s,p}(E, G)` by pointwise application,
`(u, v) ↦ (x ↦ B (u x) (v x))`, as a bounded complex bilinear map into `H^{s,p}(E, K)`. It is
characterized by `BesselPotentialSpace.coeFn_inclusionLp_bilinOfFinrankLtMulL` and
`BesselPotentialSpace.eq_bilinOfFinrankLtMulL_iff`. -/
def bilinOfFinrankLtMulL (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) : H^{s, p}(E, F) →L[ℂ] H^{s, p}(E, G) →L[ℂ] H^{s, p}(E, K) :=
  ContinuousLinearMap.bilinOfAeEq B (inclusionLp (pos_of_finrank_lt_mul hsp).le)
    (inclusionLp (pos_of_finrank_lt_mul hsp).le)
    (inclusionLp_injective (pos_of_finrank_lt_mul hsp).le)
    (exists_inclusionLp_ae_eq_bilin hp hsp B)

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

/-- Exchanging the factors, when both are finite-dimensional: the product of `v` and `u` for the
flipped map `B.flip` is the product of `u` and `v` for `B`. -/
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
