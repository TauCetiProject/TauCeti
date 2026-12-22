/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.InfiniteHaar
public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.MeasureTheory.Integral.Tent
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The archimedean zeta integral of a tent

A small tent at `1` in the Minkowski mixed space, weighted by the infinite component
of a Hecke character, has an entire zeta integral with positive real part on the real axis.
This gives the nonvanishing archimedean factor that can be divided out of the adelic
zeta integral near `s = 1`.

The tent test and the application to Hecke continuation follow the argument of
`New.IsHeckeOfType.exists_analyticAt_one_mul_eulerProd` and the preceding
`exists_radius_tent_integral_ne_zero` in [lsernau/grh-lean, `ContinuationAtOne.lean`][source],
using the archimedean local zeta integrals of Tate's thesis [Tate1950, §2.4–2.5]. grh-lean is
Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted from TauCetiProject/TauCeti#51157 by
sqrt-of-2.

The file also shows that a Mellin-type integral `x ↦ ∫ W |·|^x` over a product with the infinite
ideles, for the idele norm `|·|`, is continuous on `[1, b]` if it converges at the exponents `1` and
`b > 1` (`TauCeti.GlobalNumberFields.continuousOn_integral_mul_ideleNorm_cpow`). This is the
continuity step of `New.Exchange.integral_zetaIntegrand_of_one_le` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where `W` is the cone kernel.

## References

* [Tate1950] J. T. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis,
  Princeton University (1950); reprinted in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), 305–347, §2.4–2.5.

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean
-/

public section

open Complex MeasureTheory NumberField NumberField.mixedEmbedding Set Topology

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "ι∞" => fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x

open scoped Classical in
/-- The archimedean zeta integral on the infinite ideles with the tent
`max (ρ - dist (ι∞ x) 1) 0` and the weight `χ`. The Mellin variable is the complex
exponent of the absolute algebra norm, not of the metric norm on the mixed space. -/
noncomputable def archimedeanTentZetaIntegral (χ : (InfiniteAdeleRing K)ˣ → ℂ) (ρ : ℝ) (s : ℂ) :
    ℂ :=
  ∫ x, (max (ρ - dist (ι∞ x) 1) 0 : ℝ) * χ x * (mixedEmbedding.norm (ι∞ x) : ℂ) ^ s
    ∂infiniteIdeleHaar K

open scoped Classical in
/-- The archimedean zeta integral in mixed-embedding coordinates. -/
theorem archimedeanTentZetaIntegral_def (χ : (InfiniteAdeleRing K)ˣ → ℂ) (ρ : ℝ) (s : ℂ) :
    archimedeanTentZetaIntegral χ ρ s =
      ∫ x, (max (ρ - dist (ι∞ x) 1) 0 : ℝ) * χ x * (mixedEmbedding.norm (ι∞ x) : ℂ) ^ s
        ∂infiniteIdeleHaar K := (rfl)

open scoped Classical in
/-- At a real argument, the zeta integral uses the real power of the absolute algebra norm. -/
theorem archimedeanTentZetaIntegral_ofReal (χ : (InfiniteAdeleRing K)ˣ → ℂ) (ρ s : ℝ) :
    archimedeanTentZetaIntegral χ ρ (s : ℂ) =
      ∫ x, (max (ρ - dist (ι∞ x) 1) 0 : ℝ) * χ x * (mixedEmbedding.norm (ι∞ x) ^ s : ℝ)
        ∂infiniteIdeleHaar K := by
  rw [archimedeanTentZetaIntegral_def]
  exact integral_congr_ae <| .of_forall fun x ↦ by
    simp only [ofReal_cpow (mixedEmbedding.norm_nonneg (ι∞ x))]

open scoped Classical in
/-- The pullback of a sufficiently small closed ball around `1` is compact and the weight
has positive real part throughout it. -/
private theorem exists_tent_ball {χ : (InfiniteAdeleRing K)ˣ → ℂ}
    (hχ : ContinuousAt χ 1) (hχ₁ : 0 < (χ 1).re) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ IsCompact (ι∞ ⁻¹' Metric.closedBall (1 : mixedSpace K) r) ∧
      ∀ x : (InfiniteAdeleRing K)ˣ, dist (ι∞ x) 1 ≤ r → 0 < (χ x).re := by
  have he := isOpenEmbedding_ringEquiv_mixedSpace_units K
  have hU : {x | 0 < (χ x).re} ∈ nhds (1 : (InfiniteAdeleRing K)ˣ) :=
    (continuous_re.continuousAt.comp hχ) (isOpen_Ioi.mem_nhds hχ₁)
  have hI : (ι∞) '' {x | 0 < (χ x).re} ∈ nhds (1 : mixedSpace K) := by
    simpa only [Units.val_one, map_one] using he.isOpenMap.image_mem_nhds hU
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hI
  let r := min R (1 / 2)
  have hr : r < 1 := (min_le_right R (1 / 2)).trans_lt (by norm_num)
  have hsub := (Metric.closedBall_subset_closedBall (min_le_left R (1 / 2))).trans hball
  refine ⟨r, lt_min hR (by norm_num), hr, he.isCompact_preimage' (isCompact_closedBall _ _)
    (hsub.trans (image_subset_range _ _)), fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := hsub hx
  exact he.injective hyx ▸ hy

open scoped Classical in
/-- For sufficiently small widths `ρ`, the archimedean tent gives an absolutely convergent
entire zeta integral. At positive widths its real part is positive at every real exponent.
In particular, one can use two radii `r` and `r / 3` in a theta-sum comparison and divide
by the integral for the smaller radius near `1`. -/
theorem exists_radius_archimedeanTentZetaIntegral {χ : (InfiniteAdeleRing K)ˣ → ℂ}
    (hχ : Continuous χ) (hχ₁ : 0 < (χ 1).re) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ ρ ≤ r,
      (∀ s : ℂ, Integrable (fun x ↦ (max (ρ - dist (ι∞ x) 1) 0 : ℝ) * χ x *
        (mixedEmbedding.norm (ι∞ x) : ℂ) ^ s) (infiniteIdeleHaar K)) ∧
      (∀ s : ℂ, AnalyticAt ℂ (archimedeanTentZetaIntegral χ ρ) s) ∧
      (0 < ρ → ∀ s : ℝ, 0 < (archimedeanTentZetaIntegral χ ρ s).re) := by
  obtain ⟨r, hr, hr₁, hK, hball⟩ := exists_tent_ball hχ.continuousAt hχ₁
  have hι := continuous_ringEquiv_mixedSpace_units K
  have hn := (mixedEmbedding.continuous_norm (K := K)).comp hι
  have hpos := mixedEmbedding_norm_ringEquiv_mixedSpace_units_pos K
  refine ⟨r, hr, hr₁, fun ρ hρ ↦ ?_⟩
  let F : (InfiniteAdeleRing K)ˣ → ℂ := fun x ↦ (max (ρ - dist (ι∞ x) 1) 0 : ℝ) * χ x
  have hF : Continuous F :=
    (continuous_ofReal.comp ((continuous_const.sub (hι.dist continuous_const)).max
      continuous_const)).mul hχ
  have hFs : HasCompactSupport F := .intro hK fun x hx ↦ by
    have hxρ : ι∞ x ∉ Metric.closedBall 1 ρ := fun h ↦ hx (Metric.closedBall_subset_closedBall hρ h)
    simp only [F, max_sub_dist_eq_zero_of_notMem_closedBall hxρ, Complex.ofReal_zero, zero_mul]
  have hcont (s : ℂ) : Continuous (fun x ↦ F x * (mixedEmbedding.norm (ι∞ x) : ℂ) ^ s) :=
    hF.mul ((continuous_ofReal.comp hn).cpow continuous_const fun x ↦
      ofReal_mem_slitPlane.mpr (hpos x))
  have hint (s : ℂ) : Integrable (fun x ↦ F x * (mixedEmbedding.norm (ι∞ x) : ℂ) ^ s)
      (infiniteIdeleHaar K) := (hcont s).integrable_of_hasCompactSupport hFs.mul_right
  have hζ : archimedeanTentZetaIntegral χ ρ = fun z ↦
      ∫ x, F x * (mixedEmbedding.norm (ι∞ x) : ℂ) ^ z ∂infiniteIdeleHaar K :=
    funext fun z ↦ by simpa only [F] using archimedeanTentZetaIntegral_def χ ρ z
  refine ⟨hint, fun s ↦ ?_, fun hρ₀ s ↦ ?_⟩
  · rw [hζ]
    refine Differentiable.analyticAt (fun z ↦ ?_) s
    refine (differentiableOn_integral_mul_cpow (infiniteIdeleHaar K) hpos
      (α := z.re - 1) (fun σ _ ↦ ?_)).differentiableAt ?_
    · simpa only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hpos _), Complex.ofReal_re]
        using (hint (σ : ℂ)).norm
    · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  · rw [congrFun hζ (s : ℂ), ← RCLike.re_to_complex, ← integral_re (hint (s : ℂ))]
    simp only [RCLike.re_to_complex]
    have hre (x : (InfiniteAdeleRing K)ˣ) :
        (F x * (mixedEmbedding.norm (ι∞ x) : ℂ) ^ (s : ℂ)).re =
          max (ρ - dist (ι∞ x) 1) 0 * (χ x).re * mixedEmbedding.norm (ι∞ x) ^ s := by
      rw [← Complex.ofReal_cpow (hpos x).le]
      simp [F, Complex.mul_re]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 1) (continuous_re.comp (hcont s))
      (hint s).re ?_ ?_
    · intro x
      simp only [Pi.zero_apply, hre x]
      by_cases hx : ι∞ x ∈ Metric.closedBall 1 ρ
      · have hχx := hball x ((Metric.mem_closedBall.mp hx).trans hρ)
        positivity [Real.rpow_pos_of_pos (hpos x) s]
      · simp only [max_sub_dist_eq_zero_of_notMem_closedBall hx, zero_mul, le_rfl]
    · rw [hre]
      simpa only [Units.val_one, map_one, dist_self, sub_zero, max_eq_left hρ₀.le,
        Real.one_rpow, mul_one] using (mul_pos hρ₀ hχ₁).ne'

/-- **Continuity of the local integral up to the exponent `1`.** Let `b > 1` be real. If
`W |·|^s` is integrable over `Y₁ × Y₂ × (𝔸_∞^×)` for `s = 1` and for `s = b`, where `|·|` is the
norm of the archimedean idele, then `x ↦ ∫ W |·|^x` is continuous on `[1, b]`. -/
theorem continuousOn_integral_mul_ideleNorm_cpow {Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {m₁ : Measure Y₁} {m₂ : Measure Y₂} {η : Measure (InfiniteAdeleRing K)ˣ}
    {W : Y₁ × Y₂ × (InfiniteAdeleRing K)ˣ → ℂ} {b : ℝ} (hb : 1 < b)
    (hW₁ : Integrable (fun q : Y₁ × Y₂ × (InfiniteAdeleRing K)ˣ ↦
      W q * (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K q.2.2) : NNReal) : ℝ) : ℂ))
      (m₁.prod (m₂.prod η)))
    (hW_b : Integrable (fun q : Y₁ × Y₂ × (InfiniteAdeleRing K)ˣ ↦
      W q * (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K q.2.2) : NNReal) : ℝ) : ℂ) ^ (b : ℂ))
      (m₁.prod (m₂.prod η))) :
    ContinuousOn (fun x : ℝ ↦ ∫ q, W q *
      (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K q.2.2) : NNReal) : ℝ) : ℂ) ^ (x : ℂ)
      ∂m₁.prod (m₂.prod η)) (Set.Icc 1 b) := by
  have h_pos (q : Y₁ × Y₂ × (InfiniteAdeleRing K)ˣ) :
      0 < ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K q.2.2) : NNReal) : ℝ) :=
    coe_ideleNorm_pos _
  simp only [← Complex.ofReal_cpow (h_pos _).le] at hW_b
  refine (continuousOn_integral_mul_cpow_of_integrable h_pos hb
    (by simpa only [Real.rpow_one] using hW₁) hW_b).comp Complex.continuous_ofReal.continuousOn
    fun y hy ↦ ⟨by simpa using hy.1, by simpa using hy.2⟩

end TauCeti.GlobalNumberFields
