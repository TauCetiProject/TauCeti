/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Bochner
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
public import TauCeti.Probability.Martingale.Difference.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Haar projections on Bochner spaces

The Haar coefficient maps give continuous linear projections on Banach-valued `Lᵖ` on
the unit interval. Their ranges consist of a scalar Haar function times an arbitrary
vector, so these projections generally have infinite rank. They form a
`TauCeti.ProjectionFamily`, and their finite sums of ranges are dense for `1 ≤ p < ∞`.
For `1 ≤ p < ∞`, the closed span of the cancellative ranges is exactly the space of
mean-zero functions.

These are the projections to which unconditional decomposition criteria can be applied;
their construction and ordered convergence require no UMD assumption. The unnormalized
Haar convention gives the same projections as the normalized convention.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology unitInterval

namespace TauCeti.unitInterval

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] [CompleteSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The `n`-th Banach-valued Haar projection, including the mean at `n = 0`.
For positive `n` it is the difference of the dyadic expectations immediately after
and before splitting the cell numbered `n`. -/
def haarProjection (n : ℕ) : Lp E p (volume : Measure I) →L[𝕜] Lp E p (volume : Measure I) :=
  TauCeti.MeasureTheory.condExpLp 𝕜 (dyadicFiltration (n + 1)) p volume -
    if n = 0 then 0 else TauCeti.MeasureTheory.condExpLp 𝕜 (dyadicFiltration n) p volume

variable {𝕜 E p}

/-- The mean projection is expectation at the initial dyadic level. -/
theorem haarProjection_zero : haarProjection 𝕜 E p 0 =
    TauCeti.MeasureTheory.condExpLp 𝕜 (dyadicFiltration 1) p volume := by
  simp [haarProjection]

/-- A positive Haar projection is the difference of two successive dyadic expectations. -/
theorem haarProjection_of_pos {n : ℕ} (hn : 0 < n) : haarProjection 𝕜 E p n =
    TauCeti.MeasureTheory.condExpLp 𝕜 (dyadicFiltration (n + 1)) p volume -
      TauCeti.MeasureTheory.condExpLp 𝕜 (dyadicFiltration n) p volume := by
  simp [haarProjection, hn.ne']

/-- Haar projections are the differences, including the initial value, of the
dyadic conditional-expectation martingale that splits one parent at a time. -/
theorem haarProjection_ae_eq_jumpDiff_condExp (n : ℕ)
    (f : Lp E p (volume : Measure I)) :
    haarProjection 𝕜 E p n f =ᵐ[volume]
      fun x ↦ jumpDiff (fun j ↦ volume[f | dyadicFiltration (j + 1)]) n x := by
  cases n with
  | zero =>
    simpa only [haarProjection_zero, jumpDiff_zero] using
      (TauCeti.MeasureTheory.condExpLp_ae_eq (𝕜 := 𝕜) f)
  | succ n =>
    rw [haarProjection_of_pos (Nat.succ_pos n), sub_apply]
    simp only [jumpDiff_succ]
    exact Lp.coeFn_sub_ae_eq_of_ae_eq
      (TauCeti.MeasureTheory.condExpLp_ae_eq (𝕜 := 𝕜) f)
      (TauCeti.MeasureTheory.condExpLp_ae_eq (𝕜 := 𝕜) f)

/-- The Haar projection is represented by the Haar function times its vector coefficient. -/
theorem haarProjection_ae_eq (n : ℕ) (f : Lp E p (volume : Measure I)) :
    haarProjection 𝕜 E p n f =ᵐ[volume] fun x ↦ haarFun n x • haarCoeff f n := by
  have hf := (Lp.memLp f).integrable Fact.out
  have hs (N : ℕ) (hN : 0 < N) :
      TauCeti.MeasureTheory.condExpLp 𝕜 (dyadicFiltration N) p volume f =ᵐ[volume]
        fun x ↦ ∑ k ∈ Finset.range N, haarFun k x • haarCoeff f k :=
    TauCeti.MeasureTheory.condExpLp_ae_eq f |>.trans
      (sum_range_haarFun_smul_haarCoeff_ae_eq_condExp hf hN).symm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [haarProjection_zero] using hs 1 one_pos
  · rw [haarProjection_of_pos hn, sub_apply]
    filter_upwards [Lp.coeFn_sub
      (TauCeti.MeasureTheory.condExpLp 𝕜 (dyadicFiltration (n + 1)) p volume f)
      (TauCeti.MeasureTheory.condExpLp 𝕜 (dyadicFiltration n) p volume f),
      hs (n + 1) (by omega), hs n hn] with x hx h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂, Finset.sum_range_succ] at hx
    simpa using hx

/-- Applying a Haar coefficient to a projected function retains exactly its own coordinate. -/
@[simp]
theorem haarCoeff_haarProjection (n m : ℕ) (f : Lp E p (volume : Measure I)) :
    haarCoeff (haarProjection 𝕜 E p m f) n = if n = m then haarCoeff f m else 0 := by
  rw [haarCoeff_congr_ae (haarProjection_ae_eq (𝕜 := 𝕜) m f)]
  exact haarCoeff_haarFun_smul n m _

/-- Distinct Haar projections annihilate one another; each is idempotent. -/
@[simp]
theorem haarProjection_haarProjection (n m : ℕ) (f : Lp E p (volume : Measure I)) :
    haarProjection 𝕜 E p n (haarProjection 𝕜 E p m f) =
      if n = m then haarProjection 𝕜 E p n f else 0 := by
  apply Lp.ext
  filter_upwards [haarProjection_ae_eq (𝕜 := 𝕜) n (haarProjection 𝕜 E p m f),
    haarProjection_ae_eq (𝕜 := 𝕜) m f, Lp.coeFn_zero E p volume] with x hx hy hz
  by_cases h : n = m
  · subst m
    simp only [haarCoeff_haarProjection, ite_true] at hx
    simpa only [ite_true] using hx.trans hy.symm
  · simpa [h, hz] using hx

variable (𝕜 E p)

/-- The Haar projections, of arbitrary rank, as an orthogonal projection family. -/
def haarProjectionFamily : ProjectionFamily ℕ 𝕜 (Lp E p (volume : Measure I)) where
  component := haarProjection 𝕜 E p
  orthogonal := OrthogonalIdempotents.iff_mul_eq.mpr fun n m ↦ by
    apply ContinuousLinearMap.ext
    intro f
    by_cases h : n = m
    · subst m
      simpa only [mul_apply_eq_comp, ite_true] using
        haarProjection_haarProjection (𝕜 := 𝕜) n n f
    · simpa only [mul_apply_eq_comp, ite_eq_right h, zero_apply] using
        haarProjection_haarProjection (𝕜 := 𝕜) n m f

variable {𝕜 E p}

/-- The components of the Haar family are the individual Haar projections. -/
@[simp]
theorem haarProjectionFamily_component (n : ℕ) :
    (haarProjectionFamily 𝕜 E p).component n = haarProjection 𝕜 E p n := (rfl)

/-- A finite Haar projection sum is represented by the corresponding coefficient sum. -/
theorem haarProjectionFamily_partialSum_ae_eq (s : Finset ℕ)
    (f : Lp E p (volume : Measure I)) :
    (haarProjectionFamily 𝕜 E p).partialSum s f =ᵐ[volume]
      fun x ↦ ∑ n ∈ s, haarFun n x • haarCoeff f n := by
  rw [ProjectionFamily.partialSum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum s
    (fun n ↦ (haarProjectionFamily 𝕜 E p).component n f),
    ae_all_iff.mpr (fun n ↦ haarProjection_ae_eq (𝕜 := 𝕜) n f)] with x hx h
  exact hx.trans (Finset.sum_congr rfl fun n _ ↦ h n)

/-- A finite scalar-weighted Haar projection sum is represented by the corresponding
weighted coefficient sum. The scalar coefficients are arbitrary. -/
theorem haarProjectionFamily_sum_smul_component_ae_eq (s : Finset ℕ)
    (f : Lp E p (volume : Measure I)) (a : ℕ → 𝕜) :
    (∑ k ∈ s, a k • (haarProjectionFamily 𝕜 E p).component k f) =ᵐ[volume]
      fun x ↦ ∑ k ∈ s, haarFun k x • a k • haarCoeff f k := by
  refine (Lp.coeFn_fun_finsetSum s _).trans ?_
  filter_upwards [ae_all_iff.mpr fun k ↦
    Lp.coeFn_smul_ae_eq_of_ae_eq (a k) (haarProjection_ae_eq (𝕜 := 𝕜) k f)] with x hx
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa only [Pi.smul_apply, haarProjectionFamily_component,
      smul_comm (a k) (_ : ℝ)] using hx k

/-- Ordered Haar projection sums, including the mean component, are contractive
in Bochner `Lᵖ` for `p ≥ 1`. -/
theorem norm_haarProjectionFamily_partialSum_range_le
    (f : Lp E p (volume : Measure I)) (n : ℕ) :
    ‖(haarProjectionFamily 𝕜 E p).partialSum (Finset.range n) f‖ ≤ ‖f‖ := by
  have hb := eLpNorm_sum_range_haarFun_smul_haarCoeff_le Fact.out (Lp.memLp f) n
  rw [← eLpNorm_congr_ae
    (haarProjectionFamily_partialSum_ae_eq (𝕜 := 𝕜) (Finset.range n) f)] at hb
  simpa only [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hb

/-- Ordered finite sums of the Haar projections converge strongly to the identity,
including at exponent one. -/
theorem tendsto_haarProjectionFamily_partialSum_range (hp : p ≠ ∞)
    (f : Lp E p (volume : Measure I)) :
    Tendsto (fun N ↦ (haarProjectionFamily 𝕜 E p).partialSum (Finset.range N) f)
      atTop (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sum_range_haarFun_smul_haarCoeff Fact.out hp (Lp.memLp f)).congr
    fun N ↦ ?_
  exact eLpNorm_congr_ae
    ((haarProjectionFamily_partialSum_ae_eq (Finset.range N) f).symm.sub .rfl)

/-- The finite sums of Banach-valued Haar ranges are dense for every finite `p ≥ 1`. -/
theorem dense_haarProjectionFamily_finiteSumsOfRanges (hp : p ≠ ∞) :
    Dense (haarProjectionFamily 𝕜 E p).finiteSumsOfRanges := by
  intro f
  exact mem_closure_of_tendsto (tendsto_haarProjectionFamily_partialSum_range hp f)
    (.of_forall fun N ↦ (haarProjectionFamily 𝕜 E p).partialSum_mem_finiteSumsOfRanges _ f)

/-- The range of an individual Haar projection consists exactly of the multiples of its
scalar Haar function by vectors of the fibre. -/
theorem mem_range_haarProjection_iff (n : ℕ) (f : Lp E p (volume : Measure I)) :
    f ∈ LinearMap.range (haarProjection 𝕜 E p n).toLinearMap ↔
      ∃ z : E, f =ᵐ[volume] fun x ↦ haarFun n x • z := by
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨haarCoeff g n, haarProjection_ae_eq n g⟩
  · rintro ⟨z, hz⟩
    refine ⟨f, Lp.ext ?_⟩
    have hc : haarCoeff f n = z := by
      rw [haarCoeff_congr_ae hz, haarCoeff_haarFun_smul, ite_eq_left rfl]
    exact ((haarProjection_ae_eq (𝕜 := 𝕜) n f).trans
      (.of_forall fun x ↦ by rw [hc])).trans hz.symm

/-- The kernel of the constant Haar projection consists exactly of mean-zero functions. -/
theorem haarProjection_zero_eq_zero_iff (f : Lp E p (volume : Measure I)) :
    haarProjection 𝕜 E p 0 f = 0 ↔ ∫ x, f x = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero, (haarProjection_ae_eq (𝕜 := 𝕜) 0 f).congr_left]
  simp only [haarFun_zero, Pi.one_apply, one_smul, haarCoeff_zero, Pi.zero_apply,
    Filter.EventuallyEq, Filter.eventually_const]

/-- The closed span of the cancellative Haar ranges is the kernel of the mean projection.
Together with `haarProjection_zero_eq_zero_iff`, this identifies that span with the
mean-zero subspace, without assuming unconditional convergence. -/
theorem topologicalClosure_iSup_range_haarProjection_pos (hp : p ≠ ∞) :
    (⨆ n : ℕ+, LinearMap.range (haarProjection 𝕜 E p n).toLinearMap).topologicalClosure =
      LinearMap.ker (haarProjection 𝕜 E p 0).toLinearMap := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (haarProjection 𝕜 E p 0).isClosed_ker
    refine iSup_le fun n f hf ↦ ?_
    obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp hf
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    simpa only [ite_eq_right (Nat.ne_of_lt n.pos)] using
      haarProjection_haarProjection (𝕜 := 𝕜) 0 n g
  · intro f hf
    have hzero : haarProjection 𝕜 E p 0 f = 0 := by
      simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hf
    apply mem_closure_of_tendsto
      (tendsto_haarProjectionFamily_partialSum_range (𝕜 := 𝕜) hp f)
    apply Filter.Eventually.of_forall
    intro N
    rw [(haarProjectionFamily 𝕜 E p).partialSum_apply]
    apply Submodule.sum_mem
    intro n _
    rw [haarProjectionFamily_component (𝕜 := 𝕜)]
    by_cases hn : n = 0
    · rw [hn, hzero]
      exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem (⟨n, Nat.pos_of_ne_zero hn⟩ : ℕ+)
        (LinearMap.mem_range_self (haarProjection 𝕜 E p n).toLinearMap f)

end TauCeti.unitInterval
