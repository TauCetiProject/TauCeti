/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.MarginalTangency
public import TauCeti.Probability.Martingale.Difference.Tangency
import TauCeti.Probability.Martingale.Difference.OnCover

/-!
# Predictable transforms of tangent difference sequences

For a finite Lᵖ difference sequence and an adapted copy, conditional exchangeability
of the increment pairs gives a comparison with one UMD factor. Equality of their
conditional marginal laws gives two factors. Both estimates allow predictable scalar
contractions on the copy, including a separate contraction on the common initial value.

Only the original differences need moment and centering hypotheses. We transfer these
by `LpDifferences.of_condIdentDistrib` and realize both sequences as paths using
`LpDifferences.exists_martingaleOnCover_with_initial_value`. In particular the initial
value need not be globally integrable. The coefficient extension
`Filtration.exists_scalarTransform_ae_eq_add_sum_fin` is shared with the deterministic
estimate `CubeBound.eLpNorm_smul_add_sum_smul_le_of_lpDifferences`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {Ω E 𝕜 : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜] [NormedSpace 𝕜 E]
  {F : Filtration ℕ m} {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}
  {d e : Fin n → Ω → E} {x : Ω → E} {a : Ω → 𝕜} {c : Fin n → Ω → 𝕜}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem transfer_comparison {K : ℝ≥0∞} (hd : LpDifferences μ F p d)
    (he : LpDifferences μ F p e) (hp : 1 ≤ p)
    (hx : AEStronglyMeasurable[F 0] x μ)
    (ha : AEStronglyMeasurable[F 0] a μ) (haB : eLpNorm a ∞ μ ≤ 1)
    (hc : ∀ i, AEStronglyMeasurable[F i.val] (c i) μ) (hB : ∀ i, eLpNorm (c i) ∞ μ ≤ 1)
    (hcomp : ∀ {f g : ℕ → Ω → E}, MartingaleOnCover f F μ → MartingaleOnCover g F μ →
      f 0 =ᵐ[μ] g 0 → (∀ i : Fin n, f (i + 1) - f i =ᵐ[μ] d i) →
      (∀ i : Fin n, g (i + 1) - g i =ᵐ[μ] e i) →
      ∀ v : ℕ → Ω → 𝕜, (∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ) →
        (∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) →
        eLpNorm (scalarTransform v g n) p μ ≤ K * eLpNorm (f n) p μ) :
    eLpNorm (fun ω ↦ a ω • x ω + ∑ i, c i ω • e i ω) p μ ≤
      K * eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ := by
  obtain ⟨f, hf, hf₀, hdf, hsum⟩ := hd.exists_martingaleOnCover_with_initial_value hp hx
  obtain ⟨g, hg, hg₀, heg, -⟩ := he.exists_martingaleOnCover_with_initial_value hp hx
  obtain ⟨v, hv, hvB, heq⟩ := F.exists_scalarTransform_ae_eq_add_sum_fin E a c ha haB hc hB
  have ht := hcomp hf hg (hf₀.trans hg₀.symm) hdf heg v hv hvB
  rwa [eLpNorm_congr_ae (heq hg₀ heg), eLpNorm_congr_ae hsum] at ht

/-- Under conditional exchangeability, a predictable contraction of the adapted copy
costs at most the original cube bound. The common initial value is multiplied by an
initially measurable contraction. Taking all coefficients equal to one compares the
two terminal sums. -/
theorem CubeBound.eLpNorm_smul_add_sum_smul_le_of_exchangeable
    (hC : CubeBound 𝕜 E p C) (hd : LpDifferences μ F p d)
    (he : ∀ i, AEStronglyMeasurable[F (i.val + 1)] (e i) μ)
    (hswap : ∀ i, CondIdentDistrib (F i.val)
      (fun ω ↦ (d i ω, e i ω)) (fun ω ↦ (e i ω, d i ω)) μ)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hx : AEStronglyMeasurable[F 0] x μ)
    (ha : AEStronglyMeasurable[F 0] a μ) (haB : eLpNorm a ∞ μ ≤ 1)
    (hc : ∀ i, AEStronglyMeasurable[F i.val] (c i) μ) (hB : ∀ i, eLpNorm (c i) ∞ μ ≤ 1) :
    eLpNorm (fun ω ↦ a ω • x ω + ∑ i, c i ω • e i ω) p μ ≤
      C * eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ := by
  let := hd.sigmaFiniteFiltration
  have he' := hd.of_condIdentDistrib he (fun i ↦ (hswap i).comp measurable_fst)
  refine transfer_comparison hd he' hp hx ha haB hc hB ?_
  intro f g hf hg h₀ hdf heg
  refine hC.eLpNorm_scalarTransform_predictable_le_of_exchangeable_martingaleOnCover
    hf hg n (fun j hj ↦ ?_) h₀ hp hptop
  let i : Fin n := ⟨j, hj⟩
  exact (hswap i).congr ((hdf i).prodMk (heg i)).symm ((heg i).prodMk (hdf i)).symm

-- Transfer the difference hypotheses for the reverse estimate, then use unit coefficients.
private theorem terminal_comparison {K : ℝ≥0∞} (hd : LpDifferences μ F p d)
    (he : ∀ i, AEStronglyMeasurable[F (i.val + 1)] (e i) μ)
    (htan : ∀ i, CondIdentDistrib (F i.val) (d i) (e i) μ)
    (h : LpDifferences μ F p e → (∀ i, AEStronglyMeasurable[F (i.val + 1)] (d i) μ) →
      ∀ (a : Ω → 𝕜) (c : Fin n → Ω → 𝕜),
      AEStronglyMeasurable[F 0] a μ → eLpNorm a ∞ μ ≤ 1 →
      (∀ i, AEStronglyMeasurable[F i.val] (c i) μ) → (∀ i, eLpNorm (c i) ∞ μ ≤ 1) →
      (eLpNorm (fun ω ↦ a ω • x ω + ∑ i, c i ω • e i ω) p μ ≤
        K * eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ) ∧
      (eLpNorm (fun ω ↦ a ω • x ω + ∑ i, c i ω • d i ω) p μ ≤
        K * eLpNorm (fun ω ↦ x ω + ∑ i, e i ω) p μ)) :
    (eLpNorm (fun ω ↦ x ω + ∑ i, e i ω) p μ ≤ K * eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ) ∧
    (eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ ≤ K * eLpNorm (fun ω ↦ x ω + ∑ i, e i ω) p μ) := by
  let := hd.sigmaFiniteFiltration
  have h₁ : eLpNorm (fun _ : Ω ↦ (1 : 𝕜)) ∞ μ ≤ 1 := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (by simp)
  simpa only [one_smul] using h (hd.of_condIdentDistrib he htan)
    (fun i ↦ (lpDifferences_iff.mp hd i).1) (fun _ ↦ 1) (fun _ _ ↦ 1)
    aestronglyMeasurable_const h₁ (fun _ ↦ aestronglyMeasurable_const) (fun _ ↦ h₁)

/-- The two terminal sums of conditionally exchangeable differences control one another
with the same cube bound. The common initial value need only be initially measurable. -/
theorem CubeBound.eLpNorm_add_sum_comparison_of_exchangeable
    (hC : CubeBound 𝕜 E p C) (hd : LpDifferences μ F p d)
    (he : ∀ i, AEStronglyMeasurable[F (i.val + 1)] (e i) μ)
    (hswap : ∀ i, CondIdentDistrib (F i.val)
      (fun ω ↦ (d i ω, e i ω)) (fun ω ↦ (e i ω, d i ω)) μ)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hx : AEStronglyMeasurable[F 0] x μ) :
    (eLpNorm (fun ω ↦ x ω + ∑ i, e i ω) p μ ≤ C * eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ) ∧
    (eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ ≤ C * eLpNorm (fun ω ↦ x ω + ∑ i, e i ω) p μ) := by
  refine terminal_comparison (𝕜 := 𝕜) hd he (fun i ↦ (hswap i).comp measurable_fst) ?_
  intro he' hd' a c ha haB hc hB
  exact ⟨hC.eLpNorm_smul_add_sum_smul_le_of_exchangeable hd he hswap hp hptop hx ha haB hc hB,
    hC.eLpNorm_smul_add_sum_smul_le_of_exchangeable he' hd' (fun i ↦ (hswap i).symm)
      hp hptop hx ha haB hc hB⟩

/-- If only the conditional marginal laws agree, the predictable transform of the
adapted copy satisfies the comparison with the square of the cube bound. -/
theorem CubeBound.eLpNorm_smul_add_sum_smul_le_of_tangent
    (hC : CubeBound 𝕜 E p C) (hd : LpDifferences μ F p d)
    (he : ∀ i, AEStronglyMeasurable[F (i.val + 1)] (e i) μ)
    (htan : ∀ i, CondIdentDistrib (F i.val) (d i) (e i) μ)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hx : AEStronglyMeasurable[F 0] x μ)
    (ha : AEStronglyMeasurable[F 0] a μ) (haB : eLpNorm a ∞ μ ≤ 1)
    (hc : ∀ i, AEStronglyMeasurable[F i.val] (c i) μ) (hB : ∀ i, eLpNorm (c i) ∞ μ ≤ 1) :
    eLpNorm (fun ω ↦ a ω • x ω + ∑ i, c i ω • e i ω) p μ ≤
      C ^ 2 * eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ := by
  let := hd.sigmaFiniteFiltration
  refine transfer_comparison hd (hd.of_condIdentDistrib he htan) hp hx ha haB hc hB ?_
  intro f g hf hg h₀ hdf heg
  refine hC.eLpNorm_scalarTransform_predictable_le_of_tangent_martingaleOnCover
    hf hg n (fun j hj ↦ ?_) h₀ hp hptop
  exact (htan ⟨j, hj⟩).congr (hdf ⟨j, hj⟩).symm (heg ⟨j, hj⟩).symm

/-- If the conditional marginal laws agree, the terminal sums with a common initially
measurable value control one another with the square of the cube bound. -/
theorem CubeBound.eLpNorm_add_sum_comparison_of_tangent
    (hC : CubeBound 𝕜 E p C) (hd : LpDifferences μ F p d)
    (he : ∀ i, AEStronglyMeasurable[F (i.val + 1)] (e i) μ)
    (htan : ∀ i, CondIdentDistrib (F i.val) (d i) (e i) μ)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hx : AEStronglyMeasurable[F 0] x μ) :
    (eLpNorm (fun ω ↦ x ω + ∑ i, e i ω) p μ ≤
      C ^ 2 * eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ) ∧
    (eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ ≤
      C ^ 2 * eLpNorm (fun ω ↦ x ω + ∑ i, e i ω) p μ) := by
  refine terminal_comparison (𝕜 := 𝕜) hd he htan ?_
  intro he' hd' a c ha haB hc hB
  exact ⟨hC.eLpNorm_smul_add_sum_smul_le_of_tangent hd he htan hp hptop hx ha haB hc hB,
    hC.eLpNorm_smul_add_sum_smul_le_of_tangent he' hd' (fun i ↦ (htan i).symm)
      hp hptop hx ha haB hc hB⟩

end TauCeti.UMD
