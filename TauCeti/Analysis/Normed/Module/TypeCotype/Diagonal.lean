/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteTest
import TauCeti.Analysis.Normed.Module.TypeCotype.Coefficients
import TauCeti.Analysis.Normed.Module.TypeCotype.Moment
import TauCeti.Analysis.Normed.Module.TypeCotype.NearExtremizer
import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.RandomSums.Gaussian.Maximum
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.MomentBound.Rademacher
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Diagonal products of two Gaussian families

For a tuple `x₁, …, xₙ` in a normed space `E` and two independent families `(gᵢ)` and `(g'ᵢ)`
of independent standard Gaussian coefficients, compare the diagonal product sum
`‖∑ gᵢ g'ᵢ xᵢ‖₂` with the Gaussian sum `G₂(x) = ‖∑ gᵢ xᵢ‖₂`. The diagonal sum is the double
random norm `MeasureTheory.Measure.doubleNorm g 2` of the diagonal array with entries `xᵢ`
(`MeasureTheory.Measure.doubleNorm_diagonal`). Finite cotype gives a uniform estimate
`‖∑ gᵢ g'ᵢ xᵢ‖₂ ≤ C G₂(x)`, and conversely such an estimate gives a strict gain over `√N` in the
cotype-two constant at some length `N`. Over `ℝ` the finite test for cotype turns this gain back
into finite cotype, so there the estimate characterizes finite cotype.

*Sufficiency.* Fresh unit coefficients `uᵢ` do not change the law of the independent symmetric
products `gᵢ g'ᵢ`. Conditioning on the products turns the diagonal sum into a random sum with
function coefficients `gᵢ g'ᵢ` and unit coefficients, which finite cotype controls through the
Lorentz-space estimate `TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le`. Kahane's inequality for
the unit law and the comparison of unit with Gaussian sums finish the bound
(`TauCeti.TypeCotype.eLpNorm_one_mul_doubleNorm_diagonal_le`).

*Necessity.* On an almost isometric copy of `ℓ∞_N`, the diagonal sum is at least the expected
largest product modulus `E maxᵢ |gᵢ g'ᵢ|`, which grows like `log N`, while the Gaussian sum is
at most the `L²` norm of `maxᵢ |gᵢ|`, which grows like `√(log N)`
(`TauCeti.TypeCotype.ofReal_log_card_div_le_mul_of_doubleNorm_diagonal_le`). Hence uniform copies of
the finite supremum spaces exclude the estimate
(`TauCeti.TypeCotype.not_exists_doubleNorm_diagonal_le`). Without a strict gain over `√N` in
the cotype-two constant at any length, the near-extremizer lemma produces such copies
(`TauCeti.TypeCotype.exists_cotypeAt_lt_sqrt_of_doubleNorm_diagonal_le`).

## Main results

* `TauCeti.TypeCotype.eLpNorm_one_mul_doubleNorm_diagonal_le`: for a unit law `u`, a symmetric
  law `g`, cotype `q ≥ 2` with constant `C` and a Kahane multiplier `K` from moment two to
  moment `q`,
  `‖ξ‖₁ ‖∑ ξᵢ ξ'ᵢ xᵢ‖₂ ≤ q ^ (1 / q) L(q, r) C K ‖ξ‖_r² ‖∑ ξᵢ xᵢ‖₂` for every `r > q`.
* `TauCeti.TypeCotype.not_exists_doubleNorm_diagonal_le`: a space containing the finite
  supremum spaces uniformly admits no estimate of diagonal Gaussian products by Gaussian sums.
* `TauCeti.TypeCotype.exists_cot_rademacherMeasure_lt_top_iff_exists_doubleNorm_diagonal_le`:
  over `ℝ`, finite Rademacher cotype is equivalent to the uniform estimate
  `‖∑ gᵢ g'ᵢ xᵢ‖₂ ≤ C G₂(x)`.
* `TauCeti.TypeCotype.exists_doubleNorm_diagonal_le_of_cot_lt_top_complex`: over `ℂ`,
  finite cotype for complex phases gives the uniform estimate.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
* G. Pisier, *Factorization of operators through `L_{p∞}` or `L_{p1}` and non-commutative
  generalizations*, Math. Ann. 276 (1986), 105–136.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

/-- The diagonal double random norm, realized on the product of the laws of the coordinate
pairs `(ξᵢ, ξ'ᵢ)`. -/
private theorem doubleNorm_diagonal_eq_eLpNorm_pi (ν : Measure 𝕜) [SigmaFinite ν]
    (s : ℝ≥0∞) (x : ι → E) :
    doubleNorm ν s (fun ij : ι × ι ↦ Matrix.diagonal x ij.1 ij.2) =
      eLpNorm (fun w : ι → 𝕜 × 𝕜 ↦ ∑ i, ((w i).1 * (w i).2) • x i) s
        (Measure.pi fun _ : ι ↦ ν.prod ν) := by
  rw [doubleNorm_diagonal, ← eLpNorm_comp_measurePreserving
    ((by fun_prop : Continuous fun z : (ι → 𝕜) × (ι → 𝕜) ↦ ∑ i, (z.1 i * z.2 i) • x i)
      |>.aestronglyMeasurable)
    (measurePreserving_arrowProdEquivProdArrow 𝕜 𝕜 ι (fun _ ↦ ν) (fun _ ↦ ν))]
  -- The equivalence sends `w` to its coordinate functions `(fun i ↦ (w i).1, fun i ↦ (w i).2)`.
  rfl

/-! ### Sufficiency of finite cotype -/

section Sufficiency

variable {u g : Measure 𝕜} [IsProbabilityMeasure u]

/-- Given the products `ξᵢ ξ'ᵢ`, fresh unit coefficients do not change the diagonal sum: its norm
is the norm of the unit random norms of the tuple `(ξᵢ ξ'ᵢ xᵢ)ᵢ`. -/
private theorem doubleNorm_diagonal_eq_eLpNorm_lawNorm [IsProbabilityMeasure g] (hu : IsUnitLaw u)
    (hg : SymmetricLaw 𝕜 id g) (s : ℝ≥0∞) (x : ι → E) :
    doubleNorm g s (fun ij : ι × ι ↦ Matrix.diagonal x ij.1 ij.2) =
      eLpNorm (fun w : ι → 𝕜 × 𝕜 ↦ lawNorm u s (fun i ↦ ((w i).1 * (w i).2) • x i)) s
        (Measure.pi fun _ : ι ↦ g.prod g) := by
  borelize E
  rw [doubleNorm_diagonal_eq_eLpNorm_pi]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · simp [lawNorm_of_isEmpty]
  set h : ι → 𝕜 × 𝕜 → E := fun i p ↦ (p.1 * p.2) • x i
  have hh (i : ι) : Measurable (h i) := by fun_prop
  -- The summands are independent, and each is symmetric since `ξᵢ` is.
  have hind : iIndepFun (fun i (w : ι → 𝕜 × 𝕜) ↦ h i (w i)) (Measure.pi fun _ ↦ g.prod g) :=
    iIndepFun_pi fun i ↦ (hh i).aemeasurable
  have hsym (i : ι) : SymmetricLaw 𝕜 (fun w : ι → 𝕜 × 𝕜 ↦ h i (w i))
      (Measure.pi fun _ ↦ g.prod g) := by
    have hev : IdentDistrib (fun w : ι → 𝕜 × 𝕜 ↦ w i) id (Measure.pi fun _ ↦ g.prod g)
        (g.prod g) := (measurePreserving_eval (fun _ : ι ↦ g.prod g) i).hasLaw.identDistrib
      (MeasurePreserving.id (g.prod g)).hasLaw
    refine SymmetricLaw.of_identDistrib (hev.comp (hh i)) (symmetricLaw_iff.2 fun c hc ↦ ?_)
    -- Multiplying the first coordinate by `c` preserves `g ⊗ g`.
    have hc' : MeasurePreserving (Prod.map (c * ·) id) (g.prod g) (g.prod g) :=
      MeasurePreserving.prod ⟨measurable_const_mul c, by
        simpa [smul_eq_mul] using (symmetricLaw_iff.1 hg c hc).map_eq⟩ (MeasurePreserving.id g)
    have hid := (hc'.hasLaw.identDistrib (MeasurePreserving.id (g.prod g)).hasLaw).comp (hh i)
    have heq : (fun p ↦ c • (h i ∘ id) p) = h i ∘ Prod.map (c * ·) id := by
      funext p
      simp only [Function.comp_apply, id, Prod.map_fst, Prod.map_snd, h, smul_smul, mul_assoc]
    rw [heq]
    exact hid
  exact (hind.eLpNorm_lawNorm_eq_eLpNorm_sum_of_ne (fun i ↦
    (by fun_prop : Continuous fun w : ι → 𝕜 × 𝕜 ↦ h i (w i)).aestronglyMeasurable) j
    (fun i _ ↦ hsym i) hu.ae_norm_eq_one (p := s)).symm

/-- **Finite cotype bounds diagonal products.** Let `u` be a unit law, `g` a symmetric
probability law, and suppose that `E` has cotype `q ≥ 2` for `u` with constant `C` and that `K`
bounds the `q`-th moments of `u`-random sums by their second moments. Then for every `r > q`,
`‖ξ‖₁ ‖∑ ξᵢ ξ'ᵢ xᵢ‖₂ ≤ q ^ (1 / q) L(q, r) C K ‖ξ‖_r² ‖∑ ξᵢ xᵢ‖₂`, where `ξᵢ, ξ'ᵢ` are independent
with law `g` and `L(q, r) = TauCeti.lorentzEmbeddingConstant q r`. -/
theorem eLpNorm_one_mul_doubleNorm_diagonal_le [IsProbabilityMeasure g] (hu : IsUnitLaw u)
    (hg : SymmetricLaw 𝕜 id g)
    {q r : ℝ} (hq : 2 ≤ q) (hqr : q < r) {C : ℝ≥0}
    (hC : cot E u (.ofReal q) (.ofReal q) ≤ C) {K : ℝ≥0}
    (hK : MomentBound u E (.ofReal q) 2 K) (x : ι → E) :
    eLpNorm id 1 g * doubleNorm g 2 (fun ij : ι × ι ↦ Matrix.diagonal x ij.1 ij.2) ≤
      ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * C * K *
        eLpNorm id (.ofReal r) g ^ 2 * lawNorm g 2 x := by
  set P := Measure.pi fun _ : ι ↦ g.prod g
  set f : ι → (ι → 𝕜 × 𝕜) → 𝕜 := fun i w ↦ (w i).1 * (w i).2
  set A := ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r)
  have hq2 : (2 : ℝ≥0∞) ≤ .ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hqr' : ENNReal.ofReal q ≤ .ofReal r := ENNReal.ofReal_le_ofReal hqr.le
  -- Each coefficient `ξᵢ ξ'ᵢ` has `Lʳ` norm at most `‖ξ‖_r²`.
  have hf (i : ι) : eLpNorm (f i) (.ofReal r) P ≤ eLpNorm id (.ofReal r) g ^ 2 := by
    rw [show f i = (fun p : 𝕜 × 𝕜 ↦ id p.1 * id p.2) ∘ Function.eval i from rfl,
      eLpNorm_comp_measurePreserving
        (by fun_prop : Continuous fun p : 𝕜 × 𝕜 ↦ id p.1 * id p.2).aestronglyMeasurable
        (measurePreserving_eval (fun _ : ι ↦ g.prod g) i), sq]
    exact eLpNorm_mul_prod_le aestronglyMeasurable_id aestronglyMeasurable_id
  -- Raise both moments to `q`, condition on the products, and apply the function-coefficient
  -- bound under finite cotype.
  have hdiag : doubleNorm g 2 (fun ij : ι × ι ↦ Matrix.diagonal x ij.1 ij.2) ≤
      A * C * lawNorm u (.ofReal q) x * eLpNorm id (.ofReal r) g ^ 2 := by
    calc doubleNorm g 2 (fun ij : ι × ι ↦ Matrix.diagonal x ij.1 ij.2)
        ≤ doubleNorm g (.ofReal q) (fun ij : ι × ι ↦ Matrix.diagonal x ij.1 ij.2) := by
          rw [doubleNorm_diagonal_eq_eLpNorm_pi, doubleNorm_diagonal_eq_eLpNorm_pi]
          exact eLpNorm_le_eLpNorm_of_exponent_le hq2
      _ = eLpNorm (fun w ↦ lawNorm u (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal q) P :=
          doubleNorm_diagonal_eq_eLpNorm_lawNorm hu hg _ x
      _ ≤ eLpNorm (fun w ↦ lawNorm u (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal r) P :=
          eLpNorm_le_eLpNorm_of_exponent_le hqr'
      _ ≤ A * C * lawNorm u (.ofReal q) x * ⨆ i, eLpNorm (f i) (.ofReal r) P :=
          eLpNorm_lawNorm_smul_le hu.symmetricLaw (hu.ae_norm_eq_one.mono fun _ h ↦ h.le)
            (by linarith) hqr hC f x
      _ ≤ A * C * lawNorm u (.ofReal q) x * eLpNorm id (.ofReal r) g ^ 2 := by
          gcongr
          exact iSup_le hf
  -- Lower the moment of the unit sum to two and compare it with the `g`-sum.
  have hK' : lawNorm u (.ofReal q) x ≤ K * lawNorm u 2 x := by
    simpa only [lawNorm_def] using hK.eLpNorm_sum_smul_le x
  have hg' := eLpNorm_one_mul_lawNorm_le hu hg one_le_two x
  calc eLpNorm id 1 g * doubleNorm g 2 (fun ij : ι × ι ↦ Matrix.diagonal x ij.1 ij.2)
      ≤ eLpNorm id 1 g * (A * C * (K * lawNorm u 2 x) * eLpNorm id (.ofReal r) g ^ 2) := by
        gcongr
        exact hdiag.trans (by gcongr)
    _ = A * C * K * eLpNorm id (.ofReal r) g ^ 2 * (eLpNorm id 1 g * lawNorm u 2 x) := by ring
    _ ≤ A * C * K * eLpNorm id (.ofReal r) g ^ 2 * lawNorm g 2 x := by gcongr

/-- **Finite cotype bounds diagonal Gaussian products.** If `E` has finite cotype `q ≥ 2` for a
unit law `u` and `u`-random sums admit a Kahane multiplier from moment two to moment `q`, then
diagonal products of two independent standard Gaussian families are uniformly dominated by
Gaussian sums: `‖∑ gᵢ g'ᵢ xᵢ‖₂ ≤ C ‖∑ gᵢ xᵢ‖₂`. -/
theorem exists_doubleNorm_diagonal_le_of_cot_lt_top (hu : IsUnitLaw u)
    (hg : IsStandardGaussianLaw g) {q : ℝ} (hq : 2 ≤ q)
    (hC : cot E u (.ofReal q) (.ofReal q) < ∞) {K : ℝ≥0}
    (hK : MomentBound u E (.ofReal q) 2 K) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E),
      doubleNorm g 2 (fun ij : Fin n × Fin n ↦ Matrix.diagonal x ij.1 ij.2) ≤
        C * lawNorm g 2 x := by
  have := hg.isProbabilityMeasure
  set r : ℝ := q + 1
  set B := ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) *
    (cot E u (.ofReal q) (.ofReal q)).toNNReal * K * eLpNorm id (.ofReal r) g ^ 2
  -- The first absolute moment of `g` is positive and finite.
  have h1 : eLpNorm id 1 g ≠ 0 := by
    intro h
    rw [eLpNorm_eq_zero_iff one_ne_zero] at h
    have h2 := hg.eLpNorm_id_two
    rw [eLpNorm_congr_ae h] at h2
    simp at h2
  have h1' : eLpNorm id 1 g ≠ ∞ := (hg.memLp_id ENNReal.one_ne_top).eLpNorm_ne_top
  have hB : (eLpNorm id 1 g)⁻¹ * B ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h1) ?_
    have hr := (hg.memLp_id (p := .ofReal r) ENNReal.ofReal_ne_top).eLpNorm_ne_top
    simp only [B]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.coe_ne_top) ENNReal.coe_ne_top) (ENNReal.pow_ne_top hr)
  refine ⟨((eLpNorm id 1 g)⁻¹ * B).toNNReal, fun n x ↦ ?_⟩
  set d := doubleNorm g 2 (fun ij : Fin n × Fin n ↦ Matrix.diagonal x ij.1 ij.2)
  calc d = (eLpNorm id 1 g)⁻¹ * (eLpNorm id 1 g * d) := (ENNReal.inv_mul_cancel_left h1 h1').symm
    _ ≤ (eLpNorm id 1 g)⁻¹ * (B * lawNorm g 2 x) :=
        mul_le_mul' le_rfl (eLpNorm_one_mul_doubleNorm_diagonal_le hu hg.symmetricLaw hq
          (lt_add_one q) (ENNReal.coe_toNNReal hC.ne).ge hK x)
    _ = _ := by
        rw [ENNReal.coe_toNNReal hB]
        ring

end Sufficiency

/-! ### Necessity of finite cotype -/

section Necessity

variable {g : Measure 𝕜}

/-- On a family with the lower supremum estimate `b ‖a‖ ≤ ‖∑ aᵢ xᵢ‖`, the diagonal Gaussian sum
is at least `b log N / (2e (1 + ‖I‖))`, by the growth of the largest product modulus. -/
private theorem ofReal_mul_log_card_div_le_doubleNorm_diagonal (hg : IsStandardGaussianLaw g)
    {x : ι → E} {b : ℝ} (hb : 0 < b) (hx : ∀ a : ι → 𝕜, b * ‖a‖ ≤ ‖∑ i, a i • x i‖) :
    ENNReal.ofReal (b * (log (Fintype.card ι) / (2 * exp 1 * (1 + ‖(RCLike.I : 𝕜)‖)))) ≤
      doubleNorm g 2 (fun ij : ι × ι ↦ Matrix.diagonal x ij.1 ij.2) := by
  have := hg.isProbabilityMeasure
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  set P := Measure.pi fun _ : ι ↦ g.prod g
  set M : (ι → 𝕜 × 𝕜) → ℝ := fun w ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(w i).1 * (w i).2‖)
  -- The expected largest product modulus grows logarithmically.
  have hM : log (Fintype.card ι) / (2 * exp 1 * (1 + ‖(RCLike.I : 𝕜)‖)) ≤ ∫ w, M w ∂P :=
    hg.log_card_div_le_integral_sup'_norm_mul (iIndepFun_pi fun _ ↦ aemeasurable_id) fun i ↦
      (measurePreserving_eval (fun _ : ι ↦ g.prod g) i).hasLaw
  have hM0 (w : ι → 𝕜 × 𝕜) : 0 ≤ b * M w := mul_nonneg hb.le ((norm_nonneg _).trans
    (Finset.le_sup' (fun i ↦ ‖(w i).1 * (w i).2‖) (Finset.mem_univ (Classical.arbitrary ι))))
  have hmeas : AEStronglyMeasurable (fun w ↦ b * M w) P :=
    (continuous_const.mul (Continuous.finset_sup'_apply Finset.univ_nonempty
      fun i _ ↦ by fun_prop)).aestronglyMeasurable
  rw [doubleNorm_diagonal_eq_eLpNorm_pi]
  refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  rw [eLpNorm_one_eq_lintegral_eNorm
    ((by fun_prop : Continuous fun w : ι → 𝕜 × 𝕜 ↦ ∑ i, ((w i).1 * (w i).2) • x i)
      |>.aestronglyMeasurable)]
  calc ENNReal.ofReal (b * (log (Fintype.card ι) / (2 * exp 1 * (1 + ‖(RCLike.I : 𝕜)‖))))
      ≤ ENNReal.ofReal (∫ w, b * M w ∂P) := by
        rw [integral_const_mul]
        gcongr
    _ ≤ ∫⁻ w, ENNReal.ofReal (b * M w) ∂P := by
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hM0) hmeas]
        exact ENNReal.ofReal_toReal_le
    _ ≤ ∫⁻ w, ‖∑ i, ((w i).1 * (w i).2) • x i‖ₑ ∂P := by
        -- The product moduli form the scalar tuple whose supremum norm is `M w`.
        refine lintegral_mono fun w ↦ ?_
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ?_ hb.le).trans
          (hx fun i ↦ (w i).1 * (w i).2))
        exact Finset.sup'_le _ _ fun i _ ↦ norm_le_pi_norm (fun i ↦ (w i).1 * (w i).2) i

/-- **Diagonal products on a supremum block.** Let `x₁, …, x_N` span a copy of `ℓ∞_N` with
`b ‖a‖ ≤ ‖∑ aᵢ xᵢ‖ ≤ D b ‖a‖` for all scalar tuples. If the diagonal Gaussian products of `x`
satisfy `‖∑ gᵢ g'ᵢ xᵢ‖₂ ≤ C ‖∑ gᵢ xᵢ‖₂`, then
`log N / (2e (1 + ‖I‖)) ≤ C D √(log N / ((1 + ‖I‖) / 2) + 1)`. -/
theorem ofReal_log_card_div_le_mul_of_doubleNorm_diagonal_le (hg : IsStandardGaussianLaw g)
    {x : ι → E} {b D : ℝ} (hb : 0 < b)
    (hx : ∀ a : ι → 𝕜, b * ‖a‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ D * b * ‖a‖)
    {C : ℝ≥0∞} (h : doubleNorm g 2 (fun ij : ι × ι ↦ Matrix.diagonal x ij.1 ij.2) ≤
      C * lawNorm g 2 x) :
    ENNReal.ofReal (log (Fintype.card ι) / (2 * exp 1 * (1 + ‖(RCLike.I : 𝕜)‖))) ≤
      C * ENNReal.ofReal (D * √(log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1)) := by
  set L := log (Fintype.card ι) / (2 * exp 1 * (1 + ‖(RCLike.I : 𝕜)‖))
  set S := √(log (Fintype.card ι) / ((1 + ‖(RCLike.I : 𝕜)‖) / 2) + 1)
  -- On the block, the Gaussian sum is at most `D b` times that of the coordinate vectors.
  have hup : lawNorm g 2 x ≤ ENNReal.ofReal (D * b) * ENNReal.ofReal S := by
    let F : (ι → 𝕜) →ₗ[𝕜] E := Fintype.linearCombination 𝕜 x
    have hF := F.lawNorm_comp_le (ν := g) (s := 2) (C := D * b)
      (fun a ↦ by simpa [F, Fintype.linearCombination_apply] using (hx a).2)
      (fun i : ι ↦ (Pi.single i (1 : 𝕜) : ι → 𝕜))
    simp only [F, Fintype.linearCombination_apply_single, one_smul] at hF
    exact hF.trans (by gcongr; exact hg.lawNorm_two_pi_single_le)
  -- Compare with the lower bound and cancel the scale `b`.
  have hb' : ENNReal.ofReal b ≠ 0 := by simpa using hb
  refine (ENNReal.mul_le_mul_iff_right hb' ENNReal.ofReal_ne_top).1 ?_
  calc ENNReal.ofReal b * ENNReal.ofReal L = ENNReal.ofReal (b * L) :=
        (ENNReal.ofReal_mul hb.le).symm
    _ ≤ C * lawNorm g 2 x :=
        (ofReal_mul_log_card_div_le_doubleNorm_diagonal hg hb fun a ↦ (hx a).1).trans h
    _ ≤ C * (ENNReal.ofReal (D * b) * ENNReal.ofReal S) := by gcongr
    _ = ENNReal.ofReal b * (C * ENNReal.ofReal (D * S)) := by
        rw [mul_comm D b, ENNReal.ofReal_mul hb.le, mul_assoc,
          ← ENNReal.ofReal_mul' (sqrt_nonneg _)]
        ring

/-- **Supremum blocks exclude the diagonal estimate.** If `E` contains the finite supremum
spaces `ℓ∞_n` uniformly with distortion `D`, then diagonal products of two independent standard
Gaussian families admit no uniform estimate `‖∑ gᵢ g'ᵢ xᵢ‖₂ ≤ C ‖∑ gᵢ xᵢ‖₂` by Gaussian sums. -/
theorem not_exists_doubleNorm_diagonal_le (hg : IsStandardGaussianLaw g) {D : ℝ}
    (hblock : ∀ n : ℕ, ∃ (x : Fin n → E) (b : ℝ), 0 < b ∧ ∀ a : Fin n → 𝕜,
      b * ‖a‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ D * b * ‖a‖) :
    ¬ ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E),
      doubleNorm g 2 (fun ij : Fin n × Fin n ↦ Matrix.diagonal x ij.1 ij.2) ≤
        C * lawNorm g 2 x := by
  rintro ⟨C, hC⟩
  set k : ℝ := 1 + ‖(RCLike.I : 𝕜)‖
  have hk : 1 ≤ k := le_add_of_nonneg_right (norm_nonneg _)
  -- With `A = 2 e k C max D 0`, every block gives `log n ≤ A √(2 log n + 1)`.
  set A : ℝ := 2 * exp 1 * k * C * max D 0
  have hbound (n : ℕ) (hn : 1 ≤ n) : log n ≤ A * √(2 * log n + 1) := by
    obtain ⟨x, b, hb, hx⟩ := hblock n
    have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
    have h := ofReal_log_card_div_le_mul_of_doubleNorm_diagonal_le hg hb hx (hC n x)
    simp only [Fintype.card_fin] at h
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff'] at h
    have hsq : √(log n / (k / 2) + 1) ≤ √(2 * log n + 1) := by
      gcongr
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rcases h with h | h
    · rw [div_le_iff₀ (by positivity)] at h
      calc log n ≤ C * (D * √(log n / (k / 2) + 1)) * (2 * exp 1 * k) := h
        _ ≤ C * (max D 0 * √(2 * log n + 1)) * (2 * exp 1 * k) := by
          gcongr
          exact le_max_left D 0
        _ = A * √(2 * log n + 1) := by ring
    · rw [div_le_iff₀ (by positivity), zero_mul] at h
      exact h.trans (by positivity)
  -- A length with `log n > 3 A² + 1` contradicts the bound.
  set t : ℝ := 3 * A ^ 2 + 2
  set n : ℕ := ⌈exp t⌉₊
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by simp [n, exp_pos])
  have hlog : t ≤ log n := by
    rw [← log_exp t]
    exact log_le_log (exp_pos t) (Nat.le_ceil _)
  have h := hbound n hn
  have hL : 1 ≤ log n := by linarith [sq_nonneg A]
  have hsq := mul_self_le_mul_self (by linarith) h
  rw [mul_mul_mul_comm, mul_self_sqrt (by linarith)] at hsq
  nlinarith [sq_nonneg A]

end Necessity

/-! ### The characterization -/

section UnitLaw

variable {u g : Measure 𝕜} [IsProbabilityMeasure u]

/-- **The diagonal estimate forces a strict cotype gain.** If diagonal products of two
independent standard Gaussian families are uniformly dominated by Gaussian sums, then for every
unit law `u` the cotype-two constant beats the trivial bound `√N` at some length `N`. -/
theorem exists_cotypeAt_lt_sqrt_of_doubleNorm_diagonal_le (hu : IsUnitLaw u)
    (hg : IsStandardGaussianLaw g)
    (h : ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E),
      doubleNorm g 2 (fun ij : Fin n × Fin n ↦ Matrix.diagonal x ij.1 ij.2) ≤
        C * lawNorm g 2 x) :
    ∃ N : ℕ, cotypeAt E u 2 2 N < ENNReal.ofReal √N := by
  by_contra! hN
  refine not_exists_doubleNorm_diagonal_le hg (D := 2) (fun n ↦ ?_) h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, 1, one_pos, fun a ↦ by simp [Subsingleton.elim a 0]⟩
  -- A cotype-two constant equal to `√n` produces a copy of `ℓ∞_n` with distortion `2`.
  set δ : ℝ := (1 / (20 * n)) ^ (2 * (n + 1))
  have hδ : 0 < δ := by positivity
  have hlt : ENNReal.ofReal √(n / (1 + δ)) < cotypeAt E u 2 2 n := by
    refine lt_of_lt_of_le ?_ (hN n)
    refine ENNReal.ofReal_lt_ofReal_iff'.2 ⟨?_, by positivity⟩
    gcongr
    exact div_lt_self (by exact_mod_cast hn) (by linarith)
  obtain ⟨T, b, hb, hT⟩ := exists_continuousLinearMap_pi_of_lt_cotypeAt hu one_pos le_rfl
    hδ.le le_rfl hlt
  refine ⟨fun i ↦ T (Pi.single i 1), b, hb, fun a ↦ ?_⟩
  have hTa : ∑ i, a i • T (Pi.single i 1) = T a := by
    calc ∑ i, a i • T (Pi.single i 1) = T (∑ i, a i • Pi.single i 1) := by
          simp only [_root_.map_sum, map_smul]
      _ = T a := by
          congr 1
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
  rw [hTa]
  exact ⟨(hT a).1, by linarith [(hT a).2]⟩

end UnitLaw

/-- **Diagonal Gaussian products over the reals.** A real normed space has finite Rademacher
cotype exactly when diagonal products of two independent standard Gaussian families are
uniformly dominated by Gaussian sums: `‖∑ gᵢ g'ᵢ xᵢ‖₂ ≤ C ‖∑ gᵢ xᵢ‖₂`. -/
theorem exists_cot_rademacherMeasure_lt_top_iff_exists_doubleNorm_diagonal_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Measure ℝ} (hg : IsStandardGaussianLaw g) :
    (∃ q : ℝ, 2 ≤ q ∧ cot F rademacherMeasure (.ofReal q) (.ofReal q) < ∞) ↔
      ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → F),
        doubleNorm g 2 (fun ij : Fin n × Fin n ↦ Matrix.diagonal x ij.1 ij.2) ≤
          C * lawNorm g 2 x := by
  constructor
  · rintro ⟨q, hq, hC⟩
    have hK := momentBound_rademacherMeasure (E := F) two_pos (by linarith : (0 : ℝ) < q)
    rw [ENNReal.ofReal_ofNat] at hK
    exact exists_doubleNorm_diagonal_le_of_cot_lt_top isUnitLaw_rademacherMeasure hg hq hC hK
  · intro h
    obtain ⟨N, hN⟩ := exists_cotypeAt_lt_sqrt_of_doubleNorm_diagonal_le
      isUnitLaw_rademacherMeasure hg h
    -- The strict gain at length `N` is the real finite test for cotype.
    have hmem : MemLp id 2 rademacherMeasure := HasLaw.id.memLp_rademacherMeasure 2
    have hfin : cotypeAt F rademacherMeasure 2 2 N ≠ ∞ := (hN.trans ENNReal.ofReal_lt_top).ne
    have hN0 : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN0
      · simp at hN
      exact hN0
    have hlt : (cotypeAt F rademacherMeasure 2 2 N).toReal < √N := by
      rwa [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin]
    have htest (x : Fin N → F) : ‖WithLp.toLp 2 x‖ ≤
        (cotypeAt F rademacherMeasure 2 2 N).toReal * rademacherSecondMoment x := by
      have hx := hmem.ofReal_norm_toLp_le_cotypeAt_mul hfin x
      rw [lawNorm_rademacherMeasure_two, ← ENNReal.ofReal_toReal hfin,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hx
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
        (rademacherSecondMoment_nonneg x))).1 hx
    obtain ⟨q, hq, K, hK⟩ := (exists_hasCotype_iff_exists_lt_sqrt_forall_norm_toLp_two_le
      (E := F)).2 ⟨N, hN0, _, hlt, htest⟩
    -- Rademacher cotype `q` at moment two gives a finite constant at moment `q` by Kahane.
    have h2 := (cot_rademacherMeasure_two_le_iff_hasCotype (E := F)).2 hK
    have hmom := cot_rademacherMeasure_le_kahaneConst_mul (E := F) (q := .ofReal q)
      (by linarith : (0 : ℝ) < q) two_pos
    rw [ENNReal.ofReal_ofNat] at hmom
    exact ⟨q, hq, hmom.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (h2.trans_lt ENNReal.coe_lt_top))⟩

/-- **Diagonal Gaussian products over the complexes.** If a complex normed space has finite
cotype `q ≥ 2` for complex phases, then diagonal products of two independent standard circular
Gaussian families are uniformly dominated by Gaussian sums: `‖∑ gᵢ g'ᵢ xᵢ‖₂ ≤ C ‖∑ gᵢ xᵢ‖₂`. -/
theorem exists_doubleNorm_diagonal_le_of_cot_lt_top_complex {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u g : Measure ℂ} [IsProbabilityMeasure u]
    (hu : IsUnitLaw u) (hg : IsStandardGaussianLaw g) {q : ℝ} (hq : 2 ≤ q)
    (hC : cot F u (.ofReal q) (.ofReal q) < ∞) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → F),
      doubleNorm g 2 (fun ij : Fin n × Fin n ↦ Matrix.diagonal x ij.1 ij.2) ≤
        C * lawNorm g 2 x := by
  have hK := momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := F) (Or.inl hu)
    (p := 2) (q := q) two_pos one_le_two
  rw [ENNReal.ofReal_ofNat] at hK
  exact exists_doubleNorm_diagonal_le_of_cot_lt_top hu hg hq hC hK

end TauCeti.TypeCotype
