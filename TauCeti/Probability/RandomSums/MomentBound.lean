/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Distributions.Gaussian.Unitary

/-!
# Moment comparisons for random sums in inner-product spaces

Fix a σ-finite law `ν` on `𝕜 = ℝ` or `ℂ`, and let `z` have independent coordinates with law
`ν`, realized as the product measure on `ι → 𝕜`. For a finite family `x` in a normed space,
the `p`-th moment norm of the random sum `∑ i, z i • x i` is its extended `Lᵖ` seminorm
on this product measure. `TauCeti.MomentBound ν E q p K` says that, for every finite family
in `E`, the `q`-th moment norm of this sum is at most `K` times its `p`-th moment norm. The
definition quantifies over families indexed by `Fin n`; `TauCeti.MomentBound.eLpNorm_sum_smul_le`
applies it to any finite index type.

For `0 < p ≤ q < ∞`, the admissible multipliers on a nonzero inner-product space are exactly
those of the scalar field (`TauCeti.momentBound_innerProduct_iff`). Testing a sum against a
standard Gaussian vector `g` on the finite-dimensional span of the family turns
`‖∑ i, z i • x i‖ ^ q` into a constant times the `q`-th moment of the scalar sum
`∑ i, z i • ⟪g, x i⟫`. The scalar comparison applies for each fixed `g`, and Minkowski's integral
inequality at exponent `q / p ≥ 1` moves the moment in `g` inside the `p`-th moment in `z`.
Conversely, a nonzero normed space contains a line, so its multipliers are admissible for
scalars (`TauCeti.MomentBound.scalar`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- For `0 < p ≤ q < ∞`, the comparison `‖f‖_q ≤ K ‖f‖_p` of extended `Lᵖ` seminorms is the
inequality `∫ ‖f‖ ^ q ≤ K ^ q (∫ ‖f‖ ^ p) ^ (q / p)` between lintegrals of powers. -/
private theorem eLpNorm_le_mul_eLpNorm_iff {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ) {p q : ℝ≥0∞}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ∞) (K : ℝ≥0∞) :
    eLpNorm f q μ ≤ K * eLpNorm f p μ ↔
      ∫⁻ a, ‖f a‖ₑ ^ q.toReal ∂μ ≤
        K ^ q.toReal * (∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal) := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hr : 0 < q.toReal := ENNReal.toReal_pos (hp.trans_le hpq).ne' hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hp' hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (hp.trans_le hpq).ne' hq hf, one_div, one_div,
    ENNReal.rpow_inv_le_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
    inv_mul_eq_div]

/-- The averaging step behind the transfer of scalar moment comparisons. Suppose the
`r`-th powers of the test functions `F g`, averaged over `g`, recover `N ^ r` up to a constant
factor `c ∈ (0, ∞)`, and each `F g` satisfies the comparison of its `r`-th and `s`-th moments
with multiplier `K`. Then `N` satisfies the same comparison, by Tonelli's theorem and
Minkowski's integral inequality at exponent `r / s ≥ 1`. -/
private theorem lintegral_rpow_le_of_lintegral_rpow_eq_mul {G Z : Type*} [MeasurableSpace G]
    [MeasurableSpace Z] {γ : Measure G} {P : Measure Z} [SFinite γ] [SFinite P]
    {F : G → Z → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {N : Z → ℝ≥0∞} {r s : ℝ}
    {c K : ℝ≥0∞} (hs : 0 < s) (hsr : s ≤ r) (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hiso : ∀ z, ∫⁻ g, F g z ^ r ∂γ = N z ^ r * c)
    (hfix : ∀ g, ∫⁻ z, F g z ^ r ∂P ≤ K ^ r * (∫⁻ z, F g z ^ s ∂P) ^ (r / s)) :
    ∫⁻ z, N z ^ r ∂P ≤ K ^ r * (∫⁻ z, N z ^ s ∂P) ^ (r / s) := by
  have hr : 0 < r := hs.trans_le hsr
  have ht : 0 < r / s := div_pos hr hs
  -- Minkowski's integral inequality moves the `r / s`-th power average in `g` inside.
  have hmink : ∫⁻ g, (∫⁻ z, F g z ^ s ∂P) ^ (r / s) ∂γ ≤
      (c ^ (s / r) * ∫⁻ z, N z ^ s ∂P) ^ (r / s) := by
    have h := lintegral_Lp_lintegral_le (μ := γ) (ν := P) (f := fun g z ↦ F g z ^ s)
      (hF.pow_const s).aemeasurable (p := r / s) ((one_le_div hs).2 hsr)
    rw [one_div, ENNReal.rpow_inv_le_iff ht] at h
    refine h.trans_eq ?_
    congr 1
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (div_pos hs hr).le hctop)]
    refine lintegral_congr fun z ↦ ?_
    have hpow (g : G) : (F g z ^ s) ^ (r / s) = F g z ^ r := by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ r hs.ne']
    simp_rw [hpow, hiso]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 ht.le), ← ENNReal.rpow_mul, inv_div,
      show r * (s / r) = s by field_simp, mul_comm]
  refine (ENNReal.mul_le_mul_iff_right hc0 hctop).1 ?_
  calc c * ∫⁻ z, N z ^ r ∂P
      = ∫⁻ z, ∫⁻ g, F g z ^ r ∂γ ∂P := by
        rw [← lintegral_const_mul' _ _ hctop]
        exact lintegral_congr fun z ↦ by rw [hiso, mul_comm]
    _ = ∫⁻ g, ∫⁻ z, F g z ^ r ∂P ∂γ :=
        lintegral_lintegral_swap ((hF.comp measurable_swap).pow_const r).aemeasurable
    _ ≤ ∫⁻ g, K ^ r * (∫⁻ z, F g z ^ s ∂P) ^ (r / s) ∂γ := lintegral_mono hfix
    _ = K ^ r * ∫⁻ g, (∫⁻ z, F g z ^ s ∂P) ^ (r / s) ∂γ :=
        lintegral_const_mul _ (((hF.pow_const s).lintegral_prod_right').pow_const _)
    _ ≤ K ^ r * (c ^ (s / r) * ∫⁻ z, N z ^ s ∂P) ^ (r / s) := by gcongr
    _ = c * (K ^ r * (∫⁻ z, N z ^ s ∂P) ^ (r / s)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ← ENNReal.rpow_mul,
          show s / r * (r / s) = 1 by field_simp, ENNReal.rpow_one]
        ring

/-- The transfer of scalar moment comparisons to finite families in a Euclidean space: test the
random sum against a standard Gaussian vector. -/
private theorem eLpNorm_sum_smul_le_of_forall_scalar_euclidean
    {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : Measure 𝕜) [SigmaFinite ν] {p q : ℝ≥0∞}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ∞) {K : ℝ≥0∞}
    (hK : ∀ c : ι → 𝕜, eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) p (Measure.pi fun _ ↦ ν))
    (y : ι → EuclideanSpace 𝕜 κ) :
    eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • y i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • y i) p (Measure.pi fun _ ↦ ν) := by
  classical
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hs : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp'
  have hr : 0 < q.toReal := ENNReal.toReal_pos (hp.trans_le hpq).ne' hq
  have hS : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • y i := by fun_prop
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
  · have hS0 : (fun z : ι → 𝕜 ↦ ∑ i, z i • y i) = 0 := funext fun z ↦ Subsingleton.elim _ _
    rw [hS0, eLpNorm_zero]
    exact zero_le
  -- Instance search does not find `SFinite` for this measure directly; give a finite instance.
  have : IsFiniteMeasure (stdGaussian (EuclideanSpace 𝕜 κ)) := inferInstance
  -- Gaussian moments of `⟪g, v⟫` are `‖v‖ ^ q` times the positive finite constant `c`.
  set e : EuclideanSpace 𝕜 κ := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := by
    rw [← norm_ne_zero_iff, he]
    exact one_ne_zero
  have hc0 := (EuclideanSpace.lintegral_eNorm_inner_rpow_stdGaussian_pos he0 q.toReal).ne'
  have hctop := (EuclideanSpace.lintegral_eNorm_inner_rpow_stdGaussian_lt_top e hr.le).ne
  have hF : Measurable fun w : EuclideanSpace 𝕜 κ × (ι → 𝕜) ↦ ‖⟪w.1, ∑ i, w.2 i • y i⟫_𝕜‖ₑ :=
    by fun_prop
  refine (eLpNorm_le_mul_eLpNorm_iff hS.aestronglyMeasurable hp hpq hq K).2
    (lintegral_rpow_le_of_lintegral_rpow_eq_mul hF hs (ENNReal.toReal_mono hq hpq) hc0 hctop
      (fun z ↦ EuclideanSpace.lintegral_eNorm_inner_rpow_stdGaussian he _ _) fun g ↦ ?_)
  -- For fixed `g`, the test function is the norm of the scalar sum `∑ i, z i • ⟪g, y i⟫`.
  have hinner (z : ι → 𝕜) : ⟪g, ∑ i, z i • y i⟫_𝕜 = ∑ i, z i • ⟪g, y i⟫_𝕜 := by
    simp [inner_sum, inner_smul_right]
  simpa only [hinner] using (eLpNorm_le_mul_eLpNorm_iff
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • ⟪g, y i⟫_𝕜).aestronglyMeasurable
    hp hpq hq K).1 (hK _)

/-- In an inner-product space, a moment comparison for random sums that holds for every
scalar family indexed by `ι` holds for every family of vectors indexed by `ι`, with the same
constant. Here `0 < p ≤ q < ∞`, and the coefficients are independent with a common σ-finite
law `ν`. -/
theorem eLpNorm_sum_smul_le_mul_eLpNorm_of_forall_scalar
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]
    (ν : Measure 𝕜) [SigmaFinite ν] {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ∞)
    {K : ℝ≥0∞}
    (hK : ∀ c : ι → 𝕜, eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) p (Measure.pi fun _ ↦ ν))
    (x : ι → H) :
    eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν) := by
  -- Transport the family isometrically to Euclidean coordinates on its span.
  let V := Submodule.span 𝕜 (Set.range x)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  let b := stdOrthonormalBasis 𝕜 V
  let y : ι → EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)) :=
    fun i ↦ b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hnorm (z : ι → 𝕜) : ‖∑ i, z i • y i‖ = ‖∑ i, z i • x i‖ := by
    simp only [y, ← map_smul, ← map_sum, LinearIsometryEquiv.norm_map]
    rw [← Submodule.norm_coe]
    simp
  have heq (r : ℝ≥0∞) : eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) r (Measure.pi fun _ ↦ ν) =
      eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • y i) r (Measure.pi fun _ ↦ ν) :=
    eLpNorm_congr_norm_ae (by fun_prop : Continuous _).aestronglyMeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun z ↦ (hnorm z).symm)
  rw [heq, heq]
  exact eLpNorm_sum_smul_le_of_forall_scalar_euclidean ν hp hpq hq hK y

variable (ν : Measure 𝕜)

/-- `MomentBound ν E q p K`: for every finite family `x` in `E`, the `q`-th moment norm of the
random sum `∑ i, z i • x i`, whose coefficients `z i` are independent with law `ν`, is at
most `K` times its `p`-th moment norm. The moment norms are extended `Lᵖ` seminorms on the
product measure, including the quasi-norms for exponents below one. -/
def MomentBound (E : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (q p : ℝ≥0∞)
    (K : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E),
    eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν)

variable {ν}

omit [BorelSpace 𝕜] in
/-- Unfold `MomentBound` into its defining comparison over families indexed by `Fin n`. -/
theorem momentBound_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {q p : ℝ≥0∞} {K : ℝ≥0} :
    MomentBound ν E q p K ↔ ∀ (n : ℕ) (x : Fin n → E),
      eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) q (Measure.pi fun _ ↦ ν) ≤
        K * eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν) :=
  Iff.rfl

/-- A moment multiplier applies to families indexed by any finite type. -/
theorem MomentBound.eLpNorm_sum_smul_le [SigmaFinite ν] {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {q p : ℝ≥0∞} {K : ℝ≥0} (h : MomentBound ν E q p K) {ι : Type*}
    [Fintype ι] (x : ι → E) :
    eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) q (Measure.pi fun _ ↦ ν) ≤
      K * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν) := by
  -- Reindex the coefficients along `ι ≃ Fin (card ι)`; the product law is preserved.
  let e := Fintype.equivFin ι
  have hT := measurePreserving_arrowCongr' (fun _ : ι ↦ ν) (fun _ : Fin (Fintype.card ι) ↦ ν) e
    (MeasurableEquiv.refl 𝕜) fun _ ↦ MeasurePreserving.id ν
  have heq (r : ℝ≥0∞) : eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) r (Measure.pi fun _ ↦ ν) =
      eLpNorm (fun w : Fin (Fintype.card ι) → 𝕜 ↦ ∑ j, w j • x (e.symm j)) r
        (Measure.pi fun _ ↦ ν) := by
    rw [← eLpNorm_comp_measurePreserving (by fun_prop : Continuous _).aestronglyMeasurable hT]
    congr 1
    ext z
    simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr,
      e.symm.sum_comp (fun i ↦ z i • x i)]
  rw [heq, heq]
  exact h _ _

/-- A moment multiplier admissible on a nonzero normed space is admissible for scalar
coefficients: test it on multiples of one unit vector. -/
theorem MomentBound.scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    {q p : ℝ≥0∞} {K : ℝ≥0} (h : MomentBound ν E q p K) : MomentBound ν 𝕜 q p K := by
  intro n c
  obtain ⟨u, hu⟩ : ∃ u : E, ‖u‖ = 1 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    exact ⟨(‖w‖⁻¹ : 𝕜) • w, by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩
  have heq (r : ℝ≥0∞) : eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • c i) r (Measure.pi fun _ ↦ ν) =
      eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, z i • (c i • u)) r (Measure.pi fun _ ↦ ν) :=
    eLpNorm_congr_norm_ae (by fun_prop : Continuous _).aestronglyMeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        simp_rw [smul_smul, ← Finset.sum_smul, norm_smul, hu, mul_one, smul_eq_mul])
  rw [heq, heq]
  exact h n fun i ↦ c i • u

/-- On a nonzero inner-product space, the admissible multipliers for moment comparisons of
random sums with independent `ν`-distributed coefficients are exactly those for scalar
coefficients, whenever `0 < p ≤ q < ∞`. -/
theorem momentBound_innerProduct_iff [SigmaFinite ν] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Nontrivial H] {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ∞)
    (K : ℝ≥0) :
    MomentBound ν H q p K ↔ MomentBound ν 𝕜 q p K :=
  ⟨MomentBound.scalar, fun h n x ↦
    eLpNorm_sum_smul_le_mul_eLpNorm_of_forall_scalar ν hp hpq hq (h n) x⟩

end TauCeti
