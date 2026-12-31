/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Space
public import TauCeti.Analysis.Normed.Order.Lattice.Power.Norm
public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Analysis.Normed.Module.TypeCotype.Lattice.KhintchineMaurey
import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Lattice
import TauCeti.Analysis.Normed.Order.Lattice.Power.Synthesis
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.MomentBound.Real
import TauCeti.Probability.RandomSums.MomentBound.SecondMoment
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# Khintchine–Maurey inequalities for general coefficient laws

Let `ν` be a centred probability law of second absolute moment one on the scalar field, and let `x`
be a finite family in a Banach lattice. The moments of the random sum `∑ i, zᵢ • xᵢ` with
independent coefficients of law `ν` are compared with the norm of the lattice square function
`(∑ i, |xᵢ| ^ 2) ^ (1 / 2)`, written `TauCeti.latticePowerENorm 2 x`. For complex Banach lattices
the absolute value is the modulus of a `TauCeti.LatticeComplexification`.

* The norm of the square function is at most `a` times the first moment, if `a` is a multiplier
  between the second and the first moment of scalar random sums. No cotype is needed.
* If the lattice has cotype `q ≥ 1` with constant `C`, for some probability law on the closed unit
  ball of the scalars, and `q < r`, then the `r`-th moment is at most
  `q ^ (1 / q) * lorentzEmbeddingConstant q r * b * C` times the norm of the square function, if `b`
  is a multiplier between the `r`-th and the second moment of scalar random sums.

For the unit law on the scalar field, that is, for real signs and for uniform complex phases, the
constants are `bestSignConstant 2 1` in the first estimate and `5 √q C` in the second, for all
moments up to `2q`. The complex case has the constants of the real case.

Consequently, for signs, phases and standard Gaussian coefficients, the random norm of any positive
order dominates the norm of the square function up to a constant, and in a lattice of finite cotype
the random norm of any finite order is dominated by it.

In an inner product space, with the norm in place of the absolute value, the square function of a
family is exactly the second moment of the random sum
(`TauCeti.latticePowerENorm_two_norm_eq_lawNorm`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 7.2.13 and Theorem 7.2.15, pp. 86–88.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.TypeCotype
open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] {a b : ℝ≥0} {q r : ℝ}

section Scalar

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- The scalar estimate behind the lower inequality: orthogonality turns a comparison of the second
with the first moment into a lower synthesis bound for `ℓ²`. -/
private theorem ofReal_norm_toLp_two_le (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (ha : MomentBound ν 𝕜 2 1 a) (c : ι → 𝕜) :
    ENNReal.ofReal ‖WithLp.toLp 2 c‖ ≤
      a * eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) 1 (Measure.pi fun _ ↦ ν) := by
  rw [PiLp.norm_eq_of_L2, ← lawNorm_two_eq_ofReal_sqrt h0 h2, ← lawNorm_def]
  exact ha.lawNorm_le c

/-- The scalar estimate behind the upper inequality: orthogonality turns a comparison of the `r`-th
with the second moment into an upper synthesis bound for `ℓ²`. -/
private theorem eLpNorm_sum_smul_le_mul_ofReal_norm (h0 : ∫ z, z ∂ν = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hb : MomentBound ν 𝕜 (.ofReal r) 2 b) (c : ι → 𝕜) :
    eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • c i) (.ofReal r) (Measure.pi fun _ ↦ ν) ≤
      b * ENNReal.ofReal ‖WithLp.toLp 2 c‖ := by
  rw [PiLp.norm_eq_of_L2, ← lawNorm_two_eq_ofReal_sqrt h0 h2, ← lawNorm_def]
  exact hb.lawNorm_le c

/-- The cotype constant may be infinite in an estimate whose other factors are nonzero. -/
private theorem le_mul_cot_mul_of_forall {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {μ : Measure 𝕜} {s k T U : ℝ≥0∞} (hk : k ≠ 0) (hU : U ≠ 0)
    (h : ∀ C : ℝ≥0, cot X μ s s ≤ C → T ≤ k * C * U) : T ≤ k * cot X μ s s * U := by
  rcases eq_or_ne (cot X μ s s) ∞ with hC | hC
  · rw [hC, ENNReal.mul_top hk, ENNReal.top_mul hU]
    exact le_top
  · simpa only [ENNReal.coe_toNNReal hC] using h _ (ENNReal.coe_toNNReal hC).ge

omit [IsProbabilityMeasure ν] in
private theorem concavityConst_mul_ne_zero (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hq : 1 ≤ q) (hqr : q < r)
    (hb : MomentBound ν 𝕜 (.ofReal r) 2 b) :
    ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * b ≠ 0 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hL := lorentzEmbeddingConstant_pos hq0 hqr (hq.trans_lt hqr)
  refine mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' (ENNReal.coe_ne_zero.2 ?_)
  -- A law with vanishing `r`-th moment is concentrated at zero.
  refine hb.ne_zero fun h ↦ one_ne_zero (h2.symm.trans (integral_eq_zero_of_ae ?_))
  exact ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 (hq0.trans hqr)).ne').1 h).mono fun z hz ↦ by
    simp [show z = 0 from hz]

private theorem ofReal_concavityConst_mul_bestSignConstant_le (hq : 1 ≤ q) :
    ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q (2 * q)) * bestSignConstant (2 * q) 2 ≤
      ENNReal.ofReal (5 * √q) := by
  have hL := lorentzEmbeddingConstant_pos (zero_lt_one.trans_le hq) (by linarith : q < 2 * q)
    (by linarith)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (rpow_mul_lorentzEmbeddingConstant_mul_bestSignConstant_le hq)

private theorem exists_pos_ofReal_le {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ p' : ℝ, 0 < p' ∧ ENNReal.ofReal p' ≤ p := by
  refine ⟨(min p 1).toReal, ENNReal.toReal_pos (by simp [hp]) (by simp), ?_⟩
  rw [ENNReal.ofReal_toReal (by simp)]
  exact min_le_left _ _

private theorem exists_lt_le_ofReal (q : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ∃ r : ℝ, q < r ∧ p ≤ ENNReal.ofReal r :=
  ⟨max (q + 1) p.toReal, (lt_add_one q).trans_le (le_max_left _ _),
    (ENNReal.ofReal_toReal hp).ge.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

section Exponent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p s : ℝ≥0∞}

/-- An upper bound by the first moment gives one by every moment of order `p ≥ s`, if the first
moments of random sums in `X` are bounded by a multiple of their `s`-th moments. -/
private theorem le_mul_lawNorm_of_le_mul_lawNorm_one {K : ℝ≥0} (hK : MomentBound ν X 1 s K)
    (hsp : s ≤ p) {Q : ℝ≥0∞} {x : ι → X} (h : Q ≤ a * ν.lawNorm 1 x) :
    Q ≤ (a * K : ℝ≥0) * ν.lawNorm p x := by
  calc Q ≤ a * (K * ν.lawNorm p x) := by
        refine h.trans ?_
        gcongr
        exact (hK.lawNorm_le x).trans (by gcongr; exact lawNorm_mono_exponent hsp x)
    _ = (a * K : ℝ≥0) * ν.lawNorm p x := by push_cast; ring

/-- An upper bound for the moments of order `s` gives one with a finite constant for the moments of
order `p ≤ s`. -/
private theorem exists_lawNorm_le_mul_of_lawNorm_le (hps : p ≤ s) {A : ℝ≥0∞} (hA : A ≠ ∞)
    {Q : ∀ {n : ℕ}, (Fin n → X) → ℝ≥0∞} (h : ∀ {n : ℕ} (x : Fin n → X), ν.lawNorm s x ≤ A * Q x) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → X), ν.lawNorm p x ≤ C * Q x := by
  refine ⟨A.toNNReal, fun n x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hA]
  exact (lawNorm_mono_exponent hps x).trans (h x)

end Exponent

/-- In an inner product space, with the norm in place of the absolute value, the lattice square
function of a finite family is the second moment of its random sum, for every centred probability
law of second absolute moment one. -/
theorem latticePowerENorm_two_norm_eq_lawNorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (x : ι → H) :
    latticePowerENorm 2 (fun i ↦ ‖x i‖) = ν.lawNorm 2 x := by
  rw [latticePowerENorm_eq_ofReal_norm_toLp one_le_two, lawNorm_two_eq_ofReal_sqrt h0 h2,
    PiLp.norm_eq_of_L2]
  simp only [norm_norm]

end Scalar

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [HasSolidNorm E] [NormedSpace ℝ E] [IsOrderedModule ℝ E] [CompleteSpace E]

section Real

variable {μ ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **Lower Khintchine–Maurey inequality, real case.** For a centred probability law of second
absolute moment one, the norm of the lattice square function in a real Banach lattice is at most `a`
times the first moment of the random sum, if `a` is a multiplier between the second and the first
moment of scalar random sums. -/
theorem latticePowerENorm_two_le_mul_lawNorm_one (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (ha : MomentBound ν ℝ 2 1 a) (x : ι → E) :
    latticePowerENorm 2 x ≤ a * ν.lawNorm 1 x := by
  obtain ⟨u, hu, -⟩ := existsUnique_latticePower 2 x
  have hL2 : MemLp id 2 ν :=
    aestronglyMeasurable_id.memLp_two_of_integral_norm_sq_ne_zero (h2.trans_ne one_ne_zero)
  rw [hu.latticePowerENorm_eq, lawNorm_def]
  exact hu.eNorm_le_mul_eLpNorm_one_sum_smul one_le_two
    (fun _ ↦ integrable_eval (hL2.integrable one_le_two)) (ofReal_norm_toLp_two_le h0 h2 ha)

/-- **Lower Khintchine–Maurey inequality for real signs.** The norm of the lattice square function
in a real Banach lattice is at most `bestSignConstant 2 1` times the first moment of the random sum
with the unit probability law on the real line. -/
theorem latticePowerENorm_two_le_bestSignConstant_mul_lawNorm_one (hν : ν.IsUnitLaw) (x : ι → E) :
    latticePowerENorm 2 x ≤ bestSignConstant 2 1 * ν.lawNorm 1 x :=
  latticePowerENorm_two_le_mul_lawNorm_one hν.integral_id hν.integral_norm_sq
    (by simpa using hν.momentBound_two_left one_pos) x

variable [IsProbabilityMeasure μ]

/-- **Upper Khintchine–Maurey inequality, real case.** Let `ν` be a centred probability law of
second absolute moment one, and let `b` be a multiplier between the `r`-th and the second moment of
scalar random sums. In a real Banach lattice of cotype `q`, for some probability law `μ` on
`[-1, 1]` and `1 ≤ q < r`, the `r`-th moment of the random sum is at most
`q ^ (1 / q) * lorentzEmbeddingConstant q r * b` times the cotype constant times the norm of the
lattice square function. The cotype constant may be infinite. -/
theorem lawNorm_le_mul_cot_mul_latticePowerENorm_two (h0 : ∫ z, z ∂ν = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hqr : q < r)
    (hb : MomentBound ν ℝ (.ofReal r) 2 b) (x : ι → E) :
    ν.lawNorm (.ofReal r) x ≤ ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * b *
      cot E μ (.ofReal q) (.ofReal q) * latticePowerENorm 2 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine le_mul_cot_mul_of_forall (concavityConst_mul_ne_zero h2 hq hqr hb)
    (latticePowerENorm_eq_zero_iff.not.2 hx) fun C hC ↦ ?_
  obtain ⟨u, hu, -⟩ := existsUnique_latticePower 2 x
  rw [hu.latticePowerENorm_eq, lawNorm_def]
  exact (hu.eLpNorm_sum_smul_le_of_cot_le one_le_two hμ hq hqr hC
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
    (eLpNorm_sum_smul_le_mul_ofReal_norm h0 h2 hb)).trans_eq (by ring)

/-- **Upper Khintchine–Maurey inequality for real signs.** In a real Banach lattice of cotype `q`,
for some probability law `μ` on `[-1, 1]` and `1 ≤ q < ∞`, every moment of order at most `2q` of the
random sum with the unit probability law on the real line is at most `5 √q` times the cotype
constant times the norm of the lattice square function. -/
theorem lawNorm_le_five_mul_sqrt_mul_cot_mul_latticePowerENorm_two (hν : ν.IsUnitLaw)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q) {p : ℝ≥0∞} (hp : p ≤ .ofReal (2 * q)) (x : ι → E) :
    ν.lawNorm p x ≤ ENNReal.ofReal (5 * √q) * cot E μ (.ofReal q) (.ofReal q) *
      latticePowerENorm 2 x := by
  refine (lawNorm_mono_exponent hp x).trans
    ((lawNorm_le_mul_cot_mul_latticePowerENorm_two hν.integral_id hν.integral_norm_sq hμ hq
      (by linarith) (hν.momentBound_two_right (by linarith)) x).trans ?_)
  gcongr
  exact ofReal_concavityConst_mul_bestSignConstant_le hq

omit [IsProbabilityMeasure μ] in
/-- For real signs or standard real Gaussians and every moment of positive order, the norm of the
lattice square function in a real Banach lattice is at most a constant times the random norm,
uniformly over the finite families. No cotype is needed. -/
theorem exists_latticePowerENorm_two_le_mul_lawNorm (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E), latticePowerENorm 2 x ≤ C * ν.lawNorm p x := by
  obtain ⟨p', hp', hpp'⟩ := exists_pos_ofReal_le hp
  have ha : MomentBound ν ℝ 2 1 (kahaneConst 1 2) := by
    simpa using momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real (E := ℝ) hν one_pos two_pos
  have hE : MomentBound ν E 1 (.ofReal p') (kahaneConst p' 1) := by
    simpa using momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real (E := E) hν hp' one_pos
  exact ⟨_, fun n x ↦ le_mul_lawNorm_of_le_mul_lawNorm_one hE hpp'
    (latticePowerENorm_two_le_mul_lawNorm_one (hν.elim (·.integral_id) (·.integral_id))
      (hν.elim (·.integral_norm_sq) (·.integral_norm_sq)) ha x)⟩

/-- In a real Banach lattice of finite cotype, for real signs or standard real Gaussians and every
moment of finite order, the random norm is at most a constant times the norm of the lattice square
function, uniformly over the finite families. The cotype `1 ≤ q < ∞` refers to any probability law
`μ` on `[-1, 1]`. -/
theorem exists_lawNorm_le_mul_latticePowerENorm_two (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hE : cot E μ (.ofReal q) (.ofReal q) ≠ ∞) {p : ℝ≥0∞}
    (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E), ν.lawNorm p x ≤ C * latticePowerENorm 2 x := by
  obtain ⟨r, hqr, hpr⟩ := exists_lt_le_ofReal q hp
  have hb : MomentBound ν ℝ (.ofReal r) 2 (kahaneConst 2 r) := by
    simpa using momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real (E := ℝ) hν two_pos
      (by linarith : 0 < r)
  exact exists_lawNorm_le_mul_of_lawNorm_le hpr (by finiteness)
    (lawNorm_le_mul_cot_mul_latticePowerENorm_two (hν.elim (·.integral_id) (·.integral_id))
      (hν.elim (·.integral_norm_sq) (·.integral_norm_sq)) hμ hq hqr hb)

end Real

namespace LatticeComplexification

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (L : LatticeComplexification E Z)
  {μ ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- **Lower Khintchine–Maurey inequality, complex case.** For a centred probability law of second
absolute moment one, the norm of the lattice square function of the moduli in a complex Banach
lattice is at most `a` times the first moment of the random sum, if `a` is a multiplier between the
second and the first moment of complex random sums. -/
theorem latticePowerENorm_two_modulus_le_mul_lawNorm_one (h0 : ∫ z, z ∂ν = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (ha : MomentBound ν ℂ 2 1 a) (x : ι → Z) :
    latticePowerENorm 2 (fun i ↦ L.modulus (x i)) ≤ a * ν.lawNorm 1 x := by
  obtain ⟨u, hu, -⟩ := existsUnique_latticePower 2 fun i ↦ L.modulus (x i)
  have hL2 : MemLp id 2 ν :=
    aestronglyMeasurable_id.memLp_two_of_integral_norm_sq_ne_zero (h2.trans_ne one_ne_zero)
  rw [hu.latticePowerENorm_eq, lawNorm_def]
  exact L.eNorm_le_mul_eLpNorm_one_sum_smul hu one_le_two
    (fun _ ↦ integrable_eval (hL2.integrable one_le_two)) (ofReal_norm_toLp_two_le h0 h2 ha)

/-- **Lower Khintchine–Maurey inequality for phases.** The norm of the lattice square function of
the moduli in a complex Banach lattice is at most `bestSignConstant 2 1` times the first moment of
the random sum with the unit probability law on the complex plane. -/
theorem latticePowerENorm_two_modulus_le_bestSignConstant_mul_lawNorm_one (hν : ν.IsUnitLaw)
    (x : ι → Z) :
    latticePowerENorm 2 (fun i ↦ L.modulus (x i)) ≤ bestSignConstant 2 1 * ν.lawNorm 1 x :=
  L.latticePowerENorm_two_modulus_le_mul_lawNorm_one hν.integral_id hν.integral_norm_sq
    (by simpa using hν.momentBound_two_left one_pos) x

variable [IsProbabilityMeasure μ]

/-- **Upper Khintchine–Maurey inequality, complex case.** Let `ν` be a centred probability law of
second absolute moment one, and let `b` be a multiplier between the `r`-th and the second moment of
complex random sums. In a complex Banach lattice of cotype `q`, for some probability law `μ` on the
closed unit disc and `1 ≤ q < r`, the `r`-th moment of the random sum is at most
`q ^ (1 / q) * lorentzEmbeddingConstant q r * b` times the cotype constant times the norm of the
lattice square function of the moduli. The cotype constant may be infinite. -/
theorem lawNorm_le_mul_cot_mul_latticePowerENorm_two_modulus (h0 : ∫ z, z ∂ν = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hqr : q < r)
    (hb : MomentBound ν ℂ (.ofReal r) 2 b) (x : ι → Z) :
    ν.lawNorm (.ofReal r) x ≤ ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * b *
      cot Z μ (.ofReal q) (.ofReal q) * latticePowerENorm 2 fun i ↦ L.modulus (x i) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine le_mul_cot_mul_of_forall (concavityConst_mul_ne_zero h2 hq hqr hb)
    (L.latticePowerENorm_modulus_eq_zero_iff.not.2 hx) fun C hC ↦ ?_
  obtain ⟨u, hu, -⟩ := existsUnique_latticePower 2 fun i ↦ L.modulus (x i)
  rw [hu.latticePowerENorm_eq, lawNorm_def]
  exact (L.eLpNorm_sum_smul_le_of_cot_le hu one_le_two hμ hq hqr hC
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
    (eLpNorm_sum_smul_le_mul_ofReal_norm h0 h2 hb)).trans_eq (by ring)

/-- **Upper Khintchine–Maurey inequality for phases.** In a complex Banach lattice of cotype `q`,
for some probability law `μ` on the closed unit disc and `1 ≤ q < ∞`, every moment of order at most
`2q` of the random sum with the unit probability law on the complex plane is at most `5 √q` times
the cotype constant times the norm of the lattice square function of the moduli. -/
theorem lawNorm_le_five_mul_sqrt_mul_cot_mul_latticePowerENorm_two_modulus (hν : ν.IsUnitLaw)
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q) {p : ℝ≥0∞} (hp : p ≤ .ofReal (2 * q)) (x : ι → Z) :
    ν.lawNorm p x ≤ ENNReal.ofReal (5 * √q) * cot Z μ (.ofReal q) (.ofReal q) *
      latticePowerENorm 2 fun i ↦ L.modulus (x i) := by
  refine (lawNorm_mono_exponent hp x).trans
    ((L.lawNorm_le_mul_cot_mul_latticePowerENorm_two_modulus hν.integral_id hν.integral_norm_sq hμ
      hq (by linarith) (hν.momentBound_two_right (by linarith)) x).trans ?_)
  gcongr
  exact ofReal_concavityConst_mul_bestSignConstant_le hq

omit [IsProbabilityMeasure μ] in
/-- For uniform phases or standard complex Gaussians and every moment of positive order, the norm of
the lattice square function of the moduli in a complex Banach lattice is at most a constant times
the random norm, uniformly over the finite families. No cotype is needed. -/
theorem exists_latticePowerENorm_two_modulus_le_mul_lawNorm
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → Z),
      latticePowerENorm 2 (fun i ↦ L.modulus (x i)) ≤ C * ν.lawNorm p x := by
  obtain ⟨p', hp', hpp'⟩ := exists_pos_ofReal_le hp
  obtain ⟨a, ha⟩ : ∃ a, MomentBound ν ℂ 2 1 a := ⟨_, by
    simpa using momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := ℂ) (q := 2) hν one_pos
      le_rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, MomentBound ν Z 1 (.ofReal p') K := ⟨_, by
    simpa using momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := Z) (q := 1) hν hp' le_rfl⟩
  exact ⟨_, fun n x ↦ le_mul_lawNorm_of_le_mul_lawNorm_one hK hpp'
    (L.latticePowerENorm_two_modulus_le_mul_lawNorm_one (hν.elim (·.integral_id) (·.integral_id))
      (hν.elim (·.integral_norm_sq) (·.integral_norm_sq)) ha x)⟩

/-- In a complex Banach lattice of finite cotype, for uniform phases or standard complex Gaussians
and every moment of finite order, the random norm is at most a constant times the norm of the
lattice square function of the moduli, uniformly over the finite families. The cotype `1 ≤ q < ∞`
refers to any probability law `μ` on the closed unit disc. -/
theorem exists_lawNorm_le_mul_latticePowerENorm_two_modulus
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (hq : 1 ≤ q)
    (hZ : cot Z μ (.ofReal q) (.ofReal q) ≠ ∞) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → Z),
      ν.lawNorm p x ≤ C * latticePowerENorm 2 fun i ↦ L.modulus (x i) := by
  obtain ⟨r, hqr, hpr⟩ := exists_lt_le_ofReal q hp
  have hb : MomentBound ν ℂ (.ofReal r) 2 (4 * kahaneConst 1 r * kahaneConst 2 1) := by
    simpa using momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := ℂ) (q := r) hν two_pos
      le_rfl
  exact exists_lawNorm_le_mul_of_lawNorm_le hpr (by finiteness)
    (Q := fun {_} x ↦ latticePowerENorm 2 fun i ↦ L.modulus (x i))
    (L.lawNorm_le_mul_cot_mul_latticePowerENorm_two_modulus
      (hν.elim (·.integral_id) (·.integral_id))
      (hν.elim (·.integral_norm_sq) (·.integral_norm_sq)) hμ hq hqr hb)

end LatticeComplexification

end TauCeti
