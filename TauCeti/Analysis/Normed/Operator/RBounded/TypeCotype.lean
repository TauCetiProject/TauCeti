/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Exponent.Two
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Data.ENNReal.Mul

/-!
# Family bounds from type and cotype

A uniform operator bound controls a randomized family bound through the type constant
of the output space and the cotype constant of the input space. The sequence exponent
is the same on both sides, while the two random moments may differ. The estimate applies
to arbitrary coefficient laws and includes infinite optimal constants.

For centered laws with finite nonzero second moment, a family between inner product
spaces has second-moment family bound exactly its uniform operator bound. In particular
this identifies both the R-bound and the Gaussian bound between Hilbert spaces, without
requiring completeness or excluding zero spaces.

For a centered law with finite second moment, rank-one families give scaled tests for the
type and cotype constants at sequence exponent two. With a fixed functional `l` and
outputs in the unit ball, the family `{l.smulRight y | ‖y‖ ≤ 1}` has bound `‖l‖ₑ` times the type
constant of `Y`, divided by the `L²` norm `eLpNorm id 2 ν` of the law (both sides are zero when
that norm vanishes). With a fixed output `y` and functionals in the unit ball,
`{f.smulRight y | ‖f‖ ≤ 1}` has bound `‖y‖ₑ` times that `L²` norm times the cotype constant of
`X`. The type test allows any output moment, and the cotype test allows any input moment.
For laws with `L²` norm one, unit functionals and unit output vectors recover the respective
constants exactly. Uniform signs or phases and standard Gaussians have this normalization. Hence,
for a centered law with finite nonzero second moment and between nonzero spaces, every uniformly
bounded family has finite second-moment family bound exactly when `X` has cotype two and `Y` has
type two. Every uniformly bounded family is contained in a multiple of the closed unit ball of
`X →L[𝕜] Y`, so it suffices to test the ball. For `Y = X` the ball has finite family bound exactly
when `X` has type two and cotype two, and here `X` may be zero.

The main statements are:

* `TauCeti.RBounded.familyBound_le_tau_mul_cot`: the bound by type, cotype and the uniform
  operator bound.
* `TauCeti.RBounded.familyBound_closedBall_le`: the bound by type and cotype for the closed unit
  ball of operators.
* `TauCeti.RBounded.familyBound_two_eq_iSup_eNorm`: the Hilbert space case.
* `TauCeti.RBounded.familyBound_smulRight_image_closedBall` and
  `TauCeti.RBounded.familyBound_smulRight_const_image_closedBall`: the rank-one tests for type
  and cotype.
* `TauCeti.RBounded.forall_familyBound_two_lt_top_iff`: uniformly bounded families have finite
  family bound exactly under cotype two of `X` and type two of `Y`.
* `MeasureTheory.MemLp.familyBound_closedBall_two_lt_top_iff` and
  `MeasureTheory.MemLp.familyBound_closedBall_self_two_lt_top_iff`: the closed unit ball of
  operators has finite family bound under the same condition.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6.a, 8.6.1–8.6.2, pp. 234–235.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Pointwise

namespace TauCeti.RBounded

section NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q r : ℝ≥0∞} {S : Set (X →L[𝕜] Y)}

/-- The output type and input cotype constants at a common sequence exponent bound
the two-moment family bound by their product times the uniform operator bound.
No symmetry, probability, or moment-finiteness assumption on the coefficient law is needed. -/
theorem familyBound_le_tau_mul_cot [Fact (1 ≤ r)] :
    familyBound ν p q S ≤
      TypeCotype.tau Y ν r p * TypeCotype.cot X ν r q * ⨆ T ∈ S, ‖T‖ₑ := by
  classical
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  let M : ℝ≥0 := Finset.univ.sup fun i ↦ ‖T i‖₊
  have hM (i : Fin k) : ‖T i‖₊ ≤ M := Finset.le_sup (f := fun i ↦ ‖T i‖₊) (by simp)
  have hMS : (M : ℝ≥0∞) ≤ ⨆ T ∈ S, ‖T‖ₑ := by
    simp only [M, ENNReal.coe_finset_sup]
    exact Finset.sup_le fun i _ ↦ le_iSup_of_le (T i) (le_iSup_of_le (hT i) le_rfl)
  let L := ENNReal.ofReal ‖WithLp.toLp r x‖
  by_cases hL : L = 0
  · have hx : x = 0 := by
      simpa using PiLp.norm_eq_zero_iff.mp
        ((ENNReal.ofReal_eq_zero.mp hL).antisymm (norm_nonneg _))
    have hz : (fun i ↦ T i (x i)) = 0 := by ext i; simp [hx]
    rw [hz, lawNorm_zero, ENNReal.zero_div]
    exact zero_le
  have hseq : ENNReal.ofReal ‖WithLp.toLp r (fun i ↦ T i (x i))‖ ≤ (M : ℝ≥0∞) * L :=
    (ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _)).mpr
      (PiLp.norm_le_mul_of_forall_norm_le_mul fun i ↦
        ((T i).le_opNorm (x i)).trans
          (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _)))
  have hout : lawNorm ν p (fun i ↦ T i (x i)) ≤
      (TypeCotype.tau Y ν r p * M) * L := by
    simpa only [mul_assoc] using (TypeCotype.lawNorm_le_tau_mul
      (fun i ↦ T i (x i))).trans (mul_le_mul_right hseq _)
  calc
    _ = (lawNorm ν p (fun i ↦ T i (x i)) / L) * (L / lawNorm ν q x) := by
      rw [ENNReal.div_mul_div_cancel hL ENNReal.ofReal_ne_top]
    _ ≤ (TypeCotype.tau Y ν r p * M) * TypeCotype.cot X ν r q :=
      mul_le_mul' (ENNReal.div_le_of_le_mul hout)
        ((TypeCotype.div_le_cotypeAt x).trans (TypeCotype.cotypeAt_le_cot k))
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_right hMS _

/-- The closed unit ball of the operators from `X` to `Y` has two-moment family bound at most the
product of the type constant of `Y` and the cotype constant of `X` at a common sequence exponent,
for every coefficient law. This is `TauCeti.RBounded.familyBound_le_tau_mul_cot` for the operators
of norm at most one. -/
theorem familyBound_closedBall_le [Fact (1 ≤ r)] :
    familyBound ν p q (Metric.closedBall (0 : X →L[𝕜] Y) 1) ≤
      TypeCotype.tau Y ν r p * TypeCotype.cot X ν r q := by
  refine familyBound_le_tau_mul_cot.trans
    (mul_le_of_le_one_right zero_le (iSup₂_le fun T hT ↦ ?_))
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  exact mem_closedBall_zero_iff.1 hT

end NormedField

section InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {S : Set (X →L[𝕜] Y)}

/-- Between inner product spaces, a centered law with finite nonzero second moment gives
family bound equal to the uniform operator bound. This includes empty families, unbounded
families, and zero domain or codomain. -/
theorem familyBound_two_eq_iSup_eNorm
    (hν : MemLp id 2 ν) (hcenter : ∫ z, z ∂ν = 0) (h0 : eLpNorm id 2 ν ≠ 0) :
    familyBound ν 2 2 S = ⨆ T ∈ S, ‖T‖ₑ := by
  have ht := TypeCotype.tau_two_two_le (H := Y) hν hcenter
  have hc := TypeCotype.cot_two_two_le (H := X) hν hcenter
  refine le_antisymm ?_ (iSup_eNorm_le_familyBound h0 hν.eLpNorm_ne_top)
  calc
    familyBound ν 2 2 S ≤
        TypeCotype.tau Y ν 2 2 * TypeCotype.cot X ν 2 2 * ⨆ T ∈ S, ‖T‖ₑ :=
      familyBound_le_tau_mul_cot
    _ ≤ eLpNorm id 2 ν * (eLpNorm id 2 ν)⁻¹ * ⨆ T ∈ S, ‖T‖ₑ := by gcongr
    _ = _ := by rw [ENNReal.mul_inv_cancel h0 hν.eLpNorm_ne_top, one_mul]

end InnerProductSpace

section RankOne

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q : ℝ≥0∞}

/-- The upper estimate in `familyBound_smulRight_image_closedBall`: the output type constant
bounds the outputs by the Euclidean norm of the scalars `l xᵢ`. Orthogonality identifies
their second-moment random norm with that Euclidean norm multiplied by `eLpNorm id 2 ν`. -/
private theorem familyBound_smulRight_image_closedBall_le (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (hσ : eLpNorm id 2 ν ≠ 0) (l : StrongDual 𝕜 X) :
    familyBound ν p 2 (l.smulRight '' Metric.closedBall (0 : Y) 1) ≤
      ‖l‖ₑ * TypeCotype.tau Y ν 2 p / eLpNorm id 2 ν := by
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  choose y hy hTy using hT
  obtain rfl : T = fun i ↦ l.smulRight (y i) := funext fun i ↦ (hTy i).symm
  simp only [ContinuousLinearMap.smulRight_apply]
  have hseq : ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ l (x i) • y i)‖ ≤
      ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ l (x i))‖ := by
    refine ENNReal.ofReal_le_ofReal (PiLp.norm_mono fun i ↦ ?_)
    simpa [norm_smul] using
      mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 (hy i))
  have hl : eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ l (x i))‖ ≤
      ‖l‖ₑ * lawNorm ν 2 x := by
    rw [← lawNorm_two_eq hν h0, ← ofReal_norm]
    exact l.toLinearMap.lawNorm_comp_le l.le_opNorm x
  calc lawNorm ν p (fun i ↦ l (x i) • y i)
      ≤ TypeCotype.tau Y ν 2 p * ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ l (x i))‖ :=
        (TypeCotype.lawNorm_le_tau_mul _).trans (by gcongr)
    _ = TypeCotype.tau Y ν 2 p *
          (eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ l (x i))‖) *
            (eLpNorm id 2 ν)⁻¹ := by
        rw [mul_comm (eLpNorm id 2 ν), ← mul_assoc, mul_assoc _ (eLpNorm id 2 ν),
          ENNReal.mul_inv_cancel hσ hν.eLpNorm_ne_top, mul_one]
    _ ≤ TypeCotype.tau Y ν 2 p * (‖l‖ₑ * lawNorm ν 2 x) * (eLpNorm id 2 ν)⁻¹ := by gcongr
    _ = ‖l‖ₑ * TypeCotype.tau Y ν 2 p / eLpNorm id 2 ν * lawNorm ν 2 x := by
        rw [div_eq_mul_inv]; ring

/-- The test behind the lower estimate in `familyBound_smulRight_image_closedBall`: the inputs
`‖wᵢ‖ • x₀` and the operators `l.smulRight (‖wᵢ‖⁻¹ • wᵢ)` produce the outputs `l x₀ • wᵢ`. -/
private theorem enorm_apply_mul_lawNorm_le (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    {l : StrongDual 𝕜 X}
    (hF : familyBound ν p 2 (l.smulRight '' Metric.closedBall (0 : Y) 1) ≠ ∞)
    (x₀ : X) {n : ℕ} (w : Fin n → Y) :
    ‖l x₀‖ₑ * lawNorm ν p w ≤ familyBound ν p 2 (l.smulRight '' Metric.closedBall (0 : Y) 1) *
      eLpNorm id 2 ν * ‖x₀‖ₑ * ENNReal.ofReal ‖WithLp.toLp 2 w‖ := by
  let y : Fin n → Y := fun i ↦ ((‖w i‖ : 𝕜))⁻¹ • w i
  have hy (i : Fin n) : y i ∈ Metric.closedBall (0 : Y) 1 := by
    rcases eq_or_ne (w i) 0 with h | h
    · simp [y, h]
    · simp [y, norm_smul, h]
  have hout : (fun i ↦ l.smulRight (y i) (((‖w i‖ : 𝕜)) • x₀)) = l x₀ • w := by
    funext i
    rcases eq_or_ne (w i) 0 with h | h
    · simp [y, h]
    · simp only [y, ContinuousLinearMap.smulRight_apply, map_smul, smul_smul, Pi.smul_apply]
      rw [mul_left_comm, mul_inv_cancel₀ (by simpa using h), mul_one]
  have hin : lawNorm ν 2 (fun i ↦ ((‖w i‖ : 𝕜)) • x₀) =
      eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 w‖ * ‖x₀‖ₑ := by
    rw [lawNorm_smul_const, lawNorm_two_eq hν h0,
      PiLp.norm_eq_of_forall_norm_eq (y := WithLp.toLp 2 w) fun i ↦ by simp]
  have h := lawNorm_le_familyBound_mul hF (T := fun i ↦ l.smulRight (y i))
    (fun i ↦ ⟨y i, hy i, rfl⟩) (hν.lawNorm_ne_top (fun i ↦ ((‖w i‖ : 𝕜)) • x₀))
  rw [hout, lawNorm_smul, hin] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **Rank-one test for type.** For a centered law with finite second moment, the rank-one
operators `l.smulRight y` with a fixed functional `l` and `‖y‖ ≤ 1` have family bound with
output moment `p` and input moment two equal to `‖l‖ₑ * tau Y ν 2 p / eLpNorm id 2 ν`.
When the second moment vanishes both sides are zero.
For uniform signs or phases and standard Gaussians the second moment is one, so a unit functional
gives exactly the type-two constant of `Y` at moment `p`. -/
theorem familyBound_smulRight_image_closedBall (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (l : StrongDual 𝕜 X) :
    familyBound ν p 2 (l.smulRight '' Metric.closedBall (0 : Y) 1) =
      ‖l‖ₑ * TypeCotype.tau Y ν 2 p / eLpNorm id 2 ν := by
  rcases eq_or_ne (eLpNorm id 2 ν) 0 with hσ | hσ
  · -- A law with zero second moment is a.e. zero, so every random norm and both sides vanish.
    have hw {n : ℕ} (w : Fin n → Y) : lawNorm ν p w = 0 :=
      lawNorm_eq_zero_of_eLpNorm_eq_zero two_ne_zero hσ w
    have ht : TypeCotype.tau Y ν 2 p = 0 :=
      nonpos_iff_eq_zero.1 <| TypeCotype.tau_le_iff.2 fun n w ↦ by simp [hw]
    rw [ht, mul_zero, ENNReal.zero_div]
    exact nonpos_iff_eq_zero.1 <| familyBound_le_of_forall fun k T _ x ↦ by simp [hw]
  refine le_antisymm (familyBound_smulRight_image_closedBall_le hν h0 hσ l) ?_
  set F := familyBound ν p 2 (l.smulRight '' Metric.closedBall (0 : Y) 1)
  rcases eq_or_ne F ∞ with hF | hF
  · rw [hF]
    exact le_top
  refine ENNReal.div_le_of_le_mul ?_
  rcases eq_or_ne ‖l‖ₑ 0 with hl0 | hl0
  · simp [hl0]
  -- Bound `tau` by testing each tuple `w`, after taking the supremum over `x₀` in the test.
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hl0) (.inl eNorm_ne_top)]
  refine TypeCotype.tau_le_iff.2 fun n w ↦ ?_
  rcases eq_or_ne (lawNorm ν p w) 0 with hw | hw
  · simp [hw]
  have hwt : lawNorm ν p w ≠ ∞ := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, l x₀ ≠ 0 := by
      by_contra! h
      have hl : l = 0 := by ext x; exact h x
      exact hl0 (by rw [← ofReal_norm, hl, norm_zero, ENNReal.ofReal_zero])
    have h := enorm_apply_mul_lawNorm_le hν h0 hF x₀ w
    have hfin : F * eLpNorm id 2 ν * ‖x₀‖ₑ * ENNReal.ofReal ‖WithLp.toLp 2 w‖ ≠ ∞ := by
      finiteness
    intro hwtop
    rw [hwtop, ENNReal.mul_top (eNorm_ne_zero.2 hx₀)] at h
    exact hfin (top_le_iff.1 h)
  have hlw : ‖l‖ₑ ≤
      F * eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 w‖ / lawNorm ν p w := by
    refine l.opENorm_le_bound fun x₀ ↦ ?_
    rw [show F * eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 w‖ / lawNorm ν p w * ‖x₀‖ₑ =
        F * eLpNorm id 2 ν * ‖x₀‖ₑ * ENNReal.ofReal ‖WithLp.toLp 2 w‖ / lawNorm ν p w by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring,
      ENNReal.le_div_iff_mul_le (.inl hw) (.inl hwt)]
    exact enorm_apply_mul_lawNorm_le hν h0 hF x₀ w
  rw [ENNReal.le_div_iff_mul_le (.inl hw) (.inl hwt)] at hlw
  rw [show F * eLpNorm id 2 ν / ‖l‖ₑ * ENNReal.ofReal ‖WithLp.toLp 2 w‖ =
      F * eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 w‖ / ‖l‖ₑ by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring,
    ENNReal.le_div_iff_mul_le (.inl hl0) (.inl eNorm_ne_top), mul_comm]
  exact hlw

/-- **Rank-one test for cotype.** For a centered law with finite second moment, the rank-one
operators `f.smulRight y` with a fixed output vector `y` and `‖f‖ ≤ 1` have family bound with
output moment two and input moment `q` equal to `‖y‖ₑ * eLpNorm id 2 ν * cot X ν 2 q`.
For uniform signs or phases and standard Gaussians the second moment is one, so a unit vector
gives exactly the cotype-two constant of `X` at moment `q`. -/
theorem familyBound_smulRight_const_image_closedBall (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (y : Y) :
    familyBound ν 2 q ((fun f : StrongDual 𝕜 X ↦ f.smulRight y) '' Metric.closedBall 0 1) =
      ‖y‖ₑ * eLpNorm id 2 ν * TypeCotype.cot X ν 2 q := by
  have hout {n : ℕ} (a : Fin n → 𝕜) : lawNorm ν 2 (fun i ↦ a i • y) =
      eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 a‖ * ‖y‖ₑ := by
    rw [lawNorm_smul_const, lawNorm_two_eq hν h0]
  refine le_antisymm ?_ ?_
  · rw [familyBound_def]
    refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
    choose f hf hTf using hT
    obtain rfl : T = fun i ↦ (f i).smulRight y := funext fun i ↦ (hTf i).symm
    simp only [ContinuousLinearMap.smulRight_apply, hout]
    have hseq : ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ f i (x i))‖ ≤
        ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
      refine ENNReal.ofReal_le_ofReal (PiLp.norm_mono fun i ↦ ?_)
      simpa using ((f i).le_opNorm (x i)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 (hf i)))
    calc eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ f i (x i))‖ * ‖y‖ₑ /
          lawNorm ν q x
        ≤ eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 x‖ * ‖y‖ₑ / lawNorm ν q x := by
          gcongr
      _ = ‖y‖ₑ * eLpNorm id 2 ν * (ENNReal.ofReal ‖WithLp.toLp 2 x‖ / lawNorm ν q x) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ _ := by
          gcongr
          exact (TypeCotype.div_le_cotypeAt x).trans (TypeCotype.cotypeAt_le_cot k)
  rw [TypeCotype.cot_def, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  rw [TypeCotype.cotypeAt_def, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  -- Test `x` against norming functionals `fᵢ`; the outputs are `‖xᵢ‖ • y`.
  choose f hf hfx using fun i ↦ exists_dual_vector'' 𝕜 (x i)
  refine le_trans (le_of_eq ?_) (div_le_familyBound (T := fun i ↦ (f i).smulRight y)
    (S := (fun f : StrongDual 𝕜 X ↦ f.smulRight y) '' Metric.closedBall 0 1)
    (fun i ↦ ⟨f i, mem_closedBall_zero_iff.2 (hf i), rfl⟩) x)
  simp only [ContinuousLinearMap.smulRight_apply, hfx, hout]
  rw [PiLp.norm_eq_of_forall_norm_eq (x := WithLp.toLp 2 fun i ↦ ((‖x i‖ : ℝ) : 𝕜))
    (y := WithLp.toLp 2 x) fun i ↦ by simp, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **Uniform bounds versus type and cotype.** For a centered law with finite nonzero second
moment and nonzero spaces `X` and `Y`, every uniformly bounded family of operators `X →L[𝕜] Y` has
finite second-moment family bound exactly when `X` has cotype two and `Y` has type two. -/
theorem forall_familyBound_two_lt_top_iff [Nontrivial X] [Nontrivial Y] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (hσ : eLpNorm id 2 ν ≠ 0) :
    (∀ S : Set (X →L[𝕜] Y), ⨆ T ∈ S, ‖T‖ₑ < ∞ → familyBound ν 2 2 S < ∞) ↔
      TypeCotype.cot X ν 2 2 < ∞ ∧ TypeCotype.tau Y ν 2 2 < ∞ := by
  have hσt : eLpNorm id 2 ν ≠ ∞ := hν.eLpNorm_ne_top
  refine ⟨fun h ↦ ?_, fun ⟨hc, ht⟩ S hS ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : X)
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    obtain ⟨l, hl, -⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.2 hx)
    have hnorm {f : StrongDual 𝕜 X} {v : Y} {C : ℝ} (hf : ‖f‖ ≤ 1) (hv : ‖v‖ ≤ C) :
        ‖f.smulRight v‖ₑ ≤ ENNReal.ofReal C := by
      rw [← ofReal_norm, ContinuousLinearMap.norm_smulRight_apply]
      exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (norm_nonneg _) hf).trans hv)
    have hcot := h ((fun f : StrongDual 𝕜 X ↦ f.smulRight y) '' Metric.closedBall 0 1)
      ((iSup₂_le fun T hT ↦ by
        obtain ⟨f, hf, rfl⟩ := hT
        exact hnorm (mem_closedBall_zero_iff.1 hf) le_rfl).trans_lt ENNReal.ofReal_lt_top)
    have htau := h (l.smulRight '' Metric.closedBall (0 : Y) 1)
      ((iSup₂_le fun T hT ↦ by
        obtain ⟨v, hv, rfl⟩ := hT
        exact hnorm hl.le (mem_closedBall_zero_iff.1 hv)).trans_lt ENNReal.ofReal_lt_top)
    rw [familyBound_smulRight_const_image_closedBall hν h0 y] at hcot
    rw [familyBound_smulRight_image_closedBall hν h0 l, ← ofReal_norm, hl,
      ENNReal.ofReal_one, one_mul] at htau
    refine ⟨?_, ?_⟩
    · refine lt_top_iff_ne_top.2 fun hc ↦ hcot.ne ?_
      rw [hc, ENNReal.mul_top (mul_ne_zero (eNorm_ne_zero.2 hy) hσ)]
    · rw [← ENNReal.div_mul_cancel (b := TypeCotype.tau Y ν 2 2) hσ hσt]
      exact ENNReal.mul_lt_top htau hσt.lt_top
  · exact familyBound_le_tau_mul_cot.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ht hc) hS)

/-- **R-boundedness of the operator ball.** For a centered coefficient law with finite nonzero
second moment and nonzero spaces, the closed unit ball of the bounded operators from `X` to `Y`
has finite family bound at the second moments exactly when `X` has cotype two and `Y` has type
two. -/
theorem _root_.MeasureTheory.MemLp.familyBound_closedBall_two_lt_top_iff [Nontrivial X]
    [Nontrivial Y] (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hσ : eLpNorm id 2 ν ≠ 0) :
    familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] Y) 1) < ∞ ↔
      TypeCotype.cot X ν 2 2 < ∞ ∧ TypeCotype.tau Y ν 2 2 < ∞ := by
  refine ⟨fun h ↦ (forall_familyBound_two_lt_top_iff hν h0 hσ).1 fun S hS ↦ ?_,
    fun ⟨hc, ht⟩ ↦ familyBound_closedBall_le.trans_lt (ENNReal.mul_lt_top ht hc)⟩
  -- A uniformly bounded family is contained in a multiple of the unit ball.
  have hb : Bornology.IsBounded S := isBounded_iff_forall_norm_le.2
    ⟨(⨆ T ∈ S, ‖T‖ₑ).toReal, fun T hT ↦ by
      simpa only [toReal_eNorm] using ENNReal.toReal_mono hS.ne
        (le_iSup₂ (f := fun (T : X →L[𝕜] Y) (_ : T ∈ S) ↦ ‖T‖ₑ) T hT)⟩
  obtain ⟨a, ha⟩ := (NormedSpace.isBounded_iff_subset_smul_closedBall 𝕜).1 hb
  refine (familyBound_mono ha).trans_lt ?_
  rw [familyBound_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top h

/-- For a centered coefficient law with finite nonzero second moment, the closed unit ball of the
bounded operators on `X` has finite family bound at the second moments exactly when `X` has type
two and cotype two. The zero space is included. -/
theorem _root_.MeasureTheory.MemLp.familyBound_closedBall_self_two_lt_top_iff
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hσ : eLpNorm id 2 ν ≠ 0) :
    familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) < ∞ ↔
      TypeCotype.tau X ν 2 2 < ∞ ∧ TypeCotype.cot X ν 2 2 < ∞ := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have h : familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) = 0 := by
      refine nonpos_iff_eq_zero.1 ((familyBound_closedBall_le (r := 2)).trans ?_)
      simp
    simp [h]
  · rw [hν.familyBound_closedBall_two_lt_top_iff h0 hσ, and_comm]

end RankOne

end TauCeti.RBounded
