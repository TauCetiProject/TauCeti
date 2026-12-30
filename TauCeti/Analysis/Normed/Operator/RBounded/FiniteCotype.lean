/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.TypeCotype.Gaussian
import TauCeti.Analysis.Normed.Module.TypeCotype.Symmetric
import TauCeti.Analysis.Normed.Module.TypeCotype.Universality
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.Coordinate.Gaussian
import TauCeti.Analysis.Normed.Operator.RBounded.Moment
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Gaussian bounds control R-bounds exactly under finite cotype

Let `u` be a unit probability law, that is, the law of uniform signs over `ℝ` or uniform phases over
`ℂ`, and let `g` be the standard Gaussian law over the same field. For every family of operators
the Gaussian bound is at most the R-bound, at each equal moment at least one
(`TauCeti.RBounded.familyBound_le_familyBound_of_symmetricLaw`). This file treats the reverse
estimate for families of operators from `X` to `Y`.

* `TauCeti.RBounded.eLpNorm_one_mul_familyBound_le_of_cot_le`: if `X` has Gaussian cotype `a` at
  moment `a`, for a finite `a ≥ 1`, with constant at most `A`, then `‖g‖₁` times the R-bound with
  input moment `a` and any output moment `p ≥ 1` is at most `12 √(a log (80 √a A))` times the
  Gaussian bound with the same moments. Nothing is assumed about `Y`: the comparison of Gaussian
  with unit sums that costs `‖g‖₁⁻¹` holds in every normed space, and only the reverse comparison
  on `X` uses cotype.
* `TauCeti.RBounded.sqrt_log_card_le_of_forall_familyBound_le`: if `C` times the Gaussian bound
  dominates the R-bound of every family of functionals on `X`, both at second moments, then an
  operator `T` from the supremum space `ι → 𝕜`, with `ι` finite, to `X` which is antilipschitz with
  constant `K` satisfies `√(log (card ι)) ≤ 2 C K ‖T‖`.
* `TauCeti.RBounded.familyBound_two_lt_top_of_cot_lt_top`: if `X` has finite cotype, every family of
  operators from `X` to `Y` with finite Gaussian bound has finite R-bound, both at second moments.
  Here `Y` is arbitrary.
* `TauCeti.RBounded.forall_familyBound_two_lt_top_iff_exists_cot_lt_top`: for a fixed nonzero space
  `Y`, for instance the scalar field, every family of operators from `X` to `Y` with finite Gaussian
  bound has finite R-bound, both at second moments, if and only if `X` has finite cotype.

For the converse in the last statement, suppose that finiteness of Gaussian bounds implies
finiteness of R-bounds. Rank-one operators reduce the implication to functionals on `X`, and taking
unions of rescaled families turns it into an estimate with one constant `C`
(`TauCeti.RBounded.forall_familyBound_lt_top_iff_exists_forall_le_mul`). If `X` had no finite
cotype, it would contain copies of all finite supremum spaces with uniform distortion. The
coordinate functionals of such a copy extend to `X` by the Hahn–Banach theorem. On `ℓ∞ⁿ` their
R-bound is `√n`, while `√(log n) / 2` times their Gaussian bound is at most `√n`, so `√(log n)`
would be bounded.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 8.1.3, pp. 166–167, and §8.6.b, 8.6.4–8.6.6, pp. 237–240.
* S. Kwapień, M. Veraar and L. Weis, *R-boundedness versus γ-boundedness*, Ark. Mat. 54 (2016),
  125–145.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {g u : Measure 𝕜} [IsProbabilityMeasure u]

/-- **R-bounds from Gaussian bounds at finite cotype.** Let `u` be a unit probability law and `g`
the standard Gaussian law. If `X` has Gaussian cotype constant at most `A` at exponent and moment
`a`, for a real `a ≥ 1`, then for every output moment `p ≥ 1` and input moment `a` the `u`-bound of
a family of operators from `X` to `Y`, multiplied by the first absolute moment of `g`, is at most
`12 √(a log (80 √a A))` times its `g`-bound. For nonzero `X` the logarithm is at least one. The
spaces need not be complete, `Y` is arbitrary, and the bounds may be infinite. -/
theorem eLpNorm_one_mul_familyBound_le_of_cot_le (hu : IsUnitLaw u)
    (hg : IsStandardGaussianLaw g) {a : ℝ} (ha : 1 ≤ a) {A : ℝ≥0}
    (hA : TypeCotype.cot X g (.ofReal a) (.ofReal a) ≤ A) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (S : Set (X →L[𝕜] Y)) :
    eLpNorm id 1 g * familyBound u p (.ofReal a) S ≤
      ENNReal.ofReal (12 * √(a * Real.log (80 * √a * A))) * familyBound g p (.ofReal a) S := by
  have := hg.isProbabilityMeasure
  have hone : eLpNorm id 1 g ≠ 0 := hg.eLpNorm_id_ne_zero one_ne_zero
  have htop : eLpNorm id 1 g ≠ ∞ := (hg.memLp_id ENNReal.one_ne_top).eLpNorm_ne_top
  lift eLpNorm id 1 g to ℝ≥0 using htop with c hc
  have hc0 : c ≠ 0 := by simpa using hone
  have h := familyBound_le_mul_of_lawNorm_le (μ := u) (ν := g) (p := p) (s := p)
    (q := .ofReal a) (r := .ofReal a) (A := c⁻¹)
    (B := (12 * √(a * Real.log (80 * √a * A))).toNNReal)
    (.inr (hg.eLpNorm_id_ne_zero (by simpa using zero_lt_one.trans_le ha)))
    (fun k (y : Fin k → Y) ↦ by
      rw [ENNReal.coe_inv hc0]
      refine (ENNReal.mul_le_iff_le_inv hone ENNReal.coe_ne_top).1 ?_
      simpa only [hc] using eLpNorm_one_mul_lawNorm_le hu hg.symmetricLaw hp y)
    (fun k x ↦ by
      simpa only [ENNReal.ofNNReal_toNNReal] using
        TypeCotype.lawNorm_le_sqrt_log_mul_of_isStandardGaussianLaw hg hu ha hA x) S
  rw [ENNReal.ofNNReal_toNNReal] at h
  calc
    _ ≤ (c : ℝ≥0∞) * ((c⁻¹ : ℝ≥0) * familyBound g p (.ofReal a) S *
        ENNReal.ofReal (12 * √(a * Real.log (80 * √a * A)))) := by gcongr
    _ = _ := by
      rw [ENNReal.coe_inv hc0, ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel hone ENNReal.coe_ne_top, one_mul, mul_comm]

/-- **Copies of finite supremum spaces.** Let `u` be a unit probability law and `g` the standard
Gaussian law. Suppose that for every family of functionals on `X` the `u`-bound is at most `C` times
the `g`-bound, both at second moments. Then each bounded operator `T : (ι → 𝕜) →L[𝕜] X`, with `ι`
finite, which is antilipschitz with constant `K` satisfies `√(log (card ι)) ≤ 2 C K ‖T‖`. Hence
copies of `ℓ∞ⁿ` in `X` have distortion at least of order `√(log n)`. -/
theorem sqrt_log_card_le_of_forall_familyBound_le (hu : IsUnitLaw u)
    (hg : IsStandardGaussianLaw g) {C : ℝ≥0}
    (hC : ∀ S : Set (StrongDual 𝕜 X), familyBound u 2 2 S ≤ C * familyBound g 2 2 S)
    {ι : Type*} [Fintype ι] {T : (ι → 𝕜) →L[𝕜] X} {K : ℝ≥0} (hT : AntilipschitzWith K T) :
    √(Real.log (Fintype.card ι)) ≤ 2 * C * K * ‖T‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, Real.sqrt_zero]
    positivity
  -- A left inverse `P` of `T` extends the coordinate functionals of the copy to all of `X`.
  obtain ⟨P, hPT, hP⟩ := AntilipschitzWith.exists_continuousLinearMap_pi_apply_eq
    (T := T.toLinearMap) hT (.id 𝕜 (ι → 𝕜))
  have hPK : ‖P‖ₑ ≤ K := by
    rw [eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    exact hP.trans (mul_le_of_le_one_right K.coe_nonneg ContinuousLinearMap.norm_id_le)
  let Φ : Set (StrongDual 𝕜 (ι → 𝕜)) := range (ContinuousLinearMap.proj (φ := fun _ : ι ↦ 𝕜))
  have hΦ : Φ ⊆ (· ∘L T) '' ((· ∘L P) '' Φ) := fun φ hφ ↦
    ⟨φ ∘L P, mem_image_of_mem _ hφ, ContinuousLinearMap.ext fun x ↦ congrArg φ (hPT x)⟩
  have hR : ENNReal.ofReal √(Fintype.card ι) ≤ ‖T‖ₑ * (C * (K * familyBound g 2 2 Φ)) := calc
    _ = familyBound u 2 2 Φ := (familyBound_range_proj hu).symm
    _ ≤ ‖T‖ₑ * familyBound u 2 2 ((· ∘L P) '' Φ) :=
      (familyBound_mono hΦ).trans (familyBound_image_comp_right_le T)
    _ ≤ ‖T‖ₑ * (C * (‖P‖ₑ * familyBound g 2 2 Φ)) := by
      gcongr
      exact (hC _).trans (by gcongr; exact familyBound_image_comp_right_le P)
    _ ≤ _ := by gcongr
  have hn : ENNReal.ofReal √(Fintype.card ι) ≠ 0 := by simp [Fintype.card_pos]
  have hlog : ENNReal.ofReal (√(Real.log (Fintype.card ι)) / 2) ≤ ‖T‖ₑ * (C * K) := by
    refine (ENNReal.mul_le_mul_iff_left hn ENNReal.ofReal_ne_top).1 ?_
    calc
      _ ≤ ENNReal.ofReal (√(Real.log (Fintype.card ι)) / 2) *
          (‖T‖ₑ * (C * (K * familyBound g 2 2 Φ))) := by gcongr
      _ = ‖T‖ₑ * (C * K) *
          (ENNReal.ofReal (√(Real.log (Fintype.card ι)) / 2) * familyBound g 2 2 Φ) := by ring
      _ ≤ _ := by gcongr; exact ofReal_sqrt_log_mul_familyBound_range_proj_le hg
  have hreal : √(Real.log (Fintype.card ι)) / 2 ≤ ‖T‖ * (C * K) := by
    simpa [ENNReal.toReal_mul] using (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 hlog
  linarith

/-- If the Gaussian bound dominates the R-bound of all families of functionals on `X` up to one
constant, both at second moments, then `X` has finite cotype. -/
private theorem exists_cot_lt_top_of_forall_familyBound_le (hu : IsUnitLaw u)
    (hg : IsStandardGaussianLaw g) {C : ℝ≥0}
    (hC : ∀ S : Set (StrongDual 𝕜 X), familyBound u 2 2 S ≤ C * familyBound g 2 2 S) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ TypeCotype.cot X u q q < ∞ := by
  by_contra hcot
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp ((6 * C) ^ 2))
  -- Embed `ℓ∞ⁿ` into `X` with distortion three.
  obtain ⟨T, hT⟩ := (TypeCotype.finitelyRepresentable_of_not_exists_cot_lt_top
    (F := Fin n → 𝕜) hu hcot).exists_continuousLinearMap ⊤ one_half_pos
  let e := (LinearIsometryEquiv.ofTop (R := 𝕜) (Fin n → 𝕜) ⊤ rfl).symm.toLinearIsometry
  let T' : (Fin n → 𝕜) →L[𝕜] X := T ∘L e.toContinuousLinearMap
  have hT' (x : Fin n → 𝕜) : (1 - 1 / 2) * ‖x‖ ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ (1 + 1 / 2) * ‖x‖ := by
    simpa only [T', ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      e.norm_map] using hT (e x)
  have hbelow : AntilipschitzWith 2 T' :=
    AddMonoidHomClass.antilipschitz_of_bound _ fun x ↦ by
      rw [NNReal.coe_ofNat]
      linarith [(hT' x).1]
  have habove : ‖T'‖ ≤ 3 / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by linarith [(hT' x).2]
  have h := sqrt_log_card_le_of_forall_familyBound_le hu hg hC hbelow
  rw [Fintype.card_fin, NNReal.coe_ofNat] at h
  have hlt : 6 * (C : ℝ) < √(Real.log n) :=
    Real.lt_sqrt_of_sq_lt ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hn)).2 hn)
  have hle : 2 * (C : ℝ) * 2 * ‖T'‖ ≤ 2 * C * 2 * (3 / 2) := by gcongr
  linarith

/-- **Finite Gaussian bounds give finite R-bounds under finite cotype.** Let `u` be a unit
probability law and `g` the standard Gaussian law. If `X` has finite cotype `q` for `u`, with
`2 ≤ q < ∞`, then every family of operators from `X` to `Y` with finite `g`-bound has finite
`u`-bound, both at second moments. The space `Y` is arbitrary and may be zero, and neither space
needs to be complete. -/
theorem familyBound_two_lt_top_of_cot_lt_top (hu : IsUnitLaw u)
    (hg : IsStandardGaussianLaw g) {q : ℝ≥0∞} (hq : 2 ≤ q) (hq' : q < ∞)
    (hcot : TypeCotype.cot X u q q < ∞) {S : Set (X →L[𝕜] Y)} (hS : familyBound g 2 2 S < ∞) :
    familyBound u 2 2 S < ∞ := by
  have := hg.isProbabilityMeasure
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, q = .ofReal a := ⟨q.toReal, (ENNReal.ofReal_toReal hq'.ne).symm⟩
  have ha : 2 ≤ a := by simpa using hq
  have h1 : (1 : ℝ≥0∞) ≤ .ofReal a := one_le_two.trans hq
  have hone : eLpNorm id 1 g ≠ 0 := hg.eLpNorm_id_ne_zero one_ne_zero
  -- Finite cotype for `u` gives finite Gaussian cotype.
  have hcotg : TypeCotype.cot X g (.ofReal a) (.ofReal a) ≠ ∞ :=
    (ENNReal.lt_top_of_mul_ne_top_right ((TypeCotype.eLpNorm_mul_cot_le_cot (E := X)
      hg.symmetricLaw hu.ae_norm_eq_one h1).trans_lt hcot).ne
        (hg.eLpNorm_id_ne_zero (zero_lt_one.trans_le h1).ne')).ne
  lift TypeCotype.cot X g (.ofReal a) (.ofReal a) to ℝ≥0 using hcotg with A hA
  have hmix : familyBound u 2 (.ofReal a) S < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right ((eLpNorm_one_mul_familyBound_le_of_cot_le hu hg
      (by linarith) hA.ge one_le_two S).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((familyBound_mono_exponent le_rfl hq).trans_lt hS))).ne hone
  -- Kahane's inequality on `X` lowers the input moment from `a` to two.
  have hK := hu.momentBound_mul_div (E := X) one_le_two ha
  rw [ENNReal.ofReal_ofNat] at hK
  refine (familyBound_le_mul_of_momentBound (s := 2) (r := .ofReal a) (A := 1) (.inr ?_)
    (momentBound_iff.2 fun n x ↦ by simp) hK).trans_lt ?_
  · simp [hu.eLpNorm_id (zero_lt_one.trans_le h1).ne']
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hmix) ENNReal.coe_lt_top

/-- **Gaussian bounds control R-bounds exactly under finite cotype.** Let `u` be a unit probability
law, `g` the standard Gaussian law, and `Y` a fixed nonzero normed space, for instance the scalar
field. Every family of operators from `X` to `Y` with finite `g`-bound has finite `u`-bound, both at
second moments, if and only if `X` has finite cotype for `u`. Neither space needs to be complete. In
particular the condition does not depend on `Y`. -/
theorem forall_familyBound_two_lt_top_iff_exists_cot_lt_top [Nontrivial Y] (hu : IsUnitLaw u)
    (hg : IsStandardGaussianLaw g) :
    (∀ S : Set (X →L[𝕜] Y), familyBound g 2 2 S < ∞ → familyBound u 2 2 S < ∞) ↔
      ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ TypeCotype.cot X u q q < ∞ := by
  refine ⟨fun h ↦ ?_, fun ⟨q, hq, hq', hcot⟩ S hS ↦
    familyBound_two_lt_top_of_cot_lt_top hu hg hq hq' hcot hS⟩
  have := hg.isProbabilityMeasure
  have := hg.symmetricLaw.isNegInvariant
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  -- Rank-one operators with range spanned by `y` transfer the implication to functionals.
  have hdual (S : Set (StrongDual 𝕜 X)) (hS : familyBound g 2 2 S < ∞) :
      familyBound u 2 2 S < ∞ := by
    have hSy := h ((fun f : StrongDual 𝕜 X ↦ f.smulRight y) '' S) (by
      rw [familyBound_image_smulRight]
      exact ENNReal.mul_lt_top eNorm_lt_top hS)
    rw [familyBound_image_smulRight] at hSy
    exact ENNReal.lt_top_of_mul_ne_top_right hSy.ne (eNorm_ne_zero.2 hy)
  obtain ⟨C, hC⟩ := (forall_familyBound_lt_top_iff_exists_forall_le_mul one_le_two).1 hdual
  exact exists_cot_lt_top_of_forall_familyBound_le hu hg hC

end TauCeti.RBounded
