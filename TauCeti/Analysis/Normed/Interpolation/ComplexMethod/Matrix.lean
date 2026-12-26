/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Scalar matrices on finite `ℓ^q` sums of the complex interpolation space

Let `(X₀, X₁)` be a compatible couple of complex normed spaces, `0 < θ < 1`, `1 ≤ q₀, q₁ ≤ ∞`
and `1 / q = (1 - θ) / q₀ + θ / q₁`, and write `[X₀, X₁]_θ` for Calderón's complex interpolation
space `TauCeti.CompatibleCouple.ComplexMethodSpace θ`. Let `ι` and `κ` be finite index types with
finite measures `ρ` and `σ`, and `k : κ → ι → ℂ` a scalar matrix, acting on finite families by
`x ↦ (∑ i, k j i • x i)ⱼ`. If this matrix maps `L^{q₀}(ρ; X₀)` to `L^{q₀}(σ; X₀)` with constant
`C₀` and `L^{q₁}(ρ; X₁)` to `L^{q₁}(σ; X₁)` with constant `C₁`, then it maps
`L^q(ρ; [X₀, X₁]_θ)` to `L^q(σ; [X₀, X₁]_θ)` with constant `C₀ ^ (1 - θ) C₁ ^ θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le`). For the counting measures
this is the bound on finite `ℓ^q` sums
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_toLp_sum_smul_le`).

On a finite measure space the `Lʳ` seminorm of a family is the `ℓʳ` norm of the family weighted
by `ρ {i} ^ (1 / r)`, with weight zero on null atoms
(`MeasureTheory.eLpNorm_eq_enorm_toLp_smul`). The exponent of these weights depends on `r`, so
the matrix conjugated by them is interpolated as an analytic family: the matrices
`σ {j} ^ ((1 - z) / q₀ + z / q₁) k j i ρ {i} ^ (-((1 - z) / q₀ + z / q₁))`, with entries zero on
null atoms, act on the couples `(ℓ^{q₀}(ι; X₀), ℓ^{q₁}(ι; X₁))` and
`(ℓ^{q₀}(κ; X₀), ℓ^{q₁}(κ; X₁))`. On the line `re z = 0` they differ from the conjugate by the
`L^{q₀}` weights only by unimodular diagonal factors, so they are bounded by `C₀` there, and
likewise by `C₁` on `re z = 1`. Stein's interpolation theorem
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_analyticFamilyMap_le`) and the isometric
identification `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ = ℓ^q([X₀, X₁]_θ)`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpEquiv`) bound the matrix at `z = θ` on
`ℓ^q([X₀, X₁]_θ)`. Columns on null atoms of `ρ` vanish on the atoms of `σ` unless `X₀ = 0`, in
which case `[X₀, X₁]_θ = 0`.

Operators built from conditional expectations on a finite probability space act by one scalar
matrix on functions with values in every Banach space, so their endpoint bounds pass to the
complex interpolation space.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.1 (Theorem 4.1.2) and §5.1 (Theorem 5.1.2).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2.
* E. M. Stein, *Interpolation of linear operators*, Trans. Amer. Math. Soc. 83 (1956), 482–492.
-/

public noncomputable section

open MeasureTheory Set Complex.HadamardThreeLines TauCeti.Complex.HadamardThreeLines
open scoped ENNReal NNReal

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] {θ : ℝ}

/-- The matrix `k` acting on `ι → V`. The matrices acting on `ℓ^{q₀}(X₀)` and on `ℓ^{q₁}(X₁)` are
its restrictions. -/
private def ambientMatrix (V : Type*) [AddCommGroup V] [Module ℂ V] (k : κ → ι → ℂ) :
    (ι → V) →ₗ[ℂ] κ → V :=
  LinearMap.pi fun j => ∑ i, k j i • LinearMap.proj i

omit [ContinuousAdd V] [T1Space V] [Fintype κ] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] in
private theorem piLp_embed₀_matrixCLM (k : κ → ι → ℂ) (x : PiLp q₀ fun _ : ι => X₀) :
    (C.piLp κ q₀ q₁).embed₀ (PiLp.matrixCLM q₀ X₀ k x) =
      ambientMatrix V k ((C.piLp ι q₀ q₁).embed₀ x) := by
  ext j
  simp [ambientMatrix]

omit [ContinuousAdd V] [T1Space V] [Fintype κ] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] in
private theorem piLp_embed₁_matrixCLM (k : κ → ι → ℂ) (x : PiLp q₁ fun _ : ι => X₁) :
    (C.piLp κ q₀ q₁).embed₁ (PiLp.matrixCLM q₁ X₁ k x) =
      ambientMatrix V k ((C.piLp ι q₀ q₁).embed₁ x) := by
  ext j
  simp [ambientMatrix]

omit [T1Space V] in
/-- The matrix acting on `ℓ^{q₀}(X₀)` and on `ℓ^{q₁}(X₁)` agrees on the intersection. -/
private theorem matrixCLM_compatible (k : κ → ι → ℂ) (x : (C.piLp ι q₀ q₁).inter) :
    ((C.piLp κ q₀ q₁).fstToSum.comp (PiLp.matrixCLM q₀ X₀ k)) ((C.piLp ι q₀ q₁).interFst x) =
      ((C.piLp κ q₀ q₁).sndToSum.comp (PiLp.matrixCLM q₁ X₁ k))
        ((C.piLp ι q₀ q₁).interSnd x) :=
  fstToSum_interFst_eq_sndToSum_interSnd_of_embed_eq _ _ (ambientMatrix V k)
    (piLp_embed₀_matrixCLM k) (piLp_embed₁_matrixCLM k) x

omit [T1Space V] in
/-- The map of sum spaces induced by the matrix is the matrix acting on `ι → V`. -/
private theorem sumSpaceEmbed_sumLift_matrixCLM (k : κ → ι → ℂ)
    (h : ∀ x : (C.piLp ι q₀ q₁).inter,
      ((C.piLp κ q₀ q₁).fstToSum.comp (PiLp.matrixCLM q₀ X₀ k)) ((C.piLp ι q₀ q₁).interFst x) =
        ((C.piLp κ q₀ q₁).sndToSum.comp (PiLp.matrixCLM q₁ X₁ k)) ((C.piLp ι q₀ q₁).interSnd x))
    (w : (C.piLp ι q₀ q₁).SumSpace) (j : κ) :
    (C.piLp κ q₀ q₁).sumSpaceEmbed ((C.piLp ι q₀ q₁).sumLift
        ((C.piLp κ q₀ q₁).fstToSum.comp (PiLp.matrixCLM q₀ X₀ k))
        ((C.piLp κ q₀ q₁).sndToSum.comp (PiLp.matrixCLM q₁ X₁ k)) h w) j =
      ∑ i, k j i • (C.piLp ι q₀ q₁).sumSpaceEmbed w i := by
  rw [sumSpaceEmbed_sumLift_of_embed_eq _ _ (ambientMatrix V k) (piLp_embed₀_matrixCLM k)
    (piLp_embed₁_matrixCLM k) h]
  simp [ambientMatrix]

/-! ### Atom weights -/

/-- The weight `m ^ ((1 - z) b₀ + z b₁)` of an atom of mass `m`: the gauge multiplier
`scaleFactor (m ^ (-b₀)) (m ^ (-b₁))`, entire in `z`, and zero for `m = 0`. -/
private def atomWeight (m b₀ b₁ : ℝ) (z : ℂ) : ℂ :=
  if m = 0 then 0 else scaleFactor (m ^ (-b₀)) (m ^ (-b₁)) z

private theorem differentiable_atomWeight (m b₀ b₁ : ℝ) :
    Differentiable ℂ (atomWeight m b₀ b₁) := by
  unfold atomWeight
  split_ifs
  · exact differentiable_const 0
  · exact differentiable_scaleFactor _ _

private theorem norm_atomWeight {m : ℝ} (hm : 0 ≤ m) (b₀ b₁ : ℝ) (z : ℂ) :
    ‖atomWeight m b₀ b₁ z‖ = if m = 0 then 0 else m ^ ((1 - z.re) * b₀ + z.re * b₁) := by
  unfold atomWeight
  split_ifs with h
  · simp
  · have hm' := lt_of_le_of_ne hm (Ne.symm h)
    rw [norm_scaleFactor, Real.log_rpow hm', Real.log_rpow hm', Real.rpow_def_of_pos hm']
    congr 1
    ring

private theorem norm_atomWeight_le (m b₀ b₁ : ℝ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖atomWeight m b₀ b₁ z‖ ≤ Real.exp (|Real.log (m ^ (-b₀))| + |Real.log (m ^ (-b₁))|) := by
  unfold atomWeight
  split_ifs
  · simpa using (Real.exp_pos _).le
  · exact norm_scaleFactor_le hz

/-- The weights with opposite exponents are inverse to each other on an atom of positive mass. -/
private theorem atomWeight_neg_mul {m : ℝ} (hm : 0 ≤ m) (b₀ b₁ : ℝ) (z : ℂ) :
    atomWeight m (-b₀) (-b₁) z * atomWeight m b₀ b₁ z = if m = 0 then 0 else 1 := by
  unfold atomWeight
  split_ifs with h
  · simp
  · have hm' := lt_of_le_of_ne hm (Ne.symm h)
    rw [scaleFactor_def, scaleFactor_def, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    simp only [Real.log_rpow hm']
    push_cast
    ring

/-- If the weights at `z` have norm `m ^ e` on every atom of positive mass `m`, then so do the
weights of the atoms of a finite measure. -/
private theorem norm_atomWeight_measure {b₀ b₁ e : ℝ} {z : ℂ}
    (hz : ∀ m : ℝ, 0 ≤ m → ‖atomWeight m b₀ b₁ z‖ = if m = 0 then 0 else m ^ e)
    {τ : Type*} [MeasurableSpace τ] (ν : Measure τ) [IsFiniteMeasure ν] (a : τ) :
    ‖atomWeight (ν.real {a}) b₀ b₁ z‖ = if ν {a} = 0 then 0 else ν.real {a} ^ e := by
  rw [hz _ measureReal_nonneg]
  exact if_congr measureReal_eq_zero_iff rfl rfl

/-! ### The weighted matrices -/

section Weighted

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] (ρ : Measure ι) (σ : Measure κ)

/-- The scalar matrix `k` conjugated by the atom weights `σ {j} ^ ((1 - z) / q₀ + z / q₁)` and
`ρ {i} ^ (-((1 - z) / q₀ + z / q₁))`, each zero on null atoms. -/
private def weightedMatrix (q₀ q₁ : ℝ≥0∞) (k : κ → ι → ℂ) (z : ℂ) : κ → ι → ℂ :=
  fun j i => atomWeight (σ.real {j}) q₀.toReal⁻¹ q₁.toReal⁻¹ z *
    atomWeight (ρ.real {i}) (-q₀.toReal⁻¹) (-q₁.toReal⁻¹) z * k j i

omit [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] [Fact (1 ≤ q₀)]
  [Fact (1 ≤ q₁)] in
/-- The weighted matrix is a combination of the elementary matrices with the atom weights as
coefficients. -/
private theorem matrixCLM_weightedMatrix [DecidableEq ι] [DecidableEq κ] (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] (k : κ → ι → ℂ) (z : ℂ) :
    PiLp.matrixCLM r Y (weightedMatrix ρ σ q₀ q₁ k z) =
      ∑ p : κ × ι, (atomWeight (σ.real {p.1}) q₀.toReal⁻¹ q₁.toReal⁻¹ z *
        atomWeight (ρ.real {p.2}) (-q₀.toReal⁻¹) (-q₁.toReal⁻¹) z) •
          PiLp.matrixCLM r Y (Pi.single p.1 (Pi.single p.2 (k p.1 p.2))) := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun j => ?_
  simp [weightedMatrix, Pi.single_apply, ite_apply, Fintype.sum_prod_type, smul_smul, ite_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

omit [T1Space V] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
/-- The weighted matrices form a bounded analytic family of maps between the couples of finite
`ℓ^{q₀}` and `ℓ^{q₁}` sums. -/
private theorem isBoundedAnalyticFamily_weightedMatrix (k : κ → ι → ℂ) :
    IsBoundedAnalyticFamily (C := C.piLp ι q₀ q₁) (D := C.piLp κ q₀ q₁)
      (fun z => (C.piLp ι q₀ q₁).sumLift
        ((C.piLp κ q₀ q₁).fstToSum.comp (PiLp.matrixCLM q₀ X₀ (weightedMatrix ρ σ q₀ q₁ k z)))
        ((C.piLp κ q₀ q₁).sndToSum.comp (PiLp.matrixCLM q₁ X₁ (weightedMatrix ρ σ q₀ q₁ k z)))
        (matrixCLM_compatible _))
      (fun t => PiLp.matrixCLM q₀ X₀ (weightedMatrix ρ σ q₀ q₁ k (t * Complex.I)))
      (fun t => PiLp.matrixCLM q₁ X₁ (weightedMatrix ρ σ q₀ q₁ k (1 + t * Complex.I))) := by
  classical
  -- The family is a combination of the elementary matrices with entire coefficients.
  let E (p : κ × ι) : κ → ι → ℂ := Pi.single p.1 (Pi.single p.2 (k p.1 p.2))
  let φ (p : κ × ι) (z : ℂ) : ℂ := atomWeight (σ.real {p.1}) q₀.toReal⁻¹ q₁.toReal⁻¹ z *
    atomWeight (ρ.real {p.2}) (-q₀.toReal⁻¹) (-q₁.toReal⁻¹) z
  have h := IsBoundedAnalyticFamily.sum_smul (C := C.piLp ι q₀ q₁) (D := C.piLp κ q₀ q₁)
    Finset.univ (φ := φ)
    (fun p => (differentiable_atomWeight _ _ _).mul (differentiable_atomWeight _ _ _))
    (fun p => ⟨_, fun z hz => (norm_mul_le _ _).trans (mul_le_mul
      (norm_atomWeight_le _ _ _ hz) (norm_atomWeight_le _ _ _ hz)
      (norm_nonneg _) (by positivity))⟩)
    (fun p => (C.piLp ι q₀ q₁).sumLift
      ((C.piLp κ q₀ q₁).fstToSum.comp (PiLp.matrixCLM q₀ X₀ (E p)))
      ((C.piLp κ q₀ q₁).sndToSum.comp (PiLp.matrixCLM q₁ X₁ (E p))) (matrixCLM_compatible _))
    (fun p => PiLp.matrixCLM q₀ X₀ (E p)) (fun p => PiLp.matrixCLM q₁ X₁ (E p))
    (fun p x => sumLift_fstToSum _ _ _ _ _) (fun p x => sumLift_sndToSum _ _ _ _ _)
  convert h using 1
  · funext z
    refine sumSpace_hom_ext _ ?_ ?_ <;> refine ContinuousLinearMap.ext fun x => ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply] <;>
      simp [matrixCLM_weightedMatrix, map_sum, map_smul, E, φ]
  · funext t
    exact matrixCLM_weightedMatrix ρ σ _ _ k _
  · funext t
    exact matrixCLM_weightedMatrix ρ σ _ _ k _

variable [IsFiniteMeasure ρ] [IsFiniteMeasure σ] {ρ σ}

omit [T1Space V] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] in
/-- If the scalar matrix `k` maps `Lʳ(ρ; Y)` to `Lʳ(σ; Y)` with constant `M`, and the atom
weights at `z` have exponent `1 / r`, then the weighted matrix at `z` maps `ℓʳ(ι; Y)` to
`ℓʳ(κ; Y)` with constant `M`. -/
private theorem norm_matrixCLM_weightedMatrix_le (r : ℝ≥0∞) [Fact (1 ≤ r)] (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (k : κ → ι → ℂ) {z : ℂ}
    (hz : ∀ m : ℝ, 0 ≤ m →
      ‖atomWeight m q₀.toReal⁻¹ q₁.toReal⁻¹ z‖ = if m = 0 then 0 else m ^ r.toReal⁻¹)
    {M : ℝ≥0} (h : ∀ x : ι → Y, eLpNorm (fun j => ∑ i, k j i • x i) r σ ≤ M * eLpNorm x r ρ)
    (x : PiLp r fun _ : ι => Y) :
    ‖PiLp.matrixCLM r Y (weightedMatrix ρ σ q₀ q₁ k z) x‖ ≤ M * ‖x‖ := by
  set β : ι → ℂ := fun i => atomWeight (ρ.real {i}) (-q₀.toReal⁻¹) (-q₁.toReal⁻¹) z
  have hx : PiLp.matrixCLM r Y (weightedMatrix ρ σ q₀ q₁ k z) x =
      WithLp.toLp r fun j => atomWeight (σ.real {j}) q₀.toReal⁻¹ q₁.toReal⁻¹ z •
        ∑ i, k j i • (β i • x i) := by
    simp only [PiLp.matrixCLM_apply, weightedMatrix, Finset.smul_sum, smul_smul, β]
    congr 1
    funext j
    exact Finset.sum_congr rfl fun i _ => by ring_nf
  -- Rescaling `x` on the atoms of `ρ` does not increase its norm.
  have hβ : ‖WithLp.toLp r fun i => atomWeight (ρ.real {i}) q₀.toReal⁻¹ q₁.toReal⁻¹ z •
      β i • x i‖ ≤ ‖x‖ := PiLp.norm_mono fun i => by
    rw [PiLp.toLp_apply, smul_smul, mul_comm, atomWeight_neg_mul measureReal_nonneg]
    split_ifs <;> simp
  have h' := h fun i => β i • x i
  rw [eLpNorm_eq_enorm_toLp_smul (norm_atomWeight_measure hz σ),
    eLpNorm_eq_enorm_toLp_smul (norm_atomWeight_measure hz ρ), enorm_le_coe_mul_enorm_iff] at h'
  rw [hx]
  exact h'.trans (mul_le_mul_of_nonneg_left hβ M.coe_nonneg)

omit [T1Space V] [Fintype κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
  [IsFiniteMeasure ρ] [IsFiniteMeasure σ] [Fact (1 ≤ q₁)] in
/-- If the scalar matrix `k` is bounded from `L^{q₀}(ρ; X₀)` to `L^{q₀}(σ; X₀)` and `X₀ ≠ 0`, then
its columns on the null atoms of `ρ` vanish on the atoms of `σ`. -/
private theorem eq_zero_of_measure_eq_zero [Nontrivial X₀] [Finite κ] (k : κ → ι → ℂ)
    {C₀ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j => ∑ i, k j i • x i) q₀ σ ≤ C₀ * eLpNorm x q₀ ρ)
    {j : κ} {i : ι} (hj : σ {j} ≠ 0) (hi : ρ {i} = 0) : k j i = 0 := by
  classical
  have hq₀ : q₀ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q₀)).ne'
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X₀)
  have h := h₀ (Pi.single i x₀)
  rw [(eLpNorm_eq_zero_iff (f := (Pi.single i x₀ : ι → X₀)) (μ := ρ) hq₀).2
      (ae_iff_of_countable.2 fun i' hi' => by simp [show i' ≠ i from fun h => hi' (h ▸ hi)]),
    mul_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff hq₀] at h
  simpa [Pi.single_apply, hx₀] using ae_iff_of_countable.1 h j hj

/-- Stein's interpolation theorem for the weighted matrices: at `z = θ` they map
`ℓ^q(ι; [X₀, X₁]_θ)` to `ℓ^q(κ; [X₀, X₁]_θ)` with constant `C₀ ^ (1 - θ) C₁ ^ θ`. -/
private theorem norm_toLp_weightedMatrix_le [Fact (1 ≤ q)] (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (k : κ → ι → ℂ)
    {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j => ∑ i, k j i • x i) q₀ σ ≤ C₀ * eLpNorm x q₀ ρ)
    (h₁ : ∀ x : ι → X₁, eLpNorm (fun j => ∑ i, k j i • x i) q₁ σ ≤ C₁ * eLpNorm x q₁ ρ)
    (y : ι → C.ComplexMethodSpace θ) :
    ‖WithLp.toLp q fun j => ∑ i, weightedMatrix ρ σ q₀ q₁ k θ j i • y i‖ ≤
      (C₀ ^ (1 - θ) * C₁ ^ θ : ℝ≥0) * ‖WithLp.toLp q y‖ := by
  have hT := isBoundedAnalyticFamily_weightedMatrix (C := C) (q₀ := q₀) (q₁ := q₁) ρ σ k
  -- Under `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ = ℓ^q([X₀, X₁]_θ)`, the interpolated map is the matrix.
  have hAy : ComplexMethodSpace.piLpEquiv (C := C) hθ hq
      (WithLp.toLp q fun j => ∑ i, weightedMatrix ρ σ q₀ q₁ k θ j i • y i) =
        ComplexMethodSpace.analyticFamilyMap θ hT
          (ComplexMethodSpace.piLpEquiv hθ hq (WithLp.toLp q y)) := by
    ext
    refine sumSpace_ext _ (funext fun j => ?_)
    rw [ComplexMethodSpace.toSum_analyticFamilyMap,
      sumSpaceEmbed_sumLift_matrixCLM _ (matrixCLM_compatible _)]
    simp
  -- On the boundary lines the atom weights have exponents `1 / q₀` and `1 / q₁`.
  have hw (z : ℂ) (r : ℝ≥0∞) (hr : (1 - z.re) * q₀.toReal⁻¹ + z.re * q₁.toReal⁻¹ = r.toReal⁻¹)
      (m : ℝ) (hm : 0 ≤ m) :
      ‖atomWeight m q₀.toReal⁻¹ q₁.toReal⁻¹ z‖ = if m = 0 then 0 else m ^ r.toReal⁻¹ := by
    rw [norm_atomWeight hm, hr]
  rw [← LinearIsometryEquiv.norm_map (ComplexMethodSpace.piLpEquiv (C := C) hθ hq), hAy,
    ← LinearIsometryEquiv.norm_map (ComplexMethodSpace.piLpEquiv (C := C) hθ hq)
      (WithLp.toLp q y), NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
  exact ComplexMethodSpace.norm_analyticFamilyMap_le hT (Ioo_subset_Icc_self hθ) C₀.coe_nonneg
    C₁.coe_nonneg (fun t x => norm_matrixCLM_weightedMatrix_le q₀ X₀ k (hw _ q₀ (by simp)) h₀ x)
    (fun t x => norm_matrixCLM_weightedMatrix_le q₁ X₁ k (hw _ q₁ (by simp)) h₁ x) _

end Weighted

namespace ComplexMethodSpace

/-- **Scalar matrices on finite `Lᵖ` spaces of `[X₀, X₁]_θ`.** Let `0 < θ < 1` and
`1 / q = (1 - θ) / q₀ + θ / q₁`, and equip the finite index types `ι` and `κ` with finite
measures `ρ` and `σ`. If the scalar matrix `k` maps `L^{q₀}(ρ; X₀)` to `L^{q₀}(σ; X₀)` with
constant `C₀` and `L^{q₁}(ρ; X₁)` to `L^{q₁}(σ; X₁)` with constant `C₁`, then it maps
`L^q(ρ; [X₀, X₁]_θ)` to `L^q(σ; [X₀, X₁]_θ)` with constant `C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem eLpNorm_sum_smul_le {κ : Type*} [Finite κ] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {ρ : Measure ι} {σ : Measure κ} [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (k : κ → ι → ℂ)
    {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j => ∑ i, k j i • x i) q₀ σ ≤ C₀ * eLpNorm x q₀ ρ)
    (h₁ : ∀ x : ι → X₁, eLpNorm (fun j => ∑ i, k j i • x i) q₁ σ ≤ C₁ * eLpNorm x q₁ ρ)
    (y : ι → C.ComplexMethodSpace θ) :
    eLpNorm (fun j => ∑ i, k j i • y i) q σ ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * eLpNorm y q ρ := by
  classical
  let := Fintype.ofFinite κ
  rcases subsingleton_or_nontrivial X₀ with hX₀ | hX₀
  · have := subsingleton_of_subsingleton_fst (C := C) θ
    rw [show (fun j => ∑ i, k j i • y i) = 0 from Subsingleton.elim _ _, eLpNorm_zero]
    exact zero_le
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  -- At `z = θ` the atom weights have exponent `1 / q`.
  have hz (m : ℝ) (hm : 0 ≤ m) : ‖atomWeight m q₀.toReal⁻¹ q₁.toReal⁻¹ θ‖ =
      if m = 0 then 0 else m ^ q.toReal⁻¹ := by
    rw [norm_atomWeight hm, inv_toReal_eq_of_inv_eq (zero_lt_one.trans_le Fact.out).ne'
      (zero_lt_one.trans_le Fact.out).ne' (Ioo_subset_Icc_self hθ) hq]
    simp
  rw [eLpNorm_eq_enorm_toLp_smul (norm_atomWeight_measure hz ρ) y,
    eLpNorm_eq_enorm_toLp_smul (norm_atomWeight_measure hz σ),
    ← ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.2.le), ← ENNReal.coe_rpow_of_nonneg _ hθ.1.le,
    ← ENNReal.coe_mul, enorm_le_coe_mul_enorm_iff]
  refine le_of_eq_of_le (congrArg norm (congrArg (WithLp.toLp q) (funext fun j => ?_)))
    (norm_toLp_weightedMatrix_le hθ hq k h₀ h₁ _)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [weightedMatrix, smul_smul]
  by_cases hj : σ {j} = 0
  · simp [atomWeight, measureReal_def, hj]
  by_cases hi : ρ {i} = 0
  · simp [eq_zero_of_measure_eq_zero k h₀ hj hi]
  have hβ := atomWeight_neg_mul (m := ρ.real {i}) measureReal_nonneg q₀.toReal⁻¹ q₁.toReal⁻¹ θ
  simp only [show ρ.real {i} ≠ 0 by rwa [Ne, measureReal_eq_zero_iff], ↓reduceIte] at hβ
  congr 1
  linear_combination -(atomWeight (σ.real {j}) q₀.toReal⁻¹ q₁.toReal⁻¹ θ * k j i) * hβ

/-- **Scalar matrices on finite `ℓ^q` sums of `[X₀, X₁]_θ`.** Let `0 < θ < 1` and
`1 / q = (1 - θ) / q₀ + θ / q₁`. If the scalar matrix `k`, acting by `x ↦ (∑ i, k j i • x i)ⱼ`,
maps `ℓ^{q₀}(ι; X₀)` to `ℓ^{q₀}(κ; X₀)` with constant `M₀` and `ℓ^{q₁}(ι; X₁)` to
`ℓ^{q₁}(κ; X₁)` with constant `M₁`, then it maps `ℓ^q(ι; [X₀, X₁]_θ)` to `ℓ^q(κ; [X₀, X₁]_θ)` with
constant `M₀ ^ (1 - θ) M₁ ^ θ`. This is `eLpNorm_sum_smul_le` for the counting measures. -/
theorem norm_toLp_sum_smul_le (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (k : κ → ι → ℂ)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀,
      ‖WithLp.toLp q₀ fun j => ∑ i, k j i • x i‖ ≤ M₀ * ‖WithLp.toLp q₀ x‖)
    (h₁ : ∀ x : ι → X₁,
      ‖WithLp.toLp q₁ fun j => ∑ i, k j i • x i‖ ≤ M₁ * ‖WithLp.toLp q₁ x‖)
    (y : ι → C.ComplexMethodSpace θ) :
    ‖WithLp.toLp q fun j => ∑ i, k j i • y i‖ ≤
      (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * ‖WithLp.toLp q y‖ := by
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSpace κ := ⊤
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  have h := eLpNorm_sum_smul_le (C := C) (ρ := Measure.count) (σ := Measure.count) hθ hq k
    (fun x => by
      rw [eLpNorm_count_eq_enorm_toLp, eLpNorm_count_eq_enorm_toLp, enorm_le_coe_mul_enorm_iff]
      exact h₀ x)
    (fun x => by
      rw [eLpNorm_count_eq_enorm_toLp, eLpNorm_count_eq_enorm_toLp, enorm_le_coe_mul_enorm_iff]
      exact h₁ x) y
  rwa [eLpNorm_count_eq_enorm_toLp, eLpNorm_count_eq_enorm_toLp,
    ← ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.2.le), ← ENNReal.coe_rpow_of_nonneg _ hθ.1.le,
    ← ENNReal.coe_mul, enorm_le_coe_mul_enorm_iff, NNReal.coe_mul, NNReal.coe_rpow,
    NNReal.coe_rpow] at h

end ComplexMethodSpace

end TauCeti.CompatibleCouple
