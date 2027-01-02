/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Basic.Real.ConjExponents
public import TauCeti.Probability.Independence.Biorthogonal
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.HomogeneousBound
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Atom
import TauCeti.MeasureTheory.Function.Lp.Linfty.Approximation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The dual norm of a finite coefficient space

Let `a i`, `i ∈ ι`, be finitely many scalar functions in `Lᵖ(μ)`, `1 ≤ p ≤ ∞`, on a finite
measure space. A tuple `x : ι → X` of vectors in a normed space has the coefficient norm
`TauCeti.jointSumNorm a p μ x = ‖∑ i, a i • x i‖_{Lᵖ(μ; X)}`. A tuple `f : ι → X⋆` of functionals
acts on such tuples by `x ↦ ∑ i, f i (x i)`, and `TauCeti.jointDualNorm a p μ f` is the norm of
this action. We identify it with a quotient norm of `L^{p'}(μ; X⋆)`. The joint sum norm is
absolutely homogeneous (`TauCeti.jointSumNorm_smul`), and a coefficient functional of finite dual
norm is bounded on every tuple of finite joint sum norm by the product of the two norms
(`TauCeti.enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm`). A bound of the coefficient sums for
one family of coordinates by those for another bounds the dual norms in the opposite direction, if
the sums and the dual norm for the first family are finite
(`TauCeti.jointDualNorm_le_mul_jointDualNorm`). Applying a continuous linear map to the vectors, or
precomposing the functionals with it, multiplies the joint sum norm or the joint dual norm by at
most the norm of the map (`ContinuousLinearMap.jointSumNorm_comp_le`,
`ContinuousLinearMap.jointDualNorm_comp_le`), and isometries preserve the joint sum norm
(`LinearIsometry.jointSumNorm_comp`).

For one coordinate, `TauCeti.jointSumNorm_unique` and `TauCeti.jointDualNorm_unique` give the
ordinary norm times the coordinate norm and the operator norm divided by it, respectively.

The range of `TauCeti.synthesisLp`, with its inherited Bochner norm, is the finite coefficient
space. On arbitrary measure spaces, `TauCeti.finiteDualCoordinates` extracts the coordinates of
any continuous functional on this range. Under biorthogonality,
`TauCeti.BiorthogonalAt.finiteDualEquiv` continuously identifies its whole dual with tuples of
continuous functionals, with norm exactly `TauCeti.jointDualNorm`. This identification also
allows incomplete vector spaces and both endpoint exponents.

A function `F ∈ L^{p'}(μ; X⋆)` *represents* `f` if `∫ a i • F dμ = f i` for every `i`. Then
`∑ i, f i (x i)` is the integral pairing of `F` with `∑ i, a i • x i`
(`TauCeti.sum_integral_smul_apply`; more generally, bidual coefficients `z i ∈ X⋆⋆` pair with the
moments of `F` as `F` pairs with `∑ i, a i • z i`, `TauCeti.sum_apply_integral_smul`), so
Hölder's inequality bounds the dual norm by the norm of any representative
(`TauCeti.jointDualNorm_le_eLpNorm`). If the coordinates admit biorthogonal tests
`b j ∈ L^{p'}(μ)` (`TauCeti.BiorthogonalAt`), then `∑ j, conj (b j) • f j` represents `f`
(`TauCeti.BiorthogonalAt.integral_smul_sum_conj_smul`), and the dual norm is the infimum of the
norms of all representatives (`TauCeti.BiorthogonalAt.jointDualNorm_eq_iInf`). In the same way
`∑ j, a j • f j` represents `f` for the coordinates `conj (b i)`, so the dual norm of `f` for these
coordinates at the exponent `p'` is at most `‖∑ j, a j • f j‖_p`
(`TauCeti.BiorthogonalAt.jointDualNorm_conj_le_jointSumNorm`). No completeness of `X` and no
Radon–Nikodým property of `X⋆` is needed, and the endpoints `p = 1` and `p = ∞` are included.

## Implementation notes

For the infimum formula, extend the coefficient functional from the coefficient sums to all of
`Lᵖ(μ; X)` by Hahn–Banach, with the same norm `D`. Approximate the coordinates within `δ` in `Lᵖ`
by a simple function `s`, also for `p = ∞`
(`MeasureTheory.MemLp.exists_simpleFunc_eLpNorm_sub_lt_of_properSpace`). On the functions of `s`
the extension is the integral pairing with a density `G` constant on the fibres of `s`, with
`‖G‖_{p'} ≤ D` (`ContinuousLinearMap.exists_density_comp_of_finite`). The moments of `G` differ
from `f` by at most `2Dδ`, and adding `∑ j, conj (b j) • (f j - ∫ a j • G)` corrects them at the
cost of `2Dδ ∑ j ‖b j‖_{p'}`. Letting `δ` tend to zero gives the infimum formula.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω ι 𝕜 X : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {μ : Measure Ω} {p : ℝ≥0∞} [Fintype ι]

section Definitions

/-- The extended `Lᵖ` norm `‖∑ i, a i • x i‖_{Lᵖ(μ; X)}` of the random sum with scalar coordinates
`a i` and deterministic vector coefficients `x i`. -/
def jointSumNorm (a : ι → Ω → 𝕜) (p : ℝ≥0∞) (μ : Measure Ω) (x : ι → X) : ℝ≥0∞ :=
  eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ

/-- The norm of the coefficient functional `x ↦ ∑ i, f i (x i)` with respect to
`TauCeti.jointSumNorm a p μ`: the supremum of its modulus over the closed unit ball. -/
def jointDualNorm (a : ι → Ω → 𝕜) (p : ℝ≥0∞) (μ : Measure Ω) (f : ι → StrongDual 𝕜 X) :
    ℝ≥0∞ :=
  ⨆ (x : ι → X) (_ : jointSumNorm a p μ x ≤ 1), ‖∑ i, f i (x i)‖ₑ

variable {a : ι → Ω → 𝕜} {f : ι → StrongDual 𝕜 X}

/-- The joint sum norm unfolded: the `Lᵖ` norm of the coefficient sum. -/
theorem jointSumNorm_def (x : ι → X) :
    jointSumNorm a p μ x = eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ :=
  (rfl)

/-- The joint dual norm unfolded: the supremum over the closed unit ball. -/
theorem jointDualNorm_def : jointDualNorm a p μ f =
    ⨆ (x : ι → X) (_ : jointSumNorm a p μ x ≤ 1), ‖∑ i, f i (x i)‖ₑ :=
  (rfl)

/-- A coefficient sum `∑ i, a i • x i` with coordinates `a i ∈ Lᵖ(μ)` lies in `Lᵖ(μ; X)`. -/
theorem memLp_sum_smul_const {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {a : ι → Ω → 𝕜}
    (ha : ∀ i, MemLp (a i) p μ) (x : ι → X) :
    MemLp (fun ω ↦ ∑ i, a i ω • x i) p μ :=
  memLp_finsetSum _ fun i _ ↦ (ha i).smul (memLp_top_const (x i))

/-- The joint sum norm is finite for coordinates in `Lᵖ(μ)`. -/
theorem jointSumNorm_ne_top (ha : ∀ i, MemLp (a i) p μ) (x : ι → X) : jointSumNorm a p μ x ≠ ∞ :=
  (memLp_sum_smul_const ha x).eLpNorm_ne_top

/-- The coefficient functional is bounded by its dual norm on the closed unit ball. -/
theorem enorm_sum_apply_le_jointDualNorm {x : ι → X} (hx : jointSumNorm a p μ x ≤ 1) :
    ‖∑ i, f i (x i)‖ₑ ≤ jointDualNorm a p μ f :=
  le_iSup₂ (f := fun x (_ : jointSumNorm a p μ x ≤ 1) ↦ ‖∑ i, f i (x i)‖ₑ) x hx

/-- The dual norm is at most `C` exactly when the coefficient functional is bounded by `C` on the
closed unit ball. -/
theorem jointDualNorm_le_iff {C : ℝ≥0∞} :
    jointDualNorm a p μ f ≤ C ↔ ∀ x, jointSumNorm a p μ x ≤ 1 → ‖∑ i, f i (x i)‖ₑ ≤ C :=
  iSup₂_le_iff

/-- The joint sum norm is absolutely homogeneous. -/
theorem jointSumNorm_smul (c : 𝕜) (x : ι → X) :
    jointSumNorm a p μ (c • x) = ‖c‖ₑ * jointSumNorm a p μ x := by
  rw [jointSumNorm_def, jointSumNorm_def, ← eLpNorm_const_smul]
  congr 1
  ext ω
  simp [Finset.smul_sum, smul_comm c]

/-- Applying a continuous linear map to the vector coefficients increases the joint sum norm by at
most the operator norm as a factor. -/
theorem _root_.ContinuousLinearMap.jointSumNorm_comp_le {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (T : X →L[𝕜] Z) (x : ι → X) :
    jointSumNorm a p μ (T ∘ x) ≤ ‖T‖ₑ * jointSumNorm a p μ x := by
  simp only [jointSumNorm_def, Function.comp_apply, ← map_smul, ← map_sum]
  exact T.eLpNorm_comp_le

/-- Applying an isometric continuous linear map to the vector coefficients preserves the joint sum
norm. -/
theorem _root_.ContinuousLinearMap.jointSumNorm_comp_of_isometry {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (T : X →L[𝕜] Z) (hT : Isometry T) (x : ι → X) :
    jointSumNorm a p μ (T ∘ x) = jointSumNorm a p μ x := by
  simp only [jointSumNorm_def, Function.comp_apply, ← map_smul, ← map_sum]
  exact hT.eLpNorm_comp_of_map_zero (map_zero _) _ _ _

/-- Applying a linear isometry to the vector coefficients preserves the joint sum norm. -/
@[simp]
theorem _root_.LinearIsometry.jointSumNorm_comp {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (T : X →ₗᵢ[𝕜] Z) (x : ι → X) :
    jointSumNorm a p μ (T ∘ x) = jointSumNorm a p μ x :=
  T.toContinuousLinearMap.jointSumNorm_comp_of_isometry T.isometry x

/-- **Hölder's inequality for the joint dual norm.** A coefficient functional of finite dual
norm is bounded on every tuple of finite joint sum norm by the product of the two norms. -/
theorem enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm (hf : jointDualNorm a p μ f ≠ ∞)
    {x : ι → X} (hx : jointSumNorm a p μ x ≠ ∞) :
    ‖∑ i, f i (x i)‖ₑ ≤ jointDualNorm a p μ f * jointSumNorm a p μ x := by
  -- The functional is bounded by the dual norm on every multiple of `x` in the unit ball.
  have key (c : 𝕜) (hc : ‖c‖ₑ * jointSumNorm a p μ x ≤ 1) :
      ‖c‖ₑ * ‖∑ i, f i (x i)‖ₑ ≤ jointDualNorm a p μ f := by
    have h := enorm_sum_apply_le_jointDualNorm (a := a) (p := p) (μ := μ) (f := f) (x := c • x)
      (by rwa [jointSumNorm_smul])
    simpa [← Finset.mul_sum] using h
  generalize ‖∑ i, f i (x i)‖ₑ = e at key ⊢
  generalize jointSumNorm a p μ x = s at hx key ⊢
  rcases eq_or_ne s 0 with rfl | h0
  · -- Every multiple of `x` lies in the unit ball, so a finite dual norm forces the value zero.
    rw [mul_zero, nonpos_iff_eq_zero]
    by_contra he
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt he hf
    have h := key n (by simp)
    rw [← ofReal_norm, RCLike.norm_natCast, ENNReal.ofReal_natCast] at h
    exact (hn.trans_le h).false
  · -- Normalize `x` to have joint sum norm one.
    exact ENNReal.le_mul_of_forall_enorm_mul_le 𝕜 h0 hx fun c hc ↦ key c hc.le

/-- Precomposing a tuple of functionals with a continuous linear map increases its joint
dual norm by at most the operator norm as a factor. -/
theorem _root_.ContinuousLinearMap.jointDualNorm_comp_le {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (T : X →L[𝕜] Z) (g : ι → StrongDual 𝕜 Z) :
    jointDualNorm a p μ (fun i ↦ (g i).comp T) ≤ ‖T‖ₑ * jointDualNorm a p μ g := by
  refine jointDualNorm_le_iff.2 fun x hx ↦ ?_
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have hle : jointSumNorm a p μ (T ∘ x) ≤ ‖T‖ₑ :=
    (T.jointSumNorm_comp_le x).trans (mul_le_of_le_one_right' hx)
  rw [mul_comm]
  have hT₀ : ‖T‖ₑ ≠ 0 := mt T.opENorm_eq_zero_iff.mp hT
  refine ENNReal.le_mul_of_forall_enorm_mul_le 𝕜 hT₀ eNorm_ne_top fun c hc ↦ ?_
  have hcx : jointSumNorm a p μ (c • (T ∘ x)) ≤ 1 := by
    rw [jointSumNorm_smul]
    exact (mul_le_mul' le_rfl hle).trans_eq hc
  simpa [← Finset.mul_sum] using enorm_sum_apply_le_jointDualNorm (f := g) hcx

/-- **Comparison of joint dual norms.** Suppose that the coefficient sums with the coordinates `a'`
have finite norms, and that each is at most `B` times the norm of the sum with the coordinates `a`
and the same vectors. If the dual norm of `f` for `a'` is finite, then the dual norm for `a` is at
most `B` times the dual norm for `a'`. The coordinates may live on different measure spaces and have
different exponents. -/
theorem jointDualNorm_le_mul_jointDualNorm {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {a' : ι → Ω' → 𝕜} {p' B : ℝ≥0∞} (hf : jointDualNorm a' p' μ' f ≠ ∞)
    (ha' : ∀ x : ι → X, jointSumNorm a' p' μ' x ≠ ∞)
    (h : ∀ x : ι → X, jointSumNorm a' p' μ' x ≤ B * jointSumNorm a p μ x) :
    jointDualNorm a p μ f ≤ B * jointDualNorm a' p' μ' f := by
  refine jointDualNorm_le_iff.2 fun x hx ↦ ?_
  calc ‖∑ i, f i (x i)‖ₑ ≤ jointDualNorm a' p' μ' f * jointSumNorm a' p' μ' x :=
        enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm hf (ha' x)
    _ ≤ jointDualNorm a' p' μ' f * B := by
        gcongr
        exact (h x).trans (mul_le_of_le_one_right' hx)
    _ = B * jointDualNorm a' p' μ' f := mul_comm _ _

end Definitions

/-- For a single coordinate the synthesis norm is the product of the two norms. -/
@[simp] theorem jointSumNorm_unique [Unique ι] {a : ι → Ω → 𝕜} {x : ι → X} :
    jointSumNorm a p μ x = eLpNorm (a default) p μ * ‖x default‖ₑ := by
  simp only [jointSumNorm_def, Fintype.sum_unique, eLpNorm_smul_const]

/-- The dual norm for one coordinate is the operator norm divided by the coordinate norm.
This also holds for a zero or infinite coordinate norm, with extended nonnegative division. -/
@[simp] theorem jointDualNorm_unique [Unique ι] {a : ι → Ω → 𝕜}
    {f : ι → StrongDual 𝕜 X} :
    jointDualNorm a p μ f = ‖f default‖ₑ / eLpNorm (a default) p μ := by
  apply le_antisymm
  · refine jointDualNorm_le_iff.mpr fun x hx ↦ ?_
    rw [jointSumNorm_unique, mul_comm, ← ENNReal.le_inv_iff_mul_le] at hx
    rw [Fintype.sum_unique, div_eq_mul_inv]
    exact ((f default).le_opENorm _).trans (mul_le_mul_right hx _)
  · by_cases htop : eLpNorm (a default) p μ = ∞
    · simp [htop]
    by_cases hD : jointDualNorm a p μ f = ∞
    · simp [hD]
    refine ENNReal.div_le_of_le_mul ((f default).opENorm_le_bound fun x ↦ ?_)
    have hx : jointSumNorm a p μ (fun _ ↦ x) ≠ ∞ := by
      rw [jointSumNorm_unique]
      exact ENNReal.mul_ne_top htop eNorm_ne_top
    simpa only [Fintype.sum_unique, jointSumNorm_unique, mul_assoc] using
      enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm hD hx

section Representatives

variable {a : ι → Ω → 𝕜} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- Functionals `z i` applied to the moments `∫ a i • F dμ` of a function `F` give the integral
pairing of `F` with the coefficient sum `∑ i, a i • z i`, for coordinates and `F` in Lebesgue spaces
of conjugate exponents. For `X⋆`-valued `F` the `z i` are bidual coefficients. -/
theorem sum_apply_integral_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedSpace ℝ V] [CompleteSpace V] {q : ℝ≥0∞} [p.HolderConjugate q]
    (ha : ∀ i, MemLp (a i) p μ) {F : Ω → V} (hF : MemLp F q μ) (z : ι → StrongDual 𝕜 V) :
    ∑ i, z i (∫ ω, a i ω • F ω ∂μ) = ∫ ω, (∑ i, a i ω • z i) (F ω) ∂μ := by
  have hint (i : ι) : Integrable (fun ω ↦ a i ω • F ω) μ := (ha i).integrable_smul hF
  have hpt (ω : Ω) : (∑ i, a i ω • z i) (F ω) = ∑ i, a i ω * z i (F ω) := by simp
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (z i).integral_comp_comm (hint i)]
    simp
  · exact ((z i).integrable_comp (hint i)).congr (ae_of_all _ fun ω ↦ by simp)

/-- The coefficient functional evaluated on a tuple through the moments of `F` is the integral
pairing of `F` with the corresponding random sum. -/
theorem sum_integral_smul_apply (ha : ∀ i, MemLp (a i) p μ) {F : Ω → StrongDual 𝕜 X}
    (hF : MemLp F p.conjExponent μ) (x : ι → X) :
    ∑ i, (∫ ω, a i ω • F ω ∂μ) (x i) = ∫ ω, F ω (∑ i, a i ω • x i) ∂μ := by
  simpa [map_sum, map_smul] using
    sum_apply_integral_smul ha hF fun i ↦ ContinuousLinearMap.apply 𝕜 𝕜 (x i)

/-- **The dual norm is at most the norm of any representative.** If the moments
`∫ a i • F dμ` of `F ∈ L^{p'}(μ; X⋆)` are `f i`, then the coefficient functional `f` has norm at
most `‖F‖_{p'}`, by Hölder's inequality. -/
theorem jointDualNorm_le_eLpNorm (ha : ∀ i, MemLp (a i) p μ) {F : Ω → StrongDual 𝕜 X}
    (hF : MemLp F p.conjExponent μ) {f : ι → StrongDual 𝕜 X}
    (hFf : ∀ i, ∫ ω, a i ω • F ω ∂μ = f i) :
    jointDualNorm a p μ f ≤ eLpNorm F p.conjExponent μ := by
  refine jointDualNorm_le_iff.2 fun x hx ↦ ?_
  have h := sum_integral_smul_apply ha hF x
  simp only [hFf] at h
  rw [jointSumNorm_def] at hx
  rw [h]
  calc ‖∫ ω, F ω (∑ i, a i ω • x i) ∂μ‖ₑ
      ≤ eLpNorm F p.conjExponent μ * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) p μ :=
        enorm_integral_clm_apply_le
    _ ≤ eLpNorm F p.conjExponent μ := mul_le_of_le_one_right' hx

/-- **The canonical representative.** For biorthogonal tests `b`, the function
`∑ j, conj (b j) • f j` has moments `f`. -/
theorem BiorthogonalAt.integral_smul_sum_conj_smul {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (f : ι → StrongDual 𝕜 X) (i : ι) :
    ∫ ω, a i ω • ∑ j, conj (b j ω) • f j ∂μ = f i := by
  classical
  have hint (j : ι) : Integrable (fun ω ↦ a i ω * conj (b j ω)) μ :=
    (hab.memLp_left i).integrable_mul (hab.memLp_right j).star
  simp_rw [Finset.smul_sum, smul_smul]
  rw [integral_finsetSum _ fun j _ ↦ (hint j).smul_const _]
  simp only [integral_smul_const, hab.integral_mul_conj, ite_smul, one_smul]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
  simp

omit [Fact (1 ≤ p)] in
/-- The canonical representative `∑ j, conj (b j) • g j` lies in `L^{p'}(μ; X⋆)`. -/
theorem BiorthogonalAt.memLp_sum_conj_smul {b : ι → Ω → 𝕜} (hab : BiorthogonalAt a b p μ)
    (g : ι → StrongDual 𝕜 X) : MemLp (fun ω ↦ ∑ j, conj (b j ω) • g j) p.conjExponent μ :=
  memLp_finsetSum (ε' := StrongDual 𝕜 X) Finset.univ fun j _ ↦
    (hab.memLp_right j).star.smul (memLp_top_const (g j))

/-- For the coordinates of a biorthogonal system, the joint dual norm of every tuple of functionals
is finite. -/
theorem BiorthogonalAt.jointDualNorm_ne_top {b : ι → Ω → 𝕜} (hab : BiorthogonalAt a b p μ)
    (f : ι → StrongDual 𝕜 X) : jointDualNorm a p μ f ≠ ∞ :=
  ne_top_of_le_ne_top (hab.memLp_sum_conj_smul f).eLpNorm_ne_top
    (jointDualNorm_le_eLpNorm hab.memLp_left (hab.memLp_sum_conj_smul f)
      (hab.integral_smul_sum_conj_smul f))

/-- **Hölder's inequality for the tests of a biorthogonal system.** The joint dual norm of a tuple
`f` of functionals for the conjugated tests `conj (b i)`, that is, the supremum of
`|∑ i, f i (x i)|` over the vectors with `‖∑ i, conj (b i) • x i‖_{p'} ≤ 1`, is at most the
coefficient norm `‖∑ i, a i • f i‖_p` of `f`. The space `X` need not be complete. -/
theorem BiorthogonalAt.jointDualNorm_conj_le_jointSumNorm {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (f : ι → StrongDual 𝕜 X) :
    jointDualNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ f ≤ jointSumNorm a p μ f := by
  classical
  have hF := memLp_sum_smul_const hab.memLp_left f
  have hp : p.conjExponent.conjExponent = p := ENNReal.HolderConjugate.conjExponent_eq
  -- For the coordinates `conj (b i)`, the function `∑ j, a j • f j` has moments `f`.
  have hf (i : ι) : ∫ ω, conj (b i ω) • ∑ j, a j ω • f j ∂μ = f i := by
    ext x
    rw [ContinuousLinearMap.integral_apply (hab.integrable_conj_smul i hF)]
    simpa [mul_comm] using integral_mul_sum_mul_of_biorthogonal (fun j ↦ f j x)
      (fun j ↦ hab.integrable_conj_smul i (hab.memLp_left j))
      fun j ↦ by simpa only [mul_comm] using hab.integral_mul_conj j i
  simpa only [hp, jointSumNorm_def] using
    jointDualNorm_le_eLpNorm (a := fun i ω ↦ conj (b i ω)) (p := p.conjExponent)
      (fun i ↦ (hab.memLp_right i).star) (hp.symm ▸ hF) hf

/-- For the conjugated tests of a biorthogonal system, the joint dual norm of every tuple of
functionals is finite. -/
theorem BiorthogonalAt.jointDualNorm_conj_ne_top {b : ι → Ω → 𝕜} (hab : BiorthogonalAt a b p μ)
    (f : ι → StrongDual 𝕜 X) :
    jointDualNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ f ≠ ∞ :=
  ne_top_of_le_ne_top (jointSumNorm_ne_top hab.memLp_left f)
    (hab.jointDualNorm_conj_le_jointSumNorm f)

end Representatives

section Synthesis

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {a : ι → Ω → 𝕜}

/-- The synthesis map of the coordinates: the coefficient sums `x ↦ ∑ i, a i • x i` as a linear
map into `Lᵖ(μ; X)`. -/
def synthesisLp (ha : ∀ i, MemLp (a i) p μ) : (ι → X) →ₗ[𝕜] Lp X p μ where
  toFun x := (memLp_sum_smul_const ha x).toLp
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω ↦ by simp [smul_add, Finset.sum_add_distrib])
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω ↦ by simp [Finset.smul_sum, smul_comm c])

/-- The synthesis map sends a tuple to (the class of) its coefficient sum. -/
theorem coeFn_synthesisLp (ha : ∀ i, MemLp (a i) p μ) (x : ι → X) :
    synthesisLp ha x =ᵐ[μ] fun ω ↦ ∑ i, a i ω • x i :=
  (memLp_sum_smul_const ha x).coeFn_toLp

/-- The `Lᵖ` norm of a coefficient sum is its joint sum norm. -/
@[simp]
theorem enorm_synthesisLp {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {a : ι → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ) (x : ι → X) :
    ‖synthesisLp ha x‖ₑ = jointSumNorm a p μ x := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_synthesisLp ha x), jointSumNorm_def]

variable (ha : ∀ i, MemLp (a i) p μ)

/-- Synthesis is the finite sum of the elementary scalar-vector tensors. -/
theorem synthesisLp_eq_sum_compLp (x : ι → X) :
    synthesisLp ha x =
      ∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp ((ha i).toLp (a i)) := by
  apply Lp.ext
  filter_upwards [coeFn_synthesisLp ha x,
    Lp.coeFn_sum_toSpanSingleton_compLp Finset.univ (fun i ↦ (ha i).toLp (a i)) x,
    ae_all_iff.mpr fun i ↦ (ha i).coeFn_toLp] with ω h₁ h₂ h₃
  simp only [h₁, h₂, h₃]

omit [Fintype ι] in
/-- The norm of a finite sum of elementary tensors can be computed using the original
scalar functions, before passing to their `Lᵖ` classes. -/
theorem enorm_sum_toSpanSingleton_compLp_toLp {γ : ι → Ω → 𝕜} {t : Finset ι}
    (hγ : ∀ i : t, MemLp (γ i) p μ) (x : ι → X) :
    ‖∑ i : t, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp ((hγ i).toLp (γ i))‖ₑ =
      eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) p μ := by
  rw [← synthesisLp_eq_sum_compLp hγ fun i : t ↦ x i, Lp.eNorm_def,
    eLpNorm_congr_ae (coeFn_synthesisLp hγ _)]
  exact congrArg (eLpNorm · p μ) (funext fun ω ↦ Finset.sum_coe_sort t fun i ↦ γ i ω • x i)

/-- Finite synthesis is continuous in the vector coefficients, including at exponent infinity. -/
theorem continuous_synthesisLp [Fact (1 ≤ p)] : Continuous (synthesisLp ha (X := X)) := by
  have heq : (synthesisLp ha (X := X) : (ι → X) → Lp X p μ) =
      fun x ↦ ∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp
        ((ha i).toLp (a i)) := funext (synthesisLp_eq_sum_compLp ha)
  rw [heq]
  apply continuous_finsetSum _ fun i _ ↦ ?_
  simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply,
    ContinuousLinearMap.lsmul_flip_apply] using
    (((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).flip.compLpL₂ p μ).flip
      ((ha i).toLp (a i))).continuous.comp (continuous_apply i)

/-- Postcomposition of a coefficient sum applies the map to each vector coefficient. -/
@[simp]
theorem compLp_synthesisLp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (L : X →L[𝕜] Y) (x : ι → X) :
    L.compLp (synthesisLp ha x) = synthesisLp ha (fun i ↦ L (x i)) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLp (synthesisLp ha x), coeFn_synthesisLp ha x,
    coeFn_synthesisLp ha (fun i ↦ L (x i))] with ω h₁ h₂ h₃
  simp only [h₁, h₂, h₃, map_sum, map_smul]

/-- The synthesis range is the span of its elementary tensors. -/
theorem range_synthesisLp :
    LinearMap.range (synthesisLp ha (X := X)) =
      Submodule.span 𝕜 {f : Lp X p μ | ∃ i x,
        f = (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp ((ha i).toLp (a i))} := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [synthesisLp_eq_sum_compLp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, x i, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨i, x, rfl⟩
    refine ⟨Pi.single i x, ?_⟩
    rw [synthesisLp_eq_sum_compLp, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp

/-- Synthesis of a singleton tuple is the corresponding elementary coefficient sum. -/
@[simp]
theorem synthesisLp_single [DecidableEq ι] (ha : ∀ i, MemLp (a i) p μ) (i : ι) (x : X) :
    synthesisLp ha (Pi.single i x) = ((ha i).smul (memLp_top_const x)).toLp _ := by
  apply Lp.ext
  filter_upwards [coeFn_synthesisLp ha (Pi.single i x),
    ((ha i).smul (r := p) (memLp_top_const x)).coeFn_toLp] with ω h₁ h₂
  simp [h₁, h₂, Pi.single_apply]

variable [Fact (1 ≤ p)]

/-- The continuous map inserting the `i`-th vector coefficient in the finite coefficient space. -/
def synthesisLpSingle (ha : ∀ i, MemLp (a i) p μ) (i : ι) :
    X →L[𝕜] LinearMap.range (synthesisLp (X := X) ha) := by
  classical
  let L := ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).flip.compLpL₂ p μ).flip
    ((ha i).toLp _)
  have hL (x : X) : synthesisLp ha (Pi.single i x) = L x := by
    rw [synthesisLp_single]
    apply Lp.ext
    filter_upwards [((ha i).smul (r := p) (memLp_top_const x)).coeFn_toLp,
      ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).flip x).coeFn_compLp
        ((ha i).toLp _), (ha i).coeFn_toLp] with ω h₁ h₂ h₃
    simpa [L, h₁, h₃] using h₂.symm
  exact (L.codRestrict (LinearMap.range (synthesisLp ha)) fun x ↦
    ⟨Pi.single i x, hL x⟩).copy
    (fun x ↦ (synthesisLp ha).rangeRestrict (Pi.single i x))
    (by funext x; exact Subtype.ext (hL x))

/-- The elementary coefficient map is synthesis of a singleton tuple, restricted to its range. -/
@[simp]
theorem synthesisLpSingle_apply [DecidableEq ι] (ha : ∀ i, MemLp (a i) p μ)
    (i : ι) (x : X) :
    synthesisLpSingle ha i x = (synthesisLp ha).rangeRestrict (Pi.single i x) := by
  classical
  simp only [synthesisLpSingle, ContinuousLinearMap.coe_copy]
  apply congrArg (synthesisLp ha).rangeRestrict
  ext j
  by_cases hj : j = i <;> simp [hj]

end Synthesis

/-- The conjugate exponent of `p ≥ 1` is Hölder conjugate to `p`. -/
private local instance [Fact (1 ≤ p)] : p.conjExponent.HolderConjugate p :=
  (inferInstance : p.HolderConjugate _).symm

section Coordinates

variable [Fact (1 ≤ p)] {a : ι → Ω → 𝕜}

/-- Restricting a continuous functional to each elementary coefficient sum gives its coordinates. -/
def finiteDualCoordinates (ha : ∀ i, MemLp (a i) p μ) :
    StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha)) →L[𝕜] ι → StrongDual 𝕜 X :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.precomp 𝕜 (synthesisLpSingle ha i)

/-- A dual coordinate evaluates a functional on an elementary coefficient sum. -/
@[simp]
theorem finiteDualCoordinates_apply (ha : ∀ i, MemLp (a i) p μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha))) (i : ι) (x : X) :
    finiteDualCoordinates ha Φ i x = Φ (synthesisLpSingle ha i x) :=
  (rfl)

/-- Evaluation on a finite synthesis is the sum of the coordinate evaluations. -/
theorem sum_finiteDualCoordinates_apply (ha : ∀ i, MemLp (a i) p μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha))) (x : ι → X) :
    ∑ i, finiteDualCoordinates ha Φ i (x i) = Φ ((synthesisLp ha).rangeRestrict x) := by
  classical
  simp only [finiteDualCoordinates_apply, synthesisLpSingle_apply, ← map_sum,
    LinearMap.sum_single_apply]

/-- The coordinates determine a functional on the synthesis range, even when the scalar
coordinates are linearly dependent. -/
theorem finiteDualCoordinates_injective (ha : ∀ i, MemLp (a i) p μ) :
    Function.Injective (finiteDualCoordinates ha (X := X)) := by
  intro Φ Ψ h
  ext u
  obtain ⟨x, rfl⟩ := (synthesisLp ha).surjective_rangeRestrict u
  rw [← sum_finiteDualCoordinates_apply, ← sum_finiteDualCoordinates_apply, h]

/-- The dual-coordinate norm is the operator norm of the original functional. This does not
require independence or biorthogonal tests. -/
@[simp]
theorem jointDualNorm_finiteDualCoordinates (ha : ∀ i, MemLp (a i) p μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha))) :
    jointDualNorm a p μ (finiteDualCoordinates ha Φ) = ‖Φ‖ₑ := by
  have hle : jointDualNorm a p μ (finiteDualCoordinates ha Φ) ≤ ‖Φ‖ₑ := by
    refine jointDualNorm_le_iff.2 fun x hx ↦ ?_
    rw [sum_finiteDualCoordinates_apply]
    have hnorm : ‖(synthesisLp ha).rangeRestrict x‖ₑ ≤ 1 := by
      rw [← enorm_synthesisLp ha] at hx
      exact hx
    exact (Φ.le_opENorm _).trans (mul_le_of_le_one_right' hnorm)
  refine le_antisymm hle ?_
  have hfin : jointDualNorm a p μ (finiteDualCoordinates ha Φ) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) hle
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  refine ContinuousLinearMap.opNorm_le_of_unit_norm ENNReal.toReal_nonneg fun F hF ↦ ?_
  obtain ⟨x, rfl⟩ := (synthesisLp ha).surjective_rangeRestrict F
  have hball : jointSumNorm a p μ x ≤ 1 := by
    rw [← enorm_synthesisLp ha, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 hF.le
  rw [← sum_finiteDualCoordinates_apply]
  exact (ENNReal.toReal_mono hfin (enorm_sum_apply_le_jointDualNorm hball)).trans_eq'
    (toReal_eNorm _).symm

/-- The Bochner pairing restricted to finite coefficient sums with scalar coordinates `a`. -/
def finiteDualRestriction (ha : ∀ i, MemLp (a i) p μ) :
    Lp (StrongDual 𝕜 X) p.conjExponent μ →L[𝕜]
      StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) ha)) :=
  (ContinuousLinearMap.precomp 𝕜 (LinearMap.range (synthesisLp ha)).subtypeL).comp
    (bochnerDualMap 𝕜 X μ p p.conjExponent)

variable (ha : ∀ i, MemLp (a i) p μ)

/-- A density acts on a coefficient sum by the integral pairing. -/
@[simp]
theorem finiteDualRestriction_apply (F : Lp (StrongDual 𝕜 X) p.conjExponent μ)
    (u : LinearMap.range (synthesisLp (X := X) ha)) :
    finiteDualRestriction ha F u = ∫ ω, F ω (u.val ω) ∂μ :=
  bochnerDualMap_apply F u.val

/-- The moments of a representative give the coordinates of its restricted functional. -/
theorem finiteDualCoordinates_finiteDualRestriction_toLp {F : Ω → StrongDual 𝕜 X}
    (hF : MemLp F p.conjExponent μ) (i : ι) :
    finiteDualCoordinates ha (finiteDualRestriction ha (hF.toLp F)) i =
      ∫ ω, a i ω • F ω ∂μ := by
  classical
  ext x
  simp only [finiteDualCoordinates_apply, synthesisLpSingle_apply, finiteDualRestriction,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, Submodule.subtypeL_apply,
    LinearMap.rangeRestrict, LinearMap.codRestrict_apply, synthesisLp_single]
  rw [bochnerDualMap_apply_of_ae_eq hF.coeFn_toLp
      ((ha i).smul (r := p) (memLp_top_const x)).coeFn_toLp,
    ContinuousLinearMap.integral_apply ((ha i).integrable_smul hF)]
  simp

/-- The coordinates of the restricted functional are the moments of its density. -/
@[simp]
theorem finiteDualCoordinates_finiteDualRestriction
    (F : Lp (StrongDual 𝕜 X) p.conjExponent μ) (i : ι) :
    finiteDualCoordinates ha (finiteDualRestriction ha F) i = ∫ ω, a i ω • F ω ∂μ := by
  simpa only [Lp.toLp_coeFn] using
    finiteDualCoordinates_finiteDualRestriction_toLp ha (Lp.memLp F) i

/-- Biorthogonal scalar coordinates identify the whole continuous dual of the finite
coefficient space with tuples of continuous functionals on the vector space. -/
def BiorthogonalAt.finiteDualEquiv {b : ι → Ω → 𝕜} (hab : BiorthogonalAt a b p μ) :
    StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left)) ≃L[𝕜]
      (ι → StrongDual 𝕜 X) := by
  refine ContinuousLinearEquiv.ofBijective
    (𝕜 := 𝕜) (𝕜' := 𝕜) (σ := RingHom.id 𝕜)
    (E := StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left)))
    (F := ι → StrongDual 𝕜 X) (finiteDualCoordinates hab.memLp_left)
    (LinearMap.ker_eq_bot.mpr ?_) (LinearMap.range_eq_top.mpr ?_)
  · exact finiteDualCoordinates_injective hab.memLp_left
  · intro f
    have hG := hab.memLp_sum_conj_smul f
    refine ⟨finiteDualRestriction hab.memLp_left (hG.toLp _), ?_⟩
    funext i
    rw [ContinuousLinearMap.coe_coe, finiteDualCoordinates_finiteDualRestriction_toLp,
      hab.integral_smul_sum_conj_smul]

/-- The dual equivalence extracts the restrictions to the elementary coefficient sums. -/
@[simp]
theorem BiorthogonalAt.finiteDualEquiv_apply {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left))) :
    hab.finiteDualEquiv Φ = finiteDualCoordinates hab.memLp_left Φ :=
  (rfl)

/-- The inverse dual equivalence recovers a functional from its coordinates. -/
@[simp]
theorem BiorthogonalAt.finiteDualEquiv_symm_finiteDualCoordinates {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ)
    (Φ : StrongDual 𝕜 (LinearMap.range (synthesisLp (X := X) hab.memLp_left))) :
    hab.finiteDualEquiv.symm (finiteDualCoordinates hab.memLp_left Φ) = Φ :=
  hab.finiteDualEquiv.symm_apply_apply Φ

/-- Taking coordinates recovers the tuple used to construct a functional. -/
@[simp]
theorem BiorthogonalAt.finiteDualCoordinates_finiteDualEquiv_symm {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (f : ι → StrongDual 𝕜 X) :
    finiteDualCoordinates hab.memLp_left (hab.finiteDualEquiv.symm f) = f :=
  hab.finiteDualEquiv.apply_symm_apply f

/-- The functional associated with a coordinate tuple evaluates by the finite dual pairing. -/
@[simp]
theorem BiorthogonalAt.finiteDualEquiv_symm_apply_synthesis {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (f : ι → StrongDual 𝕜 X) (x : ι → X) :
    hab.finiteDualEquiv.symm f ((synthesisLp hab.memLp_left).rangeRestrict x) =
      ∑ i, f i (x i) := by
  rw [← sum_finiteDualCoordinates_apply, ← hab.finiteDualEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The coordinate tuple has exactly the operator norm of its associated functional. -/
@[simp]
theorem BiorthogonalAt.enorm_finiteDualEquiv_symm {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (f : ι → StrongDual 𝕜 X) :
    ‖hab.finiteDualEquiv.symm f‖ₑ = jointDualNorm a p μ f := by
  rw [← jointDualNorm_finiteDualCoordinates hab.memLp_left, ← hab.finiteDualEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end Coordinates

section Quotient

variable [Fact (1 ≤ p)] {a : ι → Ω → 𝕜}

/-- **Hahn–Banach extension of the coefficient functional.** Some functional on `Lᵖ(μ; X)`
of norm at most the dual norm sends `a i • x` to `f i x`. -/
private theorem BiorthogonalAt.exists_extension {b : ι → Ω → 𝕜} (hab : BiorthogonalAt a b p μ)
    (f : ι → StrongDual 𝕜 X) :
    ∃ Φ : StrongDual 𝕜 (Lp X p μ), ‖Φ‖ₑ ≤ jointDualNorm a p μ f ∧
      ∀ i x, Φ (((hab.memLp_left i).smul (memLp_top_const x)).toLp _) = f i x := by
  classical
  let V := LinearMap.range (synthesisLp (X := X) hab.memLp_left)
  obtain ⟨Φ, hΦV, hΦ⟩ := exists_extension_norm_eq V (hab.finiteDualEquiv.symm f)
  refine ⟨Φ, ?_, fun i x ↦ ?_⟩
  · exact le_of_eq (by rw [← ofReal_norm, hΦ, ofReal_norm, hab.enorm_finiteDualEquiv_symm])
  simpa [LinearMap.rangeRestrict, hab.finiteDualEquiv_symm_apply_synthesis,
    Pi.single_apply, apply_ite] using
    hΦV ((synthesisLp hab.memLp_left).rangeRestrict (Pi.single i x))

variable [IsFiniteMeasure μ]

omit [Fintype ι] in
/-- **An approximate density.** For every `δ > 0`, a functional `Φ` on `Lᵖ(μ; X)` has a
density `G` with `‖G‖_{p'} ≤ ‖Φ‖` whose pairings with `a i • x` are within `2 ‖Φ‖ δ ‖x‖` of
`Φ (a i • x)`. -/
private theorem exists_approximate_density [Finite ι] (ha : ∀ i, MemLp (a i) p μ)
    (Φ : StrongDual 𝕜 (Lp X p μ)) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ G : Ω → StrongDual 𝕜 X, MemLp G p.conjExponent μ ∧
      eLpNorm G p.conjExponent μ ≤ ‖Φ‖ₑ ∧ ∀ i x,
        ‖Φ (((ha i).smul (memLp_top_const x)).toLp _) - (∫ ω, a i ω • G ω ∂μ) x‖ₑ ≤
          2 * ‖Φ‖ₑ * δ * ‖x‖ₑ := by
  have := Fintype.ofFinite ι
  -- Approximate the coordinates by a simple function within `δ`.
  obtain ⟨s, hs⟩ := (memLp_pi_iff.2 ha).exists_simpleFunc_eLpNorm_sub_lt_of_properSpace hδ
  have hsm (i : ι) : MemLp (fun ω ↦ s ω i) p μ :=
    memLp_pi_iff.1 (s.memLp_of_isFiniteMeasure p μ) i
  have hsi (i : ι) : eLpNorm (fun ω ↦ a i ω - s ω i) p μ ≤ δ :=
    (eLpNorm_mono ((ha i).sub (hsm i)).aestronglyMeasurable
      fun ω ↦ norm_le_pi_norm (fun i ↦ a i ω - s ω i) i).trans hs.le
  -- The functional has a density on the fibres of the approximation.
  let t : Ω → s.range := fun ω ↦ ⟨s ω, s.mem_range_self ω⟩
  obtain ⟨c, hrep, hc⟩ := Φ.exists_density_comp_of_finite (q := p.conjExponent)
    (s.measurable.subtype_mk : Measurable t)
  set G : Ω → StrongDual 𝕜 X := fun ω ↦ c (t ω)
  have hG : MemLp G p.conjExponent μ :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 (hc.trans_lt eNorm_lt_top)
  refine ⟨G, hG, hc, fun i x ↦ ?_⟩
  have hd : MemLp (fun ω ↦ (a i - fun ω ↦ s ω i) ω • x) p μ :=
    ((ha i).sub (hsm i)).smul (memLp_top_const x)
  have hsx : MemLp (fun ω ↦ s ω i • x) p μ := (hsm i).smul (memLp_top_const x)
  -- Split `a i = s i + (a i - s i)`; the density is exact on the first part.
  have h1 : Φ (((ha i).smul (memLp_top_const x)).toLp _) = Φ (hsx.toLp _) + Φ (hd.toLp _) := by
    rw [← map_add, ← MemLp.toLp_add]
    exact congrArg Φ (MemLp.toLp_congr _ _ (ae_of_all _ fun ω ↦ by simp [sub_smul]))
  have h2a : Φ (hsx.toLp _) = ∫ ω, G ω (s ω i • x) ∂μ :=
    hrep (fun k ↦ (k : ι → 𝕜) i • x) _ hsx.coeFn_toLp
  have h2 : (∫ ω, a i ω • G ω ∂μ) x =
      Φ (hsx.toLp _) + ∫ ω, G ω ((a i - fun ω ↦ s ω i) ω • x) ∂μ := by
    rw [ContinuousLinearMap.integral_apply ((ha i).integrable_smul hG), h2a,
      ← integral_add (hG.integrable_apply hsx) (hG.integrable_apply hd)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [smul_apply, smul_eq_mul, map_smul, Pi.sub_apply]
    ring
  have hdn : eLpNorm (fun ω ↦ (a i - fun ω ↦ s ω i) ω • x) p μ ≤ δ * ‖x‖ₑ := by
    rw [eLpNorm_smul_const]
    exact mul_le_mul_left (hsi i) _
  rw [h1, h2, add_sub_add_left_eq_sub]
  calc ‖Φ (hd.toLp _) - ∫ ω, G ω ((a i - fun ω ↦ s ω i) ω • x) ∂μ‖ₑ
      ≤ ‖Φ (hd.toLp _)‖ₑ + ‖∫ ω, G ω ((a i - fun ω ↦ s ω i) ω • x) ∂μ‖ₑ := eNorm_sub_le
    _ ≤ ‖Φ‖ₑ * (δ * ‖x‖ₑ) + ‖Φ‖ₑ * (δ * ‖x‖ₑ) := by
        gcongr
        · exact Φ.le_opENorm_of_le ((Lp.eNorm_toLp hd).trans_le hdn)
        · exact enorm_integral_clm_apply_le.trans (mul_le_mul' hc hdn)
    _ = 2 * ‖Φ‖ₑ * δ * ‖x‖ₑ := by ring

/-- **Approximate representatives.** If the coordinates have biorthogonal tests, then for every
`δ > 0` some representative of `f` has norm at most
`D + δ (2 D ∑ j ‖b j‖_{p'})`, where `D` is the dual norm. -/
private theorem BiorthogonalAt.exists_representative_le {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (f : ι → StrongDual 𝕜 X)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ F : Ω → StrongDual 𝕜 X, MemLp F p.conjExponent μ ∧
      (∀ i, ∫ ω, a i ω • F ω ∂μ = f i) ∧
      eLpNorm F p.conjExponent μ ≤ jointDualNorm a p μ f +
        δ * (2 * jointDualNorm a p μ f * ∑ j, eLpNorm (b j) p.conjExponent μ) := by
  obtain ⟨Φ, hΦD, hΦa⟩ := hab.exists_extension f
  obtain ⟨G, hG, hGn, hGa⟩ := exists_approximate_density hab.memLp_left Φ hδ
  -- Correct the moments of `G` with the biorthogonal tests.
  set e : ι → StrongDual 𝕜 X := fun i ↦ f i - ∫ ω, a i ω • G ω ∂μ with he_def
  have he (i : ι) : ‖e i‖ₑ ≤ 2 * ‖Φ‖ₑ * δ :=
    ContinuousLinearMap.opENorm_le_bound _ fun x ↦ by
      simpa [he_def, ← hΦa i x] using hGa i x
  have hcorr := hab.memLp_sum_conj_smul e
  refine ⟨G + fun ω ↦ ∑ j, conj (b j ω) • e j, hG.add hcorr, fun i ↦ ?_, ?_⟩
  · simp_rw [Pi.add_apply, smul_add]
    rw [integral_add ((hab.memLp_left i).integrable_smul hG)
      ((hab.memLp_left i).integrable_smul hcorr), hab.integral_smul_sum_conj_smul e i, he_def,
      add_sub_cancel]
  have hsum : (fun ω ↦ ∑ j, conj (b j ω) • e j) = ∑ j, fun ω ↦ conj (b j ω) • e j := by
    ext ω
    simp
  calc eLpNorm (G + fun ω ↦ ∑ j, conj (b j ω) • e j) p.conjExponent μ
      ≤ eLpNorm G p.conjExponent μ +
          eLpNorm (fun ω ↦ ∑ j, conj (b j ω) • e j) p.conjExponent μ :=
        eLpNorm_add_le (ε := StrongDual 𝕜 X) Fact.out
    _ ≤ jointDualNorm a p μ f + ∑ j, eLpNorm (b j) p.conjExponent μ * (2 * ‖Φ‖ₑ * δ) := by
        gcongr
        · exact hGn.trans hΦD
        · rw [hsum]
          refine (eLpNorm_sum_le (ε' := StrongDual 𝕜 X) Fact.out).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)
          refine (eLpNorm_smul_const (star (b j)) (e j) _ μ).trans_le ?_
          rw [eLpNorm_star]
          exact mul_le_mul_right (he j) _
    _ = jointDualNorm a p μ f + δ * (2 * ‖Φ‖ₑ * ∑ j, eLpNorm (b j) p.conjExponent μ) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ jointDualNorm a p μ f + δ * (2 * jointDualNorm a p μ f *
          ∑ j, eLpNorm (b j) p.conjExponent μ) := by
        gcongr

/-- **The dual norm of a finite coefficient space is a quotient norm.** If the coordinates
`a i ∈ Lᵖ(μ)`, `1 ≤ p ≤ ∞`, on a finite measure space have biorthogonal tests
`b j ∈ L^{p'}(μ)`, then the norm of the coefficient functional `x ↦ ∑ i, f i (x i)` with respect to
`‖∑ i, a i • x i‖_p` is the infimum of `‖F‖_{p'}` over all `F ∈ L^{p'}(μ; X⋆)` with moments
`∫ a i • F dμ = f i`. -/
theorem BiorthogonalAt.jointDualNorm_eq_iInf {b : ι → Ω → 𝕜} (hab : BiorthogonalAt a b p μ)
    (f : ι → StrongDual 𝕜 X) :
    jointDualNorm a p μ f = ⨅ (F : Ω → StrongDual 𝕜 X) (_ : MemLp F p.conjExponent μ)
      (_ : ∀ i, ∫ ω, a i ω • F ω ∂μ = f i), eLpNorm F p.conjExponent μ := by
  refine le_antisymm (le_iInf₂ fun F hF ↦ le_iInf fun hFf ↦
    jointDualNorm_le_eLpNorm hab.memLp_left hF hFf) ?_
  rcases eq_or_ne (jointDualNorm a p μ f) ∞ with hD | hD
  · exact hD ▸ le_top
  set C := 2 * jointDualNorm a p μ f * ∑ j, eLpNorm (b j) p.conjExponent μ
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hD)
    (ENNReal.sum_ne_top.2 fun j _ ↦ (hab.memLp_right j).eLpNorm_ne_top)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ * C ≤ ε := by
    rcases eq_or_ne C 0 with h0 | h0
    · exact ⟨1, one_ne_zero, by simp [h0]⟩
    · exact ⟨ε / C, (ENNReal.div_pos (by simpa using hε.ne') hC).ne',
        (ENNReal.div_mul_cancel h0 hC).le⟩
  obtain ⟨F, hF, hFf, hFn⟩ := hab.exists_representative_le f hδ0
  exact (iInf₂_le F hF).trans ((iInf_le _ hFf).trans (hFn.trans (by gcongr)))

end Quotient

end TauCeti
