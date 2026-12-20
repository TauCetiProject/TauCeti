/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Biorthogonal
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Atom
import TauCeti.MeasureTheory.Function.Lp.Linfty.Approximation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The dual norm of a finite coefficient space

Let `a i`, `i ∈ ι`, be finitely many scalar functions in `Lᵖ(μ)`, `1 ≤ p ≤ ∞`, on a finite
measure space. A tuple `x : ι → X` of vectors in a normed space has the coefficient norm
`TauCeti.jointSumNorm a p μ x = ‖∑ i, a i • x i‖_{Lᵖ(μ; X)}`. A tuple `f : ι → X⋆` of functionals
acts on such tuples by `x ↦ ∑ i, f i (x i)`, and `TauCeti.jointDualNorm a p μ f` is the norm of
this action. We identify it with a quotient norm of `L^{p'}(μ; X⋆)`.

A function `F ∈ L^{p'}(μ; X⋆)` *represents* `f` if `∫ a i • F dμ = f i` for every `i`. Then
`∑ i, f i (x i)` is the integral pairing of `F` with `∑ i, a i • x i`
(`TauCeti.sum_integral_smul_apply`), so Hölder's inequality bounds the dual norm by the norm of
any representative (`TauCeti.jointDualNorm_le_eLpNorm`). If the coordinates admit biorthogonal tests
`b j ∈ L^{p'}(μ)` (`TauCeti.BiorthogonalAt`), then `∑ j, conj (b j) • f j` represents `f`
(`TauCeti.BiorthogonalAt.integral_smul_sum_conj_smul`), and the dual norm is the infimum of the
norms of all representatives (`TauCeti.BiorthogonalAt.jointDualNorm_eq_iInf`). No completeness of
`X` and no Radon–Nikodým property of `X⋆` is needed, and the endpoints `p = 1` and `p = ∞` are
included.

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

/-- A coefficient sum `∑ i, a i • x i` with coordinates `a i ∈ Lᵖ(μ)` lies in `Lᵖ(μ; X)`. -/
theorem memLp_sum_smul_const {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {a : ι → Ω → 𝕜}
    (ha : ∀ i, MemLp (a i) p μ) (x : ι → X) :
    MemLp (fun ω ↦ ∑ i, a i ω • x i) p μ :=
  memLp_finsetSum _ fun i _ ↦ (ha i).smul (memLp_top_const (x i))

/-- The coefficient functional is bounded by its dual norm on the closed unit ball. -/
theorem enorm_sum_apply_le_jointDualNorm {x : ι → X} (hx : jointSumNorm a p μ x ≤ 1) :
    ‖∑ i, f i (x i)‖ₑ ≤ jointDualNorm a p μ f :=
  le_iSup₂ (f := fun x (_ : jointSumNorm a p μ x ≤ 1) ↦ ‖∑ i, f i (x i)‖ₑ) x hx

/-- The dual norm is at most `C` exactly when the coefficient functional is bounded by `C` on the
closed unit ball. -/
theorem jointDualNorm_le_iff {C : ℝ≥0∞} :
    jointDualNorm a p μ f ≤ C ↔ ∀ x, jointSumNorm a p μ x ≤ 1 → ‖∑ i, f i (x i)‖ₑ ≤ C :=
  iSup₂_le_iff

end Definitions

section Representatives

variable {a : ι → Ω → 𝕜} [Fact (1 ≤ p)]

/-- The coefficient functional evaluated on a tuple through the moments of `F` is the integral
pairing of `F` with the corresponding random sum. -/
theorem sum_integral_smul_apply (ha : ∀ i, MemLp (a i) p μ) {F : Ω → StrongDual 𝕜 X}
    (hF : MemLp F p.conjExponent μ) (x : ι → X) :
    ∑ i, (∫ ω, a i ω • F ω ∂μ) (x i) = ∫ ω, F ω (∑ i, a i ω • x i) ∂μ := by
  simp_rw [map_sum, map_smul]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.integral_apply ((ha i).integrable_smul hF)]
    simp only [smul_apply, smul_eq_mul]
  · exact (ContinuousLinearMap.apply 𝕜 𝕜 (x i)).integrable_comp ((ha i).integrable_smul hF)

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

end Synthesis

section Quotient

variable [Fact (1 ≤ p)] {a : ι → Ω → 𝕜}

/-- The conjugate exponent of `p ≥ 1` is at least one. -/
private local instance : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩

/-- The conjugate exponent of `p ≥ 1` is Hölder conjugate to `p`. -/
private local instance : p.conjExponent.HolderConjugate p :=
  (inferInstance : p.HolderConjugate _).symm

/-- **Hahn–Banach extension of the coefficient functional.** If the dual norm `D` is finite, some
functional on `Lᵖ(μ; X)` of norm at most `D` sends `a i • x` to `f i x`. -/
private theorem BiorthogonalAt.exists_extension {b : ι → Ω → 𝕜} (hab : BiorthogonalAt a b p μ)
    (f : ι → StrongDual 𝕜 X) (hD : jointDualNorm a p μ f ≠ ∞) :
    ∃ Φ : StrongDual 𝕜 (Lp X p μ), ‖Φ‖ₑ ≤ jointDualNorm a p μ f ∧
      ∀ i x, Φ (((hab.memLp_left i).smul (memLp_top_const x)).toLp _) = f i x := by
  classical
  have ha := hab.memLp_left
  -- The coefficient functional on all of `Lᵖ(μ; X)`, through the canonical representative.
  have hG₀ := hab.memLp_sum_conj_smul f
  set ψ : StrongDual 𝕜 (Lp X p μ) := bochnerDualMap 𝕜 X μ p p.conjExponent (hG₀.toLp _)
    with hψ_def
  have hψ (x : ι → X) : ψ (synthesisLp ha x) = ∑ i, f i (x i) := by
    rw [hψ_def, bochnerDualMap_apply_of_ae_eq hG₀.coeFn_toLp (coeFn_synthesisLp ha x),
      ← sum_integral_smul_apply ha hG₀ x]
    simp [hab.integral_smul_sum_conj_smul]
  -- Its restriction to the coefficient sums has norm at most `D`; extend it by Hahn–Banach.
  let V := LinearMap.range (synthesisLp (X := X) ha)
  have hφ : ‖ψ.comp V.subtypeL‖ ≤ (jointDualNorm a p μ f).toReal := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm ENNReal.toReal_nonneg fun F hF ↦ ?_
    obtain ⟨x, hx⟩ := F.property
    have hxD : jointSumNorm a p μ x ≤ 1 := by
      rw [← enorm_synthesisLp ha, hx, ← ofReal_norm, Submodule.norm_coe]
      exact ENNReal.ofReal_le_one.2 hF.le
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← hx, hψ]
    exact (ENNReal.toReal_mono hD (enorm_sum_apply_le_jointDualNorm hxD)).trans_eq'
      (toReal_eNorm _).symm
  obtain ⟨Φ, hΦV, hΦ⟩ := exists_extension_norm_eq V (ψ.comp V.subtypeL)
  refine ⟨Φ, ?_, fun i x ↦ ?_⟩
  · rw [← ofReal_norm, hΦ, ← ENNReal.ofReal_toReal hD]
    exact ENNReal.ofReal_le_ofReal hφ
  have hS : synthesisLp ha (Pi.single i x) = ((ha i).smul (memLp_top_const x)).toLp _ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_synthesisLp ha (Pi.single i x),
      ((ha i).smul (r := p) (memLp_top_const x)).coeFn_toLp] with ω h₁ h₂
    simp [h₁, h₂, Pi.single_apply]
  rw [← hS, hΦV ⟨_, LinearMap.mem_range_self _ _⟩]
  simp [hψ, Pi.single_apply, apply_ite]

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

/-- **Approximate representatives.** If the coordinates have biorthogonal tests and the dual
norm `D` is finite, then for every `δ > 0` some representative of `f` has norm at most
`D + δ (2 D ∑ j ‖b j‖_{p'})`. -/
private theorem BiorthogonalAt.exists_representative_le {b : ι → Ω → 𝕜}
    (hab : BiorthogonalAt a b p μ) (f : ι → StrongDual 𝕜 X) (hD : jointDualNorm a p μ f ≠ ∞)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ F : Ω → StrongDual 𝕜 X, MemLp F p.conjExponent μ ∧
      (∀ i, ∫ ω, a i ω • F ω ∂μ = f i) ∧
      eLpNorm F p.conjExponent μ ≤ jointDualNorm a p μ f +
        δ * (2 * jointDualNorm a p μ f * ∑ j, eLpNorm (b j) p.conjExponent μ) := by
  obtain ⟨Φ, hΦD, hΦa⟩ := hab.exists_extension f hD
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
  obtain ⟨F, hF, hFf, hFn⟩ := hab.exists_representative_le f hD hδ0
  exact (iInf₂_le F hF).trans ((iInf_le _ hFf).trans (hFn.trans (by gcongr)))

end Quotient

end TauCeti
