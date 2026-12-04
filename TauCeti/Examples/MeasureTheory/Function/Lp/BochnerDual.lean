/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Worked checks: the integral pairing of Bochner spaces at its endpoints

These examples check hypotheses and conventions of the duality theory of Bochner spaces on the
smallest measure spaces where they matter.

**An infinite point mass.** For a point `a` of a measurable space, the measure `μ = ∞ • δₐ` gives
every measurable set measure `0` or `∞`, so it is neither σ-finite nor semifinite.

* Every measurable set of finite `μ`-measure is null, so every simple function supported on a set
  of finite measure vanishes `μ`-almost everywhere, and the support-restricted space
  `TauCeti.linftySigma` is zero.
  The constant scalar function one nevertheless has native `L∞` norm one. Hence the
  σ-finiteness hypothesis of `TauCeti.linftySigma_eq_top` cannot be dropped: here the native space
  is strictly larger than `L∞_σ`.
* For `0 < p < ∞` the Bochner space `Lᵖ(μ; X)` is zero. In particular the integral
  pairing `TauCeti.bochnerDualMap 𝕜 X μ 1 ∞` sends every `g ∈ L∞(μ; X⋆)` to the zero functional,
  although the constant class of a nonzero functional has positive norm. Hence the semifiniteness
  hypothesis of `TauCeti.norm_bochnerDualMap_one` cannot be dropped, and on an arbitrary measure
  space the isometric endpoint statement must use `L∞_σ`
  (`TauCeti.norm_bochnerDualMap_linftySigma`), which is zero here.

**The complex scalar convention.** On a probability space concentrated at a point, over `ℂ`, the
integral pairing of the constant function one with the constant functional `z ↦ i z` is `i`, for
every pair of Hölder conjugate exponents. The pairing `⟨f, g⟩ = ∫ g(s) (f(s)) dμ(s)` is therefore
bilinear, with no complex conjugation.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.2.15 and Remark 1.2.16, and Proposition 1.3.1.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Examples.BochnerDual

/-! ### An infinite point mass -/

section InfinitePointMass

variable {S : Type*} [MeasurableSpace S] (a : S)

/-- Every measurable set of finite measure for the infinite point mass `∞ • δₐ` is null: it has
measure `∞` if it contains `a` and `0` otherwise. -/
theorem top_smul_dirac_eq_zero_of_lt_top {s : Set S} (hs : MeasurableSet s)
    (hfin : ((∞ : ℝ≥0∞) • Measure.dirac a) s < ∞) :
    ((∞ : ℝ≥0∞) • Measure.dirac a) s = 0 := by
  by_cases ha : a ∈ s <;> simp_all [Measure.dirac_apply' a hs]

variable (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The support-restricted space `L∞_σ` of the infinite point mass `∞ • δₐ` is zero. -/
theorem linftySigma_top_smul_dirac : linftySigma 𝕜 E ((∞ : ℝ≥0∞) • Measure.dirac a) = ⊥ :=
  linftySigma_eq_bot_of_forall_measure_eq_zero fun _ hs hfin ↦
    top_smul_dirac_eq_zero_of_lt_top a hs hfin

variable {E} in
/-- The constant class with value `c` in the native space `L∞(∞ • δₐ; E)` has norm `‖c‖`. -/
theorem norm_toLp_const_top_smul_dirac (c : E) :
    ‖(memLp_top_const (μ := (∞ : ℝ≥0∞) • Measure.dirac a) c).toLp _‖ = ‖c‖ := by
  rw [Lp.norm_toLp, eLpNorm_const c ENNReal.top_ne_zero (by simp)]
  simp

-- Every simple function supported on a set of finite measure vanishes almost everywhere, so
-- `L∞_σ` is zero, while the constant scalar function one has native `L∞` norm one.
example : ‖(memLp_top_const (μ := (∞ : ℝ≥0∞) • Measure.dirac a) (1 : 𝕜)).toLp _‖ = 1 := by
  rw [norm_toLp_const_top_smul_dirac, norm_one]

/-- The support-restricted space `L∞_σ` of the infinite point mass `∞ • δₐ` is a proper subspace of
the native scalar space `L∞(∞ • δₐ)`. So σ-finiteness cannot be dropped from
`TauCeti.linftySigma_eq_top`. -/
theorem linftySigma_top_smul_dirac_ne_top :
    linftySigma 𝕜 𝕜 ((∞ : ℝ≥0∞) • Measure.dirac a) ≠ ⊤ := by
  intro htop
  have h1 := htop ▸ Submodule.mem_top (x := (memLp_top_const
    (μ := (∞ : ℝ≥0∞) • Measure.dirac a) (1 : 𝕜)).toLp _)
  rw [linftySigma_top_smul_dirac, Submodule.mem_bot] at h1
  simpa [h1] using norm_toLp_const_top_smul_dirac a (1 : 𝕜)

-- In particular the infinite point mass is not σ-finite.
example : ¬SigmaFinite ((∞ : ℝ≥0∞) • Measure.dirac a) := fun _ ↦
  linftySigma_top_smul_dirac_ne_top a 𝕜 linftySigma_eq_top

/-- For `0 < p < ∞`, the Bochner space `Lᵖ(∞ • δₐ; E)` is zero: every measurable set of finite
measure is null. -/
theorem subsingleton_Lp_top_smul_dirac {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    Subsingleton (Lp E p ((∞ : ℝ≥0∞) • Measure.dirac a)) :=
  (subsingleton_Lp_iff hp0 hp).2 <| .inr fun _ hs hfin ↦
    top_smul_dirac_eq_zero_of_lt_top a hs hfin.lt_top

end InfinitePointMass

section Pairing

variable {S : Type*} [MeasurableSpace S] (a : S) {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- On the infinite point mass `∞ • δₐ`, every `g ∈ L∞(∞ • δₐ; X⋆)` pairs to the zero functional
on `L¹(∞ • δₐ; X)`, which is the zero space. -/
theorem bochnerDualMap_one_top_smul_dirac
    (g : Lp (StrongDual 𝕜 X) ∞ ((∞ : ℝ≥0∞) • Measure.dirac a)) :
    bochnerDualMap 𝕜 X ((∞ : ℝ≥0∞) • Measure.dirac a) 1 ∞ g = 0 := by
  have := subsingleton_Lp_top_smul_dirac a X one_ne_zero ENNReal.one_ne_top
  ext f
  simp [Subsingleton.elim f 0]

-- The constant class of a nonzero functional `x'` has norm `‖x'‖ > 0` but pairs to zero, so the
-- semifiniteness hypothesis of `TauCeti.norm_bochnerDualMap_one` cannot be dropped.
example {x' : StrongDual 𝕜 X} (hx' : x' ≠ 0) :
    ‖bochnerDualMap 𝕜 X ((∞ : ℝ≥0∞) • Measure.dirac a) 1 ∞
        ((memLp_top_const (μ := (∞ : ℝ≥0∞) • Measure.dirac a) x').toLp _)‖ <
      ‖(memLp_top_const (μ := (∞ : ℝ≥0∞) • Measure.dirac a) x').toLp _‖ := by
  rw [bochnerDualMap_one_top_smul_dirac, norm_zero, norm_toLp_const_top_smul_dirac]
  exact norm_pos_iff.2 hx'

-- On an arbitrary measure space the endpoint isometry `TauCeti.norm_bochnerDualMap_linftySigma`
-- uses `L∞_σ` instead, which is zero here.
example : linftySigma 𝕜 (StrongDual 𝕜 X) ((∞ : ℝ≥0∞) • Measure.dirac a) = ⊥ :=
  linftySigma_top_smul_dirac a 𝕜 (StrongDual 𝕜 X)

end Pairing

/-! ### The complex scalar convention -/

section Complex

variable {S : Type*} [MeasurableSpace S] (a : S) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [q.HolderConjugate p]

-- On a probability space concentrated at a point, pairing the constant function one with the
-- constant functional `z ↦ i z` gives `i`, for every pair of Hölder conjugate exponents: the
-- pairing is bilinear over `ℂ`, without complex conjugation.
example :
    bochnerDualMap ℂ ℂ (Measure.dirac a) p q
        ((memLp_const (Complex.I • ContinuousLinearMap.id ℂ ℂ)).toLp _)
        ((memLp_const (1 : ℂ)).toLp _) =
      Complex.I := by
  rw [bochnerDualMap_apply_of_ae_eq (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
  simp

end Complex

end TauCeti.Examples.BochnerDual
