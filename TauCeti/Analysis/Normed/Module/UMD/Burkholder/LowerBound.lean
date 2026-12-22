/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
public import TauCeti.Analysis.Normed.Module.UMD.Duality
import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.LowerBound

/-!
# The sharp universal lower bound for UMD constants

Every nonzero real or complex normed space has optimal cube constant at least
`max p (Real.conjExponent p) - 1`, for `p > 1`. The result also applies to seminormed
spaces with nonzero seminorm and requires no completeness.

The homogeneous zigzag-concave Burkholder envelope gives the lower bound `p - 1`.
Conjugate-exponent duality on the scalar field supplies the other bound, and an isometric
scalar line transfers both to every space with nonzero seminorm. Together with Hilbert
subordination this identifies the optimal Hilbert-space constant.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.5.7 and 4.5.10, pp. 337–343.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. 12 (1984), §§14–15.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.UMD

/-- Every admissible cube constant on a real or complex seminormed space with nonzero
seminorm is at least `p - 1` at exponent `p > 1`. Completeness is unnecessary. -/
theorem CubeBound.sub_one_le {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NontrivialTopology E] {p : ℝ} {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) (hp : 1 < p) : p - 1 ≤ C := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hscalar := hC.of_linearIsometry (LinearIsometry.toSpanSingleton 𝕜 E he)
  obtain ⟨U, hU, _, hdom, hhom, hphase⟩ :=
    (burkholder_certificate (zero_lt_one.trans hp) C).mp hscalar
  apply hU.sub_one_le_of_homogeneous_majorant hp C.coe_nonneg hdom
  · intro a ha x y
    simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.norm_ofReal,
      abs_of_nonneg ha] using hhom (a : 𝕜) x y
  · intro x y
    simpa only [neg_one_smul, one_smul] using
      hphase (-1) 1 (by simp) (by simp) x y

/-- Every cube bound on a real or complex seminormed space with nonzero seminorm is at
least the larger conjugate exponent minus one, for `p > 1`. -/
theorem CubeBound.max_conjExponent_sub_one_le {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NontrivialTopology E]
    {p : ℝ} {C : ℝ≥0} (hC : CubeBound 𝕜 E (.ofReal p) C) (hp : 1 < p) :
    max p (Real.conjExponent p) - 1 ≤ C := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hscalar := hC.of_linearIsometry (LinearIsometry.toSpanSingleton 𝕜 E he)
  have hpq := Real.HolderConjugate.conjExponent hp
  let := hpq.symm.ennrealOfReal
  have hdual : CubeBound 𝕜 (StrongDual 𝕜 𝕜) (.ofReal (Real.conjExponent p)) C :=
    cubeBound_dual_iff.mpr hscalar
  have hlow := hscalar.sub_one_le hp
  have hconj := hdual.sub_one_le hpq.symm.lt
  exact (max_sub_sub_right p (Real.conjExponent p) 1).symm.le.trans (max_le hlow hconj)

/-- The universal sharp lower bound for the optimal cube constant, including infinite
constants and incomplete seminormed spaces with nonzero seminorm. -/
theorem max_conjExponent_sub_one_le_beta {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NontrivialTopology E]
    {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (max p (Real.conjExponent p) - 1) ≤ beta 𝕜 E (.ofReal p) := by
  apply le_beta_iff.mpr
  intro C hC
  exact ENNReal.ofReal_le_coe.mpr (hC.max_conjExponent_sub_one_le hp)

end TauCeti.UMD
