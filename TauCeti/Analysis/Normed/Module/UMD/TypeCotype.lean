/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.TypeCotype
import TauCeti.Analysis.Normed.Module.UMD.NonUMD
import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Basic
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.RademacherSum.Dual.Cotype
import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteTest
import TauCeti.Analysis.Normed.Module.RademacherSum.L1
import TauCeti.Data.ENNReal.Holder

/-!
# Type and cotype of UMD spaces

A real or complex normed space with a finite UMD cube constant at one exponent from one
through infinity has Rademacher type strictly above one. If it is complete, it also has finite
Rademacher cotype. Under the randomized martingale bounds these give martingale type above one
and finite martingale cotype, at every outer moment for which the moment comparison applies.

For type, the finite cube constant excludes almost isometric copies of real `ℓ¹` of some
dimension `m ≥ 2`, because the UMD constants of these spaces grow logarithmically. The finite
type-two constant of length `m` is then strictly below `√m`, which gives nontrivial type by
submultiplicativity. For cotype, the real continuous dual has a finite cube constant at the
conjugate exponent, hence nontrivial type, and type of the dual gives cotype of the space at
the conjugate exponent. A complex space is treated through its underlying real space: real
signs and norms do not see the complex structure.

## Main results

* `TauCeti.UMD.exists_nontrivialType_of_beta_ne_top`: Rademacher type `s` for some `1 < s ≤ 2`.
* `TauCeti.UMD.exists_hasCotype_of_beta_ne_top`: Rademacher cotype `q` for some `2 ≤ q < ∞`.
* `TauCeti.UMD.exists_martingaleTypeBound_of_beta_ne_top` and
  `TauCeti.UMD.exists_martingaleCotypeBound_of_beta_ne_top`: the martingale forms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.3.12–4.3.13, pp. 311–313.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8.
* B. Maurey and G. Pisier, *Séries de variables aléatoires vectorielles indépendantes et
  propriétés géométriques des espaces de Banach*, Studia Math. 58 (1976), 45–90.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- A real or complex normed space with a finite UMD cube constant at an exponent from one
through infinity has Rademacher type `s` for some `1 < s ≤ 2`. Completeness is not needed. -/
theorem exists_nontrivialType_of_beta_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (h : beta 𝕜 E p ≠ ∞) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∃ T : ℝ≥0, HasType E (.ofReal s) T := by
  obtain ⟨n, hn, hF⟩ :=
    exists_not_finitelyRepresentable_piLp_one hp (ne_top_of_le_ne_top h beta_real_le)
  exact exists_nontrivialType_of_typeConstant_lt_sqrt hn
    (rademacherTypeConstant_lt_sqrt_of_not_finitelyRepresentable hF)

/-- A real or complex Banach space with a finite UMD cube constant at an exponent from one
through infinity has Rademacher cotype `q` for some finite `q ≥ 2`. -/
theorem exists_hasCotype_of_beta_ne_top [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : beta 𝕜 E p ≠ ∞) :
    ∃ q : ℝ, 2 ≤ q ∧ ∃ K : ℝ≥0, HasCotype E (.ofReal q) K := by
  let p' := ENNReal.conjExponent p
  have : p'.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp).symm
  -- The real dual has a finite cube constant at the conjugate exponent, hence nontrivial type.
  have hd : beta ℝ (StrongDual ℝ E) p' ≠ ∞ := by
    rw [beta_dual (p := p)]
    exact ne_top_of_le_ne_top h beta_real_le
  obtain ⟨s, hs, hs2, T, hT⟩ :=
    exists_nontrivialType_of_beta_ne_top (ENNReal.HolderConjugate.one_le p' p) hd
  have hss : s.HolderConjugate s.conjExponent := .conjExponent hs
  have : (ENNReal.ofReal s).HolderConjugate (.ofReal s.conjExponent) := hss.ennrealOfReal
  have h2 := ENNReal.HolderConjugate.two_le (p := .ofReal s) (q := .ofReal s.conjExponent)
    (by simpa using ENNReal.ofReal_le_ofReal hs2)
  exact ⟨s.conjExponent, by simpa using h2, T, hT.hasCotype_of_dual⟩

/-- A real or complex Banach space with a finite UMD cube constant at an exponent `p ≥ 1` has
martingale type `s` for some `1 < s ≤ 2`, at every outer moment `r` with `1 < r ≤ 2`. -/
theorem exists_martingaleTypeBound_of_beta_ne_top [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p)
    (h : beta 𝕜 E (.ofReal p) ≠ ∞) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧
      ∀ r : ℝ, 1 < r → r ≤ 2 → ∃ A : ℝ≥0, MartingaleTypeBound E s r A := by
  obtain ⟨s, hs, hs2, T, hT⟩ :=
    exists_nontrivialType_of_beta_ne_top (ENNReal.one_le_ofReal.mpr hp) h
  refine ⟨s, hs, hs2, fun r hr hr2 ↦ ?_⟩
  obtain ⟨C, hC⟩ := beta_ne_top_iff.mp (beta_ne_top_of_exponent hp hr h)
  exact ⟨C * T, (hC.randomBound (ENNReal.one_le_ofReal.mpr hr.le) ENNReal.ofReal_ne_top
    false).martingaleTypeBound (zero_lt_one.trans hs) hr.le hr2 hT⟩

/-- A real or complex Banach space with a finite UMD cube constant at an exponent `p ≥ 1` has
martingale cotype `q` for some finite `q ≥ 2`, at every outer moment `r ≥ 2`. -/
theorem exists_martingaleCotypeBound_of_beta_ne_top [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p)
    (h : beta 𝕜 E (.ofReal p) ≠ ∞) :
    ∃ q : ℝ, 2 ≤ q ∧ ∀ r : ℝ, 2 ≤ r → ∃ A : ℝ≥0, MartingaleCotypeBound E q r A := by
  obtain ⟨q, hq, K, hK⟩ := exists_hasCotype_of_beta_ne_top (ENNReal.one_le_ofReal.mpr hp) h
  refine ⟨q, hq, fun r hr ↦ ?_⟩
  have hr1 : 1 < r := one_lt_two.trans_le hr
  obtain ⟨C, hC⟩ := beta_ne_top_iff.mp (beta_ne_top_of_exponent hp hr1 h)
  exact ⟨K * C, (hC.randomBound (ENNReal.one_le_ofReal.mpr hr1.le) ENNReal.ofReal_ne_top
    true).martingaleCotypeBound (two_pos.trans_le hq) hr hK⟩

end TauCeti.UMD
