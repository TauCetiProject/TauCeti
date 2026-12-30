/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank
public import TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank
public import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
import TauCeti.MeasureTheory.Integral.Lebesgue.Support
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.Haar.AbsDet
import TauCeti.NumberTheory.LocalField.Haar.UpperUnitriangularQuotient
import TauCeti.NumberTheory.LocalField.RankinSelberg.Support
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Order.Fin.Antitone
import TauCeti.RepresentationTheory.Whittaker.Growth
import TauCeti.RepresentationTheory.Whittaker.LocalField
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Group.Quotient.Periodic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Instances.Matrix

/-!
# Convergence of the local Rankin–Selberg integrals on a half-plane

Let `F` be a nonarchimedean local field, `ψ` a nontrivial unitary additive character of `F`, and `ρ`
and `ρ'` finitely generated admissible representations of `GLₙ(F)` and `GLₘ(F)`, for instance
irreducible ones. Let `W` and `W'` be functions `g ↦ ℓ (ρ g v)` and `g ↦ ℓ' (ρ' g v')` for Whittaker
functionals `ℓ` for `ψ` and `ℓ'` for `ψ⁻¹`. This file proves that the local integrals
`Ψ_j(s, W, W')` for `m < n`, and `Ψ(s, W, W', Φ)` for `m = n` and every continuous function `Φ` with
compact support, converge absolutely, and are holomorphic in `s`, on a right half-plane that does
not depend on `v`, `v'`, `j` and `Φ`.

In the Iwasawa decomposition `g = u t k` the integrand is bounded on the diagonal torus by a
constant times `B ^ (∑ᵢ |ord tᵢ|) |det t| ^ s`, with `B` independent of `v` and `v'`. It vanishes
unless the orders of the `tᵢ` are bounded below. For `m < n` this is a property of `W`; for `m = n`
the bound for the last entry comes from the compact support of `Φ`. Such a function is integrable
for large `re s` by `TauCeti.UpperUnitriangularQuotient.exists_forall_lintegral_lt_top_of_lt`. For
`m < n` the integrand has compact support in the variable `x` of the inner integral.

## Main results

* `TauCeti.RankinSelberg.exists_forall_integrable_unequalRankIntegrand`,
  `TauCeti.RankinSelberg.exists_forall_integrable_equalRankIntegrand`: absolute convergence.
* `TauCeti.RankinSelberg.exists_forall_differentiableOn_unequalRankIntegral`,
  `TauCeti.RankinSelberg.exists_forall_differentiableOn_equalRankIntegral`: holomorphy.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6,
  Proposition 6.2.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464, Theorem 2.7.
-/

public section

open HeckeRing.GLn Matrix GeneralLinearGroup MeasureTheory Measure Representation ValuativeRel
open scoped ENNReal NNReal Topology

namespace TauCeti.RankinSelberg

variable {F V V' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {m j n : ℕ}

/-! ### The integrands on the quotient -/

section Integrand

/-- The integrand of the local integral for `m < n` is a continuous function on
`(N \ GLₘ(F)) × M_{j × m}(F)`, for continuous Whittaker functions with opposite characters. -/
theorem continuous_unequalRankIntegrand_out (h : m + 1 + j < n + 1) {ψ : AddChar F ℂ}
    {W : GL (Fin (n + 1)) F → ℂ} {W' : GL (Fin (m + 1)) F → ℂ} (hW : IsWhittakerFunction ψ W)
    (hW' : IsWhittakerFunction ψ⁻¹ W') (hWc : Continuous W) (hWc' : Continuous W') (s : ℂ) :
    Continuous fun p : UpperUnitriangularQuotient (Fin (m + 1)) F ×
      Matrix (Fin j) (Fin (m + 1)) F ↦ unequalRankIntegrand h W W' s p.1.out p.2 := by
  refine Subgroup.continuous_uncurry_apply_out_of_forall_mul_eq _
    (fun u g ↦ funext (unequalRankIntegrand_coe_mul h hW hW' s u g)) ?_
  simp only [unequalRankIntegrand_def]
  exact ((hWc.comp (continuous_blockEmbedding h.le)).mul (hWc'.comp continuous_fst)).mul
    ((continuous_absDet_cpow _).comp continuous_fst)

/-- The integrand of the local integral for `m = n` is a continuous function on `N \ GLₙ(F)`, for
continuous Whittaker functions with opposite characters and a continuous function `Φ`. -/
theorem continuous_equalRankIntegrand_out {ψ : AddChar F ℂ} {W W' : GL (Fin (n + 1)) F → ℂ}
    {Φ : (Fin (n + 1) → F) → ℂ} (hW : IsWhittakerFunction ψ W) (hW' : IsWhittakerFunction ψ⁻¹ W')
    (hWc : Continuous W) (hWc' : Continuous W') (hΦ : Continuous Φ) (s : ℂ) :
    Continuous fun q : UpperUnitriangularQuotient (Fin (n + 1)) F ↦
      equalRankIntegrand W W' Φ s q.out := by
  refine Subgroup.continuous_apply_out_of_forall_mul_eq _ (equalRankIntegrand_coe_mul hW hW' Φ s) ?_
  simp only [funext (equalRankIntegrand_def W W' Φ s)]
  exact ((hWc.mul hWc').mul (hΦ.comp (continuous_pi fun _ ↦
    Units.continuous_val.matrix_elem _ _))).mul (continuous_absDet_cpow s)

/-- A bound for a product `w w' x ^ s` with `x > 0`, from bounds for the factors `w` and `w'`. -/
private theorem enorm_mul_mul_cpow_le {A A' B B' x : ℝ≥0} (hx : 0 < x) {N : ℕ} {w w' s : ℂ}
    {σ : ℝ} (hw : ‖w‖ ≤ A * B ^ N) (hw' : ‖w'‖ ≤ A' * B' ^ N) (hs : s.re = σ) :
    ‖w * w' * ((x : ℝ) : ℂ) ^ s‖ₑ ≤ ((A * A' * (B * B') ^ N * x ^ σ : ℝ≥0) : ℝ≥0∞) := by
  refine ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 ?_)
  rw [coe_nnNorm, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (NNReal.coe_pos.2 hx), hs]
  push_cast
  rw [mul_pow, mul_mul_mul_comm]
  gcongr

end Integrand

/-! ### Convergence -/

section Convergence

variable {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} [IsAdmissible ρ]
  [Module.Finite (MonoidAlgebra ℂ (GL (Fin (n + 1)) F)) ρ.asModule] {ψ : AddChar F Circle}
  {ρ' : Representation ℂ (GL (Fin (m + 1)) F) V'} [IsAdmissible ρ']
  [Module.Finite (MonoidAlgebra ℂ (GL (Fin (m + 1)) F)) ρ'.asModule]
  [MeasurableSpace (GL (Fin (m + 1)) F)] [BorelSpace (GL (Fin (m + 1)) F)]

/-- **Absolute convergence of the local Rankin–Selberg integrals for `m < n`.** Let `ρ` and `ρ'` be
finitely generated admissible representations of `GLₙ(F)` and `GLₘ(F)`, with fixed Whittaker
functionals `ℓ` and `ℓ'` for the unitary characters `ψ ≠ 1` and `ψ⁻¹`. There is a half-plane,
independent of the vectors `v`, `v'` and of `j`, on which the integral `Ψ_j(s, W, W')` converges
absolutely for the Whittaker functions `W` of `v` and `W'` of `v'`. -/
theorem exists_forall_integrable_unequalRankIntegrand (hψ : ψ ≠ 1)
    (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
    (ℓ' : ρ'.whittakerFunctionals (Circle.toUnits.compAddChar ψ⁻¹))
    (ν : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ν] :
    ∃ α : ℝ, ∀ {j : ℕ} (h : m + 1 + j < n + 1) [MeasurableSpace (Matrix (Fin j) (Fin (m + 1)) F)]
      [BorelSpace (Matrix (Fin j) (Fin (m + 1)) F)] (μ : Measure (Matrix (Fin j) (Fin (m + 1)) F))
      [IsFiniteMeasureOnCompacts μ] (v : V) (v' : V') {s : ℂ}, α < s.re →
        Integrable (fun p : UpperUnitriangularQuotient (Fin (m + 1)) F ×
          Matrix (Fin j) (Fin (m + 1)) F ↦ unequalRankIntegrand h (whittakerMap ℓ v).val
            (whittakerMap ℓ' v').val s p.1.out p.2) (ν.prod μ) := by
  obtain ⟨B, hℓ⟩ := exists_forall_exists_norm_whittakerMap_diagonal_le hψ ℓ
  obtain ⟨B', hℓ'⟩ := exists_forall_exists_norm_whittakerMap_diagonal_le (inv_ne_one.2 hψ) ℓ'
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  obtain ⟨α, hα⟩ :=
    UpperUnitriangularQuotient.exists_forall_lintegral_lt_top_of_lt hπ ν (B * B')
  refine ⟨α + (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) / 2, fun {j} h _ _ μ _ v v' s hs ↦ ?_⟩
  have hWv := isWhittakerFunction_whittakerMap ℓ v
  have hWv' := isWhittakerFunction_inv_whittakerMap ℓ' v'
  have : SecondCountableTopology (UpperUnitriangularQuotient (Fin (m + 1)) F) :=
    ContinuousConstSMul.secondCountableTopology
  have hmeas := (continuous_unequalRankIntegrand_out h hWv hWv'
    (isLocallyConstant_whittakerMap ℓ v).continuous
      (isLocallyConstant_whittakerMap ℓ' v').continuous s).aestronglyMeasurable (μ := ν.prod μ)
  obtain ⟨D, c, A, hD, hA⟩ := exists_forall_norm_whittakerMap_blockEmbedding_le h
    (mt AddChar.circle_toUnits_compAddChar_eq_one_iff.1 hψ) hℓ v
  obtain ⟨A', hA'⟩ := exists_forall_mem_norm_whittakerMap_diagonal_mul_le hℓ'
    (isCompact_integralGL_integer F (Fin (m + 1))) v'
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hmeas.eNorm]
  refine hα (s.re - (((n + 1 : ℕ) : ℝ) - (m + 1 : ℕ)) / 2) (by linarith) _
    ⟨c, A * A' * (μ D).toNNReal, fun a k hk hne ↦ ?_⟩
  simp only [unequalRankIntegrand_out_mk h hWv hWv'] at hne ⊢
  simp only [unequalRankIntegrand_def, map_mul absDet,
    absDet_eq_one_of_mem_integralGL hk, mul_one] at hne ⊢
  -- The integrand is supported in `D` and bounded there.
  have hW := hA (fun i ↦ π ^ a i) k hk
  have hW' := hA' (fun i ↦ π ^ a i) k hk
  simp only [normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ),
    toAdd_ofAdd] at hW hW'
  obtain ⟨x₀, hx₀⟩ : ∃ x, (whittakerMap ℓ v).val
      (blockEmbedding h.le (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k) x) ≠ 0 := by
    by_contra! h0
    exact hne (by simp only [h0, zero_mul, eNorm_zero, lintegral_zero])
  refine ⟨(hW x₀ hx₀).2.1, ?_⟩
  rw [mul_right_comm (A * A'), mul_right_comm (_ * _), ENNReal.coe_mul,
    ENNReal.coe_toNNReal hD.measure_lt_top.ne, ← setLIntegral_const]
  rw [← setLIntegral_eq_lintegral_of_ae_compl_eq_zero (s := D) (.of_forall fun x hxD ↦ by
    by_contra hx
    exact hxD (hW x (left_ne_zero_of_mul (left_ne_zero_of_mul (eNorm_ne_zero.1 hx)))).1)]
  refine setLIntegral_mono measurable_const fun x _ ↦
    enorm_mul_mul_cpow_le (absDet_pos _) ?_ hW' (by simp)
  by_cases hx : (whittakerMap ℓ v).val
      (blockEmbedding h.le (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k) x) = 0
  · rw [hx, norm_zero]
    positivity
  · exact (hW x hx).2.2

/-- **Holomorphy of the local Rankin–Selberg integrals for `m < n`** on a right half-plane that, for
fixed Whittaker functionals `ℓ` and `ℓ'`, does not depend on the vectors `v`, `v'` or on `j`. As for
`exists_forall_integrable_unequalRankIntegrand`, the representations are finitely generated and
admissible, and the functionals are for the unitary characters `ψ ≠ 1` and `ψ⁻¹`. -/
theorem exists_forall_differentiableOn_unequalRankIntegral (hψ : ψ ≠ 1)
    (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
    (ℓ' : ρ'.whittakerFunctionals (Circle.toUnits.compAddChar ψ⁻¹))
    (ν : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ν] :
    ∃ α : ℝ, ∀ {j : ℕ} (h : m + 1 + j < n + 1) [MeasurableSpace (Matrix (Fin j) (Fin (m + 1)) F)]
      [BorelSpace (Matrix (Fin j) (Fin (m + 1)) F)] (μ : Measure (Matrix (Fin j) (Fin (m + 1)) F))
      [IsFiniteMeasureOnCompacts μ] (v : V) (v' : V'),
        DifferentiableOn ℂ (unequalRankIntegral h ν μ (whittakerMap ℓ v).val
          (whittakerMap ℓ' v').val) {s | α < s.re} := by
  obtain ⟨α, hα⟩ := exists_forall_integrable_unequalRankIntegrand hψ ℓ ℓ' ν
  have : SigmaCompactSpace (UpperUnitriangularQuotient (Fin (m + 1)) F) :=
    isSigmaCompact_univ_iff.1 <| by
      rw [← Quotient.mk_surjective.range_eq, ← Set.image_univ]
      exact isSigmaCompact_univ.image continuous_quotient_mk'
  exact ⟨α, fun h _ _ μ _ v v' ↦ differentiableOn_unequalRankIntegral h fun σ hσ ↦
    hα h μ v v' (by simpa using hσ)⟩

variable {ρ' : Representation ℂ (GL (Fin (n + 1)) F) V'} [IsAdmissible ρ']
  [Module.Finite (MonoidAlgebra ℂ (GL (Fin (n + 1)) F)) ρ'.asModule]
  [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]

/-- **Absolute convergence of the local Rankin–Selberg integrals for `m = n`.** Let `ρ` and `ρ'` be
finitely generated admissible representations of `GLₙ(F)`, with fixed Whittaker functionals `ℓ` and
`ℓ'` for the unitary characters `ψ ≠ 1` and `ψ⁻¹`. There is a half-plane, independent of the vectors
`v`, `v'` and of `Φ`, on which `Ψ(s, W, W', Φ)` converges absolutely for the Whittaker functions `W`
of `v` and `W'` of `v'` and every continuous `Φ` with compact support, in particular every
Schwartz–Bruhat function. -/
theorem exists_forall_integrable_equalRankIntegrand (hψ : ψ ≠ 1)
    (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
    (ℓ' : ρ'.whittakerFunctionals (Circle.toUnits.compAddChar ψ⁻¹))
    (ν : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ν] :
    ∃ α : ℝ, ∀ (v : V) (v' : V') {Φ : (Fin (n + 1) → F) → ℂ}, Continuous Φ → HasCompactSupport Φ →
      ∀ {s : ℂ}, α < s.re → Integrable (fun q ↦ equalRankIntegrand (whittakerMap ℓ v).val
        (whittakerMap ℓ' v').val Φ s q.out) ν := by
  obtain ⟨B, hℓ⟩ := exists_forall_exists_norm_whittakerMap_diagonal_le hψ ℓ
  obtain ⟨B', hℓ'⟩ := exists_forall_exists_norm_whittakerMap_diagonal_le (inv_ne_one.2 hψ) ℓ'
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  obtain ⟨α, hα⟩ :=
    UpperUnitriangularQuotient.exists_forall_lintegral_lt_top_of_lt hπ ν (B * B')
  refine ⟨α, fun v v' Φ hΦ hΦc s hs ↦ ?_⟩
  have hWv := isWhittakerFunction_whittakerMap ℓ v
  have hWv' := isWhittakerFunction_inv_whittakerMap ℓ' v'
  have : SecondCountableTopology (UpperUnitriangularQuotient (Fin (n + 1)) F) :=
    ContinuousConstSMul.secondCountableTopology
  have hmeas := (continuous_equalRankIntegrand_out hWv hWv'
    (isLocallyConstant_whittakerMap ℓ v).continuous
      (isLocallyConstant_whittakerMap ℓ' v').continuous hΦ s).aestronglyMeasurable (μ := ν)
  have hK := isCompact_integralGL_integer F (Fin (n + 1))
  obtain ⟨A, hA⟩ := exists_forall_mem_norm_whittakerMap_diagonal_mul_le hℓ hK v
  obtain ⟨A', hA'⟩ := exists_forall_mem_norm_whittakerMap_diagonal_mul_le hℓ' hK v'
  obtain ⟨c, hc⟩ := exists_add_toAdd_normalizedValuation_le_of_whittakerMap_diagonal_mul_ne_zero ρ
    (mt AddChar.circle_toUnits_compAddChar_eq_one_iff.1 hψ) hK v
  obtain ⟨c', hc'⟩ := exists_forall_le_toAdd_normalizedValuation_of_row_mem (Fin.last n) hΦc
  obtain ⟨C, hC⟩ := hΦc.exists_bound_of_continuous hΦ
  lift C to ℝ≥0 using (norm_nonneg _).trans (hC 0)
  refine ⟨hmeas, hasFiniteIntegral_iff_eNorm.2 <| hα s.re hs _
    ⟨n * min c 0 + c', A * (A' * C), fun a k hk hne ↦ ?_⟩⟩
  simp only [equalRankIntegrand_out_mk hWv hWv'] at hne ⊢
  simp only [equalRankIntegrand_def, map_mul absDet,
    absDet_eq_one_of_mem_integralGL hk, mul_one] at hne ⊢
  have hne' := left_ne_zero_of_mul (eNorm_ne_zero.1 hne)
  have hlast := hc' _ k hk (subset_tsupport _ (right_ne_zero_of_mul hne'))
  have hstep := hc ℓ _ k hk (left_ne_zero_of_mul (left_ne_zero_of_mul hne'))
  have hW := hA (fun i ↦ π ^ a i) k hk
  have hW' := hA' (fun i ↦ π ^ a i) k hk
  simp only [normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ),
    toAdd_ofAdd] at hlast hstep hW hW'
  refine ⟨fun i ↦ (by gcongr : _ ≤ n * min c 0 + a (Fin.last n)).trans
    (Fin.mul_add_le_of_forall_add_succ_le (min_le_right c 0) (fun i ↦
      (add_le_add_left (min_le_left c 0) _).trans (hstep i)) (Fin.le_last i)), ?_⟩
  rw [mul_assoc (_ : ℂ) _ (Φ _)]
  refine enorm_mul_mul_cpow_le (absDet_pos _) hW ?_ rfl
  rw [norm_mul, NNReal.coe_mul, mul_right_comm]
  gcongr
  exact hC _

/-- **Holomorphy of the local Rankin–Selberg integrals for `m = n`** on a right half-plane that, for
fixed Whittaker functionals `ℓ` and `ℓ'`, does not depend on the vectors `v`, `v'` or on the
continuous function `Φ` with compact support. As for `exists_forall_integrable_equalRankIntegrand`,
the representations are finitely generated and admissible, and the functionals are for the unitary
characters `ψ ≠ 1` and `ψ⁻¹`. -/
theorem exists_forall_differentiableOn_equalRankIntegral (hψ : ψ ≠ 1)
    (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
    (ℓ' : ρ'.whittakerFunctionals (Circle.toUnits.compAddChar ψ⁻¹))
    (ν : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ν] :
    ∃ α : ℝ, ∀ (v : V) (v' : V') {Φ : (Fin (n + 1) → F) → ℂ}, Continuous Φ → HasCompactSupport Φ →
      DifferentiableOn ℂ (equalRankIntegral ν (whittakerMap ℓ v).val (whittakerMap ℓ' v').val Φ)
        {s | α < s.re} := by
  obtain ⟨α, hα⟩ := exists_forall_integrable_equalRankIntegrand hψ ℓ ℓ' ν
  exact ⟨α, fun v v' Φ hΦ hΦc ↦ differentiableOn_equalRankIntegral fun σ hσ ↦
    hα v v' hΦ hΦc (by simpa using hσ)⟩

end Convergence

end TauCeti.RankinSelberg
