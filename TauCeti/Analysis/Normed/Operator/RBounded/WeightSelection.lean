/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Normed.Operator.RBounded.SquareFunction
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Operations
import TauCeti.MeasureTheory.Function.Lp.WeightSelection
import TauCeti.MeasureTheory.Function.LpSeminorm.MixedNorm

/-!
# Weighted `L²` estimates and `R`-boundedness between `Lᵖ` spaces

Let `S` be a family of bounded operators from `Lᵖ(μ; H)` to `L^q(ν; K)`, where `H` and `K` are
normed spaces and the measures are arbitrary. This file characterizes the optimal constant
`squareFunctionBound μ ν p q S` in the simultaneous square function inequality for `S` by weighted
`L²` estimates in which the weight does not depend on the operator or on the function.

* Let `2 < p, q < ∞`, and let `p'` and `q'` be the conjugate exponents of `p / 2` and `q / 2`. Then
  `squareFunctionBound μ ν p q S ≤ C` if and only if for every weight `w` in `L^{q'}(ν)` there is a
  weight `v` in `L^{p'}(μ)` with `‖v‖_{p'} ≤ ‖w‖_{q'}` and `‖T x‖_{L²(w dν)} ≤ C ‖x‖_{L²(v dμ)}` for
  all `T ∈ S` and `x ∈ Lᵖ(μ; H)` (`squareFunctionBound_le_iff_forall_exists_weight`).
* Let `1 ≤ p, q < 2`, and define `p'` and `q'` by `1 + 1 / p' = 2 / p` and `1 + 1 / q' = 2 / q`.
  Then `squareFunctionBound μ ν p q S ≤ C` if and only if for every weight `v` in `L^{p'}(μ)` there
  is a weight `w` in `L^{q'}(ν)` with `‖w‖_{q'} ≤ ‖v‖_{p'}` and
  `‖T x‖_{L²(w⁻¹ dν)} ≤ C ‖x‖_{L²(v⁻¹ dμ)}` for all `T ∈ S` and all `x ∈ Lᵖ(μ; H)` for which the
  norm on the right is finite (`squareFunctionBound_le_iff_forall_exists_weight_inv`). The square
  function bound even gives a weight `w` for which this holds for all `x ∈ Lᵖ(μ; H)`
  (`forall_exists_weight_inv_of_squareFunctionBound_le`).

In both cases the square function bound is the infimum of the constants `C` in the weighted
condition (`squareFunctionBound_eq_iInf_weight`, `squareFunctionBound_eq_iInf_weight_inv`).

Let `H` and `K` be inner product spaces, and let the coefficient law of the random sums be a
centered probability measure with second absolute moment one. If the moments of order `q` of random
sums in `K` control their second moments, and the second moments of random sums in `H` control their
moments of order `p`, then a family that is bounded for random sums satisfies the weighted
estimates, with an explicit constant (`forall_exists_weight_of_familyBound_le`,
`forall_exists_weight_inv_of_familyBound_le`). If the reverse two moment comparisons hold, then the
weighted estimates bound the family for random sums (`familyBound_le_of_forall_exists_weight`,
`familyBound_le_of_forall_exists_weight_inv`). For real signs and complex phases all four moment
comparisons hold with finite constants, so the weighted estimates characterize the families with a
finite random family bound.

The weights take values in `[0, ∞]`. The weight conditions follow from
`TauCeti.forall_eLpNorm_sum_le_iff_forall_exists_weight` and
`TauCeti.forall_eLpNorm_sum_le_iff_forall_exists_weight_inv`, applied to all pairs `(x, T x)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.2.b, pp. 187–191.
* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. 106 (1984),
  533–547.
-/

public section

open MeasureTheory ENNReal
open scoped NNReal

namespace TauCeti.RBounded

variable {𝕜 A B H K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup H] [NormedAddCommGroup K] {μ : Measure A} {ν : Measure B}
  {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {C : ℝ≥0}

section NormedSpace

variable [NormedSpace 𝕜 H] [NormedSpace 𝕜 K] {S : Set (Lp H p μ →L[𝕜] Lp K q ν)}

/-- The square function test in terms of extended norms and real powers, for all pairs of an
operator in the family and an input function. -/
private theorem squareFunctionBound_le_iff_forall_fin : squareFunctionBound μ ν p q S ≤ C ↔
    ∀ (k : ℕ) (σ : Fin k → S × Lp H p μ),
      eLpNorm (fun y ↦ (∑ j, ‖(σ j).fst.val (σ j).snd y‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) q ν ≤
        C * eLpNorm (fun x ↦ (∑ j, ‖(σ j).snd x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) p μ := by
  simp only [← squareFunctionNorm_eq_eLpNorm_sum_enorm_rpow]
  rw [squareFunctionBound_le_iff]
  exact ⟨fun H k σ ↦ H k _ (fun j ↦ (σ j).fst.property) _,
    fun H k T hT x ↦ H k fun j ↦ (⟨T j, hT j⟩, x j)⟩

/-- The pairs `(x, T x)` are closed under positive multiples. -/
private theorem exists_enorm_eq_mul (z : S × Lp H p μ) (c : ℝ≥0) (_ : 0 < c) :
    ∃ z' : S × Lp H p μ, (∀ᵐ x ∂μ, ‖z'.snd x‖ₑ = c * ‖z.snd x‖ₑ) ∧
      ∀ᵐ y ∂ν, ‖z'.fst.val z'.snd y‖ₑ = c * ‖z.fst.val z.snd y‖ₑ := by
  have hc : ‖((c : ℝ) : 𝕜)‖ₑ = c := by simp [eNorm]
  refine ⟨(z.fst, ((c : ℝ) : 𝕜) • z.snd), ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul ((c : ℝ) : 𝕜) z.snd] with x hx
    rw [hx, Pi.smul_apply, eNorm_smul, hc]
  · rw [map_smul]
    filter_upwards [Lp.coeFn_smul ((c : ℝ) : 𝕜) (z.fst.val z.snd)] with y hy
    rw [hy, Pi.smul_apply, eNorm_smul, hc]

/-- **Square function bounds as weighted `L²` estimates, exponents above two.** Let `2 < p, q < ∞`,
and let `p'` and `q'` be conjugate to `p / 2` and `q / 2`. A constant `C` bounds the square function
bound of a family `S` of operators from `Lᵖ(μ; H)` to `L^q(ν; K)` if and only if for every `w` in
`L^{q'}(ν)` there is a `v` with `‖v‖_{p'} ≤ ‖w‖_{q'}` such that every `T ∈ S` satisfies
`‖T x‖_{L²(w dν)} ≤ C ‖x‖_{L²(v dμ)}` for all `x ∈ Lᵖ(μ; H)`. -/
theorem squareFunctionBound_le_iff_forall_exists_weight [(p / 2).HolderConjugate p']
    [(q / 2).HolderConjugate q'] (hp : 2 < p) (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) :
    squareFunctionBound μ ν p q S ≤ C ↔
      ∀ w : B → ℝ≥0∞, eLpNorm w q' ν ≠ ∞ → ∃ v : A → ℝ≥0∞, eLpNorm v p' μ ≤ eLpNorm w q' ν ∧
        ∀ T ∈ S, ∀ x : Lp H p μ,
          eLpNorm (T x) 2 (ν.withDensity w) ≤ C * eLpNorm x 2 (μ.withDensity v) := by
  have : (p / .ofReal 2).HolderConjugate p' := by rwa [ENNReal.ofReal_ofNat]
  have : (q / .ofReal 2).HolderConjugate q' := by rwa [ENNReal.ofReal_ofNat]
  have h := forall_eLpNorm_sum_le_iff_forall_exists_weight (p' := p') (q' := q') (C := C)
    (f := fun (z : S × Lp H p μ) ↦ z.snd) (g := fun z ↦ z.fst.val z.snd) two_pos
    (by rwa [ENNReal.ofReal_ofNat]) hp_top hq_top (fun _ ↦ Lp.memLp _) (fun _ ↦ Lp.memLp _)
    exists_enorm_eq_mul
  simpa only [Prod.forall, Subtype.forall, ENNReal.ofReal_ofNat]
    using squareFunctionBound_le_iff_forall_fin.trans h

/-- **Weighted `L²` estimates from a square function bound, exponents below two.** Let `1 ≤ p, q`
with `q < 2`, and let `1 + 1 / p' = 2 / p` and `1 + 1 / q' = 2 / q`, so that `p ≤ 2`. If `C` bounds
the square function bound of a family `S` of operators from `Lᵖ(μ; H)` to `L^q(ν; K)`, then for
every `v` in `L^{p'}(μ)` there is a `w` with `‖w‖_{q'} ≤ ‖v‖_{p'}` such that every `T ∈ S` satisfies
`‖T x‖_{L²(w⁻¹ dν)} ≤ C ‖x‖_{L²(v⁻¹ dμ)}` for all `x ∈ Lᵖ(μ; H)`. This includes the `x` for which
the norm on the right is infinite, where the estimate is trivial for `C > 0`. -/
theorem forall_exists_weight_inv_of_squareFunctionBound_le [HolderTriple 1 p' (p / 2)]
    [HolderTriple 1 q' (q / 2)] (hq : q ≠ 2) (hC : squareFunctionBound μ ν p q S ≤ C)
    {v : A → ℝ≥0∞} (hv : eLpNorm v p' μ ≠ ∞) :
    ∃ w : B → ℝ≥0∞, eLpNorm w q' ν ≤ eLpNorm v p' μ ∧ ∀ T ∈ S, ∀ x : Lp H p μ,
      eLpNorm (T x) 2 (ν.withDensity w⁻¹) ≤ C * eLpNorm x 2 (μ.withDensity v⁻¹) := by
  have : HolderTriple 1 p' (p / .ofReal 2) := by rwa [ENNReal.ofReal_ofNat]
  have : HolderTriple 1 q' (q / .ofReal 2) := by rwa [ENNReal.ofReal_ofNat]
  have h := exists_weight_forall_eLpNorm_withDensity_inv_le (p' := p') (q' := q') (C := C)
    (f := fun (z : S × Lp H p μ) ↦ z.snd) (g := fun z ↦ z.fst.val z.snd) two_pos
    (by rwa [ENNReal.ofReal_ofNat]) (fun _ ↦ Lp.aestronglyMeasurable _)
    (fun _ ↦ Lp.aestronglyMeasurable _) (eLpNorm_rpow_sum_mul_rpow_le_of_forall_fin two_pos
      exists_enorm_eq_mul (squareFunctionBound_le_iff_forall_fin.1 hC)) hv
  simpa only [Prod.forall, Subtype.forall, ENNReal.ofReal_ofNat] using h

/-- **Square function bounds as weighted `L²` estimates, exponents below two.** Let `1 ≤ p, q` with
`q < 2`, and let `1 + 1 / p' = 2 / p` and `1 + 1 / q' = 2 / q`, so that `p ≤ 2`. A constant `C`
bounds the square function bound of a family `S` of operators from `Lᵖ(μ; H)` to `L^q(ν; K)` if and
only if for every `v` in `L^{p'}(μ)` there is a `w` with `‖w‖_{q'} ≤ ‖v‖_{p'}` such that every
`T ∈ S` satisfies `‖T x‖_{L²(w⁻¹ dν)} ≤ C ‖x‖_{L²(v⁻¹ dμ)}` for all `x ∈ Lᵖ(μ; H)` for which the
norm on the right is finite. By `forall_exists_weight_inv_of_squareFunctionBound_le` the weight `w`
can be chosen such that this holds for all `x ∈ Lᵖ(μ; H)`. -/
theorem squareFunctionBound_le_iff_forall_exists_weight_inv [HolderTriple 1 p' (p / 2)]
    [HolderTriple 1 q' (q / 2)] (hq : q ≠ 2) :
    squareFunctionBound μ ν p q S ≤ C ↔
      ∀ v : A → ℝ≥0∞, eLpNorm v p' μ ≠ ∞ → ∃ w : B → ℝ≥0∞, eLpNorm w q' ν ≤ eLpNorm v p' μ ∧
        ∀ T ∈ S, ∀ x : Lp H p μ, eLpNorm x 2 (μ.withDensity v⁻¹) ≠ ∞ →
          eLpNorm (T x) 2 (ν.withDensity w⁻¹) ≤ C * eLpNorm x 2 (μ.withDensity v⁻¹) := by
  have : HolderTriple 1 p' (p / .ofReal 2) := by rwa [ENNReal.ofReal_ofNat]
  have : HolderTriple 1 q' (q / .ofReal 2) := by rwa [ENNReal.ofReal_ofNat]
  have h := forall_eLpNorm_sum_le_iff_forall_exists_weight_inv (p' := p') (q' := q') (C := C)
    (f := fun (z : S × Lp H p μ) ↦ z.snd) (g := fun z ↦ z.fst.val z.snd) two_pos
    (by rwa [ENNReal.ofReal_ofNat]) (fun _ ↦ Lp.memLp _) (fun _ ↦ Lp.aestronglyMeasurable _)
    exists_enorm_eq_mul
  simpa only [Prod.forall, Subtype.forall, ENNReal.ofReal_ofNat]
    using squareFunctionBound_le_iff_forall_fin.trans h

/-- For `2 < p, q < ∞`, the square function bound is the infimum of the constants in the weighted
`L²` estimates of `squareFunctionBound_le_iff_forall_exists_weight`. -/
theorem squareFunctionBound_eq_iInf_weight [(p / 2).HolderConjugate p']
    [(q / 2).HolderConjugate q'] (hp : 2 < p) (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) :
    squareFunctionBound μ ν p q S = ⨅ (L : ℝ≥0) (_ : ∀ w : B → ℝ≥0∞, eLpNorm w q' ν ≠ ∞ →
      ∃ v : A → ℝ≥0∞, eLpNorm v p' μ ≤ eLpNorm w q' ν ∧ ∀ T ∈ S, ∀ x : Lp H p μ,
        eLpNorm (T x) 2 (ν.withDensity w) ≤ L * eLpNorm x 2 (μ.withDensity v)), (L : ℝ≥0∞) := by
  simp only [← squareFunctionBound_le_iff_forall_exists_weight hp hp_top hq_top]
  exact (ENNReal.iInf_coe_of_le _).symm

/-- For `1 ≤ p ≤ 2` and `1 ≤ q < 2`, the square function bound is the infimum of the constants in
the weighted `L²` estimates of `squareFunctionBound_le_iff_forall_exists_weight_inv`. -/
theorem squareFunctionBound_eq_iInf_weight_inv [HolderTriple 1 p' (p / 2)]
    [HolderTriple 1 q' (q / 2)] (hq : q ≠ 2) :
    squareFunctionBound μ ν p q S = ⨅ (L : ℝ≥0) (_ : ∀ v : A → ℝ≥0∞, eLpNorm v p' μ ≠ ∞ →
      ∃ w : B → ℝ≥0∞, eLpNorm w q' ν ≤ eLpNorm v p' μ ∧ ∀ T ∈ S, ∀ x : Lp H p μ,
        eLpNorm x 2 (μ.withDensity v⁻¹) ≠ ∞ →
          eLpNorm (T x) 2 (ν.withDensity w⁻¹) ≤ L * eLpNorm x 2 (μ.withDensity v⁻¹)),
      (L : ℝ≥0∞) := by
  simp only [← squareFunctionBound_le_iff_forall_exists_weight_inv hq]
  exact (ENNReal.iInf_coe_of_le _).symm

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace 𝕜 H] [InnerProductSpace 𝕜 K] {S : Set (Lp H p μ →L[𝕜] Lp K q ν)}
  {ρ : Measure 𝕜} [IsProbabilityMeasure ρ] {a b : ℝ≥0}

/-- **Weighted `L²` estimates from a family bound, exponents above two.** Let `2 < p, q < ∞`, let
`p'` and `q'` be conjugate to `p / 2` and `q / 2`, and let `ρ` be a centered coefficient law with
second absolute moment one. If `a` is a moment multiplier from `q` to two on the output and `b` one
from two to `p` on the input, then a family `S` with `a * familyBound ρ q p S * b ≤ C` satisfies the
weighted estimates with constant `C`: for every `w` in `L^{q'}(ν)` there is a `v` with
`‖v‖_{p'} ≤ ‖w‖_{q'}` and `‖T x‖_{L²(w dν)} ≤ C ‖x‖_{L²(v dμ)}` for all `T ∈ S` and `x`. -/
theorem forall_exists_weight_of_familyBound_le [(p / 2).HolderConjugate p']
    [(q / 2).HolderConjugate q'] (hp : 2 < p) (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (h0 : ∫ z, z ∂ρ = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ρ = 1) (ha : MomentBound ρ K 2 q a)
    (hb : MomentBound ρ H p 2 b) (hC : a * familyBound ρ q p S * b ≤ C) {w : B → ℝ≥0∞}
    (hw : eLpNorm w q' ν ≠ ∞) :
    ∃ v : A → ℝ≥0∞, eLpNorm v p' μ ≤ eLpNorm w q' ν ∧ ∀ T ∈ S, ∀ x : Lp H p μ,
      eLpNorm (T x) 2 (ν.withDensity w) ≤ C * eLpNorm x 2 (μ.withDensity v) :=
  (squareFunctionBound_le_iff_forall_exists_weight hp hp_top hq_top).1
    ((squareFunctionBound_le_mul_familyBound_mul h0 h2 hp_top hq_top ha hb).trans hC) w hw

/-- **Family bounds from weighted `L²` estimates, exponents above two.** Let `2 < p, q < ∞`, let
`p'` and `q'` be conjugate to `p / 2` and `q / 2`, and let `ρ` be a centered coefficient law with
second absolute moment one. Let `a` be a moment multiplier from two to `q` on the output and `b` one
from `p` to two on the input. If for every `w` in `L^{q'}(ν)` there is a `v` with
`‖v‖_{p'} ≤ ‖w‖_{q'}` and `‖T x‖_{L²(w dν)} ≤ C ‖x‖_{L²(v dμ)}` for all `T ∈ S` and `x`, then
`familyBound ρ q p S ≤ a * C * b`. -/
theorem familyBound_le_of_forall_exists_weight [(p / 2).HolderConjugate p']
    [(q / 2).HolderConjugate q'] (hp : 2 < p) (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (h0 : ∫ z, z ∂ρ = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ρ = 1) (ha : MomentBound ρ K q 2 a)
    (hb : MomentBound ρ H 2 p b)
    (hS : ∀ w : B → ℝ≥0∞, eLpNorm w q' ν ≠ ∞ → ∃ v : A → ℝ≥0∞, eLpNorm v p' μ ≤ eLpNorm w q' ν ∧
      ∀ T ∈ S, ∀ x : Lp H p μ,
        eLpNorm (T x) 2 (ν.withDensity w) ≤ C * eLpNorm x 2 (μ.withDensity v)) :
    familyBound ρ q p S ≤ a * C * b := by
  refine (familyBound_le_mul_squareFunctionBound_mul h0 h2 hp_top hq_top ha hb).trans ?_
  gcongr
  exact (squareFunctionBound_le_iff_forall_exists_weight hp hp_top hq_top).2 hS

/-- **Weighted `L²` estimates from a family bound, exponents below two.** Let `1 ≤ p ≤ 2` and
`1 ≤ q < 2`, let `1 + 1 / p' = 2 / p` and `1 + 1 / q' = 2 / q`, and let `ρ` be a centered
coefficient law with second absolute moment one. If `a` is a moment multiplier from `q` to two on
the output and `b` one from two to `p` on the input, then a family `S` with
`a * familyBound ρ q p S * b ≤ C` satisfies the weighted estimates with constant `C`: for every `v`
in `L^{p'}(μ)` there is a `w` with `‖w‖_{q'} ≤ ‖v‖_{p'}` and
`‖T x‖_{L²(w⁻¹ dν)} ≤ C ‖x‖_{L²(v⁻¹ dμ)}` for all `T ∈ S` and `x`. -/
theorem forall_exists_weight_inv_of_familyBound_le [HolderTriple 1 p' (p / 2)]
    [HolderTriple 1 q' (q / 2)] (hq : q ≠ 2) (h0 : ∫ z, z ∂ρ = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ρ = 1)
    (ha : MomentBound ρ K 2 q a) (hb : MomentBound ρ H p 2 b)
    (hC : a * familyBound ρ q p S * b ≤ C) {v : A → ℝ≥0∞} (hv : eLpNorm v p' μ ≠ ∞) :
    ∃ w : B → ℝ≥0∞, eLpNorm w q' ν ≤ eLpNorm v p' μ ∧ ∀ T ∈ S, ∀ x : Lp H p μ,
      eLpNorm (T x) 2 (ν.withDensity w⁻¹) ≤ C * eLpNorm x 2 (μ.withDensity v⁻¹) :=
  forall_exists_weight_inv_of_squareFunctionBound_le hq
    ((squareFunctionBound_le_mul_familyBound_mul h0 h2
      (HolderTriple.ne_top_of_div (s := 2) p' one_ne_top ofNat_ne_top)
      (HolderTriple.ne_top_of_div (s := 2) q' one_ne_top ofNat_ne_top) ha hb).trans hC) hv

/-- **Family bounds from weighted `L²` estimates, exponents below two.** Let `1 ≤ p ≤ 2` and
`1 ≤ q < 2`, let `1 + 1 / p' = 2 / p` and `1 + 1 / q' = 2 / q`, and let `ρ` be a centered
coefficient law with second absolute moment one. Let `a` be a moment multiplier from two to `q` on
the output and `b` one from `p` to two on the input. If for every `v` in `L^{p'}(μ)` there is a `w`
with `‖w‖_{q'} ≤ ‖v‖_{p'}` and `‖T x‖_{L²(w⁻¹ dν)} ≤ C ‖x‖_{L²(v⁻¹ dμ)}` for all `T ∈ S` and all `x`
for which the norm on the right is finite, then `familyBound ρ q p S ≤ a * C * b`. -/
theorem familyBound_le_of_forall_exists_weight_inv [HolderTriple 1 p' (p / 2)]
    [HolderTriple 1 q' (q / 2)] (hq : q ≠ 2) (h0 : ∫ z, z ∂ρ = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ρ = 1)
    (ha : MomentBound ρ K q 2 a) (hb : MomentBound ρ H 2 p b)
    (hS : ∀ v : A → ℝ≥0∞, eLpNorm v p' μ ≠ ∞ → ∃ w : B → ℝ≥0∞, eLpNorm w q' ν ≤ eLpNorm v p' μ ∧
      ∀ T ∈ S, ∀ x : Lp H p μ, eLpNorm x 2 (μ.withDensity v⁻¹) ≠ ∞ →
        eLpNorm (T x) 2 (ν.withDensity w⁻¹) ≤ C * eLpNorm x 2 (μ.withDensity v⁻¹)) :
    familyBound ρ q p S ≤ a * C * b := by
  refine (familyBound_le_mul_squareFunctionBound_mul h0 h2
    (HolderTriple.ne_top_of_div (s := 2) p' one_ne_top ofNat_ne_top)
    (HolderTriple.ne_top_of_div (s := 2) q' one_ne_top ofNat_ne_top) ha hb).trans ?_
  gcongr
  exact (squareFunctionBound_le_iff_forall_exists_weight_inv hq).2 hS

end InnerProductSpace

end TauCeti.RBounded
