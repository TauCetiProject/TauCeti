/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Stinespring.Basic
public import TauCeti.Analysis.CStarAlgebra.Stinespring.Uniqueness
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Integral
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.MeasureTheory.Measure.DisjointUnion

/-!
# Naimark's dilation theorem

Every positive operator-valued measure `E : PosOpValMeasure X H` on an arbitrary measurable outcome
space `(X, Σ)` acting on a complex Hilbert space `H` is the compression `E(B) = V† Q(B) V` of a
projection-valued measure `Q : ProjValMeasure X K` along an isometry `V : H →ₗᵢ[ℂ] K`. Moreover,
there is a minimal dilation satisfying `closure (span {Q(B) (V ξ)}) = ⊤`, and any two minimal
dilations are intertwined by a unique unitary operator preserving both `V` and `Q`.

The construction applies Stinespring's dilation theorem (`CompletelyPositiveMap.stinespring`) to
the unital completely positive integration map
`E.integral : BoundedBorelFunction X →CP (H →L[ℂ] H)`.
Evaluating the Stinespring `⋆`-representation `π` on measurable indicators gives orthogonal
projections `Q(B) = π(1_B)` satisfying `Q(X) = 1` and `Q(B₁ ∩ B₂) = Q(B₁) Q(B₂)`. Strong countable
additivity follows on the spanning vectors `π(g) V ξ` from countable additivity of `E.diag ξ`,
then extends to all of `E.NaimarkSpace` by density and the uniform contraction bound `‖Q(B)‖ ≤ 1`.
Unitary uniqueness is likewise lifted from
`CompletelyPositiveMap.existsUnique_stinespringEquiv_unital`.

## Main declarations

* `TauCeti.PosOpValMeasure.NaimarkSpace`: the canonical minimal dilation Hilbert space.
* `TauCeti.PosOpValMeasure.naimarkIsometry`: the canonical dilation isometry `H →ₗᵢ[ℂ] K`.
* `TauCeti.PosOpValMeasure.naimarkPVM`: the canonical dilation projection-valued measure.
* `TauCeti.PosOpValMeasure.naimark_effect_eq` and `naimarkPVM_compress`: `E(B) = V† Q(B) V`.
* `TauCeti.PosOpValMeasure.naimark_minimal`: density of `span {Q(B) (V ξ)}`.
* `TauCeti.PosOpValMeasure.subsingleton_naimarkSpace`: zero dilation for `H = 0`.
* `TauCeti.PosOpValMeasure.isometry_of_naimark_dilation`: any compressing map is an isometry.
* `TauCeti.PosOpValMeasure.naimarkEquiv`, `existsUnique_naimarkEquiv`,
  `existsUnique_unitary_of_minimal`: unitary uniqueness of minimal Naimark dilations.
* `TauCeti.PosOpValMeasure.naimark_dilation`: existential form of Naimark's dilation theorem.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2002),
  Theorem 4.6.
* M. A. Naimark, *On a representation of additive operator set functions*, C. R. (Dokl.) Acad.
  Sci. URSS 41 (1943), 359–361.
-/

public section

noncomputable section

universe u v w w'

open MeasureTheory Filter Topology Function
open scoped InnerProductSpace ENNReal

namespace TauCeti
namespace PosOpValMeasure

variable {X : Type u} [MeasurableSpace X]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Canonical minimal dilation via Stinespring -/

/-- The canonical minimal Naimark dilation Hilbert space of a POVM `E`. -/
abbrev NaimarkSpace (E : PosOpValMeasure X H) : Type (max u v) :=
  E.integral.Stinespring

/-- The canonical isometry `V : H →ₗᵢ[ℂ] E.NaimarkSpace`. -/
def naimarkIsometry (E : PosOpValMeasure X H) : H →ₗᵢ[ℂ] E.NaimarkSpace where
  toLinearMap := E.integral.stinespringOp.toLinearMap
  norm_map' := (E.integral.isometry_stinespringOp_iff.mpr E.integral_one).norm_map_of_map_zero
    (map_zero _)

/-- The underlying continuous linear map of `naimarkIsometry` is `E.integral.stinespringOp`. -/
theorem naimarkIsometry_toContinuousLinearMap (E : PosOpValMeasure X H) :
    E.naimarkIsometry.toContinuousLinearMap = E.integral.stinespringOp :=
  ContinuousLinearMap.ext fun _ => by simp [naimarkIsometry]

/-- Applying `naimarkIsometry` agrees with `E.integral.stinespringOp`. -/
theorem naimarkIsometry_apply (E : PosOpValMeasure X H) (ξ : H) :
    E.naimarkIsometry ξ = E.integral.stinespringOp ξ := by
  simp [naimarkIsometry]

/-- The Stinespring representation applied to the indicator of a measurable set. -/
private def naimarkProj (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.NaimarkSpace →L[ℂ] E.NaimarkSpace :=
  E.integral.stinespringStarAlgHom (BoundedBorelFunction.indicator B hB 1)

private theorem naimarkProj_congr (E : PosOpValMeasure X H) {B₁ B₂ : Set X}
    (h : B₁ = B₂) (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂) :
    E.naimarkProj B₁ h₁ = E.naimarkProj B₂ h₂ := by
  subst h; rfl

private theorem isStarProjection_naimarkProj (E : PosOpValMeasure X H)
    (B : Set X) (hB : MeasurableSet B) : IsStarProjection (E.naimarkProj B hB) :=
  (isStarProjection_iff' (p := E.naimarkProj B hB)).mpr
    ⟨by
      rw [naimarkProj, ← map_mul, BoundedBorelFunction.indicator_mul_indicator, one_mul]
      exact E.naimarkProj_congr (Set.inter_self B) (hB.inter hB) hB,
     by
      have hstar : star (BoundedBorelFunction.indicator B hB 1) =
          BoundedBorelFunction.indicator B hB 1 := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [naimarkProj, ← map_star, hstar]⟩

private theorem norm_naimarkProj_le_one (E : PosOpValMeasure X H)
    (B : Set X) (hB : MeasurableSet B) : ‖E.naimarkProj B hB‖ ≤ 1 :=
  (E.isStarProjection_naimarkProj B hB).norm_le

private theorem inner_naimarkProj_self (E : PosOpValMeasure X H)
    (B : Set X) (hB : MeasurableSet B) (x : E.NaimarkSpace) :
    ⟪x, E.naimarkProj B hB x⟫_ℂ = (‖E.naimarkProj B hB x‖ ^ 2 : ℝ) := by
  have hp := E.isStarProjection_naimarkProj B hB
  have h1 : ⟪x, E.naimarkProj B hB x⟫_ℂ = ⟪E.naimarkProj B hB x, E.naimarkProj B hB x⟫_ℂ := by
    calc ⟪x, E.naimarkProj B hB x⟫_ℂ
        = ⟪x, E.naimarkProj B hB (E.naimarkProj B hB x)⟫_ℂ := by
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
              hp.isIdempotentElem.eq]
      _ = ⟪E.naimarkProj B hB x, E.naimarkProj B hB x⟫_ℂ :=
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp.isSelfAdjoint _ _).symm
  rw [h1, inner_self_eq_norm_sq_to_K]
  exact_mod_cast rfl

private theorem norm_sq_naimarkProj_apply (E : PosOpValMeasure X H)
    (B : Set X) (hB : MeasurableSet B) (x : E.NaimarkSpace) :
    ‖E.naimarkProj B hB x‖ ^ 2 = RCLike.re ⟪x, E.naimarkProj B hB x⟫_ℂ := by
  rw [E.inner_naimarkProj_self B hB x]
  norm_cast

private theorem naimarkProj_union (E : PosOpValMeasure X H) {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    E.naimarkProj (B₁ ∪ B₂) (hB₁.union hB₂) = E.naimarkProj B₁ hB₁ + E.naimarkProj B₂ hB₂ := by
  rw [naimarkProj, naimarkProj, naimarkProj, ← map_add]
  congr 1
  ext x
  by_cases h₁ : x ∈ B₁
  · have h₂ : x ∉ B₂ := Set.disjoint_left.mp hd h₁
    simp [h₁, h₂]
  · by_cases h₂ : x ∈ B₂ <;> simp [h₁, h₂]

private theorem naimarkProj_diff_biUnion_eq_sub (E : PosOpValMeasure X H) {f : ℕ → Set X}
    (hf : ∀ k, MeasurableSet (f k)) (hd : Pairwise (Disjoint on f)) (n : ℕ) :
    E.naimarkProj ((⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k)
        ((MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ => hf k)) =
      E.naimarkProj (⋃ k, f k) (MeasurableSet.iUnion hf) -
        ∑ k ∈ Finset.range n, E.naimarkProj (f k) (hf k) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Finset.notMem_empty,
      Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty]
  | succ n ih =>
    have hsplit : (⋃ k, f k) \ (⋃ k ∈ Finset.range n, f k) =
        f n ∪ ((⋃ k, f k) \ ⋃ k ∈ Finset.range (n + 1), f k) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨hxU, hxn⟩
        by_cases h : x ∈ f n
        · exact Or.inl h
        · refine Or.inr ⟨hxU, fun ⟨k, hk, hxk⟩ => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hxn ⟨k, hlt, hxk⟩
          · exact h hxk
      · rintro (h | ⟨hxU, hxn⟩)
        · exact ⟨⟨n, h⟩, fun ⟨k, hk, hxk⟩ =>
            Set.disjoint_left.mp (hd (Nat.ne_of_lt hk)) hxk h⟩
        · exact ⟨hxU, fun ⟨k, hk, hxk⟩ => hxn ⟨k, Nat.lt_succ_of_lt hk, hxk⟩⟩
    have hdisj : Disjoint (f n) ((⋃ k, f k) \ ⋃ k ∈ Finset.range (n + 1), f k) :=
      Set.disjoint_left.mpr fun _ hxn hxd =>
        hxd.2 (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self n)) hxn)
    have hunion := E.naimarkProj_union (hf n)
      ((MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ => hf k)) hdisj
    rw [← E.naimarkProj_congr hsplit
      ((MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ => hf k))
      ((hf n).union ((MeasurableSet.iUnion hf).diff
        (Finset.measurableSet_biUnion _ fun k _ => hf k))), ih] at hunion
    rw [Finset.sum_range_succ]
    linear_combination (norm := module) -hunion

/-- On a Stinespring generator `π(g) V ξ`, the squared norm of `Q(D) (π(g) V ξ)` is bounded by
`‖g‖² · (E.diag ξ)(D)`. -/
private theorem norm_sq_naimarkProj_toStinespring_le (E : PosOpValMeasure X H)
    (D : Set X) (hD : MeasurableSet D) (g : BoundedBorelFunction X) (ξ : H) :
    ‖E.naimarkProj D hD (E.integral.toStinespring g ξ)‖ ^ 2 ≤
      ‖g‖ ^ 2 * ((E.diag ξ) D).toReal := by
  have h1 : E.naimarkProj D hD (E.integral.toStinespring g ξ) =
      E.integral.toStinespring (BoundedBorelFunction.indicator D hD g) ξ := by
    rw [naimarkProj, CompletelyPositiveMap.coe_stinespringStarAlgHom,
      CompletelyPositiveMap.stinespringHom_toStinespring, BoundedBorelFunction.indicator_one_mul]
  have h2 : ((‖E.integral.toStinespring (BoundedBorelFunction.indicator D hD g) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ x, (star (BoundedBorelFunction.indicator D hD g) *
        BoundedBorelFunction.indicator D hD g) x ∂(E.diag ξ) := by
    have hinner := E.integral.inner_toStinespring
      (BoundedBorelFunction.indicator D hD g) (BoundedBorelFunction.indicator D hD g) ξ ξ
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner
    rw [← E.integral_diag_eq_inner_integral] at hinner
    exact_mod_cast hinner
  have hfun : (fun x => (star (BoundedBorelFunction.indicator D hD g) *
      BoundedBorelFunction.indicator D hD g) x) =
      fun x => ((D.indicator (fun y => ‖g y‖ ^ 2) x : ℝ) : ℂ) := by
    ext x
    by_cases hx : x ∈ D
    · simp [hx, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    · simp [hx]
  have hre : ‖E.integral.toStinespring (BoundedBorelFunction.indicator D hD g) ξ‖ ^ 2 =
      ∫ x, D.indicator (fun y => ‖g y‖ ^ 2) x ∂(E.diag ξ) := by
    have h2' := congrArg Complex.re h2
    rw [hfun, integral_complex_ofReal] at h2'
    simpa only [Complex.ofReal_re] using h2'
  rw [h1, hre, MeasureTheory.integral_indicator hD]
  calc ∫ x in D, ‖g x‖ ^ 2 ∂(E.diag ξ)
      ≤ ∫ _ in D, ‖g‖ ^ 2 ∂(E.diag ξ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (integrableOn_const (hs := measure_ne_top _ _))
          (Eventually.of_forall fun x =>
            pow_le_pow_left₀ (norm_nonneg _) (BoundedBorelFunction.norm_coe_le_norm g x) 2)
    _ = ‖g‖ ^ 2 * ((E.diag ξ) D).toReal := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]

/-- Tail projections converge strongly to `0` on every Stinespring generator `π(g) V ξ`. -/
private theorem tendsto_norm_naimarkProj_tail_toStinespring (E : PosOpValMeasure X H)
    {f : ℕ → Set X} (hf : ∀ k, MeasurableSet (f k)) (hd : Pairwise (Disjoint on f))
    (g : BoundedBorelFunction X) (ξ : H) :
    Tendsto (fun n => ‖E.naimarkProj ((⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k)
        ((MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ => hf k))
        (E.integral.toStinespring g ξ)‖) atTop (𝓝 0) := by
  let D : ℕ → Set X := fun n => (⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k
  have hD : ∀ n, MeasurableSet (D n) := fun n =>
    (MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ => hf k)
  have hDmeas (n : ℕ) : (E.diag ξ) (D n) =
      (E.diag ξ) (⋃ k, f k) - ∑ k ∈ Finset.range n, (E.diag ξ) (f k) := by
    have hdisj : Set.Pairwise (Finset.range n : Set ℕ) (Disjoint on f) :=
      fun _ _ _ _ hij => hd hij
    have hsub : (⋃ k ∈ Finset.range n, f k) ⊆ ⋃ k, f k :=
      Set.iUnion₂_subset fun k _ => Set.subset_iUnion f k
    rw [measure_sdiff hsub (Finset.measurableSet_biUnion _ fun k _ => hf k).nullMeasurableSet
      (measure_ne_top _ _), measure_biUnion_finset hdisj (fun k _ => hf k)]
  have htail : Tendsto (fun n => ((E.diag ξ) (D n)).toReal) atTop (𝓝 0) := by
    simp_rw [hDmeas]
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_iUnion_sub_sum_range (μ := E.diag ξ)
        (fun k => (hf k).nullMeasurableSet) hd.aedisjoint (measure_ne_top _ _))
    simpa only [Function.comp_def, ENNReal.toReal_zero] using ht
  have hbd : Tendsto (fun n => Real.sqrt (‖g‖ ^ 2 * ((E.diag ξ) (D n)).toReal)) atTop (𝓝 0) := by
    have ht := (htail.const_mul (‖g‖ ^ 2)).sqrt
    simpa only [mul_zero, Real.sqrt_zero] using ht
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => Real.le_sqrt_of_sq_le (E.norm_sq_naimarkProj_toStinespring_le (D n) (hD n) g ξ))
    hbd

/-- Tail projections of a pairwise disjoint measurable sequence converge strongly to `0` on
`E.NaimarkSpace`. -/
private theorem tendsto_norm_naimarkProj_tail (E : PosOpValMeasure X H) {f : ℕ → Set X}
    (hf : ∀ k, MeasurableSet (f k)) (hd : Pairwise (Disjoint on f)) (x : E.NaimarkSpace) :
    Tendsto (fun n => ‖E.naimarkProj ((⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k)
        ((MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ => hf k)) x‖)
      atTop (𝓝 0) := by
  let D : ℕ → Set X := fun n => (⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k
  have hD : ∀ n, MeasurableSet (D n) := fun n =>
    (MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ => hf k)
  let S : Submodule ℂ E.NaimarkSpace :=
    Submodule.span ℂ {y : E.NaimarkSpace | ∃ (g : BoundedBorelFunction X) (ξ : H),
      y = E.integral.toStinespring g ξ}
  have hS : ∀ y ∈ S, Tendsto (fun n => ‖E.naimarkProj (D n) (hD n) y‖) atTop (𝓝 0) := fun y hy =>
    Submodule.span_induction
      (fun _ ⟨g, ξ, hz⟩ => hz ▸ E.tendsto_norm_naimarkProj_tail_toStinespring hf hd g ξ)
      (by simp)
      (fun _ _ _ _ ha hb => squeeze_zero (fun _ => norm_nonneg _)
        (fun _ => by simpa only [map_add] using norm_add_le _ _)
        (by simpa using ha.add hb))
      (fun c _ _ ha => by simpa only [map_smul, norm_smul, mul_zero] using ha.const_mul ‖c‖) hy
  have hdense : x ∈ S.topologicalClosure := by
    have htop : S.topologicalClosure = ⊤ := by
      convert E.integral.topologicalClosure_span_stinespring using 3
      ext y; simp [CompletelyPositiveMap.stinespringHom_apply_stinespringOp]
    rw [htop]; trivial
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hyS, hdist⟩ := Metric.mem_closure_iff.mp hdense (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hS y hyS) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hny : ‖E.naimarkProj (D n) (hD n) y‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
  have hsub : ‖E.naimarkProj (D n) (hD n) (x - y)‖ ≤ ‖x - y‖ := by
    simpa using (E.naimarkProj (D n) (hD n)).le_of_opNorm_le (E.norm_naimarkProj_le_one _ _) (x - y)
  have hxy : ‖x - y‖ < ε / 2 := by simpa [dist_eq_norm] using hdist
  calc ‖E.naimarkProj (D n) (hD n) x‖
      = ‖E.naimarkProj (D n) (hD n) (x - y) + E.naimarkProj (D n) (hD n) y‖ := by
          rw [← map_add, sub_add_cancel]
    _ ≤ ‖E.naimarkProj (D n) (hD n) (x - y)‖ + ‖E.naimarkProj (D n) (hD n) y‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hsub.trans_lt hxy) hny
    _ = ε := add_halves ε

/-- The diagonal set function `B ↦ ‖Q(B) x‖²` is a finite positive measure on `X`. -/
private def naimarkDiag (E : PosOpValMeasure X H) (x : E.NaimarkSpace) : Measure X :=
  Measure.ofMeasurable (fun B hB => ENNReal.ofReal (‖E.naimarkProj B hB x‖ ^ 2))
    (by
      have h0 : E.naimarkProj ∅ MeasurableSet.empty = 0 := by simp [naimarkProj]
      simp [h0])
    (fun f hf hd => by
      have hre (n : ℕ) :
          ∑ k ∈ Finset.range n, ‖E.naimarkProj (f k) (hf k) x‖ ^ 2 +
            ‖E.naimarkProj ((⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k)
              ((MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ => hf k))
              x‖ ^ 2 =
            ‖E.naimarkProj (⋃ k, f k) (MeasurableSet.iUnion hf) x‖ ^ 2 := by
        simp_rw [E.norm_sq_naimarkProj_apply]
        rw [E.naimarkProj_diff_biUnion_eq_sub hf hd n]
        simp [sub_apply, sum_apply, inner_sub_right, inner_sum]
      have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, ‖E.naimarkProj (f k) (hf k) x‖ ^ 2)
          atTop (𝓝 (‖E.naimarkProj (⋃ k, f k) (MeasurableSet.iUnion hf) x‖ ^ 2)) := by
        have ht := (E.tendsto_norm_naimarkProj_tail hf hd x).pow 2
        rw [zero_pow (by decide : 2 ≠ 0)] at ht
        have := (tendsto_const_nhds (x := ‖E.naimarkProj (⋃ k, f k)
          (MeasurableSet.iUnion hf) x‖ ^ 2)).sub ht
        rw [sub_zero] at this
        refine this.congr fun n => ?_
        linarith [hre n]
      have hlim_enn : Tendsto
          (fun n => ∑ k ∈ Finset.range n, ENNReal.ofReal (‖E.naimarkProj (f k) (hf k) x‖ ^ 2))
          atTop (𝓝 (ENNReal.ofReal
            (‖E.naimarkProj (⋃ k, f k) (MeasurableSet.iUnion hf) x‖ ^ 2))) := by
        have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
        refine h.congr fun n => ?_
        simp only [Function.comp_apply]
        exact ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
      exact tendsto_nhds_unique hlim_enn (ENNReal.tendsto_nat_tsum _))

private theorem naimarkDiag_apply (E : PosOpValMeasure X H) (x : E.NaimarkSpace)
    (B : Set X) (hB : MeasurableSet B) :
    E.naimarkDiag x B = ENNReal.ofReal (‖E.naimarkProj B hB x‖ ^ 2) :=
  Measure.ofMeasurable_apply B hB

/-- The canonical minimal dilation **projection-valued measure** of `E` on `E.NaimarkSpace`. -/
def naimarkPVM (E : PosOpValMeasure X H) : ProjValMeasure X E.NaimarkSpace where
  proj := E.naimarkProj
  diag := E.naimarkDiag
  diag_finite x := ⟨by
    rw [E.naimarkDiag_apply x Set.univ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top⟩
  inner_proj B hB x := by
    rw [E.naimarkDiag_apply x B hB, ENNReal.toReal_ofReal (sq_nonneg _)]
    exact E.inner_naimarkProj_self B hB x
  proj_univ := by
    simp [naimarkProj, ContinuousLinearMap.one_def]
  proj_inter B₁ B₂ hB₁ hB₂ := by
    rw [naimarkProj, naimarkProj, naimarkProj, ← map_mul,
      BoundedBorelFunction.indicator_mul_indicator, one_mul]

/-- The projections of `E.naimarkPVM` are `π(1_B)` from Stinespring's dilation. -/
theorem naimarkPVM_proj (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.naimarkPVM.proj B hB =
      E.integral.stinespringStarAlgHom (BoundedBorelFunction.indicator B hB 1) := by
  simp [naimarkPVM, naimarkProj]

/-- Integrating against `E.naimarkPVM` recovers the Stinespring representation of `E.integral`. -/
@[simp]
theorem naimarkPVM_integral (E : PosOpValMeasure X H) :
    E.naimarkPVM.integral = E.integral.stinespringStarAlgHom := by
  refine StarAlgHom.ext fun f => congrFun (E.naimarkPVM.eq_integral_of_continuous
    (map_continuous E.integral.stinespringStarAlgHom) fun s => ?_).symm f
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    rw [SimpleFunc.const_zero, BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero, map_smul,
      map_smul, ProjValMeasure.integral_indicator, E.naimarkPVM_proj]
  | add _ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]

/-- **Naimark compression identity**: `E(B) = V† Q(B) V`. -/
theorem naimark_effect_eq (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.effect B hB =
      E.naimarkIsometry.toContinuousLinearMap.adjoint.comp
        ((E.naimarkPVM.proj B hB).comp E.naimarkIsometry.toContinuousLinearMap) := by
  rw [E.naimarkIsometry_toContinuousLinearMap, E.naimarkPVM_proj, ← E.integral_indicator hB,
    CompletelyPositiveMap.coe_stinespringStarAlgHom]
  exact (E.integral.stinespring_eq (BoundedBorelFunction.indicator B hB 1)).symm

/-- The compression of `E.naimarkPVM` along `E.naimarkIsometry` equals `E`. -/
@[simp]
theorem naimarkPVM_compress (E : PosOpValMeasure X H) :
    E.naimarkPVM.toPosOpValMeasure.compress E.naimarkIsometry = E :=
  PosOpValMeasure.ext fun B hB => by
    rw [compress_effect, ProjValMeasure.toPosOpValMeasure_effect]
    exact (E.naimark_effect_eq B hB).symm

/-- **Minimality** of the canonical Naimark dilation: `span {Q(B) (V ξ)}` is dense in
`E.NaimarkSpace`. -/
theorem naimark_minimal (E : PosOpValMeasure X H) :
    (Submodule.span ℂ {x : E.NaimarkSpace |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = E.naimarkPVM.proj B hB (E.naimarkIsometry ξ)}).topologicalClosure = ⊤ := by
  let S : Submodule ℂ E.NaimarkSpace := Submodule.span ℂ {x : E.NaimarkSpace |
    ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
      x = E.naimarkPVM.proj B hB (E.naimarkIsometry ξ)}
  have hmem_simple (s : SimpleFunc X ℂ) (ξ : H) :
      E.integral.stinespringStarAlgHom (BoundedBorelFunction.ofSimpleFunc s) (E.naimarkIsometry ξ)
        ∈ S := by
    induction s using SimpleFunc.induction with
    | @const c B hB =>
      rw [SimpleFunc.const_zero, BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero, map_smul,
        smul_apply]
      exact S.smul_mem c (Submodule.subset_span ⟨B, hB, ξ, by rw [E.naimarkPVM_proj]⟩)
    | add _ hs₁ hs₂ =>
      rw [map_add, map_add, add_apply]
      exact S.add_mem hs₁ hs₂
  have hmem_gen (g : BoundedBorelFunction X) (ξ : H) :
      E.integral.stinespringStarAlgHom g (E.naimarkIsometry ξ) ∈ S.topologicalClosure := by
    obtain ⟨s, -, hs⟩ := BoundedBorelFunction.exists_seq_tendsto_ofSimpleFunc g
    have ht : Tendsto (fun n => E.integral.stinespringStarAlgHom
        (BoundedBorelFunction.ofSimpleFunc (s n)) (E.naimarkIsometry ξ)) atTop
        (𝓝 (E.integral.stinespringStarAlgHom g (E.naimarkIsometry ξ))) :=
      ((map_continuous E.integral.stinespringStarAlgHom).clm_apply continuous_const |>.tendsto
        g).comp hs
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => hmem_simple (s n) ξ)
  rw [eq_top_iff, ← E.integral.topologicalClosure_span_stinespring]
  intro x hx
  refine closure_minimal (Submodule.span_le.mpr ?_) S.isClosed_topologicalClosure hx
  rintro _ ⟨g, ξ, rfl⟩
  rw [← E.naimarkIsometry_apply ξ, ← CompletelyPositiveMap.coe_stinespringStarAlgHom]
  exact hmem_gen g ξ

/-- For a zero Hilbert space `H`, the canonical minimal Naimark dilation space is zero. -/
instance subsingleton_naimarkSpace [Subsingleton H] (E : PosOpValMeasure X H) :
    Subsingleton E.NaimarkSpace := by
  have hbot : (⊤ : Submodule ℂ E.NaimarkSpace) = ⊥ := by
    rw [← E.naimark_minimal, eq_bot_iff]
    intro x hx
    refine closure_minimal (Submodule.span_le.mpr ?_)
      (isClosed_singleton (x := (0 : E.NaimarkSpace))) hx
    rintro _ ⟨B, hB, ξ, rfl⟩
    simp [Subsingleton.elim ξ 0]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x ∈ (⊥ : Submodule ℂ E.NaimarkSpace) := hbot ▸ trivial
  simpa using hx

/-- Any bounded operator compressing a PVM onto a POVM is automatically an isometry. -/
theorem isometry_of_naimark_dilation {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →L[ℂ] K)
    (h : ∀ B hB, E.effect B hB = V.adjoint.comp ((Q.proj B hB).comp V)) : Isometry V := by
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
  have hu := h Set.univ MeasurableSet.univ
  rw [E.effect_univ, Q.proj_univ] at hu
  simpa [ContinuousLinearMap.one_def] using hu.symm

/-! ## Unitary uniqueness of minimal dilations -/

private theorem dilation_integral_eq {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →L[ℂ] K)
    (h : ∀ B hB, E.effect B hB = V.adjoint.comp ((Q.proj B hB).comp V))
    (f : BoundedBorelFunction X) :
    E.integral f = V.adjoint.comp ((Q.integral f).comp V) := by
  have hcont : Continuous fun g : BoundedBorelFunction X =>
      V.adjoint.comp ((Q.integral g).comp V) :=
    (ContinuousLinearMap.compL ℂ H K H V.adjoint).continuous.comp
      (((ContinuousLinearMap.compL ℂ H K K).flip V).continuous.comp Q.continuous_integral)
  refine congrFun (E.eq_integral_of_continuous hcont fun s => ?_).symm f
  rw [E.integral_ofSimpleFunc, Q.integral_ofSimpleFunc]
  ext ξ
  simp [map_sum, map_smul, h]

private theorem minimal_integral_of_minimal {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {H' : Type v} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (Q : ProjValMeasure X K) (V : H' →L[ℂ] K)
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H'), x = Q.proj B hB (V ξ)}).topologicalClosure =
      ⊤) :
    (Submodule.span ℂ {x : K |
      ∃ (g : BoundedBorelFunction X) (ξ : H'), x = Q.integral g (V ξ)}).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← hmin]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨B, hB, ξ, rfl⟩
  exact ⟨BoundedBorelFunction.indicator B hB 1, ξ, by simp⟩

/-- **Unitary uniqueness** of a minimal Naimark dilation relative to the canonical dilation. -/
def naimarkEquiv {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB =
      V.toContinuousLinearMap.adjoint.comp ((Q.proj B hB).comp V.toContinuousLinearMap))
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤) :
    E.NaimarkSpace ≃ₗᵢ[ℂ] K :=
  E.integral.stinespringEquiv Q.integral.toNonUnitalStarAlgHom V.toContinuousLinearMap
    (E.dilation_integral_eq Q V.toContinuousLinearMap h)
    (minimal_integral_of_minimal Q V.toContinuousLinearMap hmin)

/-- Existence and uniqueness of a unitary intertwiner from `E.NaimarkSpace` to any minimal
Naimark dilation `(K, Q, V)` of `E`. -/
theorem existsUnique_naimarkEquiv {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB =
      V.toContinuousLinearMap.adjoint.comp ((Q.proj B hB).comp V.toContinuousLinearMap))
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤) :
    ∃! U : E.NaimarkSpace ≃ₗᵢ[ℂ] K,
      (∀ ξ, U (E.naimarkIsometry ξ) = V ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : E.NaimarkSpace),
        U (E.naimarkPVM.proj B hB x) = Q.proj B hB (U x) := by
  obtain ⟨U, ⟨hUV, hUπ⟩, huniq⟩ :=
    E.integral.existsUnique_stinespringEquiv_unital Q.integral V.toContinuousLinearMap
      (E.dilation_integral_eq Q V.toContinuousLinearMap h)
      (minimal_integral_of_minimal Q V.toContinuousLinearMap hmin)
  refine ⟨U, ⟨fun ξ => by rw [E.naimarkIsometry_apply]; exact hUV ξ,
    fun B hB x => by
      rw [E.naimarkPVM_proj, ← Q.integral_indicator hB]
      exact hUπ (BoundedBorelFunction.indicator B hB 1) x⟩,
    fun U' ⟨hU'V, hU'Q⟩ => huniq U' ⟨fun ξ => by rw [← E.naimarkIsometry_apply]; exact hU'V ξ,
      fun g x => ?_⟩⟩
  refine BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on g
    (isClosed_eq (U'.continuous.comp ((map_continuous E.integral.stinespringStarAlgHom).clm_apply
      continuous_const)) ((map_continuous Q.integral).clm_apply continuous_const)) fun s => ?_
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    rw [SimpleFunc.const_zero, BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero, map_smul,
      map_smul, smul_apply, smul_apply, map_smul, ProjValMeasure.integral_indicator,
      ← E.naimarkPVM_proj]
    exact congrArg (c • ·) (hU'Q B hB x)
  | add _ hs₁ hs₂ =>
    simp only [map_add, add_apply] at hs₁ hs₂ ⊢
    rw [hs₁, hs₂]

/-- Any two minimal Naimark dilations of `E` are intertwined by a unique unitary preserving both
the isometry and every spectral projection. -/
theorem existsUnique_unitary_of_minimal
    {K₁ : Type w} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type w'} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (E : PosOpValMeasure X H)
    (Q₁ : ProjValMeasure X K₁) (V₁ : H →ₗᵢ[ℂ] K₁)
    (Q₂ : ProjValMeasure X K₂) (V₂ : H →ₗᵢ[ℂ] K₂)
    (h₁ : ∀ B hB, E.effect B hB =
      V₁.toContinuousLinearMap.adjoint.comp ((Q₁.proj B hB).comp V₁.toContinuousLinearMap))
    (hmin₁ : (Submodule.span ℂ {x : K₁ |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₁.proj B hB (V₁ ξ)}).topologicalClosure = ⊤)
    (h₂ : ∀ B hB, E.effect B hB =
      V₂.toContinuousLinearMap.adjoint.comp ((Q₂.proj B hB).comp V₂.toContinuousLinearMap))
    (hmin₂ : (Submodule.span ℂ {x : K₂ |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₂.proj B hB (V₂ ξ)}).topologicalClosure = ⊤) :
    ∃! U : K₁ ≃ₗᵢ[ℂ] K₂,
      (∀ ξ, U (V₁ ξ) = V₂ ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : K₁), U (Q₁.proj B hB x) = Q₂.proj B hB (U x) := by
  obtain ⟨U₁, ⟨hU₁V, hU₁Q⟩, -⟩ := E.existsUnique_naimarkEquiv Q₁ V₁ h₁ hmin₁
  obtain ⟨U₂, ⟨hU₂V, hU₂Q⟩, huniq₂⟩ := E.existsUnique_naimarkEquiv Q₂ V₂ h₂ hmin₂
  refine ⟨U₁.symm.trans U₂,
    ⟨fun ξ => by
       have hV := hU₁V ξ
       exact (congrArg U₂ (U₁.symm_apply_eq.mpr hV.symm)).trans (hU₂V ξ),
     fun B hB x => by
       have hx := hU₁Q B hB (U₁.symm x)
       simp only [LinearIsometryEquiv.apply_symm_apply] at hx
       simpa [← hx] using hU₂Q B hB (U₁.symm x)⟩,
    fun U ⟨hUV, hUQ⟩ => ?_⟩
  have hcomp : U₁.trans U = U₂ := huniq₂ (U₁.trans U)
    ⟨fun ξ => by
       have h1 : (U₁.trans U) (E.naimarkIsometry ξ) = U (U₁ (E.naimarkIsometry ξ)) := rfl
       rw [h1, hU₁V ξ, hUV ξ],
     fun B hB x => by simp [hU₁Q B hB x, hUQ B hB]⟩
  ext x
  simpa using LinearIsometryEquiv.congr_fun hcomp (U₁.symm x)

/-- **Naimark's dilation theorem**: every POVM on an arbitrary measurable outcome space `(X, Σ)`
acting on a complex Hilbert space `H` admits a minimal dilation to a PVM on a Hilbert space `K`
along an isometry `V : H →ₗᵢ[ℂ] K`. -/
theorem naimark_dilation (E : PosOpValMeasure X H) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : H →ₗᵢ[ℂ] K) (Q : ProjValMeasure X K),
      (∀ B hB, E.effect B hB =
        V.toContinuousLinearMap.adjoint.comp ((Q.proj B hB).comp V.toContinuousLinearMap)) ∧
      (Submodule.span ℂ {x : K |
        ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
          x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤ :=
  ⟨E.NaimarkSpace, inferInstance, inferInstance, inferInstance, E.naimarkIsometry, E.naimarkPVM,
    E.naimark_effect_eq, E.naimark_minimal⟩

end PosOpValMeasure
end TauCeti
