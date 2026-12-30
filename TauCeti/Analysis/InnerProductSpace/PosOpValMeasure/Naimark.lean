/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Stinespring.Uniqueness
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Conj
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Topology.Algebra.Module.Span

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
* `TauCeti.PosOpValMeasure.naimarkEquiv`, `naimarkEquiv_naimarkIsometry`,
  `naimarkEquiv_naimarkPVM_proj`, `naimarkEquiv_unique`, `existsUnique_naimarkEquiv`,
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
def naimarkIsometry (E : PosOpValMeasure X H) : H →ₗᵢ[ℂ] E.NaimarkSpace :=
  E.integral.stinespringOp.toLinearMap.toLinearIsometry
    (E.integral.isometry_stinespringOp_iff.mpr E.integral_one)

/-- The underlying continuous linear map of `naimarkIsometry` is `E.integral.stinespringOp`. -/
theorem naimarkIsometry_toContinuousLinearMap (E : PosOpValMeasure X H) :
    E.naimarkIsometry.toContinuousLinearMap = E.integral.stinespringOp :=
  ContinuousLinearMap.ext fun _ => by simp [naimarkIsometry, LinearMap.toLinearIsometry]

/-- Applying `naimarkIsometry` agrees with `E.integral.stinespringOp`. -/
theorem naimarkIsometry_apply (E : PosOpValMeasure X H) (ξ : H) :
    E.naimarkIsometry ξ = E.integral.stinespringOp ξ := by
  simp [naimarkIsometry, LinearMap.toLinearIsometry]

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
  simpa [ContinuousLinearMap.coe_coe] using
    (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp
      (E.isStarProjection_naimarkProj B hB)).inner_self_apply_eq_norm_sq x

private theorem norm_sq_naimarkProj_apply (E : PosOpValMeasure X H)
    (B : Set X) (hB : MeasurableSet B) (x : E.NaimarkSpace) :
    ‖E.naimarkProj B hB x‖ ^ 2 = RCLike.re ⟪x, E.naimarkProj B hB x⟫_ℂ := by
  rw [E.inner_naimarkProj_self B hB x]
  norm_cast

private theorem naimarkProj_diff_biUnion_eq_sub (E : PosOpValMeasure X H) {f : ℕ → Set X}
    (hf : ∀ k, MeasurableSet (f k)) (hd : Pairwise (Disjoint on f)) (n : ℕ) :
    E.naimarkProj ((⋃ k, f k) \ ⋃ k ∈ Finset.range n, f k)
        ((MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ => hf k)) =
      E.naimarkProj (⋃ k, f k) (MeasurableSet.iUnion hf) -
        ∑ k ∈ Finset.range n, E.naimarkProj (f k) (hf k) := by
  simp only [naimarkProj, ← map_sum, ← map_sub]
  congr 1
  ext x
  have hsub : (⋃ k ∈ Finset.range n, f k) ⊆ ⋃ k, f k :=
    Set.iUnion₂_subset fun k _ => Set.subset_iUnion f k
  have hdisj : Set.Pairwise (Finset.range n : Set ℕ) (Disjoint on f) :=
    fun _ _ _ _ hij => hd hij
  simp only [sub_apply, sum_apply, BoundedBorelFunction.indicator_apply, FunLike.coe_one]
  rw [Set.indicator_sdiff hsub, Pi.sub_apply,
    Finset.indicator_biUnion_apply (Finset.range n) f hdisj]

private theorem naimarkProj_compression (E : PosOpValMeasure X H) (B : Set X)
    (hB : MeasurableSet B) :
    (E.naimarkProj B hB).compression E.naimarkIsometry.toContinuousLinearMap = E.effect B hB := by
  rw [ContinuousLinearMap.compression_def, E.naimarkIsometry_toContinuousLinearMap,
    naimarkProj, ← E.integral_indicator hB, CompletelyPositiveMap.coe_stinespringStarAlgHom]
  exact E.integral.stinespring_eq (BoundedBorelFunction.indicator B hB 1)

/-- On a Stinespring generator `π(g) V ξ`, the squared norm of `Q(D) (π(g) V ξ)` is bounded by
`‖g‖² · (E.diag ξ)(D)`. -/
private theorem norm_sq_naimarkProj_toStinespring_le (E : PosOpValMeasure X H)
    (D : Set X) (hD : MeasurableSet D) (g : BoundedBorelFunction X) (ξ : H) :
    ‖E.naimarkProj D hD (E.integral.toStinespring g ξ)‖ ^ 2 ≤
      ‖g‖ ^ 2 * ((E.diag ξ) D).toReal := by
  have hcomm : E.naimarkProj D hD (E.integral.toStinespring g ξ) =
      E.integral.stinespringHom g (E.naimarkProj D hD (E.naimarkIsometry ξ)) := by
    simp only [E.naimarkIsometry_apply, ← E.integral.stinespringHom_apply_stinespringOp,
      naimarkProj, CompletelyPositiveMap.coe_stinespringStarAlgHom, ← mul_apply_eq_comp, ← map_mul]
    rw [mul_comm]
  have hbd : ‖E.integral.stinespringHom g (E.naimarkProj D hD (E.naimarkIsometry ξ))‖ ≤
      ‖g‖ * ‖E.naimarkProj D hD (E.naimarkIsometry ξ)‖ :=
    ContinuousLinearMap.le_of_opNorm_le _
      (NonUnitalStarAlgHom.norm_apply_le E.integral.stinespringHom g) _
  have hdiag : ‖E.naimarkProj D hD (E.naimarkIsometry ξ)‖ ^ 2 = ((E.diag ξ) D).toReal := by
    rw [E.norm_sq_naimarkProj_apply, ← E.naimarkIsometry.coe_toContinuousLinearMap,
      ← ContinuousLinearMap.inner_compression_apply, E.naimarkProj_compression D hD,
      E.inner_effect, RCLike.re_eq_complex_re, Complex.ofReal_re]
  rw [hcomm]
  exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans_eq (by rw [mul_pow, hdiag])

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
  have hdense : Dense (S : Set E.NaimarkSpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr <| by
      simpa only [S, CompletelyPositiveMap.stinespringHom_apply_stinespringOp] using
        E.integral.topologicalClosure_span_stinespring
  exact tendsto_zero_iff_norm_tendsto_zero.mp <|
    ContinuousLinearMap.tendsto_apply_of_dense hdense
      (f := fun n => E.naimarkProj (D n) (hD n)) (g := 0) (C := 1)
      (Eventually.of_forall fun n => E.norm_naimarkProj_le_one (D n) (hD n))
      (fun y hy => tendsto_zero_iff_norm_tendsto_zero.mpr (hS y hy)) x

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
      have hs := (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _).mpr hlim
      rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable])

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
    simp only [naimarkProj, ← map_mul, BoundedBorelFunction.indicator_mul_indicator, one_mul]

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
    simp only [SimpleFunc.const_zero, BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
      map_smul, ProjValMeasure.integral_indicator, E.naimarkPVM_proj]
  | add _ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]

/-- **Naimark compression identity**: `E(B) = V† Q(B) V`. -/
theorem naimark_effect_eq (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.effect B hB =
      (E.naimarkPVM.proj B hB).compression E.naimarkIsometry.toContinuousLinearMap :=
  (E.naimarkProj_compression B hB).symm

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
  rw [eq_top_iff, ← E.integral.topologicalClosure_span_stinespring]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    S.isClosed_topologicalClosure
  rintro _ ⟨g, ξ, rfl⟩
  rw [← E.naimarkIsometry_apply ξ, ← CompletelyPositiveMap.coe_stinespringStarAlgHom,
    ← E.naimarkPVM_integral]
  exact Continuous.apply_mem_of_mem_topologicalClosure_span
    (f := ContinuousLinearMap.apply ℂ E.NaimarkSpace (E.naimarkIsometry ξ))
    (ContinuousLinearMap.apply ℂ E.NaimarkSpace (E.naimarkIsometry ξ)).continuous
    S.isClosed_topologicalClosure
    (by
      rintro _ ⟨B, hB, rfl⟩
      exact S.le_topologicalClosure (Submodule.subset_span ⟨B, hB, ξ, rfl⟩))
    (E.naimarkPVM.integral_mem_closure_span_proj g)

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
    (h : ∀ B hB, E.effect B hB = (Q.proj B hB).compression V) : Isometry V := by
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
  have hu := h Set.univ MeasurableSet.univ
  rw [ContinuousLinearMap.compression_def, E.effect_univ, Q.proj_univ] at hu
  simpa [ContinuousLinearMap.one_def] using hu.symm

/-! ## Unitary uniqueness of minimal dilations -/

private theorem dilation_integral_eq {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB = (Q.proj B hB).compression V.toContinuousLinearMap)
    (f : BoundedBorelFunction X) :
    E.integral f =
      V.toContinuousLinearMap.adjoint.comp ((Q.integral f).comp V.toContinuousLinearMap) := by
  have hE : E = Q.toPosOpValMeasure.compress V :=
    PosOpValMeasure.ext fun B hB => by simpa [compress_effect] using h B hB
  rw [hE, compress_integral, ProjValMeasure.toPosOpValMeasure_integral,
    ContinuousLinearMap.compression_def]

/-- **Unitary uniqueness** of a minimal Naimark dilation relative to the canonical dilation. -/
def naimarkEquiv {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB = (Q.proj B hB).compression V.toContinuousLinearMap)
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤) :
    E.NaimarkSpace ≃ₗᵢ[ℂ] K :=
  E.integral.stinespringEquiv Q.integral.toNonUnitalStarAlgHom V.toContinuousLinearMap
    (E.dilation_integral_eq Q V h)
    (Q.topologicalClosure_span_integral_eq_top V.toContinuousLinearMap hmin)

/-- `naimarkEquiv` carries the canonical dilation isometry to `V`. -/
@[simp]
theorem naimarkEquiv_naimarkIsometry {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB = (Q.proj B hB).compression V.toContinuousLinearMap)
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤)
    (ξ : H) :
    E.naimarkEquiv Q V h hmin (E.naimarkIsometry ξ) = V ξ := by
  rw [naimarkEquiv, E.naimarkIsometry_apply]
  exact E.integral.stinespringEquiv_stinespringOp Q.integral.toNonUnitalStarAlgHom
    V.toContinuousLinearMap (E.dilation_integral_eq Q V h)
    (Q.topologicalClosure_span_integral_eq_top V.toContinuousLinearMap hmin) ξ

/-- `naimarkEquiv` intertwines the canonical PVM projections with those of `Q`. -/
@[simp]
theorem naimarkEquiv_naimarkPVM_proj {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB = (Q.proj B hB).compression V.toContinuousLinearMap)
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤)
    (B : Set X) (hB : MeasurableSet B) (x : E.NaimarkSpace) :
    E.naimarkEquiv Q V h hmin (E.naimarkPVM.proj B hB x) =
      Q.proj B hB (E.naimarkEquiv Q V h hmin x) := by
  rw [naimarkEquiv, E.naimarkPVM_proj, ← Q.integral_indicator hB,
    CompletelyPositiveMap.coe_stinespringStarAlgHom]
  exact E.integral.stinespringEquiv_intertwines Q.integral.toNonUnitalStarAlgHom
    V.toContinuousLinearMap (E.dilation_integral_eq Q V h)
    (Q.topologicalClosure_span_integral_eq_top V.toContinuousLinearMap hmin)
    (BoundedBorelFunction.indicator B hB 1) x

/-- The inverse of `naimarkEquiv` carries `V` back to the canonical dilation isometry. -/
@[simp]
theorem naimarkEquiv_symm_apply {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB = (Q.proj B hB).compression V.toContinuousLinearMap)
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤)
    (ξ : H) :
    (E.naimarkEquiv Q V h hmin).symm (V ξ) = E.naimarkIsometry ξ :=
  (E.naimarkEquiv Q V h hmin).injective (by simp)

/-- The inverse of `naimarkEquiv` intertwines the projections of `Q` back to `E.naimarkPVM`. -/
@[simp]
theorem naimarkEquiv_symm_proj {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB = (Q.proj B hB).compression V.toContinuousLinearMap)
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤)
    (B : Set X) (hB : MeasurableSet B) (y : K) :
    (E.naimarkEquiv Q V h hmin).symm (Q.proj B hB y) =
      E.naimarkPVM.proj B hB ((E.naimarkEquiv Q V h hmin).symm y) :=
  (E.naimarkEquiv Q V h hmin).injective (by simp)

/-- Any two minimal Naimark dilations of `E` are intertwined by a unique unitary preserving both
the isometry and every spectral projection. -/
theorem existsUnique_unitary_of_minimal
    {K₁ : Type w} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type w'} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (E : PosOpValMeasure X H)
    (Q₁ : ProjValMeasure X K₁) (V₁ : H →ₗᵢ[ℂ] K₁)
    (Q₂ : ProjValMeasure X K₂) (V₂ : H →ₗᵢ[ℂ] K₂)
    (h₁ : ∀ B hB, E.effect B hB = (Q₁.proj B hB).compression V₁.toContinuousLinearMap)
    (hmin₁ : (Submodule.span ℂ {x : K₁ |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₁.proj B hB (V₁ ξ)}).topologicalClosure = ⊤)
    (h₂ : ∀ B hB, E.effect B hB = (Q₂.proj B hB).compression V₂.toContinuousLinearMap)
    (hmin₂ : (Submodule.span ℂ {x : K₂ |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₂.proj B hB (V₂ ξ)}).topologicalClosure = ⊤) :
    ∃! U : K₁ ≃ₗᵢ[ℂ] K₂,
      (∀ ξ, U (V₁ ξ) = V₂ ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : K₁), U (Q₁.proj B hB x) = Q₂.proj B hB (U x) := by
  obtain ⟨U, ⟨hUV, hUπ⟩, huniq⟩ :=
    E.integral.existsUnique_unitary_of_minimal_unital Q₁.integral V₁.toContinuousLinearMap
      Q₂.integral V₂.toContinuousLinearMap
      (E.dilation_integral_eq Q₁ V₁ h₁)
      (Q₁.topologicalClosure_span_integral_eq_top V₁.toContinuousLinearMap hmin₁)
      (E.dilation_integral_eq Q₂ V₂ h₂)
      (Q₂.topologicalClosure_span_integral_eq_top V₂.toContinuousLinearMap hmin₂)
  refine ⟨U, ⟨hUV, fun B hB x => by
    simpa using hUπ (BoundedBorelFunction.indicator B hB 1) x⟩,
    fun U' ⟨hU'V, hU'Q⟩ => huniq U' ⟨hU'V, Q₁.intertwines_integral_of_intertwines_proj Q₂ U' hU'Q⟩⟩

/-- Existence and uniqueness of a unitary intertwiner from `E.NaimarkSpace` to any minimal
Naimark dilation `(K, Q, V)` of `E`. -/
theorem existsUnique_naimarkEquiv {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB = (Q.proj B hB).compression V.toContinuousLinearMap)
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤) :
    ∃! U : E.NaimarkSpace ≃ₗᵢ[ℂ] K,
      (∀ ξ, U (E.naimarkIsometry ξ) = V ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : E.NaimarkSpace),
        U (E.naimarkPVM.proj B hB x) = Q.proj B hB (U x) :=
  E.existsUnique_unitary_of_minimal E.naimarkPVM E.naimarkIsometry Q V
    E.naimark_effect_eq E.naimark_minimal h hmin

/-- Any unitary intertwiner from the canonical minimal dilation to `(K, Q, V)` equals
`E.naimarkEquiv Q V h hmin`. -/
theorem naimarkEquiv_unique {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : PosOpValMeasure X H) (Q : ProjValMeasure X K) (V : H →ₗᵢ[ℂ] K)
    (h : ∀ B hB, E.effect B hB = (Q.proj B hB).compression V.toContinuousLinearMap)
    (hmin : (Submodule.span ℂ {x : K |
      ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤)
    (U : E.NaimarkSpace ≃ₗᵢ[ℂ] K)
    (hUV : ∀ ξ, U (E.naimarkIsometry ξ) = V ξ)
    (hUQ : ∀ (B : Set X) (hB : MeasurableSet B) (x : E.NaimarkSpace),
      U (E.naimarkPVM.proj B hB x) = Q.proj B hB (U x)) :
    U = E.naimarkEquiv Q V h hmin :=
  (E.existsUnique_naimarkEquiv Q V h hmin).unique ⟨hUV, hUQ⟩
    ⟨E.naimarkEquiv_naimarkIsometry Q V h hmin, E.naimarkEquiv_naimarkPVM_proj Q V h hmin⟩

/-- **Naimark's dilation theorem**: every POVM on an arbitrary measurable outcome space `(X, Σ)`
acting on a complex Hilbert space `H` admits a minimal dilation to a PVM on a Hilbert space `K`
along an isometry `V : H →ₗᵢ[ℂ] K`. -/
theorem naimark_dilation (E : PosOpValMeasure X H) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : H →ₗᵢ[ℂ] K) (Q : ProjValMeasure X K),
      (∀ B hB, E.effect B hB = (Q.proj B hB).compression V.toContinuousLinearMap) ∧
      (Submodule.span ℂ {x : K |
        ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
          x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤ :=
  ⟨E.NaimarkSpace, inferInstance, inferInstance, inferInstance, E.naimarkIsometry, E.naimarkPVM,
    E.naimark_effect_eq, E.naimark_minimal⟩

end PosOpValMeasure
end TauCeti
