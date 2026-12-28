/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Approximation.Muntz.FullL2
import TauCeti.Analysis.SpecialFunctions.Integrals.RpowSum
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Müntz–Szász theorem in `C[0, 1]`

For distinct exponents `λₖ ≥ δ > 0`, the span of the constant `1` and the powers `x ^ λₖ` is dense
in `C([0, 1], ℝ)` exactly when `∑ₖ 1 / λₖ = ∞`.

The proof reduces to the full Müntz theorem in `L²[0, 1]`
(`TauCeti.forall_exists_eLpNorm_rpow_sub_lt_iff`). The substitution `x = t ^ (1 / δ)` is an
isometric automorphism of `C[0, 1]` that fixes `1` and turns `x ^ λ` into `t ^ (λ / δ)`, so for the
sufficiency we may assume `λₖ ≥ 1`. Then for `q ≥ 1`
`|x ^ q - ∑ (q cₖ / λₖ) x ^ λₖ| ≤ q ∫₀¹ |t ^ (q - 1) - ∑ cₖ t ^ (λₖ - 1)| dt`, which is at most `q`
times the `L²` norm of the integrand; the `L²` theorem for the exponents `λₖ - 1` makes it small,
and Weierstrass's theorem finishes. For the necessity, uniform approximation gives `L²`
approximation of a power `x ^ q`, `0 < q < 1`, that is not among the `x ^ λₖ`, by the powers
`x ^ 0, x ^ λ₀, x ^ λ₁, …`, and the `L²` theorem gives `∑ₖ (2λₖ + 1) / ((2λₖ + 1) ^ 2 + 1) = ∞`,
hence `∑ₖ 1 / λₖ = ∞`. The necessity needs neither distinct exponents nor the bound `δ`.

## Main results

* `TauCeti.not_summable_one_div_of_dense_span_one_rpow`: if the span of `1` and any family of
  powers `x ^ λₖ` is dense in `C[0, 1]`, then `∑ₖ 1 / λₖ = ∞`.
* `TauCeti.dense_span_one_rpow_iff`: the Müntz–Szász theorem in `C[0, 1]`, for exponents indexed
  by any type.

## References

* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, §4.2, Theorem 4.2.1 and the remark after it, p. 171,
  proof p. 173.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, Theorem 5.1, p. 345.
* B. Braams, `lean-CKMA`, `CKMA/Analysis/Approximation/Polynomial/Muntz.lean`
  (<https://github.com/bjbraams/lean-CKMA>), whose `muntz_szasz` treats increasing exponents; the
  comparison of the uniform and `L²` norms here follows it.
-/

public section

open MeasureTheory Set Finset Function Submodule
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} {lam : ι → ℝ}

/-- For exponents `λₖ ≥ 1` with `∑ₖ 1 / λₖ = ∞`, the `L²` divergence condition holds for the
exponents `λₖ - 1`. -/
private theorem not_summable_sub_one_of_one_le (hlam : ∀ k, 1 ≤ lam k)
    (hs : ¬Summable fun k ↦ 1 / lam k) :
    ¬Summable fun k ↦ (2 * (lam k - 1) + 1) / ((2 * (lam k - 1) + 1) ^ 2 + 1) := by
  -- `1 / λ ≤ 4 a / (a ^ 2 + 1)` with `a = 2 λ - 1 ∈ [1, 2 λ]`.
  refine fun h ↦ hs ((h.mul_left 4).of_nonneg_of_le (fun k ↦ ?_) fun k ↦ ?_) <;> have := hlam k
  · positivity
  rw [div_le_iff₀ (by linarith), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- **The derivative trick.** For distinct exponents `λₖ ≥ 1` with `∑ₖ 1 / λₖ = ∞`, every monomial
`x ^ n` with `n ≥ 1` is a uniform limit on `[0, 1]` of combinations of the `x ^ λₖ`. -/
private theorem mem_closure_span_rpow {f : ι → C(Icc (0 : ℝ) 1, ℝ)}
    (hf : ∀ k x, f k x = (x : ℝ) ^ lam k) (hinj : Injective lam) (hlam : ∀ k, 1 ≤ lam k)
    (hs : ¬Summable fun k ↦ 1 / lam k) {n : ℕ} (hn : n ≠ 0) {g : C(Icc (0 : ℝ) 1, ℝ)}
    (hg' : ∀ x, g x = (x : ℝ) ^ n) :
    g ∈ closure (span ℝ (range f) : Set C(Icc (0 : ℝ) 1, ℝ)) := by
  set q : ℝ := (n : ℝ)
  have hq : 1 ≤ q := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)
  have hg x : g x = (x : ℝ) ^ q := by rw [hg', Real.rpow_natCast]
  have hL2 := (forall_exists_eLpNorm_rpow_sub_lt_iff (lam := fun k ↦ lam k - 1) (q := q - 1)
    (by linarith) (fun k ↦ by linarith [hlam k])
    (fun a b h ↦ hinj (by simpa using h))).2 (Or.inr (not_summable_sub_one_of_one_le hlam hs))
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨s, c, hsc⟩ := hL2 (ε / q) (by positivity)
  set h : ℝ → ℝ := fun t ↦ t ^ (q - 1) - ∑ k ∈ s, c k * t ^ (lam k - 1)
  set B := eLpNorm h 2 (volume.restrict (Icc 0 1))
  have hB : B.toReal < ε / q := ENNReal.toReal_lt_of_lt_ofReal hsc
  -- Pointwise, `|g x - v x| = q |∫ h|` over `[0, x]`, which is at most `q ‖h‖₁ ≤ q ‖h‖₂`.
  have hpt (x : Icc (0 : ℝ) 1) :
      ‖(g - ∑ k ∈ s, (q * c k / lam k) • f k) x‖ ≤ q * B.toReal := by
    have hx := x.property
    have hre : ‖∫ t in (0 : ℝ)..x, h t‖ ≤ B.toReal := by
      rw [intervalIntegral.integral_of_le hx.1]
      apply TauCeti.MeasureTheory.norm_integral_le_of_eLpNorm_one_le ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_toReal hsc.ne_top]
      refine (eLpNorm_mono_measure h (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hx.2)) le_rfl)).trans ?_
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, hf, hg, smul_eq_mul]
    rw [← mul_integral_rpow_sub_sum (by linarith) (fun k ↦ by linarith [hlam k]), norm_mul,
      Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hre (by linarith)
  refine ⟨∑ k ∈ s, (q * c k / lam k) • f k,
    sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨k, rfl⟩), ?_⟩
  rw [dist_eq_norm]
  calc ‖g - ∑ k ∈ s, (q * c k / lam k) • f k‖ ≤ q * B.toReal :=
        (ContinuousMap.norm_le _ (by positivity)).2 hpt
    _ < q * (ε / q) := by gcongr
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- **Sufficiency for exponents at least `1`.** For distinct exponents `λₖ ≥ 1` with
`∑ₖ 1 / λₖ = ∞`, the span of `1` and the `x ^ λₖ` is dense in `C[0, 1]`. -/
private theorem dense_span_one_rpow_of_one_le {f : ι → C(Icc (0 : ℝ) 1, ℝ)}
    (hf : ∀ k x, f k x = (x : ℝ) ^ lam k) (hinj : Injective lam) (hlam : ∀ k, 1 ≤ lam k)
    (hs : ¬Summable fun k ↦ 1 / lam k) :
    Dense (span ℝ (insert 1 (range f)) : Set C(Icc (0 : ℝ) 1, ℝ)) := by
  set V := span ℝ (insert 1 (range f))
  -- Every polynomial function is in the closure of `V`: monomials of degree at least `1` by the
  -- derivative trick, constants since `1 ∈ V`.
  have hpoly : (polynomialFunctions (Icc (0 : ℝ) 1)).toSubmodule ≤ V.topologicalClosure := by
    rw [polynomialFunctions.eq_adjoin_X, Algebra.adjoin_toSubmodule_le,
      ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
    rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [pow_zero]
      exact V.le_topologicalClosure (subset_span (mem_insert _ _))
    rw [topologicalClosure_coe]
    refine closure_mono (span_mono (Set.subset_insert _ _))
      (mem_closure_span_rpow hf hinj hlam hs hn fun x ↦ ?_)
    simp
  have hdense : Dense (polynomialFunctions (Icc (0 : ℝ) 1) : Set C(Icc (0 : ℝ) 1, ℝ)) :=
    Subalgebra.dense_iff_topologicalClosure_eq_top.2 (polynomialFunctions_closure_eq_top _ _)
  exact (hdense.mono (SetLike.coe_subset_coe.mpr hpoly |>.trans
    (topologicalClosure_coe V).subset)).of_closure

/-- **Uniform approximation gives `L²` approximation.** If the span of `1` and the powers `x ^ λₖ`
is dense in `C[0, 1]`, then every power `x ^ q`, `q ≥ 0`, is an `L²[0, 1]` limit of combinations
of the powers `x ^ λ'ⱼ`, where `λ'` is `λ` extended by the exponent `0` of `1`. -/
private theorem exists_eLpNorm_rpow_sub_lt_of_dense {f : ι → C(Icc (0 : ℝ) 1, ℝ)}
    (hf : ∀ k x, f k x = (x : ℝ) ^ lam k)
    (hd : Dense (span ℝ (insert 1 (range f)) : Set C(Icc (0 : ℝ) 1, ℝ))) {q : ℝ} (hq : 0 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (ι ⊕ Unit), ∃ c : ι ⊕ Unit → ℝ,
      eLpNorm (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ Sum.elim lam (fun _ ↦ 0) k) 2
        (volume.restrict (Icc 0 1)) < ENNReal.ofReal ε := by
  obtain ⟨g, hg⟩ : ∃ g : C(Icc (0 : ℝ) 1, ℝ), ∀ x, g x = (x : ℝ) ^ q :=
    ⟨⟨fun x ↦ (x : ℝ) ^ q, (Real.continuous_rpow_const hq).comp continuous_subtypeVal⟩,
      fun _ ↦ rfl⟩
  obtain ⟨v, hv, hgv⟩ := hd.exists_dist_lt g hε
  obtain ⟨a, z, hz, rfl⟩ := mem_span_insert.1 hv
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  refine ⟨c.support.disjSum (Finset.univ : Finset Unit), Sum.elim c fun _ ↦ a, ?_⟩
  refine (eLpNorm_le_of_ae_bound (C := dist g (a • 1 + c.sum fun i b ↦ b • f i))
    (Measurable.aestronglyMeasurable ?_) ?_).trans_lt ?_
  · fun_prop
  · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx ↦ ?_)
    have hx' : x ^ q - ∑ k ∈ c.support.disjSum (Finset.univ : Finset Unit),
        Sum.elim c (fun _ ↦ a) k * x ^ Sum.elim lam (fun _ ↦ 0) k =
        (g - (a • 1 + c.sum fun i b ↦ b • f i)) ⟨x, hx⟩ := by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, sum_disjSum, Sum.elim_inl,
        Sum.elim_inr, Real.rpow_zero, mul_one, sum_const, Finset.card_singleton, one_smul,
        Finsupp.sum, sub_apply, hg, add_apply, smul_apply, one_apply, smul_eq_mul, sum_apply, hf]
      ring
    rw [hx', dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm _ _
  · rw [measure_univ, ENNReal.one_rpow, one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hgv

/-- **Necessity in the Müntz–Szász theorem.** If the span of the constant `1` and powers
`x ^ λₖ` in `C([0, 1], ℝ)` is dense, then `∑ₖ 1 / λₖ = ∞`. The exponents need not be distinct or
bounded away from `0`; a zero exponent contributes `1 / 0 = 0` to the series. -/
theorem not_summable_one_div_of_dense_span_one_rpow {f : ι → C(Icc (0 : ℝ) 1, ℝ)}
    (hf : ∀ k x, f k x = (x : ℝ) ^ lam k)
    (hd : Dense (span ℝ (insert 1 (range f)) : Set C(Icc (0 : ℝ) 1, ℝ))) :
    ¬Summable fun k ↦ 1 / lam k := by
  intro hsum
  -- Pass to the distinct nonzero exponents `R`, indexed through a section `σ` of `λ`.
  set R : Set ℝ := range lam \ {0}
  set σ : R → ι := fun r ↦ rangeSplitting lam ⟨r, r.property.1⟩
  have hσ r : lam (σ r) = r := apply_rangeSplitting lam _
  have hσinj : Injective σ := fun r r' h ↦ Subtype.ext (by rw [← hσ r, ← hσ r', h])
  have hpos (r : R) : 0 < (r : ℝ) := by
    refine lt_of_le_of_ne ?_ (Ne.symm r.property.2)
    refine Real.nonneg_of_forall_rpow_le (M := ‖f (σ r)‖) fun δ hδ hδ1 ↦ ?_
    simpa only [hf, hσ] using (f (σ r)).apply_le_norm ⟨δ, hδ.le, hδ1⟩
  have hdR : Dense (span ℝ (insert 1 (range (f ∘ σ))) : Set C(Icc (0 : ℝ) 1, ℝ)) := by
    refine hd.mono (span_le.2 ?_)
    rintro _ (rfl | ⟨k, rfl⟩)
    · exact subset_span (mem_insert _ _)
    refine subset_span ?_
    rcases eq_or_ne (lam k) 0 with h | h
    · refine mem_insert_iff.2 (Or.inl (ContinuousMap.ext fun x ↦ ?_))
      simp only [hf, h, Real.rpow_zero, one_apply]
    · refine mem_insert_of_mem _ ⟨⟨lam k, ⟨k, rfl⟩, h⟩, ContinuousMap.ext fun x ↦ ?_⟩
      simp only [comp_apply, hf, hσ]
  have hsumR : Summable fun r : R ↦ 1 / (r : ℝ) := by
    simpa only [comp_def, hσ] using hsum.comp_injective hσinj
  -- A power `x ^ q`, `0 < q < 1`, with `q ∉ R`: only finitely many `r ∈ R` have `r ≤ 1`.
  have hfin : {r : R | ¬1 / (r : ℝ) < 1}.Finite :=
    Filter.eventually_cofinite.mp (hsumR.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨q, ⟨hq0, hq1⟩, hqR⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff (hfin.image (↑))).nonempty
  have hinj : Injective (Sum.elim ((↑) : R → ℝ) fun _ : Unit ↦ (0 : ℝ)) :=
    Subtype.val_injective.sumElim (fun _ _ _ ↦ Subsingleton.elim _ _) fun r _ ↦ (hpos r).ne'
  have hlam' k : -1 / 2 < Sum.elim ((↑) : R → ℝ) (fun _ : Unit ↦ (0 : ℝ)) k := by
    rcases k with r | _ <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [by linarith [hpos r], by norm_num]
  rcases (forall_exists_eLpNorm_rpow_sub_lt_iff (q := q) (by linarith) hlam' hinj).1
      (fun ε hε ↦ by simpa only [comp_apply, hσ] using
        exists_eLpNorm_rpow_sub_lt_of_dense (fun r x ↦ hf (σ r) x) hdR hq0.le hε) with
    ⟨r | _, hr⟩ | hns
  · simp only [Sum.elim_inl] at hr
    refine hqR ⟨r, ?_, hr⟩
    simp only [mem_ofPred_eq, not_lt, hr]
    rw [le_div_iff₀ hq0]
    linarith
  · simp only [Sum.elim_inr] at hr
    linarith
  · refine hns (Summable.sum _ ?_ (Summable.of_finite))
    refine hsumR.of_nonneg_of_le (fun r ↦ ?_) fun r ↦ ?_ <;>
      simp only [comp_apply, Sum.elim_inl] <;> have := hpos r
    · positivity
    rw [div_le_div_iff₀ (by positivity) (hpos r)]
    nlinarith

/-- **The Müntz–Szász theorem in `C[0, 1]`.** For distinct exponents `λₖ ≥ δ > 0`, the span of
the constant `1` and the powers `x ^ λₖ` is dense in `C([0, 1], ℝ)` exactly when
`∑ₖ 1 / λₖ = ∞`. -/
theorem dense_span_one_rpow_iff (hinj : Injective lam) {δ : ℝ} (hδ : 0 < δ)
    (hlam : ∀ k, δ ≤ lam k) :
    Dense (Submodule.span ℝ (insert 1 (Set.range fun k ↦
        (⟨fun x : Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k,
          (Real.continuous_rpow_const (hδ.le.trans (hlam k))).comp continuous_subtypeVal⟩ :
            C(Icc (0 : ℝ) 1, ℝ)))) : Set C(Icc (0 : ℝ) 1, ℝ)) ↔
      ¬Summable fun k ↦ 1 / lam k := by
  refine ⟨not_summable_one_div_of_dense_span_one_rpow fun _ _ ↦ rfl, fun hs ↦ ?_⟩
  -- The exponents `λₖ / δ ≥ 1` satisfy the divergence condition, so their powers span a dense
  -- subspace.
  have hlam' k : 1 ≤ lam k / δ := (one_le_div hδ).2 (hlam k)
  set f' : ι → C(Icc (0 : ℝ) 1, ℝ) := fun k ↦ ⟨fun x ↦ (x : ℝ) ^ (lam k / δ),
    (Real.continuous_rpow_const (zero_le_one.trans (hlam' k))).comp continuous_subtypeVal⟩
  have hd := dense_span_one_rpow_of_one_le (f := f') (fun _ _ ↦ rfl)
    (fun a b h ↦ hinj (by simpa only [div_left_inj₀ hδ.ne'] using h)) hlam' fun h ↦ hs <|
      (summable_mul_left_iff hδ.ne').1 (h.congr fun k ↦ by rw [one_div_div, mul_one_div])
  -- The substitution `x = t ^ (1 / δ)`: precomposition `T` with `h x = x ^ δ` is a surjective
  -- continuous linear map of `C[0, 1]` that fixes `1` and maps `x ^ (λₖ / δ)` to `x ^ λₖ`.
  have hpow {r : ℝ} (hr : 0 < r) : ∃ h : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1),
      ∀ x, (h x : ℝ) = (x : ℝ) ^ r :=
    ⟨⟨fun x ↦ ⟨(x : ℝ) ^ r, Real.rpow_nonneg x.property.1 r,
      Real.rpow_le_one x.property.1 x.property.2 hr.le⟩,
      ((Real.continuous_rpow_const hr.le).comp continuous_subtypeVal).subtype_mk _⟩,
      fun _ ↦ rfl⟩
  obtain ⟨h, hh⟩ := hpow hδ
  obtain ⟨h', hh'⟩ := hpow (inv_pos.2 hδ)
  set T := (ContinuousMap.compRightAlgHom ℝ ℝ h).toLinearMap
  have hT : ∀ F, T F = F.comp h := fun F ↦ by
    simp only [T, AlgHom.toLinearMap_apply, ContinuousMap.compRightAlgHom_apply]
  have hsurj : Surjective T := fun F ↦ ⟨F.comp h', by
    rw [hT, ContinuousMap.comp_assoc]
    convert F.comp_id
    ext x
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, hh, hh']
    exact Real.rpow_rpow_inv x.property.1 hδ.ne'⟩
  have himage : T '' (insert 1 (range f')) = insert 1 (range fun k ↦
      (⟨fun x : Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ lam k,
        (Real.continuous_rpow_const (hδ.le.trans (hlam k))).comp continuous_subtypeVal⟩ :
          C(Icc (0 : ℝ) 1, ℝ))) := by
    rw [image_insert_eq, ← range_comp, hT, ContinuousMap.one_comp]
    congr
    ext k x
    simp only [comp_apply, hT, ContinuousMap.comp_apply, hh, f', ContinuousMap.coe_mk]
    rw [← Real.rpow_mul x.property.1, mul_div_cancel₀ _ hδ.ne']
  have := hsurj.denseRange.dense_image (ContinuousMap.compRightAlgHom_continuous ℝ ℝ h) hd
  rwa [← map_coe, map_span, himage] at this

end TauCeti
