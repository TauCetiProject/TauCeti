/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Approximation.Muntz.FullL2
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.Rpow.Sum
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Topology.TietzeExtension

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
* `TauCeti.exists_forall_abs_sub_sum_rpow_lt`: if `λₖ ≥ δ > 0` are distinct and `∑ₖ 1 / λₖ = ∞`,
  the powers `x ^ λₖ` alone approximate every continuous function that vanishes at `0`.
* `TauCeti.mem_closure_span_rpow_of_toLp_mem_closure_span`: approximation of `t ^ (q - 1)` by the
  `t ^ (λₖ - 1)` in `Lᵖ[0, 1]`, `1 ≤ p`, gives uniform approximation of `x ^ q` by the `x ^ λₖ`.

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

/-- **The derivative trick.** If `t ^ (q - 1)` is in the closed span of the `t ^ (λₖ - 1)` in
`Lᵖ[0, 1]`, `1 ≤ p`, then `x ^ q` is a uniform limit on `[0, 1]` of combinations of the
`x ^ λₖ`. -/
theorem mem_closure_span_rpow_of_toLp_mem_closure_span {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ}
    {f : ι → C(Icc (0 : ℝ) 1, ℝ)} (hf : ∀ k x, f k x = (x : ℝ) ^ lam k)
    {g : C(Icc (0 : ℝ) 1, ℝ)} (hg : ∀ x, g x = (x : ℝ) ^ q)
    (hlam : ∀ k, MemLp (fun t : ℝ ↦ t ^ (lam k - 1)) p (volume.restrict (Icc 0 1)))
    (hq : MemLp (fun t : ℝ ↦ t ^ (q - 1)) p (volume.restrict (Icc 0 1)))
    (hmem : hq.toLp _ ∈ closure (span ℝ (range fun k ↦ (hlam k).toLp _) :
      Set (Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))))) :
    g ∈ closure (span ℝ (range f) : Set C(Icc (0 : ℝ) 1, ℝ)) := by
  have hp : 1 ≤ p := Fact.out
  have hpos {r : ℝ} (hr : MemLp (fun t : ℝ ↦ t ^ (r - 1)) p (volume.restrict (Icc 0 1))) :
      0 < r := by
    have h1 := (memLp_rpow_restrict_Icc_iff one_pos ENNReal.one_ne_top).1 (hr.mono_exponent hp)
    rw [ENNReal.toReal_one] at h1
    linarith
  have hq0 := hpos hq
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨s, c, hsc⟩ := (Lp.forall_exists_eLpNorm_sub_lt_iff_mem_closure_span hq hlam).2 hmem
    (ε / q) (by positivity)
  simp only [smul_eq_mul] at hsc
  set h : ℝ → ℝ := fun t ↦ t ^ (q - 1) - ∑ k ∈ s, c k * t ^ (lam k - 1)
  set B := eLpNorm h p (volume.restrict (Icc 0 1))
  have hB : B.toReal < ε / q := ENNReal.toReal_lt_of_lt_ofReal hsc
  -- Pointwise, `|g x - v x| = q |∫ h|` over `[0, x]`, which is at most `q ‖h‖₁ ≤ q ‖h‖ₚ`.
  have hpt (x : Icc (0 : ℝ) 1) :
      ‖(g - ∑ k ∈ s, (q * c k / lam k) • f k) x‖ ≤ q * B.toReal := by
    have hx := x.property
    have hre : ‖∫ t in (0 : ℝ)..x, h t‖ ≤ B.toReal := by
      rw [intervalIntegral.integral_of_le hx.1]
      apply TauCeti.MeasureTheory.norm_integral_le_of_eLpNorm_one_le ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_toReal hsc.ne_top]
      refine (eLpNorm_mono_measure h (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hx.2)) le_rfl)).trans ?_
      exact eLpNorm_le_eLpNorm_of_exponent_le hp
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, hf, hg, smul_eq_mul]
    rw [← mul_integral_rpow_sub_sum hq0 s (fun k _ ↦ hpos (hlam k)), norm_mul,
      Real.norm_of_nonneg hq0.le]
    exact mul_le_mul_of_nonneg_left hre hq0.le
  refine ⟨∑ k ∈ s, (q * c k / lam k) • f k,
    sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨k, rfl⟩), ?_⟩
  rw [dist_eq_norm]
  calc ‖g - ∑ k ∈ s, (q * c k / lam k) • f k‖ ≤ q * B.toReal :=
        (ContinuousMap.norm_le _ (by positivity)).2 hpt
    _ < q * (ε / q) := by gcongr
    _ = ε := mul_div_cancel₀ _ hq0.ne'

/-- **Sufficiency for exponents at least `1`.** For distinct exponents `λₖ ≥ 1` with
`∑ₖ 1 / λₖ = ∞`, the span of `1` and the `x ^ λₖ` is dense in `C[0, 1]`. -/
private theorem dense_span_one_rpow_of_one_le {f : ι → C(Icc (0 : ℝ) 1, ℝ)}
    (hf : ∀ k x, f k x = (x : ℝ) ^ lam k) (hinj : Injective lam) (hlam : ∀ k, 1 ≤ lam k)
    (hs : ¬Summable fun k ↦ 1 / lam k) :
    Dense (span ℝ (insert 1 (range f)) : Set C(Icc (0 : ℝ) 1, ℝ)) := by
  refine ContinuousMap.dense_span_insert_one_of_forall_pow_mem_closure
    (φ := ⟨Subtype.val, continuous_subtypeVal⟩) (.all _) Subtype.val_injective fun n hn ↦ ?_
  have hq : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)
  have hmem {r : ℝ} (hr : 1 ≤ r) :
      MemLp (fun t : ℝ ↦ t ^ (r - 1)) 2 (volume.restrict (Icc 0 1)) :=
    (memLp_rpow_restrict_Icc_iff one_pos ENNReal.ofNat_ne_top).2
      (by rw [ENNReal.toReal_ofNat]; linarith)
  refine mem_closure_span_rpow_of_toLp_mem_closure_span (q := n) hf (fun x ↦ by simp)
    (fun k ↦ hmem (hlam k)) (hmem hq) <|
      (Lp.forall_exists_eLpNorm_sub_lt_iff_mem_closure_span _ _).1 ?_
  simp only [smul_eq_mul]
  refine (forall_exists_eLpNorm_rpow_sub_lt_iff (lam := fun k ↦ lam k - 1) (by linarith)
    (fun k ↦ by linarith [hlam k]) (fun a b h ↦ hinj (by simpa using h))).2 (Or.inr fun h ↦ hs ?_)
  -- With `aₖ = 2 (λₖ - 1) + 1 ≥ 1`, both series are comparable with `∑ₖ 1 / aₖ`.
  have h1 := (summable_div_sq_add_one_iff (a := fun k ↦ 2 * (lam k - 1) + 1) zero_lt_one
    (fun k ↦ by linarith [hlam k])).mp h
  refine (h1.mul_left 2).of_nonneg_of_le (fun k ↦ ?_) fun k ↦ ?_ <;>
    have := hlam k
  · positivity
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by linarith)]
  linarith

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
  let F := Sum.elim f (fun _ : Unit ↦ 1)
  have hF : range F = insert 1 (range f) := by
    unfold F
    rw [Set.Sum.elim_range, Set.range_const, Set.union_singleton]
  rw [← hF] at hv
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  refine ⟨c.support, c, ?_⟩
  refine (eLpNorm_le_of_ae_bound (C := dist g (c.sum fun i b ↦ b • F i))
    (Measurable.aestronglyMeasurable ?_) ?_).trans_lt ?_
  · fun_prop
  · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx ↦ ?_)
    have hFx (k) : F k ⟨x, hx⟩ = x ^ Sum.elim lam (fun _ ↦ 0) k := by
      cases k <;> simp [F, hf]
    have hx' : x ^ q - ∑ k ∈ c.support, c k * x ^ Sum.elim lam (fun _ ↦ 0) k =
        (g - c.sum fun i b ↦ b • F i) ⟨x, hx⟩ := by
      simp only [Finsupp.sum, sub_apply, hg, sum_apply, smul_apply, smul_eq_mul, hFx]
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
  obtain ⟨h, hh⟩ : ∃ h : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1),
      ∀ x, (h x : ℝ) = (x : ℝ) ^ δ :=
    ⟨⟨fun x ↦ ⟨(x : ℝ) ^ δ, Real.rpow_nonneg x.property.1 δ,
      Real.rpow_le_one x.property.1 x.property.2 hδ.le⟩,
      ((Real.continuous_rpow_const hδ.le).comp continuous_subtypeVal).subtype_mk _⟩,
      fun _ ↦ rfl⟩
  have hinjh : Injective h := by
    intro x y he
    apply Subtype.ext
    rw [← Real.rpow_left_inj x.property.1 y.property.1 hδ.ne', ← hh, ← hh, he]
  set T := (ContinuousMap.compRightAlgHom ℝ ℝ h).toLinearMap
  have hT : ∀ F, T F = F.comp h := fun F ↦ by
    simp only [T, AlgHom.toLinearMap_apply, ContinuousMap.compRightAlgHom_apply]
  have hsurj : Surjective T :=
    ContinuousMap.surjective_compRightAlgHom_of_isClosedEmbedding ℝ
      (h.continuous.isClosedEmbedding hinjh)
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

/-- For distinct exponents `λₖ ≥ δ > 0` with `∑ₖ 1 / λₖ = ∞`, every continuous function on `[0, 1]`
that vanishes at `0` is a uniform limit of finite combinations of the powers `x ^ λₖ` alone,
without the constant `1`. -/
theorem exists_forall_abs_sub_sum_rpow_lt (hinj : Injective lam) {δ : ℝ} (hδ : 0 < δ)
    (hlam : ∀ k, δ ≤ lam k) (hs : ¬Summable fun k ↦ 1 / lam k) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (h0 : g 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∃ c : ι → ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |g x - ∑ k ∈ s, c k * x ^ lam k| < ε := by
  obtain ⟨v, hv, hgv⟩ := ((dense_span_one_rpow_iff hinj hδ hlam).2 hs).exists_dist_lt
    ⟨(Set.Icc 0 1).domRestrict g, hg.domRestrict⟩ (half_pos hε)
  obtain ⟨a, z, hz, rfl⟩ := mem_span_insert.1 hv
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  have hx (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      |g x - (a + ∑ k ∈ c.support, c k * x ^ lam k)| < ε / 2 := by
    simpa [Real.dist_eq, Finsupp.sum] using
      (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : Icc (0 : ℝ) 1)).trans_lt hgv
  -- At `x = 0` all powers and `g` vanish, so `|a| < ε / 2`.
  have ha : |a| < ε / 2 := by
    simpa [h0, Real.zero_rpow (hδ.trans_le (hlam _)).ne'] using hx 0 (by simp)
  refine ⟨c.support, c, fun x hx' ↦ ?_⟩
  calc |g x - ∑ k ∈ c.support, c k * x ^ lam k|
      = |g x - (a + ∑ k ∈ c.support, c k * x ^ lam k) + a| := by congr 1; ring
    _ ≤ |g x - (a + ∑ k ∈ c.support, c k * x ^ lam k)| + |a| := abs_add_le _ _
    _ < ε := by linarith [hx x hx']

end TauCeti
