/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Local.W1p
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The Sobolev embedding for the local class `W^{1,p}_loc` in every dimension

Let `E` be a real inner product space of finite dimension `d`, let `Ω ⊆ E` be open and let `F` be a
finite-dimensional real normed space. For exponents `1 ≤ p ≤ q < ∞` with `1/p - 1/q ≤ 1/d`, a map
`u ∈ W^{1,p}_loc(Ω; F)` (`TauCeti.MemW1pLoc`) is locally `L^q` on `Ω`. The critical exponent
`1/q = 1/p - 1/d` is allowed; in particular `W^{1,d/2}_loc ⊆ L^d_loc`, which makes the
curvature of a critical connection locally `L^{d/2}`.

The real-valued case is the interior Sobolev inequality for `TauCeti.W1p`
(`TauCeti.W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le`), and the vector-valued one follows in a
basis of `F`. In dimension two, `TauCeti.Analysis.Sobolev.Local.SobolevEmbedding` has estimates for
these embeddings and the classes of higher order.

## Main results

* `TauCeti.MemW1pLoc.memLpLoc_of_inv_sub_inv_le`: the embedding `W^{1,p}_loc ⊆ L^q_loc`.
* `TauCeti.MemW1pLoc.memLpLoc_finrank`: the case `W^{1,d/2}_loc ⊆ L^d_loc`.
* `TauCeti.exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p`: a bound for the values of the real
  space `TauCeti.W1p` in `L^t(V)`, `1 ≤ t ≤ ∞`, passes to vector-valued functions with a weak
  derivative.
* `TauCeti.exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm`: the inequality behind the embedding,
  `‖u‖_{L^q(V)} ≤ C (‖u‖_{L^p(Ω)} + ‖Du‖_{L^p(Ω)})` for `V` relatively compact in `Ω`.
* `TauCeti.exists_eLpNorm_finrank_le_mul_eLpNorm_add_eLpNorm`: its case `p = d/2`, `q = d`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.1, Theorem 2.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private theorem MemW1pLoc.memLpLoc_real_of_inv_sub_inv_le {u : E → ℝ} {p q : ℝ≥0}
    (hu : MemW1pLoc p Ω u μ) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹) : MemLpLoc q Ω u μ := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  obtain ⟨D, hD, -⟩ := hu.exists_hasWeakFDerivOn
  refine memLpLoc_iff.2 fun K hKΩ hK => ?_
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  obtain ⟨v, hv, -⟩ := hu.exists_w1p hD hWc hWΩ
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le (μ := μ) (Ω := W) hpq hgap
    (hK.isClosed.closure_eq.symm ▸ hK) (hK.isClosed.closure_eq.symm ▸ hKW)
  have hvK := ae_restrict_of_ae_restrict_of_subset hKW hv
  exact (memLp_congr_ae hvK).1 ((memLp_iff_eLpNorm_of_ne_zero
    (by exact_mod_cast (zero_lt_one.trans_le (hp.trans hpq)).ne')).2
      ((hC v).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)))

/-- **The Sobolev embedding `W^{1,p}_loc ⊆ L^q_loc`** in dimension `d`, for `1 ≤ p ≤ q < ∞` and
`1/p - 1/q ≤ 1/d`. This includes the critical exponent `1/q = 1/p - 1/d`. -/
theorem MemW1pLoc.memLpLoc_of_inv_sub_inv_le [FiniteDimensional ℝ F] {u : E → F} {p q : ℝ≥0}
    (hu : MemW1pLoc p Ω u μ) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹) : MemLpLoc q Ω u μ := by
  let b := Module.finBasis ℝ F
  refine b.equivFunL.comp_memLpLoc_iff.1 (memLpLoc_iff.2 fun K hKΩ hK => ?_)
  exact MemLp.of_eval fun i =>
    memLpLoc_iff.1 ((b.memW1pLoc_iff.1 hu i).memLpLoc_real_of_inv_sub_inv_le hp hpq hgap) K hKΩ hK

/-- **The critical embedding `W^{1,d/2}_loc ⊆ L^d_loc`** in dimension `d`. For `d ≤ 1` it only says
that a map with a weak derivative is locally integrable. -/
theorem MemW1pLoc.memLpLoc_finrank [FiniteDimensional ℝ F] {u : E → F}
    (hu : MemW1pLoc (finrank ℝ E / 2) Ω u μ) : MemLpLoc (finrank ℝ E) Ω u μ := by
  rcases lt_or_ge (finrank ℝ E) 2 with hd | hd
  · have h1 : MemLpLoc 1 Ω u μ :=
      let ⟨_, hD, _⟩ := hu.exists_hasWeakFDerivOn
      (memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed).2 hD.locallyIntegrableOn
    exact h1.mono_exponent (by exact_mod_cast Nat.lt_succ_iff.1 hd)
  have hp : ((finrank ℝ E : ℝ≥0∞) / 2) = ((finrank ℝ E / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div two_ne_zero]; norm_num
  have hd' : (2 : ℝ≥0) ≤ finrank ℝ E := by exact_mod_cast hd
  have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by positivity
  rw [hp] at hu
  have h := hu.memLpLoc_of_inv_sub_inv_le (q := finrank ℝ E)
    ((one_le_div₀ two_pos).2 hd') (half_le_self zero_le) (by push_cast; field_simp; norm_num)
  exact_mod_cast h

/-! ### Estimates -/

/-- Let `V ⊆ Ω`. A bound for the values of `W1p μ Ω p` in `L^t(V)` passes to every real function `u`
with weak derivative `D` on `Ω`. -/
private theorem exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_real_of_w1p {p t : ℝ≥0∞}
    [Fact (1 ≤ p)] {V : Set E} (hVΩ : V ⊆ Ω)
    (hW1p : ∃ C : ℝ≥0, ∀ v : W1p μ Ω p, eLpNorm (W1p.value v) t (μ.restrict V) ≤ C * ‖v‖ₑ) :
    ∃ C : ℝ≥0, ∀ {u : E → ℝ} {D : E → E →L[ℝ] ℝ}, HasWeakFDerivOn μ Ω u D →
      eLpNorm u t (μ.restrict V) ≤
        C * (eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨C, hC⟩ := hW1p
  -- `C + 1` is nonzero, so that it absorbs an infinite right-hand side: `0 * ∞ = 0` in `ℝ≥0∞`.
  refine ⟨C + 1, fun {u D} h => ?_⟩
  by_cases hfin : eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω) = ∞
  · rw [hfin, ENNReal.mul_top (by simp)]
    exact le_top
  obtain ⟨hu, hD⟩ := ENNReal.add_ne_top.1 hfin
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    ((memLp_iff_eLpNorm_of_ne_zero hp0).2 hu.lt_top)
    ((memLp_iff_eLpNorm_of_ne_zero hp0).2 hD.lt_top) h
  calc eLpNorm u t (μ.restrict V)
      = eLpNorm (W1p.value v) t (μ.restrict V) := eLpNorm_congr_ae
        (ae_restrict_of_ae_restrict_of_subset hVΩ hv.symm)
    _ ≤ C * ‖v‖ₑ := hC v
    _ ≤ (C + 1 : ℝ≥0) * (eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)) := by
        gcongr
        · exact le_self_add
        · exact W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hv hg

/-- **Local estimates for `W1p` pass to vector-valued functions with a weak derivative.** Let
`V ⊆ Ω` and `1 ≤ t ≤ ∞`. If the values of the real Sobolev space `W1p μ Ω p` are bounded in `L^t(V)`
by a multiple of their norm, then `‖u‖_{L^t(V)} ≤ C (‖u‖_{L^p(Ω)} + ‖D‖_{L^p(Ω)})` for every
`u : E → F` with weak derivative `D` on `Ω`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p [FiniteDimensional ℝ F] {p t : ℝ≥0∞}
    [Fact (1 ≤ p)] (ht : 1 ≤ t) {V : Set E} (hVΩ : V ⊆ Ω)
    (hW1p : ∃ C : ℝ≥0, ∀ v : W1p μ Ω p, eLpNorm (W1p.value v) t (μ.restrict V) ≤ C * ‖v‖ₑ) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {D : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u D →
      eLpNorm u t (μ.restrict V) ≤
        C * (eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_real_of_w1p hVΩ hW1p
  let b := Module.finBasis ℝ F
  let ℓ : Fin (finrank ℝ F) → F →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  let A : Fin (finrank ℝ F) → ℝ →L[ℝ] F := fun i => (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  refine ⟨∑ i, ‖A i‖₊ * C * ‖ℓ i‖₊, fun {u D} h => ?_⟩
  set N := eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)
  have hsum : u = ∑ i, fun x => A i (ℓ i (u x)) := by
    funext x
    simp [A, ℓ]
  have hℓ (i) : eLpNorm (fun x => ℓ i (u x)) p (μ.restrict Ω) +
      eLpNorm (fun x => (ℓ i).comp (D x)) p (μ.restrict Ω) ≤ ‖ℓ i‖ₑ * N := by
    rw [mul_add]
    refine add_le_add (ℓ i).eLpNorm_comp_le ?_
    refine ((ContinuousLinearMap.compL ℝ E F ℝ (ℓ i)).eLpNorm_comp_le (u := D)).trans ?_
    gcongr
    rw [eNorm_le_iff_norm_le]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T =>
      ContinuousLinearMap.opNorm_comp_le _ _
  calc eLpNorm u t (μ.restrict V)
      = eLpNorm (∑ i, fun x => A i (ℓ i (u x))) t (μ.restrict V) := by rw [← hsum]
    _ ≤ ∑ i, eLpNorm (fun x => A i (ℓ i (u x))) t (μ.restrict V) :=
        eLpNorm_sum_le ht
    _ ≤ ∑ i, ‖A i‖ₑ * (C * (‖ℓ i‖ₑ * N)) := by
        gcongr with i
        exact (A i).eLpNorm_comp_le.trans
          (by gcongr; exact (hC (h.clm_comp (ℓ i))).trans (by gcongr; exact hℓ i))
    _ = (∑ i, ‖A i‖₊ * C * ‖ℓ i‖₊ : ℝ≥0) * N := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [eNorm_eq_nnNorm]
        ring

/-- **The local Sobolev inequality.** In dimension `d`, let `1 ≤ p < ∞` and `q < ∞` with
`1/p - 1/q ≤ 1/d`, and let `V` have compact closure inside the open set `Ω`. There is a constant
`C` such that `‖u‖_{L^q(V)} ≤ C (‖u‖_{L^p(Ω)} + ‖D‖_{L^p(Ω)})` for every `u : E → F` with weak
derivative `D` on `Ω`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm [FiniteDimensional ℝ F] {p q : ℝ≥0}
    (hp : 1 ≤ p) (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹) {V : Set E}
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {D : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u D →
      eLpNorm u q (μ.restrict V) ≤
        C * (eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)) := by
  rcases le_total p q with hpq | hqp
  · have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
    exact exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p (by exact_mod_cast hp.trans hpq)
      (subset_closure.trans hVΩ) (W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le hpq hgap hVc hVΩ)
  -- For `q ≤ p` this is Hölder's inequality, as `V` has finite measure.
  have : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure hVc.measure_ne_top)
  obtain ⟨c, hc⟩ := exists_eLpNorm_le_mul_eLpNorm_of_le (μ := μ.restrict V) (E := F)
    (ENNReal.coe_le_coe.2 hqp)
  refine ⟨c, fun {u D} _ => (hc u).trans ?_⟩
  gcongr
  exact (eLpNorm_mono_measure u
    (Measure.restrict_mono_set μ (subset_closure.trans hVΩ))).trans le_self_add

/-- **The critical local Sobolev inequality.** In dimension `d ≥ 2`, let `V` have compact closure
inside the open set `Ω`. There is a constant `C` such that
`‖u‖_{L^d(V)} ≤ C (‖u‖_{L^{d/2}(Ω)} + ‖D‖_{L^{d/2}(Ω)})` for every `u : E → F` with weak derivative
`D` on `Ω`. -/
theorem exists_eLpNorm_finrank_le_mul_eLpNorm_add_eLpNorm [FiniteDimensional ℝ F]
    (hd : 2 ≤ finrank ℝ E) {V : Set E} (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {D : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u D →
      eLpNorm u (finrank ℝ E) (μ.restrict V) ≤ C * (eLpNorm u (finrank ℝ E / 2) (μ.restrict Ω) +
        eLpNorm D (finrank ℝ E / 2) (μ.restrict Ω)) := by
  have hp : ((finrank ℝ E : ℝ≥0∞) / 2) = ((finrank ℝ E / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div two_ne_zero]; norm_num
  have hd' : (2 : ℝ≥0) ≤ finrank ℝ E := by exact_mod_cast hd
  have _ : (finrank ℝ E : ℝ) ≠ 0 := by positivity
  rw [hp]
  exact_mod_cast exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm (F := F) (μ := μ) (q := finrank ℝ E)
    ((one_le_div₀ two_pos).2 hd') (by push_cast; field_simp; norm_num)
    hVc hVΩ

end TauCeti
