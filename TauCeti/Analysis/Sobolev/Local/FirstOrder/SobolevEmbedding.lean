/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import TauCeti.Topology.Sets.Opens

/-!
# The Sobolev embedding for the local class `W^{1,p}_loc` in every dimension

Let `E` be a real inner product space of finite dimension `d`, let `Ω ⊆ E` be open and let `F` be a
finite-dimensional real normed space. For exponents `1 ≤ p ≤ q < ∞` with `1/p - 1/q ≤ 1/d`, a map
`u ∈ W^{1,p}_loc(Ω; F)` (`TauCeti.MemW1pLoc`) is locally `L^q` on `Ω`. The critical exponent
`1/q = 1/p - 1/d` is allowed; in particular `W^{1,d/2}_loc ⊆ L^d_loc`, which makes the
curvature of a critical connection locally `L^{d/2}`.

The embedding follows from the inequality `‖u‖_{L^q(V)} ≤ C (‖u‖_{L^p(Ω)} + ‖Du‖_{L^p(Ω)})` for `V`
relatively compact in `Ω`. For real values this is the interior Sobolev inequality for `TauCeti.W1p`
(`TauCeti.W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le`), and the vector-valued case follows in a
basis of `F`. In dimension two, `TauCeti.Analysis.Sobolev.Local.SobolevEmbedding` has estimates in
terms of the norm `TauCeti.eLpNormWkp`, also for the classes of higher order.

## Main results

* `TauCeti.MemW1pLoc.memLpLoc_of_inv_sub_inv_le`: the embedding `W^{1,p}_loc ⊆ L^q_loc`.
* `TauCeti.MemW1pLoc.memLpLoc_finrank_div_sub_one`: the critical cases
  `W^{1,d/k}_loc ⊆ L^{d/(k-1)}_loc`, `1 < k ≤ d`.
* `TauCeti.MemW1pLoc.memLpLoc_finrank`: the case `W^{1,d/2}_loc ⊆ L^d_loc`.
* `TauCeti.exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm`: the inequality behind the embedding,
  `‖u‖_{L^q(V)} ≤ C (‖u‖_{L^p(Ω)} + ‖Du‖_{L^p(Ω)})` for `V` relatively compact in `Ω`.
* `TauCeti.exists_eLpNorm_finrank_le_mul_eLpNorm_add_eLpNorm`: its case `p = d/2`, `q = d`.
* `TauCeti.exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p`: a local `L^t` estimate for the values
  of `TauCeti.W1p`, `1 ≤ t ≤ ∞`, gives the same estimate for vector-valued functions with a weak
  derivative. `TauCeti.exists_forall_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p` has a constant
  which is uniform in the domain.
* `TauCeti.MemW1pLoc.exists_holderTriple_memLpLoc`: for `p > 1` and `d ≥ 2`, a map in `W^{1,p}_loc`
  can be multiplied with functions in `L^d_loc`, with product in `L^r_loc` for some `r > 1`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.1, Theorem 2.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-! ### Estimates -/

section OpensMeasurableSpace

variable [OpensMeasurableSpace E]

/-- Let `V ⊆ Ω`. A bound for the values of `W1p μ Ω p` in `L^t(V)` passes to every real function `u`
with weak derivative `D` on `Ω`. -/
private theorem eLpNorm_le_mul_eLpNorm_add_eLpNorm_real_of_w1p {p t : ℝ≥0∞}
    [Fact (1 ≤ p)] {V : Set E} (hVΩ : V ⊆ Ω) {C : ℝ≥0}
    (hC : ∀ v : W1p μ Ω p, eLpNorm (W1p.value v) t (μ.restrict V) ≤ C * ‖v‖ₑ)
    {u : E → ℝ} {D : E → E →L[ℝ] ℝ} (h : HasWeakFDerivOn μ Ω u D) :
    eLpNorm u t (μ.restrict V) ≤
      (C + 1 : ℝ≥0) * (eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  -- `C + 1` is nonzero, so that it absorbs an infinite right-hand side: `0 * ∞ = 0` in `ℝ≥0∞`.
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

variable (μ F) in
/-- **Local estimates for `W1p` pass to vector-valued functions, uniformly in the domain.** There is
a constant `K`, independent of `Ω`, `V`, `p`, `t` and `C`, with the following property. Let `V ⊆ Ω`
and `1 ≤ t ≤ ∞`. If `‖v‖_{L^t(V)} ≤ C ‖v‖` for all `v` in the real Sobolev space `W1p μ Ω p`, then
`‖u‖_{L^t(V)} ≤ K (C + 1) (‖u‖_{L^p(Ω)} + ‖D‖_{L^p(Ω)})` for every `u : E → F` with weak derivative
`D` on `Ω`. -/
theorem exists_forall_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p [FiniteDimensional ℝ F] :
    ∃ K : ℝ≥0, ∀ {Ω : Opens E} {p t : ℝ≥0∞} [Fact (1 ≤ p)], 1 ≤ t → ∀ {V : Set E}, V ⊆ Ω →
      ∀ {C : ℝ≥0}, (∀ v : W1p μ Ω p, eLpNorm (W1p.value v) t (μ.restrict V) ≤ C * ‖v‖ₑ) →
        ∀ {u : E → F} {D : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u D →
          eLpNorm u t (μ.restrict V) ≤
            (K * (C + 1) : ℝ≥0) * (eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)) := by
  let b := Module.finBasis ℝ F
  let ℓ : Fin (finrank ℝ F) → F →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, ‖b i‖₊ * ‖ℓ i‖₊, fun {Ω p t _} ht {V} hVΩ {C} hC {u D} h => ?_⟩
  set N := eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)
  have hu : AEStronglyMeasurable u (μ.restrict V) :=
    h.locallyIntegrableOn.aestronglyMeasurable.mono_measure (Measure.restrict_mono hVΩ le_rfl)
  have hℓ (i) : eLpNorm (fun x => ℓ i (u x)) p (μ.restrict Ω) +
      eLpNorm (fun x => (ℓ i).comp (D x)) p (μ.restrict Ω) ≤ ‖ℓ i‖ₑ * N := by
    rw [mul_add]
    refine add_le_add (ℓ i).eLpNorm_comp_le ?_
    refine ((ContinuousLinearMap.compL ℝ E F ℝ (ℓ i)).eLpNorm_comp_le (u := D)).trans ?_
    gcongr
    rw [eNorm_le_iff_norm_le]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T =>
      ContinuousLinearMap.opNorm_comp_le _ _
  have : Fact (1 ≤ t) := ⟨ht⟩
  calc eLpNorm u t (μ.restrict V)
      ≤ ∑ i, ‖b i‖ₑ * eLpNorm (fun x => ℓ i (u x)) t (μ.restrict V) :=
        b.eLpNorm_le_sum_enorm_mul_eLpNorm_coord hu
    _ ≤ ∑ i, ‖b i‖ₑ * ((C + 1 : ℝ≥0) * (‖ℓ i‖ₑ * N)) := by
        gcongr with i
        exact (eLpNorm_le_mul_eLpNorm_add_eLpNorm_real_of_w1p hVΩ hC (h.clm_comp (ℓ i))).trans
          (by gcongr; exact hℓ i)
    _ = ((∑ i, ‖b i‖₊ * ‖ℓ i‖₊) * (C + 1) : ℝ≥0) * N := by
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [eNorm_eq_nnNorm]
        ring

/-- **Local estimates for `W1p` pass to vector-valued functions with a weak derivative.** Let
`V ⊆ Ω` and `1 ≤ t ≤ ∞`. If the values of the real Sobolev space `W1p μ Ω p` are bounded in `L^t(V)`
by a multiple of their norm, then `‖u‖_{L^t(V)} ≤ C (‖u‖_{L^p(Ω)} + ‖D‖_{L^p(Ω)})` for every
`u : E → F` with weak derivative `D` on `Ω`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p [FiniteDimensional ℝ F]
    {p t : ℝ≥0∞} [Fact (1 ≤ p)] (ht : 1 ≤ t) {V : Set E} (hVΩ : V ⊆ Ω)
    (hW1p : ∃ C : ℝ≥0, ∀ v : W1p μ Ω p, eLpNorm (W1p.value v) t (μ.restrict V) ≤ C * ‖v‖ₑ) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {D : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u D →
      eLpNorm u t (μ.restrict V) ≤
        C * (eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)) := by
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p F μ
  obtain ⟨C, hC⟩ := hW1p
  exact ⟨K * (C + 1), hK ht hVΩ hC⟩

end OpensMeasurableSpace

variable [BorelSpace E]

/-- **The local Sobolev inequality.** In dimension `d`, let `1 ≤ p ≤ q < ∞` with
`1/p - 1/q ≤ 1/d`, and let `V` have compact closure inside the open set `Ω`. There is a constant
`C` such that `‖u‖_{L^q(V)} ≤ C (‖u‖_{L^p(Ω)} + ‖D‖_{L^p(Ω)})` for every `u : E → F` with weak
derivative `D` on `Ω`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm [FiniteDimensional ℝ F] {p q : ℝ≥0}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹) {V : Set E}
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {D : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u D →
      eLpNorm u q (μ.restrict V) ≤
        C * (eLpNorm u p (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω)) := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  exact exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_w1p (by exact_mod_cast hp.trans hpq)
    (subset_closure.trans hVΩ) (W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le hpq hgap hVc hVΩ)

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
    ((one_le_div₀ two_pos).2 hd') (half_le_self zero_le) (by push_cast; field_simp; norm_num)
    hVc hVΩ

/-! ### Embeddings -/

/-- **The Sobolev embedding `W^{1,p}_loc ⊆ L^q_loc`** in dimension `d`, for `1 ≤ p ≤ q < ∞` and
`1/p - 1/q ≤ 1/d`. This includes the critical exponent `1/q = 1/p - 1/d`. -/
theorem MemW1pLoc.memLpLoc_of_inv_sub_inv_le [FiniteDimensional ℝ F] {u : E → F} {p q : ℝ≥0}
    (hu : MemW1pLoc p Ω u μ) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹) : MemLpLoc q Ω u μ := by
  obtain ⟨D, hD, hDp⟩ := hu.exists_hasWeakFDerivOn
  refine memLpLoc_iff.2 fun K hKΩ hK => ?_
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  have hKc : closure K = K := hK.isClosed.closure_eq
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm (F := F) (μ := μ) (Ω := W) (V := K)
    hp hpq hgap (by rwa [hKc]) (by rwa [hKc])
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
  refine memLp_iff_eLpNorm_of_isFiniteMeasure.2 <|
    (hC (hD.mono (subset_closure.trans hWΩ))).trans_lt <| ENNReal.mul_lt_top ENNReal.coe_lt_top <|
      ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · exact (hu.memLpLoc.memLp_restrict_of_isCompact_closure hWc hWΩ).eLpNorm_lt_top
  · exact (hDp.memLp_restrict_of_isCompact_closure hWc hWΩ).eLpNorm_lt_top

/-- **The critical embeddings `W^{1,d/k}_loc ⊆ L^{d/(k-1)}_loc`** in dimension `d`, for
`1 < k ≤ d`. -/
theorem MemW1pLoc.memLpLoc_finrank_div_sub_one [FiniteDimensional ℝ F] {u : E → F} {k : ℕ}
    (hk : 1 < k) (hkd : k ≤ finrank ℝ E) (hu : MemW1pLoc (finrank ℝ E / k) Ω u μ) :
    MemLpLoc (finrank ℝ E / (k - 1 : ℕ)) Ω u μ := by
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have hcoe {i : ℕ} (hi : i ≠ 0) :
      (finrank ℝ E : ℝ≥0∞) / i = ((finrank ℝ E / i : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by exact_mod_cast hi), ENNReal.coe_natCast, ENNReal.coe_natCast]
  have hk0 : (0 : ℝ≥0) < k := by exact_mod_cast (by omega : 0 < k)
  rw [hcoe (by omega)] at hu ⊢
  refine hu.memLpLoc_of_inv_sub_inv_le ((one_le_div₀ hk0).2 (by exact_mod_cast hkd)) ?_
    (le_of_eq ?_)
  · gcongr
    · exact_mod_cast (by omega : 0 < k - 1)
    · omega
  · simp only [NNReal.coe_div, NNReal.coe_natCast, Nat.cast_sub hk.le, Nat.cast_one]
    field_simp
    ring

/-- **The critical embedding `W^{1,d/2}_loc ⊆ L^d_loc`** in dimension `d`. For `d ≤ 1` it only says
that a map with a weak derivative is locally integrable. -/
theorem MemW1pLoc.memLpLoc_finrank [FiniteDimensional ℝ F] {u : E → F}
    (hu : MemW1pLoc (finrank ℝ E / 2) Ω u μ) : MemLpLoc (finrank ℝ E) Ω u μ := by
  rcases lt_or_ge (finrank ℝ E) 2 with hd | hd
  · have h1 : MemLpLoc 1 Ω u μ :=
      let ⟨_, hD, _⟩ := hu.exists_hasWeakFDerivOn
      (memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed).2 hD.locallyIntegrableOn
    exact h1.mono_exponent (by exact_mod_cast Nat.lt_succ_iff.1 hd)
  simpa using MemW1pLoc.memLpLoc_finrank_div_sub_one one_lt_two hd (by simpa using hu)

/-- **Hölder exponents for products of `L^d_loc` and `W^{1,p}_loc`** in dimension `d ≥ 2`, for
`p > 1`. If `u ∈ W^{1,p}_loc`, there are `r` with `1 < r ≤ p` and `q` with `1/d + 1/q = 1/r` and
`u ∈ L^q_loc`, so that products of `u` with functions in `L^d_loc` are in `L^r_loc`. -/
theorem MemW1pLoc.exists_holderTriple_memLpLoc [FiniteDimensional ℝ F] {u : E → F} {p : ℝ≥0∞}
    (hu : MemW1pLoc p Ω u μ) (hp : 1 < p) (hd : 2 ≤ finrank ℝ E) :
    ∃ r q : ℝ≥0∞, 1 < r ∧ r ≤ p ∧ ENNReal.HolderTriple (finrank ℝ E) q r ∧ MemLpLoc q Ω u μ := by
  -- Any finite exponent `r < d` with `1 < r ≤ p` works.
  obtain ⟨r, hr1, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (lt_min hp (by exact_mod_cast hd : (1 : ℝ≥0∞) < finrank ℝ E))
  have hr1' : 1 < r := by exact_mod_cast hr1
  have hrd : r < finrank ℝ E := by exact_mod_cast hr.trans_le (min_le_right _ _)
  have hr0 : 0 < r := one_pos.trans hr1'
  have hlt : (finrank ℝ E : ℝ≥0)⁻¹ < r⁻¹ := inv_strictAnti₀ hr0 hrd
  have hinv : 0 < r⁻¹ - (finrank ℝ E : ℝ≥0)⁻¹ := tsub_pos_of_lt hlt
  let q : ℝ≥0 := (r⁻¹ - (finrank ℝ E : ℝ≥0)⁻¹)⁻¹
  have hsum : (finrank ℝ E : ℝ≥0)⁻¹ + q⁻¹ = r⁻¹ := by
    rw [inv_inv, add_tsub_cancel_of_le hlt.le]
  refine ⟨r, q, hr1, (hr.trans_le (min_le_left _ _)).le, ⟨?_⟩,
    (hu.mono_exponent (hr.trans_le (min_le_left _ _)).le).memLpLoc_of_inv_sub_inv_le hr1'.le
      ((le_inv_comm₀ hr0 hinv).2 tsub_le_self) (le_of_eq ?_)⟩
  · rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv
      (inv_pos.2 hinv).ne', ← ENNReal.coe_inv hr0.ne', ← ENNReal.coe_add, hsum]
  · have := congrArg ((↑) : ℝ≥0 → ℝ) hsum
    push_cast at this
    linarith

end TauCeti
