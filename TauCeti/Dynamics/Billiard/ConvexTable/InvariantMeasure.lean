/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Comparison
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit
public import TauCeti.Dynamics.Billiard.ConvexTable.PhaseMeasure
public import TauCeti.Dynamics.Billiard.Measure
import Mathlib.Analysis.Calculus.DerivativeTest
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# The billiard ball map of a convex table preserves `sin δ dδ ds`

Let `γ` be a convex table of perimeter `ℓ` and `T = γ.billiardMap` its billiard map on
`AddCircle ℓ × ℝ` in the coordinates `(s, δ)` (`TauCeti.ConvexTable.billiardMap`). This file
proves:

* `TauCeti.ConvexTable.measurable_billiardMap`: the total map is measurable, for every table of
  class `C¹`. Off the phase cylinder `A = AddCircle ℓ × (0, π)` its values carry no meaning, but
  they are explicit: the lift depends on `δ` only through `exp(iδ)`
  (`TauCeti.ConvexTable.billiardLift_add_int_mul_two_pi`), its exit parameter is `s` when
  `sin δ < 0` (`TauCeti.ConvexTable.billiardLift_fst_of_sin_neg`) and the junk value `0` when
  `cos δ = -1` (`TauCeti.ConvexTable.billiardLift_fst_of_cos_eq_neg_one`), and otherwise it is
  the continuous exit parameter `TauCeti.ConvexTable.exitParam`
  (`TauCeti.ConvexTable.billiardLift_fst_eq_ite`);
* `TauCeti.phaseMeasureOn ℓ`: the phase measure read on `A`, carried to `μ_A` by the inclusion
  (`TauCeti.measurePreserving_prodMap_val_phaseMeasureOn`) and to `ds ⊗ dv` on
  `AddCircle ℓ × (-1, 1)` by `Ψ(s, δ) = (s, cos δ)`
  (`TauCeti.measurePreserving_cosPhaseHomeomorph`);
* `TauCeti.ConvexTable.measurePreserving_billiardHomeomorph` and
  `TauCeti.ConvexTable.measurePreserving_billiardMap`: for a table of class `C²`, the billiard
  ball map preserves the phase measure `μ_A = ds ⊗ sin δ dδ` (`TauCeti.phaseMeasure`), on `A` and
  as a self-map of `AddCircle ℓ × ℝ`.

The proof for `C²` tables reads the area preservation
`TauCeti.StrictConvexBilliardTable.measurePreserving_billiardMap` of the billiard map in the
coordinates `(s, cos δ)` through the conjugacy `T = Ψ⁻¹ ∘ β ∘ Ψ`
(`TauCeti.ConvexTable.billiardHomeomorph_eq_trans`). Tables of class `C¹` need the route through
oriented lines instead.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set MeasureTheory Complex Filter Topology
open scoped ComplexConjugate

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-! ### The billiard lift off the strip -/

/-- The billiard lift depends on the angle `δ` only through `exp(iδ)`. -/
theorem billiardLift_add_int_mul_two_pi (s δ : ℝ) (m : ℤ) :
    T.billiardLift (s, δ + m * (2 * Real.pi)) = T.billiardLift (s, δ) := by
  have h : exp (((δ + m * (2 * Real.pi) : ℝ) : ℂ) * I) = exp (δ * I) := by
    rw [show (((δ + m * (2 * Real.pi) : ℝ) : ℂ) * I) = δ * I + m * (2 * Real.pi * I) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [billiardLift_def, h]

/-- For `sin δ < 0` the direction `exp(iδ) τ(s)` points out of the table, every point `γ(t)`
with `t` slightly larger than `s` lies to the left of the line, and the exit parameter is `s`. -/
theorem billiardLift_fst_of_sin_neg {s δ : ℝ} (hδ : Real.sin δ < 0) :
    (T.billiardLift (s, δ)).1 = s := by
  set e : ℂ := exp (δ * I) * deriv T s
  set f : ℝ → ℝ := fun t => (conj e * (T t - T s)).im
  have hd : HasDerivAt f (conj e * deriv T s).im s := by
    have h := ((T.differentiable s).hasDerivAt.sub_const (T s)).const_mul (conj e)
    convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h using 1 <;> rfl
  have hf' : (conj e * deriv T s).im = -Real.sin δ := by
    have hn : conj (deriv T s) * deriv T s = 1 := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, T.norm_deriv]
      simp
    rw [show conj e * deriv T s = conj (exp (δ * I)) * (conj (deriv T s) * deriv T s) by
      simp only [e, map_mul]; ring, hn, mul_one, ← exp_conj, map_mul, conj_ofReal, conj_I,
      exp_im]
    simp [Real.sin_neg]
  have hpos : 0 < deriv f s := by
    rw [hd.deriv, hf']
    linarith
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos (by simp [f])
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hsign
  -- Points `γ(t)` with `t` slightly larger than `s` lie to the left of the line.
  have key : ∀ c, s < c → ∃ t, (t ∈ Ioo s (s + ℓ) ∧ 0 ≤ f t) ∧ t < c := by
    intro c hc
    have hm : 0 < min (min ε ℓ) (c - s) := lt_min (lt_min hε Fact.out) (sub_pos.2 hc)
    have h₁ := min_le_left (min ε ℓ) (c - s)
    have h₂ := min_le_right (min ε ℓ) (c - s)
    have h₃ := min_le_left ε ℓ
    have h₄ := min_le_right ε ℓ
    refine ⟨s + min (min ε ℓ) (c - s) / 2, ⟨⟨by linarith, by linarith⟩, ?_⟩, by linarith⟩
    have h := hε' (y := s + min (min ε ℓ) (c - s) / 2) (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith)
    rw [sign_pos (show (0 : ℝ) < s + min (min ε ℓ) (c - s) / 2 - s by linarith)] at h
    exact (sign_eq_one_iff.1 h).le
  rw [billiardLift_fst_eq_sInf]
  obtain ⟨t, ht, -⟩ := key (s + 1) (by linarith)
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨t, ht⟩ (fun t ht => ht.1.1.le) key

/-- For `cos δ = -1` the direction `exp(iδ) τ(s) = -τ(s)` leaves every point `γ(t)`, `t ≠ s`
modulo `ℓ`, strictly on its right; the defining set is empty and the exit parameter is the junk
value `sInf ∅ = 0`. -/
theorem billiardLift_fst_of_cos_eq_neg_one {s δ : ℝ} (hδ : Real.cos δ = -1) :
    (T.billiardLift (s, δ)).1 = 0 := by
  have hsin : Real.sin δ = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq δ, sq_nonneg (Real.sin δ)]
  have he : exp (δ * I) = -1 := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, hδ, hsin]
    simp
  rw [billiardLift_fst_eq_sInf, he]
  convert Real.sInf_empty using 2
  refine eq_empty_iff_forall_notMem.2 fun t ht => ?_
  have h := T.im_conj_deriv_mul_sub_pos_of_mem_Ioo ht.1
  have h' := ht.2
  simp only [neg_mul, one_mul, map_neg, neg_im] at h'
  linarith

/-- The exit parameter of the billiard lift on all of `ℝ × ℝ`: the continuous exit parameter
`TauCeti.ConvexTable.exitParam` when `sin δ > 0` or `cos δ = 1`, the junk value `0` when
`cos δ = -1` and `s` when `sin δ < 0`. -/
theorem billiardLift_fst_eq_ite (s δ : ℝ) :
    (T.billiardLift (s, δ)).1 =
      if 0 < Real.sin δ ∨ Real.cos δ = 1 then T.exitParam s δ
      else if Real.cos δ = -1 then 0 else s := by
  -- Reduce `δ` to its representative `δ'` in `[0, 2π)`.
  set δ' := toIcoMod Real.two_pi_pos 0 δ
  have hδ' : δ' ∈ Ico 0 (2 * Real.pi) := by
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 δ
  have hδ : δ = δ' + (toIcoDiv Real.two_pi_pos 0 δ : ℝ) * (2 * Real.pi) := by
    rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  have hsin : Real.sin δ = Real.sin δ' := by
    rw [hδ, Real.sin_add_int_mul_two_pi]
  have hcos : Real.cos δ = Real.cos δ' := by
    rw [hδ, Real.cos_add_int_mul_two_pi]
  have hexit : T.exitParam s δ = T.exitParam s δ' := by
    rw [exitParam_def, exitParam_def, hcos]
  rw [hδ, billiardLift_add_int_mul_two_pi, ← hδ, hsin, hcos, hexit]
  rcases eq_or_lt_of_le hδ'.1 with h0 | h0
  · rw [← h0]
    simp [exitParam_def]
  rcases lt_trichotomy δ' Real.pi with hπ | hπ | hπ
  · simp only [Real.sin_pos_of_pos_of_lt_pi h0 hπ, true_or, ↓reduceIte,
      T.billiardLift_fst ⟨h0, hπ⟩]
  · have h1 : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hπ, T.billiardLift_fst_of_cos_eq_neg_one Real.cos_pi, h1]
  · have hneg : Real.sin δ' < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := δ' - Real.pi) (by linarith)
        (by linarith [hδ'.2])
      rw [Real.sin_sub_pi] at h
      linarith
    have hc : Real.cos δ' ≠ 1 := fun h => hneg.ne (by
      nlinarith [Real.sin_sq_add_cos_sq δ', sq_nonneg (Real.sin δ')])
    have hc' : Real.cos δ' ≠ -1 := fun h => hneg.ne (by
      nlinarith [Real.sin_sq_add_cos_sq δ', sq_nonneg (Real.sin δ')])
    simp only [hneg.not_gt, hc, hc', or_self, ↓reduceIte, T.billiardLift_fst_of_sin_neg hneg]

/-! ### Measurability -/

/-- **The billiard lift is measurable** on `ℝ × ℝ`. -/
theorem measurable_billiardLift : Measurable T.billiardLift := by
  have h₁ : Measurable fun p : ℝ × ℝ => (T.billiardLift p).1 := by
    have he : (fun p : ℝ × ℝ => (T.billiardLift p).1) = fun p =>
        if 0 < Real.sin p.2 ∨ Real.cos p.2 = 1 then T.exitParam p.1 p.2
        else if Real.cos p.2 = -1 then 0 else p.1 :=
      funext fun p => T.billiardLift_fst_eq_ite p.1 p.2
    rw [he]
    have hsin : Measurable fun p : ℝ × ℝ => Real.sin p.2 := by fun_prop
    have hcos : Measurable fun p : ℝ × ℝ => Real.cos p.2 := by fun_prop
    refine Measurable.ite ((measurableSet_lt measurable_const hsin).union
        (measurableSet_eq_fun hcos measurable_const)) T.continuous_exitParam.measurable
      (Measurable.ite (measurableSet_eq_fun hcos measurable_const) measurable_const
        measurable_fst)
  refine h₁.prodMk ?_
  have he : (fun p : ℝ × ℝ => (T.billiardLift p).2) = fun p =>
      Real.arccos (conj (exp (p.2 * I) * deriv T p.1) * deriv T (T.billiardLift p).1).re :=
    funext fun p => T.billiardLift_snd_eq_arccos p.1 p.2
  rw [he]
  have hd : Measurable (deriv T) := T.continuous_deriv.measurable
  have hg : Measurable fun p : ℝ × ℝ =>
      (conj (exp (p.2 * I) * deriv T p.1) * deriv T (T.billiardLift p).1).re := by
    refine Complex.measurable_re.comp (Measurable.mul ?_ (hd.comp h₁))
    exact Complex.continuous_conj.measurable.comp
      ((Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp measurable_snd).mul_const
        I)).mul (hd.comp measurable_fst))
  exact Real.continuous_arccos.measurable.comp hg

/-- **The billiard map is measurable** on `AddCircle ℓ × ℝ`, for every table of class `C¹`. -/
theorem measurable_billiardMap : Measurable T.billiardMap := by
  have hI : Measurable fun x : AddCircle ℓ => (AddCircle.equivIco ℓ 0 x : ℝ) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco ℓ 0).measurable
  have hq := T.measurable_billiardLift.comp (hI.prodMap measurable_id)
  rw [show T.billiardMap = _ from funext T.billiardMap_def]
  exact (measurable_quotient_mk''.comp (measurable_fst.comp hq)).prodMk
    (measurable_snd.comp hq)

/-! ### The invariant measure -/

end ConvexTable

/-- The phase measure `μ_A = ds ⊗ sin δ dδ` read on the phase cylinder
`A = AddCircle ℓ × (0, π)`: the product of the Haar measure of `AddCircle ℓ` with the pullback of
`TauCeti.sinAngleMeasure` to `(0, π)`. -/
def phaseMeasureOn (ℓ : ℝ) [Fact (0 < ℓ)] : Measure (AddCircle ℓ × Ioo 0 Real.pi) :=
  (volume : Measure (AddCircle ℓ)).prod (sinAngleMeasure.comap Subtype.val)

variable {ℓ : ℝ} [Fact (0 < ℓ)]

/-- The inclusion of the phase cylinder carries `TauCeti.phaseMeasureOn ℓ` to the phase measure
`μ_A`, which is concentrated on it. -/
theorem measurePreserving_prodMap_val_phaseMeasureOn :
    MeasurePreserving (Prod.map id Subtype.val) (phaseMeasureOn ℓ) (phaseMeasure ℓ) := by
  have h := measurePreserving_prodMap_subtype_coe (volume : Measure (AddCircle ℓ))
    sinAngleMeasure (measurableSet_Ioo (a := (0 : ℝ)) (b := Real.pi))
  rwa [← phaseMeasure_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ?_)] at h
  exact phaseMeasure_compl_univ_prod_Ioo ℓ

/-- **The phase measure in the coordinate `v = cos δ`.** The homeomorphism `Ψ(s, δ) = (s, cos δ)`
of the phase cylinder carries `TauCeti.phaseMeasureOn ℓ` to the product of the Haar measure of
`AddCircle ℓ` with Lebesgue measure on `(-1, 1)`. -/
theorem measurePreserving_cosPhaseHomeomorph :
    MeasurePreserving (cosPhaseHomeomorph ℓ) (phaseMeasureOn ℓ)
      ((volume : Measure (AddCircle ℓ)).prod (volume.comap Subtype.val)) := by
  set ν := (volume : Measure (AddCircle ℓ)).prod
    ((volume : Measure ℝ).comap ((↑) : Ioo (-1 : ℝ) 1 → ℝ))
  have hA := measurePreserving_prodMap_val_phaseMeasureOn (ℓ := ℓ)
  have hB : MeasurableEmbedding (Prod.map (id : AddCircle ℓ → AddCircle ℓ)
      ((↑) : Ioo (-1 : ℝ) 1 → ℝ)) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal measurableSet_Ioo)
  have hΨ : Measurable (cosPhaseHomeomorph ℓ) := (cosPhaseHomeomorph ℓ).continuous.measurable
  have hcos : Measurable (Prod.map (id : AddCircle ℓ → AddCircle ℓ) Real.cos) :=
    measurable_id.prodMap Real.continuous_cos.measurable
  have hcomm : Prod.map id Subtype.val ∘ cosPhaseHomeomorph ℓ =
      Prod.map id Real.cos ∘ Prod.map id Subtype.val :=
    funext fun x => Prod.ext (cosPhaseHomeomorph_apply_fst ℓ x)
      (coe_cosPhaseHomeomorph_apply_snd ℓ x)
  have hν : ν.map (Prod.map id Subtype.val) =
      (volume : Measure (AddCircle ℓ)).prod (volume.restrict (Ioo (-1) 1)) := by
    rw [(measurePreserving_prodMap_subtype_coe (volume : Measure (AddCircle ℓ)) volume
      (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))).map_eq, ← Measure.prod_restrict,
      Measure.restrict_univ]
  refine ⟨hΨ, ?_⟩
  rw [← hB.comap_map ((phaseMeasureOn ℓ).map (cosPhaseHomeomorph ℓ)),
    Measure.map_map hB.measurable hΨ, hcomm, ← Measure.map_map hcos hA.measurable, hA.map_eq,
    map_cos_phaseMeasure, ← hν, hB.comap_map]

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} (T : ConvexTable k ℓ)

/-- **The billiard ball map preserves `sin δ dδ ds` on the phase cylinder**, for a table of
class `C²`: it preserves `TauCeti.phaseMeasureOn ℓ`. -/
theorem measurePreserving_billiardHomeomorph (hk : 2 ≤ k) :
    MeasurePreserving T.billiardHomeomorph (phaseMeasureOn ℓ) (phaseMeasureOn ℓ) := by
  have hΨ := measurePreserving_cosPhaseHomeomorph (ℓ := ℓ)
  have hβ := T.toStrictConvexBilliardTable.measurePreserving_billiardMap
    (by simpa using T.differentiable_deriv hk)
  have hΨ' := hΨ.symm (cosPhaseHomeomorph ℓ).toMeasurableEquiv
  rw [← StrictConvexBilliardTable.coe_billiardHomeomorph] at hβ
  rw [Homeomorph.toMeasurableEquiv_symm_coe] at hΨ'
  convert hΨ'.comp (hβ.comp hΨ) using 1
  rw [T.billiardHomeomorph_eq_trans]
  rfl

/-- **The billiard ball map preserves `sin δ dδ ds`.** For a table of class `C²`, the billiard
map `T` of `AddCircle ℓ × ℝ` preserves the phase measure `μ_A = ds ⊗ sin δ dδ`. -/
theorem measurePreserving_billiardMap (hk : 2 ≤ k) :
    MeasurePreserving T.billiardMap (phaseMeasure ℓ) (phaseMeasure ℓ) := by
  have hι := measurePreserving_prodMap_val_phaseMeasureOn (ℓ := ℓ)
  have hT := T.measurePreserving_billiardHomeomorph hk
  refine ⟨T.measurable_billiardMap, ?_⟩
  have hcomm : T.billiardMap ∘ Prod.map id Subtype.val =
      Prod.map id Subtype.val ∘ T.billiardHomeomorph :=
    funext fun x => (T.coe_billiardHomeomorph_apply x).symm
  rw [← hι.map_eq, Measure.map_map T.measurable_billiardMap hι.measurable, hcomm,
    ← Measure.map_map hι.measurable hT.measurable, hT.map_eq]

end ConvexTable

end TauCeti
