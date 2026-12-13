/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.Contraction
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.LargeDeviations.RateFunction

/-!
# The Dawson–Gärtner theorem for sequence spaces

Let `S i`, `i ∈ ℕ`, be topological spaces and let `μ` be a family of measures on the product
`∀ i, S i`, indexed along a filter. Suppose that for every `k` the laws of the first `k`
coordinates `x ↦ (x 0, …, x (k - 1))` satisfy a large deviation principle with a good rate
function `I k`. Then `μ` satisfies a large deviation principle with the good rate function

`J x = ⨆ k, I k (x 0, …, x (k - 1))`.

This is the Dawson–Gärtner theorem for the projective system of finite products. The coordinate
spaces are regular Hausdorff and second countable with their Borel σ-algebras, so that the rates
are compatible: by the contraction principle and uniqueness of the rate function, `I k` is the
contraction of `I l` along the restriction for `k ≤ l`. The measures need not be probability
measures, and the inverse speed and the filter are arbitrary.

The proof follows Kallenberg. The sublevel sets of `J` are closed subsets of products of compact
sets, hence compact. An open set contains a cylinder over an open set of finitely many
coordinates around each of its points, which gives the lower bound. A closed set `F` lies in the
cylinder over the closure `C k` of its `k`-th projection for every `k`, which gives the upper
bound with `m = ⨆ k, ⨅ y ∈ C k, I k y`. Compatibility lifts a point of `C k` of rate at most
`m < ∞` to a sequence of rate at most `m`, and compactness of the sublevel set of `J` gives a
point of `F` of rate at most `m`.

## Main results

* `TauCeti.Probability.isGoodRateFunction_iSup_restrict`: the rate `x ↦ ⨆ k, I k (x 0, …)` of
  good rate functions `I k` on the finite products is good.
* `TauCeti.Probability.largeDeviationPrinciple_pi`: the Dawson–Gärtner theorem.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 24.12,
  pp. 544–545.
* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  1998, Theorem 4.6.1, p. 162.
-/

public section

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {S : ℕ → Type*}

/-- The first `k` coordinates of a sequence. -/
private def restrictFin (k : ℕ) (x : ∀ i, S i) : ∀ i : Fin k, S i := fun i ↦ x i

/-- The first `k` coordinates of a tuple of length `l ≥ k`. -/
private def restrictFinLE {k l : ℕ} (h : k ≤ l) (z : ∀ i : Fin l, S i) : ∀ i : Fin k, S i :=
  fun i ↦ z (Fin.castLE h i)

/-- Restricting the first `l` coordinates to the first `k`, by definition of the two maps. -/
private theorem restrictFinLE_restrictFin {k l : ℕ} (h : k ≤ l) (x : ∀ i, S i) :
    restrictFinLE h (restrictFin l x) = restrictFin k x := rfl

variable {I : ∀ k, (∀ i : Fin k, S i) → ℝ≥0∞}

/-- **Lifting along compatible rates.** If every point of rate at most `m` at level `k` lifts to
level `k + 1` with rate at most `m`, and the rates increase along restrictions, then every point
`y` of rate at most `m` at level `k` is the restriction of a sequence all of whose restrictions
have rate at most `m`. -/
private theorem exists_restrictFin_eq {m : ℝ≥0∞}
    (hlift : ∀ k (y : ∀ i : Fin k, S i), I k y ≤ m →
      ∃ z : ∀ i : Fin (k + 1), S i, restrictFinLE k.le_succ z = y ∧ I (k + 1) z ≤ m)
    (hmono : ∀ k l (h : k ≤ l) (z : ∀ i : Fin l, S i), I k (restrictFinLE h z) ≤ I l z)
    {k : ℕ} {y : ∀ i : Fin k, S i} (hy : I k y ≤ m) :
    ∃ x : ∀ i, S i, restrictFin k x = y ∧ ∀ j, I j (restrictFin j x) ≤ m := by
  -- The successive lifts of `y` to the levels `k + j`.
  let z : (j : ℕ) → {w : ∀ i : Fin (k + j), S i // I (k + j) w ≤ m} := fun j ↦
    Nat.rec ⟨y, hy⟩ (fun j w ↦
      ⟨(hlift _ w.val w.property).choose, (hlift _ w.val w.property).choose_spec.2⟩) j
  have hz (j : ℕ) : restrictFinLE (k + j).le_succ (z (j + 1)).val = (z j).val :=
    (hlift _ (z j).val (z j).property).choose_spec.1
  -- The lifts agree on their common coordinates.
  have hzz (j j' : ℕ) (hjj' : j ≤ j') (i : ℕ) (hi : i < k + j) :
      (z j').val ⟨i, by omega⟩ = (z j).val ⟨i, hi⟩ := by
    induction j', hjj' using Nat.le_induction with
    | base => rfl
    | succ j' hjj' ih => exact (congrFun (hz j') ⟨i, by omega⟩).trans ih
  let x : ∀ i, S i := fun i ↦ (z (i + 1)).val ⟨i, by omega⟩
  have hx (j : ℕ) : restrictFin (k + j) x = (z j).val := by
    funext ⟨i, hi⟩
    rcases le_total j (i + 1) with h | h
    · exact hzz j (i + 1) h i hi
    · exact (hzz (i + 1) j h i (by omega)).symm
  refine ⟨x, hx 0, fun j ↦ ?_⟩
  rw [← restrictFinLE_restrictFin (Nat.le_add_left j k)]
  exact (hmono _ _ _ _).trans (hx j ▸ (z j).property)

section Measurable

variable [∀ i, MeasurableSpace (S i)]

private theorem measurable_restrictFin (k : ℕ) : Measurable (restrictFin (S := S) k) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)

private theorem measurable_restrictFinLE {k l : ℕ} (h : k ≤ l) :
    Measurable (restrictFinLE (S := S) h) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE h i)

end Measurable

variable [∀ i, TopologicalSpace (S i)]

private theorem continuous_restrictFin (k : ℕ) : Continuous (restrictFin (S := S) k) :=
  continuous_pi fun i ↦ continuous_apply (i : ℕ)

private theorem continuous_restrictFinLE {k l : ℕ} (h : k ≤ l) :
    Continuous (restrictFinLE (S := S) h) :=
  continuous_pi fun i ↦ continuous_apply (Fin.castLE h i)

/-- An open set of sequences contains, around each of its points, the cylinder over an open set
of the first `k` coordinates for some `k`. -/
private theorem exists_isOpen_restrictFin_preimage_subset {G : Set (∀ i, S i)} (hG : IsOpen G)
    {x : ∀ i, S i} (hx : x ∈ G) :
    ∃ k, ∃ V : Set (∀ i : Fin k, S i), IsOpen V ∧ restrictFin k x ∈ V ∧
      restrictFin k ⁻¹' V ⊆ G := by
  obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.1 hG x hx
  refine ⟨s.sup id + 1, (({i | (i : ℕ) ∈ s} : Set (Fin (s.sup id + 1))).pi fun i ↦ u i),
    isOpen_set_pi (Set.toFinite _) fun i hi ↦ (hu _ hi).1, fun i hi ↦ (hu _ hi).2,
    fun y hy ↦ hsub fun i hi ↦ ?_⟩
  exact hy ⟨i, Nat.lt_succ_of_le (s.le_sup (f := id) hi)⟩ hi

/-- **The projective limit of good rate functions is good**: if every `I k` is a good rate
function on the product of the first `k` coordinate spaces, then so is
`x ↦ ⨆ k, I k (x 0, …, x (k - 1))` on the sequence space. -/
theorem isGoodRateFunction_iSup_restrict (hI : ∀ k, IsGoodRateFunction (I k)) :
    IsGoodRateFunction fun x : ∀ i, S i ↦ ⨆ k, I k fun i ↦ x i := by
  have hlsc : LowerSemicontinuous fun x : ∀ i, S i ↦ ⨆ k, I k fun i ↦ x i :=
    lowerSemicontinuous_iSup fun k ↦
      (hI k).lowerSemicontinuous.comp (continuous_restrictFin k)
  refine ⟨hlsc, fun α hα ↦ ?_⟩
  -- `restrictFin k x` is `fun i ↦ x i` by definition.
  -- The sublevel set is a closed subset of the product of the compact coordinate images.
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun i ↦
      ((hI (i + 1)).isCompact_sublevel α hα).image
        (continuous_apply (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))))
    (hlsc.isClosed_preimage α) fun x hx i _ ↦ ⟨restrictFin (i + 1) x, ?_, rfl⟩
  exact (le_iSup (fun k ↦ I k (restrictFin k x)) (i + 1)).trans hx

/-- The cylinders over the closures of the projections of a set decrease. -/
private theorem restrictFin_preimage_closure_succ_subset (F : Set (∀ i, S i)) (k : ℕ) :
    restrictFin (k + 1) ⁻¹' closure (restrictFin (k + 1) '' F) ⊆
      restrictFin k ⁻¹' closure (restrictFin k '' F) := fun x hx ↦ by
  rw [mem_preimage, ← restrictFinLE_restrictFin k.le_succ]
  refine closure_mono ?_ (image_closure_subset_closure_image
    (continuous_restrictFinLE k.le_succ) ⟨_, hx, rfl⟩)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨y, hy, rfl⟩

/-- **Infima over closed sets.** If the rates are compatible along the restrictions, the infimum
of `J x = ⨆ k, I k (x 0, …, x (k - 1))` over a closed set `F` is at most the supremum over `k` of
the infima of `I k` over the closures of the projections of `F`. -/
private theorem biInf_le_iSup_biInf_closure [∀ i, T1Space (S i)]
    (hI : ∀ k, IsGoodRateFunction (I k))
    (hcompat : ∀ k l (h : k ≤ l), contractedRate (restrictFinLE h) (I l) = I k)
    {F : Set (∀ i, S i)} (hF : IsClosed F) :
    ⨅ x ∈ F, ⨆ k, I k (restrictFin k x) ≤
      ⨆ k, ⨅ y ∈ closure (restrictFin k '' F), I k y := by
  set m := ⨆ k, ⨅ y ∈ closure (restrictFin k '' F), I k y
  rcases eq_or_ne m ⊤ with hm | hm
  · exact hm ▸ le_top
  set K := {x : ∀ i, S i | ⨆ k, I k (restrictFin k x) ≤ m}
  have hK : IsCompact K := (isGoodRateFunction_iSup_restrict hI).isCompact_sublevel m hm
  -- Compatibility lifts a point of rate at most `m` at level `k` to a sequence.
  have hlift (k) (y : ∀ i : Fin k, S i) (hy : I k y ≤ m) :
      ∃ z : ∀ i : Fin (k + 1), S i, restrictFinLE k.le_succ z = y ∧ I (k + 1) z ≤ m :=
    ((hI (k + 1)).mem_contractedRate_sublevel_iff (continuous_restrictFinLE _) hm).1
      ((hcompat k (k + 1) k.le_succ).symm ▸ hy)
  have hmono (k l) (h : k ≤ l) (z : ∀ i : Fin l, S i) : I k (restrictFinLE h z) ≤ I l z :=
    hcompat k l h ▸ contractedRate_le
  -- A point of rate at most `m` in the closure lifts to a sequence in `K`.
  have hne (k) : (K ∩ restrictFin k ⁻¹' closure (restrictFin k '' F)).Nonempty := by
    have hne : (closure (restrictFin k '' F)).Nonempty := by
      by_contra hne
      exact hm (top_unique ((le_iSup _ k).trans_eq' (by
        simp [Set.not_nonempty_iff_eq_empty.1 hne])))
    obtain ⟨y, hyC, hy⟩ := (hI k).exists_eq_biInf isClosed_closure hne
    obtain ⟨x, rfl, hx⟩ := exists_restrictFin_eq hlift hmono
      (hy.trans_le (le_iSup (fun k ↦ ⨅ y ∈ closure (restrictFin k '' F), I k y) k))
    exact ⟨x, iSup_le hx, hyC⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ K ∩ restrictFin k ⁻¹' closure (restrictFin k '' F))
    (fun k ↦ inter_subset_inter_right K (restrictFin_preimage_closure_succ_subset F k)) hne
    (hK.inter_right (isClosed_closure.preimage (continuous_restrictFin 0)))
    (fun k ↦ ((isGoodRateFunction_iSup_restrict hI).lowerSemicontinuous.isClosed_preimage m).inter
      (isClosed_closure.preimage (continuous_restrictFin k)))
  -- The limit point lies in `F`, since `F` is closed.
  have hxF : x ∈ F := by
    by_contra hxF
    obtain ⟨k, V, hV, hxV, hVF⟩ := exists_isOpen_restrictFin_preimage_subset hF.isOpen_compl hxF
    obtain ⟨_, hyV, y, hy, rfl⟩ := mem_closure_iff.1 (mem_iInter.1 hx k).2 V hV hxV
    exact hVF hyV hy
  exact (biInf_le _ hxF).trans (mem_iInter.1 hx 0).1

variable [∀ i, T3Space (S i)] [∀ i, SecondCountableTopology (S i)] [∀ i, MeasurableSpace (S i)]
  [∀ i, BorelSpace (S i)] {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure (∀ i, S i)}

/-- **Compatibility of the rates**: along a nontrivial filter, the rate `I k` of the first `k`
coordinates is the contraction of the rate `I l` along the restriction, for `k ≤ l`, by the
contraction principle and uniqueness of the rate function. -/
private theorem contractedRate_restrictFinLE [l.NeBot] (hI : ∀ k, IsGoodRateFunction (I k))
    (h : ∀ k, HasLDP l ε (fun n ↦ (μ n).map (restrictFin k)) (I k)) (k k' : ℕ) (hk : k ≤ k') :
    contractedRate (restrictFinLE hk) (I k') = I k := by
  have hmap := (h k').map (hI k') (continuous_restrictFinLE hk)
  simp only [Measure.map_map (measurable_restrictFinLE hk) (measurable_restrictFin k')] at hmap
  exact hmap.unique (h k)

omit [∀ i, T3Space (S i)] in
/-- The lower bound of the Dawson–Gärtner theorem: an open set contains a cylinder around each of
its points. -/
private theorem lower_bound_iSup_restrict
    (h : ∀ k, HasLDP l ε (fun n ↦ (μ n).map (restrictFin k)) (I k))
    {G : Set (∀ i, S i)} (hG : IsOpen G) :
    -((⨅ x ∈ G, ⨆ k, I k (restrictFin k x) : ℝ≥0∞) : EReal) ≤
      liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n G)) l := by
  refine TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun x hx ↦ ?_
  obtain ⟨k, V, hV, hxV, hVG⟩ := exists_isOpen_restrictFin_preimage_subset hG hx
  calc -((⨆ k, I k (restrictFin k x) : ℝ≥0∞) : EReal)
      ≤ -((⨅ y ∈ V, I k y : ℝ≥0∞) : EReal) :=
        EReal.neg_le_neg_iff.2 <| EReal.coe_ennreal_le_coe_ennreal_iff.2 <|
          (biInf_le _ hxV).trans (le_iSup (fun k ↦ I k (restrictFin k x)) k)
    _ ≤ liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log ((μ n).map (restrictFin k) V)) l :=
        (h k).lower_bound V hV
    _ ≤ _ := ENNReal.liminf_coe_mul_log_mono <| .of_forall fun n ↦ by
        rw [Measure.map_apply (measurable_restrictFin k) hV.measurableSet]
        exact measure_mono hVG

/-- The upper bound of the Dawson–Gärtner theorem: a closed set lies in the cylinders over the
closures of its projections. -/
private theorem upper_bound_iSup_restrict [l.NeBot] (hI : ∀ k, IsGoodRateFunction (I k))
    (h : ∀ k, HasLDP l ε (fun n ↦ (μ n).map (restrictFin k)) (I k))
    {F : Set (∀ i, S i)} (hF : IsClosed F) :
    limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n F)) l ≤
      -((⨅ x ∈ F, ⨆ k, I k (restrictFin k x) : ℝ≥0∞) : EReal) := by
  have hle (k) : limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (μ n F)) l ≤
      -((⨅ y ∈ closure (restrictFin k '' F), I k y : ℝ≥0∞) : EReal) := by
    refine (ENNReal.limsup_coe_mul_log_mono (.of_forall fun n ↦ ?_)).trans
      ((h k).upper_bound _ isClosed_closure)
    rw [Measure.map_apply (measurable_restrictFin k) isClosed_closure.measurableSet]
    exact measure_mono fun x hx ↦ subset_closure (mem_image_of_mem _ hx)
  have hM := biInf_le_iSup_biInf_closure hI (contractedRate_restrictFinLE hI h) hF
  -- Bound the coercion of the supremum by the bounds for the single levels.
  have hle' (k) := EReal.le_neg.1 (hle k)
  have h0 := (EReal.coe_ennreal_nonneg _).trans (hle' 0)
  refine EReal.le_neg.2 ?_
  rw [← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact hM.trans <| iSup_le fun k ↦ EReal.coe_ennreal_le_coe_ennreal_iff.1 <|
    (hle' k).trans_eq (EReal.coe_toENNReal h0).symm

/-- **The Dawson–Gärtner theorem for sequence spaces.** Let `S i` be regular Hausdorff second
countable Borel spaces. If for every `k` the laws of the first `k` coordinates satisfy a large
deviation principle with a good rate function `I k`, then `x ↦ ⨆ k, I k (x 0, …, x (k - 1))` is
a good rate function, and `μ` satisfies a large deviation principle with it. -/
theorem largeDeviationPrinciple_pi (hI : ∀ k, IsGoodRateFunction (I k))
    (h : ∀ k, HasLDP l ε (fun n ↦ (μ n).map fun (x : ∀ i, S i) (i : Fin k) ↦ x i) (I k)) :
    IsGoodRateFunction (fun (x : ∀ i, S i) ↦ ⨆ k, I k (fun i ↦ x i)) ∧
      HasLDP l ε μ (fun (x : ∀ i, S i) ↦ ⨆ k, I k (fun i ↦ x i)) := by
  refine ⟨isGoodRateFunction_iSup_restrict hI, ?_⟩
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨(isGoodRateFunction_iSup_restrict hI).lowerSemicontinuous, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp⟩
  -- `restrictFin k` is, by definition, the map `x ↦ (x 0, …, x (k - 1))` of the hypotheses.
  have h' : ∀ k, HasLDP l ε (fun n ↦ (μ n).map (restrictFin k)) (I k) := h
  exact ⟨(isGoodRateFunction_iSup_restrict hI).lowerSemicontinuous,
    fun G hG ↦ lower_bound_iSup_restrict h' hG, fun F hF ↦ upper_bound_iSup_restrict hI h' hF⟩

end TauCeti.Probability
