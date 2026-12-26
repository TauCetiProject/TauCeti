/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Copula.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# The lower Fréchet-Hoeffding bound: dimension dichotomy and pointwise sharpness

The lower Fréchet-Hoeffding bound `W(u) = max (∑ i, u i - (d - 1)) 0` bounds the distribution
function of every copula from below on the cube `[0, 1]^d`. This file shows that `W` is itself
the distribution function of a copula exactly when `d ≤ 2`, and that it is nevertheless sharp at
every single point of the cube in every dimension.

For `d ≤ 1` the comonotone copula does it. For `d = 2` it is the countermonotone law of two
uniform laws, the joint law of `U` and `1 - U`, carried to the index type by a bijection with
`Fin 2`. For `d ≥ 3` no measure at all, copula or not, has distribution function `W` on the cube:
pick three distinct coordinates and let `E k` be the orthant below the point with coordinate `k`
equal to `1 / 2` and the others `1`. Each `E k` has mass `W = 1 / 2`, the pairwise intersections
are orthants on which `W` vanishes, and all three lie in the orthant below `1`, of mass `1`; so
`3 / 2 ≤ 1`.

For pointwise sharpness at a point `u` of the cube, enumerate the coordinates as
`0, …, d - 1`, lay arcs of lengths `1 - u k` end to end on the circle `ℝ / ℤ` from `0`, starting
at `c k = (1 - u 0) + ⋯ + (1 - u (k - 1))`, and let `C` be the law of
`(fract (V - c k + u k))ₖ` for `V` uniform on `[0, 1)`. Each coordinate is a rotation of the
circle, so its law is uniform and `C` is a copula. Coordinate `k` exceeds `u k` exactly when `V`
lies in the arc of `k`, up to its start point; the arcs are consecutive, so up to finitely many
points the orthant below `u` is the event that `V` lies past all the arcs, of probability
`max (1 - ∑ k, (1 - u k)) 0 = W(u)`.

## Main statements

* `TauCeti.exists_isCopula_forall_measureReal_Iic_eq_frechetLower`: for `d ≤ 2` some copula
  has distribution function `W` on the cube;
* `MeasureTheory.Measure.exists_measureReal_Iic_ne_frechetLower`: for `d ≥ 3` the distribution
  function of every measure on `ι → ℝ` differs from `W` somewhere on the cube;
* `TauCeti.exists_isCopula_eq_frechetLower_iff`: the two together;
* `TauCeti.exists_isCopula_measureReal_Iic_eq_frechetLower`: in every dimension, for each point
  `u` of the cube (indeed each `u ≤ 1`) some copula has distribution function value `W(u)` at
  `u`.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001
  (people.math.ethz.ch/~embrecht/ftp/copchapter.pdf), Ex 2.2, p. 5, for `d ≥ 3`; Thm 2.4, p. 5,
  for the pointwise sharpness of `W` when `d ≥ 3`.
* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, preprint, ETH Zürich, November 1998
  (people.math.ethz.ch/~embrecht/ftp/pitfalls.pdf), p. 13, for `d = 2`.
* For a related formalization, see R. Coelho, formal-mathfin (Lean 4, Apache-2.0),
  MathFin/Probability/Dependence/Copula.lean, `MathFin.not_exists_isCopula_frechetLower`, for
  `d ≥ 3`; nothing here is taken from it.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- In dimension at most one the comonotone copula has distribution function `W` on the cube. -/
private theorem exists_isCopula_forall_measureReal_Iic_eq_frechetLower_of_card_le_one
    (hι : Fintype.card ι ≤ 1) :
    ∃ C : Measure (ι → ℝ), IsCopula C ∧
      ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u := by
  refine ⟨comonotoneLaw fun _ : ι ↦ volume.restrict (Icc (0 : ℝ) 1),
    isCopula_comonotoneLaw_uniform, fun u hu ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hι with h0 | h1
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    have hu : Iic u = univ := eq_univ_of_forall fun y i ↦ isEmptyElim i
    rw [hu, probReal_univ, frechetLower_def, h0]
    simp
  · have : Unique ι := (Fintype.card_eq_one_iff_nonempty_unique.1 h1).some
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        cdf (volume.restrict (Icc (0 : ℝ) 1)) (u i)) = u default := by
      simp only [Finset.univ_unique, Finset.inf'_singleton]
      exact Probability.cdf_volume_restrict_Icc_zero_one ⟨hu.1 _, hu.2 _⟩
    rw [measureReal_comonotoneLaw_Iic, hinf, frechetLower_def, h1]
    simpa using hu.1 default

/-- In dimension two the countermonotone law of two uniform laws, carried to `ι` by a bijection
with `Fin 2`, is a copula with distribution function `W` on the cube. -/
private theorem exists_isCopula_forall_measureReal_Iic_eq_frechetLower_of_card_eq_two
    (hι : Fintype.card ι = 2) :
    ∃ C : Measure (ι → ℝ), IsCopula C ∧
      ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u := by
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hι
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  refine ⟨(U.countermonotoneLaw U).map fun y i ↦ y (e i),
    isCopula_countermonotoneLaw_uniform.map_comp e, fun u hu ↦ ?_⟩
  have hcdf (j : Fin 2) : cdf U (u (e.symm j)) = u (e.symm j) :=
    Probability.cdf_volume_restrict_Icc_zero_one ⟨hu.1 _, hu.2 _⟩
  rw [Measure.measureReal_map_comp_equiv_Iic, Measure.measureReal_countermonotoneLaw_Iic,
    frechetLower_def, hι, ← e.symm.sum_comp, Fin.sum_univ_two]
  simp only [Function.comp_apply, hcdf]
  norm_num

/-- **The lower Fréchet-Hoeffding bound is a copula in dimension at most two.** If `ι` has at
most two elements, some copula `C` on `ι → ℝ` has distribution function `W` on the cube
`[0, 1]^ι`. -/
theorem exists_isCopula_forall_measureReal_Iic_eq_frechetLower (hι : Fintype.card ι ≤ 2) :
    ∃ C : Measure (ι → ℝ), IsCopula C ∧
      ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u := by
  rcases Nat.lt_or_eq_of_le hι with h | h
  · exact exists_isCopula_forall_measureReal_Iic_eq_frechetLower_of_card_le_one
      (Nat.lt_succ_iff.1 h)
  · exact exists_isCopula_forall_measureReal_Iic_eq_frechetLower_of_card_eq_two h

/-- **The lower Fréchet-Hoeffding bound is not a distribution function in dimension at least
three.** If `ι` has at least three elements, the distribution function of every measure `ν` on
`ι → ℝ`, copula or not, differs from `W` at some point of the cube `[0, 1]^ι`. -/
theorem _root_.MeasureTheory.Measure.exists_measureReal_Iic_ne_frechetLower
    (ν : Measure (ι → ℝ)) (hι : 2 < Fintype.card ι) :
    ∃ u ∈ Icc (0 : ι → ℝ) 1, ν.real (Iic u) ≠ frechetLower u := by
  classical
  by_contra! hW
  -- `p s` is the point of the cube with coordinates `1 / 2` on `s` and `1` elsewhere.
  set p : Finset ι → ι → ℝ := fun s k ↦ if k ∈ s then 1 / 2 else 1 with hp
  have hpIcc (s : Finset ι) : p s ∈ Icc 0 1 := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [hp] <;> split_ifs <;> norm_num
  have hWp (s : Finset ι) : ν.real (Iic (p s)) = max (1 - (s.card : ℝ) / 2) 0 := by
    rw [hW _ (hpIcc s), frechetLower_def]
    congr 1
    have h (k : ι) : p s k = 1 - if k ∈ s then 1 / 2 else 0 := by split_ifs <;> norm_num [hp, *]
    simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hinter (s t : Finset ι) : Iic (p s) ∩ Iic (p t) = Iic (p (s ∪ t)) := by
    rw [Iic_inter_Iic]
    congr 1
    ext k
    by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> norm_num [hp, hs, ht]
  have hsub (s : Finset ι) : Iic (p s) ⊆ Iic (p ∅) :=
    Iic_subset_Iic.2 fun k ↦ by by_cases hk : k ∈ s <;> norm_num [hp, hk]
  have hfin : ν (Iic (p ∅)) ≠ ⊤ := fun h ↦ by
    simpa [measureReal_def, h] using hWp ∅
  have hfin' (s : Finset ι) : ν (Iic (p s)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (hsub s))
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hι
  have hnull {k l : ι} (hkl : k ≠ l) : ν (Iic (p {k}) ∩ Iic (p {l})) = 0 := by
    rw [hinter, ← measureReal_eq_zero_iff (hfin' _), hWp,
      Finset.card_union_of_disjoint (Finset.disjoint_singleton.2 hkl)]
    norm_num
  have hdisj : AEDisjoint ν (Iic (p {a}) ∪ Iic (p {b})) (Iic (p {c})) := by
    rw [AEDisjoint, union_inter_distrib_right]
    exact measure_union_null (hnull hac) (hnull hbc)
  have hle := measureReal_mono (union_subset (union_subset (hsub {a}) (hsub {b})) (hsub {c})) hfin
  rw [measureReal_union₀ measurableSet_Iic.nullMeasurableSet hdisj
      (measure_union_ne_top (hfin' _) (hfin' _)) (hfin' _),
    measureReal_union₀ measurableSet_Iic.nullMeasurableSet (hnull hab) (hfin' _) (hfin' _),
    hWp, hWp, hWp, hWp] at hle
  norm_num at hle

/-- **The lower Fréchet-Hoeffding bound is a copula exactly in dimension at most two.** Some
copula `C` on `ι → ℝ` has distribution function `W` on the cube `[0, 1]^ι` if and only if `ι` has
at most two elements. -/
theorem exists_isCopula_eq_frechetLower_iff :
    (∃ C : Measure (ι → ℝ), IsCopula C ∧
      ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u) ↔ Fintype.card ι ≤ 2 := by
  refine ⟨fun ⟨C, _, hW⟩ ↦ not_lt.1 fun hι ↦ ?_,
    exists_isCopula_forall_measureReal_Iic_eq_frechetLower⟩
  obtain ⟨u, hu, hne⟩ := C.exists_measureReal_Iic_ne_frechetLower hι
  exact hne (hW u hu)

/-! ### Pointwise sharpness in every dimension -/

/-- The start `c m = (1 - u 0) + ⋯ + (1 - u (m - 1))` of the `m`-th arc, for a point `u` of
`Fin n → ℝ`; the arcs of length `1 - u k` are laid end to end from `0`. -/
private def arcStart {n : ℕ} (u : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, if h : j < n then 1 - u ⟨j, h⟩ else 0

private theorem arcStart_zero {n : ℕ} (u : Fin n → ℝ) : arcStart u 0 = 0 := by
  simp [arcStart]

private theorem arcStart_succ {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    arcStart u (k + 1) = arcStart u k + (1 - u k) := by
  simp [arcStart, Finset.sum_range_succ, k.isLt]

private theorem arcStart_self {n : ℕ} (u : Fin n → ℝ) : arcStart u n = ∑ k, (1 - u k) := by
  simp [arcStart, ← Fin.sum_univ_eq_sum_range]

private theorem monotone_arcStart {n : ℕ} {u : Fin n → ℝ} (hu : u ≤ 1) :
    Monotone (arcStart u) := fun _ _ hm ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun j _ _ ↦ by
    split_ifs with h
    · exact sub_nonneg.2 (hu ⟨j, h⟩)
    · exact le_rfl

private theorem arcStart_nonneg {n : ℕ} {u : Fin n → ℝ} (hu : u ≤ 1) (m : ℕ) :
    0 ≤ arcStart u m :=
  arcStart_zero u ▸ monotone_arcStart hu (Nat.zero_le m)

/-- The map `v ↦ (fract (v - c k + u k))ₖ` whose image of the uniform law on `[0, 1)` attains
`W` at `u`, where `c k = arcStart u k`: up to the arc start `c k`, coordinate `k` exceeds `u k`
exactly when `v` lies in the arc `(c k, c k + (1 - u k))` of the circle. -/
private def fractArcMap {n : ℕ} (u : Fin n → ℝ) (v : ℝ) (k : Fin n) : ℝ :=
  Int.fract (v - arcStart u k + u k)

private theorem measurable_fractArcMap {n : ℕ} (u : Fin n → ℝ) : Measurable (fractArcMap u) :=
  Measurable.of_eval fun _ ↦ ((measurable_id.sub_const _).add_const _).fract

/-- Every coordinate of `fractArcMap u` is a rotation of the circle chart `[0, 1)`, so it sends
the uniform law on `[0, 1)` to the uniform law on `[0, 1]`. -/
private theorem map_eval_map_fractArcMap {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    ((volume.restrict (Ico (0 : ℝ) 1)).map (fractArcMap u)).map (fun y ↦ y k) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  have hk : (fun y : Fin n → ℝ ↦ y k) ∘ fractArcMap u =
      fun v ↦ Int.fract (v + (u k - arcStart u k)) := by
    ext v
    simp only [Function.comp_apply, fractArcMap]
    ring_nf
  rw [Measure.map_map (measurable_pi_apply k) (measurable_fractArcMap u), hk,
    (measurePreserving_fract_add_restrict_Ico _).map_eq]
  exact Measure.restrict_congr_set Ico_ae_eq_Icc

/-- The arcs are consecutive: for `v ∈ [0, 1)` other than an arc start, every coordinate of
`fractArcMap u v` is at most the matching coordinate of `u` exactly when `v` lies past the end
`arcStart u n` of the last arc. -/
private theorem fractArcMap_le_iff {n : ℕ} {u : Fin n → ℝ} (hu : u ≤ 1) {v : ℝ}
    (hv : v ∈ Ico (0 : ℝ) 1) (hvS : v ∉ arcStart u '' Iio n) :
    fractArcMap u v ≤ u ↔ arcStart u n ≤ v := by
  -- Once the arcs before `k` are passed, coordinate `k` is at most `u k` exactly when the arc
  -- of `k` is passed too.
  have hk (k : Fin n) (hck : arcStart u k ≤ v) :
      fractArcMap u v k ≤ u k ↔ arcStart u (k + 1) ≤ v := by
    have h1 : u k ≤ 1 := hu k
    have hc0 := arcStart_nonneg hu k
    -- `v` is not the start of the arc of `k`, so `v - arcStart u k ∈ (0, 1)`.
    have hr : arcStart u k < v := hck.lt_of_ne fun h ↦ hvS ⟨k, k.isLt, h⟩
    rw [fractArcMap, arcStart_succ]
    rcases lt_or_ge (u k) 0 with h0 | h0
    · -- A fractional part is never below a negative `u k`, and the arc of `k` is longer than `1`.
      have := Int.fract_nonneg (v - arcStart u k + u k)
      constructor <;> intro <;> linarith [hv.2]
    rcases lt_or_ge (v - arcStart u k + u k) 1 with h | h
    · rw [Int.fract_eq_self.2 ⟨by linarith, h⟩]
      constructor <;> intro <;> linarith
    · rw [← Int.fract_sub_one, Int.fract_eq_self.2 ⟨by linarith, by linarith [hv.2]⟩]
      constructor <;> intro <;> linarith [hv.2]
  refine ⟨fun h ↦ ?_, fun h ↦ Pi.le_def.2 fun k ↦ ?_⟩
  · have hle (m : ℕ) (hm : m ≤ n) : arcStart u m ≤ v := by
      induction m with
      | zero => simpa [arcStart_zero] using hv.1
      | succ m ih => exact (hk ⟨m, hm⟩ (ih (Nat.le_of_succ_le hm))).1 (h ⟨m, hm⟩)
    exact hle n le_rfl
  · exact (hk k ((monotone_arcStart hu k.isLt.le).trans h)).2
      ((monotone_arcStart hu k.isLt).trans h)

/-- The fractional-part copula on `Fin n → ℝ`, the image of the uniform law on `[0, 1)` under
`fractArcMap u`, attains `W` at any point `u ≤ 1`: off the finitely many arc starts the
orthant below `u` is the event `arcStart u n ≤ v`, of probability
`max (1 - arcStart u n) 0 = W(u)`. -/
private theorem exists_isCopula_measureReal_Iic_eq_frechetLower_fin {n : ℕ} {u : Fin n → ℝ}
    (hu : u ≤ 1) :
    ∃ C : Measure (Fin n → ℝ), IsCopula C ∧ C.real (Iic u) = frechetLower u := by
  have hf := measurable_fractArcMap u
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨(volume.restrict (Ico (0 : ℝ) 1)).map (fractArcMap u), isCopula_iff.2
    ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance,
      map_eval_map_fractArcMap u⟩, ?_⟩
  set S : Set ℝ := arcStart u '' Iio n
  have hS : volume S = 0 := ((Set.finite_Iio n).image _).measure_zero volume
  have hdiff : (fractArcMap u ⁻¹' Iic u ∩ Ico 0 1) \ S = Ico (arcStart u n) 1 \ S := by
    ext v
    simp only [mem_sdiff, mem_inter_iff, mem_preimage, mem_Iic, mem_Ico]
    constructor
    · rintro ⟨⟨h, hv⟩, hvS⟩
      exact ⟨⟨(fractArcMap_le_iff hu hv hvS).1 h, hv.2⟩, hvS⟩
    · rintro ⟨⟨h, hv⟩, hvS⟩
      have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨(arcStart_nonneg hu n).trans h, hv⟩
      exact ⟨⟨(fractArcMap_le_iff hu hv' hvS).2 h, hv'⟩, hvS⟩
  have hae : fractArcMap u ⁻¹' Iic u ∩ Ico 0 1 =ᵐ[volume] Ico (arcStart u n) 1 :=
    ((sdiff_null_ae_eq_self hS).symm.trans (by rw [hdiff])).trans (sdiff_null_ae_eq_self hS)
  rw [measureReal_def, Measure.map_apply hf measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hf), measure_congr hae, Real.volume_Ico,
    ENNReal.toReal_ofReal', frechetLower_def, arcStart_self, Fintype.card_fin]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

/-- **Pointwise sharpness of the lower Fréchet-Hoeffding bound.** For every point `u` of the cube
`[0, 1]^ι`, and more generally for every `u ≤ 1`, some copula `C` on `ι → ℝ` has distribution
function value `W(u)` at `u`, in every dimension. For three or more coordinates no single copula
does so at every point of the cube at once
(`MeasureTheory.Measure.exists_measureReal_Iic_ne_frechetLower`). -/
theorem exists_isCopula_measureReal_Iic_eq_frechetLower {u : ι → ℝ} (hu : u ≤ 1) :
    ∃ C : Measure (ι → ℝ), IsCopula C ∧ C.real (Iic u) = frechetLower u := by
  let e := Fintype.equivFin ι
  obtain ⟨C, hC, hCu⟩ :=
    exists_isCopula_measureReal_Iic_eq_frechetLower_fin (u := u ∘ e.symm) fun k ↦ hu _
  refine ⟨C.map fun y i ↦ y (e i), hC.map_comp e, ?_⟩
  rw [Measure.measureReal_map_comp_equiv_Iic, hCu, frechetLower_def, frechetLower_def,
    Fintype.card_fin]
  simp only [Function.comp_apply, e.symm.sum_comp u]

end TauCeti
