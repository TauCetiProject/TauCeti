/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Modulus
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge.Volume
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Section
public import TauCeti.LinearAlgebra.Matrix.GramSize.Head.Basic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct

/-!
# Integrals over the Heisenberg groups for a gauge

Let `F` be a place datum with a gauge `Γ` of loss `Λ`, and let `a < ϱ`. The Heisenberg group of
floor `a` is parametrised by a vector `ω` on the floors above `a` and a skew element `β`. If a
function `Φ` on it vanishes unless `n⁻¹ e*_a - e*_a` is, modulo the `e_b` with `b < a`, a unit `u`
times a vector of size `j`, then `ω / u` has size `j` and `β` lies in a set of diameter `u` times
size `j + 1`. So the integral of `Φ` is at most the modulus of `u` on floor `a` times a power of `Λ`
times the integral of a bound for `Φ` over the vectors of size `j`.

## Main results

* `TauCeti.PlaceData.Gauge.ν_le_of_sub_mem_ofSize`: the measure of a set of skew elements with
  small differences.
* `TauCeti.PlaceData.Gauge.lintegral_floorHeisenbergMeasure_le`: the bound for integrals over the
  Heisenberg group.
* `TauCeti.PlaceData.Gauge.floorSectionPoint_mem_vecsOfSize_of_isFloorNear`: over a head `p` the
  points `(star p_a) n⁻¹ e*_a` have bounded size.
* `TauCeti.PlaceData.Gauge.lintegral_indicator_floorSectionPoint_le`: the bound for integrals over
  the points `c n⁻¹ e*_a`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/QuadricVolumes.lean` (`New.Floors.Gauge.skewMeasure_le_of_sub_mem_ofSize`,
`New.Floors.Gauge.lintegral_heisenbergElem_skewMeasure_le`,
`New.Floors.Gauge.lintegral_heisenbergMeasure_le`,
`New.Floors.Gauge.sectionPoint_mem_vecsOfSize_of_isNear`,
`New.Floors.Gauge.lintegral_indicator_sectionPoint_le`).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace TauCeti

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} {F : PlaceData P ϱ hT ι m} (Γ : F.Gauge) {j : ℕ}
  (a : Fin ϱ)

/-- Extension by zero of the vector part of the Heisenberg group of floor `a`. -/
local notation "ext0" v => (Function.extend Subtype.val v 0 : BesselIndex ϱ κ → A)

namespace Gauge

/-- **Skew elements close to each other have small measure.** If all differences of elements of a
set `S` of skew elements are a unit `u` times a number of size `j + 1`, then the skew measure of `S`
is at most `|u|^{1/2} Λ^{j + 2}`. -/
theorem ν_le_of_sub_mem_ofSize [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
    [BorelSpace A] (u : Aˣ) {S : Set (skewAdjoint A)}
    (h : ∀ β ∈ S, ∀ β' ∈ S, ((u⁻¹ : Aˣ) : A) * ((β : A) - β') ∈ Γ.ofSize (j + 1)) :
    P.ν S ≤ (distribHaarChar A u : ℝ≥0∞) ^ (1 / 2 : ℝ) * (Γ.loss : ℝ≥0∞) ^ (j + 2) := by
  obtain rfl | ⟨β₀, hβ₀⟩ := S.eq_empty_or_nonempty
  · simp
  have h_sub : ∀ p ∈ S ×ˢ S,
      ((u⁻¹ : Aˣ) : A) * P.skewSplitEquiv (p - (β₀, β₀)) ∈ Γ.ofSize (1 + (j + 1) + 1) := by
    rintro ⟨β, β'⟩ ⟨hβ, hβ'⟩
    have h₁ := Γ.mul_mem Γ.τ_mul_inv_δ_mem_ofSize (h β hβ β₀ hβ₀)
    have h₂ := Γ.mem_of_le (h β' hβ' β₀ hβ₀) (show j + 1 ≤ 1 + (j + 1) by omega)
    convert Γ.add_mem h₁ h₂ using 1
    simp only [HermitianPlace.skewSplitEquiv_apply, Prod.mk_sub_mk, AddSubgroupClass.coe_sub]
    ring
  have h_inv : distribHaarChar A u⁻¹ = (distribHaarChar A u)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1
    ((P.ν_sq_le_of_sub_mem u⁻¹ (β₀, β₀) h_sub).trans ?_)
  rw [h_inv, ENNReal.coe_inv distribHaarChar_pos.ne', inv_inv, mul_pow, ← ENNReal.rpow_mul_natCast,
    ← pow_mul]
  grw [Γ.volume_ofSize_le]
  norm_num
  gcongr
  · exact_mod_cast Γ.one_le_loss
  · omega

/-- If the vector `n⁻¹ e*_a - e*_a` of `n = ν_a(u v, β)` is, modulo the `e_b` with `b < a`, `u`
times a vector of size `j`, then `v` has size `j`, and so has `(β + star(τ h(uv, uv))) / u`. -/
private theorem mem_of_sub_mem_span (u : Aˣ)
    {v : {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A} {β : skewAdjoint A}
    {w : BesselIndex ϱ κ → A}
    (h_span : floorSectionPoint a 1 (P.floorHeisenbergParam hT a (u • v, β)) -
      (Pi.single (.inr (.inr a)) 1 : BesselIndex ϱ κ → A) - w ∈
        Submodule.span A (GramSize.splitFrameVec A ϱ κ '' Set.Iio (a : ℕ)))
    (hw : ((u⁻¹ : Aˣ) : A) • w ∈ Γ.vecsOfSize j) :
    (ext0 v) ∈ Γ.vecsOfSize j ∧
      ((u⁻¹ : Aˣ) : A) * ((β : A) + star (P.τ * (star (ext0 (u • v)) ⬝ᵥ
        splitGram ϱ T *ᵥ ext0 (u • v)))) ∈ Γ.ofSize j := by
  have h_coord (i : BesselIndex ϱ κ) (hi : ∀ c : Fin ϱ, (c : ℕ) < a → i ≠ .inl c) :
      w i = (floorSectionPoint a 1 (P.floorHeisenbergParam hT a (u • v, β)) -
        (Pi.single (.inr (.inr a)) 1 : BesselIndex ϱ κ → A)) i := by
    have := GramSize.apply_eq_zero_of_mem_span_splitFrameVec h_span hi
    rw [Pi.sub_apply, sub_eq_zero] at this
    exact this.symm
  rw [P.floorSectionPoint_floorHeisenbergParam hT, one_smul] at h_coord
  rw [Γ.mem_vecsOfSize] at hw ⊢
  constructor
  · intro i
    by_cases hi : (a : ℕ) + 1 ≤ splitFloor i
    · have h_ne (c : Fin ϱ) (hc : (c : ℕ) ≤ a) : i ≠ .inl c := by
        rintro rfl
        simp at hi
        omega
      have h_star : i ≠ .inr (.inr a) := by
        rintro rfl
        simp at hi
      have := hw i
      rw [Pi.smul_apply, h_coord i fun c hc ↦ h_ne c hc.le] at this
      rw [Function.extend_val_apply (p := ((a : ℕ) + 1 ≤ splitFloor ·)) hi]
      simpa [Function.extend_val_apply (p := ((a : ℕ) + 1 ≤ splitFloor ·)) hi, h_ne a le_rfl,
        h_star, Units.smul_def] using this
    · rw [Function.extend_val_apply' (p := ((a : ℕ) + 1 ≤ splitFloor ·)) hi]
      simp
  · have := hw (.inl a)
    rw [Pi.smul_apply, h_coord _ fun c hc h ↦ by simp [Fin.ext_iff] at h; omega] at this
    rw [← Γ.neg_mem_iff]
    convert this using 1
    simp
    ring

include Γ in
/-- **Points of a section at near points.** Let `p` be a head of length `a + 1`, let `y` lie in the
box, `n` in the Heisenberg group of floor `a` and `ν` in `𝒩_{<a}`. If `w_p n ν y` is near the box at
`a + 1`, then the point `(star p_a) n⁻¹ e*_a` has size `20 (ϱ + 1)`. -/
theorem floorSectionPoint_mem_vecsOfSize_of_isFloorNear {p : ℕ → Aˣ} (hp : Γ.IsHead (a + 1) p)
    {y n ν : unitaryGroupOf (splitGram ϱ T)} (hy : y ∈ F.box) (hn : n ∈ floorUnipotent ϱ T a)
    (hν : ν ∈ unipotentBelow ϱ T a)
    (h_near : IsFloorNear F.box (a + 1)
      (splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T * (n * ν) * y)) :
    floorSectionPoint a (star (p a : A)) n ∈ Γ.vecsOfSize (20 * (ϱ + 1)) := by
  obtain ⟨η, hη, h_box⟩ := isFloorNear_iff.1 h_near
  have hs : (n * ν)⁻¹ ∈ partialUnitriangularSubgroup ϱ T (a + 1) := by
    refine inv_mem (mul_mem ?_ ?_)
    · exact unipotentBelow_le_partialUnitriangularSubgroup _ _ (mem_floorUnipotent.1 hn).2
    · exact unipotentBelow_le_partialUnitriangularSubgroup _ _ hν
  have h_star : (splitWeylElement (a + 1) (fun b : Fin ϱ ↦ (star p) b) T)⁻¹ =
      splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T := by
    rw [splitWeylElement_inv]
    congr 1
    ext b
    simp
  obtain ⟨h_unit, -, h_col⟩ := hp.star.mem_ofSize_of_splitWeylElement Γ.toGramSize F.isUnit_gram
    (Nat.succ_le_of_lt a.is_lt) (g := n * ν * y) hη
    (Γ.mem_matsOfSize_of_mem_box (by simpa only [h_star, mul_assoc] using h_box)) hs
    (Γ.mem_matsOfSize_of_mem_box (by rwa [inv_mul_cancel_left])) (a := a) (Nat.lt_succ_self _)
  have h_vanish {i : BesselIndex ϱ κ} (hi : splitFloor i < a) :
      floorSectionPoint a (star (p a : A)) n i = 0 :=
    floorSectionPoint_apply_of_splitFloor_lt _ (mem_floorUnipotent.1 hn).1 hi
  refine Γ.mem_vecsOfSize.2 fun i ↦ ?_
  by_cases hi : ∃ c : Fin ϱ, (c : ℕ) < a ∧ i = .inl c
  · obtain ⟨c, hc, rfl⟩ := hi
    rw [h_vanish (by simpa using hc)]
    simp
  · push Not at hi
    rw [← mulVec_apply_of_mem_unipotentBelow (inv_mem hν)
      (fun c hc ↦ h_vanish (by simpa using hc)) hi]
    have h_mul := congrFun (floorSectionPoint_mul a (star (p a : A)) n ν) i
    rw [← h_mul, floorSectionPoint_def, mulVec_single_one, Pi.smul_apply, smul_eq_mul]
    exact Γ.mem_of_le (Γ.mul_mem (by simpa using h_unit) (h_col i)) (by omega)

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- The integral over the skew variable `β`, for a fixed vector `u v`: it vanishes unless `v` has
size `j`, and the `β` that contribute differ by `u` times numbers of size `j + 1`. -/
private theorem lintegral_skew_le {Φ : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞}
    {Ψ : (BesselIndex ϱ κ → A) → ℝ≥0∞} (u : Aˣ)
    (hΦ : ∀ t, Φ (P.floorHeisenbergParam hT a t) ≠ 0 →
      (∃ w : BesselIndex ϱ κ → A,
        floorSectionPoint a 1 (P.floorHeisenbergParam hT a t) - Pi.single (.inr (.inr a)) 1 - w ∈
          Submodule.span A (GramSize.splitFrameVec A ϱ κ '' Set.Iio (a : ℕ)) ∧
        ((u⁻¹ : Aˣ) : A) • w ∈ Γ.vecsOfSize j) ∧
      Φ (P.floorHeisenbergParam hT a t) ≤ Ψ (((u⁻¹ : Aˣ) : A) • ext0 t.1))
    (v : {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A) :
    ∫⁻ β, Φ (P.floorHeisenbergParam hT a (u • v, β)) ∂P.ν ≤
      (distribHaarChar A u : ℝ≥0∞) ^ (1 / 2 : ℝ) * (Γ.loss : ℝ≥0∞) ^ (j + 2) *
        (Γ.vecsOfSize j).indicator Ψ (ext0 v) := by
  have h_ext : (ext0 (u • v)) = (u : A) • ext0 v := by
    simpa [Units.smul_def] using
      Function.extend_smul (u : A) Subtype.val v (0 : BesselIndex ϱ κ → A)
  let S := Function.support fun β ↦ Φ (P.floorHeisenbergParam hT a (u • v, β))
  have h_supp (β : skewAdjoint A) (hβ : β ∈ S) : (ext0 v) ∈ Γ.vecsOfSize j ∧
      ((u⁻¹ : Aˣ) : A) * ((β : A) + star (P.τ * (star (ext0 (u • v)) ⬝ᵥ
        splitGram ϱ T *ᵥ ext0 (u • v)))) ∈ Γ.ofSize j := by
    obtain ⟨w, h_span, hw⟩ := (hΦ _ hβ).1
    exact Γ.mem_of_sub_mem_span a u h_span hw
  have h_diff : ∀ β ∈ S, ∀ β' ∈ S, ((u⁻¹ : Aˣ) : A) * ((β : A) - β') ∈ Γ.ofSize (j + 1) := by
    intro β hβ β' hβ'
    have := Γ.sub_mem (h_supp β hβ).2 (h_supp β' hβ').2
    rwa [← mul_sub, add_sub_add_right_eq_sub] at this
  grw [← setLIntegral_eq_of_support_subset (s := S) .rfl, ← Γ.ν_le_of_sub_mem_ofSize u h_diff,
    mul_comm, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun β hβ ↦ ?_
  rw [Set.indicator_of_mem (h_supp β hβ).1]
  simpa [h_ext, smul_smul] using (hΦ _ hβ).2

/-- **Integration over a Heisenberg group.** Let `u` be a unit and `Ψ` a measurable function on the
vectors. Suppose that wherever `Φ` does not vanish at `n = ν_a(ω, β)`, the vector
`n⁻¹ e*_a - e*_a` is, modulo the `e_b` with `b < a`, `u` times a vector of size `j`, and `Φ n` is at
most `Ψ (ω / u)`. Then the integral of `Φ` over the Heisenberg group of floor `a` is at most the
modulus of `u` on floor `a` times `Λ^{j + 2}` times the integral of `Ψ` over the vectors of size `j`
orthogonal to the first `a + 1` hyperbolic pairs. -/
theorem lintegral_floorHeisenbergMeasure_le {Φ : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞}
    {Ψ : (BesselIndex ϱ κ → A) → ℝ≥0∞} (hΨ : Measurable Ψ) (u : Aˣ)
    (hΦ : ∀ t, Φ (P.floorHeisenbergParam hT a t) ≠ 0 →
      (∃ w : BesselIndex ϱ κ → A,
        floorSectionPoint a 1 (P.floorHeisenbergParam hT a t) - Pi.single (.inr (.inr a)) 1 - w ∈
          Submodule.span A (GramSize.splitFrameVec A ϱ κ '' Set.Iio (a : ℕ)) ∧
        ((u⁻¹ : Aˣ) : A) • w ∈ Γ.vecsOfSize j) ∧
      Φ (P.floorHeisenbergParam hT a t) ≤ Ψ (((u⁻¹ : Aˣ) : A) • ext0 t.1)) :
    ∫⁻ n, Φ n ∂P.floorHeisenbergMeasure hT a ≤
      floorModulus ϱ κ a u * (Γ.loss : ℝ≥0∞) ^ (j + 2) *
        ∫⁻ x in Γ.vecsOfSize j, Ψ x ∂floorVolume A ϱ (κ ⊕ Unit) (a + 1) := by
  have := P.isAddHaarMeasure_volume
  have := P.sigmaFinite_volume
  set r := Fintype.card κ + 1 + 2 * (ϱ - (a + 1))
  have h_card : Fintype.card {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} = r := by
    rw [card_subtype_le_splitFloor a.is_lt]
    simp [r]
  have h_scale : (volume : Measure ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A)).map
      (u • ·) = (distribHaarChar A u ^ r)⁻¹ • volume := by
    rw [Measure.map_smul_eq_inv_distribHaarChar_smul, distribHaarChar_pi, Finset.prod_const,
      Finset.card_univ, h_card]
  have h_pos : distribHaarChar A u ^ r ≠ 0 := pow_ne_zero _ distribHaarChar_pos.ne'
  have h_subst (f : ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A) → ℝ≥0∞) :
      ∫⁻ ω, f ω = (distribHaarChar A u : ℝ≥0∞) ^ r * ∫⁻ v, f (u • v) := by
    rw [← (measurableEmbedding_const_smul u).lintegral_map, h_scale, lintegral_smul_measure,
      ENNReal.smul_def, ENNReal.coe_inv h_pos, smul_eq_mul, ← mul_assoc, ENNReal.coe_pow,
      ENNReal.mul_inv_cancel (by simpa using h_pos) (by simp), one_mul]
  have h_ind : Measurable ((Γ.vecsOfSize j).indicator Ψ) :=
    hΨ.indicator (Γ.measurableSet_vecsOfSize j)
  have h_ext : Measurable fun v : {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A ↦
      ext0 v := TauCeti.MeasureTheory.measurable_extend _ _
  have h_ind_ext := h_ind.comp h_ext
  simp only [Function.comp_def] at h_ind_ext
  have h_mod : (floorModulus ϱ κ a u : ℝ≥0∞) =
      (distribHaarChar A u : ℝ≥0∞) ^ r * (distribHaarChar A u : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [floorModulus_apply, NNReal.rpow_add distribHaarChar_pos.ne', NNReal.rpow_natCast,
      ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_rpow_of_ne_zero distribHaarChar_pos.ne']
  calc ∫⁻ n, Φ n ∂P.floorHeisenbergMeasure hT a
    _ = ∫⁻ p, Φ (P.floorHeisenbergParam hT a p) ∂volume.prod P.ν := by
      rw [P.floorHeisenbergMeasure_def,
        (P.measurableEmbedding_floorHeisenbergParam hT a).lintegral_map]
    _ ≤ ∫⁻ ω, ∫⁻ β, Φ (P.floorHeisenbergParam hT a (ω, β)) ∂P.ν := lintegral_prod_le _
    _ = (distribHaarChar A u : ℝ≥0∞) ^ r *
        ∫⁻ v, ∫⁻ β, Φ (P.floorHeisenbergParam hT a (u • v, β)) ∂P.ν := h_subst _
    _ ≤ (distribHaarChar A u : ℝ≥0∞) ^ r * ∫⁻ v, (distribHaarChar A u : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (Γ.loss : ℝ≥0∞) ^ (j + 2) * (Γ.vecsOfSize j).indicator Ψ (ext0 v) := by
      gcongr with v
      exact Γ.lintegral_skew_le a u hΦ v
    _ = _ := by
      rw [lintegral_const_mul _ h_ind_ext, ← lintegral_map h_ind h_ext,
        ← floorVolume_def,
        lintegral_indicator (Γ.measurableSet_vecsOfSize j), h_mod]
      ring

/-- **Integration over a section.** For a unit `c` and a measurable function `φ` of the free
products, the integral over the `n` of the Heisenberg group of floor `a` for which `c n⁻¹ e*_a` has
size `j` is at most the modulus of `c⁻¹` on floor `a` times a power of the loss times the integral
of `φ` over the vectors of size `j + 5`. -/
theorem lintegral_indicator_floorSectionPoint_le {φ : (FreeIndex ι m → A) → ℝ≥0∞}
    (hφ : Measurable φ) (c : Aˣ) :
    ∫⁻ n, (Γ.vecsOfSize j).indicator (fun y ↦ φ ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ y))
        (floorSectionPoint a (c : A) n) ∂P.floorHeisenbergMeasure hT a ≤
      floorModulus ϱ κ a c⁻¹ * (Γ.loss : ℝ≥0∞) ^ (j + 3) *
        ((Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (j + 7)) * ∫⁻ w in Γ.vecsOfSize (j + 5), φ w) := by
  have h_neg : distribHaarChar A (-1 : Aˣ) = 1 := by
    have h : distribHaarChar A (-1 : Aˣ) ^ 2 = 1 := by rw [← map_pow]; simp
    exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 h
  have h_mod : floorModulus ϱ κ a (-c)⁻¹ = floorModulus ϱ κ a c⁻¹ := by
    rw [floorModulus_apply, floorModulus_apply, ← neg_one_mul c, _root_.mul_inv_rev, map_mul,
      inv_neg_one, h_neg, mul_one]
  have h_meas : Measurable fun y : BesselIndex ϱ κ → A ↦
      φ ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ y) :=
    hφ.comp (continuous_const.matrix_mulVec
      (continuous_const.matrix_mulVec continuous_id)).measurable
  refine (Γ.lintegral_floorHeisenbergMeasure_le (j := j + 1) a h_meas (-c)⁻¹
    fun t h_ne ↦ ?_).trans ?_
  · have h_size : floorSectionPoint a (c : A) (P.floorHeisenbergParam hT a t) ∈ Γ.vecsOfSize j :=
      Set.mem_of_indicator_ne_zero h_ne
    have hc : (c : A) ∈ Γ.ofSize j := by
      simpa [P.floorSectionPoint_floorHeisenbergParam hT, extend_floor_apply_eStar] using
        Γ.mem_vecsOfSize.1 h_size (.inr (.inr a))
    refine ⟨⟨_, by rw [sub_self]; exact zero_mem _, ?_⟩, ?_⟩
    · have h₁ : (c : A) • (Pi.single (.inr (.inr a)) 1 : BesselIndex ϱ κ → A) ∈
          Γ.vecsOfSize j :=
        Γ.smul_mem_vecsOfSize (i := j) (j := 0) hc (by simp)
      convert Γ.sub_mem_vecsOfSize h₁ h_size using 1
      rw [inv_inv, Units.val_neg, neg_smul, smul_sub, smul_floorSectionPoint, mul_one, neg_sub]
    · rw [Set.indicator_of_mem h_size, inv_inv]
      refine le_of_eq (congrArg φ (F.conjTranspose_freeVectors_mulVec_congr fun i ↦ ?_))
      simp [P.floorSectionPoint_floorHeisenbergParam hT]
  · rw [h_mod]
    gcongr
    exact (Γ.isSolvedOnFloor_floorVolume (Nat.succ_le_of_lt a.is_lt)).setLIntegral_le hφ

end Gauge

end PlaceData

end TauCeti
