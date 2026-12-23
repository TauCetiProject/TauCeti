/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl
public import TauCeti.LinearAlgebra.Matrix.GramSize.Lengths
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.GramSize.Head.Basic
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.MeasureTheory.Group.Convolution.LIntegral

/-!
# Cut Bessel functions and the data of the floor forms

This file sets up the objects of the floor forms of a place datum `F`
(`ShortGRH/PairsOfFramesAtOnePlace/README.md` §3.2): Bessel and cut Bessel functions, the
correlation `⟪W x, W (d y)⟫` of two points, the head density `κ_j` of two heads, the squared norm
of the pairing, and the active points and deep vectors at a position.

## Main definitions

* `TauCeti.frameCorrelation`: the kernel `⟪W x, W (d y)⟫`.
* `TauCeti.HermitianPlace.IsBessel`: `W` is bounded, strongly measurable and transforms under the
  Bessel unipotent group `besselU ϱ T` by the character `ψ (η σ₀(u))`.
* `TauCeti.PlaceData.IsCut`: a Bessel function of frequency `F.level⁻¹` that vanishes off the
  translates of the box by `besselU ϱ T`.
* `TauCeti.PlaceData.headDensity`: the density `κ_j` of two heads.
* `TauCeti.PlaceData.pairingNormSq`: the squared `L²` norm of `⟪W x, W y⟫` over `U \ G`.
* `TauCeti.PlaceData.IsActive`, `TauCeti.PlaceData.HasDeepVector`: active points and deep vectors.

## Main results

* `TauCeti.besselU_le_unipotentBelow`: the Bessel unipotent group lies in `𝒩_{<ϱ}`.
* `TauCeti.PlaceData.headDensity_succ_update`: replacing the entry `a` of both heads by `c`
  multiplies the head density up to `a + 1` by `|c|^{d_a}`.
* `TauCeti.PlaceData.Gauge.mem_matsOfSize_of_ne_zero`: the integrands of the orbital integrals at
  heads of length `ϱ` vanish off a compact set of bounded entries.
* `TauCeti.PlaceData.Gauge.inner_besselOrbitalIntegral`: the inner product of two orbital
  integrals as an integral over two copies of the group (§3.2 (d)).
* `TauCeti.PlaceData.IsCut.isFloorNear_of_ne_zero`: a cut Bessel function vanishes off the points
  near the box.
* `TauCeti.PlaceData.IsCut.measurable_frameCorrelation`: the correlation is jointly measurable.
* `TauCeti.PlaceData.quotientMeasureFrom_setOf_isFloorNear_le`: if each floor gives the points
  near the box mass at most `V`, then `θ_{≥l}` gives them mass at most `V^{ϱ+2-l}`.
* `TauCeti.PlaceData.IsActive.exists_unit_mem_stableProducts`: over two heads of length `j`, each
  `e_a` with `a < j` is shallow at an active point.
* `TauCeti.PlaceData.HasDeepVector.pow_mul_measure_setOf_isActive_le`: at a position with a deep
  vector, the mass of the active points is bounded by moments of the depths.

## References

Adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean): the
definitions, `New.Floors.Gauge.hasMatrixSize_of_ne_zero` and
`New.Floors.Gauge.inner_besselOrbitalIntegral` from `src/New/Spanning/Frames/Densities.lean`,
`quotientMeasureFrom_isNear_le` from `src/New/Spanning/Frames/Correlations.lean`, and
`New.Floors.FloorGroups.unipotentBelow_eq_besselU` from
`src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`.
-/

@[expose] public section

open MeasureTheory Measure Matrix Set ComplexConjugate
open scoped ENNReal InnerProductSpace

namespace TauCeti

section Level

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The unipotent Bessel group lies in `𝒩_{<ϱ}`. -/
theorem besselU_le_unipotentBelow : besselU ϱ T ≤ unipotentBelow ϱ T ϱ := by
  have h_level (i : BesselIndex ϱ κ) :
      (if besselFloor i < ϱ then splitLevel i else ϱ) = splitLevel i := by
    split_ifs with h
    · rfl
    · exact (splitLevel_eq_of_le_besselFloor (not_lt.1 h)).symm
  intro u hu
  refine mem_unipotentBelow.2 fun i j hij ↦ ?_
  rw [h_level, h_level] at hij
  exact (blockUnitriangular_iff_forall_le.1 ((mem_besselU ϱ T).1 hu)) i j hij

end Level

/-- The correlation `⟪W x, W (d * y)⟫` of two points, the second translated by `d`. -/
noncomputable def frameCorrelation {G I : Type*} [Mul G] [Fintype I] (W : G → EuclideanSpace ℂ I)
    (d x y : G) : ℂ :=
  ⟪W x, W (d * y)⟫_ℂ

theorem frameCorrelation_def {G I : Type*} [Mul G] [Fintype I] (W : G → EuclideanSpace ℂ I)
    (d x y : G) : frameCorrelation W d x y = ⟪W x, W (d * y)⟫_ℂ := (rfl)

@[simp]
theorem frameCorrelation_one {G I : Type*} [MulOneClass G] [Fintype I]
    (W : G → EuclideanSpace ℂ I) (x y : G) : frameCorrelation W 1 x y = ⟪W x, W y⟫_ℂ := by
  rw [frameCorrelation_def, one_mul]

namespace PlaceData

/-- The **head density** `κ_j` of two heads `p`, `q`: the product over `a < j` of
`|p_a q_a|^{d_a / 2}` with `d_a = #κ + 1 + 2 (ϱ - (a + 1))`, where `|·| = distribHaarChar A`. The
power `d_a / 2` is the `d_a`-th power of a square root. -/
noncomputable def headDensity {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [LocallyCompactSpace A] (ϱ : ℕ) (κ : Type*) [Fintype κ] (j : ℕ) (p q : ℕ → Aˣ) : ℝ≥0∞ :=
  ∏ a ∈ Finset.range j,
    ((distribHaarChar A (p a * q a) : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))

@[simp]
theorem headDensity_zero {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [LocallyCompactSpace A] (ϱ : ℕ) (κ : Type*) [Fintype κ] (p q : ℕ → Aˣ) :
    headDensity ϱ κ 0 p q = 1 := by
  simp [headDensity]

/-- The head density of `r`, `s` with the common entry `c` at `a`, up to `a + 1`, is that up to
`a` times `|c|^d`. -/
theorem headDensity_succ_update {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [LocallyCompactSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] (r s : ℕ → Aˣ)
    (a : Fin ϱ) (c : Aˣ) :
    headDensity ϱ κ ((a : ℕ) + 1) (Function.update r a c) (Function.update s a c) =
      headDensity ϱ κ a r s *
        (distribHaarChar A c : ℝ≥0∞) ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1))) := by
  rw [headDensity, headDensity, Finset.prod_range_succ]
  congr 1
  · exact Finset.prod_congr rfl fun b hb ↦ by
      rw [Function.update_of_ne (by simp at hb; omega),
        Function.update_of_ne (by simp at hb; omega)]
  · rw [Function.update_self, Function.update_self, map_mul, ENNReal.coe_mul, ← pow_two,
      ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul]
    norm_num

end PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} {I : Type*} [Fintype I]

namespace HermitianPlace

variable (P) in
/-- `W` is a **Bessel function of frequency `η`**: strongly measurable, bounded, and
`W (u x) = ψ (η σ₀(u)) W x` for `u` in `besselU ϱ T`, where `σ₀ = besselSimpleRootSum`. -/
structure IsBessel (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I) (η : Aˣ) : Prop where
  /-- A Bessel function is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable W
  /-- A Bessel function is bounded. -/
  exists_norm_le : ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C
  /-- Left translation by `u ∈ besselU ϱ T` multiplies `W` by `ψ (η σ₀(u))`. -/
  map_unipotent_mul : ∀ u ∈ besselU ϱ T, ∀ x,
    W (u * x) = (P.ψ ((η : A) * besselSimpleRootSum u) : ℂ) • W x

end HermitianPlace

namespace PlaceData

variable (F : PlaceData P ϱ hT ι m)

/-- `W` is a **cut Bessel function** for `F`: Bessel of frequency `F.level⁻¹`, and zero at `x`
unless `u x` lies in the box for some `u ∈ besselU ϱ T`. -/
structure IsCut (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I) : Prop
    extends P.IsBessel W F.level⁻¹ where
  /-- `W` vanishes off the translates of the box by `besselU ϱ T`. -/
  exists_mul_mem_box : ∀ {x}, W x ≠ 0 → ∃ u ∈ besselU ϱ T, u * x ∈ F.box

/-- The squared `L²` norm of `⟪W x, W y⟫` for `F.quotientMeasureFrom 0` in both variables, which
stands for integration over `U \ G`. -/
noncomputable def pairingNormSq (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I) :
    ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖⟪W x, W y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0

/-- At the position `x`, the point `y` is **active** for the heads `p`, `q`: `⟪W y, W (y x)⟫ ≠ 0`,
and both points are near the box at `j` once the Weyl elements are undone. -/
structure IsActive (j : ℕ) (p q : ℕ → Aˣ) (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x y : unitaryGroupOf (splitGram ϱ T)) : Prop where
  /-- The correlation of the two points is not zero. -/
  inner_ne_zero : ⟪W y, W (y * x)⟫_ℂ ≠ 0
  /-- The point `w_p⁻¹ y` is near at `j`. -/
  isFloorNear_left : IsFloorNear F.box j ((splitWeylElement j (fun b : Fin ϱ ↦ p b) T)⁻¹ * y)
  /-- The point `w_q⁻¹ y x` is near at `j`. -/
  isFloorNear_right :
    IsFloorNear F.box j ((splitWeylElement j (fun b : Fin ϱ ↦ q b) T)⁻¹ * (y * x))

/-- At the position `x`, every active point `y` has a frame vector `e_a`, `j ≤ a`, whose depth
`F.depth a y x` is at least `D`. -/
def HasDeepVector (j : ℕ) (p q : ℕ → Aˣ) (W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I)
    (x : unitaryGroupOf (splitGram ϱ T)) (D : ℝ≥0∞) : Prop :=
  ∀ y, F.IsActive j p q W x y → ∃ a : Fin ϱ, j ≤ a ∧ D ≤ F.depth a y x

variable {F}

/-- At the position `x`, every active point has a frame vector `e_a`, `j ≤ a`, of depth at least
`σ⁻¹` if and only if it has one whose set of stable products has volume at most `σ`. -/
theorem hasDeepVector_inv_iff {j : ℕ} {p q : ℕ → Aˣ}
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} {x : unitaryGroupOf (splitGram ϱ T)}
    {σ : ℝ≥0∞} :
    F.HasDeepVector j p q W x σ⁻¹ ↔ ∀ y, F.IsActive j p q W x y → ∃ a : Fin ϱ, j ≤ a ∧
      volume (stableProducts (splitGram ϱ T) (GramSize.splitFrameVec A ϱ κ) F.closePairs a
        (y : GL (BesselIndex ϱ κ) A) x) ≤ σ := by
  simp only [HasDeepVector, depth_def, stableDepth_def, ENNReal.inv_le_inv]

/-- A cut Bessel function vanishes off the points near the box at `j`, for every `j`. -/
theorem IsCut.isFloorNear_of_ne_zero {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I}
    (hW : F.IsCut W) (j : ℕ) {x : unitaryGroupOf (splitGram ϱ T)} (h : W x ≠ 0) :
    IsFloorNear F.box j x := by
  obtain ⟨u, hu, hu_box⟩ := hW.exists_mul_mem_box h
  exact isFloorNear_iff.2 ⟨u, besselU_le_partialUnitriangularSubgroup j hu, hu_box⟩

/-- **Active points have shallow first vectors.** Let `1 / M` have size `1`, let `W` be a cut Bessel
function and `p`, `q` heads of length `j`. If `y` is active at the position `x`, then for `a < j`
some unit whose inverse has size `10 (ϱ + 1)` is a stable product of `e_a` at `y` and `y x`. -/
theorem IsActive.exists_unit_mem_stableProducts (Γ : F.Gauge)
    (hM : ((F.level⁻¹ : Aˣ) : A) ∈ Γ.ofSize 1) {j : ℕ} {p q : ℕ → Aˣ} (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I}
    (hW : F.IsCut W) {x y : unitaryGroupOf (splitGram ϱ T)} (h : F.IsActive j p q W x y)
    {a : Fin ϱ} (ha : (a : ℕ) < j) :
    ∃ c : Aˣ, (c : A) ∈ stableProducts (splitGram ϱ T) (GramSize.splitFrameVec A ϱ κ) F.closePairs a
        (y : GL (BesselIndex ϱ κ) A) x ∧ ((c⁻¹ : Aˣ) : A) ∈ Γ.ofSize (10 * (ϱ + 1)) :=
  Γ.exists_unit_mem_stableProducts hM hp hq
    (hW.isFloorNear_of_ne_zero j fun h_zero ↦ h.inner_ne_zero (by rw [h_zero, inner_zero_left]))
    (hW.isFloorNear_of_ne_zero j fun h_zero ↦ h.inner_ne_zero (by rw [h_zero, inner_zero_right]))
    h.isFloorNear_left h.isFloorNear_right ha

/-- Let `W` be a cut Bessel function, `p` a head of length `ϱ` and `x ∈ H_ϱ`. If `W y ≠ 0` and
`W ((w_p x)⁻¹ y) ≠ 0`, then the entries of `y` have size `60 (ϱ + 1)²`. -/
theorem Gauge.mem_matsOfSize_of_ne_zero (Γ : F.Gauge)
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : F.IsCut W) {p : ℕ → Aˣ}
    (hp : Γ.IsHead ϱ p) {x : unitaryGroupOf (splitGram ϱ T)}
    (hx : x ∈ floorFixingSubgroup ϱ T ϱ) {y : unitaryGroupOf (splitGram ϱ T)} (hy : W y ≠ 0)
    (hy' : W ((splitWeylElement ϱ (fun b : Fin ϱ ↦ p b) T * x)⁻¹ * y) ≠ 0) :
    ((y : GL (BesselIndex ϱ κ) A) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) ∈
      Γ.matsOfSize (60 * (ϱ + 1) ^ 2) := by
  obtain ⟨u, hu, hu_box⟩ := hW.exists_mul_mem_box hy
  obtain ⟨u', hu', hu'_box⟩ := hW.exists_mul_mem_box hy'
  have hη : u' * x⁻¹ ∈ partialUnitriangularSubgroup ϱ T ϱ :=
    mul_mem (besselU_le_partialUnitriangularSubgroup ϱ hu')
      (floorFixingSubgroup_le_partialUnitriangularSubgroup ϱ (inv_mem hx))
  refine (hp.mem_matsOfSize_of_splitWeylElement Γ.toGramSize hT F.isUnit_gram le_rfl hη ?_
    (besselU_le_unipotentBelow hu) (Γ.mem_matsOfSize_of_mem_box hu_box)).1
  have h := Γ.mem_matsOfSize_of_mem_box hu'_box
  rwa [_root_.mul_inv_rev, ← mul_assoc, ← mul_assoc] at h

section Integration

variable [PolishSpace A] [BorelSpace A] [ContinuousStar A]

/-- **Active points are rare at a position with a deep vector.** If every active point `y` at `x`
has a frame vector `e_a`, `j ≤ a`, of depth at least `D`, then `D^s` times the mass of the active
points is at most the sum over `j ≤ a` of the integrals of `depth_a(y, x)^s`, for every measure
`μ`. -/
theorem HasDeepVector.pow_mul_measure_setOf_isActive_le {j : ℕ} {p q : ℕ → Aˣ}
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} {x : unitaryGroupOf (splitGram ϱ T)}
    {D : ℝ≥0∞} (h : F.HasDeepVector j p q W x D) (μ : Measure (unitaryGroupOf (splitGram ϱ T)))
    (s : ℕ) :
    D ^ s * μ {y | F.IsActive j p q W x y} ≤
      ∑ a : Fin ϱ with j ≤ a.val, ∫⁻ y, F.depth a y x ^ s ∂μ := by
  have h_subset : {y | F.IsActive j p q W x y} ⊆
      ⋃ a ∈ Finset.univ.filter fun a : Fin ϱ ↦ j ≤ a.val, {y | D ^ s ≤ F.depth a y x ^ s} := by
    intro y hy
    obtain ⟨a, ha, hD⟩ := h y hy
    simp only [mem_iUnion]
    exact ⟨a, by simpa using ha, pow_le_pow_left hD s⟩
  calc D ^ s * μ {y | F.IsActive j p q W x y}
      ≤ D ^ s * ∑ a : Fin ϱ with j ≤ a.val, μ {y | D ^ s ≤ F.depth a y x ^ s} := by
        gcongr
        exact (measure_mono h_subset).trans (measure_biUnion_finset_le _ _)
    _ = ∑ a : Fin ϱ with j ≤ a.val, D ^ s * μ {y | D ^ s ≤ F.depth a y x ^ s} :=
        Finset.mul_sum ..
    _ ≤ ∑ a : Fin ϱ with j ≤ a.val, ∫⁻ y, F.depth a y x ^ s ∂μ :=
        Finset.sum_le_sum fun a _ ↦ mul_meas_ge_le_lintegral
          ((F.measurable_depth a measurable_id measurable_const).pow_const s) _

/-- If every floor gives the points near the box mass at most `V`, then `θ_{≥l}` gives the `g` with
`g c` near the box at the top mass at most `V^{ϱ+2-l}`. -/
theorem quotientMeasureFrom_setOf_isFloorNear_le {V : ℝ≥0∞} (hV : ∀ a : ℕ, F.FloorMassLe a 1 V)
    (l : ℕ) (c : unitaryGroupOf (splitGram ϱ T)) :
    F.quotientMeasureFrom l {g | IsFloorNear F.box (ϱ + 2) (g * c)} ≤ V ^ (ϱ + 2 - l) := by
  -- Peel off the lowest floor `l`, which gives mass at most `V`.
  induction h : ϱ + 2 - l generalizing l c with
  | zero =>
    rw [F.quotientMeasureFrom_of_gt (by omega), pow_zero]
    exact prob_le_one
  | succ i ih =>
    have h_near (j : ℕ) (c : unitaryGroupOf (splitGram ϱ T)) :
        MeasurableSet {g : unitaryGroupOf (splitGram ϱ T) | IsFloorNear F.box j (g * c)} :=
      measurable_mul_const c (isClosed_setOf_isFloorNear F.isCompact_box j).measurableSet
    set N := {σ : unitaryGroupOf (splitGram ϱ T) | IsFloorNear F.box (l + 1) (σ * c)}
    have h_mass (σ : unitaryGroupOf (splitGram ϱ T)) :
        F.quotientMeasureFrom (l + 1) {x | IsFloorNear F.box (ϱ + 2) (x * σ * c)} ≤
          N.indicator (fun _ ↦ V ^ i) σ := by
      by_cases hσ : σ ∈ N
      · rw [indicator_of_mem hσ]
        simpa only [mul_assoc] using ih (l + 1) (σ * c) (by omega)
      · -- Off `N`, no point `x σ c` with `x ∈ G_{l+1}` is near at the top.
        rw [indicator_of_notMem hσ]
        refine le_of_eq (measure_mono_null (fun x hx ↦ ?_)
          (ae_iff.1 (F.ae_quotientMeasureFrom_mem_floorFixingSubgroup (l + 1))))
        intro hmem
        refine hσ (IsFloorNear.of_floorFixingSubgroup_mul (K := F.box) (i := ϱ + 2) ?_ hmem
          (by omega))
        simpa only [mem_ofPred_eq, mul_assoc] using hx
    calc F.quotientMeasureFrom l {g | IsFloorNear F.box (ϱ + 2) (g * c)}
        = ∫⁻ σ, F.quotientMeasureFrom (l + 1) {x | IsFloorNear F.box (ϱ + 2) (x * σ * c)}
            ∂F.floorMeasure l := by
          rw [F.quotientMeasureFrom_eq_mconv (by omega), mconv_apply_eq_lintegral (h_near _ c)]
          rfl
      _ ≤ ∫⁻ σ, N.indicator (fun _ ↦ V ^ i) σ ∂F.floorMeasure l := lintegral_mono h_mass
      _ = V ^ i * F.floorMeasure l N := lintegral_indicator_const (h_near _ c) _
      _ ≤ V ^ i * V := by
          gcongr
          simpa [N] using floorMassLe_iff.1 (hV l) c
      _ = V ^ (i + 1) := (pow_succ V i).symm

omit [ContinuousStar A] in
/-- For a cut Bessel function `W`, the kernel `⟪W x, W (d y)⟫` is jointly measurable. -/
theorem IsCut.measurable_frameCorrelation
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : F.IsCut W)
    (d : unitaryGroupOf (splitGram ϱ T)) : Measurable ↿(frameCorrelation W d) := by
  have hW_meas : Measurable W := hW.stronglyMeasurable.measurable
  change Measurable fun z : unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T) ↦
    ⟪W z.1, W (d * z.2)⟫_ℂ
  exact Measurable.inner (hW_meas.comp measurable_fst)
    (hW_meas.comp ((measurable_const_mul d).comp measurable_snd))

/-- **The inner product of two orbital integrals.** Let `W` be a continuous cut Bessel function,
`μ` a measure that is finite on compact sets, `p`, `q` heads of length `ϱ` and `x ∈ H_ϱ`. Then
`⟪J(w_p x), J(w_q x)⟫` is the `μ × μ`-integral of
`⟪W y, W y'⟫ conj ⟪W ((w_p x)⁻¹ y), W ((w_q x)⁻¹ y')⟫`, where
`J(γ) = ∫ W(y) ⊗ W(γ⁻¹ y)^* dμ(y)` is `besselOrbitalIntegral μ W γ`. -/
theorem Gauge.inner_besselOrbitalIntegral (Γ : F.Gauge)
    {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I} (hW : F.IsCut W) (hWc : Continuous W)
    {μ : Measure (unitaryGroupOf (splitGram ϱ T))} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {p q : ℕ → Aˣ} (hp : Γ.IsHead ϱ p) (hq : Γ.IsHead ϱ q) {x : unitaryGroupOf (splitGram ϱ T)}
    (hx : x ∈ floorFixingSubgroup ϱ T ϱ) :
    ⟪besselOrbitalIntegral μ W (splitWeylElement ϱ (fun b : Fin ϱ ↦ p b) T * x),
      besselOrbitalIntegral μ W (splitWeylElement ϱ (fun b : Fin ϱ ↦ q b) T * x)⟫_ℂ =
      ∫ z, ⟪W z.1, W z.2⟫_ℂ *
        conj ⟪W ((splitWeylElement ϱ (fun b : Fin ϱ ↦ p b) T * x)⁻¹ * z.1),
          W ((splitWeylElement ϱ (fun b : Fin ϱ ↦ q b) T * x)⁻¹ * z.2)⟫_ℂ ∂μ.prod μ := by
  -- The coordinate `i` of the orbital integral at `w_r x` is the integral of `f r i`.
  let f (r : ℕ → Aˣ) (i : I × I) (y : unitaryGroupOf (splitGram ϱ T)) : ℂ :=
    W y i.1 * conj (W ((splitWeylElement ϱ (fun b : Fin ϱ ↦ r b) T * x)⁻¹ * y) i.2)
  -- For a head `r`, `f r i` is continuous and vanishes off a compact set of bounded entries.
  have h_compact : IsCompact {y : unitaryGroupOf (splitGram ϱ T) |
      ((y : GL (BesselIndex ϱ κ) A) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A) ∈
        Γ.matsOfSize (60 * (ϱ + 1) ^ 2)} :=
    (unitaryGroupOf.isClosedEmbedding_val (isUnit_splitGram ϱ F.isUnit_gram)).isCompact_preimage
      (Γ.isCompact_matsOfSize _)
  have h_integrable {r : ℕ → Aˣ} (hr : Γ.IsHead ϱ r) (i : I × I) : Integrable (f r i) μ := by
    have h_cont : Continuous (f r i) := by
      refine ((PiLp.continuous_apply 2 _ i.1).comp hWc).mul
        (Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ i.2).comp
          (hWc.comp (continuous_const.mul continuous_id))))
    refine h_cont.integrable_of_hasCompactSupport (.intro h_compact fun y hy ↦ ?_)
    by_contra h_ne
    obtain ⟨h_left, h_right⟩ := mul_ne_zero_iff.1 h_ne
    refine hy (Γ.mem_matsOfSize_of_ne_zero hW hr hx (fun h_zero ↦ ?_) fun h_zero ↦ ?_)
    · exact h_left (by rw [h_zero, PiLp.zero_apply])
    · exact h_right (by rw [h_zero, PiLp.zero_apply, map_zero])
  have h_integrable_prod (i : I × I) :
      Integrable (fun z : unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T) ↦
        conj (f p i z.1) * f q i z.2) (μ.prod μ) :=
    (Complex.conjCLE.integrable_comp_iff.2 (h_integrable hp i)).mul_prod (h_integrable hq i)
  calc _ = ∑ i : I × I, conj (∫ y, f p i y ∂μ) * ∫ y, f q i y ∂μ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, besselOrbitalIntegral_apply, f]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ∑ i : I × I, ∫ z, conj (f p i z.1) * f q i z.2 ∂μ.prod μ := by
        simp only [← integral_conj, ← integral_prod_mul]
    _ = ∫ z, ∑ i : I × I, conj (f p i z.1) * f q i z.2 ∂μ.prod μ :=
        (integral_finsetSum _ fun i _ ↦ h_integrable_prod i).symm
    _ = _ := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [f, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type,
          _root_.map_sum, map_mul, Complex.conj_conj]
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring

end Integration

end PlaceData

namespace HermitianPlace

/-- The norm of a Bessel function is invariant under `besselU ϱ T`. -/
theorem IsBessel.norm_map_unipotent_mul {W : unitaryGroupOf (splitGram ϱ T) → EuclideanSpace ℂ I}
    {η : Aˣ} (hW : P.IsBessel W η) {u : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T)
    (x : unitaryGroupOf (splitGram ϱ T)) : ‖W (u * x)‖ = ‖W x‖ := by
  rw [hW.map_unipotent_mul u hu x, norm_smul, Circle.norm_coe, one_mul]

end HermitianPlace

end TauCeti
