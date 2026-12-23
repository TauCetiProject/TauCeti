/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.DepthWeight
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge.Heisenberg
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# The integral of the inverse depth weight for a gauge

Let `F` be a place datum with a gauge `Γ` of loss `Λ`, let `p` be a head of length `j ≤ ϱ` and let
`x` be a position. For `g` near the box at `j`, the integral of the inverse depth weight of length
`j` at the points `w_p ν g`, over the `ν` in the unipotent group `𝒩_{<j}`, is at most the product of
the moduli of the `p_a⁻¹` on the floors `a < j`, times a power of `Λ`. One floor is integrated at a
time: the Heisenberg group of floor `a` runs through the points `(star p_a) n⁻¹ e*_a` of a section
of the isotropic cone, on which a common bound controls the depth of `e_a`.

## Main results

* `TauCeti.PlaceData.Gauge.lintegral_floorHeisenbergMeasure_depth_pow_le`: **deep vectors are rare**
  on a section, the integral of a power of the depth over one Heisenberg group.
* `TauCeti.PlaceData.Gauge.lintegral_invDepthWeight_le`: the integral of the inverse depth weight.
* `TauCeti.PlaceData.Gauge.lintegral_mul_invDepthWeight_le`: the integral of the inverse depth
  weight against a function that is invariant under `𝒩_{<j}`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/Depth.lean` (`New.Floors.Gauge.lintegral_invDepthWeight_le`,
`New.Floors.Gauge.lintegral_mul_invDepthWeight_le`).
-/

public section

open MeasureTheory Matrix Measure
open scoped ENNReal NNReal MeasureTheory

namespace TauCeti

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} {F : PlaceData P ϱ hT ι m} (Γ : F.Gauge) {j : ℕ}
  (a : Fin ϱ) {p : ℕ → Aˣ} {x y ν g : unitaryGroupOf (splitGram ϱ T)}

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

namespace Gauge

/-- **Deep vectors are rare on a section.** Let `p` be a head of length `a + 1`, `x` a position, `y`
in the box and `ν ∈ 𝒩_{<a}`. The integral over the Heisenberg group of floor `a` of `depth_a^s` at
`z = w_p n ν y` and `z x`, over the `n` for which `z` is near the box at `a + 1`, is at most the
modulus of `p_a⁻¹` on floor `a` times `Λ^{10⁶ (ϱ + 1)²}`, for `s = volumeExponent ϱ ι m`. -/
theorem lintegral_floorHeisenbergMeasure_depth_pow_le (hp : Γ.IsHead (a + 1) p)
    (hx : x ∈ F.positions) (hy : y ∈ F.box) (hν : ν ∈ unipotentBelow ϱ T a) :
    ∫⁻ n, {z | IsFloorNear F.box (a + 1) z}.indicator
        (fun z ↦ F.depth a z x ^ volumeExponent ϱ ι m)
          (splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T * (n * ν) * y)
        ∂P.floorHeisenbergMeasure hT a ≤
      floorModulus ϱ κ a (p a)⁻¹ * (Γ.loss : ℝ≥0∞) ^ (10 ^ 6 * (ϱ + 1) ^ 2) := by
  -- the rows of the forms are those of `ν X` at the `e_c`
  let v : Matrix (Fin ϱ) (FreeIndex ι m) A := (⟪ν⟫ * F.freeVectors ϱ).submatrix .inl id
  obtain ⟨φ, hφ⟩ := Γ.exists_isCommonBound y hy x hx v
  have h_depth (n : unitaryGroupOf (splitGram ϱ T)) (hn : n ∈ floorUnipotent ϱ T a) :
      F.depth a (splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T * (n * ν) * y) x ≤
        φ ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ
          floorSectionPoint a ((star (p a) : Aˣ) : A) n) := by
    have hn' := (mem_floorUnipotent.1 hn).1
    refine (hφ.depth_le (fun _ hw ↦ (F.mem_commonVectors.1 hw).2) fun w hw b hb ↦ ?_).trans_eq
      (congrArg φ ?_)
    · -- the rows of `v` are the rows `.inl b` of `ν X`
      have h_row := congrFun (F.mem_commonVectors.1 hw).1 b
      rw [submatrix_id_mulVec, Function.comp_apply, ← mulVec_mulVec] at h_row
      rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec,
        splitWeylElement_mulVec_apply_eStar (l := a + 1) _ (Nat.lt_succ_of_lt hb), Subgroup.coe_mul,
        Units.val_mul, ← mulVec_mulVec, mulVec_apply_inl_of_mem_floorFixingSubgroup hn' hb, h_row,
        Pi.zero_apply, mul_zero]
    · have h_point := frameOrbitPoint_splitWeylElement_mul (T := T) (fun b : Fin ϱ ↦ p b)
        (Nat.lt_succ_self a) (n * ν)
      rw [frameOrbitPoint_def, besselFrame_castSucc] at h_point
      rw [h_point, floorSectionPoint_mul]
      refine F.conjTranspose_freeVectors_mulVec_congr fun i ↦ ?_
      exact mulVec_apply_of_mem_unipotentBelow (inv_mem hν)
        (fun c hc ↦ floorSectionPoint_apply_eq_zero_of_splitFloor_lt _ hn' (by simpa using hc))
        (by simp)
  have h_mod : floorModulus ϱ κ a (star (p a))⁻¹ = floorModulus ϱ κ a (p a)⁻¹ := by
    rw [← star_inv, floorModulus_apply, floorModulus_apply, distribHaarChar_star]
  have h_one : (1 : ℝ≥0∞) ≤ Γ.loss := by exact_mod_cast Γ.one_le_loss
  calc _ ≤ ∫⁻ n, (Γ.vecsOfSize (20 * (ϱ + 1))).indicator
        (fun y ↦ φ ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ y) ^ volumeExponent ϱ ι m)
          (floorSectionPoint a ((star (p a) : Aˣ) : A) n) ∂P.floorHeisenbergMeasure hT a := by
        refine lintegral_mono_ae ((P.ae_floorHeisenbergMeasure_mem_floorUnipotent hT a).mono
          fun n hn ↦ ?_)
        refine Set.indicator_apply_le' (fun h_near ↦ ?_) fun _ ↦ zero_le
        have h_size := Γ.floorSectionPoint_mem_vecsOfSize_of_isFloorNear a hp hy hn hν h_near
        rw [Set.indicator_of_mem (by simpa using h_size)]
        gcongr
        exact h_depth n hn
    _ ≤ _ := Γ.lintegral_indicator_floorSectionPoint_le a (hφ.measurable.pow_const _) _
    _ ≤ floorModulus ϱ κ a (p a)⁻¹ * ((Γ.loss : ℝ≥0∞) ^ (20 * (ϱ + 1) + 3) *
          ((Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (20 * (ϱ + 1) + 7)) *
            (Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (20 * (ϱ + 1) + 5 + 1)))) := by
        rw [h_mod, mul_assoc]
        gcongr
        exact hφ.lintegral_le _
    _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        gcongr
        nlinarith

/-- **One floor of the inverse depth weight.** Integrating the weight of length `a + 1` over the
Heisenberg group of floor `a` gives at most the weight of length `a` times the modulus of `p_a⁻¹`
and a power of the loss. -/
private theorem lintegral_invDepthWeight_succ_le (hp : Γ.IsHead (a + 1) p) (hx : x ∈ F.positions)
    (hy : y ∈ F.box) (hν : ν ∈ unipotentBelow ϱ T a) :
    ∫⁻ n, F.invDepthWeight (a + 1) x
        (splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T * (n * ν * y))
        ∂P.floorHeisenbergMeasure hT a ≤
      F.invDepthWeight a x (splitWeylElement a (fun b : Fin ϱ ↦ p b) T * (ν * y)) *
        (floorModulus ϱ κ a (p a)⁻¹ * (Γ.loss : ℝ≥0∞) ^ (10 ^ 6 * (ϱ + 1) ^ 2)) := by
  have h_near_meas : MeasurableSet {z | IsFloorNear F.box (a + 1) z} :=
    (isClosed_setOf_isFloorNear F.isCompact_box _).measurableSet
  have h_meas : Measurable fun n ↦ {z | IsFloorNear F.box (a + 1) z}.indicator
      (fun z ↦ F.depth a z x ^ volumeExponent ϱ ι m)
        (splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T * (n * ν) * y) :=
    (Measurable.indicator (by fun_prop) h_near_meas).comp (by fun_prop)
  grw [← Γ.lintegral_floorHeisenbergMeasure_depth_pow_le a hp hx hy hν,
    ← lintegral_const_mul _ h_meas]
  refine lintegral_mono_ae ((P.ae_floorHeisenbergMeasure_mem_floorUnipotent hT a).mono
    fun n hn ↦ ?_)
  set r := (splitWeylElement a (fun b : Fin ϱ ↦ p b) T)⁻¹ *
    splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T with hr
  have hr_mem : r * n ∈ floorFixingSubgroup ϱ T a :=
    mul_mem (inv_splitWeylElement_mul_splitWeylElement_succ_mem_floorFixingSubgroup _ a)
      (mem_floorUnipotent.1 hn).1
  have h_move : splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T * (n * ν * y) =
      r * n * (splitWeylElement a (fun b : Fin ϱ ↦ p b) T * (ν * y)) := by
    rw [← mul_assoc (r * n), ← (commute_splitWeylElement _ hr_mem).eq, hr]
    group
  have := F.invDepthWeight_succ_le (x := x)
    (z := splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T * (n * ν * y)) a
  rw [h_move, F.invDepthWeight_mul_left
    (floorFixingSubgroup_le_partialUnitriangularSubgroup _ hr_mem), ← h_move] at this
  simpa only [mul_assoc] using this

/-- The integral of the inverse depth weight for `g` in the box, by induction on the floors. -/
private theorem lintegral_invDepthWeight_le_of_mem_box (hj : j ≤ ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) (hg : g ∈ F.box) :
    ∫⁻ ν, F.invDepthWeight j x (splitWeylElement j (fun b : Fin ϱ ↦ p b) T * (ν * g))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j ≤
      (∏ a ∈ Finset.range j, (floorModulus ϱ κ a (p a)⁻¹ : ℝ≥0∞)) *
        (Γ.loss : ℝ≥0∞) ^ (10 ^ 6 * (ϱ + 1) ^ 2 * j) := by
  have := P.sigmaFinite_volume
  induction j with
  | zero =>
    rw [ascConv_zero, lintegral_dirac' _ (by fun_prop)]
    simpa using F.invDepthWeight_zero_le_one
  | succ a ih =>
    obtain ⟨a, rfl⟩ : ∃ a' : Fin ϱ, (a' : ℕ) = a := ⟨⟨a, hj⟩, rfl⟩
    calc _ = ∫⁻ ν, ∫⁻ n, F.invDepthWeight (a + 1) x
            (splitWeylElement (a + 1) (fun b : Fin ϱ ↦ p b) T * (n * ν * g))
            ∂P.floorHeisenbergMeasure hT a ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) a := by
          rw [P.ascConv_floorHeisenbergMeasureAt_succ_comm, P.floorHeisenbergMeasureAt_of_lt ϱ hT
            a.is_lt, lintegral_mconv_symm (by fun_prop)]
      _ ≤ ∫⁻ ν, F.invDepthWeight a x (splitWeylElement a (fun b : Fin ϱ ↦ p b) T * (ν * g)) *
            (floorModulus ϱ κ a (p a)⁻¹ * (Γ.loss : ℝ≥0∞) ^ (10 ^ 6 * (ϱ + 1) ^ 2))
            ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) a :=
          lintegral_mono_ae ((P.ae_ascConv_floorHeisenbergMeasureAt_mem_unipotentBelow ϱ hT a).mono
            fun ν hν ↦ Γ.lintegral_invDepthWeight_succ_le a hp hx hg hν)
      _ ≤ _ := by
          rw [lintegral_mul_const _ (by fun_prop)]
          grw [ih a.is_lt.le (hp.mono (Nat.le_succ _)), Finset.prod_range_succ]
          exact le_of_eq (by ring)

/-- **The integral of the inverse depth weight.** Let `p` be a head of length `j ≤ ϱ`, `x` a
position, and `g` near the box at `j`. The integral of the inverse depth weight at the points
`w_p ν g`, over the `ν` in `𝒩_{<j}`, is at most the product of the moduli of the `p_a⁻¹` on the
floors `a < j` times `Λ^{10⁶ (ϱ + 1)³}`. -/
theorem lintegral_invDepthWeight_le (hj : j ≤ ϱ) (hp : Γ.IsHead j p) (hx : x ∈ F.positions)
    (hg : IsFloorNear F.box j g) :
    ∫⁻ ν, F.invDepthWeight j x (splitWeylElement j (fun b : Fin ϱ ↦ p b) T * (ν * g))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j ≤
      (∏ a ∈ Finset.range j, (floorModulus ϱ κ a (p a)⁻¹ : ℝ≥0∞)) *
        (Γ.loss : ℝ≥0∞) ^ (10 ^ 6 * (ϱ + 1) ^ 3) := by
  have := P.sigmaFinite_volume
  obtain ⟨ξ, hξ, h_box⟩ := isFloorNear_iff.1 hg
  obtain ⟨γ, hγ, n, hn, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hξ
  set w := splitWeylElement j (fun b : Fin ϱ ↦ p b) T
  have h_inv (z) : F.invDepthWeight j x (w * (γ * z)) = F.invDepthWeight j x (w * z) := by
    rw [← mul_assoc, (commute_splitWeylElement _ hγ).eq, mul_assoc,
      F.invDepthWeight_mul_left (floorFixingSubgroup_le_partialUnitriangularSubgroup _ hγ)]
  calc ∫⁻ ν, F.invDepthWeight j x (w * (ν * g)) ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j
    _ = ∫⁻ ν, F.invDepthWeight j x (w * (ν * n * g))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j := by
      conv_lhs => rw [← P.ascConv_floorHeisenbergMeasureAt_mconv_dirac hT j hn]
      exact lintegral_mconv_dirac (f := fun ν ↦ F.invDepthWeight j x (w * (ν * g)))
        (by fun_prop) n
    _ = ∫⁻ ν, F.invDepthWeight j x (w * (γ * ν * (n * g)))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j := by
      simp only [mul_assoc, h_inv]
    _ = ∫⁻ ν, F.invDepthWeight j x (w * (ν * γ * (n * g)))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j := by
      -- conjugation by `γ` preserves the measure
      exact P.lintegral_ascConv_floorHeisenbergMeasureAt_mul_comm hT F.isUnit_gram j hγ
        (f := fun z ↦ F.invDepthWeight j x (w * (z * (n * g)))) (by fun_prop)
    _ = ∫⁻ ν, F.invDepthWeight j x (w * (ν * (γ * n * g)))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j := by simp only [mul_assoc]
    _ ≤ _ := Γ.lintegral_invDepthWeight_le_of_mem_box hj hp hx h_box
    _ ≤ _ := by
      refine mul_le_mul_right (pow_le_pow_right₀ (by exact_mod_cast Γ.one_le_loss) ?_) _
      calc 10 ^ 6 * (ϱ + 1) ^ 2 * j ≤ 10 ^ 6 * (ϱ + 1) ^ 2 * (ϱ + 1) := by gcongr; omega
        _ = _ := by ring

/-- **Integration of the inverse depth weight along the lower floors.** Let `Φ` be a measurable
function that is invariant under left translation by `𝒩_{<j}` and vanishes off the points near the
box at `j`. Integrating `Φ g` times the inverse depth weight at `w_p g` against the
convolution of the measure of `𝒩_{<j}` with an s-finite measure `ρ` gives at most the integral of
`Φ` against `ρ`, times the product of the moduli of the `p_a⁻¹`, `a < j`, and `Λ^{10⁶ (ϱ + 1)³}`.
Here `p` is a head of length `j ≤ ϱ` and `x` a position. -/
theorem lintegral_mul_invDepthWeight_le {Φ : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞}
    {ρ : Measure (unitaryGroupOf (splitGram ϱ T))} [SFinite ρ] (hj : j ≤ ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) (hΦ : Measurable Φ)
    (hΦ_inv : ∀ ν ∈ unipotentBelow ϱ T j, ∀ g, Φ (ν * g) = Φ g)
    (hΦ_near : ∀ g, Φ g ≠ 0 → IsFloorNear F.box j g) :
    ∫⁻ g, Φ g * F.invDepthWeight j x (splitWeylElement j (fun b : Fin ϱ ↦ p b) T * g)
        ∂(ascConv (P.floorHeisenbergMeasureAt ϱ hT) j ∗ₘ ρ) ≤
      (∏ a ∈ Finset.range j, (floorModulus ϱ κ a (p a)⁻¹ : ℝ≥0∞)) *
        (Γ.loss : ℝ≥0∞) ^ (10 ^ 6 * (ϱ + 1) ^ 3) * ∫⁻ g, Φ g ∂ρ := by
  have := P.sigmaFinite_volume
  rw [lintegral_mconv_symm (by fun_prop), ← lintegral_const_mul _ hΦ]
  refine lintegral_mono fun y ↦ ?_
  have h_pull : ∀ᵐ ν ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j,
      Φ (ν * y) * F.invDepthWeight j x (splitWeylElement j (fun b : Fin ϱ ↦ p b) T * (ν * y)) =
        Φ y * F.invDepthWeight j x (splitWeylElement j (fun b : Fin ϱ ↦ p b) T * (ν * y)) :=
    (P.ae_ascConv_floorHeisenbergMeasureAt_mem_unipotentBelow ϱ hT j).mono fun ν hν ↦ by
      rw [hΦ_inv ν hν]
  rw [lintegral_congr_ae h_pull, lintegral_const_mul _ (by fun_prop), mul_comm]
  by_cases h : Φ y = 0
  · simp [h]
  · gcongr
    exact Γ.lintegral_invDepthWeight_le hj hp hx (hΦ_near y h)

end Gauge

end PlaceData

end TauCeti
