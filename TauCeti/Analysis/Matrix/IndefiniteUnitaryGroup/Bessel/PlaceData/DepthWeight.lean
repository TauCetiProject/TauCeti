/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.StableDepth
public import TauCeti.LinearAlgebra.Matrix.GramSize.Head.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.FreeVectors
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Near
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.StableDepth.Measurable
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# The depth weight of a place datum

Let `F` be a place datum (`TauCeti.PlaceData`) for the unitary group `G` of the split form of `T`,
with `ϱ` hyperbolic pairs `e_a`, `e*_a`. The depth of `e_a` at two points `x` and `x y` of `G` is
the inverse volume of the set `𝔡_a(x, y)` of stable products (`TauCeti.stableDepth`), for the close
pairs of `F`. The **depth weight** of length `j` is the product over `a < j` of the powers
`depth_a(x, y)^{-s}`. The exponent is `s = dim X' - (3 n + 1 + m)`, `n = ϱ + 1`, where `X'` is the
space of the free orthonormal vectors (`TauCeti.HyperbolicBasis.freeVectors`).

The mass of a function `c` on floor `j` is bounded by `B` (`TauCeti.PlaceData.FloorMassLe`) if for
every `g` the integral of `c(σ g)` over the `σ` of floor `j` with `σ g` near at `j + 1` is at most
`B`.

## Main definitions

* `TauCeti.PlaceData.depth`: the depth of `e_a` at two points, for the close pairs of a place datum.
* `TauCeti.volumeExponent`: the volume exponent `s`.
* `TauCeti.PlaceData.depthWeight`: the depth weight.
* `TauCeti.PlaceData.invDepthWeight`: its inverse at the points near the box, and `0` elsewhere
  (`TauCeti.PlaceData.invDepthWeight_def`).
* `TauCeti.PlaceData.FloorMassLe`: a bound for the mass of a function on a floor.

## Main results

* `TauCeti.PlaceData.depthWeight_succ`: the weight of length `a + 1` has the additional factor
  `depth_a^{-s}`.
* `TauCeti.PlaceData.depthWeight_mul_left`: the weight of length `j` at `x` and `x y` depends only
  on the coset `Q_j x`, for `Q_j = TauCeti.partialUnitriangularSubgroup ϱ T j`.
* `TauCeti.PlaceData.depth_inv_mul_unipotentBelow_mul`: the depth of `e_a` at `x` and `y` depends
  only on the coset `𝒩_{<a} y`, for `𝒩_{<a} = TauCeti.unipotentBelow ϱ T a`.
* `TauCeti.PlaceData.invDepthWeight_mul_left`, `TauCeti.PlaceData.invDepthWeight_succ_le`: the
  inverse depth weight depends only on the coset `Q_j z`, and passing from length `a` to `a + 1`
  costs at most the factor `depth_a^s`.
* `TauCeti.PlaceData.depth_ne_zero`, `TauCeti.PlaceData.depth_ne_top`,
  `TauCeti.PlaceData.measurable_depth`: the depth is positive, finite and measurable.
* `TauCeti.PlaceData.depthWeight_ne_zero`, `TauCeti.PlaceData.depthWeight_ne_top`,
  `TauCeti.PlaceData.measurable_depthWeight`: so is the depth weight.
* `TauCeti.PlaceData.depthWeight_div_succ`: the quotient of the weights of lengths `a` and `a + 1`
  is `depth_a^s`.
* `TauCeti.PlaceData.floorMassLe_succ_top`: the constant function `1` has mass at most `1` on the
  floor of `H`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean): files
`src/New/Spanning/Frames/Levels.lean` (`New.Floors.PlaceData.depth`,
`New.Floors.PlaceData.volumeExponent`, `New.Floors.PlaceData.depthWeight`),
`src/New/Spanning/Frames/Depth.lean` (`New.Floors.PlaceData.depthWeight_succ`,
`New.Floors.PlaceData.depthWeight_mul_left`, `New.Floors.PlaceData.depth_ne_zero`,
`New.Floors.PlaceData.depth_ne_top`, `New.Floors.PlaceData.measurable_depth`,
`New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top`,
`New.Floors.PlaceData.depthWeight_div_succ`, `New.Floors.measurable_depthWeight`,
`New.Floors.PlaceData.depth_unipotentBelow_mul`, `New.Floors.PlaceData.invDepthWeight_mul_left`,
`New.Floors.PlaceData.measurable_invDepthWeight`) and
`src/New/Spanning/Frames/Correlations.lean` (`New.Floors.PlaceData.FloorMassLe`).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ]

/-! ### The depth weight -/

/-- The volume exponent `s = (#ι - 2 p) - (3 n + 1 + m)` of the depths in the depth weight,
`n = ϱ + 1`, where `#ι - 2 p` is the number of free orthonormal vectors (`TauCeti.FreeIndex`). -/
def volumeExponent (ϱ : ℕ) (ι : Type*) [Fintype ι] (m : ℕ) : ℕ :=
  Fintype.card (FreeIndex ι m) - (3 * (ϱ + 1) + 1 + m)

theorem volumeExponent_eq (ϱ : ℕ) (ι : Type*) [Fintype ι] (m : ℕ) : volumeExponent ϱ ι m =
    Fintype.card ι - 2 * hyperbolicBlockRank m - (3 * (ϱ + 1) + 1 + m) := by
  rw [volumeExponent, Fintype.card_fin]

namespace PlaceData

variable [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A}
  {hT : T.IsHermitian} {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (F : PlaceData P ϱ hT ι m)
  {j : ℕ}

/-- The **depth** of `e_a` at the points `x` and `x y`, for the close pairs of the place datum. -/
noncomputable def depth (a : Fin ϱ) (x y : unitaryGroupOf (splitGram ϱ T)) : ℝ≥0∞ :=
  stableDepth (splitGram ϱ T) (GramSize.splitFrameVec A ϱ κ) F.closePairs volume a
    (x : GL (BesselIndex ϱ κ) A) y

theorem depth_def (a : Fin ϱ) (x y : unitaryGroupOf (splitGram ϱ T)) : F.depth a x y =
    stableDepth (splitGram ϱ T) (GramSize.splitFrameVec A ϱ κ) F.closePairs volume a
      (x : GL (BesselIndex ϱ κ) A) y := (rfl)

/-- The depth of `e_a` at `x` and `x y` depends only on the coset `Q_j x`, for `a < j`. -/
theorem depth_mul_left {a : Fin ϱ} (ha : (a : ℕ) < j) {ξ : unitaryGroupOf (splitGram ϱ T)}
    (hξ : ξ ∈ partialUnitriangularSubgroup ϱ T j) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depth a (ξ * x) y = F.depth a x y := by
  rw [depth_def, depth_def, Subgroup.coe_mul]
  exact stableDepth_mul_left ξ.property (fun b hb ↦
    GramSize.mulVec_splitFrameVec_sub_mem_span_of_mem_partialUnitriangularSubgroup hξ
      (hb.trans_lt ha)) _ _

/-- The depth of `e_a` at `x` and `y` depends only on the coset `𝒩_{<a} y`. -/
theorem depth_inv_mul_unipotentBelow_mul (a : Fin ϱ) {ν : unitaryGroupOf (splitGram ϱ T)}
    (hν : ν ∈ unipotentBelow ϱ T a) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depth a x (x⁻¹ * (ν * y)) = F.depth a x (x⁻¹ * y) := by
  have h_dual (b : ℕ) (hb : b < a) (v : BesselIndex ϱ κ → A) :
      star (GramSize.splitFrameVec A ϱ κ b) ⬝ᵥ splitGram ϱ T *ᵥ v =
        v (.inr (.inr ⟨b, hb.trans a.is_lt⟩)) :=
    GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec (hb.trans a.is_lt) v
  have h_subset {ν : unitaryGroupOf (splitGram ϱ T)} (hν : ν ∈ unipotentBelow ϱ T a)
      (y : unitaryGroupOf (splitGram ϱ T)) :=
    stableProducts_subset_of_mulVec_sub_mem_span (J := splitGram ϱ T)
      (e := GramSize.splitFrameVec A ϱ κ) (C := F.closePairs) (a := a)
      (u := (ν : GL (BesselIndex ϱ κ) A))
      (fun b hb c hc ↦ by
        rw [h_dual b hb]
        exact GramSize.apply_eq_zero_of_mem_span_splitFrameVec (l := a)
          (Submodule.subset_span ⟨c, hc, rfl⟩) (by simp))
      (fun ω hω ↦ GramSize.mulVec_sub_mem_span_splitFrameVec_of_mem_unipotentBelow hν
        fun b hb ↦ (h_dual b hb ω).symm.trans (hω b hb)) x y
  have h := (h_subset (inv_mem hν) (ν * y)).antisymm' <| by
    simpa using h_subset hν y
  rw [depth_def, depth_def, stableDepth_def, stableDepth_def]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h ⊢
  rw [inv_mul_cancel_left] at h
  rw [h]

/-- The **depth weight** of length `j` at the points `x` and `x y`: the product of the powers
`depth_a(x, y)^{-s}` over the `e_a` with `a < j`, for `s = volumeExponent ϱ ι m`. -/
noncomputable def depthWeight (j : ℕ) (x y : unitaryGroupOf (splitGram ϱ T)) : ℝ≥0∞ :=
  ∏ a : Fin ϱ with a.val < j, (F.depth a x y)⁻¹ ^ volumeExponent ϱ ι m

theorem depthWeight_def (j : ℕ) (x y : unitaryGroupOf (splitGram ϱ T)) : F.depthWeight j x y =
    ∏ a : Fin ϱ with a.val < j, (F.depth a x y)⁻¹ ^ volumeExponent ϱ ι m := (rfl)

/-- The depth weight is the product of the `s`-th powers of the volumes of the sets of stable
products. -/
theorem depthWeight_eq_prod_volume (j : ℕ) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight j x y = ∏ a : Fin ϱ with a.val < j,
      volume (stableProducts (splitGram ϱ T) (GramSize.splitFrameVec A ϱ κ) F.closePairs a
        (x : GL (BesselIndex ϱ κ) A) y) ^ volumeExponent ϱ ι m := by
  simp [depthWeight_def, depth_def, stableDepth_def]

@[simp]
theorem depthWeight_zero (x y : unitaryGroupOf (splitGram ϱ T)) : F.depthWeight 0 x y = 1 := by
  simp [depthWeight_def]

/-- The weight of length `a + 1` is that of length `a` times `depth_a^{-s}`. -/
theorem depthWeight_succ (a : Fin ϱ) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight (a + 1) x y =
      F.depthWeight a x y * (F.depth a x y)⁻¹ ^ volumeExponent ϱ ι m := by
  have h : (Finset.univ.filter fun b : Fin ϱ ↦ (b : ℕ) < a + 1) =
      insert a (Finset.univ.filter fun b : Fin ϱ ↦ (b : ℕ) < a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [depthWeight_def, h, Finset.prod_insert (by simp), mul_comm, depthWeight_def]

/-- From length `ϱ` on, the depth weight is the product over all the `e_a`. -/
theorem depthWeight_eq_prod_of_le (hj : ϱ ≤ j) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight j x y = ∏ a : Fin ϱ, (F.depth a x y)⁻¹ ^ volumeExponent ϱ ι m := by
  rw [depthWeight_def, Finset.filter_true_of_mem fun a _ ↦ a.is_lt.trans_le hj]

/-- The depth weight of length `j` at `x` and `x y` depends only on the coset `Q_j x`. -/
theorem depthWeight_mul_left {ξ : unitaryGroupOf (splitGram ϱ T)}
    (hξ : ξ ∈ partialUnitriangularSubgroup ϱ T j) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight j (ξ * x) y = F.depthWeight j x y := by
  rw [depthWeight_def, depthWeight_def]
  exact Finset.prod_congr rfl fun a ha ↦ by
    rw [F.depth_mul_left (Finset.mem_filter.1 ha).2 hξ]

/-! ### Positivity, finiteness and measurability -/

section Measurable

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- The depth of `e_a` is a measurable function of the two points. -/
@[fun_prop]
theorem measurable_depth (a : Fin ϱ) {X : Type*} [MeasurableSpace X]
    {x y : X → unitaryGroupOf (splitGram ϱ T)} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun t ↦ F.depth a (x t) (y t) := by
  have := P.sigmaFinite_volume
  have : OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T)) :=
    Prod.opensMeasurableSpace
  have h : Measurable fun p : unitaryGroupOf (splitGram ϱ T) × unitaryGroupOf (splitGram ϱ T) ↦
      F.depth a p.1 p.2 := by
    simp only [depth_def]
    exact measurable_stableDepth F.isOpen_closePairs
      ⟨_, GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec_single_eStar a⟩
      (continuous_subtypeVal.comp continuous_fst) (continuous_subtypeVal.comp continuous_snd)
  exact h.comp (hx.prodMk hy)

/-- The depth weight is a measurable function of the two points. -/
@[fun_prop]
theorem measurable_depthWeight (j : ℕ) {X : Type*} [MeasurableSpace X]
    {x y : X → unitaryGroupOf (splitGram ϱ T)} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun t ↦ F.depthWeight j (x t) (y t) := by
  simp only [depthWeight_def]
  fun_prop

end Measurable

section Finite

variable [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]

/-- The depth of `e_a` is positive: the set of close pairs has compact closure, so the set of stable
products has finite volume. -/
@[simp]
theorem depth_ne_zero (a : Fin ϱ) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depth a x y ≠ 0 := by
  have := P.isAddHaarMeasure_volume
  rw [depth_def]
  exact stableDepth_ne_zero F.isCompact_closure_closePairs _ _

/-- The depth of `e_a` is finite: the set of stable products is open and contains `0`. -/
@[simp]
theorem depth_ne_top (a : Fin ϱ) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depth a x y ≠ ∞ := by
  have := P.isAddHaarMeasure_volume
  rw [depth_def]
  exact stableDepth_ne_top F.isOpen_closePairs F.zero_mem_closePairs
    ⟨_, GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec_single_eStar a⟩ _ _

/-- The depth weight is positive. -/
@[simp]
theorem depthWeight_ne_zero (j : ℕ) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight j x y ≠ 0 := by
  simp [depthWeight_def, Finset.prod_eq_zero_iff]

/-- The depth weight is finite. -/
@[simp]
theorem depthWeight_ne_top (j : ℕ) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight j x y ≠ ∞ := by
  rw [depthWeight_def]
  exact ENNReal.prod_ne_top fun a _ ↦ by simp

/-- The quotient of the weights of lengths `a` and `a + 1` is `depth_a^s`, for
`s = volumeExponent ϱ ι m`. -/
@[simp]
theorem depthWeight_div_succ (a : Fin ϱ) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight a x y / F.depthWeight (a + 1) x y = F.depth a x y ^ volumeExponent ϱ ι m := by
  rw [depthWeight_succ, division_def, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, ← ENNReal.inv_pow, inv_inv]

end Finite

/-! ### The inverse depth weight -/

section InvDepthWeight

/-- The **inverse depth weight** of length `j`: the inverse of `F.depthWeight j z x` at the `z` near
the box at `j`, and `0` elsewhere. -/
noncomputable def invDepthWeight (j : ℕ) (x : unitaryGroupOf (splitGram ϱ T)) :
    unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞ :=
  {z | IsFloorNear F.box j z}.indicator fun z ↦ (F.depthWeight j z x)⁻¹

/-- The inverse depth weight is the indicator of the points near the box at `j` of the inverse of
the depth weight. -/
theorem invDepthWeight_def (j : ℕ) (x : unitaryGroupOf (splitGram ϱ T)) :
    F.invDepthWeight j x = {z | IsFloorNear F.box j z}.indicator fun z ↦ (F.depthWeight j z x)⁻¹ :=
  (rfl)

variable {x z ξ : unitaryGroupOf (splitGram ϱ T)}

@[simp]
theorem invDepthWeight_of_isFloorNear (h : IsFloorNear F.box j z) :
    F.invDepthWeight j x z = (F.depthWeight j z x)⁻¹ :=
  Set.indicator_of_mem (s := {z | IsFloorNear F.box j z}) h _

@[simp]
theorem invDepthWeight_of_not_isFloorNear (h : ¬IsFloorNear F.box j z) :
    F.invDepthWeight j x z = 0 :=
  Set.indicator_of_notMem (s := {z | IsFloorNear F.box j z}) h _

/-- The inverse depth weight of length `0` is at most `1`. -/
theorem invDepthWeight_zero_le_one : F.invDepthWeight 0 x z ≤ 1 := by
  by_cases h : IsFloorNear F.box 0 z
  · rw [F.invDepthWeight_of_isFloorNear h, depthWeight_zero, inv_one]
  · simp [F.invDepthWeight_of_not_isFloorNear h]

/-- The inverse depth weight of length `j` depends only on the coset `Q_j z`. -/
theorem invDepthWeight_mul_left (hξ : ξ ∈ partialUnitriangularSubgroup ϱ T j) :
    F.invDepthWeight j x (ξ * z) = F.invDepthWeight j x z := by
  by_cases h : IsFloorNear F.box j z
  · rw [F.invDepthWeight_of_isFloorNear h,
      F.invDepthWeight_of_isFloorNear ((isFloorNear_mul_iff hξ).2 h), F.depthWeight_mul_left hξ]
  · rw [F.invDepthWeight_of_not_isFloorNear h,
      F.invDepthWeight_of_not_isFloorNear (mt (isFloorNear_mul_iff hξ).1 h)]

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- The inverse depth weight of length `a + 1` is at most that of length `a` times the power
`depth_a^s`, and vanishes at the points that are not near at `a + 1`. -/
theorem invDepthWeight_succ_le (a : Fin ϱ) :
    F.invDepthWeight (a + 1) x z ≤ F.invDepthWeight a x z *
      {z | IsFloorNear F.box (a + 1) z}.indicator
        (fun z ↦ F.depth a z x ^ volumeExponent ϱ ι m) z := by
  by_cases h : IsFloorNear F.box (a + 1) z
  · rw [F.invDepthWeight_of_isFloorNear h, Set.indicator_of_mem h,
      F.invDepthWeight_of_isFloorNear (h.anti (Nat.le_succ _)), depthWeight_succ,
      ENNReal.mul_inv (by simp) (by simp), ← ENNReal.inv_pow, inv_inv]
  · simp [F.invDepthWeight_of_not_isFloorNear h]

/-- The inverse depth weight is a measurable function of the first point. -/
@[fun_prop]
theorem measurable_invDepthWeight (j : ℕ) (x : unitaryGroupOf (splitGram ϱ T)) :
    Measurable (F.invDepthWeight j x) :=
  Measurable.indicator (by fun_prop) (isClosed_setOf_isFloorNear F.isCompact_box _).measurableSet

end InvDepthWeight

/-! ### The mass of a function on a floor -/

/-- **The mass of `c` on floor `j` is at most `B`**: for every `g`, the integral of `c(σ g)` for the
measure `θ_j` of floor `j`, over the `σ` with `σ g` near the box at `j + 1`, is at most `B`. -/
def FloorMassLe (j : ℕ) (c : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞) (B : ℝ≥0∞) : Prop :=
  ∀ g, ∫⁻ σ in {σ | IsFloorNear F.box (j + 1) (σ * g)}, c (σ * g) ∂F.floorMeasure j ≤ B

variable {F} {c c' : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞} {B B' : ℝ≥0∞}

theorem floorMassLe_iff : F.FloorMassLe j c B ↔
    ∀ g, ∫⁻ σ in {σ | IsFloorNear F.box (j + 1) (σ * g)}, c (σ * g) ∂F.floorMeasure j ≤ B :=
  Iff.rfl

/-- A bound for the mass of `c` on a floor is one for every smaller function, and every larger
number is also a bound. -/
theorem FloorMassLe.mono (h : F.FloorMassLe j c B) (hc : c' ≤ c) (hB : B ≤ B') :
    F.FloorMassLe j c' B' :=
  floorMassLe_iff.2 fun g ↦
    ((lintegral_mono fun σ ↦ hc (σ * g)).trans (floorMassLe_iff.1 h g)).trans hB

/-- The mass of the constant function `1` on floor `j` is at most `B` if and only if, for every `g`,
the `σ` with `σ g` near at `j + 1` have measure at most `B` for `θ_j`. -/
theorem floorMassLe_one_iff : F.FloorMassLe j 1 B ↔
    ∀ g, F.floorMeasure j {σ | IsFloorNear F.box (j + 1) (σ * g)} ≤ B := by
  simp [floorMassLe_iff]

variable (F) in
/-- The constant function `1` has mass at most `1` on floor `ϱ + 1`, the floor of `H`. -/
theorem floorMassLe_succ_top : F.FloorMassLe (ϱ + 1) 1 1 := by
  refine floorMassLe_one_iff.2 fun g ↦ ?_
  rw [floorMeasure_succ_top]
  refine (measure_mono fun h hh ↦ ?_).trans (F.measureH_setOf_mul_mem_le_one g)
  obtain ⟨ξ, hξ, hK⟩ := isFloorNear_iff.1 hh
  rw [partialUnitriangularSubgroup_eq_besselU le_rfl] at hξ
  exact Set.mem_mul.2 ⟨ξ⁻¹, inv_mem hξ, _, hK, inv_mul_cancel_left _ _⟩

end PlaceData

end TauCeti
