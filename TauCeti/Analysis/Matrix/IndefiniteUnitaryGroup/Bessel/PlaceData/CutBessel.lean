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

* `TauCeti.PlaceData.IsCut.isFloorNear_of_ne_zero`: a cut Bessel function vanishes off the points
  near the box.
* `TauCeti.PlaceData.IsCut.measurable_frameCorrelation`: the correlation is jointly measurable.
* `TauCeti.PlaceData.quotientMeasureFrom_setOf_isFloorNear_le`: if each floor gives the points
  near the box mass at most `V`, then `θ_{≥l}` gives them mass at most `V^{ϱ+2-l}`.

## References

Adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean): the
definitions from `src/New/Spanning/Frames/Densities.lean` and `quotientMeasureFrom_isNear_le`
from `src/New/Spanning/Frames/Correlations.lean`.
-/

@[expose] public section

open MeasureTheory Measure Matrix Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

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

section Integration

variable [PolishSpace A] [BorelSpace A] [ContinuousStar A]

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
