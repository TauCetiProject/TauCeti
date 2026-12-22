/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Heisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure
public import TauCeti.MeasureTheory.Measure.FiberMeasure
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Dual.VectorFiber
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.FiberMeasure
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Orbit
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Fiber
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.MeasureTheory.Group.Convolution.Inv
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The inverted group measure and the Gram fiber at `ℂ`

Let `F` be a place datum (`TauCeti.PlaceData`) at the complex place, with floor measures
`θ_l = F.floorMeasure l` and Heisenberg measures `η_l`, and let `h` be the split form of `T`. The
measure of the group is the convolution of the factors `η_l ∗ θ_l` over the floors, highest floor
first, so inversion turns it into `θ_0⁻¹ ∗ η_0 ∗ θ_1⁻¹ ∗ η_1 ∗ ⋯`, since `η_l` is invariant under
inversion.

This file bounds the part of the floors below `ϱ`, and that part with `θ_ϱ⁻¹`, by the Gram map
`g ↦ (g E)ᴴ J (g E)` of the tuple `E` of the vectors these factors move. The factors append one
column each. The factor `θ_a⁻¹` fixes the basis vectors of floor below `a`, and half of the law of
`g e_a` under it is below the fiber measure of the pairings with these vectors and of `h(y, y)`. The
factor `η_a` fixes `e_a` as well, and the same holds for `g e*_a`. Each column costs a factor `1/2`.

## Main results

* `TauCeti.PlaceData.isLeFiberMeasure_gram_mconv_inv_floorMeasure`: appending one frame vector.
* `TauCeti.PlaceData.smul_inv_partialGroupMeasure_succ`: the recursion for the inverted measures.
* `TauCeti.PlaceData.isLeFiberMeasure_gram_inv_partialGroupMeasure`: the floors below `l ≤ ϱ`, at
  the vectors `e_a`, `e*_a` with `a < l`.
* `TauCeti.PlaceData.isLeFiberMeasure_gram_inv_partialGroupMeasure_mconv_inv_floorMeasure`: the
  floors below `ϱ` and the top floor, at the vectors `e_a`, `e*_a` and `z`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0, descended
from https://github.com/lsernau/grh-lean), file `src/New/Spanning/Frames/RealPlaceGauge.lean`,
declarations `New.Floors.RealPlaceSizes.leGramFiber_mconv_floorMeasure` and
`New.Floors.RealPlaceSizes.leGramFiber_partialGroupMeasure`, which are stated there for one explicit
place datum.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal MeasureTheory

namespace TauCeti

namespace PlaceData

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ}
  {hT : T.IsHermitian} {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
  (F : PlaceData HermitianPlace.complex ϱ hT ι m)

/-- **Appending a frame vector.** Let `ν` be below the Gram fiber at the basis vectors of floor
below `b`, listed by `k`. Then the convolution of `ν` with half of the image of the floor measure
`θ_b` under inversion is below the Gram fiber at these vectors together with the frame vector
`f_b`, listed by `k'` in any order. -/
theorem isLeFiberMeasure_gram_mconv_inv_floorMeasure (b : Fin (ϱ + 1)) {a c : ℕ}
    {ν : Measure (unitaryGroupOf (splitGram ϱ T))} [SFinite ν]
    {k : Fin a → BesselIndex ϱ κ} {k' : Fin c → BesselIndex ϱ κ}
    (hk : Function.Injective k) (hk' : Function.Injective k')
    (hk_range : Set.range k = {i | splitFloor i < b})
    (hk'_range : Set.range k' = insert (besselFrame b) {i | splitFloor i < b})
    (hν : IsLeFiberMeasure volume (hermitianLebesgue a)
      (isHermitian_hyperbolicGram (κ := Fin ϱ) hT).gram
      ((isHermitian_hyperbolicGram (κ := Fin ϱ) hT).gram
        ((1 : Matrix _ _ ℂ).submatrix id k))
      (ν.map fun g ↦ (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        (1 : Matrix _ _ ℂ).submatrix id k)) :
    IsLeFiberMeasure volume (hermitianLebesgue c) (isHermitian_hyperbolicGram (κ := Fin ϱ) hT).gram
      ((isHermitian_hyperbolicGram (κ := Fin ϱ) hT).gram
        ((1 : Matrix _ _ ℂ).submatrix id k'))
      ((ν ∗ₘ ((2 : ℝ≥0∞)⁻¹ • (F.floorMeasure b).inv)).map fun g ↦
        (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          (1 : Matrix _ _ ℂ).submatrix id k') := by
  have h_floor : splitFloor (besselFrame (κ := κ) b) = b := by
    induction b using Fin.lastCases <;> simp
  obtain ⟨u, hu, h_mod⟩ := F.exists_det_eq
  have hJu : IsUnit (splitGram ϱ T) :=
    isUnit_splitGram ϱ ((isUnit_iff_isUnit_det T).2 (hu ▸ u.isUnit))
  -- the image of the inverted floor measure under `g ↦ g f_b` is the quadric measure of floor `b`
  have h_level : HermitianPlace.complex.quadricIndex
      (star (Pi.single (besselFrame b) 1 : BesselIndex ϱ κ → ℂ) ⬝ᵥ
        splitGram ϱ T *ᵥ Pi.single (besselFrame b) 1) = HermitianPlace.complex.frameSkew hT b := by
    have h_real : IsSelfAdjoint (splitGram ϱ T (besselFrame b) (besselFrame b)) :=
      (isHermitian_hyperbolicGram hT).apply _ _
    rw [show star (Pi.single (besselFrame b) 1 : BesselIndex ϱ κ → ℂ) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (besselFrame b) 1 =
        splitGram ϱ T (besselFrame b) (besselFrame b) by simp]
    ext
    rw [HermitianPlace.coe_quadricIndex_of_isSelfAdjoint _ h_real, HermitianPlace.coe_frameSkew]
  have h_law : (F.floorMeasure b).inv.map (fun g ↦
      (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ Pi.single (besselFrame b) 1) =
        F.toHyperbolicBasis.floorQuadricMeasure HermitianPlace.complex ϱ b
          (HermitianPlace.complex.frameSkew hT b) := by
    rw [← F.map_frameOrbitPoint_floorMeasure, Measure.inv,
      Measure.map_map (by fun_prop) measurable_inv]
    exact congrArg (F.floorMeasure b).map (funext fun g ↦ (frameOrbitPoint_def b g).symm)
  have h_mem : ∀ᵐ g ∂(F.floorMeasure b).inv, g ∈ floorFixingSubgroup ϱ T b :=
    (ae_map_iff measurable_inv.aemeasurable (measurableSet_floorFixingSubgroup T b)).2
      ((F.ae_floorMeasure_mem_floorFixingSubgroup b).mono fun _ ↦ inv_mem)
  refine unitaryGroupOf.isLeFiberMeasure_gram_one_submatrix_mconv_of_range_eq _ hJu
    hk hk' hk_range (by simp [h_floor]) hk'_range hν ?_ ?_
  · rw [Measure.map_smul _ (by fun_prop), h_law, ← h_level]
    exact F.toHyperbolicBasis.isLeFiberMeasure_frameVector hu h_mod b
  · refine Measure.ae_smul_measure (h_mem.mono fun g hg i j hj ↦ ?_) _
    exact (mem_floorFixingSubgroup ϱ T).1 hg i j
      ((splitFloor_lt_iff_besselFloor_lt b.is_le j).1 hj)

/-- Inversion turns the recursion for the convolutions `m_l` of the factors of the floors below `l`
around: `m_{a+1}⁻¹ = m_a⁻¹ ∗ θ_a⁻¹ ∗ η_a`, as `η_a` is invariant under inversion. Here the measures
are weighted by a factor `1/2` for each of `θ_a` and `η_a`. -/
theorem smul_inv_partialGroupMeasure_succ (a : Fin ϱ) :
    (2 : ℝ≥0∞)⁻¹ ^ (2 * (a.val + 1)) • (F.partialGroupMeasure 0 (a + 1)).inv =
      (((2 : ℝ≥0∞)⁻¹ ^ (2 * a.val) • (F.partialGroupMeasure 0 a).inv) ∗ₘ
        ((2 : ℝ≥0∞)⁻¹ • (F.floorMeasure a).inv)) ∗ₘ
          ((2 : ℝ≥0∞)⁻¹ • floorHeisenbergMeasure hT a) := by
  rw [F.partialGroupMeasure_add 0 a 1, Nat.zero_add, partialGroupMeasure_succ,
    partialGroupMeasure_zero, Measure.dirac_one_mconv,
    HermitianPlace.floorHeisenbergMeasureAt_of_lt _ _ _ a.isLt,
    ← hT.floorHeisenbergMeasure_eq_complex]
  simp only [Measure.inv_mconv, Measure.inv_eq_self, Measure.mconv_smul_left,
    Measure.mconv_smul_right, smul_smul, Measure.mconv_assoc]
  ring_nf

/-- **The Gram fiber bound for the floors below `l`.** For `l ≤ ϱ`, let
`m_l = (η_{l-1} ∗ θ_{l-1}) ∗ ⋯ ∗ (η_0 ∗ θ_0)` be the convolution of the factors of the floors below
`l`, and let `k` list the `2 l` basis vectors `e_a`, `e*_a` with `a < l`. Then `2 ^ (-2 l)` times
the image of `m_l` under inversion is below the Gram fiber at these vectors. -/
theorem isLeFiberMeasure_gram_inv_partialGroupMeasure {l : ℕ} (hl : l ≤ ϱ) {c : ℕ}
    {k : Fin c → BesselIndex ϱ κ} (hk : Function.Injective k)
    (hk_range : Set.range k = {i | splitFloor i < l}) :
    IsLeFiberMeasure volume (hermitianLebesgue c) (isHermitian_hyperbolicGram (κ := Fin ϱ) hT).gram
      ((isHermitian_hyperbolicGram (κ := Fin ϱ) hT).gram
        ((1 : Matrix _ _ ℂ).submatrix id k))
      (((2 : ℝ≥0∞)⁻¹ ^ (2 * l) • (F.partialGroupMeasure 0 l).inv).map fun g ↦
        (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          (1 : Matrix _ _ ℂ).submatrix id k) := by
  -- Append the vectors `e_0, e*_0, e_1, e*_1, …` in turn.
  induction l generalizing c with
  | zero =>
    obtain rfl : c = 0 := by simpa using hk_range
    have h_map : Measurable fun g : unitaryGroupOf (splitGram ϱ T) ↦
        (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          (1 : Matrix _ _ ℂ).submatrix id k := by fun_prop
    rw [mul_zero, pow_zero, one_smul, partialGroupMeasure_zero, Measure.inv,
      Measure.map_dirac' measurable_inv, inv_one, Measure.map_dirac' h_map,
      Subgroup.coe_one, Units.val_one, Matrix.one_mul]
    exact unitaryGroupOf.isLeFiberMeasure_gram_dirac_of_fin_zero
      (isHermitian_hyperbolicGram (κ := Fin ϱ) hT) _
  | succ a ih =>
    obtain ⟨u, hu, -⟩ := F.exists_det_eq
    have hJu : IsUnit (splitGram ϱ T) :=
      isUnit_splitGram ϱ ((isUnit_iff_isUnit_det T).2 (hu ▸ u.isUnit))
    lift a to Fin ϱ using hl
    obtain ⟨c₀, k₀, hk₀, hk₀_range⟩ :=
      ({i : BesselIndex ϱ κ | splitFloor i < a}).toFinite.fin_param
    obtain ⟨c₁, k₁, hk₁, hk₁_range⟩ :=
      ({i : BesselIndex ϱ κ | splitFloor i < a ∨ i = .inl a}).toFinite.fin_param
    have h_frame := F.isLeFiberMeasure_gram_mconv_inv_floorMeasure a.castSucc hk₀ hk₁
      (by simpa using hk₀_range) (by rw [hk₁_range]; ext i; simp [or_comm])
      (ih a.isLt.le hk₀ hk₀_range)
    rw [F.smul_inv_partialGroupMeasure_succ a]
    refine unitaryGroupOf.isLeFiberMeasure_gram_one_submatrix_mconv_of_range_eq _
      hJu hk₁ hk hk₁_range (j := .inr (.inr a)) (by simp) ?_ h_frame ?_ ?_
    · rw [hk_range]
      ext i
      rcases i with b | j | b <;> simp [Fin.ext_iff] <;> omega
    · rw [Measure.map_smul _ (by fun_prop)]
      simpa using isLeFiberMeasure_dualVector hT a
    · refine Measure.ae_smul_measure ?_ _
      rw [hT.floorHeisenbergMeasure_eq_complex]
      refine (HermitianPlace.complex.ae_floorHeisenbergMeasure_mem_floorUnipotent hT a).mono ?_
      rintro g hg i j (hj | rfl)
      · exact (mem_floorFixingSubgroup ϱ T).1 (mem_floorUnipotent.1 hg).1 i j
          ((splitFloor_lt_iff_besselFloor_lt a.isLt.le j).1 hj)
      · exact apply_inl_of_mem_floorUnipotent hg i

/-- **The Gram fiber bound with the top floor.** With `m_ϱ` the convolution of the factors of the
floors below `ϱ`, `2 ^ (-(2 ϱ + 1))` times the image of `θ_ϱ ∗ m_ϱ` under inversion, that is of
`m_ϱ⁻¹ ∗ θ_ϱ⁻¹`, is below the Gram fiber at the `2 ϱ + 1` vectors `e_a`, `e*_a` and `z`. -/
theorem isLeFiberMeasure_gram_inv_partialGroupMeasure_mconv_inv_floorMeasure {c : ℕ}
    {k : Fin c → BesselIndex ϱ κ} (hk : Function.Injective k)
    (hk_range : Set.range k = insert (BesselIndex.z ϱ κ) {i | splitFloor i < ϱ}) :
    IsLeFiberMeasure volume (hermitianLebesgue c) (isHermitian_hyperbolicGram (κ := Fin ϱ) hT).gram
      ((isHermitian_hyperbolicGram (κ := Fin ϱ) hT).gram
        ((1 : Matrix _ _ ℂ).submatrix id k))
      (((2 : ℝ≥0∞)⁻¹ ^ (2 * ϱ + 1) •
        ((F.partialGroupMeasure 0 ϱ).inv ∗ₘ (F.floorMeasure ϱ).inv)).map fun g ↦
          (g.val : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
            (1 : Matrix _ _ ℂ).submatrix id k) := by
  obtain ⟨c₀, k₀, hk₀, hk₀_range⟩ :=
    ({i : BesselIndex ϱ κ | splitFloor i < ϱ}).toFinite.fin_param
  have h := F.isLeFiberMeasure_gram_mconv_inv_floorMeasure (Fin.last ϱ) hk₀ hk
    (by simpa using hk₀_range) (by simpa using hk_range)
    (F.isLeFiberMeasure_gram_inv_partialGroupMeasure le_rfl hk₀ hk₀_range)
  rwa [Measure.mconv_smul_right, Measure.mconv_smul_left, smul_smul, ← pow_succ',
    Fin.val_last] at h

end PlaceData

end TauCeti
