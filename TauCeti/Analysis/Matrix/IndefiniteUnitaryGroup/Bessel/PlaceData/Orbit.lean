/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Pair
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.HermitianPlace.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The images of the floor measures on the quadrics

Let `F` be a place datum (`TauCeti.PlaceData`) with floor measures `θ_b = F.floorMeasure b`, and
let `(e_0, …, e_{ϱ-1}, z)` be the frame `TauCeti.besselFrame`, with vectors `f_b`. For every
`b ≤ ϱ` the image of `θ_b` under `σ ↦ σ⁻¹ f_b` is the quadric measure of floor `b`
(`TauCeti.PlaceData.map_frameOrbitPoint_floorMeasure`).

On the top floor this is a field of the place datum. For `a < ϱ`, the quadric measures of floor `a`
are also those obtained from the plane of `e_a` and `e*_a`
(`TauCeti.HyperbolicBasis.floorQuadricMeasure_eq_map`). With the Weyl element `w_a(c)` and `n` in
the Heisenberg group `N_a`, the vector `(w_a(c)⁻¹ n)⁻¹ e_a` is `n⁻¹ (c e*_a)`. As `n` runs through
`N_a` it runs through the isotropic vectors of `V_a` with coordinate `c` at `e*_a`, and the density
`|c|^d` of `θ_a` is the scaling factor of `v ↦ c v` on the `d` coordinates of `V_{a+1}`.

## Main results

* `TauCeti.HermitianPlace.map_frameOrbitPoint_lowerFloorMeasure`: the image of `θ_a`, `a < ϱ`.
* `TauCeti.PlaceData.map_frameOrbitPoint_floorMeasure`: the image of `θ_b`, `b ≤ ϱ`.
* `TauCeti.PlaceData.floorMeasure_ne_zero`: the floor measures are nonzero.
* `TauCeti.PlaceData.topFloorMeasure_ne_zero`: the measure `θ_top` is nonzero.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Spanning/Frames/Levels.lean`, declarations
`New.Floors.PlaceData.inclMatrix_mulVec_flatChart_eq_heisenbergElem_mulVec` and
`New.Floors.PlaceData.measurePreserving_orbitPoint`. `TauCeti.PlaceData.floorMeasure_ne_zero` is
adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0, descended
from grh-lean), same file, `New.Floors.PlaceData.floorMeasure_ne_zero`; there `μ_H` is a
probability measure, here it is nonzero by the field `neZero_measureH` of the place datum.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal MeasureTheory Pointwise

namespace TauCeti

/-! ### The images of the floor measures -/

namespace HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} (hT : T.IsHermitian) (a : Fin ϱ)

/-- For `n = ν_a(-v, β)` the vector `(w_a(c)⁻¹ n)⁻¹ e_a = n⁻¹ (c e*_a)` is the isotropic vector of
`V_a` with coordinates `c`, `c v` and a reflection of `β`. -/
private theorem exists_frameOrbitPoint_eq (c : Aˣ)
    (v : {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A) :
    ∃ s : skewAdjoint A, ∀ β : skewAdjoint A,
    frameOrbitPoint a.castSucc ((floorWeylElement T a c)⁻¹ * P.floorHeisenbergParam hT a (-v, β)) =
      Function.extend a.floorPairIncl
        (P.quadricChart (T.upperGram ϱ (a + 1)) 0 (c, (c : A) • v, s - β)) 0 := by
  let w : BesselIndex ϱ κ → A := Function.extend Subtype.val v 0
  let h : A := star w ⬝ᵥ splitGram ϱ T *ᵥ w
  have h_ext : Function.extend Subtype.val ((c : A) • v) (0 : BesselIndex ϱ κ → A) =
      (c : A) • w := by
    simpa using Function.extend_smul (c : A) Subtype.val v (0 : BesselIndex ϱ κ → A)
  have h_neg : Function.extend Subtype.val (-v) (0 : BesselIndex ϱ κ → A) = -w := by
    simpa using Function.extend_neg Subtype.val v (0 : BesselIndex ϱ κ → A)
  have hcc : Ring.inverse (star (c : A)) * star (c : A) = 1 := by
    rw [← Units.coe_star, Ring.inverse_unit, Units.inv_mul]
  refine ⟨⟨P.τ * h - star (P.τ * h), by rw [skewAdjoint.mem_iff]; simp⟩, fun β ↦ ?_⟩
  have h_form : star ((c : A) • w) ⬝ᵥ splitGram ϱ T *ᵥ ((c : A) • w) = star (c : A) * c * h := by
    simp [h, mulVec_smul, mul_assoc, mul_left_comm]
  rw [Fin.extend_floorPairIncl, quadricChart_inl, quadricChart_inr_inr,
    star_dotProduct_submatrix_mulVec Subtype.val_injective]
  simp only [quadricChart_inr_inl]
  rw [frameOrbitPoint_floorWeylElement_inv_mul, floorSectionPoint_floorHeisenbergParam, h_ext,
    h_form]
  simp only [h_neg, star_neg, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, sub_neg_eq_add,
    AddSubgroupClass.coe_sub, ZeroMemClass.coe_zero, mul_zero, zero_sub]
  rw [sub_eq_add_neg, ← neg_smul, smul_add, smul_add, smul_smul]
  congr 2
  linear_combination ((c : A) * P.τ * h) * hcc

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- For `a < ϱ` the image of `θ_a` under `σ ↦ σ⁻¹ e_a` is the quadric measure of floor `a` on the
isotropic vectors, when `det T` is a unit of modulus `1`. -/
theorem map_frameOrbitPoint_lowerFloorMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (F : HyperbolicBasis T ι m) {u : Aˣ} (hu : T.det = u) (h_mod : distribHaarChar A u = 1) :
    (P.lowerFloorMeasure hT a).map (frameOrbitPoint a.castSucc) =
      F.floorQuadricMeasure P ϱ a 0 := by
  have := P.isAddHaarMeasure_volume
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  let J := {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i}
  let U : Matrix J J A := T.upperGram ϱ (a + 1)
  have hE : Measurable fun x : SplitIndex 1 J → A ↦
      Function.extend (a.floorPairIncl (μ := κ ⊕ Unit)) x 0 :=
    TauCeti.MeasureTheory.measurable_extend _ _
  -- the integrand in the coordinates `c`, `v`, `α` of the quadric
  let Ψ (p : A × (J → A) × skewAdjoint A) : ℝ≥0∞ :=
    f (Function.extend a.floorPairIncl (P.quadricChart U 0 p) 0)
  have hΨ : Measurable Ψ := hf.comp (hE.comp (P.measurable_quadricChart U 0))
  have hΦ : Measurable fun p : A × (J → A) ↦ ∫⁻ α, Ψ (p.1, p.2, α) ∂P.ν :=
    (hΨ.comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  have hO : Measurable (frameOrbitPoint (T := T) a.castSucc) := by fun_prop
  have hg : Measurable fun p : Aˣ × unitaryGroupOf (splitGram ϱ T) ↦
      (floorWeylElement T a p.1)⁻¹ * p.2 := by fun_prop
  have hfO := (hf.comp hO).comp hg
  have hcard : Fintype.card κ + 1 + 2 * (ϱ - (a + 1)) = Fintype.card J := by
    rw [card_subtype_le_splitFloor a.isLt]
    simp
  rw [F.floorQuadricMeasure_eq_map P a hu h_mod, lintegral_map hf hE,
    P.lintegral_quadricMeasure U 0 (f := fun x ↦ f (Function.extend _ x 0)) (hf.comp hE),
    lintegral_map hf hO, lowerFloorMeasure_def]
  refine (lintegral_map (hf.comp hO) hg).trans ((lintegral_prod _ hfO.aemeasurable).trans ?_)
  rw [hcard]
  refine .trans (lintegral_congr fun c ↦ ?_)
    (P.lintegral_unitsModulusMeasure_smul (Φ := fun c v ↦ ∫⁻ α, Ψ (c, v, α) ∂P.ν) hΦ)
  have hN := (P.continuous_floorHeisenbergParam hT a).measurable
  have hc := hfO.comp (measurable_prodMk_left (x := c))
  rw [P.floorHeisenbergMeasure_def hT a]
  refine (lintegral_map hc hN).trans ((lintegral_prod _ (hc.comp hN).aemeasurable).trans ?_)
  rw [← lintegral_neg_eq_self]
  refine lintegral_congr fun v ↦ ?_
  obtain ⟨s, hs⟩ := P.exists_frameOrbitPoint_eq hT a c v
  refine .trans ?_ (lintegral_sub_left_eq_self _ s)
  exact lintegral_congr fun β ↦ congrArg f (hs β)

end HermitianPlace

/-- **The image of a floor measure is a quadric measure.** For every vector `f_b` of the frame
`(e_0, …, e_{ϱ-1}, z)`, the image of `θ_b` under `σ ↦ σ⁻¹ f_b` is the quadric measure of floor `b`,
the one of the quadric `h(y, y) = h(f_b, f_b)` in `V_b`. -/
theorem PlaceData.map_frameOrbitPoint_floorMeasure {A : Type*} [CommRing A] [StarRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
    {P : HermitianPlace A} {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {hT : T.IsHermitian} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    (F : PlaceData P ϱ hT ι m) (b : Fin (ϱ + 1)) :
    (F.floorMeasure b).map (frameOrbitPoint b) =
      F.toHyperbolicBasis.floorQuadricMeasure P ϱ b (P.frameSkew hT b) := by
  induction b using Fin.lastCases with
  | last => simpa only [Fin.val_last, floorMeasure_top] using F.map_topFloorMeasure
  | cast a =>
    obtain ⟨u, hu, h_mod⟩ := F.exists_det_eq
    rw [P.frameSkew_castSucc, Fin.val_castSucc, F.floorMeasure_of_lt a.isLt]
    exact P.map_frameOrbitPoint_lowerFloorMeasure hT a F.toHyperbolicBasis hu h_mod

/-- The floor measure `θ_l` of a place datum is nonzero for every index `l`. -/
@[simp]
theorem PlaceData.floorMeasure_ne_zero {A : Type*} [CommRing A] [StarRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
    {P : HermitianPlace A} {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {hT : T.IsHermitian} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    (F : PlaceData P ϱ hT ι m) (l : ℕ) : F.floorMeasure l ≠ 0 := by
  obtain hl | rfl | hl := lt_trichotomy l (ϱ + 1)
  · intro h
    have h_map := F.map_frameOrbitPoint_floorMeasure ⟨l, hl⟩
    rw [Fin.val_mk, h, Measure.map_zero] at h_map
    exact F.toHyperbolicBasis.floorQuadricMeasure_ne_zero P ϱ l _ h_map.symm
  · rw [F.floorMeasure_succ_top]
    exact F.measureH_ne_zero
  · rw [F.floorMeasure_of_gt hl]
    exact Measure.dirac_ne_zero

/-- The measure `θ_top` of a place datum is nonzero. -/
@[simp]
theorem PlaceData.topFloorMeasure_ne_zero {A : Type*} [CommRing A] [StarRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
    {P : HermitianPlace A} {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {hT : T.IsHermitian} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    (F : PlaceData P ϱ hT ι m) : F.topFloorMeasure ≠ 0 := by
  rw [← F.floorMeasure_top]
  exact F.floorMeasure_ne_zero ϱ

end TauCeti
