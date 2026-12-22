/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Heisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Orbit
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Measures on the sections of the isotropic cone of a floor

Let `A` be a place (`TauCeti.HermitianPlace`), `h = splitGram ϱ T` the split form, for a hermitian
`T`, and `V_a` the span of the basis vectors of floor at least `a`, for `a < ϱ`. The **section** at
`c` is the set of the isotropic vectors `y ∈ V_a` with `h(e_a, y) = c`, that is with coordinate `c`
at `e*_a`. For a unit `c` it is the orbit of `c e*_a` under the Heisenberg group `𝒩_a` of floor `a`:
the points `c n⁻¹ e*_a` (`TauCeti.sectionPoint`), `n ∈ 𝒩_a`, are its points, each once.

The **section measure** at `c` (`TauCeti.HermitianPlace.sectionMeasure`) is the image of the
Heisenberg measure `η_a` under `n ↦ c n⁻¹ e*_a`, times `|c|^r`, where `|c|` is the modulus of `c`
and `r` the number of basis vectors of floor at least `a + 1`. With this factor the quadric measure
of floor `a` on the isotropic vectors is the integral of the section measures over `c`, for the Haar
measure `dc` of `A` (`TauCeti.HyperbolicBasis.lintegral_floorQuadricMeasure_zero`). The section
measures are defined for units `c`; almost every element of a place is a unit.

## Main definitions

* `TauCeti.sectionPoint`: the point `c n⁻¹ e*_a`.
* `TauCeti.HermitianPlace.sectionMeasure`: the measure on the section at a unit `c`.

## Main results

* `TauCeti.star_sectionPoint_dotProduct_splitGram_mulVec`: the points `c n⁻¹ e*_a` are isotropic.
* `TauCeti.bijOn_sectionPoint_floorUnipotent`: for a unit `c`, `n ↦ c n⁻¹ e*_a` is a bijection from
  `𝒩_a` onto the section at `c`.
* `TauCeti.HermitianPlace.sectionPoint_floorHeisenbergParam`: the coordinates of `c n⁻¹ e*_a` for a
  Heisenberg element `n = ν_a(v, β)`.
* `TauCeti.HermitianPlace.ae_sectionMeasure`: the section measure at `c` is carried by the section
  at `c`.
* `TauCeti.HyperbolicBasis.lintegral_floorQuadricMeasure_zero`: the quadric measure of floor `a` on
  the isotropic vectors is the integral of the section measures.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), file `src/New/Spanning/Frames/QuadricVolumes.lean`, declarations
`New.Floors.sectionPoint`, `New.Floors.sectionMeasure` and
`New.Floors.exists_sectionPoint_heisenbergElem_eq`. There the section measure is defined for all
`c ∈ A`, with a modulus that is infinite at the non-units.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace TauCeti

/-! ### The points of a section -/

section Point

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {μ : Type*} [Fintype μ] [DecidableEq μ]
  {T : Matrix μ μ R}

/-- The point `c n⁻¹ e*_a`. For `n` in the Heisenberg group of floor `a` it is an isotropic vector
`y` with `h(e_a, y) = c`. -/
def sectionPoint (a : Fin ϱ) (c : R) (n : unitaryGroupOf (splitGram ϱ T)) : SplitIndex ϱ μ → R :=
  c • ((n⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (SplitIndex ϱ μ) R).val *ᵥ
    Pi.single (.inr (.inr a)) 1

/-- `sectionPoint a c n` is `c n⁻¹ e*_a`. -/
theorem sectionPoint_def (a : Fin ϱ) (c : R) (n : unitaryGroupOf (splitGram ϱ T)) :
    sectionPoint a c n =
      c • ((n⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (SplitIndex ϱ μ) R).val *ᵥ
        Pi.single (.inr (.inr a)) 1 := (rfl)

@[simp]
theorem sectionPoint_one (a : Fin ϱ) (c : R) :
    sectionPoint a c (1 : unitaryGroupOf (splitGram ϱ T)) = c • Pi.single (.inr (.inr a)) 1 := by
  rw [sectionPoint_def, inv_one, Subgroup.coe_one, Units.val_one, one_mulVec]

/-- The points are linear in `c`. -/
theorem sectionPoint_mul_left (a : Fin ϱ) (b c : R) (n : unitaryGroupOf (splitGram ϱ T)) :
    sectionPoint a (b * c) n = b • sectionPoint a c n := by
  simp [sectionPoint_def, mul_smul]

/-- `c (σ τ)⁻¹ e*_a = τ⁻¹ (c σ⁻¹ e*_a)`. -/
theorem sectionPoint_mul (a : Fin ϱ) (c : R) (σ τ : unitaryGroupOf (splitGram ϱ T)) :
    sectionPoint a c (σ * τ) =
      ((τ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (SplitIndex ϱ μ) R).val *ᵥ
        sectionPoint a c σ := by
  simp only [sectionPoint_def, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul,
    ← mulVec_mulVec, mulVec_smul]

/-- The points `c n⁻¹ e*_a` are isotropic for the split form. -/
@[simp]
theorem star_sectionPoint_dotProduct_splitGram_mulVec (a : Fin ϱ) (c : R)
    (n : unitaryGroupOf (splitGram ϱ T)) :
    star (sectionPoint a c n) ⬝ᵥ splitGram ϱ T *ᵥ sectionPoint a c n = 0 := by
  have h (x : SplitIndex ϱ μ → R) (g : unitaryGroupOf (splitGram ϱ T)) :
      star ((g : GL (SplitIndex ϱ μ) R).val *ᵥ x) ⬝ᵥ
        splitGram ϱ T *ᵥ (g : GL (SplitIndex ϱ μ) R).val *ᵥ x = star x ⬝ᵥ splitGram ϱ T *ᵥ x := by
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, Matrix.mul_assoc,
      unitaryGroupOf.conjTranspose_mul_mul_cancel]
  rw [sectionPoint_def, ← mulVec_smul, h]
  simp [mulVec_smul]

/-- For `n` in the unitary group and the Weyl element `w_a(c)`, the vector `(w_a(c)⁻¹ n)⁻¹ e_a` is
the point `c n⁻¹ e*_a`. -/
theorem frameOrbitPoint_floorWeylElement_inv_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (a : Fin ϱ) (c : Rˣ)
    (n : unitaryGroupOf (splitGram ϱ T)) :
    frameOrbitPoint a.castSucc ((floorWeylElement T a c)⁻¹ * n) = sectionPoint a (c : R) n := by
  rw [frameOrbitPoint_mul, frameOrbitPoint_def, inv_inv, besselFrame_castSucc,
    floorWeylElement_mulVec_single_inl, mulVec_smul, sectionPoint_def]

/-- **The section at a unit `c` is parametrised by the Heisenberg group.** For a hermitian `T` and
`a < ϱ`, the map `n ↦ c n⁻¹ e*_a` is a bijection from `𝒩_a` onto the isotropic vectors `y` supported
on the floors at least `a` with coordinate `h(e_a, y) = c` at `e*_a`. -/
theorem bijOn_sectionPoint_floorUnipotent {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (hT : T.IsHermitian) (a : Fin ϱ) (c : Rˣ) :
    Set.BijOn (sectionPoint (T := T) a (c : R)) (floorUnipotent ϱ T a)
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        y (.inr (.inr a)) = c} := by
  -- inversion on `𝒩_a`, then the case `c = 1`, then multiplication by `c`
  have h_inv : Set.BijOn (·⁻¹) (floorUnipotent ϱ T a : Set (unitaryGroupOf (splitGram ϱ T)))
      (floorUnipotent ϱ T a) :=
    ⟨fun _ h ↦ inv_mem h, inv_injective.injOn, fun n hn ↦ ⟨n⁻¹, inv_mem hn, inv_inv n⟩⟩
  have h_one := bijOn_mulVec_eStar_floorUnipotent hT a
  simp only [star_single_inl_dotProduct_splitGram_mulVec] at h_one
  refine (Set.BijOn.comp (g := fun y : BesselIndex ϱ κ → R ↦ (c : R) • y) ?_
    (h_one.comp h_inv)).congr fun n _ ↦ (sectionPoint_def a (c : R) n).symm
  refine ⟨fun y ⟨h₀, h₂, h₁⟩ ↦ ⟨fun j hj ↦ by simp [h₀ j hj], by simp [mulVec_smul, h₂], by
    simp [h₁]⟩, fun x _ y _ hxy ↦ ?_, fun y ⟨h₀, h₂, h₁⟩ ↦
    ⟨(↑c⁻¹ : R) • y, ⟨fun j hj ↦ by simp [h₀ j hj], by simp [mulVec_smul, h₂], by simp [h₁]⟩, by
      simp [smul_smul]⟩⟩
  simpa [smul_smul] using congrArg ((↑c⁻¹ : R) • ·) hxy

/-- `n ↦ c n⁻¹ e*_a` is continuous. -/
@[fun_prop]
theorem continuous_sectionPoint [TopologicalSpace R] [IsTopologicalRing R] (a : Fin ϱ) (c : R) :
    Continuous (sectionPoint (T := T) a c) := by
  simp_rw [funext (sectionPoint_def (T := T) a c)]
  exact ((unitaryGroupOf.continuous_val.comp continuous_inv).matrix_mulVec
    continuous_const).const_smul c

end Point

/-! ### The section measures -/

namespace HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {ϱ : ℕ} {μ : Type*} [Fintype μ]
  [DecidableEq μ] {T : Matrix μ μ A} (hT : T.IsHermitian) (a : Fin ϱ)

/-- For the Heisenberg element `n = ν_a(v, β)`, the point `c n⁻¹ e*_a` is
`c (e*_a - v - (β + star (τ h(v, v))) e_a)`. -/
theorem sectionPoint_floorHeisenbergParam (c : A)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    sectionPoint a c (P.floorHeisenbergParam hT a p) =
      c • (Pi.single (.inr (.inr a)) 1 - Function.extend Subtype.val p.1 0 -
        ((p.2 : A) + star (P.τ * (star (Function.extend Subtype.val p.1 0) ⬝ᵥ
          splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0))) • Pi.single (.inl a) 1) := by
  rw [sectionPoint_def, floorHeisenbergParam_def, floorHeisenbergElement_inv,
    floorHeisenbergElement_mulVec_single_eStar]
  simp only [Pi.neg_apply, extend_floor_apply_e, neg_zero, star_zero, sub_zero, star_neg,
    neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg]
  congr 1
  module

/-- The **section measure** at a unit `c`: the measure `dy / dc = |c|^r dη_a(n)` on the isotropic
vectors `y = c n⁻¹ e*_a` with `h(e_a, y) = c`, where `η_a` is the Heisenberg measure of floor `a`
and `r = #μ + 2 (ϱ - (a + 1))` is the number of basis vectors of floor at least `a + 1`
(`TauCeti.card_subtype_le_splitFloor`). -/
noncomputable def sectionMeasure (c : Aˣ) : Measure (SplitIndex ϱ μ → A) :=
  (distribHaarChar A c : ℝ≥0∞) ^ (Fintype.card μ + 2 * (ϱ - (a + 1))) •
    (P.floorHeisenbergMeasure hT a).map (sectionPoint a (c : A))

/-- The section measure as a multiple of an image of the Heisenberg measure. -/
theorem sectionMeasure_def (c : Aˣ) : P.sectionMeasure hT a c =
    (distribHaarChar A c : ℝ≥0∞) ^ (Fintype.card μ + 2 * (ϱ - (a + 1))) •
      (P.floorHeisenbergMeasure hT a).map (sectionPoint a (c : A)) := (rfl)

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

omit [ContinuousStar A] in
/-- Integrals for the section measure are integrals over the Heisenberg group. -/
theorem lintegral_sectionMeasure (c : Aˣ) {f : (SplitIndex ϱ μ → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂P.sectionMeasure hT a c =
      (distribHaarChar A c : ℝ≥0∞) ^ (Fintype.card μ + 2 * (ϱ - (a + 1))) *
        ∫⁻ n, f (sectionPoint a (c : A) n) ∂P.floorHeisenbergMeasure hT a := by
  rw [sectionMeasure_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf (continuous_sectionPoint a (c : A)).measurable]

/-- The section measure at `c` is carried by the section at `c`: almost every `y` is isotropic, has
coordinate `h(e_a, y) = c` at `e*_a`, and lies in `V_a`. -/
theorem ae_sectionMeasure (c : Aˣ) : ∀ᵐ y ∂P.sectionMeasure hT a c,
    star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧ y (.inr (.inr a)) = c ∧
      ∀ i, splitFloor i < (a : ℕ) → y i = 0 := by
  have hs : MeasurableSet {y : SplitIndex ϱ μ → A | star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
      y (.inr (.inr a)) = c ∧ ∀ i, splitFloor i < (a : ℕ) → y i = 0} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (IsClosed.inter ?_ (.inter ?_ ?_)).measurableSet
    · exact isClosed_eq (continuous_star.dotProduct
        (continuous_const.matrix_mulVec continuous_id)) continuous_const
    · exact isClosed_eq (continuous_apply _) continuous_const
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply i) continuous_const
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (continuous_sectionPoint a (c : A)).measurable.aemeasurable hs,
    P.floorHeisenbergMeasure_def hT a, (P.measurableEmbedding_floorHeisenbergParam hT a).ae_map_iff]
  refine .of_forall fun p ↦ ⟨star_sectionPoint_dotProduct_splitGram_mulVec a _ _, ?_, fun i hi ↦ ?_⟩
  · rw [sectionPoint_floorHeisenbergParam]
    simp
  · have h₁ : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
    have h₂ : i ≠ .inl a := by rintro rfl; simp at hi
    have h₃ : Function.extend Subtype.val p.1 (0 : SplitIndex ϱ μ → A) i = 0 :=
      Function.extend_val_apply' (p := (a + 1 ≤ splitFloor ·)) (by omega)
    rw [sectionPoint_floorHeisenbergParam]
    simp [h₁, h₂, h₃]

end HermitianPlace

/-- **The quadric measure of a floor is the integral of its section measures.** For `a < ϱ`, when
`det T` is a unit of modulus `1`, integration over the isotropic vectors `y` of `V_a` for the
quadric measure is integration over `c = h(e_a, y)` for the Haar measure of `A` and then over the
section at `c`. -/
theorem HyperbolicBasis.lintegral_floorQuadricMeasure_zero {A : Type*} [CommRing A] [StarRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
    (P : HermitianPlace A) [ContinuousStar A] [PolishSpace A] [BorelSpace A] {ϱ : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} (hT : T.IsHermitian)
    (a : Fin ϱ) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (F : HyperbolicBasis T ι m) {u : Aˣ}
    (hu : T.det = u) (h_mod : distribHaarChar A u = 1) {f : (BesselIndex ϱ κ → A) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, f y ∂F.floorQuadricMeasure P ϱ a 0 =
      ∫⁻ c : Aˣ, ∫⁻ y, f y ∂P.sectionMeasure hT a c ∂(volume : Measure A).comap Units.val := by
  have := P.isAddHaarMeasure_volume
  have hO : Measurable (frameOrbitPoint (T := T) a.castSucc) := by fun_prop
  have hg : Measurable fun p : Aˣ × unitaryGroupOf (splitGram ϱ T) ↦
      (floorWeylElement T a p.1)⁻¹ * p.2 := by fun_prop
  have hfO := (hf.comp hO).comp hg
  rw [← P.map_frameOrbitPoint_lowerFloorMeasure hT a F hu h_mod, lintegral_map hf hO,
    P.lowerFloorMeasure_def hT a]
  refine (lintegral_map (hf.comp hO) hg).trans ((lintegral_prod _ hfO.aemeasurable).trans ?_)
  rw [Measure.unitsModulusMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfO.lintegral_prod_right']
  refine lintegral_congr fun c ↦ ?_
  rw [P.lintegral_sectionMeasure hT a c hf]
  simp only [Pi.mul_apply, Function.comp_apply, frameOrbitPoint_floorWeylElement_inv_mul,
    Fintype.card_sum, Fintype.card_unit]

end TauCeti
