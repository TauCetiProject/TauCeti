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
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# The depth weight and the floor modulus of a place datum

Let `F` be a place datum (`TauCeti.PlaceData`) for the unitary group `G` of the split form of `T`,
with `ϱ` hyperbolic pairs `e_a`, `e*_a`. The depth of `e_a` at two points `x` and `x y` of `G` is
the inverse volume of the set `𝔡_a(x, y)` of stable products (`TauCeti.stableDepth`), for the close
pairs of `F`. The **depth weight** of length `j` is the product over `a < j` of the powers
`depth_a(x, y)^{-s}`. The exponent is `s = dim X' - (3 n + 1 + m)`, `n = ϱ + 1`, where `X'` is the
space of the free orthonormal vectors (`TauCeti.HyperbolicBasis.freeVectors`).

The **floor modulus** of a unit `g` on floor `l` is `|g|^{r + 1/2}`, where
`r = #κ + 1 + 2 (ϱ - (l + 1))` is the number of basis vectors of floor above `l`.
For a self-adjoint `g` it is the factor by which
`(v, β) ↦ (g v, g β)` scales the measure of the parameters `(v, β)` of the Heisenberg group of
floor `l`.

The mass of a function `c` on floor `j` is bounded by `B` (`TauCeti.PlaceData.FloorMassLe`) if for
every `g` the integral of `c(σ g)` over the `σ` of floor `j` with `σ g` near at `j + 1` is at most
`B`.

## Main definitions

* `TauCeti.PlaceData.depth`: the depth of `e_a` at two points, for the close pairs of a place datum.
* `TauCeti.depthExponent`: the exponent `s`.
* `TauCeti.PlaceData.depthWeight`: the depth weight.
* `TauCeti.floorModulus`: the floor modulus, a homomorphism from the units to `ℝ≥0`.
* `TauCeti.PlaceData.FloorMassLe`: a bound for the mass of a function on a floor.

## Main results

* `TauCeti.PlaceData.depthWeight_succ`: the weight of length `a + 1` has the additional factor
  `depth_a^{-s}`.
* `TauCeti.PlaceData.depthWeight_mul_left`: the weight of length `j` at `x` and `x y` depends only
  on the coset `Q_j x`, for `Q_j = TauCeti.partialUnitriangularSubgroup ϱ T j`.
* `TauCeti.HermitianPlace.map_smul_volume_prod_ν`: the floor modulus as a scaling factor.
* `TauCeti.PlaceData.floorMassLe_succ_top`: the constant function `1` has mass at most `1` on the
  floor of `H`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6: files
`src/New/Spanning/Frames/Levels.lean` (`New.Floors.PlaceData.depth`,
`New.Floors.PlaceData.volumeExponent`, `New.Floors.PlaceData.depthWeight`,
`New.Floors.PlaceData.floorModulus`), `src/New/Spanning/Frames/Depth.lean`
(`New.Floors.PlaceData.depthWeight_succ`, `New.Floors.PlaceData.depthWeight_mul_left`) and
`src/New/Spanning/Frames/Correlations.lean` (`New.Floors.PlaceData.FloorMassLe`).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace TauCeti

/-! ### The floor modulus -/

section FloorModulus

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A]

/-- The **floor modulus** `|g|^{r + 1/2}` of a unit `g` on floor `l`, for `ϱ` hyperbolic pairs and a
middle block indexed by `κ ⊕ Unit`. Here `|g|` is the modulus `distribHaarChar A g`, and
`r = #κ + 1 + 2 (ϱ - (l + 1))` is, for `l < ϱ`, the number of basis vectors of floor above `l`. -/
noncomputable def floorModulus (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) : Aˣ →* ℝ≥0 where
  toFun g := distribHaarChar A g ^ (((Fintype.card κ + 1 + 2 * (ϱ - (l + 1)) : ℕ) : ℝ) + 1 / 2)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, NNReal.mul_rpow]

theorem floorModulus_apply (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) (g : Aˣ) :
    floorModulus ϱ κ l g =
      distribHaarChar A g ^ (((Fintype.card κ + 1 + 2 * (ϱ - (l + 1)) : ℕ) : ℝ) + 1 / 2) := (rfl)

@[simp]
theorem floorModulus_pos (ϱ : ℕ) (κ : Type*) [Fintype κ] (l : ℕ) (g : Aˣ) :
    0 < floorModulus ϱ κ l g :=
  NNReal.rpow_pos distribHaarChar_pos

end FloorModulus

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ]

/-- **The floor modulus as a scaling factor.** For a floor `a < ϱ` and a self-adjoint unit `u`, the
map `(v, β) ↦ (u v, u β)` on the parameters of the Heisenberg group of floor `a`, the vectors `v` of
floor above `a` and the skew elements `β`, carries their measure to `(floorModulus ϱ κ a u)⁻¹` times
itself. -/
theorem HermitianPlace.map_smul_volume_prod_ν [ContinuousStar A] [T2Space A]
    [SecondCountableTopology A] [BorelSpace A] (P : HermitianPlace A) (a : Fin ϱ) {u : Aˣ}
    (hu : IsSelfAdjoint (u : A)) :
    ((volume : Measure ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A)).prod P.ν).map
        (Prod.map (u • ·) hu.mulSkewAdjoint) =
      (floorModulus ϱ κ a u)⁻¹ • (volume : Measure _).prod P.ν := by
  classical
  have := P.isAddHaarMeasure_volume
  have := P.sigmaFinite_volume
  have h_card : Fintype.card {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} =
      Fintype.card κ + 1 + 2 * (ϱ - (a + 1)) := by
    rw [card_subtype_le_splitFloor a.is_lt]
    simp
  -- on the vectors, multiplication by `u` is the matrix `u • 1`, of determinant `u ^ r`
  have h_vec : (volume : Measure ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A)).map
      (u • ·) = (distribHaarChar A u ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1))))⁻¹ • volume := by
    have h := P.map_mulVec_volume
      ((u : A) • (1 : Matrix {i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} _ A))
      (u ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))) (by
        rw [det_smul, det_one, mul_one, h_card, Units.val_pow_eq_pow_val])
    rw [map_pow] at h
    rw [← h]
    congr 1
    ext v : 1
    simp [smul_mulVec, Units.smul_def]
  have h_mod : ((distribHaarChar A u ^ (Fintype.card κ + 1 + 2 * (ϱ - (a + 1))))⁻¹ *
      distribHaarChar A u ^ (-(1 / 2 : ℝ)) : ℝ≥0) = (floorModulus ϱ κ a u)⁻¹ := by
    rw [floorModulus_apply, NNReal.rpow_add distribHaarChar_pos.ne', NNReal.rpow_natCast,
      NNReal.rpow_neg, mul_inv]
  have h_skew : P.ν.map hu.mulSkewAdjoint = distribHaarChar A u ^ (-(1 / 2 : ℝ)) • P.ν := by
    rw [P.map_mul_ν u hu, ENNReal.smul_def,
      ENNReal.coe_rpow_of_ne_zero distribHaarChar_pos.ne']
  rw [← Measure.map_prod_map _ _ (measurable_const_smul u) hu.measurable_mulSkewAdjoint, h_vec,
    h_skew, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, h_mod]

/-! ### The depth weight -/

/-- The exponent `s = (#ι - 2 p) - (3 n + 1 + m)` of the depths in the depth weight, `n = ϱ + 1`,
where `#ι - 2 p` is the number of free orthonormal vectors (`TauCeti.FreeIndex`). -/
def depthExponent (ϱ : ℕ) (ι : Type*) [Fintype ι] (m : ℕ) : ℕ :=
  Fintype.card (FreeIndex ι m) - (3 * (ϱ + 1) + 1 + m)

theorem depthExponent_eq (ϱ : ℕ) (ι : Type*) [Fintype ι] (m : ℕ) : depthExponent ϱ ι m =
    Fintype.card ι - 2 * hyperbolicBlockRank m - (3 * (ϱ + 1) + 1 + m) := by
  rw [depthExponent, Fintype.card_fin]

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

/-- The **depth weight** of length `j` at the points `x` and `x y`: the product of the powers
`depth_a(x, y)^{-s}` over the `e_a` with `a < j`, for `s = depthExponent ϱ ι m`. -/
noncomputable def depthWeight (j : ℕ) (x y : unitaryGroupOf (splitGram ϱ T)) : ℝ≥0∞ :=
  ∏ a : Fin ϱ with a.val < j, (F.depth a x y)⁻¹ ^ depthExponent ϱ ι m

theorem depthWeight_def (j : ℕ) (x y : unitaryGroupOf (splitGram ϱ T)) : F.depthWeight j x y =
    ∏ a : Fin ϱ with a.val < j, (F.depth a x y)⁻¹ ^ depthExponent ϱ ι m := (rfl)

/-- The depth weight is the product of the `s`-th powers of the volumes of the sets of stable
products. -/
theorem depthWeight_eq_prod_volume (j : ℕ) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight j x y = ∏ a : Fin ϱ with a.val < j,
      volume (stableProducts (splitGram ϱ T) (GramSize.splitFrameVec A ϱ κ) F.closePairs a
        (x : GL (BesselIndex ϱ κ) A) y) ^ depthExponent ϱ ι m := by
  simp [depthWeight_def, depth_def, stableDepth_def]

@[simp]
theorem depthWeight_zero (x y : unitaryGroupOf (splitGram ϱ T)) : F.depthWeight 0 x y = 1 := by
  simp [depthWeight_def]

/-- The weight of length `a + 1` is that of length `a` times `depth_a^{-s}`. -/
theorem depthWeight_succ (a : Fin ϱ) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight (a + 1) x y =
      F.depthWeight a x y * (F.depth a x y)⁻¹ ^ depthExponent ϱ ι m := by
  have h : (Finset.univ.filter fun b : Fin ϱ ↦ (b : ℕ) < a + 1) =
      insert a (Finset.univ.filter fun b : Fin ϱ ↦ (b : ℕ) < a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [depthWeight_def, h, Finset.prod_insert (by simp), mul_comm, depthWeight_def]

/-- From length `ϱ` on, the depth weight is the product over all the `e_a`. -/
theorem depthWeight_of_le (hj : ϱ ≤ j) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight j x y = ∏ a : Fin ϱ, (F.depth a x y)⁻¹ ^ depthExponent ϱ ι m := by
  rw [depthWeight_def, Finset.filter_true_of_mem fun a _ ↦ a.is_lt.trans_le hj]

/-- The depth weight of length `j` at `x` and `x y` depends only on the coset `Q_j x`. -/
theorem depthWeight_mul_left {ξ : unitaryGroupOf (splitGram ϱ T)}
    (hξ : ξ ∈ partialUnitriangularSubgroup ϱ T j) (x y : unitaryGroupOf (splitGram ϱ T)) :
    F.depthWeight j (ξ * x) y = F.depthWeight j x y := by
  rw [depthWeight_def, depthWeight_def]
  exact Finset.prod_congr rfl fun a ha ↦ by
    rw [F.depth_mul_left (Finset.mem_filter.1 ha).2 hξ]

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
