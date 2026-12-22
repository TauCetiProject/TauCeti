/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.DepthWeight
public import TauCeti.LinearAlgebra.Matrix.GramSize.Head.StableProducts
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
public import Mathlib.Probability.Kernel.Defs

/-!
# Gauges of a place datum

Let `F` be a place datum (`TauCeti.PlaceData`) for the unitary group `G` of the split form of `T`. A
**gauge** for `F` (`TauCeti.PlaceData.Gauge`) is a size (`TauCeti.GramSize`) for the split form with
compact sets of numbers of size `j`, together with a number `Λ ≥ 2`, the loss, whose powers bound
the moduli of units and the volumes of these sets. The level, the hyperbolic basis, the box and the
close pairs of `F` have size `1` for it. Two further conditions concern the space `X'` of the
free orthonormal vectors (`TauCeti.HyperbolicBasis.freeVectors`) and the quadrics of a block of
`2 m + 2` orthonormal vectors.

A gauge is the common form of the estimates at a real place and at finitely many finite places read
together: statements about pairs of frames are proved from it alone.

The **close positions** of a gauge are the positions `z` of `F` for which `(z - 1) / M` has size
`1`, where `M` is the level.

## Main definitions

* `TauCeti.PlaceData.commonVectors`: the vectors of `X'` killed by given linear forms and short from
  two points.
* `TauCeti.PlaceData.productDifferences`: the numbers `(⟨ω₁, ω'₁⟩ - ⟨ω₂, ω'₂⟩) / M` for close pairs.
* `TauCeti.PlaceData.IsCommonBound`: a function on `X'` that bounds the products with a set of
  vectors.
* `TauCeti.PlaceData.Gauge`: gauges.
* `TauCeti.PlaceData.Gauge.closePositions`: the close positions.

## Main results

* `TauCeti.PlaceData.IsCommonBound.depth_le`: a common bound for the common vectors bounds the
  depth.
* `TauCeti.PlaceData.Gauge.isBalanced_of_isFloorNear`: at a point near at `j`, the `e_a` with
  `a < j` are balanced with exponent `5`.
* `TauCeti.PlaceData.Gauge.exists_unit_mem_stableProducts`: over heads, the sets of stable products
  contain units with inverses of bounded size.
* `TauCeti.PlaceData.Gauge.measurableSet_closePositions`: the close positions form a measurable set.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean): files
`src/New/Spanning/Frames/Levels.lean` (`New.Floors.PlaceData.commonVectors`,
`New.Floors.PlaceData.productDifferences`, `New.Floors.PlaceData.IsCommonBound`),
`src/New/Spanning/Frames/Correlations.lean` (`New.Floors.Gauge`, `New.Floors.Gauge.positionsOfSize`,
`New.Floors.Gauge.isBalanced_of_isNear`, `New.Floors.Gauge.orbitPoint_mem_vecsOfSize`,
`New.Floors.Gauge.measurableSet_vecsOfSize`, `New.Floors.Gauge.measurableSet_positionsOfSize`) and
`src/New/Spanning/Frames/Depth.lean` (`New.Floors.PlaceData.IsCommonBound.depth_le`,
`New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`).
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} (F : PlaceData P ϱ hT ι m)

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)

include F in
/-- The matrix `T` of a place datum is invertible: its determinant is a unit. -/
theorem isUnit_gram : IsUnit T := by
  obtain ⟨u, hu, -⟩ := F.exists_det_eq
  exact (isUnit_iff_isUnit_det T).2 (hu ▸ u.isUnit)

/-! ### Common vectors and common bounds -/

/-- The **common vectors**: the coordinates `w` of the vectors of `X'` that are killed by the rows
of `v` and are short from `g` and `g z`. -/
def commonVectors {n : Type*} (g z : unitaryGroupOf (splitGram ϱ T))
    (v : Matrix n (FreeIndex ι m) A) : Set (FreeIndex ι m → A) :=
  {w | v *ᵥ w = 0 ∧ IsShortFrom F.closePairs (g : GL (BesselIndex ϱ κ) A)
    (g * z : unitaryGroupOf (splitGram ϱ T)) (F.freeVectors ϱ *ᵥ w)}

@[simp]
theorem mem_commonVectors {n : Type*} {g z : unitaryGroupOf (splitGram ϱ T)}
    {v : Matrix n (FreeIndex ι m) A} {w : FreeIndex ι m → A} :
    w ∈ F.commonVectors g z v ↔ v *ᵥ w = 0 ∧
      IsShortFrom F.closePairs (g : GL (BesselIndex ϱ κ) A)
        (g * z : unitaryGroupOf (splitGram ϱ T)) (F.freeVectors ϱ *ᵥ w) :=
  Iff.rfl

/-- The **product differences**: the numbers `(⟨ω₁, ω'₁⟩ - ⟨ω₂, ω'₂⟩) / M` for close pairs
`(ω₁, ω₂)`, `(ω'₁, ω'₂)`, where `M` is the level. -/
def productDifferences : Set A :=
  {c | ∃ p ∈ F.closePairs, ∃ q ∈ F.closePairs, c = (F.level⁻¹ : Aˣ) *
    (star p.1 ⬝ᵥ splitGram ϱ T *ᵥ q.1 - star p.2 ⬝ᵥ splitGram ϱ T *ᵥ q.2)}

@[simp]
theorem mem_productDifferences {c : A} : c ∈ F.productDifferences ↔
    ∃ p ∈ F.closePairs, ∃ q ∈ F.closePairs, c = (F.level⁻¹ : Aˣ) *
      (star p.1 ⬝ᵥ splitGram ϱ T *ᵥ q.1 - star p.2 ⬝ᵥ splitGram ϱ T *ᵥ q.2) :=
  Iff.rfl

/-- A function `φ` on the coordinates of `X'` is a **common bound** for a set `W` of vectors, for
the size `S` and the loss `Λ`, if it is measurable, `φ(u)` is at least the inverse volume of the
products `⟨u, W⟩` and at least the volume of the numbers `c` with `⟨c u, W⟩` in the product
differences, and the integral of `φ^s` over the vectors of size `j` is at most
`Λ^{99 (ϱ + 1) (j + 1)}`, for `s = volumeExponent ϱ ι m`. -/
structure IsCommonBound (S : GramSize (splitGram ϱ T)) (Λ : ℝ≥0) (W : Set (FreeIndex ι m → A))
    (φ : (FreeIndex ι m → A) → ℝ≥0∞) : Prop where
  /-- The function `φ` is measurable. -/
  measurable : Measurable φ
  /-- `φ(u)` is at least the inverse volume of `⟨u, W⟩`. -/
  inv_volume_le (u : FreeIndex ι m → A) : (volume ((fun w ↦ star u ⬝ᵥ w) '' W))⁻¹ ≤ φ u
  /-- `φ(u)` is at least the volume of the `c` with `⟨c u, W⟩` in the product differences. -/
  volume_le (u : FreeIndex ι m → A) :
    volume {c : A | ∀ w ∈ W, star (c • u) ⬝ᵥ w ∈ F.productDifferences} ≤ φ u
  /-- The integral of `φ^s` over the vectors of size `j` is at most `Λ^{99 (ϱ + 1) (j + 1)}`. -/
  lintegral_le (j : ℕ) : ∫⁻ u in S.vecsOfSize j, φ u ^ volumeExponent ϱ ι m ≤
    (Λ : ℝ≥0∞) ^ (99 * (ϱ + 1) * (j + 1))

variable {F} in
/-- **A common bound for the common vectors bounds the depth.** Let `φ` be a common bound for the
vectors of `X'` killed by `v` and short from `g` and `g x`, and let `σ` move these vectors to
vectors orthogonal to the `e_b`, `b < a`. Then the depth of `e_a` at `σ g` and `σ g x` is at most
the value of `φ` at the coordinates of `σ⁻¹ e_a` along the free vectors. -/
theorem IsCommonBound.depth_le {n : Type*} {S : GramSize (splitGram ϱ T)} {Λ : ℝ≥0}
    {σ g x : unitaryGroupOf (splitGram ϱ T)} {v : Matrix n (FreeIndex ι m) A}
    {φ : (FreeIndex ι m → A) → ℝ≥0∞} (hφ : F.IsCommonBound S Λ (F.commonVectors g x v) φ)
    {a : Fin ϱ} (horth : ∀ w ∈ F.commonVectors g x v, ∀ b < a,
      (⟪σ⟫ *ᵥ F.freeVectors ϱ *ᵥ w) (.inr (.inr b)) = 0) :
    F.depth a (σ * g) x ≤
      φ ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ ⟪σ⁻¹⟫ *ᵥ Pi.single (.inl a) 1) := by
  refine le_trans ?_ (hφ.inv_volume_le _)
  rw [depth_def, Subgroup.coe_mul]
  refine (stableDepth_mul_le_of_isShortFrom (P := F.freeVectors ϱ)
    (W := F.commonVectors g x v) (fun w hw ↦ hw.2) fun w hw b hb ↦ ?_).trans_eq ?_
  · rw [GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec (hb.trans a.is_lt)]
    exact horth w hw ⟨b, hb.trans a.is_lt⟩ hb
  · -- `(J σ P)ᴴ e_a = Pᴴ J σ⁻¹ e_a`, since `σᴴ J = J σ⁻¹`
    have hσ : ⟪σ⟫ᴴ * splitGram ϱ T = splitGram ϱ T * ⟪σ⁻¹⟫ := by
      have h : ⟪σ⟫ᴴ * splitGram ϱ T * ⟪σ⟫ = splitGram ϱ T :=
        mem_unitaryGroupOf_iff.1 σ.property
      calc ⟪σ⟫ᴴ * splitGram ϱ T = ⟪σ⟫ᴴ * splitGram ϱ T * (⟪σ⟫ * ⟪σ⁻¹⟫) := by
            rw [← Units.val_mul, Subgroup.coe_inv, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = splitGram ϱ T * ⟪σ⁻¹⟫ := by rw [← Matrix.mul_assoc, h]
    have hJ : (splitGram ϱ T)ᴴ = splitGram ϱ T := isHermitian_hyperbolicGram hT
    rw [conjTranspose_mul, conjTranspose_mul, hJ, Matrix.mul_assoc, hσ,
      GramSize.splitFrameVec_of_lt a.is_lt]
    simp only [mulVec_mulVec]

/-! ### Gauges -/

/-- A **gauge** for a place datum `F`: a size for the split form with compact sets of numbers of
size `j`, and a number `Λ`, the loss, whose powers bound the moduli of units and the volumes of
these sets, such that the data of `F` have size `1`. The last two fields hold the estimates that
need separate proofs at a real place and at finite places. -/
structure Gauge extends GramSize (splitGram ϱ T) where
  /-- The numbers of size `j` form a compact set. -/
  isCompact_ofSize (j : ℕ) : IsCompact (ofSize j)
  /-- The loss `Λ`. -/
  loss : ℝ≥0
  /-- The loss is at least `2`. -/
  two_le_loss : 2 ≤ loss
  /-- The number `m` of further hyperbolic pairs is at most `9 (ϱ + 1)`. -/
  pairs_le : m ≤ 9 * (ϱ + 1)
  /-- The Plancherel constant of the place is at least `1`. -/
  one_le_plancherelConst : 1 ≤ P.plancherelConst
  /-- The level has size `1`. -/
  level_mem_ofSize : (F.level : A) ∈ ofSize 1
  /-- The hyperbolic basis has size `1`. -/
  basisMatrix_mem_matsOfSize : F.basisMatrix ∈ toGramSize.matsOfSize 1
  /-- The number `τ δ⁻¹` has size `1`. -/
  τ_mul_inv_δ_mem_ofSize : P.τ * (P.δ⁻¹ : Aˣ) ∈ ofSize 1
  /-- The elements of the box have size `1`. -/
  mem_matsOfSize_of_mem_box ⦃x : unitaryGroupOf (splitGram ϱ T)⦄ :
    x ∈ F.box → ⟪x⟫ ∈ toGramSize.matsOfSize 1
  /-- For a close pair `(ω₁, ω₂)`, the vector `ω₁` has size `1`. -/
  fst_mem_vecsOfSize ⦃p : (BesselIndex ϱ κ → A) × (BesselIndex ϱ κ → A)⦄ :
    p ∈ F.closePairs → p.1 ∈ toGramSize.vecsOfSize 1
  /-- For a close pair `(ω₁, ω₂)`, the vector `(ω₁ - ω₂) / M` has size `1`. -/
  inv_level_smul_sub_mem_vecsOfSize ⦃p : (BesselIndex ϱ κ → A) × (BesselIndex ϱ κ → A)⦄ :
    p ∈ F.closePairs → ((F.level⁻¹ : Aˣ) : A) • (p.1 - p.2) ∈ toGramSize.vecsOfSize 1
  /-- If `1 / M` has size `1`, some unit whose inverse has size `i + 2` moves every pair of vectors
  of size `i` into the close pairs. -/
  exists_unit_smul_mem_closePairs (i : ℕ) : ((F.level⁻¹ : Aˣ) : A) ∈ ofSize 1 →
    ∃ c : Aˣ, ((c⁻¹ : Aˣ) : A) ∈ ofSize (i + 2) ∧
      ∀ ω₁ ∈ toGramSize.vecsOfSize i, ∀ ω₂ ∈ toGramSize.vecsOfSize i,
        ((c : A) • ω₁, (c : A) • ω₂) ∈ F.closePairs
  /-- A unit of size `j` has modulus at most `Λ^j`. -/
  distribHaarChar_le (j : ℕ) (u : Aˣ) : (u : A) ∈ ofSize j → distribHaarChar A u ≤ loss ^ j
  /-- The numbers of size `j` have volume at most `Λ^{j + 1}`. -/
  volume_ofSize_le (j : ℕ) : volume (ofSize j) ≤ (loss : ℝ≥0∞) ^ (j + 1)
  /-- There are at least two blocks of orthonormal vectors. -/
  two_mul_hyperbolicBlockRank_le : 2 * hyperbolicBlockRank m ≤ Fintype.card ι
  /-- The volume of `A^p`, `p = 2 m + 2`, disintegrates along the standard form into an s-finite
  kernel whose measures give mass at most `Λ^{p (j + 1)}` to the vectors of size `j`. -/
  exists_blockKernel : ∃ l : Kernel (skewAdjoint A) (Fin (hyperbolicBlockRank m) → A),
    IsSFiniteKernel l ∧ P.IsDisintegration 1 volume l ∧
      ∀ (β : skewAdjoint A) (j : ℕ), l β (toGramSize.vecsOfSize j) ≤
        (loss : ℝ≥0∞) ^ (hyperbolicBlockRank m * (j + 1))
  /-- For `g` in the box, a position `z` and `ϱ` linear forms on `X'`, there is a common bound for
  the vectors of `X'` killed by the forms and short from `g` and `g z`. -/
  exists_isCommonBound : ∀ g ∈ F.box, ∀ z ∈ F.positions,
    ∀ v : Matrix (Fin ϱ) (FreeIndex ι m) A,
      ∃ φ, F.IsCommonBound toGramSize loss (F.commonVectors g z v) φ

namespace Gauge

variable {F} (Γ : F.Gauge) {i j : ℕ}

/-- The loss is at least `1`. -/
theorem one_le_loss : 1 ≤ Γ.loss := one_le_two.trans Γ.two_le_loss

/-- The vectors of size `j` form a compact set. -/
theorem isCompact_vecsOfSize {n : Type*} (j : ℕ) :
    IsCompact (Γ.vecsOfSize j : Set (n → A)) := by
  have h : (Γ.vecsOfSize j : Set (n → A)) = Set.univ.pi fun _ ↦ Γ.ofSize j := by
    ext v
    simp [GramSize.mem_vecsOfSize]
  exact h ▸ isCompact_univ_pi fun _ ↦ Γ.isCompact_ofSize j

/-- The matrices of size `j` form a compact set. -/
theorem isCompact_matsOfSize {n n' : Type*} (j : ℕ) :
    IsCompact (Γ.matsOfSize j : Set (Matrix n n' A)) := by
  have h : (Γ.matsOfSize j : Set (Matrix n n' A)) =
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Γ.ofSize j := by
    ext M
    exact ⟨fun h a _ b _ ↦ Γ.mem_matsOfSize.1 h a b,
      fun h ↦ Γ.mem_matsOfSize.2 fun a b ↦ h a trivial b trivial⟩
  exact h ▸ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ Γ.isCompact_ofSize j

/-- **Near points are balanced.** If `g` is near the box at `j`, then for `a < j` the vector `e_a`
has a lift modulo the earlier ones and a dual vector, both of size `5` read at `g`. -/
theorem isBalanced_of_isFloorNear {g : unitaryGroupOf (splitGram ϱ T)}
    (h : IsFloorNear F.box j g) {a : Fin ϱ} (ha : (a : ℕ) < j) :
    Γ.IsBalanced (GramSize.splitFrameVec A ϱ κ) a (g : GL (BesselIndex ϱ κ) A) 5 :=
  Γ.toGramSize.isBalanced_of_isFloorNear F.isUnit_gram
    (fun _ hy ↦ Γ.mem_matsOfSize_of_mem_box hy) h ha

/-- **Frame vectors at near points.** If `g` has size `i`, `σ` fixes the basis vectors of floor
below `b`, and `σ g` is near the box at `b + 1`, then `σ⁻¹ f_b` has size `i + 6`. -/
theorem frameOrbitPoint_mem_vecsOfSize {g σ : unitaryGroupOf (splitGram ϱ T)} {b : Fin (ϱ + 1)}
    (hσ : σ ∈ floorFixingSubgroup ϱ T b) (hg : ⟪g⟫ ∈ Γ.matsOfSize i)
    (h : IsFloorNear F.box (b + 1) (σ * g)) : frameOrbitPoint b σ ∈ Γ.vecsOfSize (i + 6) := by
  have h' := Γ.toGramSize.inv_mulVec_single_besselFrame_mem_vecsOfSize F.isUnit_gram
    (fun _ hy ↦ Γ.mem_matsOfSize_of_mem_box hy) hσ hg h
  rwa [frameOrbitPoint_def]

/-- **Heads keep the first frame vectors shallow.** Let `1 / M` have size `1`, let `p`, `q` be heads
of length `j`, and let `x`, `x y`, `w_p⁻¹ x` and `w_q⁻¹ x y` be near the box at `j`. Then for
`a < j` some unit whose inverse has size `10 (ϱ + 1)` is a stable product of `e_a` at `x` and
`x y`. -/
theorem exists_unit_mem_stableProducts (hM : ((F.level⁻¹ : Aˣ) : A) ∈ Γ.ofSize 1) {p q : ℕ → Aˣ}
    (hp : Γ.IsHead j p) (hq : Γ.IsHead j q) {x y : unitaryGroupOf (splitGram ϱ T)}
    (hx : IsFloorNear F.box j x) (hxy : IsFloorNear F.box j (x * y))
    (hxp : IsFloorNear F.box j ((splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * x))
    (hxyq : IsFloorNear F.box j ((splitWeylElement j (fun a : Fin ϱ ↦ q a) T)⁻¹ * (x * y)))
    {a : Fin ϱ} (ha : (a : ℕ) < j) :
    ∃ c : Aˣ, (c : A) ∈ stableProducts (splitGram ϱ T) (GramSize.splitFrameVec A ϱ κ) F.closePairs a
        (x : GL (BesselIndex ϱ κ) A) y ∧ ((c⁻¹ : Aˣ) : A) ∈ Γ.ofSize (10 * (ϱ + 1)) :=
  GramSize.IsHead.exists_unit_mem_stableProducts_of_isFloorNear F.isUnit_gram
    (fun _ hy ↦ Γ.mem_matsOfSize_of_mem_box hy) hp hq hx hxy hxp hxyq ha
    fun i ↦ Γ.exists_unit_smul_mem_closePairs i hM

/-! ### The close positions -/

/-- The **close positions** of a gauge: the positions `z` for which `(z - 1) / M` has size `1`,
where `M` is the level. -/
def closePositions : Set (unitaryGroupOf (splitGram ϱ T)) :=
  {z ∈ F.positions | ((F.level⁻¹ : Aˣ) : A) • (⟪z⟫ - 1) ∈ Γ.matsOfSize 1}

@[simp]
theorem mem_closePositions {z : unitaryGroupOf (splitGram ϱ T)} : z ∈ Γ.closePositions ↔
    z ∈ F.positions ∧ ((F.level⁻¹ : Aˣ) : A) • (⟪z⟫ - 1) ∈ Γ.matsOfSize 1 :=
  Iff.rfl

/-- The point `1` is a close position as soon as it is a position. -/
theorem one_mem_closePositions (h : 1 ∈ F.positions) : 1 ∈ Γ.closePositions := by
  simp [h]

/-- The close positions form a measurable set. -/
theorem measurableSet_closePositions [T2Space A]
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ T))] :
    MeasurableSet Γ.closePositions := by
  have h_val : Continuous fun z : unitaryGroupOf (splitGram ϱ T) ↦ ⟪z⟫ :=
    Units.continuous_val.comp continuous_subtypeVal
  have hc := (h_val.sub (continuous_const (y := 1))).const_smul ((F.level⁻¹ : Aˣ) : A)
  exact F.measurableSet_positions.inter
    ((Γ.isCompact_matsOfSize 1).isClosed.preimage hc).measurableSet

end Gauge

end TauCeti.PlaceData
