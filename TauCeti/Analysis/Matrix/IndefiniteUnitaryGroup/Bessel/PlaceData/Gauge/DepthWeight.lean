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
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# The integral of the depth weight for a gauge

Let `F` be a place datum with a gauge `Γ` of loss `Λ`. For `g` near the box at `j`, the integral of
the depth weight of length `j` at the points `g` and `ν y`, over the `ν ∈ 𝒩_{<j}` for which
`g⁻¹ ν y` is a close position, is at most the product over `a < j` of the moduli of the level on
floor `a`, times a power of `Λ`. One floor is integrated at a time: if `n y` is close to `y` for `n`
in the Heisenberg group of floor `a`, then `n` is small modulo the level, and a long coordinate of
`n` makes `e_a` deep.

## Main definitions

* `TauCeti.PlaceData.Gauge.closeBelow`: the points with a translate by `𝒩_{<l}` close to `g`.

## Main results

* `TauCeti.PlaceData.Gauge.inv_level_smul_sub_one_mem_matsOfSize`: the quotient of two points close
  to a point of the box is `1` modulo the level, up to size `14`.
* `TauCeti.PlaceData.Gauge.lintegral_floorHeisenbergMeasure_inv_depth_le`: the integral of the
  inverse depth over one Heisenberg group.
* `TauCeti.PlaceData.Gauge.lintegral_depthWeight_le`: the integral of the depth weight.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/Depth.lean` (`New.Floors.Gauge.closeBelow`,
`New.Floors.Gauge.hasMatrixSize_mul_inv_sub_one`, `New.Floors.Gauge.exists_lift_of_mem_closeBelow`,
`New.Floors.Gauge.form_sub_form_heisenbergElem_inv_mulVec`,
`New.Floors.Gauge.inv_depth_heisenbergElem_mul_le`,
`New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le`,
`New.Floors.Gauge.lintegral_eq_zero_or_mem_closeBelow`,
`New.Floors.Gauge.lintegral_depthWeight_succ_le`,
`New.Floors.Gauge.lintegral_depthWeight_le`).
-/

public section

open MeasureTheory Matrix Measure
open scoped ENNReal NNReal MeasureTheory

namespace TauCeti

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} {F : PlaceData P ϱ hT ι m} (Γ : F.Gauge) {j l : ℕ}
  {g x y z n : unitaryGroupOf (splitGram ϱ T)}

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)

namespace Gauge

/-- The points `z` for which some translate `ν z`, `ν ∈ 𝒩_{<l}`, is `g` times a close position. -/
def closeBelow (l : ℕ) (g : unitaryGroupOf (splitGram ϱ T)) :
    Set (unitaryGroupOf (splitGram ϱ T)) :=
  {z | ∃ ν ∈ unipotentBelow ϱ T l, g⁻¹ * (ν * z) ∈ Γ.closePositions}

@[simp]
theorem mem_closeBelow : z ∈ Γ.closeBelow l g ↔
    ∃ ν ∈ unipotentBelow ϱ T l, g⁻¹ * (ν * z) ∈ Γ.closePositions := Iff.rfl

/-- **Two close positions.** For `g` in the box and close positions `x` and `y`, the quotient
`(g x) (g y)⁻¹` differs from `1` by the level times a matrix of size `14`. -/
theorem inv_level_smul_sub_one_mem_matsOfSize (hg : g ∈ F.box) (hx : x ∈ Γ.closePositions)
    (hy : y ∈ Γ.closePositions) :
    ((F.level⁻¹ : Aˣ) : A) • (⟪g * x * (g * y)⁻¹⟫ - 1) ∈ Γ.matsOfSize 14 := by
  have hx' := (Γ.mem_closePositions.1 hx).2
  have hy' := (Γ.mem_closePositions.1 hy).2
  have hg' := Γ.mem_matsOfSize_of_mem_box hg
  have hy_size : ⟪y⟫ ∈ Γ.matsOfSize 3 := by
    have h₁ := Γ.smul_mem_matsOfSize Γ.level_mem_ofSize hy'
    rw [smul_smul, Units.mul_inv, one_smul] at h₁
    simpa using Γ.add_mem_matsOfSize h₁ (Γ.one_mem_matsOfSize 2)
  have h_inv : ⟪(g * y)⁻¹⟫ ∈ Γ.matsOfSize 9 := by
    refine Γ.inv_mem_matsOfSize_of_mem_unitaryGroupOf (isUnit_splitGram ϱ F.isUnit_gram)
      (g * y).property (i := 5) ?_
    simpa using Γ.mul_mem_matsOfSize hg' hy_size
  have h := Γ.mul_mem_matsOfSize (Γ.mul_mem_matsOfSize hg' (Γ.sub_mem_matsOfSize hx' hy')) h_inv
  have h_one : ⟪g⟫ * ⟪y⟫ * ⟪(g * y)⁻¹⟫ = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    simp
  convert h using 1
  rw [← smul_sub, sub_sub_sub_cancel_right, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, h_one]
  simp only [Subgroup.coe_mul, Units.val_mul]

variable (a : Fin ϱ)

/-- The coordinates over a Heisenberg group: let `g` lie in the box and `g⁻¹ y` be a close position.
If a translate of `n y` by `𝒩_{<a}` is close to `g`, for `n` in the Heisenberg group of floor `a`,
then modulo the `e_b` with `b < a` the vector `n⁻¹ e*_a - e*_a` is the level times a vector of size
`14`. -/
theorem exists_sub_mem_span_of_mem_closeBelow (hg : g ∈ F.box)
    (hy : g⁻¹ * y ∈ Γ.closePositions) (hn : n ∈ floorUnipotent ϱ T a)
    (h : n * y ∈ Γ.closeBelow a g) :
    ∃ w : BesselIndex ϱ κ → A, floorSectionPoint a 1 n - Pi.single (.inr (.inr a)) 1 - w ∈
        Submodule.span A (GramSize.splitFrameVec A ϱ κ '' Set.Iio (a : ℕ)) ∧
      ((F.level⁻¹ : Aˣ) : A) • w ∈ Γ.vecsOfSize 14 := by
  obtain ⟨ν, hν, h_pos⟩ := h
  have hn' := (mem_floorUnipotent.1 hn).1
  set μ := n⁻¹ * ν⁻¹ * n with hμ_def
  have hμ : μ ∈ unipotentBelow ϱ T a := by
    have h := conj_mem_unipotentBelow_of_mem_floorFixingSubgroup (inv_mem hn') (inv_mem hν)
    rwa [inv_inv] at h
  have h_quot : g * (g⁻¹ * y) * (g * (g⁻¹ * (ν * (n * y))))⁻¹ = μ * n⁻¹ := by
    rw [hμ_def]
    group
  have h_size := Γ.inv_level_smul_sub_one_mem_matsOfSize hg hy h_pos
  rw [h_quot] at h_size
  have h_point : floorSectionPoint a 1 n = ⟪n⁻¹⟫ *ᵥ Pi.single (.inr (.inr a)) 1 := by
    rw [floorSectionPoint_def, one_smul]
  refine ⟨(⟪μ * n⁻¹⟫ - 1) *ᵥ Pi.single (.inr (.inr a)) 1, ?_, ?_⟩
  · have h_span := GramSize.mulVec_sub_mem_span_splitFrameVec_of_mem_unipotentBelow hμ
      (ω := floorSectionPoint a 1 n) fun b hb ↦
        floorSectionPoint_apply_of_splitFloor_lt 1 hn' (by simpa using hb)
    convert Submodule.neg_mem _ h_span using 1
    rw [sub_mulVec, one_mulVec, Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← h_point]
    abel
  · rw [← smul_mulVec, mulVec_single_one]
    exact Γ.mem_vecsOfSize.2 fun i ↦ Γ.mem_matsOfSize.1 h_size i _

/-- Let `ζ` be orthogonal to the `e_b`, `b < a`, let `ζ'` be congruent to `ζ` modulo them, and let
`o` have no coordinates at the `e*_b`. For `n = ν_a(ω, β)` the products `⟨ζ, o⟩` and `⟨n⁻¹ ζ', o⟩`
differ by the coordinate of `ζ` at `e*_a` times `⟨ω, o⟩`. -/
private theorem star_dotProduct_sub_eq {ζ ζ' o : BesselIndex ϱ κ → A}
    (h_span : ζ - ζ' ∈ Submodule.span A (GramSize.splitFrameVec A ϱ κ '' Set.Iio (a : ℕ)))
    (ho : ∀ b : Fin ϱ, o (.inr (.inr b)) = 0)
    (t : ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    star ζ ⬝ᵥ splitGram ϱ T *ᵥ o -
        star (⟪(P.floorHeisenbergParam hT a t)⁻¹⟫ *ᵥ ζ') ⬝ᵥ splitGram ϱ T *ᵥ o =
      star (ζ (.inr (.inr a))) * (star (Function.extend Subtype.val t.1 0 : BesselIndex ϱ κ → A) ⬝ᵥ
        splitGram ϱ T *ᵥ o) := by
  set n := P.floorHeisenbergParam hT a t with hn
  set ω : BesselIndex ϱ κ → A := Function.extend Subtype.val t.1 0
  have h_move : ⟪n⟫ *ᵥ o = o - (star ω ⬝ᵥ splitGram ϱ T *ᵥ o) • Pi.single (.inl a) 1 := by
    rw [hn, P.floorHeisenbergParam_def, floorHeisenbergElement_mulVec, ho a]
    simp [ω, sub_eq_add_neg]
  have h_unitary : star (⟪n⁻¹⟫ *ᵥ ζ') ⬝ᵥ splitGram ϱ T *ᵥ o =
      star ζ' ⬝ᵥ splitGram ϱ T *ᵥ ⟪n⟫ *ᵥ o := by
    rw [← mem_unitaryGroupOf_iff_forall_dotProduct.1 n.property]
    simp [mulVec_mulVec]
  -- a vector orthogonal to the `e_b`, `b < a`, has the same product with `ζ` and `ζ'`
  have h_lift (v : BesselIndex ϱ κ → A) (hv : ∀ b : Fin ϱ, (b : ℕ) < a → v (.inr (.inr b)) = 0) :
      star ζ' ⬝ᵥ splitGram ϱ T *ᵥ v = star ζ ⬝ᵥ splitGram ϱ T *ᵥ v := by
    have h_zero : ∀ d ∈ Submodule.span A (GramSize.splitFrameVec A ϱ κ '' Set.Iio (a : ℕ)),
        star d ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
      intro d hd
      induction hd using Submodule.span_induction with
      | mem d hd =>
        obtain ⟨b, hb, rfl⟩ := hd
        have hbϱ := lt_trans hb a.is_lt
        rw [GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec hbϱ]
        exact hv ⟨b, hbϱ⟩ hb
      | zero => simp
      | add d d' _ _ hd hd' => simp [add_dotProduct, hd, hd']
      | smul c d _ hd => simp [smul_dotProduct, hd]
    have := h_zero _ h_span
    rw [star_sub, sub_dotProduct, sub_eq_zero] at this
    exact this.symm
  have h_frame : star ζ ⬝ᵥ splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = star (ζ (.inr (.inr a))) := by
    rw [← (isHermitian_hyperbolicGram hT).star_dotProduct_mulVec_comm]
    have := GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec (T := T) a.is_lt ζ
    rw [GramSize.splitFrameVec_of_lt a.is_lt] at this
    rw [this]
  rw [h_unitary, h_move, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
    h_lift o fun b _ ↦ ho b, h_lift _ fun b _ ↦ by simp, h_frame, smul_eq_mul]
  ring

/-- **The inverse depth over a Heisenberg group.** Let `φ` be a common bound for the common vectors
of `g` and `y`. The inverse depth of `e_a` at `g` and `ν_a(ω, β) y` is at most the value of `φ` at
the products of the free vectors with `ω`, divided by the level. -/
private theorem inv_depth_le {φ : (FreeIndex ι m → A) → ℝ≥0∞}
    (hφ : F.IsCommonBound Γ.toGramSize Γ.loss
      (F.commonVectors g (g⁻¹ * y) (0 : Matrix (Fin ϱ) (FreeIndex ι m) A)) φ)
    (t : ({i : BesselIndex ϱ κ // (a : ℕ) + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    (F.depth a g (g⁻¹ * (P.floorHeisenbergParam hT a t * y)))⁻¹ ≤
      φ ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ ((F.level⁻¹ : Aˣ) : A) •
        (Function.extend Subtype.val t.1 0 : BesselIndex ϱ κ → A)) := by
  refine le_trans ?_ (hφ.volume_le _)
  rw [depth_def, stableDepth_def, inv_inv]
  refine measure_mono fun c hc u hu ↦ ?_
  obtain ⟨ζ, h_stable, rfl⟩ := mem_stableProducts_iff.1 hc
  obtain ⟨-, ζ', h_span, h_close⟩ := isStableBelow_iff.1 h_stable
  refine F.mem_productDifferences.2
    ⟨_, h_close, _, isShortFrom_iff.1 (F.mem_commonVectors.1 hu).2, ?_⟩
  set n := P.floorHeisenbergParam hT a t
  set ω : BesselIndex ϱ κ → A := Function.extend Subtype.val t.1 0
  set o := F.freeVectors ϱ *ᵥ u
  have h₁ : star (⟪g⁻¹⟫ *ᵥ ζ) ⬝ᵥ splitGram ϱ T *ᵥ ⟪g⁻¹⟫ *ᵥ o = star ζ ⬝ᵥ splitGram ϱ T *ᵥ o :=
    mem_unitaryGroupOf_iff_forall_dotProduct.1 g⁻¹.property _ _
  have h₂ : star (⟪(g * (g⁻¹ * (n * y)))⁻¹⟫ *ᵥ ζ') ⬝ᵥ splitGram ϱ T *ᵥ
      ⟪(g * (g⁻¹ * y))⁻¹⟫ *ᵥ o = star (⟪n⁻¹⟫ *ᵥ ζ') ⬝ᵥ splitGram ϱ T *ᵥ o := by
    rw [mul_inv_cancel_left, mul_inv_cancel_left, _root_.mul_inv_rev, Subgroup.coe_mul,
      Units.val_mul, ← mulVec_mulVec]
    exact mem_unitaryGroupOf_iff_forall_dotProduct.1 y⁻¹.property _ _
  have h₃ := star_dotProduct_sub_eq (P := P) (hT := hT) a h_span (o := o)
    (fun b ↦ F.freeVectors_mulVec_inr_inr ϱ u b) t
  have h_level : star ((F.level⁻¹ : Aˣ) : A) = ((F.level⁻¹ : Aˣ) : A) := by
    have h : star F.level = F.level := Units.ext F.star_level
    rw [← Units.coe_star, star_inv, h]
  have h_prod : star (ζ (.inr (.inr a)) • (F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ
      ((F.level⁻¹ : Aˣ) : A) • ω) ⬝ᵥ u = ((F.level⁻¹ : Aˣ) : A) *
        (star (ζ (.inr (.inr a))) * (star ω ⬝ᵥ splitGram ϱ T *ᵥ o)) := by
    have h_adj : star ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ ω) ⬝ᵥ u =
        star ω ⬝ᵥ splitGram ϱ T *ᵥ o := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, star_mulVec,
        (isHermitian_hyperbolicGram hT).eq, ← dotProduct_mulVec]
    rw [mulVec_smul, mulVec_smul, smul_smul, star_smul, smul_dotProduct, h_adj, star_mul',
      h_level, smul_eq_mul]
    ring
  have h_dual : star (GramSize.splitFrameVec A ϱ κ a) ⬝ᵥ splitGram ϱ T *ᵥ ζ =
      ζ (.inr (.inr a)) := GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec a.is_lt ζ
  rw [h_dual, h_prod, ← h₃, ← h₁, ← h₂]
  -- both sides are now the same expression up to unfolding `n`, `ω` and `o`
  rfl

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- **Long coordinates force depth.** Let `g` lie in the box and `g⁻¹ y` be a close position. The
integral over the Heisenberg group of floor `a` of `depth_a^{-s}` at `g` and `n y`, over the `n` for
which a translate of `n y` by `𝒩_{<a}` is close to `g`, is at most the modulus of the level on floor
`a` times `Λ^{4600 (ϱ + 1)}`, for `s = volumeExponent ϱ ι m`. -/
theorem lintegral_floorHeisenbergMeasure_inv_depth_le (hg : g ∈ F.box)
    (hy : g⁻¹ * y ∈ Γ.closePositions) :
    ∫⁻ n, (Γ.closeBelow a g).indicator
        (fun z ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ volumeExponent ϱ ι m) (n * y)
        ∂P.floorHeisenbergMeasure hT a ≤
      floorModulus ϱ κ a F.level * (Γ.loss : ℝ≥0∞) ^ (4600 * (ϱ + 1)) := by
  obtain ⟨φ, hφ⟩ := Γ.exists_isCommonBound g hg _ (Γ.mem_closePositions.1 hy).1 0
  have h_meas := hφ.measurable
  have h_mul : Measurable fun v : BesselIndex ϱ κ → A ↦ (F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ v :=
    (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)).measurable
  refine (Γ.lintegral_floorHeisenbergMeasure_le (j := 14) a
    (Ψ := fun v ↦ φ ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ v) ^ volumeExponent ϱ ι m)
    ((h_meas.comp h_mul).pow_const _) F.level fun t h_ne ↦ ?_).trans ?_
  · have h_close := Set.mem_of_indicator_ne_zero h_ne
    refine ⟨Γ.exists_sub_mem_span_of_mem_closeBelow a hg hy
      (P.floorHeisenbergParam_mem_floorUnipotent hT a t) h_close, ?_⟩
    rw [Set.indicator_of_mem h_close]
    gcongr
    exact Γ.inv_depth_le a hφ t
  · grw [(Γ.isSolvedOnFloor_floorVolume (Nat.succ_le_of_lt a.is_lt)).setLIntegral_le
      (φ := fun w ↦ φ w ^ volumeExponent ϱ ι m) (h_meas.pow_const _), hφ.lintegral_le (14 + 4),
      mul_assoc, ← pow_add, ← pow_add]
    gcongr
    · exact_mod_cast Γ.one_le_loss
    · omega

/-- Either the integral over the translates of `z` by `𝒩_{<j}` that are close to `g` vanishes, or
`z` has such a translate. -/
private theorem lintegral_eq_zero_or_mem_closeBelow (f : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞)
    (j : ℕ) (g z : unitaryGroupOf (splitGram ϱ T)) :
    ∫⁻ ν, Γ.closePositions.indicator f (g⁻¹ * (ν * z))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j = 0 ∨ z ∈ Γ.closeBelow j g := by
  refine or_iff_not_imp_right.2 fun hz ↦ ?_
  rw [← lintegral_zero (μ := ascConv (P.floorHeisenbergMeasureAt ϱ hT) j)]
  exact lintegral_congr_ae
    ((P.ae_ascConv_floorHeisenbergMeasureAt_mem_unipotentBelow ϱ hT j).mono fun ν hν ↦
      Set.indicator_of_notMem (fun h ↦ hz ⟨ν, hν, h⟩) f)

/-- **One floor of the depth weight.** If the integral of the weight of length `a` is at most `C`
for every `y`, then that of the weight of length `a + 1` is at most `C` times the modulus of the
level on floor `a` and a power of the loss. -/
private theorem lintegral_depthWeight_succ_le (hg : g ∈ F.box) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ y, ∫⁻ ν, Γ.closePositions.indicator (F.depthWeight a g) (g⁻¹ * (ν * y))
      ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) a ≤ C) (y : unitaryGroupOf (splitGram ϱ T)) :
    ∫⁻ ν, Γ.closePositions.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * y))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) (a + 1) ≤
      C * (floorModulus ϱ κ a F.level * (Γ.loss : ℝ≥0∞) ^ (4600 * (ϱ + 1))) := by
  have := P.sigmaFinite_volume
  have h_pos := Γ.measurableSet_closePositions
  have h_ind (j : ℕ) : Measurable (Γ.closePositions.indicator (F.depthWeight j g)) :=
    Measurable.indicator (by fun_prop) h_pos
  obtain h_zero | ⟨τ, hτ, hy⟩ :=
    Γ.lintegral_eq_zero_or_mem_closeBelow (F.depthWeight (a + 1) g) (a + 1) g y
  · exact h_zero.trans_le zero_le
  -- on a coset `𝒩_{<a} z` the depth of `e_a` is constant, so it leaves the integral
  have h_coset (z : unitaryGroupOf (splitGram ϱ T)) :
      ∫⁻ ν, Γ.closePositions.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * z))
          ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) a ≤
        C * (Γ.closeBelow a g).indicator
          (fun z ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ volumeExponent ϱ ι m) z := by
    obtain hz | hz := Γ.lintegral_eq_zero_or_mem_closeBelow (F.depthWeight (a + 1) g) a g z
    · exact hz.trans_le zero_le
    grw [Set.indicator_of_mem hz, ← h z]
    rw [← lintegral_mul_const (f := fun ν ↦
      Γ.closePositions.indicator (F.depthWeight a g) (g⁻¹ * (ν * z))) _
      ((h_ind a).comp (by fun_prop))]
    refine lintegral_mono_ae
      ((P.ae_ascConv_floorHeisenbergMeasureAt_mem_unipotentBelow ϱ hT a).mono fun ν hν ↦ ?_)
    refine Set.indicator_apply_le' (fun h_mem ↦ ?_) fun _ ↦ zero_le
    rw [Set.indicator_of_mem h_mem, depthWeight_succ, F.depth_inv_mul_unipotentBelow_mul a hν]
  calc ∫⁻ ν, Γ.closePositions.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * y))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) (a + 1)
    _ = ∫⁻ ν, Γ.closePositions.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * τ * y))
          ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) (a + 1) := by
      conv_lhs => rw [← P.ascConv_floorHeisenbergMeasureAt_mconv_dirac hT _ hτ]
      exact lintegral_mconv_dirac
        (f := fun ν ↦ Γ.closePositions.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * y)))
        ((h_ind _).comp (by fun_prop)) τ
    _ = ∫⁻ n, ∫⁻ ν, Γ.closePositions.indicator (F.depthWeight (a + 1) g)
          (g⁻¹ * (ν * (n * (τ * y)))) ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) a
          ∂P.floorHeisenbergMeasure hT a := by
      rw [ascConv_succ, P.floorHeisenbergMeasureAt_of_lt ϱ hT a.is_lt, lintegral_mconv_symm
        (f := fun ν ↦ Γ.closePositions.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * τ * y)))
        ((h_ind _).comp (by fun_prop)).aemeasurable]
      simp only [mul_assoc]
    _ ≤ ∫⁻ n, C * (Γ.closeBelow a g).indicator
          (fun z ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ volumeExponent ϱ ι m) (n * (τ * y))
          ∂P.floorHeisenbergMeasure hT a := lintegral_mono fun n ↦ h_coset _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ hC]
      gcongr
      exact Γ.lintegral_floorHeisenbergMeasure_inv_depth_le a hg hy

/-- The integral of the depth weight for `g` in the box, by induction on the floors. -/
private theorem lintegral_depthWeight_le_of_mem_box (hg : g ∈ F.box) (hj : j ≤ ϱ)
    (y : unitaryGroupOf (splitGram ϱ T)) :
    ∫⁻ ν, Γ.closePositions.indicator (F.depthWeight j g) (g⁻¹ * (ν * y))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j ≤
      ∏ l ∈ Finset.range j,
        ((floorModulus ϱ κ l F.level : ℝ≥0∞) * (Γ.loss : ℝ≥0∞) ^ (4600 * (ϱ + 1))) := by
  induction j generalizing y with
  | zero =>
    have h_meas : Measurable fun ν ↦
        Γ.closePositions.indicator (F.depthWeight 0 g) (g⁻¹ * (ν * y)) :=
      (Measurable.indicator (by fun_prop) Γ.measurableSet_closePositions).comp (by fun_prop)
    rw [ascConv_zero, lintegral_dirac' _ h_meas]
    exact Set.indicator_apply_le' (fun _ ↦ by simp) fun _ ↦ zero_le
  | succ a ih =>
    obtain ⟨a, rfl⟩ : ∃ a' : Fin ϱ, (a' : ℕ) = a := ⟨⟨a, hj⟩, rfl⟩
    rw [Finset.prod_range_succ]
    exact Γ.lintegral_depthWeight_succ_le a hg
      (ENNReal.prod_ne_top fun l _ ↦ ENNReal.mul_ne_top (by simp) (by simp)) (ih a.is_lt.le) y

/-- **The integral of the depth weight.** Let `j ≤ ϱ`, let `g` be near the box at `j` and let `y` be
any point. The integral of the depth weight of length `j` at `g` and `ν y`, over the `ν ∈ 𝒩_{<j}`
for which `g⁻¹ ν y` is a close position, is at most the product over the floors `l < j` of the
modulus of the level times `Λ^{4600 (ϱ + 1)}`. -/
theorem lintegral_depthWeight_le (hj : j ≤ ϱ) (hg : IsFloorNear F.box j g)
    (y : unitaryGroupOf (splitGram ϱ T)) :
    ∫⁻ ν, Γ.closePositions.indicator (F.depthWeight j g) (g⁻¹ * (ν * y))
        ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j ≤
      ∏ l ∈ Finset.range j,
        ((floorModulus ϱ κ l F.level : ℝ≥0∞) * (Γ.loss : ℝ≥0∞) ^ (4600 * (ϱ + 1))) := by
  have := P.sigmaFinite_volume
  obtain ⟨ξ, hξ, h_box⟩ := isFloorNear_iff.1 hg
  obtain ⟨γ, hγ, n, hn, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hξ
  set f := Γ.closePositions.indicator (F.depthWeight j g)
  have hf : Measurable f :=
    Measurable.indicator (by fun_prop) Γ.measurableSet_closePositions
  have h_weight : F.depthWeight j (γ * n * g) = F.depthWeight j g :=
    funext fun z ↦ F.depthWeight_mul_left hξ g z
  calc ∫⁻ ν, f (g⁻¹ * (ν * y)) ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j
    _ = ∫⁻ ν, f (g⁻¹ * (n⁻¹ * ν * y)) ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j := by
      conv_lhs => rw [← P.dirac_mconv_ascConv_floorHeisenbergMeasureAt hT j (inv_mem hn)]
      exact lintegral_dirac_mconv (f := fun ν ↦ f (g⁻¹ * (ν * y))) n⁻¹
        (hf.comp (by fun_prop)).aemeasurable
    _ = ∫⁻ ν, f (g⁻¹ * n⁻¹ * γ⁻¹ * (γ * ν * y)) ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j := by
      refine lintegral_congr fun ν ↦ congrArg f ?_
      group
    _ = ∫⁻ ν, f (g⁻¹ * n⁻¹ * γ⁻¹ * (ν * γ * y)) ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j := by
      -- conjugation by `γ` preserves the measure
      have hf' : Measurable fun ν ↦ f (g⁻¹ * n⁻¹ * γ⁻¹ * (ν * y)) := hf.comp (by fun_prop)
      rw [← lintegral_dirac_mconv γ hf'.aemeasurable, ← lintegral_mconv_dirac hf' γ,
        P.dirac_mconv_ascConv_floorHeisenbergMeasureAt_comm hT F.isUnit_gram j hγ]
    _ = ∫⁻ ν, Γ.closePositions.indicator (F.depthWeight j (γ * n * g))
          ((γ * n * g)⁻¹ * (ν * (γ * y))) ∂ascConv (P.floorHeisenbergMeasureAt ϱ hT) j := by
      rw [h_weight]
      simp only [_root_.mul_inv_rev, mul_assoc, f]
    _ ≤ _ := Γ.lintegral_depthWeight_le_of_mem_box h_box hj _

end Gauge

end PlaceData

end TauCeti
