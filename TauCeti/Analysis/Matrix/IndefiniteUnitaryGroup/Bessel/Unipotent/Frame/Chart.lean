/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Frame.Coordinates
public import TauCeti.MeasureTheory.Group.OrbitCutoff.TransporterBound
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Unfolding along the Bessel unipotent group with a bounded frame block

Let `U = TauCeti.besselU ϱ (middleGram N)`, for `N` real and nonzero, and let `U⁰` be its subgroup
fixing the frame `e_0, …, e_{ϱ-1}, z`. Every strictly upper triangular array `x` of size `ϱ + 1` is
the list of frame entries of the element `t(x) = TauCeti.besselUFrameLift hN x` of `U`, and
`(x, u) ↦ u t(x)` carries the product of Lebesgue measure and the Haar measure of `U⁰` to the Haar
measure of `U`.

So let `w ≥ 0` be left `U`-invariant, and let the elements of `U` joining two points where `φ ≥ 0`
is nonzero have bounded frame entries. Then the integral of `φ w` over the unitary group `G` is at
most a bound for the integrals of `φ` over the `U⁰`-orbits, times `(2R)^(2(ϱ+1)²)`, a bound for the
volume of the box of admissible frame entries, times the integral of `w` over `U \ G`. Here `R`
bounds the norms of these entries.

## Main definitions

* `TauCeti.besselUFrameLift`: the element of `U` with prescribed frame entries and all other free
  entries zero.

## Main results

* `TauCeti.mul_besselUFrameLift_apply_besselFrame`: the frame entries of `u t(x)`, for `u ∈ U⁰`,
  are `x`.
* `TauCeti.measurePreserving_besselFreeEntries_mul_right`: for `g ∈ U`, the free entries of `u g`,
  for `u ∈ U⁰`, are distributed by Lebesgue measure.
* `TauCeti.measurePreserving_mul_besselUFrameLift`: `(x, u) ↦ u t(x)` carries the product measure
  to `TauCeti.besselUVolume`.
* `TauCeti.lintegral_mul_le_cosetMeasure_besselU_of_norm_frame_le`: the integral of `φ w` over the
  unitary group is at most `K (2R)^(2(ϱ+1)²)` times the integral of `w` over `U \ G`, if `w` is left
  `U`-invariant, the integrals of `φ` over the `U⁰`-orbits are at most `K`, and the elements of `U`
  joining two points where `φ ≠ 0` have frame entries of norm at most `R`.

## References

* The statements follow the community repository
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC) at revision `bc0e48a9c6`:
  file `src/New/Spanning/Bessel/SobolevBound.lean`, declarations
  `New.volume_upperEntries_closedBall_le` (with `New.volume_closedBall_pi_complex` of
  `src/Lib/DiscreteSeries/Haar/TotalMass.lean`), `New.lintegral_besselU_le_of_frameMatrix_le` and
  `New.lintegral_mul_le_of_frameMatrix_le`, and file `src/Lib/DiscreteSeries/Bessel/Basic.lean`,
  declarations `New.RealPlace.liftUnitriangular` and `New.Shape.besselHaar`. There `N = 1`, the
  lift is an explicit isometry fixing the `x_i`, and the Haar measure of `U` is by definition the
  image of the product measure; here the lift is read off from the free entries, and the image of
  the product measure is computed.
-/

public section

open Matrix MeasureTheory

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Right translations of the frame fixer -/

/-- The positions of the complex free entries of `U⁰` among those of `U`. -/
local notation "offFrame" => besselUFreePosEquiv ϱ κ ∘ Sum.inr

/-- The real free entries of `M G` less those of `M`, for `M` fixing the frame with the complex free
entries `v`: a real linear function of `v` plus the real free entries of `G`. -/
private def offFrameShear (G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
    (v : (Fin ϱ × κ) ⊕ FinStrictUpper ϱ → ℂ) : Fin ϱ → ℝ :=
  fun a ↦ (((fun y ↦ if y.val.1 = a then (G - 1) y.val.2 (.inr (.inr a)) else 0) ∘ offFrame) ⬝ᵥ
    v).im + (besselUFreeEntries G).2 a

/-- The action of right multiplication by `G` on the free entries of `U⁰`: the restriction of
`Matrix.besselUFreeCoordsMulRight G` to the positions off the frame, followed by the translation by
the free entries of `G`. -/
private def offFrameMulRight (G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
    (q : ((Fin ϱ × κ) ⊕ FinStrictUpper ϱ → ℂ) × (Fin ϱ → ℝ)) :
    ((Fin ϱ × κ) ⊕ FinStrictUpper ϱ → ℂ) × (Fin ϱ → ℝ) :=
  ((besselUFreeMulRightMatrix G).submatrix offFrame offFrame *ᵥ q.1 +
    (besselUFreeEntries G).1 ∘ offFrame, q.2 + offFrameShear G q.1)

/-- `offFrameMulRight G` preserves Lebesgue measure. -/
private theorem measurePreserving_offFrameMulRight
    {G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ} (hG : G.BlockUnitriangular splitLevel) :
    MeasurePreserving (offFrameMulRight G) := by
  have hdet : ((besselUFreeMulRightMatrix G).submatrix offFrame offFrame).det = 1 :=
    ((blockUnitriangular_besselUFreeMulRightMatrix hG).submatrix
      ((besselUFreePosEquiv ϱ κ).injective.comp Sum.inr_injective)).det_eq_one
  have h_lin : MeasurePreserving
      (fun v ↦ (besselUFreeMulRightMatrix G).submatrix offFrame offFrame *ᵥ v) :=
    ⟨by fun_prop, by simp [map_mulVec_addHaar_eq_smul, hdet]⟩
  have h_fst : MeasurePreserving (fun v ↦
      (besselUFreeMulRightMatrix G).submatrix offFrame offFrame *ᵥ v +
        (besselUFreeEntries G).1 ∘ offFrame) := by
    simpa only [Function.comp_def] using (measurePreserving_add_right volume _).comp h_lin
  have h_shear : Measurable (offFrameShear G) := by
    unfold offFrameShear
    fun_prop
  have h_eq : offFrameMulRight G = fun q ↦
      ((besselUFreeMulRightMatrix G).submatrix offFrame offFrame *ᵥ q.1 +
        (besselUFreeEntries G).1 ∘ offFrame, q.2 + offFrameShear G q.1) := by
    funext q
    rw [offFrameMulRight]
  rw [h_eq]
  exact h_fst.skew_product (g := fun v w ↦ w + offFrameShear G v) (by fun_prop)
    (.of_forall fun v ↦ map_add_right_eq_self _ _)

/-- `offFrameMulRight G` gives the free entries of `M G` off the frame, for `M` fixing the frame. -/
private theorem offFrameMulRight_besselUFreeEntries
    {M G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}
    (hM : ∀ i j, j ∈ Set.range besselFrame → M i j = (1 : Matrix _ _ ℂ) i j)
    (hMU : M.BlockUnitriangular splitLevel) (hG : G.BlockUnitriangular splitLevel) :
    offFrameMulRight G ((besselUFreeEntries M).1 ∘ offFrame, (besselUFreeEntries M).2) =
      ((besselUFreeEntries (M * G)).1 ∘ offFrame, (besselUFreeEntries (M * G)).2) := by
  -- the free entries of `M` vanish at the frame positions, so sums over the free positions
  -- reduce to the others
  have h_frame (p : FinStrictUpper (ϱ + 1)) :
      (besselUFreeEntries M).1 (besselUFreePosEquiv ϱ κ (.inl p)) = 0 := by
    have h_mem : (besselUFreePosEquiv ϱ κ (.inl p)).val.2 ∈ Set.range besselFrame :=
      ⟨p.val.2, by simp⟩
    rw [besselUFreeEntries_fst_apply, hM _ _ h_mem,
      one_apply_ne (inl_ne_of_isBesselUFreePos (besselUFreePosEquiv ϱ κ (.inl p)).property)]
  have h_sum (w : {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} → ℂ) :
      w ⬝ᵥ (besselUFreeEntries M).1 = (w ∘ offFrame) ⬝ᵥ ((besselUFreeEntries M).1 ∘ offFrame) := by
    rw [dotProduct, ← (besselUFreePosEquiv ϱ κ).sum_comp, Fintype.sum_sum_type]
    simp only [h_frame, mul_zero, Finset.sum_const_zero, zero_add, dotProduct, Function.comp_apply]
  rw [besselUFreeEntries_mul hMU hG]
  refine Prod.ext (funext fun x ↦ ?_) (funext fun a ↦ ?_)
  · simp only [offFrameMulRight, Pi.add_apply, Prod.fst_add, Function.comp_apply,
      besselUFreeCoordsMulRight_fst, mulVec, h_sum, Function.comp_def, submatrix_apply]
  · simp only [offFrameMulRight, offFrameShear, Pi.add_apply, Prod.snd_add,
      besselUFreeCoordsMulRight_snd, h_sum, add_assoc]

variable {N : ℂ} [NeZero N]

/-! ### The lift of the frame entries -/

/-- The element of the unipotent Bessel group `U` whose frame entries above the diagonal are `x`
and whose other free entries vanish. -/
noncomputable def besselUFrameLift (hN : star N = N) (x : FinStrictUpper (ϱ + 1) → ℂ) :
    besselU ϱ (middleGram (κ := κ) N) :=
  (besselUFrameFreeEntriesEquiv hN).symm (x, 0)

/-- The free entries of `TauCeti.besselUFrameLift hN x` are `x` on the frame and `0` elsewhere. -/
theorem besselUFrameFreeEntriesEquiv_besselUFrameLift (hN : star N = N)
    (x : FinStrictUpper (ϱ + 1) → ℂ) :
    besselUFrameFreeEntriesEquiv (κ := κ) hN (besselUFrameLift hN x) = (x, 0) :=
  (besselUFrameFreeEntriesEquiv hN).apply_symm_apply _

/-- The frame entries of `TauCeti.besselUFrameLift hN x` above the diagonal are `x`. -/
@[simp] theorem besselUFrameLift_apply_besselFrame (hN : star N = N)
    (x : FinStrictUpper (ϱ + 1) → ℂ) (p : FinStrictUpper (ϱ + 1)) :
    ((besselUFrameLift (κ := κ) hN x : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (besselFrame p.val.1) (besselFrame p.val.2) =
      x p := by
  simpa only [besselUFrameFreeEntriesEquiv_apply] using
    congrFun (congrArg Prod.fst (besselUFrameFreeEntriesEquiv_besselUFrameLift (κ := κ) hN x)) p

/-- The free entries of `TauCeti.besselUFrameLift hN x` outside the frame block vanish. -/
@[simp] theorem besselFreeEntries_besselUFrameLift (hN : star N = N)
    (x : FinStrictUpper (ϱ + 1) → ℂ) :
    besselFreeEntries ((besselUFrameLift (κ := κ) hN x : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = 0 := by
  simpa only [besselUFrameFreeEntriesEquiv_apply] using
    congrArg Prod.snd (besselUFrameFreeEntriesEquiv_besselUFrameLift (κ := κ) hN x)

/-- For `u ∈ U⁰`, the frame entries of `u t(x)` above the diagonal are `x`, where `t(x)` is
`TauCeti.besselUFrameLift hN x`. -/
theorem mul_besselUFrameLift_apply_besselFrame (hN : star N = N)
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hu : u ∈ besselU0 ϱ (middleGram (κ := κ) N)) (x : FinStrictUpper (ϱ + 1) → ℂ)
    (p : FinStrictUpper (ϱ + 1)) :
    (((u * (besselUFrameLift hN x).val : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
      GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
        (besselFrame p.val.1) (besselFrame p.val.2) = x p :=
  (congrFun₂ (submatrix_besselFrame_mul_of_mem_frameFixingSubgroup
    (besselU0_le_frameFixingSubgroup ϱ _ hu) (besselUFrameLift hN x).property)
      p.val.1 p.val.2).trans (besselUFrameLift_apply_besselFrame hN x p)

/-- The lift of the frame entries to `U` is measurable. -/
@[fun_prop]
theorem measurable_besselUFrameLift [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
    [BorelSpace (besselU ϱ (middleGram (κ := κ) N))] (hN : star N = N) :
    Measurable (besselUFrameLift (ϱ := ϱ) (κ := κ) hN) := by
  have h : besselUFrameLift (ϱ := ϱ) (κ := κ) hN =
      fun x ↦ (besselUFrameFreeEntries hN).symm (x, 0) := by
    funext x
    refine (besselUFrameFreeEntries hN).injective ?_
    rw [MeasurableEquiv.apply_symm_apply,
      ← besselUFrameFreeEntriesEquiv_besselUFrameLift hN x, besselUFrameFreeEntries_apply,
      besselUFrameFreeEntriesEquiv_apply]
  rw [h]
  exact (besselUFrameFreeEntries hN).symm.measurable.comp measurable_prodMk_right

variable [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))]

/-- **Right translation of the frame fixer.** For `g` in the unipotent Bessel group `U`, the map
`u ↦ c(u g)` on the frame fixer `U⁰`, where `c` is `Matrix.besselFreeEntries`, carries the Haar
measure `TauCeti.besselU0Volume` to Lebesgue measure. The element `g` need not fix the frame. -/
theorem measurePreserving_besselFreeEntries_mul_right (g : besselU ϱ (middleGram (κ := κ) N)) :
    MeasurePreserving (fun u : besselU0 ϱ (middleGram (κ := κ) N) ↦
      besselFreeEntries
        (((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)))
      (besselU0Volume ϱ κ N) volume := by
  have hG := (mem_besselU ϱ _).1 g.property
  have he := measurePreserving_besselFreeCoordsEquiv (ϱ := ϱ) (κ := κ)
  convert he.comp ((measurePreserving_offFrameMulRight hG).comp ((he.symm _).comp
    (measurePreserving_besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) (NeZero.ne N)))) using 1
  funext u
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
    Homeomorph.toMeasurableEquiv_coe, besselU0FreeEntriesHomeomorph_apply,
    ← besselFreeCoordsEquiv_besselUFreeEntries, ← besselFreeCoordsEquiv_besselUFreeEntries,
    MeasurableEquiv.symm_apply_apply,
    offFrameMulRight_besselUFreeEntries
      ((mem_frameFixingSubgroup ϱ _).1 (besselU0_le_frameFixingSubgroup ϱ _ u.property))
      ((mem_besselU ϱ _).1 (besselU0_le_besselU ϱ _ u.property)) hG]

/-! ### The chart of `U` over the frame entries -/

variable [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) N))]

/-- **The chart of `U` over the frame entries.** The map `(x, u) ↦ u t(x)`, for `u ∈ U⁰` and `t(x)`
the element `TauCeti.besselUFrameLift hN x` of `U` with frame entries `x`, carries the product of
Lebesgue measure and `TauCeti.besselU0Volume` to `TauCeti.besselUVolume`. -/
theorem measurePreserving_mul_besselUFrameLift (hN : star N = N) :
    MeasurePreserving (fun p : (FinStrictUpper (ϱ + 1) → ℂ) × besselU0 ϱ (middleGram (κ := κ) N) ↦
      Subgroup.inclusion (besselU0_le_besselU ϱ _) p.2 * besselUFrameLift hN p.1)
      (volume.prod (besselU0Volume ϱ κ N)) (besselUVolume ϱ κ N) := by
  have h_incl : Measurable (Subgroup.inclusion (besselU0_le_besselU ϱ (middleGram (κ := κ) N))) :=
    (Topology.IsInducing.subtypeVal.continuous_iff.2 (by
      simpa only [Function.comp_def, Subgroup.coe_inclusion] using
        continuous_subtypeVal)).measurable
  have h_meas : Measurable fun p : (FinStrictUpper (ϱ + 1) → ℂ) ×
      besselU0 ϱ (middleGram (κ := κ) N) ↦
      Subgroup.inclusion (besselU0_le_besselU ϱ _) p.2 * besselUFrameLift hN p.1 :=
    (h_incl.comp measurable_snd).mul
      ((measurable_besselUFrameLift hN).comp measurable_fst)
  have h_apply (p : (FinStrictUpper (ϱ + 1) → ℂ) × besselU0 ϱ (middleGram (κ := κ) N)) :
      besselUFrameFreeEntries hN
        (Subgroup.inclusion (besselU0_le_besselU ϱ _) p.2 * besselUFrameLift hN p.1) =
      (p.1, besselFreeEntries
        (((p.2 : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
          ((besselUFrameLift (κ := κ) hN p.1 : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))) := by
    rw [besselUFrameFreeEntries_apply]
    -- the second components agree, as the matrix of a product in `U` is the product of matrices
    refine Prod.ext (funext fun q ↦ ?_) (by simp only [Subgroup.coe_mul, Units.val_mul,
      Subgroup.coe_inclusion])
    exact mul_besselUFrameLift_apply_besselFrame hN p.2.property p.1 q
  have he := measurePreserving_besselUFrameFreeEntries (ϱ := ϱ) (κ := κ) hN
  refine he.comp_left_iff.1 ?_
  have h_eq := funext h_apply
  have h_meas' := (besselUFrameFreeEntries hN).measurable.comp h_meas
  rw [Function.comp_def] at h_meas' ⊢
  rw [h_eq] at h_meas' ⊢
  have h_fiber (x : FinStrictUpper (ϱ + 1) → ℂ) :=
    (measurePreserving_besselFreeEntries_mul_right (besselUFrameLift (κ := κ) hN x)).map_eq
  exact (MeasurePreserving.id volume).skew_product (μc := besselU0Volume ϱ κ N) (μd := volume)
    (g := fun (x : FinStrictUpper (ϱ + 1) → ℂ) (u : besselU0 ϱ (middleGram (κ := κ) N)) ↦
      besselFreeEntries
        (((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        ((besselUFrameLift (ϱ := ϱ) (κ := κ) hN x : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)))
    h_meas'.snd (.of_forall h_fiber)

/-! ### The unfolding bound -/

/-- The box of strictly upper triangular complex arrays of size `n` with entries of norm at most
`R`, for `1 ≤ R`, has volume at most `(2R)^(2n²)`. -/
private theorem volume_finStrictUpper_norm_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    volume {x : FinStrictUpper n → ℂ | ∀ p, ‖x p‖ ≤ R} ≤
      ENNReal.ofReal ((2 * R) ^ (2 * n ^ 2)) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h_box : {x : FinStrictUpper n → ℂ | ∀ p, ‖x p‖ ≤ R} = Metric.closedBall 0 R := by
    ext x
    simp [pi_norm_le_iff_of_nonneg hR0]
  -- a polydisc is a product of discs
  have h_vol : volume (Metric.closedBall (0 : FinStrictUpper n → ℂ) R) =
      ENNReal.ofReal ((Real.pi * R ^ 2) ^ Fintype.card (FinStrictUpper n)) := by
    have h_disc (b : ℂ) : volume (Metric.closedBall b R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
      rw [← Complex.volume_real_closedBall b hR0, ofReal_measureReal measure_closedBall_lt_top.ne]
    rw [volume_pi_closedBall _ hR0, ENNReal.ofReal_pow (by positivity)]
    simp only [h_disc, Finset.prod_const, Finset.card_univ]
  have h_card : Fintype.card (FinStrictUpper n) ≤ n ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [sq])
  rw [h_box, h_vol, pow_mul]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) ?_ _).trans
    (pow_le_pow_right₀ (by nlinarith) h_card))
  nlinarith [Real.pi_le_four, sq_nonneg R]

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]

/-- **Unfolding along `U` with a bounded frame block.** Let `G` be the unitary group of the split
form of `diag(1_κ, -N)`, for `N` real and nonzero, with Haar measure `μ`. Let `φ, w ≥ 0` be
measurable on `G`, with `w` left invariant under `U` and `∫ φ(u y) du ≤ K` over `U⁰` for every `y`.
If every `u ∈ U` with `φ(y) ≠ 0` and `φ(u y) ≠ 0` for some `y` has frame entries of norm at most
`R`, then `∫ φ w dμ ≤ K (2R)^(2(ϱ+1)²) ∫ w` with the last integral over `U \ G`. -/
theorem lintegral_mul_le_cosetMeasure_besselU_of_norm_frame_le (hN : star N = N)
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))) [μ.IsHaarMeasure]
    {φ w : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ENNReal}
    (hφ : Measurable φ) (hw : Measurable w)
    (hw_inv : ∀ u ∈ besselU ϱ (middleGram (κ := κ) N), ∀ y, w (u * y) = w y)
    {K : ENNReal} {R : ℝ}
    (hK : ∀ y, ∫⁻ u : besselU0 ϱ (middleGram (κ := κ) N), φ (u * y) ∂besselU0Volume ϱ κ N ≤ K)
    (hR : ∀ y, φ y ≠ 0 → ∀ u ∈ besselU ϱ (middleGram (κ := κ) N), φ (u * y) ≠ 0 →
      ∀ a b : Fin (ϱ + 1), ‖((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (besselFrame a) (besselFrame b)‖ ≤ R) :
    ∫⁻ y, φ y * w y ∂μ ≤ K * ENNReal.ofReal ((2 * R) ^ (2 * (ϱ + 1) ^ 2)) *
      ∫⁻ y, w y ∂μ.cosetMeasure (besselUVolume ϱ κ N) (besselU ϱ (middleGram N)).subtype := by
  by_cases h0 : ∀ y, φ y = 0
  · simp [h0]
  push Not at h0
  obtain ⟨y₀, hy₀⟩ := h0
  -- the frame block of `1` has the entry `1`
  have hR1 : 1 ≤ R := by
    simpa using hR y₀ hy₀ 1 (one_mem _) (by simpa using hy₀) (Fin.last ϱ) (Fin.last ϱ)
  have := isHaarMeasure_besselUVolume (ϱ := ϱ) (κ := κ) hN
  have hw_inv' (u : besselU ϱ (middleGram (κ := κ) N)) (y) :
      w ((besselU ϱ (middleGram N)).subtype u * y) = w y := hw_inv u u.property y
  refine (Measure.lintegral_mul_le_cosetMeasure_of_transporter μ
    (isClosed_besselU (middleGram (κ := κ) N)).isClosedEmbedding_subtypeVal
    (measurePreserving_mul_besselUFrameLift hN) hφ hw hw_inv'
    (S := {x | ∀ p, ‖x p‖ ≤ R}) (K := K) (fun y ↦ ?_) fun y hy x u hux p ↦ ?_).trans ?_
  · simpa only [Subgroup.subtype_apply, Subgroup.coe_inclusion] using hK y
  · have h := hR y hy _
      (Subgroup.inclusion (besselU0_le_besselU ϱ _) u * besselUFrameLift hN x).property hux
      p.val.1 p.val.2
    rw [← mul_besselUFrameLift_apply_besselFrame hN u.property x p]
    simpa only [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inclusion] using h
  · gcongr
    exact volume_finStrictUpper_norm_le hR1

end TauCeti
