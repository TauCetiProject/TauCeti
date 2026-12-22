/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.FrameCoordinates
public import TauCeti.MeasureTheory.Group.OrbitCutoff.TransporterBound
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Unfolding along the Bessel unipotent group with a bounded frame block

Let `U = TauCeti.besselU ϱ (middleGram N)`, for `N` real and nonzero, and let `U⁰` be its subgroup
fixing the frame `e_0, …, e_{ϱ-1}, z`. Every strictly upper triangular array `x` of size `ϱ + 1` is
the list of frame entries of the element `t(x) = TauCeti.besselUFrameLift hN x` of `U`, and
`(x, u) ↦ u t(x)` carries the product of Lebesgue measure and the Haar measure of `U⁰` to the Haar
measure of `U`. So an integral over `U` of a function supported where the frame entries are bounded
is at most the volume of a box times a bound for the integrals over `U⁰`.

## Main definitions

* `TauCeti.besselUFrameLift`: the element of `U` with prescribed frame entries and all other free
  entries zero.

## Main results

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
  `New.volume_upperEntries_closedBall_le`, `New.lintegral_besselU_le_of_frameMatrix_le` and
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

/-- The matrix by which right multiplication by `G` acts on the entries at `(e_a, e*_b)`, `a < b`,
of an element of `U⁰`. -/
private def eStarMulRight (G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    Matrix (FinStrictUpper ϱ) (FinStrictUpper ϱ) ℂ :=
  of fun p q ↦ if q.val.1 = p.val.1 then G (.inr (.inr q.val.2)) (.inr (.inr p.val.2)) else 0

omit [Fintype κ] in
/-- The matrix `eStarMulRight G` is unitriangular if `G` is. -/
private theorem det_eStarMulRight {G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}
    (hG : G.BlockUnitriangular splitLevel) : (eStarMulRight G).det = 1 := by
  refine BlockUnitriangular.det_eq_one (b := fun p : FinStrictUpper ϱ ↦ (p.val.2 : ℕ)) <|
    blockUnitriangular_iff_forall_le.2 fun p q hqp ↦ ?_
  have h := blockUnitriangular_iff_forall_le.1 hG (.inr (.inr q.val.2)) (.inr (.inr p.val.2))
    (by simp only [splitLevel_eStar]; omega)
  rw [eStarMulRight, of_apply, h]
  simp only [Matrix.one_apply, Sum.inr.injEq, Subtype.ext_iff, Prod.ext_iff,
    eq_comm (a := p.val.1), eq_comm (a := p.val.2), ite_and]

section Entries

variable {M G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}

/-- A row `e_a` of `M G`, for `M` fixing the frame. -/
private theorem mul_apply_inl_of_frame
    (hM : ∀ i j, j ∈ Set.range besselFrame → M i j = (1 : Matrix _ _ ℂ) i j) (a : Fin ϱ)
    (j : BesselIndex ϱ κ) :
    (M * G) (.inl a) j = G (.inl a) j +
      ∑ i, M (.inl a) (.inr (.inl (.inl i))) * G (.inr (.inl (.inl i))) j +
      ∑ c, M (.inl a) (.inr (.inr c)) * G (.inr (.inr c)) j := by
  have he (b : Fin ϱ) : M (.inl a) (.inl b) = if a = b then 1 else 0 := by
    rw [hM _ _ ⟨b.castSucc, besselFrame_castSucc b⟩]
    simp [Matrix.one_apply]
  have hz (u : Unit) : M (.inl a) (.inr (.inl (.inr u))) = 0 := by
    rw [hM _ _ ⟨Fin.last ϱ, besselFrame_last⟩]
    simp
  simp [Matrix.mul_apply, Fintype.sum_sum_type, he, hz, add_assoc]

omit [Fintype κ] in
/-- The last sum in `mul_apply_inl_of_frame`, at a column `e*_b` with `a ≤ b`. -/
private theorem sum_eStar_eq (hG : G.BlockUnitriangular splitLevel) {a b : Fin ϱ} (hab : a ≤ b) :
    ∑ c, M (.inl a) (.inr (.inr c)) * G (.inr (.inr c)) (.inr (.inr b)) =
      (if a = b then M (.inl a) (.inr (.inr a)) else 0) +
        ∑ q : FinStrictUpper ϱ, if q.val.1 = a then
          G (.inr (.inr q.val.2)) (.inr (.inr b)) * (besselFreeEntries M).2.1 q else 0 := by
  have hq (q : FinStrictUpper ϱ) : (if q.val.1 = a then
      G (.inr (.inr q.val.2)) (.inr (.inr b)) * (besselFreeEntries M).2.1 q else 0) =
      if q.val.1 = a then
        G (.inr (.inr q.val.2)) (.inr (.inr b)) * M (.inl a) (.inr (.inr q.val.2)) else 0 := by
    split_ifs with h
    · simp [besselFreeEntries_def, h]
    · rfl
  have hG1 {c : Fin ϱ} (hc : c ≤ b) :
      G (.inr (.inr c)) (.inr (.inr b)) = if c = b then 1 else 0 := by
    rw [blockUnitriangular_iff_forall_le.1 hG _ _ (by simp only [splitLevel_eStar]; omega)]
    simp [Matrix.one_apply]
  have ha : (if a = b then M (.inl a) (.inr (.inr a)) else 0) =
      ∑ c, if c = a then (if a = b then M (.inl a) (.inr (.inr c)) else 0) else 0 := by simp
  -- the pairs `q` with `q₁ = a` are the `(a, c)` with `a < c`
  have h_pairs (F : Fin ϱ → ℂ) : ∑ q : FinStrictUpper ϱ, (if q.val.1 = a then F q.val.2 else 0) =
      ∑ c, if a < c then F c else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin ϱ × Fin ϱ ↦ p.1 < p.2) (by simp)
      (fun p : Fin ϱ × Fin ϱ ↦ if p.1 = a then F p.2 else 0), Finset.sum_filter,
      Fintype.sum_prod_type, Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  simp only [hq]
  rw [h_pairs fun c ↦ G (.inr (.inr c)) (.inr (.inr b)) * M (.inl a) (.inr (.inr c)), ha,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rcases lt_trichotomy a c with h | rfl | h
  · simp [h, h.ne', mul_comm]
  · simp [hG1 hab]
  · simp [hG1 (h.le.trans hab), h.ne, h.not_gt, (h.trans_le hab).ne]

/-- Right multiplication by a block unitriangular `G` acts on the free entries of a matrix fixing
the frame by a translation, followed by a unitriangular linear map and a shear. -/
private theorem besselFreeEntries_mul_of_frame
    (hM : ∀ i j, j ∈ Set.range besselFrame → M i j = (1 : Matrix _ _ ℂ) i j)
    (hG : G.BlockUnitriangular splitLevel) :
    besselFreeEntries (M * G) =
      ((besselFreeEntries M).1 + (besselFreeEntries G).1,
        eStarMulRight G *ᵥ (besselFreeEntries M).2.1 +
          (fun p ↦ G (.inl p.val.1) (.inr (.inr p.val.2)) +
            ∑ i, (besselFreeEntries M).1 p.val.1 i *
              G (.inr (.inl (.inl i))) (.inr (.inr p.val.2))),
        (besselFreeEntries M).2.2 + fun a ↦ (G (.inl a) (.inr (.inr a)) +
          ∑ i, (besselFreeEntries M).1 a i * G (.inr (.inl (.inl i))) (.inr (.inr a)) +
          ∑ q : FinStrictUpper ϱ, if q.val.1 = a then
            G (.inr (.inr q.val.2)) (.inr (.inr a)) * (besselFreeEntries M).2.1 q else 0).im) := by
  have hx (a : Fin ϱ) (i : κ) :
      (besselFreeEntries M).1 a i = M (.inl a) (.inr (.inl (.inl i))) := by
    simp [besselFreeEntries_def]
  rw [besselFreeEntries_def (M * G)]
  refine Prod.ext (funext₂ fun a i ↦ ?_) (Prod.ext (funext fun p ↦ ?_) (funext fun a ↦ ?_))
  · have h1 (k : κ) : G (.inr (.inl (.inl k))) (.inr (.inl (.inl i))) = if k = i then 1 else 0 := by
      rw [blockUnitriangular_iff_forall_le.1 hG _ _ (by simp)]
      simp [Matrix.one_apply]
    have h2 (c : Fin ϱ) : G (.inr (.inr c)) (.inr (.inl (.inl i))) = 0 := by
      rw [blockUnitriangular_iff_forall_le.1 hG _ _ (by simp; omega)]
      simp
    dsimp only
    rw [mul_apply_inl_of_frame hM]
    simp [h1, h2, besselFreeEntries_def, add_comm]
  · dsimp only
    rw [mul_apply_inl_of_frame hM, sum_eStar_eq hG p.property.le, ite_eq_right p.property.ne,
      zero_add, add_comm]
    simp only [Pi.add_apply, mulVec, dotProduct, eStarMulRight, of_apply, ite_mul, zero_mul, hx]
  · have hd : (besselFreeEntries M).2.2 a = (M (.inl a) (.inr (.inr a))).im := by
      simp [besselFreeEntries_def]
    dsimp only
    rw [mul_apply_inl_of_frame hM, sum_eStar_eq hG le_rfl, ite_eq_left rfl]
    simp only [Pi.add_apply, Complex.add_im, hx, hd]
    ring

end Entries

variable {N : ℂ} [NeZero N]

/-! ### The lift of the frame entries -/

section Lift

variable [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) N))]

/-- The element of the unipotent Bessel group `U` whose frame entries above the diagonal are `x`
and whose other free entries vanish. -/
noncomputable def besselUFrameLift (hN : star N = N) (x : FinStrictUpper (ϱ + 1) → ℂ) :
    besselU ϱ (middleGram (κ := κ) N) :=
  (besselUFrameFreeEntries hN).symm (x, 0)

/-- The free entries of `TauCeti.besselUFrameLift hN x` are `x` on the frame and `0` elsewhere. -/
@[simp] theorem besselUFrameFreeEntries_besselUFrameLift (hN : star N = N)
    (x : FinStrictUpper (ϱ + 1) → ℂ) :
    besselUFrameFreeEntries (κ := κ) hN (besselUFrameLift hN x) = (x, 0) :=
  (besselUFrameFreeEntries hN).apply_symm_apply _

/-- The frame entries of `TauCeti.besselUFrameLift hN x` above the diagonal are `x`. -/
@[simp] theorem besselUFrameLift_apply_besselFrame (hN : star N = N)
    (x : FinStrictUpper (ϱ + 1) → ℂ) (p : FinStrictUpper (ϱ + 1)) :
    ((besselUFrameLift (κ := κ) hN x : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (besselFrame p.val.1) (besselFrame p.val.2) =
      x p := by
  simpa only [besselUFrameFreeEntries_apply] using
    congrFun (congrArg Prod.fst (besselUFrameFreeEntries_besselUFrameLift (κ := κ) hN x)) p

/-- The free entries of `TauCeti.besselUFrameLift hN x` outside the frame block vanish. -/
@[simp] theorem besselFreeEntries_besselUFrameLift (hN : star N = N)
    (x : FinStrictUpper (ϱ + 1) → ℂ) :
    besselFreeEntries ((besselUFrameLift (κ := κ) hN x : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = 0 := by
  simpa only [besselUFrameFreeEntries_apply] using
    congrArg Prod.snd (besselUFrameFreeEntries_besselUFrameLift (κ := κ) hN x)

/-- The lift of the frame entries to `U` is measurable. -/
@[fun_prop]
theorem measurable_besselUFrameLift (hN : star N = N) :
    Measurable (besselUFrameLift (ϱ := ϱ) (κ := κ) hN) :=
  (besselUFrameFreeEntries hN).symm.measurable.comp measurable_prodMk_right

end Lift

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
  set G := ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
  have hG : G.BlockUnitriangular splitLevel := (mem_besselU ϱ _).1 g.property
  let f (x : Fin ϱ → κ → ℂ) (p : FinStrictUpper ϱ) : ℂ := G (.inl p.val.1) (.inr (.inr p.val.2)) +
    ∑ i, x p.val.1 i * G (.inr (.inl (.inl i))) (.inr (.inr p.val.2))
  let h (x : Fin ϱ → κ → ℂ) (y : FinStrictUpper ϱ → ℂ) (a : Fin ϱ) : ℝ :=
    (G (.inl a) (.inr (.inr a)) + ∑ i, x a i * G (.inr (.inl (.inl i))) (.inr (.inr a)) +
      ∑ q : FinStrictUpper ϱ, if q.val.1 = a then
        G (.inr (.inr q.val.2)) (.inr (.inr a)) * y q else 0).im
  have hf : Continuous f := by fun_prop
  have hh : Continuous fun p : (Fin ϱ → κ → ℂ) × (FinStrictUpper ϱ → ℂ) ↦ h p.1 p.2 := by
    refine continuous_pi fun a ↦ Complex.continuous_im.comp ?_
    refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun q _ ↦ ?_)
    split_ifs <;> fun_prop
  -- for fixed `x`, the action on the entries at the columns `e*_b` preserves Lebesgue measure
  have h_inner (x : Fin ϱ → κ → ℂ) : MeasurePreserving
      (fun y : (FinStrictUpper ϱ → ℂ) × (Fin ϱ → ℝ) ↦
        (eStarMulRight G *ᵥ y.1 + f x, y.2 + h x y.1)) := by
    have h_lin : MeasurePreserving (fun y : FinStrictUpper ϱ → ℂ ↦ eStarMulRight G *ᵥ y) :=
      ⟨by fun_prop, by simp [map_mulVec_addHaar_eq_smul, det_eStarMulRight hG]⟩
    exact MeasurePreserving.skew_product (μa := volume) (μc := volume)
      (g := fun y w ↦ w + h x y) ((measurePreserving_add_right volume (f x)).comp h_lin)
      (measurable_snd.add ((hh.comp (Continuous.prodMk_right x)).measurable.comp measurable_fst))
      (.of_forall fun y ↦ map_add_right_eq_self _ _)
  have h_skew : MeasurePreserving (fun c : BesselFreeCoords ϱ κ ↦
      (c.1 + (besselFreeEntries G).1, eStarMulRight G *ᵥ c.2.1 + f c.1, c.2.2 + h c.1 c.2.1)) :=
    MeasurePreserving.skew_product (μa := volume) (μc := volume)
      (g := fun x (y : (FinStrictUpper ϱ → ℂ) × (Fin ϱ → ℝ)) ↦
        (eStarMulRight G *ᵥ y.1 + f x, y.2 + h x y.1))
      (measurePreserving_add_right volume (besselFreeEntries G).1)
      (((continuous_const.matrix_mulVec continuous_snd.fst).add (hf.comp continuous_fst)).prodMk
        (continuous_snd.snd.add
          (hh.comp (continuous_fst.prodMk continuous_snd.fst)))).measurable
      (.of_forall fun x ↦ (h_inner x).map_eq)
  convert h_skew.comp (measurePreserving_besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ)
    (NeZero.ne N)) using 1
  funext u
  rw [Function.comp_apply, Homeomorph.toMeasurableEquiv_coe, besselU0FreeEntriesHomeomorph_apply]
  exact besselFreeEntries_mul_of_frame
    ((mem_frameFixingSubgroup ϱ _).1 (besselU0_le_frameFixingSubgroup ϱ _ u.property)) hG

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
    exact (congrFun₂ (submatrix_besselFrame_mul_of_mem_besselU0 p.2.property
      (besselUFrameLift hN p.1).property)
        q.val.1 q.val.2).trans
        (besselUFrameLift_apply_besselFrame hN p.1 q)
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
  have h_card : Fintype.card (FinStrictUpper n) ≤ n ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [sq])
  rw [h_box, Complex.volume_pi_closedBall _ hR0, pow_mul]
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
    have h_block := congrFun₂ (submatrix_besselFrame_mul_of_mem_besselU0 u.property
      (besselUFrameLift hN x).property) p.val.1 p.val.2
    rw [← besselUFrameLift_apply_besselFrame (κ := κ) hN x p]
    exact (congrArg norm h_block).symm.trans_le h
  · gcongr
    exact volume_finStrictUpper_norm_le hR1

end TauCeti
