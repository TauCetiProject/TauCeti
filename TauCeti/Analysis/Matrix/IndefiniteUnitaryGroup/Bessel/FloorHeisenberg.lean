/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.Topology.MetricSpace.Polish.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Data.Matrix.Mul
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Convolution.Inv
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Module.ExtendByZero

/-!
# Floor Heisenberg measures and invariance over `ℂ`

Let `T` be a Hermitian matrix on a finite index set `μ` over `ℂ`, and let
`G_T = Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)` be the unitary group of the split Hermitian
form `h(v, w) = star v ⬝ᵥ splitGram ϱ T *ᵥ w` on `TauCeti.SplitIndex ϱ μ`. For a floor `a : Fin ϱ`,
the floor Heisenberg elements `ν_a(v, r i)` (`TauCeti.floorHeisenbergElement` with `τ = 1 / 2`,
`v` supported on floors above `a`, and `r ∈ ℝ`) parametrize the floor Heisenberg group by
`({i // a + 1 ≤ splitFloor i} → ℂ) × ℝ`; when `μ = κ ⊕ Unit`, this parametrization is onto the
floor unipotent group `TauCeti.floorUnipotent ϱ T a`
(`TauCeti.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam`). Pushing forward Lebesgue
measure gives the floor Heisenberg measure `TauCeti.floorHeisenbergMeasure`.

This file constructs the floor Heisenberg parametrization and measure over `ℂ`, proves that
`TauCeti.floorHeisenbergMeasure` is invariant under inversion and under left and right translation
by the floor Heisenberg group, and shows that elements of `H_{a+1}` commute with it under
convolution.

## Main definitions

* `TauCeti.floorHeisenbergParam`: the parametrization `(v, r) ↦ ν_a(v, r i)` of the floor
  Heisenberg group.
* `TauCeti.floorHeisenbergMeasure`: the pushforward of Lebesgue measure under
  `TauCeti.floorHeisenbergParam`.

## Main results

* `TauCeti.floorHeisenbergParam_def`, `TauCeti.floorHeisenbergParam_zero`,
  `TauCeti.floorHeisenbergParam_mul`, `TauCeti.floorHeisenbergParam_inv`,
  `TauCeti.floorHeisenbergParam_injective`, `TauCeti.floorHeisenbergParam_inj`,
  `TauCeti.floorHeisenbergParam_mulVec_single_eStar`,
  `TauCeti.floorHeisenbergParam_mem_floorUnipotent`,
  `TauCeti.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam`,
  `TauCeti.mul_floorHeisenbergParam`,
  `TauCeti.continuous_floorHeisenbergParam`,
  `TauCeti.measurableEmbedding_floorHeisenbergParam`: basic algebraic, injectivity, membership,
  conjugation, topological, and measurable-embedding API for `TauCeti.floorHeisenbergParam`.
* `TauCeti.floorHeisenbergMeasure_def`, `TauCeti.sigmaFinite_floorHeisenbergMeasure`,
  `TauCeti.isInvInvariant_floorHeisenbergMeasure`,
  `TauCeti.floorHeisenbergMeasure_mconv_dirac_param`,
  `TauCeti.dirac_mconv_floorHeisenbergMeasure_param`,
  `TauCeti.floorHeisenbergMeasure_mconv_dirac`, `TauCeti.dirac_mconv_floorHeisenbergMeasure`,
  `TauCeti.dirac_mconv_floorHeisenbergMeasure_comm`,
  `TauCeti.ae_floorHeisenbergMeasure_mem_floorUnipotent`,
  `TauCeti.floorHeisenbergMeasure_compl_floorUnipotent`: unfolding, inversion invariance,
  two-sided translation invariance, conjugation commutation with `H_{a+1}`, and support on
  `TauCeti.floorUnipotent` for `TauCeti.floorHeisenbergMeasure`.

## Provenance

The statements and proofs are adapted from [ShortProof], files
`grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean` (the `IsInvInvariant` instance for
`complexPlace.heisenbergMeasure`) and `grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`
(`New.Floors.FloorGroups.mul_heisenbergElem`, `New.Floors.heisenbergMeasure_mconv_dirac`,
`New.Floors.dirac_mconv_heisenbergMeasure_comm`), generalized to an arbitrary Hermitian middle block
`T` on `SplitIndex ϱ μ`.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87, no. 6.
* [ShortProof]: `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MeasureTheory Measure
open scoped MeasureTheory

namespace TauCeti

/-! ### Floor Heisenberg parametrization and measure over `ℂ` -/

section FloorHeisenberg

variable {ϱ : ℕ} {μ : Type*}

private lemma inv_two_add_star_inv_two : (2 : ℂ)⁻¹ + star (2 : ℂ)⁻¹ = 1 := by norm_num

private lemma extend_floor_apply_eStar (a : Fin ϱ)
    (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) :
    Function.extend Subtype.val v 0 (.inr (.inr a)) = 0 := by
  rw [Function.extend_val_apply' (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) (by simp),
    Pi.zero_apply]

private lemma extend_floor_apply_e (a : Fin ϱ)
    (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) :
    Function.extend Subtype.val v 0 (.inl a) = 0 := by
  rw [Function.extend_val_apply' (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) (by simp),
    Pi.zero_apply]

variable [Fintype μ] [DecidableEq μ] {T : Matrix μ μ ℂ}

/-- Parametrization `(v, r) ↦ ν_a(v, r i)` of the floor Heisenberg group on floor `a : Fin ϱ`
over `ℂ`, using `τ = 1 / 2` and `β = r i`. -/
noncomputable def floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    unitaryGroupOf (splitGram ϱ T) :=
  floorHeisenbergElement hT inv_two_add_star_inv_two a
    (v := Function.extend Subtype.val p.1 0) (extend_floor_apply_eStar a p.1)
    (β := (p.2 : ℂ) * Complex.I) (by simp)

/-- Unfolding lemma for `TauCeti.floorHeisenbergParam`. -/
theorem floorHeisenbergParam_def (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    floorHeisenbergParam hT a p =
      floorHeisenbergElement hT (by norm_num : (2 : ℂ)⁻¹ + star (2 : ℂ)⁻¹ = 1) a
        (v := Function.extend Subtype.val p.1 0)
        (by rw [Function.extend_val_apply' (by simp), Pi.zero_apply])
        (β := (p.2 : ℂ) * Complex.I) (by simp) := (rfl)

/-- The floor Heisenberg element at `(0, 0)` is the identity `1`. -/
@[simp]
theorem floorHeisenbergParam_zero (hT : T.IsHermitian) (a : Fin ϱ) :
    floorHeisenbergParam hT a 0 = 1 := by
  simp [floorHeisenbergParam, Function.extend_zero]

/-- Action of `TauCeti.floorHeisenbergParam` on the dual basis vector `e*_a`. -/
theorem floorHeisenbergParam_mulVec_single_eStar (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    ((floorHeisenbergParam hT a p : GL (SplitIndex ϱ μ) ℂ) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) ℂ) *ᵥ Pi.single (.inr (.inr a)) 1 =
      Pi.single (.inr (.inr a)) 1 + Function.extend Subtype.val p.1 0 +
        ((p.2 : ℂ) * Complex.I -
          (2 : ℂ)⁻¹ * (star (Function.extend Subtype.val p.1 0) ⬝ᵥ
            splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0)) • Pi.single (.inl a) 1 := by
  rw [floorHeisenbergParam, floorHeisenbergElement_mulVec_single_eStar,
    extend_floor_apply_e a p.1, star_zero, sub_zero]

/-- Group law for `TauCeti.floorHeisenbergParam`: multiplying `(v, r)` and `(w, s)` gives
`(v + w, r + s + Im(h(w, v)))`. -/
theorem floorHeisenbergParam_mul (hT : T.IsHermitian) (a : Fin ϱ)
    (p q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    floorHeisenbergParam hT a p * floorHeisenbergParam hT a q =
      floorHeisenbergParam hT a
        (p.1 + q.1,
          p.2 + q.2 +
            (star (Function.extend Subtype.val q.1 0) ⬝ᵥ
              splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0).im) := by
  rw [floorHeisenbergParam, floorHeisenbergParam, floorHeisenbergElement_mul_floorHeisenbergElement]
  have hext : Function.extend Subtype.val p.1 0 + Function.extend Subtype.val q.1 0 =
      Function.extend Subtype.val (p.1 + q.1) 0 := by
    rw [← Function.extend_add, zero_add]
  have him (z : ℂ) : (2 : ℂ)⁻¹ * z - star ((2 : ℂ)⁻¹ * z) = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  exact floorHeisenbergElement_congr hT inv_two_add_star_inv_two a _ _ _ _ hext
    (by simp only [him, Complex.ofReal_add, add_mul])

/-- Inversion of a floor Heisenberg element negates both parameters `(v, r)`. -/
@[simp]
theorem floorHeisenbergParam_inv (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    (floorHeisenbergParam hT a p)⁻¹ = floorHeisenbergParam hT a (-p) := by
  rw [floorHeisenbergParam, floorHeisenbergElement_inv]
  have hreal : star (star (Function.extend Subtype.val p.1 0) ⬝ᵥ
      splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0) =
      star (Function.extend Subtype.val p.1 0) ⬝ᵥ
        splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0 :=
    (isHermitian_splitGram hT).star_dotProduct_mulVec_comm _ _
  have hstar_half : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
  have hneg : -Function.extend Subtype.val p.1 0 =
      Function.extend Subtype.val (-p.1) (0 : SplitIndex ϱ μ → ℂ) := by
    rw [← Function.extend_neg, neg_zero]
  exact floorHeisenbergElement_congr hT inv_two_add_star_inv_two a _ _ _ _ hneg
    (by simp only [Prod.snd_neg, Complex.ofReal_neg, neg_mul, star_mul', hstar_half, hreal,
      sub_self, add_zero])

/-- The floor Heisenberg parametrization `TauCeti.floorHeisenbergParam` is injective. -/
theorem floorHeisenbergParam_injective (hT : T.IsHermitian) (a : Fin ϱ) :
    Function.Injective (floorHeisenbergParam hT a) := by
  intro p q hpq
  rw [floorHeisenbergParam, floorHeisenbergParam, floorHeisenbergElement_inj hT _ a _ _
    (extend_floor_apply_e a p.1) (extend_floor_apply_e a q.1)] at hpq
  rcases hpq with ⟨hv, hβ⟩
  refine Prod.ext (Function.extend_injective Subtype.val_injective (0 : SplitIndex ϱ μ → ℂ) hv) ?_
  have h := congrArg Complex.im hβ
  simpa only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero] using h

/-- Two floor Heisenberg parameters yield the same unitary element if and only if they are equal. -/
@[simp]
theorem floorHeisenbergParam_inj (hT : T.IsHermitian) (a : Fin ϱ)
    {p q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ} :
    floorHeisenbergParam hT a p = floorHeisenbergParam hT a q ↔ p = q :=
  (floorHeisenbergParam_injective hT a).eq_iff

/-- The floor Heisenberg parametrization `TauCeti.floorHeisenbergParam` is continuous. -/
@[fun_prop]
theorem continuous_floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ) :
    Continuous (floorHeisenbergParam hT a) := by
  have h_ext : Continuous (fun v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ ↦
      Function.extend Subtype.val v 0) :=
    Function.ExtendByZero.continuous_linearMap ℂ
      (Subtype.val : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → _)
  have h_mat : Continuous fun p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ ↦
      ((floorHeisenbergParam hT a p : GL (SplitIndex ϱ μ) ℂ) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) ℂ) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [floorHeisenbergParam, floorHeisenbergElement_apply]
    by_cases hj : j = .inr (.inr a) <;> by_cases hi : i = .inl a <;>
      simp only [hj, hi, ↓reduceIte] <;> fun_prop
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (Units.continuous_iff.2 ⟨h_mat, ?_⟩)
  refine (h_mat.comp continuous_neg).congr fun p ↦ ?_
  simp only [Function.comp_apply, ← floorHeisenbergParam_inv, Subgroup.coe_inv]

/-- The floor Heisenberg parametrization is a measurable embedding. -/
theorem measurableEmbedding_floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ) :
    MeasurableEmbedding (floorHeisenbergParam hT a) :=
  (continuous_floorHeisenbergParam hT a).measurableEmbedding (floorHeisenbergParam_injective hT a)

/-- The floor Heisenberg measure on `unitaryGroupOf (splitGram ϱ T)` at floor `a : Fin ϱ`,
defined as the pushforward of Lebesgue measure under `TauCeti.floorHeisenbergParam`. -/
noncomputable def floorHeisenbergMeasure (hT : T.IsHermitian) (a : Fin ϱ) :
    Measure (unitaryGroupOf (splitGram ϱ T)) :=
  volume.map (floorHeisenbergParam hT a)

/-- Unfolding lemma for `TauCeti.floorHeisenbergMeasure`. -/
theorem floorHeisenbergMeasure_def (hT : T.IsHermitian) (a : Fin ϱ) :
    floorHeisenbergMeasure hT a = volume.map (floorHeisenbergParam hT a) := (rfl)

/-- The floor Heisenberg measure is invariant under inversion. -/
instance isInvInvariant_floorHeisenbergMeasure (hT : T.IsHermitian) (a : Fin ϱ) :
    (floorHeisenbergMeasure hT a).IsInvInvariant where
  inv_eq_self := by
    have h_comm : Inv.inv ∘ floorHeisenbergParam hT a = floorHeisenbergParam hT a ∘ Neg.neg :=
      funext fun p ↦ floorHeisenbergParam_inv hT a p
    have h_neg : Measure.map
        (Neg.neg : (({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) → _)
        volume = volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.IsAddHaarMeasure.isNegInvariant_of_regular _).neg_eq_self
    rw [floorHeisenbergMeasure, Measure.inv,
      Measure.map_map measurable_inv (continuous_floorHeisenbergParam hT a).measurable, h_comm,
      ← Measure.map_map (continuous_floorHeisenbergParam hT a).measurable measurable_neg, h_neg]

/-- The floor Heisenberg measure is σ-finite (hence s-finite). -/
instance sigmaFinite_floorHeisenbergMeasure (hT : T.IsHermitian) (a : Fin ϱ) :
    SigmaFinite (floorHeisenbergMeasure hT a) :=
  (measurableEmbedding_floorHeisenbergParam hT a).sigmaFinite_map

/-- Right translation invariance of `TauCeti.floorHeisenbergMeasure` by any floor Heisenberg
element `TauCeti.floorHeisenbergParam hT a q`. -/
theorem floorHeisenbergMeasure_mconv_dirac_param (hT : T.IsHermitian) (a : Fin ϱ)
    (q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    floorHeisenbergMeasure hT a ∗ₘ dirac (floorHeisenbergParam hT a q) =
      floorHeisenbergMeasure hT a := by
  let shear : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) → ℝ := fun v ↦
    q.2 + (star (Function.extend Subtype.val q.1 0) ⬝ᵥ
      splitGram ϱ T *ᵥ Function.extend Subtype.val v 0).im
  have h_ext : Continuous (fun v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ ↦
      Function.extend Subtype.val v 0) :=
    Function.ExtendByZero.continuous_linearMap ℂ
      (Subtype.val : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → _)
  have hshear : Measurable shear := by unfold shear; fun_prop
  have hmp : MeasurePreserving (fun p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ ↦
      (p.1 + q.1, p.2 + shear p.1)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_skew_add_right volume volume q.1 hshear
  have hcomp : ((· * floorHeisenbergParam hT a q) ∘ floorHeisenbergParam hT a) =
      floorHeisenbergParam hT a ∘ fun p ↦ (p.1 + q.1, p.2 + shear p.1) := by
    funext ⟨v, r⟩
    simp only [Function.comp_apply, floorHeisenbergParam_mul, shear, add_assoc]
  rw [mconv_dirac, floorHeisenbergMeasure,
    Measure.map_map (measurable_mul_const _) (continuous_floorHeisenbergParam hT a).measurable,
    hcomp, ← Measure.map_map (continuous_floorHeisenbergParam hT a).measurable hmp.measurable,
    hmp.map_eq]

/-- Left translation invariance of `TauCeti.floorHeisenbergMeasure` by any floor Heisenberg
element `TauCeti.floorHeisenbergParam hT a q`. -/
theorem dirac_mconv_floorHeisenbergMeasure_param (hT : T.IsHermitian) (a : Fin ϱ)
    (q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    dirac (floorHeisenbergParam hT a q) ∗ₘ floorHeisenbergMeasure hT a =
      floorHeisenbergMeasure hT a := by
  have h := congrArg Measure.inv (floorHeisenbergMeasure_mconv_dirac_param hT a (-q))
  rw [Measure.inv_mconv, Measure.inv_eq_self (μ := floorHeisenbergMeasure hT a), Measure.inv,
    Measure.map_dirac' measurable_inv, floorHeisenbergParam_inv, neg_neg] at h
  exact h

end FloorHeisenberg

section FloorUnipotent

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ}

/-- Every element in the image of `TauCeti.floorHeisenbergParam` lies in the floor unipotent
group `TauCeti.floorUnipotent ϱ T a`. -/
theorem floorHeisenbergParam_mem_floorUnipotent (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    floorHeisenbergParam hT a p ∈ floorUnipotent ϱ T a := by
  refine floorHeisenbergElement_mem_floorUnipotent hT inv_two_add_star_inv_two a
    (v := Function.extend Subtype.val p.1 0) (extend_floor_apply_eStar a p.1) ?_ (by simp)
  intro i hi
  have hlt : ¬ a + 1 ≤ splitFloor i := not_le.mpr
    ((splitFloor_lt_iff_besselFloor_lt (Nat.succ_le_of_lt a.isLt) i).mpr (Nat.lt_succ_of_lt hi))
  rw [Function.extend_val_apply' (p := fun i : BesselIndex ϱ κ ↦ a + 1 ≤ splitFloor i) hlt,
    Pi.zero_apply]

/-- Over `ℂ`, the floor unipotent group `TauCeti.floorUnipotent ϱ T a` is precisely the image
of `TauCeti.floorHeisenbergParam hT a`. -/
theorem mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ)
    {u : unitaryGroupOf (splitGram ϱ T)} :
    u ∈ floorUnipotent ϱ T a ↔ ∃ p, u = floorHeisenbergParam hT a p := by
  constructor
  · intro hu
    obtain ⟨v, hv, β, hβ, rfl⟩ :=
      (mem_floorUnipotent_iff_exists_eq_floorHeisenbergElement (a := a) hT
        inv_two_add_star_inv_two).mp hu
    have hre : β.re = 0 := by
      have h := congrArg Complex.re hβ
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
      linarith
    have hv_eq : v = Function.extend Subtype.val
        (fun i : {i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} ↦ v i.val) 0 := by
      ext i
      by_cases hi : a + 1 ≤ splitFloor i
      · rw [Function.extend_val_apply (p := fun i : BesselIndex ϱ κ ↦ a + 1 ≤ splitFloor i) hi]
      · rw [Function.extend_val_apply' (p := fun i : BesselIndex ϱ κ ↦ a + 1 ≤ splitFloor i) hi,
          Pi.zero_apply]
        have hbf : besselFloor i ≤ a := Nat.lt_succ_iff.mp <|
          (splitFloor_lt_iff_besselFloor_lt (Nat.succ_le_of_lt a.isLt) i).mp (not_le.mp hi)
        exact hv i hbf
    have hβ_eq : β = (β.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    refine ⟨(fun i ↦ v i.val, β.im), ?_⟩
    exact floorHeisenbergElement_congr hT inv_two_add_star_inv_two a _ _ _ _ hv_eq hβ_eq
  · rintro ⟨p, rfl⟩
    exact floorHeisenbergParam_mem_floorUnipotent hT a p

/-- The floor Heisenberg measure is supported on `TauCeti.floorUnipotent ϱ T a`. -/
theorem ae_floorHeisenbergMeasure_mem_floorUnipotent (hT : T.IsHermitian) (a : Fin ϱ) :
    ∀ᵐ u ∂floorHeisenbergMeasure hT a, u ∈ floorUnipotent ϱ T a := by
  have hrange : (floorUnipotent ϱ T a : Set (unitaryGroupOf (splitGram ϱ T))) =
      Set.range (floorHeisenbergParam hT a) := by
    ext u
    exact (mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam hT a).trans
      ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩⟩
  have hmem : ∀ᵐ u ∂floorHeisenbergMeasure hT a, u ∈ Set.range (floorHeisenbergParam hT a) := by
    rw [floorHeisenbergMeasure]
    exact ae_map_mem_range
      (measurableEmbedding_floorHeisenbergParam hT a).measurableSet_range
      (continuous_floorHeisenbergParam hT a).aemeasurable
  simpa only [← SetLike.mem_coe, hrange] using hmem

/-- The complement of `TauCeti.floorUnipotent ϱ T a` has zero floor Heisenberg measure. -/
@[simp]
theorem floorHeisenbergMeasure_compl_floorUnipotent (hT : T.IsHermitian) (a : Fin ϱ) :
    floorHeisenbergMeasure hT a (floorUnipotent ϱ T a : Set _)ᶜ = 0 :=
  ae_iff.mp (ae_floorHeisenbergMeasure_mem_floorUnipotent hT a)

/-- Right translation invariance of `TauCeti.floorHeisenbergMeasure` under
`TauCeti.floorUnipotent ϱ T a`. -/
theorem floorHeisenbergMeasure_mconv_dirac (hT : T.IsHermitian) (a : Fin ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorUnipotent ϱ T a) :
    floorHeisenbergMeasure hT a ∗ₘ dirac s = floorHeisenbergMeasure hT a := by
  obtain ⟨q, rfl⟩ := (mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam hT a).1 hs
  exact floorHeisenbergMeasure_mconv_dirac_param hT a q

/-- Left translation invariance of `TauCeti.floorHeisenbergMeasure` under
`TauCeti.floorUnipotent ϱ T a`. -/
theorem dirac_mconv_floorHeisenbergMeasure (hT : T.IsHermitian) (a : Fin ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorUnipotent ϱ T a) :
    dirac s ∗ₘ floorHeisenbergMeasure hT a = floorHeisenbergMeasure hT a := by
  obtain ⟨q, rfl⟩ := (mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam hT a).1 hs
  exact dirac_mconv_floorHeisenbergMeasure_param hT a q

/-- Conjugation of `TauCeti.floorHeisenbergParam hT a` by an element `s ∈ H_{a+1}` applies the
`(a + 1 ≤ splitFloor ·)` block of `s` to the vector coordinate and fixes the real coordinate. -/
theorem mul_floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T (a + 1))
    (p : ({i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    s * floorHeisenbergParam hT a p =
      floorHeisenbergParam hT a
        (((s : GL (BesselIndex ϱ κ) ℂ) : Matrix _ _ ℂ).toBlock (a + 1 ≤ splitFloor ·)
          (a + 1 ≤ splitFloor ·) *ᵥ p.1, p.2) * s := by
  have hs_ea : ((s : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
      Pi.single (Sum.inl a : BesselIndex ϱ κ) 1 = Pi.single (Sum.inl a : BesselIndex ϱ κ) 1 :=
    Matrix.mulVec_single_one_eq_single_one_iff.2 fun i ↦
      (mem_floorFixingSubgroup ϱ T).1 hs i (.inl a) (by simp)
  have hs_vec : ((s : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
      Function.extend Subtype.val p.1 0 =
      Function.extend Subtype.val
        (((s : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).toBlock
          (a + 1 ≤ splitFloor ·) (a + 1 ≤ splitFloor ·) *ᵥ p.1) 0 := by
    ext i
    rw [Matrix.mulVec_extend_zero Subtype.val_injective]
    by_cases hi : a + 1 ≤ splitFloor i
    · rw [Function.extend_val_apply (p := fun k : BesselIndex ϱ κ ↦ a + 1 ≤ splitFloor k) hi]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.submatrix_apply, id_eq]
    · rw [Function.extend_val_apply' (p := fun k : BesselIndex ϱ κ ↦ a + 1 ≤ splitFloor k) hi,
        Pi.zero_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp only [Matrix.submatrix_apply, id_eq]
        rw [apply_eq_zero_of_mem_floorFixingSubgroup_of_not_le hs hi j.property, zero_mul]
  rw [floorHeisenbergParam, mul_floorHeisenbergElement hT inv_two_add_star_inv_two a hs_ea]
  congr 1
  exact floorHeisenbergElement_congr hT inv_two_add_star_inv_two a _ _ _ _ hs_vec rfl

/-- For invertible Hermitian `T` and `s ∈ H_{a+1}`, `dirac s` commutes with
`TauCeti.floorHeisenbergMeasure hT a` under convolution. -/
theorem dirac_mconv_floorHeisenbergMeasure_comm (hT : T.IsHermitian) (hTu : IsUnit T) (a : Fin ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T (a + 1)) :
    dirac s ∗ₘ floorHeisenbergMeasure hT a = floorHeisenbergMeasure hT a ∗ₘ dirac s := by
  let M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ := (s : GL (BesselIndex ϱ κ) ℂ)
  let B := M.toBlock (a + 1 ≤ splitFloor ·) (a + 1 ≤ splitFloor ·)
  have hout : M.toBlock (¬ a + 1 ≤ splitFloor ·) (¬ a + 1 ≤ splitFloor ·) = 1 := by
    ext i j
    have hj : besselFloor j.val < a + 1 :=
      (splitFloor_lt_iff_besselFloor_lt (Nat.succ_le_of_lt a.isLt) j.val).1 (not_le.1 j.property)
    simpa [M, Matrix.toBlock_apply, Matrix.one_apply, Subtype.ext_iff] using
      (mem_floorFixingSubgroup ϱ T).1 hs i.val j.val hj
  have hdet : M.det = B.det := by
    rw [M.twoBlockTriangular_det (a + 1 ≤ splitFloor ·)
      (fun _ hi _ hj ↦ apply_eq_zero_of_mem_floorFixingSubgroup_of_not_le hs hi hj),
      hout, Matrix.det_one, mul_one]
  have hnorm : ‖B.det‖ = 1 := by
    rw [← hdet]
    exact norm_det_eq_one_of_mem_unitaryGroupOf (isUnit_splitGram ϱ hTu) s.property
  have hBdet : B.det ≠ 0 := by
    intro h0
    simp [h0] at hnorm
  have hmp : MeasurePreserving (B *ᵥ ·) volume volume := by
    refine ⟨(continuous_const.matrix_mulVec continuous_id).measurable, ?_⟩
    rw [map_mulVec_addHaar_eq_smul hBdet, hnorm]
    simp
  have hprod : MeasurePreserving (Prod.map (B *ᵥ ·) (id : ℝ → ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact hmp.prod (MeasurePreserving.id volume)
  rw [dirac_mconv, mconv_dirac, floorHeisenbergMeasure,
    Measure.map_map (measurable_const_mul s) (continuous_floorHeisenbergParam hT a).measurable,
    Measure.map_map (measurable_mul_const s) (continuous_floorHeisenbergParam hT a).measurable]
  have hcomm : ((s * ·) ∘ floorHeisenbergParam hT a) =
      ((· * s) ∘ floorHeisenbergParam hT a) ∘ Prod.map (B *ᵥ ·) id := by
    funext ⟨v, r⟩
    exact mul_floorHeisenbergParam hT a hs (v, r)
  rw [hcomm, ← Measure.map_map
    ((measurable_mul_const s).comp (continuous_floorHeisenbergParam hT a).measurable)
    hprod.measurable, hprod.map_eq]

end FloorUnipotent

end TauCeti
