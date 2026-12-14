/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.Topology.MetricSpace.Polish.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Floor Heisenberg measures and inversion invariance over `ℂ`

Let `T` be a Hermitian matrix on a finite index set `μ` over `ℂ`, and let
`G_T = Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)` be the unitary group of the split Hermitian
form `h(v, w) = star v ⬝ᵥ splitGram ϱ T *ᵥ w` on `TauCeti.SplitIndex ϱ μ`. For a floor `a : Fin ϱ`,
the floor Heisenberg elements `ν_a(v, r i)` (`TauCeti.floorHeisenbergElement` with `τ = 1 / 2`,
`v` supported on floors above `a`, and `r ∈ ℝ`) parametrize the floor unipotent group `𝒩_a` by
`({i // a + 1 ≤ splitFloor i} → ℂ) × ℝ`. Pushing forward Lebesgue measure gives the floor
Heisenberg measure `TauCeti.floorHeisenbergMeasure`.

This file constructs the floor Heisenberg parametrization and measure over `ℂ`, and proves that
`TauCeti.floorHeisenbergMeasure` is invariant under inversion.

## Main definitions

* `TauCeti.floorHeisenbergParam`: the parametrization `(v, r) ↦ ν_a(v, r i)` of the floor
  Heisenberg group.
* `TauCeti.floorHeisenbergMeasure`: the pushforward of Lebesgue measure under
  `TauCeti.floorHeisenbergParam`.

## Main results

* `TauCeti.continuous_extendAboveFloor`: continuity of `TauCeti.extendAboveFloor`.
* `TauCeti.floorHeisenbergParam_def`, `TauCeti.floorHeisenbergParam_zero`,
  `TauCeti.floorHeisenbergParam_inv`, `TauCeti.floorHeisenbergParam_mulVec_single_eStar`,
  `TauCeti.floorHeisenbergParam_mem_floorUnipotent`,
  `TauCeti.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam`,
  `TauCeti.continuous_floorHeisenbergParam`: basic algebraic, membership, and topological API for
  `TauCeti.floorHeisenbergParam`.
* `TauCeti.floorHeisenbergMeasure_def`, `TauCeti.isInvInvariant_floorHeisenbergMeasure`:
  unfolding and inversion invariance of `TauCeti.floorHeisenbergMeasure`.

## Provenance

The statements and proofs are adapted from [ShortProof], file
`grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean` (the `IsInvInvariant` instance for
`complexPlace.heisenbergMeasure`), generalized to an arbitrary Hermitian middle block `T` on
`SplitIndex ϱ μ`.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87, no. 6.
* [ShortProof]: `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MeasureTheory Measure

namespace TauCeti

@[fun_prop]
theorem continuous_extendAboveFloor {ϱ : ℕ} {μ R : Type*} [Zero R] [TopologicalSpace R]
    (a : Fin ϱ) :
    Continuous (extendAboveFloor (ϱ := ϱ) (μ := μ) (R := R) a) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : a + 1 ≤ splitFloor i
  · simpa only [extendAboveFloor_apply_of_le a _ hi] using
      (continuous_apply (⟨i, hi⟩ : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i}))
  · simpa only [extendAboveFloor_apply_of_lt a _ (not_le.mp hi)] using continuous_const

/-! ### Floor Heisenberg parametrization and measure over `ℂ` -/

section FloorHeisenberg

variable {ϱ : ℕ} {μ : Type*} [Fintype μ] [DecidableEq μ] {T : Matrix μ μ ℂ}

/-- Parametrization `(v, r) ↦ ν_a(v, r i)` of the floor Heisenberg group on floor `a : Fin ϱ`
over `ℂ`, using `τ = 1 / 2` and `β = r i`. -/
noncomputable def floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    unitaryGroupOf (splitGram ϱ T) :=
  floorHeisenbergElement hT (by norm_num : (2 : ℂ)⁻¹ + star (2 : ℂ)⁻¹ = 1) a
    (v := extendAboveFloor a p.1) (extendAboveFloor_apply_of_lt a p.1 (by simp))
    (β := (p.2 : ℂ) * Complex.I) (by simp)

/-- Unfolding lemma for `TauCeti.floorHeisenbergParam`. -/
theorem floorHeisenbergParam_def (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    floorHeisenbergParam hT a p =
      floorHeisenbergElement hT (by norm_num : (2 : ℂ)⁻¹ + star (2 : ℂ)⁻¹ = 1) a
        (v := extendAboveFloor a p.1) (extendAboveFloor_apply_of_lt a p.1 (by simp))
        (β := (p.2 : ℂ) * Complex.I) (by simp) := (rfl)

/-- The floor Heisenberg element at `(0, 0)` is the identity `1`. -/
@[simp]
theorem floorHeisenbergParam_zero (hT : T.IsHermitian) (a : Fin ϱ) :
    floorHeisenbergParam hT a 0 = 1 := by
  simp [floorHeisenbergParam]

/-- Action of `TauCeti.floorHeisenbergParam` on the dual basis vector `e*_a`. -/
theorem floorHeisenbergParam_mulVec_single_eStar (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    ((floorHeisenbergParam hT a p : GL (SplitIndex ϱ μ) ℂ) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) ℂ) *ᵥ Pi.single (.inr (.inr a)) 1 =
      Pi.single (.inr (.inr a)) 1 + extendAboveFloor a p.1 +
        ((p.2 : ℂ) * Complex.I -
          (2 : ℂ)⁻¹ * (star (extendAboveFloor a p.1) ⬝ᵥ
            splitGram ϱ T *ᵥ extendAboveFloor a p.1)) • Pi.single (.inl a) 1 := by
  rw [floorHeisenbergParam, floorHeisenbergElement_mulVec_single_eStar,
    extendAboveFloor_apply_of_lt a p.1 (by simp), star_zero, sub_zero]

/-- Inversion of a floor Heisenberg element negates both parameters `(v, r)`. -/
@[simp]
theorem floorHeisenbergParam_inv (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    (floorHeisenbergParam hT a p)⁻¹ = floorHeisenbergParam hT a (-p) := by
  rw [floorHeisenbergParam, floorHeisenbergElement_inv]
  have hreal : star (star (extendAboveFloor a p.1) ⬝ᵥ
      splitGram ϱ T *ᵥ extendAboveFloor a p.1) =
      star (extendAboveFloor a p.1) ⬝ᵥ splitGram ϱ T *ᵥ extendAboveFloor a p.1 :=
    (isHermitian_splitGram hT).star_dotProduct_mulVec_comm _ _
  have hstar_half : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
  ext i j
  simp only [floorHeisenbergParam, floorHeisenbergElement_apply, Prod.fst_neg, Prod.snd_neg,
    extendAboveFloor_neg, Complex.ofReal_neg, neg_mul, star_mul', hstar_half, hreal, sub_self,
    add_zero]

@[fun_prop]
theorem continuous_floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ) :
    Continuous (floorHeisenbergParam hT a) := by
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

end FloorHeisenberg

section FloorUnipotent

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ}

/-- Every element in the image of `TauCeti.floorHeisenbergParam` lies in the floor unipotent
group `TauCeti.floorUnipotent ϱ T a`. -/
theorem floorHeisenbergParam_mem_floorUnipotent (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    floorHeisenbergParam hT a p ∈ floorUnipotent ϱ T a := by
  refine floorHeisenbergElement_mem_floorUnipotent hT
    (by norm_num : (2 : ℂ)⁻¹ + star (2 : ℂ)⁻¹ = 1) a
    (v := extendAboveFloor a p.1) (extendAboveFloor_apply_of_lt a p.1 (by simp)) ?_ (by simp)
  intro i hi
  exact extendAboveFloor_apply_of_lt a p.1
    ((splitFloor_lt_iff_besselFloor_lt (Nat.succ_le_of_lt a.isLt) i).mpr (Nat.lt_succ_of_lt hi))

/-- Over `ℂ`, the floor unipotent group `TauCeti.floorUnipotent ϱ T a` is precisely the image
of `TauCeti.floorHeisenbergParam hT a`. -/
theorem mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ)
    {u : unitaryGroupOf (splitGram ϱ T)} :
    u ∈ floorUnipotent ϱ T a ↔ ∃ p, u = floorHeisenbergParam hT a p := by
  constructor
  · intro hu
    obtain ⟨v, hv, β, hβ, rfl⟩ :=
      (mem_floorUnipotent_iff_exists_eq_floorHeisenbergElement (a := a) hT
        (by norm_num : (2 : ℂ)⁻¹ + star (2 : ℂ)⁻¹ = 1)).mp hu
    have hre : β.re = 0 := by
      have h := congrArg Complex.re hβ
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
      linarith
    have hv_eq : v = extendAboveFloor a (fun i ↦ v i.val) := by
      ext i
      by_cases hi : a + 1 ≤ splitFloor i
      · simp [hi]
      · rw [extendAboveFloor_apply_of_lt a _ (not_le.mp hi)]
        have hbf : besselFloor i ≤ a := Nat.lt_succ_iff.mp <|
          (splitFloor_lt_iff_besselFloor_lt (Nat.succ_le_of_lt a.isLt) i).mp (not_le.mp hi)
        exact hv i hbf
    have hβ_eq : β = (β.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    refine ⟨(fun i ↦ v i.val, β.im), ?_⟩
    ext i j
    simp only [floorHeisenbergParam, floorHeisenbergElement_apply]
    simp only [← hv_eq, ← hβ_eq]
  · rintro ⟨p, rfl⟩
    exact floorHeisenbergParam_mem_floorUnipotent hT a p

end FloorUnipotent

end TauCeti
