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
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Complex
public import TauCeti.Topology.MetricSpace.Polish.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.Logic.Function.Extend
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.Algebra.Module.ExtendByZero
import TauCeti.Topology.Algebra.Star.SkewAdjoint

/-!
# Floor Heisenberg measures and invariance at a place

Let `P : TauCeti.HermitianPlace A` be a place with trace-one element `P.τ` and skew-adjoint Haar
measure `P.ν`, let `T` be a Hermitian matrix on a finite index set `μ` over `A`, and let
`G_T = Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)` be the unitary group of the split Hermitian
form `h(v, w) = star v ⬝ᵥ splitGram ϱ T *ᵥ w` on `TauCeti.SplitIndex ϱ μ`. For a floor `a : Fin ϱ`,
the floor Heisenberg elements `ν_a(v, β)` (`TauCeti.floorHeisenbergElement` with `τ = P.τ`,
`v` supported on floors above `a`, and `β ∈ skewAdjoint A`) parametrize the floor Heisenberg group
by `({i // a + 1 ≤ splitFloor i} → A) × skewAdjoint A`
(`TauCeti.HermitianPlace.floorHeisenbergParam`); when `μ = κ ⊕ Unit`, this parametrization is onto
the floor unipotent group `TauCeti.floorUnipotent ϱ T a`
(`TauCeti.HermitianPlace.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam`). Pushing forward
`volume.prod P.ν` gives the floor Heisenberg measure
`TauCeti.HermitianPlace.floorHeisenbergMeasure`.

Over `ℂ`, specializing `P = TauCeti.HermitianPlace.complex` recovers the real-coordinate
parametrization `TauCeti.floorHeisenbergParam` (`(v, r) ↦ ν_a(v, r i)`) and measure
`TauCeti.floorHeisenbergMeasure` (`Matrix.IsHermitian.floorHeisenbergMeasure_eq_complex`).

This file proves two-sided translation invariance of `TauCeti.HermitianPlace.floorHeisenbergMeasure`
(unconditionally for arbitrary finite `μ` on parametrized elements, and for all elements of
`TauCeti.floorUnipotent ϱ T a` when `μ = κ ⊕ Unit`), proves that elements of `H_{a+1}` commute with
it under convolution when `μ = κ ⊕ Unit` and `IsUnit T`, and derives the corresponding results for
`TauCeti.floorHeisenbergMeasure` over `ℂ` (together with inversion invariance and σ-finiteness).

## Main definitions

* `TauCeti.HermitianPlace.floorHeisenbergParam`: the parametrization `(v, β) ↦ ν_a(v, β)` of the
  floor Heisenberg group at a place `P`.
* `TauCeti.HermitianPlace.floorHeisenbergMeasure`: the pushforward of `volume.prod P.ν` under
  `TauCeti.HermitianPlace.floorHeisenbergParam`.
* `TauCeti.floorHeisenbergParam`: the real-coordinate parametrization `(v, r) ↦ ν_a(v, r i)` over
  `ℂ`.
* `TauCeti.floorHeisenbergMeasure`: the pushforward of Lebesgue measure under
  `TauCeti.floorHeisenbergParam`.

## Main results

* `TauCeti.HermitianPlace.floorHeisenbergParam_def`,
  `TauCeti.HermitianPlace.floorHeisenbergParam_mul`,
  `TauCeti.HermitianPlace.floorHeisenbergParam_inv`,
  `TauCeti.HermitianPlace.continuous_floorHeisenbergParam`,
  `TauCeti.HermitianPlace.floorHeisenbergParam_mem_floorUnipotent`,
  `TauCeti.HermitianPlace.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam`,
  `TauCeti.HermitianPlace.mul_floorHeisenbergParam`: algebraic, continuity, membership, and
  `H_{a+1}`-conjugation API at a place `P`.
* `TauCeti.HermitianPlace.floorHeisenbergMeasure_def`,
  `TauCeti.HermitianPlace.sFinite_floorHeisenbergMeasure`,
  `TauCeti.HermitianPlace.floorHeisenbergMeasure_mconv_dirac_param`,
  `TauCeti.HermitianPlace.dirac_mconv_floorHeisenbergMeasure_param`,
  `TauCeti.HermitianPlace.floorHeisenbergMeasure_mconv_dirac`,
  `TauCeti.HermitianPlace.dirac_mconv_floorHeisenbergMeasure`,
  `TauCeti.HermitianPlace.dirac_mconv_floorHeisenbergMeasure_comm`: unfolding, s-finiteness,
  unconditional two-sided translation invariance (arbitrary `μ` for parametrized elements,
  `μ = κ ⊕ Unit` for `TauCeti.floorUnipotent`), and `H_{a+1}`-conjugation commutation (for
  `μ = κ ⊕ Unit` and `IsUnit T`) at a place `P`.
* `TauCeti.floorHeisenbergParam_def`, `TauCeti.floorHeisenbergParam_zero`,
  `TauCeti.floorHeisenbergParam_mul`, `TauCeti.floorHeisenbergParam_inv`,
  `TauCeti.floorHeisenbergParam_injective`, `TauCeti.floorHeisenbergParam_inj`,
  `TauCeti.floorHeisenbergParam_mulVec_single_eStar`,
  `TauCeti.floorHeisenbergParam_mem_floorUnipotent`,
  `TauCeti.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam`,
  `Matrix.IsHermitian.mul_floorHeisenbergParam`,
  `TauCeti.continuous_floorHeisenbergParam`,
  `TauCeti.measurableEmbedding_floorHeisenbergParam`: complex-place parametrization API.
* `TauCeti.floorHeisenbergMeasure_def`, `Matrix.IsHermitian.floorHeisenbergMeasure_eq_complex`,
  `Matrix.IsHermitian.sigmaFinite_floorHeisenbergMeasure`,
  `TauCeti.isInvInvariant_floorHeisenbergMeasure`,
  `Matrix.IsHermitian.floorHeisenbergMeasure_mconv_dirac_param`,
  `Matrix.IsHermitian.dirac_mconv_floorHeisenbergMeasure_param`,
  `Matrix.IsHermitian.floorHeisenbergMeasure_mconv_dirac`,
  `Matrix.IsHermitian.dirac_mconv_floorHeisenbergMeasure`,
  `Matrix.IsHermitian.dirac_mconv_floorHeisenbergMeasure_comm`,
  `TauCeti.ae_floorHeisenbergMeasure_mem_floorUnipotent`,
  `TauCeti.floorHeisenbergMeasure_compl_floorUnipotent`: complex-place measure API, with
  `H_{a+1}`-conjugation commutation qualified by `μ = κ ⊕ Unit` and `IsUnit T`.

## Provenance

The statements and proofs are adapted from [ShortProof], files
`grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean` (the `IsInvInvariant` instance for
`complexPlace.heisenbergMeasure`) and `grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`
(`New.Floors.FloorGroups.mul_heisenbergElem`, `New.Floors.heisenbergMeasure_mconv_dirac`,
`New.Floors.dirac_mconv_heisenbergMeasure_comm`), generalized to an arbitrary Hermitian middle block
`T` on `SplitIndex ϱ μ` (with `μ = κ ⊕ Unit` for `floorUnipotent` and `floorFixingSubgroup`, and
`IsUnit T` for `H_{a+1}`-conjugation commutation).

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

/-! ### Floor Heisenberg parametrization and measure at a place -/

namespace HermitianPlace

section Param

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {ϱ : ℕ} {μ : Type*}
  [Fintype μ] [DecidableEq μ] {T : Matrix μ μ A}

/-- Parametrization `(v, β) ↦ ν_a(v, β)` of the floor Heisenberg group on floor `a : Fin ϱ` at a
place `P : HermitianPlace A`, using `τ = P.τ`. -/
noncomputable def floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    unitaryGroupOf (splitGram ϱ T) :=
  floorHeisenbergElement hT P.τ_add_star a
    (v := Function.extend Subtype.val p.1 0)
    (by rw [Function.extend_val_apply' (by simp), Pi.zero_apply])
    (β := (p.2 : A)) (skewAdjoint.mem_iff.1 p.2.property)

/-- Unfolding lemma for `TauCeti.HermitianPlace.floorHeisenbergParam`. -/
theorem floorHeisenbergParam_def (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    P.floorHeisenbergParam hT a p =
      floorHeisenbergElement hT P.τ_add_star a
        (v := Function.extend Subtype.val p.1 0)
        (by rw [Function.extend_val_apply' (by simp), Pi.zero_apply])
        (β := (p.2 : A)) (skewAdjoint.mem_iff.1 p.2.property) := (rfl)

/-- Group law for `TauCeti.HermitianPlace.floorHeisenbergParam`. -/
theorem floorHeisenbergParam_mul (hT : T.IsHermitian) (a : Fin ϱ)
    (p q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    P.floorHeisenbergParam hT a p * P.floorHeisenbergParam hT a q =
      P.floorHeisenbergParam hT a
        (p.1 + q.1,
          p.2 + q.2 +
            ⟨P.τ * (star (Function.extend Subtype.val q.1 0) ⬝ᵥ
                splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0) -
              star (P.τ * (star (Function.extend Subtype.val q.1 0) ⬝ᵥ
                splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0)),
              by rw [skewAdjoint.mem_iff, star_sub, star_star, neg_sub]⟩) := by
  rw [floorHeisenbergParam, floorHeisenbergParam, floorHeisenbergElement_mul_floorHeisenbergElement]
  have hext : Function.extend Subtype.val p.1 0 + Function.extend Subtype.val q.1 0 =
      Function.extend Subtype.val (p.1 + q.1) 0 := by
    rw [← Function.extend_add, zero_add]
  exact floorHeisenbergElement_congr hT P.τ_add_star a _ _ _ _ hext rfl

/-- Inversion formula for `TauCeti.HermitianPlace.floorHeisenbergParam`. -/
theorem floorHeisenbergParam_inv (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    (P.floorHeisenbergParam hT a p)⁻¹ =
      P.floorHeisenbergParam hT a
        (-p.1,
          -p.2 +
            ⟨P.τ * (star (Function.extend Subtype.val p.1 0) ⬝ᵥ
                splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0) -
              star (P.τ * (star (Function.extend Subtype.val p.1 0) ⬝ᵥ
                splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0)),
              by rw [skewAdjoint.mem_iff, star_sub, star_star, neg_sub]⟩) := by
  rw [floorHeisenbergParam, floorHeisenbergElement_inv]
  have hneg : -Function.extend Subtype.val p.1 0 =
      Function.extend Subtype.val (-p.1) (0 : SplitIndex ϱ μ → A) := by
    rw [← Function.extend_neg, neg_zero]
  exact floorHeisenbergElement_congr hT P.τ_add_star a _ _ _ _ hneg rfl

/-- The floor Heisenberg parametrization `TauCeti.HermitianPlace.floorHeisenbergParam` is
continuous. -/
@[fun_prop]
theorem continuous_floorHeisenbergParam [ContinuousStar A] (hT : T.IsHermitian) (a : Fin ϱ) :
    Continuous (P.floorHeisenbergParam hT a) := by
  have h_ext : Continuous (fun v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A ↦
      Function.extend Subtype.val v 0) :=
    Function.ExtendByZero.continuous_linearMap A
      (Subtype.val : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → _)
  have h_mat : Continuous fun p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) ×
        skewAdjoint A ↦
      ((P.floorHeisenbergParam hT a p : GL (SplitIndex ϱ μ) A) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [floorHeisenbergParam, floorHeisenbergElement_apply]
    by_cases hj : j = .inr (.inr a) <;> by_cases hi : i = .inl a <;>
      simp only [hj, hi, ↓reduceIte] <;> fun_prop
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (Units.continuous_iff.2 ⟨h_mat, ?_⟩)
  have h_inv_arg : Continuous fun p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) ×
      skewAdjoint A ↦
      (-p.1,
        -p.2 +
          ⟨P.τ * (star (Function.extend Subtype.val p.1 0) ⬝ᵥ
              splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0) -
            star (P.τ * (star (Function.extend Subtype.val p.1 0) ⬝ᵥ
              splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0)),
            by rw [skewAdjoint.mem_iff, star_sub, star_star, neg_sub]⟩) := by
    refine Continuous.prodMk continuous_fst.neg (continuous_snd.neg.add ?_)
    exact Continuous.subtype_mk (by fun_prop) _
  refine (h_mat.comp h_inv_arg).congr fun p ↦ ?_
  simp only [Function.comp_apply, ← P.floorHeisenbergParam_inv, Subgroup.coe_inv]

/-- The floor Heisenberg measure on `unitaryGroupOf (splitGram ϱ T)` at floor `a : Fin ϱ` and
place `P : HermitianPlace A`, defined as the pushforward of `volume.prod P.ν` under
`TauCeti.HermitianPlace.floorHeisenbergParam`. -/
noncomputable def floorHeisenbergMeasure (hT : T.IsHermitian) (a : Fin ϱ) :
    Measure (unitaryGroupOf (splitGram ϱ T)) :=
  (volume.prod P.ν).map (P.floorHeisenbergParam hT a)

/-- Unfolding lemma for `TauCeti.HermitianPlace.floorHeisenbergMeasure`. -/
theorem floorHeisenbergMeasure_def (hT : T.IsHermitian) (a : Fin ϱ) :
    P.floorHeisenbergMeasure hT a = (volume.prod P.ν).map (P.floorHeisenbergParam hT a) := (rfl)

/-- The floor Heisenberg measure at a place `P` is s-finite. -/
instance sFinite_floorHeisenbergMeasure [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
    [SigmaFinite (volume : Measure A)] (hT : T.IsHermitian) (a : Fin ϱ) :
    SFinite (P.floorHeisenbergMeasure hT a) := by
  unfold floorHeisenbergMeasure
  infer_instance

/-- Right translation invariance of `TauCeti.HermitianPlace.floorHeisenbergMeasure` by any
parametrized floor Heisenberg element `P.floorHeisenbergParam hT a q`. -/
@[simp]
theorem floorHeisenbergMeasure_mconv_dirac_param [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    [SigmaFinite (volume : Measure A)] [(volume : Measure A).IsAddRightInvariant]
    (hT : T.IsHermitian) (a : Fin ϱ)
    (q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    P.floorHeisenbergMeasure hT a ∗ₘ dirac (P.floorHeisenbergParam hT a q) =
      P.floorHeisenbergMeasure hT a := by
  let shear : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) → skewAdjoint A := fun v ↦
    q.2 + ⟨P.τ * (star (Function.extend Subtype.val q.1 0) ⬝ᵥ
        splitGram ϱ T *ᵥ Function.extend Subtype.val v 0) -
      star (P.τ * (star (Function.extend Subtype.val q.1 0) ⬝ᵥ
        splitGram ϱ T *ᵥ Function.extend Subtype.val v 0)),
      by rw [skewAdjoint.mem_iff, star_sub, star_star, neg_sub]⟩
  have h_ext : Continuous (fun v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A ↦
      Function.extend Subtype.val v 0) :=
    Function.ExtendByZero.continuous_linearMap A
      (Subtype.val : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → _)
  have hshear : Measurable shear :=
    (continuous_const.add (Continuous.subtype_mk (by fun_prop) _)).measurable
  have hmp : MeasurePreserving (fun p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) ×
        skewAdjoint A ↦ (p.1 + q.1, p.2 + shear p.1))
      (volume.prod P.ν) (volume.prod P.ν) :=
    measurePreserving_skew_add_right volume P.ν q.1 hshear
  have hcomp : ((· * P.floorHeisenbergParam hT a q) ∘ P.floorHeisenbergParam hT a) =
      P.floorHeisenbergParam hT a ∘ fun p ↦ (p.1 + q.1, p.2 + shear p.1) := by
    funext ⟨v, β⟩
    simp only [Function.comp_apply, P.floorHeisenbergParam_mul, shear, add_assoc]
  rw [mconv_dirac, floorHeisenbergMeasure,
    Measure.map_map (measurable_mul_const _) (P.continuous_floorHeisenbergParam hT a).measurable,
    hcomp, ← Measure.map_map (P.continuous_floorHeisenbergParam hT a).measurable hmp.measurable,
    hmp.map_eq]

/-- Left translation invariance of `TauCeti.HermitianPlace.floorHeisenbergMeasure` by any
parametrized floor Heisenberg element `P.floorHeisenbergParam hT a q`. -/
@[simp]
theorem dirac_mconv_floorHeisenbergMeasure_param [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    [SigmaFinite (volume : Measure A)] [(volume : Measure A).IsAddRightInvariant]
    (hT : T.IsHermitian) (a : Fin ϱ)
    (q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    dirac (P.floorHeisenbergParam hT a q) ∗ₘ P.floorHeisenbergMeasure hT a =
      P.floorHeisenbergMeasure hT a := by
  let shear : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) → skewAdjoint A := fun v ↦
    q.2 + ⟨P.τ * (star (Function.extend Subtype.val v 0) ⬝ᵥ
        splitGram ϱ T *ᵥ Function.extend Subtype.val q.1 0) -
      star (P.τ * (star (Function.extend Subtype.val v 0) ⬝ᵥ
        splitGram ϱ T *ᵥ Function.extend Subtype.val q.1 0)),
      by rw [skewAdjoint.mem_iff, star_sub, star_star, neg_sub]⟩
  have h_ext : Continuous (fun v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A ↦
      Function.extend Subtype.val v 0) :=
    Function.ExtendByZero.continuous_linearMap A
      (Subtype.val : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → _)
  have hshear : Measurable shear :=
    (continuous_const.add (Continuous.subtype_mk (by fun_prop) _)).measurable
  have hmp : MeasurePreserving (fun p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → A) ×
        skewAdjoint A ↦ (p.1 + q.1, p.2 + shear p.1))
      (volume.prod P.ν) (volume.prod P.ν) :=
    measurePreserving_skew_add_right volume P.ν q.1 hshear
  have hcomp : ((P.floorHeisenbergParam hT a q * ·) ∘ P.floorHeisenbergParam hT a) =
      P.floorHeisenbergParam hT a ∘ fun p ↦ (p.1 + q.1, p.2 + shear p.1) := by
    funext ⟨v, β⟩
    simp only [Function.comp_apply, P.floorHeisenbergParam_mul, shear]
    congr 1
    exact Prod.ext (add_comm q.1 v) (by rw [add_left_comm, add_assoc])
  rw [dirac_mconv, floorHeisenbergMeasure,
    Measure.map_map (measurable_const_mul _) (P.continuous_floorHeisenbergParam hT a).measurable,
    hcomp, ← Measure.map_map (P.continuous_floorHeisenbergParam hT a).measurable hmp.measurable,
    hmp.map_eq]

end Param

section Unipotent

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}

/-- Every element in the image of `TauCeti.HermitianPlace.floorHeisenbergParam` lies in the floor
unipotent group `TauCeti.floorUnipotent ϱ T a`. -/
theorem floorHeisenbergParam_mem_floorUnipotent (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    P.floorHeisenbergParam hT a p ∈ floorUnipotent ϱ T a := by
  refine floorHeisenbergElement_mem_floorUnipotent hT P.τ_add_star a
    (v := Function.extend Subtype.val p.1 0)
    (by rw [Function.extend_val_apply' (by simp), Pi.zero_apply]) ?_
    (skewAdjoint.mem_iff.1 p.2.property)
  intro i hi
  have hlt : ¬ a + 1 ≤ splitFloor i := not_le.mpr
    ((splitFloor_lt_iff_besselFloor_lt (Nat.succ_le_of_lt a.isLt) i).mpr (Nat.lt_succ_of_lt hi))
  rw [Function.extend_val_apply' (p := fun i : BesselIndex ϱ κ ↦ a + 1 ≤ splitFloor i) hlt,
    Pi.zero_apply]

/-- At any place `P`, the floor unipotent group `TauCeti.floorUnipotent ϱ T a` is precisely the
image of `TauCeti.HermitianPlace.floorHeisenbergParam hT a`. -/
theorem mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ)
    {u : unitaryGroupOf (splitGram ϱ T)} :
    u ∈ floorUnipotent ϱ T a ↔ ∃ p, u = P.floorHeisenbergParam hT a p := by
  constructor
  · intro hu
    obtain ⟨v, hv, β, hβ, rfl⟩ :=
      (mem_floorUnipotent_iff_exists_eq_floorHeisenbergElement (a := a) hT P.τ_add_star).mp hu
    have hv_eq : v = Function.extend Subtype.val
        (fun i : {i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} ↦ v i.val) 0 := by
      refine (Function.extend_comp_eq_of_forall_notMem_range fun i hi ↦ ?_).symm
      have hbf : besselFloor i ≤ a := Nat.lt_succ_iff.mp <|
        (splitFloor_lt_iff_besselFloor_lt (Nat.succ_le_of_lt a.isLt) i).mp <|
          not_le.mp fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
      exact hv i hbf
    exact ⟨(fun i ↦ v i.val, ⟨β, skewAdjoint.mem_iff.2 hβ⟩),
      floorHeisenbergElement_congr hT P.τ_add_star a _ _ _ _ hv_eq rfl⟩
  · rintro ⟨p, rfl⟩
    exact P.floorHeisenbergParam_mem_floorUnipotent hT a p

/-- Right translation invariance of `TauCeti.HermitianPlace.floorHeisenbergMeasure` under
`TauCeti.floorUnipotent ϱ T a`. -/
theorem floorHeisenbergMeasure_mconv_dirac [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    [SigmaFinite (volume : Measure A)] [(volume : Measure A).IsAddRightInvariant]
    (hT : T.IsHermitian) (a : Fin ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorUnipotent ϱ T a) :
    P.floorHeisenbergMeasure hT a ∗ₘ dirac s = P.floorHeisenbergMeasure hT a := by
  obtain ⟨q, rfl⟩ := (P.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam hT a).1 hs
  exact P.floorHeisenbergMeasure_mconv_dirac_param hT a q

/-- Left translation invariance of `TauCeti.HermitianPlace.floorHeisenbergMeasure` under
`TauCeti.floorUnipotent ϱ T a`. -/
theorem dirac_mconv_floorHeisenbergMeasure [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    [SigmaFinite (volume : Measure A)] [(volume : Measure A).IsAddRightInvariant]
    (hT : T.IsHermitian) (a : Fin ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorUnipotent ϱ T a) :
    dirac s ∗ₘ P.floorHeisenbergMeasure hT a = P.floorHeisenbergMeasure hT a := by
  obtain ⟨q, rfl⟩ := (P.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam hT a).1 hs
  exact P.dirac_mconv_floorHeisenbergMeasure_param hT a q

/-- Conjugation of `TauCeti.HermitianPlace.floorHeisenbergParam hT a` by an element `s ∈ H_{a+1}`
applies the `(a + 1 ≤ splitFloor ·)` block of `s` to the vector coordinate and fixes the skew
coordinate. -/
theorem mul_floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T (a + 1))
    (p : ({i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} → A) × skewAdjoint A) :
    s * P.floorHeisenbergParam hT a p =
      P.floorHeisenbergParam hT a
        (((s : GL (BesselIndex ϱ κ) A) : Matrix _ _ A).toBlock (a + 1 ≤ splitFloor ·)
          (a + 1 ≤ splitFloor ·) *ᵥ p.1, p.2) * s := by
  let M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A := (s : GL (BesselIndex ϱ κ) A)
  have hs_ea : M *ᵥ Pi.single (Sum.inl a : BesselIndex ϱ κ) 1 =
      Pi.single (Sum.inl a : BesselIndex ϱ κ) 1 :=
    Matrix.mulVec_single_one_eq_single_one_iff.2 fun i ↦
      (mem_floorFixingSubgroup ϱ T).1 hs i (.inl a) (by simp)
  have hs_vec : M *ᵥ Function.extend Subtype.val p.1 0 =
      Function.extend Subtype.val
        (M.toBlock (a + 1 ≤ splitFloor ·) (a + 1 ≤ splitFloor ·) *ᵥ p.1) 0 := by
    rw [Matrix.mulVec_extend_zero Subtype.val_injective]
    have hcomp : (M.submatrix id Subtype.val *ᵥ p.1) ∘ Subtype.val =
        M.toBlock (a + 1 ≤ splitFloor ·) (a + 1 ≤ splitFloor ·) *ᵥ p.1 := by
      ext i
      rw [Function.comp_apply, ← Matrix.submatrix_mulVec_apply, Matrix.toBlock]
    rw [← hcomp]
    refine (Function.extend_comp_eq_of_forall_notMem_range fun i hi ↦ ?_).symm
    have hni : ¬ a + 1 ≤ splitFloor i := fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.submatrix_apply, id_eq]
      dsimp only [M]
      rw [apply_eq_zero_of_mem_floorFixingSubgroup_of_not_le hs hni j.property, zero_mul]
  rw [floorHeisenbergParam, hT.mul_floorHeisenbergElement P.τ_add_star a hs_ea]
  congr 1
  exact floorHeisenbergElement_congr hT P.τ_add_star a _ _ _ _ hs_vec rfl

/-- For invertible Hermitian `T` on `κ ⊕ Unit` and `s ∈ H_{a+1}`, `dirac s` commutes with
`TauCeti.HermitianPlace.floorHeisenbergMeasure hT a` under convolution. -/
theorem dirac_mconv_floorHeisenbergMeasure_comm [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    [SigmaFinite (volume : Measure A)] (hT : T.IsHermitian) (hTu : IsUnit T) (a : Fin ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T (a + 1)) :
    dirac s ∗ₘ P.floorHeisenbergMeasure hT a = P.floorHeisenbergMeasure hT a ∗ₘ dirac s := by
  let M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A := (s : GL (BesselIndex ϱ κ) A)
  let B := M.toBlock (a + 1 ≤ splitFloor ·) (a + 1 ≤ splitFloor ·)
  have hdet : M.det = B.det :=
    M.det_eq_det_submatrix_of_col_eq_one (Function.Embedding.subtype (a + 1 ≤ splitFloor ·))
      fun k hk i ↦ (mem_floorFixingSubgroup ϱ T).1 hs i k <|
        (splitFloor_lt_iff_besselFloor_lt (Nat.succ_le_of_lt a.isLt) k).1 <|
          not_le.1 fun h ↦ hk ⟨⟨k, h⟩, rfl⟩
  have hBunit : B.det ∈ unitary A :=
    hdet ▸ det_mem_unitary_of_mem_unitaryGroupOf (isUnit_splitGram ϱ hTu) s.property
  let u : Aˣ := ⟨B.det, star B.det, Unitary.mul_star_self_of_mem hBunit,
    Unitary.star_mul_self_of_mem hBunit⟩
  have hmp : MeasurePreserving (B *ᵥ ·) volume volume := by
    refine ⟨(continuous_const.matrix_mulVec continuous_id).measurable, ?_⟩
    rw [P.map_mulVec_volume B u rfl, distribHaarChar_eq_one_of_mem_unitary (u := u) hBunit,
      inv_one, one_smul]
  have hprod : MeasurePreserving (Prod.map (B *ᵥ ·) (id : skewAdjoint A → skewAdjoint A))
      (volume.prod P.ν) (volume.prod P.ν) :=
    hmp.prod (MeasurePreserving.id P.ν)
  rw [dirac_mconv, mconv_dirac, floorHeisenbergMeasure,
    Measure.map_map (measurable_const_mul s) (P.continuous_floorHeisenbergParam hT a).measurable,
    Measure.map_map (measurable_mul_const s) (P.continuous_floorHeisenbergParam hT a).measurable]
  have hcomm : ((s * ·) ∘ P.floorHeisenbergParam hT a) =
      ((· * s) ∘ P.floorHeisenbergParam hT a) ∘ Prod.map (B *ᵥ ·) id := by
    funext ⟨v, β⟩
    exact P.mul_floorHeisenbergParam hT a hs (v, β)
  rw [hcomm, ← Measure.map_map
    ((measurable_mul_const s).comp (P.continuous_floorHeisenbergParam hT a).measurable)
    hprod.measurable, hprod.map_eq]

end Unipotent

end HermitianPlace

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

/-- The complex-place floor Heisenberg parametrization coincides with
`TauCeti.HermitianPlace.complex.floorHeisenbergParam` via `imaginaryAxisEquiv`. -/
theorem _root_.Matrix.IsHermitian.floorHeisenbergParam_eq_complex (hT : T.IsHermitian) (a : Fin ϱ)
    (p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    floorHeisenbergParam hT a p =
      HermitianPlace.complex.floorHeisenbergParam hT a
        (p.1, HermitianPlace.imaginaryAxisEquiv p.2) := by
  ext i j
  simp only [floorHeisenbergParam, HermitianPlace.floorHeisenbergParam,
    floorHeisenbergElement_apply, HermitianPlace.complex_τ, HermitianPlace.coe_imaginaryAxisEquiv]

/-- The complex-place floor Heisenberg measure coincides with
`TauCeti.HermitianPlace.complex.floorHeisenbergMeasure`. -/
theorem _root_.Matrix.IsHermitian.floorHeisenbergMeasure_eq_complex (hT : T.IsHermitian)
    (a : Fin ϱ) :
    floorHeisenbergMeasure hT a = HermitianPlace.complex.floorHeisenbergMeasure hT a := by
  have hcomp : floorHeisenbergParam hT a =
      HermitianPlace.complex.floorHeisenbergParam hT a ∘
        Prod.map id HermitianPlace.imaginaryAxisEquiv := by
    funext ⟨v, r⟩
    exact hT.floorHeisenbergParam_eq_complex a (v, r)
  have him : Measurable (HermitianPlace.imaginaryAxisEquiv : ℝ → skewAdjoint ℂ) :=
    HermitianPlace.imaginaryAxisEquiv.continuous.measurable
  rw [floorHeisenbergMeasure, HermitianPlace.floorHeisenbergMeasure, HermitianPlace.complex_ν,
    Measure.volume_eq_prod, hcomp,
    ← Measure.map_map (HermitianPlace.complex.continuous_floorHeisenbergParam hT a).measurable
      (measurable_id.prodMap him),
    ← Measure.map_prod_map volume volume measurable_id him, Measure.map_id]

/-- The floor Heisenberg measure is σ-finite (hence s-finite). -/
instance _root_.Matrix.IsHermitian.sigmaFinite_floorHeisenbergMeasure (hT : T.IsHermitian)
    (a : Fin ϱ) :
    SigmaFinite (floorHeisenbergMeasure hT a) :=
  (measurableEmbedding_floorHeisenbergParam hT a).sigmaFinite_map

/-- Right translation invariance of `TauCeti.floorHeisenbergMeasure` by any floor Heisenberg
element `TauCeti.floorHeisenbergParam hT a q`. -/
@[simp]
theorem _root_.Matrix.IsHermitian.floorHeisenbergMeasure_mconv_dirac_param (hT : T.IsHermitian)
    (a : Fin ϱ) (q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    floorHeisenbergMeasure hT a ∗ₘ dirac (floorHeisenbergParam hT a q) =
      floorHeisenbergMeasure hT a := by
  rw [hT.floorHeisenbergMeasure_eq_complex, hT.floorHeisenbergParam_eq_complex]
  exact HermitianPlace.complex.floorHeisenbergMeasure_mconv_dirac_param hT a
    (q.1, HermitianPlace.imaginaryAxisEquiv q.2)

/-- Left translation invariance of `TauCeti.floorHeisenbergMeasure` by any floor Heisenberg
element `TauCeti.floorHeisenbergParam hT a q`. -/
@[simp]
theorem _root_.Matrix.IsHermitian.dirac_mconv_floorHeisenbergMeasure_param (hT : T.IsHermitian)
    (a : Fin ϱ) (q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    dirac (floorHeisenbergParam hT a q) ∗ₘ floorHeisenbergMeasure hT a =
      floorHeisenbergMeasure hT a := by
  rw [hT.floorHeisenbergMeasure_eq_complex, hT.floorHeisenbergParam_eq_complex]
  exact HermitianPlace.complex.dirac_mconv_floorHeisenbergMeasure_param hT a
    (q.1, HermitianPlace.imaginaryAxisEquiv q.2)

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
theorem _root_.Matrix.IsHermitian.floorHeisenbergMeasure_mconv_dirac (hT : T.IsHermitian)
    (a : Fin ϱ) {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorUnipotent ϱ T a) :
    floorHeisenbergMeasure hT a ∗ₘ dirac s = floorHeisenbergMeasure hT a := by
  rw [hT.floorHeisenbergMeasure_eq_complex]
  exact HermitianPlace.complex.floorHeisenbergMeasure_mconv_dirac hT a hs

/-- Left translation invariance of `TauCeti.floorHeisenbergMeasure` under
`TauCeti.floorUnipotent ϱ T a`. -/
theorem _root_.Matrix.IsHermitian.dirac_mconv_floorHeisenbergMeasure (hT : T.IsHermitian)
    (a : Fin ϱ) {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorUnipotent ϱ T a) :
    dirac s ∗ₘ floorHeisenbergMeasure hT a = floorHeisenbergMeasure hT a := by
  rw [hT.floorHeisenbergMeasure_eq_complex]
  exact HermitianPlace.complex.dirac_mconv_floorHeisenbergMeasure hT a hs

/-- Conjugation of `TauCeti.floorHeisenbergParam hT a` by an element `s ∈ H_{a+1}` applies the
`(a + 1 ≤ splitFloor ·)` block of `s` to the vector coordinate and fixes the real coordinate. -/
theorem _root_.Matrix.IsHermitian.mul_floorHeisenbergParam (hT : T.IsHermitian) (a : Fin ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T (a + 1))
    (p : ({i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    s * floorHeisenbergParam hT a p =
      floorHeisenbergParam hT a
        (((s : GL (BesselIndex ϱ κ) ℂ) : Matrix _ _ ℂ).toBlock (a + 1 ≤ splitFloor ·)
          (a + 1 ≤ splitFloor ·) *ᵥ p.1, p.2) * s := by
  rw [hT.floorHeisenbergParam_eq_complex, hT.floorHeisenbergParam_eq_complex]
  exact HermitianPlace.complex.mul_floorHeisenbergParam hT a hs
    (p.1, HermitianPlace.imaginaryAxisEquiv p.2)

/-- For invertible Hermitian `T` on `κ ⊕ Unit` and `s ∈ H_{a+1}`, `dirac s` commutes with
`TauCeti.floorHeisenbergMeasure hT a` under convolution. -/
theorem _root_.Matrix.IsHermitian.dirac_mconv_floorHeisenbergMeasure_comm (hT : T.IsHermitian)
    (hTu : IsUnit T) (a : Fin ϱ) {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T (a + 1)) :
    dirac s ∗ₘ floorHeisenbergMeasure hT a = floorHeisenbergMeasure hT a ∗ₘ dirac s := by
  rw [hT.floorHeisenbergMeasure_eq_complex]
  exact HermitianPlace.complex.dirac_mconv_floorHeisenbergMeasure_comm hT hTu a hs

end FloorUnipotent

end TauCeti
