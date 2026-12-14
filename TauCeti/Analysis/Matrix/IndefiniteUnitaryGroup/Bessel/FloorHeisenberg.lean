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
`v` supported on floors above `a`, and `r ∈ ℝ`) parametrize the floor Heisenberg group by
`({i // a + 1 ≤ splitFloor i} → ℂ) × ℝ`; when `μ = κ ⊕ Unit`, this parametrization is onto the
floor unipotent group `TauCeti.floorUnipotent ϱ T a`
(`TauCeti.mem_floorUnipotent_iff_exists_eq_floorHeisenbergParam`). Pushing forward Lebesgue
measure gives the floor Heisenberg measure `TauCeti.floorHeisenbergMeasure`.

This file constructs the floor Heisenberg parametrization and measure over `ℂ`, and proves that
`TauCeti.floorHeisenbergMeasure` is invariant under inversion.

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
  `TauCeti.continuous_floorHeisenbergParam`,
  `TauCeti.measurableEmbedding_floorHeisenbergParam`: basic algebraic, injectivity, membership,
  topological, and measurable-embedding API for `TauCeti.floorHeisenbergParam`.
* `TauCeti.floorHeisenbergMeasure_def`, `TauCeti.isInvInvariant_floorHeisenbergMeasure`,
  `TauCeti.ae_floorHeisenbergMeasure_mem_floorUnipotent`,
  `TauCeti.floorHeisenbergMeasure_compl_floorUnipotent`: unfolding, inversion invariance, and
  support on `TauCeti.floorUnipotent` for `TauCeti.floorHeisenbergMeasure`.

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

/-! ### Floor Heisenberg parametrization and measure over `ℂ` -/

section FloorHeisenberg

variable {ϱ : ℕ} {μ : Type*}

private lemma inv_two_add_star_inv_two : (2 : ℂ)⁻¹ + star (2 : ℂ)⁻¹ = 1 := by norm_num

private lemma extend_floor_apply_of_le (a : Fin ϱ)
    (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) {i : SplitIndex ϱ μ}
    (hi : a + 1 ≤ splitFloor i) :
    Function.extend Subtype.val v 0 i = v ⟨i, hi⟩ :=
  Function.extend_val_apply (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) hi

private lemma extend_floor_apply_of_not_le (a : Fin ϱ)
    (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) {i : SplitIndex ϱ μ}
    (hi : ¬ a + 1 ≤ splitFloor i) :
    Function.extend Subtype.val v 0 i = 0 := by
  rw [Function.extend_val_apply' (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) hi,
    Pi.zero_apply]

private lemma extend_floor_apply_eStar (a : Fin ϱ)
    (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) :
    Function.extend Subtype.val v 0 (.inr (.inr a)) = 0 :=
  extend_floor_apply_of_not_le a v (by simp)

private lemma continuous_extend_floor (a : Fin ϱ) :
    Continuous (fun v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ ↦
      Function.extend Subtype.val v 0) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : a + 1 ≤ splitFloor i
  · simpa only [extend_floor_apply_of_le a _ hi] using
      (continuous_apply (⟨i, hi⟩ : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i}))
  · simpa only [extend_floor_apply_of_not_le a _ hi] using continuous_const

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
    extend_floor_apply_of_not_le a p.1 (by simp), star_zero, sub_zero]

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
    (extend_floor_apply_of_not_le a p.1 (by simp))
    (extend_floor_apply_of_not_le a q.1 (by simp))] at hpq
  rcases hpq with ⟨hv, hβ⟩
  refine Prod.ext ?_ ?_
  · ext ⟨i, hi⟩
    simpa only [extend_floor_apply_of_le a _ hi] using congrFun hv i
  · have h := congrArg Complex.im hβ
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
  have h_ext := continuous_extend_floor (μ := μ) a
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
  exact extend_floor_apply_of_not_le a p.1 hlt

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
      · rw [extend_floor_apply_of_le a _ hi]
      · rw [extend_floor_apply_of_not_le a _ hi]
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
  have hmeas : MeasurableSet (floorUnipotent ϱ T a : Set (unitaryGroupOf (splitGram ϱ T))) :=
    hrange ▸ (measurableEmbedding_floorHeisenbergParam hT a).measurableSet_range
  rw [floorHeisenbergMeasure]
  exact (ae_map_iff (continuous_floorHeisenbergParam hT a).aemeasurable hmeas).2
    (Filter.Eventually.of_forall (floorHeisenbergParam_mem_floorUnipotent hT a))

/-- The complement of `TauCeti.floorUnipotent ϱ T a` has zero floor Heisenberg measure. -/
@[simp]
theorem floorHeisenbergMeasure_compl_floorUnipotent (hT : T.IsHermitian) (a : Fin ϱ) :
    floorHeisenbergMeasure hT a (floorUnipotent ϱ T a : Set _)ᶜ = 0 :=
  ae_iff.mp (ae_floorHeisenbergMeasure_mem_floorUnipotent hT a)

end FloorUnipotent

end TauCeti
