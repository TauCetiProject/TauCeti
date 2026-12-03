/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.SiegelTransvection
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Matrix.Commute

/-!
# The Heisenberg groups of the floors of the split unitary group

Let `R` be a commutative ring with involution, `T` a hermitian matrix on `κ ⊕ {z}`, and `G_T` the
unitary group of the split form `J = TauCeti.splitGram ϱ T`, with sesquilinear form
`h(v, w) = star v ⬝ᵥ J *ᵥ w`, on the basis `e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}`.
Write `V_l` for the span of the basis vectors of floor at least `l`, `w(e*_a)` for the entry of a
vector `w` at `e*_a`, and `H_l`, `𝒩_{<l}`, `𝒩_l`, `Q_l`, `U`, `U⁰`, `H` and `S` for the subgroups
of `G_T` defined in `TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic` and
`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor`.

Let `τ ∈ R` satisfy `τ + star τ = 1`. For `a < ϱ`, `v ∈ V_{a+1}` and `β` with `star β = -β`, the
**Heisenberg element** `ν_a(v, β)` is the isometry
`w ↦ w + w(e*_a) v + ((β - τ h(v, v)) w(e*_a) - h(v, w)) e_a`, the Siegel (Eichler)
transformation `S(e_a, v, β - τ h(v, v))`; it sends `e*_a` to `e*_a + v + (β - τ h(v, v)) e_a`.
This file shows that these elements make up the floor group `𝒩_a`, and that the floor groups
factor `𝒩_{<j}`, the unipotent Bessel group `U` and the Bessel subgroup `S`:

* `ν_a(v, β) ∈ 𝒩_a`, and every element of `𝒩_a` is some `ν_a(v, β)`;
* `u ↦ u e*_a` is a bijection from `𝒩_a` onto the vectors `y ∈ V_a` with `h(y, y) = 0` and
  `h(e_a, y) = 1`;
* every `u ∈ 𝒩_{<j}` is a product `u₀ u₁ ⋯ u_{j-1}` with `u_l ∈ 𝒩_l` and unique factors; in
  particular `U = 𝒩₀ ⋯ 𝒩_{ϱ-1}` with unique factors;
* `S = U H`, and `S` normalises `U⁰`.

The split form need not be invertible. These factorisations are the induction along the floors on
which the big cell of `G_T` and the invariant measures on `U` are built.

## Main definitions

* `TauCeti.heisenbergElement hT hτ a v hv β hβ`: the Heisenberg element `ν_a(v, β)`.

## Main results

* `TauCeti.heisenbergElement_mulVec`, `TauCeti.heisenbergElement_mulVec_eStar`,
  `TauCeti.heisenbergElement_apply`: the action and the entries of `ν_a(v, β)`.
* `TauCeti.heisenbergElement_mem_floorUnipotent`,
  `TauCeti.mem_floorUnipotent_iff_exists_eq_heisenbergElement`: `𝒩_a` is the set of the
  `ν_a(v, β)`.
* `TauCeti.bijOn_mulVec_eStar_floorUnipotent`: `u ↦ u e*_a` maps `𝒩_a` bijectively onto the
  isotropic `y ∈ V_a` with `h(e_a, y) = 1`.
* `TauCeti.inv_mul_mem_floorFixingSubgroup_succ`,
  `TauCeti.exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent`,
  `TauCeti.exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow`: an element of `Q_j` is `γ ν`
  with `γ ∈ H_j` and `ν ∈ 𝒩_{<j}`, obtained by peeling off one floor at a time.
* `TauCeti.existsUnique_prod_ofFn_of_mem_unipotentBelow`,
  `TauCeti.existsUnique_prod_ofFn_of_mem_besselU`: `𝒩_{<j} = 𝒩₀ ⋯ 𝒩_{j-1}` and
  `U = 𝒩₀ ⋯ 𝒩_{ϱ-1}`, with unique factors.
* `TauCeti.mem_besselS_iff_exists_mul`: `S = U H`.
* `TauCeti.conj_mem_besselU0_of_mem_besselS`, `TauCeti.besselS_le_normalizer_besselU0`: `S`
  normalises `U⁰`.

## References

The definition of `ν_a(v, β)` and the plan of the proofs follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean` (declarations
`New.Floors.TraceOne.heisenbergElem`, `New.Floors.FloorGroups.heisenbergElem_mulVec`,
`New.Floors.FloorGroups.heisenbergElem_mem_floorUnipotent`,
`New.Floors.FloorGroups.exists_heisenbergElem_mulVec_eq`,
`New.Floors.FloorGroups.exists_eq_heisenbergElem_of_mem`,
`New.Floors.FloorGroups.bijOn_mulVec_eStar`,
`New.Floors.FloorGroups.exists_heisenbergElem_mem_floorGroup`,
`New.Floors.FloorGroups.exists_floorGroup_mul_floorUnipotent`,
`New.Floors.FloorGroups.exists_floorGroup_mul_unipotentBelow`,
`New.Floors.FloorGroups.existsUnique_prod_of_mem_unipotentBelow`,
`New.Floors.FloorGroups.existsUnique_prod_of_mem_besselU`, `New.mem_besselS`,
`New.Floors.FloorGroups.besselS_le_normalizer_besselU0`).
* M. Eichler, *Quadratische Formen und orthogonale Gruppen*, Grundlehren der mathematischen
  Wissenschaften 63, Springer (1952), for Eichler transformations.
-/

public section

open Matrix

namespace TauCeti

section Heisenberg

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {τ : R}

/-- **The Heisenberg element `ν_a(v, β)` of the floor `a`.** Let `T` be hermitian, `h` the split
form and `τ + star τ = 1`. For `a < ϱ`, a vector `v` supported on the floors above `a` and `β` with
`star β = -β`, `ν_a(v, β)` is the isometry
`w ↦ w + w(e*_a) v + ((β - τ h(v, v)) w(e*_a) - h(v, w)) e_a` of the split form
(`TauCeti.heisenbergElement_mulVec`), where `w(e*_a)` is the entry of `w` at `e*_a`. It is the
Siegel transformation `S(e_a, v, β - τ h(v, v))` of `Matrix.unitaryGroupOf.siegelTransvection`. -/
def heisenbergElement (hT : T.IsHermitian) (hτ : τ + star τ = 1) (a : Fin ϱ)
    (v : BesselIndex ϱ κ → R) (hv : ∀ i, besselFloor i ≤ a → v i = 0) (β : R)
    (hβ : star β = -β) : unitaryGroupOf (splitGram ϱ T) :=
  unitaryGroupOf.siegelTransvection (isHermitian_splitGram hT) (x := Pi.single (.inl a) 1)
    (w := v) (c := β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v))
    (by rw [star_single_inl_dotProduct_splitGram_mulVec]; simp)
    (by rw [star_single_inl_dotProduct_splitGram_mulVec]; exact hv _ (besselFloor_eStar a).le)
    (by
      -- `h(v, v)` is self-adjoint, and the parameter has trace `-(τ + star τ) h(v, v)`.
      have hs := (isHermitian_splitGram (ϱ := ϱ) hT).star_dotProduct_mulVec_comm v v
      rw [star_sub, star_mul', hs, hβ]
      linear_combination (-(star v ⬝ᵥ splitGram ϱ T *ᵥ v)) * hτ)

variable {hT : T.IsHermitian} {hτ : τ + star τ = 1} {a : Fin ϱ} {v : BesselIndex ϱ κ → R}
  {hv : ∀ i, besselFloor i ≤ a → v i = 0} {β : R} {hβ : star β = -β}

/-- The matrix of `ν_a(v, β)` is the Siegel transformation `S(e_a, v, β - τ h(v, v))`. -/
theorem val_heisenbergElement :
    ((heisenbergElement hT hτ a v hv β hβ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v
        (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) :=
  unitaryGroupOf.val_siegelTransvection _ _ _ _

/-- `ν_a(v, β)` sends `w` to `w + w(e*_a) v + ((β - τ h(v, v)) w(e*_a) - h(v, w)) e_a`. -/
theorem heisenbergElement_mulVec (w : BesselIndex ϱ κ → R) :
    ((heisenbergElement hT hτ a v hv β hβ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ w =
      w + w (.inr (.inr a)) • v + ((β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) * w (.inr (.inr a)) -
        star v ⬝ᵥ splitGram ϱ T *ᵥ w) • Pi.single (.inl a) 1 := by
  have hσ (x : BesselIndex ϱ κ → R) : starRingEnd R ∘ x = star x := by
    ext i
    rw [Function.comp_apply, Pi.star_apply, starRingEnd_apply]
  rw [val_heisenbergElement, siegelTransvection_mulVec, hσ, hσ,
    star_single_inl_dotProduct_splitGram_mulVec]
  module

/-- `ν_a(v, β)` sends `e*_a` to `e*_a + v + (β - τ h(v, v)) e_a`. -/
theorem heisenbergElement_mulVec_eStar :
    ((heisenbergElement hT hτ a v hv β hβ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (.inr (.inr a)) 1 =
      Pi.single (.inr (.inr a)) 1 + v +
        (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) • Pi.single (.inl a) 1 := by
  have hve : star v ⬝ᵥ splitGram ϱ T *ᵥ Pi.single (.inr (.inr a)) 1 = 0 :=
    star_dotProduct_splitGram_mulVec_eq_zero_of_besselFloor T a.is_lt hv fun i hi ↦
      Pi.single_eq_of_ne (by rintro rfl; simp at hi) _
  rw [heisenbergElement_mulVec, hve, Pi.single_eq_same, one_smul, mul_one, sub_zero]

/-- The entry `(i, j)` of `ν_a(v, β)` is
`δ_{ij} + δ_{e*_a, j} (v_i + (β - τ h(v, v)) δ_{i, e_a}) - (star v J)_j δ_{i, e_a}`, where `J` is
the Gram matrix of the split form. -/
theorem heisenbergElement_apply (i j : BesselIndex ϱ κ) :
    ((heisenbergElement hT hτ a v hv β hβ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j +
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr a)) j *
          (v i + (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) *
            (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a)) -
        (star v ᵥ* splitGram ϱ T) j *
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) := by
  have h := congrFun (heisenbergElement_mulVec (hT := hT) (hτ := hτ) (hv := hv) (hβ := hβ)
    (Pi.single j 1)) i
  rw [mulVec_single_one, col_apply] at h
  rw [h, dotProduct_mulVec (star v) _ (Pi.single j 1), dotProduct_single_one]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  ring

/-- **`ν_a(v, β)` lies in `𝒩_a`.** -/
theorem heisenbergElement_mem_floorUnipotent :
    heisenbergElement hT hτ a v hv β hβ ∈ floorUnipotent ϱ T a := by
  -- The entries of `star v J` vanish on the floors at most `a`.
  have hvJ {j : BesselIndex ϱ κ} (hj : besselFloor j ≤ a) : (star v ᵥ* splitGram ϱ T) j = 0 :=
    vecMul_splitGram_apply_eq_zero_of_besselFloor_le T a.is_lt
      (fun i hi ↦ by rw [Pi.star_apply, hv i hi, star_zero]) hj
  refine mem_floorUnipotent.2 ⟨(mem_floorFixingSubgroup ϱ T).2 fun i j hj ↦ ?_,
    mem_unipotentBelow.2 fun i j hij ↦ ?_⟩
  · have hj' : (.inr (.inr a) : BesselIndex ϱ κ) ≠ j := by
      rintro rfl
      simp at hj
    rw [heisenbergElement_apply, one_apply_ne hj', hvJ hj.le]
    ring
  · rw [heisenbergElement_apply]
    by_cases hj : j = .inr (.inr a)
    · -- The column `e*_a` has level `2ϱ - a`, so the row `i` is some `e*_b` with `b ≤ a`.
      subst hj
      obtain ⟨b, rfl⟩ : ∃ b : Fin ϱ, i = .inr (.inr b) := by
        rcases i with b | (k | ⟨⟩) | b
        on_goal 4 => exact ⟨b, rfl⟩
        all_goals
          simp only [besselFloor_inl, besselFloor_x, besselFloor_z, besselFloor_eStar,
            splitLevel_inl, splitLevel_middle, splitLevel_eStar] at hij
          split_ifs at hij <;> omega
      have hb : (b : ℕ) ≤ a := by
        simp only [besselFloor_eStar, splitLevel_eStar] at hij
        split_ifs at hij <;> omega
      have hba : (.inr (.inr b) : BesselIndex ϱ κ) ≠ .inl a := by simp
      rw [hv _ (by simpa using hb), hvJ (by simp), one_apply_ne hba]
      ring
    · rw [one_apply_ne (Ne.symm hj)]
      by_cases hi : i = .inl a
      · -- The row `e_a` has level `a`, so the column `j` has floor at most `a`.
        subst hi
        have hj' : besselFloor j ≤ a := by
          rcases j with b | (k | ⟨⟩) | b <;>
            simp only [besselFloor_inl, besselFloor_x, besselFloor_z, besselFloor_eStar,
              splitLevel_inl, splitLevel_middle, splitLevel_eStar] at hij ⊢ <;>
            split_ifs at hij <;> omega
        rw [hvJ hj']
        ring
      · rw [one_apply_ne hi]
        ring

end Heisenberg

/-! ### The elements of `𝒩_a` -/

section FloorUnipotent

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {a : Fin ϱ} {u : unitaryGroupOf (splitGram ϱ T)}

/-- The column `e*_a` of an element of `𝒩_a` is that of `1` on the floors at most `a`, except at
`e_a`. -/
theorem apply_eStar_col_of_mem_floorUnipotent (hu : u ∈ floorUnipotent ϱ T a) {i : BesselIndex ϱ κ}
    (hi : besselFloor i ≤ a) (hia : i ≠ .inl a) :
    ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i
        (.inr (.inr a)) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inr (.inr a)) := by
  obtain ⟨hH, hN⟩ := mem_floorUnipotent.1 hu
  rcases i with b | (k | ⟨⟩) | b
  · -- The row `e_b`, `b < a`, of an element of `H_a` is that of `1`.
    simp only [besselFloor_inl] at hi
    exact apply_inl_row_of_mem_floorFixingSubgroup hH
      (lt_of_le_of_ne hi fun h ↦ hia (congrArg _ (Fin.ext h))) _
  · simp only [besselFloor_x] at hi
    omega
  · simp only [besselFloor_z] at hi
    omega
  · -- The row `e*_b`, `b ≤ a`, has level at least that of `e*_a`.
    refine mem_unipotentBelow.1 hN _ _ ?_
    simp only [besselFloor_eStar, splitLevel_eStar] at hi ⊢
    split_ifs <;> omega

/-- If `s ∈ Q_{a+1} ∩ H_a` and `ν ∈ 𝒩_a` send `e*_a` to the same vector, then `ν⁻¹ s ∈ H_{a+1}`. -/
theorem inv_mul_mem_floorFixingSubgroup_succ {s ν : unitaryGroupOf (splitGram ϱ T)}
    (hQ : s ∈ partialUnitriangularSubgroup ϱ T (a + 1)) (hH : s ∈ floorFixingSubgroup ϱ T a)
    (hν : ν ∈ floorUnipotent ϱ T a)
    (h : ((ν : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (.inr (.inr a)) 1 =
      ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (.inr (.inr a)) 1) :
    ν⁻¹ * s ∈ floorFixingSubgroup ϱ T (a + 1) := by
  obtain ⟨hνH, hνN⟩ := mem_floorUnipotent.1 hν
  refine mem_floorFixingSubgroup_succ
    (mul_mem (inv_mem (unipotentBelow_le_partialUnitriangularSubgroup _ _ hνN)) hQ)
    (mul_mem (inv_mem hνH) hH) fun b hb ↦ ?_
  obtain rfl : b = a := Fin.ext hb
  refine mulVec_single_one_eq_single_one_iff.1 ?_
  rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← h]
  rw [mulVec_mulVec, Subgroup.coe_inv, Units.inv_mul, one_mulVec]

end FloorUnipotent

/-! ### `𝒩_a` is the group of the Heisenberg elements -/

section Parametrisation

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {τ : R} (hT : T.IsHermitian) (hτ : τ + star τ = 1)
  {a : Fin ϱ}

/-- An isotropic vector `y` supported on the floors at least `a` with `h(e_a, y) = 1` is the
image of `e*_a` under a Heisenberg element `ν_a(v, β)`: `v` is the part of `y` on the floors above
`a`, and `β = y(e_a) + τ h(v, v)`. -/
theorem exists_heisenbergElement_mulVec_eStar_eq {y : BesselIndex ϱ κ → R}
    (h₀ : ∀ j, besselFloor j < a → y j = 0)
    (h₁ : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1)
    (h₂ : star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0) :
    ∃ (v : BesselIndex ϱ κ → R) (hv : ∀ i, besselFloor i ≤ a → v i = 0) (β : R)
      (hβ : star β = -β),
      ((heisenbergElement hT hτ a v hv β hβ : GL (BesselIndex ϱ κ) R) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (.inr (.inr a)) 1 = y := by
  rw [star_single_inl_dotProduct_splitGram_mulVec] at h₁
  -- Write `y = x + v` with `x = e*_a + y(e_a) e_a` on the floor `a` and `v` on the floors above.
  set x : BesselIndex ϱ κ → R :=
    Pi.single (.inr (.inr a)) 1 + y (.inl a) • Pi.single (.inl a) 1 with hx_def
  have hx (i : BesselIndex ϱ κ) (hi : (a : ℕ) < besselFloor i) : x i = 0 := by
    have h₁ : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
    have h₂ : i ≠ .inl a := by rintro rfl; simp at hi
    simp [x, h₁, h₂]
  have hv (i : BesselIndex ϱ κ) (hi : besselFloor i ≤ a) : (y - x) i = 0 := by
    rcases lt_or_eq_of_le hi with hi | hi
    · have h₁ : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
      have h₂ : i ≠ .inl a := by rintro rfl; simp at hi
      simp [x, h₀ i hi, h₁, h₂]
    · rcases i with b | (k | ⟨⟩) | b
      · obtain rfl : b = a := Fin.ext (by simpa using hi)
        simp [x]
      · simp only [besselFloor_x] at hi
        omega
      · simp only [besselFloor_z] at hi
        omega
      · obtain rfl : b = a := Fin.ext (by simpa using hi)
        simp [x, h₁]
  set v := y - x
  have hy : y = x + v := (add_sub_cancel x y).symm
  clear_value v x
  -- Isotropy of `y` gives `y(e_a) + star y(e_a) + h(v, v) = 0`, as `v` is orthogonal to `x`.
  have hvx : star v ⬝ᵥ splitGram ϱ T *ᵥ x = 0 :=
    star_dotProduct_splitGram_mulVec_eq_zero_of_besselFloor T a.is_lt hv hx
  have hxv : star x ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
    rw [← (isHermitian_splitGram hT).star_dotProduct_mulVec_comm, hvx, star_zero]
  have hxx : star x ⬝ᵥ splitGram ϱ T *ᵥ x = y (.inl a) + star (y (.inl a)) := by
    simp [hx_def, splitGram_mulVec_apply_inl, splitGram_mulVec_apply_eStar]
  have hiso : y (.inl a) + star (y (.inl a)) + star v ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
    rw [← h₂, ← hxx, hy]
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, hxv, hvx]
    ring
  have hvv := (isHermitian_splitGram (ϱ := ϱ) hT).star_dotProduct_mulVec_comm v v
  refine ⟨v, hv, y (.inl a) + τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v), ?_, ?_⟩
  · rw [star_add, star_mul', hvv]
    linear_combination hiso + (star v ⬝ᵥ splitGram ϱ T *ᵥ v) * hτ
  · rw [heisenbergElement_mulVec_eStar]
    conv_rhs => rw [hy, hx_def]
    module

include hT hτ in
/-- **`𝒩_a` is parametrised by the image of `e*_a`.** Let `T` be hermitian and `τ + star τ = 1`.
For `a < ϱ`, the map `u ↦ u e*_a` is a bijection from `𝒩_a` onto the isotropic vectors `y`
supported on the floors at least `a` with `h(e_a, y) = 1`. -/
theorem bijOn_mulVec_eStar_floorUnipotent (a : Fin ϱ) :
    Set.BijOn (fun u : unitaryGroupOf (splitGram ϱ T) ↦
        ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
          Pi.single (.inr (.inr a)) 1)
      (floorUnipotent ϱ T a)
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1} := by
  refine ⟨fun u hu ↦ ⟨fun j hj ↦ ?_, ?_, ?_⟩, fun u hu u' hu' huu' ↦ ?_, fun y ⟨h₀, h₂, h₁⟩ ↦ ?_⟩
  · dsimp only
    have hja : j ≠ .inl a := by rintro rfl; simp at hj
    have hjs : j ≠ .inr (.inr a) := by rintro rfl; simp at hj
    rw [mulVec_single_one, col_apply, apply_eStar_col_of_mem_floorUnipotent hu hj.le hja,
      one_apply_ne hjs]
  · dsimp only
    rw [(mem_unitaryGroupOf_iff_forall_dotProduct.1 u.property) _ _,
      star_single_eStar_dotProduct_splitGram_mulVec]
    simp
  · dsimp only
    rw [star_single_inl_dotProduct_splitGram_mulVec, mulVec_single_one, col_apply,
      apply_eStar_col_of_mem_floorUnipotent hu (by simp) (by simp), one_apply_eq]
  · -- `u⁻¹ u'` lies in `H_{a+1} ∩ 𝒩_{<a+1}`, which is trivial.
    dsimp only at huu'
    obtain ⟨hH', hN'⟩ := mem_floorUnipotent.1 hu'
    refine inv_mul_eq_one.1 (Subgroup.disjoint_def.1
      (disjoint_floorFixingSubgroup_unipotentBelow (a + 1))
      (inv_mul_mem_floorFixingSubgroup_succ
        (unipotentBelow_le_partialUnitriangularSubgroup _ _ hN') hH' hu huu')
      (mul_mem (inv_mem (mem_floorUnipotent.1 hu).2) hN'))
  · obtain ⟨v, hv, β, hβ, hy⟩ := exists_heisenbergElement_mulVec_eStar_eq hT hτ h₀ h₁ h₂
    exact ⟨_, heisenbergElement_mem_floorUnipotent, hy⟩

/-- **`𝒩_a` is the group of the Heisenberg elements of the floor `a`.** Let `T` be hermitian and
`τ + star τ = 1`. For `a < ϱ`, an isometry lies in `𝒩_a` exactly when it is `ν_a(v, β)` for a
vector `v` supported on the floors above `a` and some `β` with `star β = -β`. -/
theorem mem_floorUnipotent_iff_exists_eq_heisenbergElement {u : unitaryGroupOf (splitGram ϱ T)} :
    u ∈ floorUnipotent ϱ T a ↔ ∃ (v : BesselIndex ϱ κ → R) (hv : ∀ i, besselFloor i ≤ a → v i = 0)
      (β : R) (hβ : star β = -β), u = heisenbergElement hT hτ a v hv β hβ := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨h₀, h₂, h₁⟩ := (bijOn_mulVec_eStar_floorUnipotent hT hτ a).mapsTo hu
    obtain ⟨v, hv, β, hβ, hy⟩ := exists_heisenbergElement_mulVec_eStar_eq hT hτ h₀ h₁ h₂
    exact ⟨v, hv, β, hβ, (bijOn_mulVec_eStar_floorUnipotent hT hτ a).injOn hu
      heisenbergElement_mem_floorUnipotent hy.symm⟩
  · rintro ⟨v, hv, β, hβ, rfl⟩
    exact heisenbergElement_mem_floorUnipotent

end Parametrisation

/-! ### The factorisation of `𝒩_{<j}`, and the Bessel subgroup -/

section Factorisation

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {τ : R} (hT : T.IsHermitian) (hτ : τ + star τ = 1)

include hT hτ in
/-- **Peeling off the floor `l`.** An element of `Q_{l+1} ∩ H_l` is `γ ν` with `γ ∈ H_{l+1}` and
`ν ∈ 𝒩_l`. -/
theorem exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent {l : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hQ : s ∈ partialUnitriangularSubgroup ϱ T (l + 1))
    (hH : s ∈ floorFixingSubgroup ϱ T l) :
    ∃ γ ∈ floorFixingSubgroup ϱ T (l + 1), ∃ ν ∈ floorUnipotent ϱ T l, s = γ * ν := by
  by_cases hl : l < ϱ
  swap
  · -- The floor `l` has no hyperbolic pair.
    exact ⟨s, mem_floorFixingSubgroup_succ hQ hH fun b hb ↦ absurd (hb ▸ b.is_lt) hl, 1,
      one_mem _, (mul_one s).symm⟩
  obtain ⟨a, rfl⟩ : ∃ a : Fin ϱ, (a : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  have hQ' := inv_mem hQ
  have hH' := inv_mem hH
  -- The vector `s⁻¹ e*_a` is `ν e*_a` for some `ν ∈ 𝒩_a`; then `ν⁻¹ s⁻¹ ∈ H_{a+1}`.
  have hy : (((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (.inr (.inr a)) 1 ∈
        {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
          star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1} := by
    refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
    · rw [mulVec_single_one, col_apply]
      rcases j with c | (k | ⟨⟩) | c
      · simp only [besselFloor_inl] at hj
        rw [apply_inl_row_of_mem_floorFixingSubgroup hH' hj, one_apply_ne (by simp)]
      · simp only [besselFloor_x] at hj
        omega
      · simp only [besselFloor_z] at hj
        omega
      · simp only [besselFloor_eStar] at hj
        have hca : (.inr (.inr c) : BesselIndex ϱ κ) ≠ .inr (.inr a) := by
          simpa using Fin.ne_of_lt hj
        rw [apply_eStar_of_mem_floorFixingSubgroup hH' hj, one_apply_ne hca]
    · rw [(mem_unitaryGroupOf_iff_forall_dotProduct.1 (s⁻¹).property) _ _,
        star_single_eStar_dotProduct_splitGram_mulVec]
      simp
    · rw [star_single_inl_dotProduct_splitGram_mulVec, mulVec_single_one, col_apply,
        apply_eStar_of_mem_partialUnitriangularSubgroup hQ' (Nat.lt_succ_self a) fun b hb h ↦
          by simp only [Sum.inr.injEq] at h; omega, one_apply_eq]
  obtain ⟨ν, hν, hνs⟩ := (bijOn_mulVec_eStar_floorUnipotent hT hτ a).surjOn hy
  refine ⟨s * ν, ?_, ν⁻¹, inv_mem hν, (mul_inv_cancel_right s ν).symm⟩
  rw [← Subgroup.inv_mem_iff, _root_.mul_inv_rev]
  exact inv_mul_mem_floorFixingSubgroup_succ hQ' hH' hν hνs

include hT hτ in
/-- Every element of `Q_j` is `γ ν` with `γ ∈ H_j` and `ν ∈ 𝒩_{<j}`. -/
theorem exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow {j : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ partialUnitriangularSubgroup ϱ T j) :
    ∃ γ ∈ floorFixingSubgroup ϱ T j, ∃ ν ∈ unipotentBelow ϱ T j, s = γ * ν := by
  induction j generalizing s with
  | zero => exact ⟨s, by simp, 1, one_mem _, (mul_one s).symm⟩
  | succ j ih =>
    obtain ⟨γ, hγ, ν, hν, rfl⟩ := ih (partialUnitriangularSubgroup_antitone j.le_succ hs)
    have hν' : ν ∈ unipotentBelow ϱ T (j + 1) := unipotentBelow_monotone j.le_succ hν
    have hγQ : γ ∈ partialUnitriangularSubgroup ϱ T (j + 1) :=
      (Subgroup.mul_mem_cancel_right _ (unipotentBelow_le_partialUnitriangularSubgroup _ _ hν)).1 hs
    obtain ⟨γ', hγ', μ, hμ, rfl⟩ :=
      exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent hT hτ hγQ hγ
    exact ⟨γ', hγ', μ * ν, mul_mem (mem_floorUnipotent.1 hμ).2 hν', mul_assoc _ _ _⟩

include hT hτ in
/-- **`𝒩_{<j} = 𝒩_0 ⋯ 𝒩_{j-1}` with unique factors.** Let `T` be hermitian and
`τ + star τ = 1`. Every element `u` of `𝒩_{<j}` is a product `u₀ u₁ ⋯ u_{j-1}` with `u_l ∈ 𝒩_l`,
and the factors are unique. -/
theorem existsUnique_prod_ofFn_of_mem_unipotentBelow {j : ℕ} {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ unipotentBelow ϱ T j) :
    ∃! x : Fin j → unitaryGroupOf (splitGram ϱ T),
      (∀ l : Fin j, x l ∈ floorUnipotent ϱ T l) ∧ u = (List.ofFn x).prod := by
  induction j generalizing u with
  | zero =>
    have h₁ : u = 1 := Subgroup.disjoint_def.1
      (disjoint_floorFixingSubgroup_unipotentBelow 0) (by simp) hu
    exact ⟨Fin.elim0, ⟨fun l ↦ l.elim0, by simp [h₁]⟩, fun x _ ↦ funext fun l ↦ l.elim0⟩
  | succ j ih =>
    -- Write `u⁻¹ = γ ν` with `γ ∈ H_j` and `ν ∈ 𝒩_{<j}`. As `H_j ∩ 𝒩_{<j}` is trivial, the last
    -- factor of `u = ν⁻¹ γ⁻¹` is `γ⁻¹` and the others are the factors of `ν⁻¹`.
    obtain ⟨γ, hγ, ν, hν, h_inv⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hτ
      (unipotentBelow_le_partialUnitriangularSubgroup _ _ (inv_mem hu))
    have h_eq : u = ν⁻¹ * γ⁻¹ := by rw [← _root_.mul_inv_rev, ← h_inv, inv_inv]
    have hγN : γ⁻¹ ∈ unipotentBelow ϱ T (j + 1) :=
      (Subgroup.mul_mem_cancel_left _ (inv_mem (unipotentBelow_monotone j.le_succ hν))).1
        (h_eq ▸ hu)
    obtain ⟨y, ⟨hy_mem, hy_prod⟩, hy_unique⟩ := ih (inv_mem hν)
    refine ⟨Fin.snoc y γ⁻¹, ⟨fun l ↦ ?_, ?_⟩, fun x ⟨hx_mem, hx_prod⟩ ↦ ?_⟩
    · cases l using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact mem_floorUnipotent.2 ⟨inv_mem hγ, hγN⟩
      | cast l =>
        rw [Fin.snoc_castSucc]
        exact hy_mem l
    · rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h_eq, hy_prod]
    · rw [List.ofFn_succ', List.prod_concat] at hx_prod
      have hν' := prod_ofFn_mem_unipotentBelow fun l : Fin j ↦ hx_mem l.castSucc
      have h_cross : ν * (List.ofFn fun l : Fin j ↦ x l.castSucc).prod =
          γ⁻¹ * (x (Fin.last j))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hx_prod, h_eq, mul_inv_cancel_left]
      have h_one : ν * (List.ofFn fun l : Fin j ↦ x l.castSucc).prod = 1 :=
        Subgroup.disjoint_def.1 (disjoint_floorFixingSubgroup_unipotentBelow j)
          (h_cross ▸ mul_mem (inv_mem hγ) (inv_mem (mem_floorUnipotent.1 (hx_mem (Fin.last j))).1))
          (mul_mem hν hν')
      -- `Fin.init x l` is `x l.castSucc` by definition.
      have h_init : Fin.init x = y :=
        hy_unique _ ⟨fun l ↦ hx_mem l.castSucc, inv_eq_of_mul_eq_one_right h_one⟩
      have h_last : x (Fin.last j) = γ⁻¹ := by
        rw [h_one, eq_comm, mul_inv_eq_one] at h_cross
        exact h_cross.symm
      rw [← h_init, ← h_last, Fin.snoc_init_self]

include hT hτ in
/-- **`U = 𝒩_0 ⋯ 𝒩_{ϱ-1}` with unique factors.** -/
theorem existsUnique_prod_ofFn_of_mem_besselU {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) :
    ∃! x : Fin ϱ → unitaryGroupOf (splitGram ϱ T),
      (∀ l : Fin ϱ, x l ∈ floorUnipotent ϱ T l) ∧ u = (List.ofFn x).prod :=
  existsUnique_prod_ofFn_of_mem_unipotentBelow hT hτ ((unipotentBelow_eq_besselU le_rfl).ge hu)

include hT hτ in
/-- **`S = U H`.** Let `T` be hermitian and `τ + star τ = 1`. The Bessel subgroup `S` consists of
the products `u h` with `u ∈ U` and `h ∈ H`. -/
theorem mem_besselS_iff_exists_mul {s : unitaryGroupOf (splitGram ϱ T)} :
    s ∈ besselS ϱ T ↔ ∃ u ∈ besselU ϱ T, ∃ h ∈ besselH ϱ T, s = u * h := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · -- `s = h ν = (h ν h⁻¹) h`, and `H ⊆ S` normalises `U`.
    obtain ⟨h, hh, ν, hν, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hτ hs
    have hνU : ν ∈ besselU ϱ T := unipotentBelow_le_besselU _ hν
    exact ⟨h * ν * h⁻¹, conj_mem_besselU_of_mem_besselS (besselH_le_besselS hh) hνU, h, hh,
      (inv_mul_cancel_right (h * ν) h).symm⟩
  · rintro ⟨u, hu, h, hh, rfl⟩
    exact mul_mem (besselU_le_partialUnitriangularSubgroup _ hu) (besselH_le_besselS hh)

include hT hτ in
/-- Conjugation by an element of the Bessel subgroup `S` maps `U⁰` into itself. -/
theorem conj_mem_besselU0_of_mem_besselS {s u : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) (hu : u ∈ besselU0 ϱ T) : s * u * s⁻¹ ∈ besselU0 ϱ T := by
  obtain ⟨hU, hF⟩ := (mem_besselU0 ϱ T).1 hu
  refine (mem_besselU0 ϱ T).2 ⟨conj_mem_besselU_of_mem_besselS hs hU,
    (mem_frameFixingSubgroup ϱ T).2 fun i j ⟨b, hb⟩ ↦ ?_⟩
  subst hb
  -- Write `s⁻¹ = v h` with `v ∈ U` and `h ∈ H`. Then `h` fixes `f_b`, `v f_b` is a combination of
  -- frame vectors, which `u` fixes, so `s u s⁻¹ f_b = s v f_b = s s⁻¹ f_b = f_b`.
  obtain ⟨v, hv, h, hh, hvh⟩ := (mem_besselS_iff_exists_mul hT hτ).1 (inv_mem hs)
  have hhf : ((h : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
      Pi.single (besselFrame b) 1 = Pi.single (besselFrame b) 1 :=
    mulVec_single_one_eq_single_one_iff.2 fun i ↦
      (mem_floorFixingSubgroup ϱ T).1 hh i _ (by rw [besselFloor_besselFrame]; exact b.is_lt)
  have huv : ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
      (((v : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (besselFrame b) 1) =
      ((v : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (besselFrame b) 1 := by
    refine mulVec_eq_self_of_forall fun k hk i ↦ ?_
    by_cases hkf : k ∈ Set.range besselFrame
    · exact (mem_frameFixingSubgroup ϱ T).1 hF i k hkf
    · refine absurd ?_ hk
      have hkb : k ≠ besselFrame b := fun h ↦ hkf ⟨b, h.symm⟩
      rw [mulVec_single_one, col_apply,
        apply_besselFrame_of_mem_partialUnitriangularSubgroup_of_forall
          (besselU_le_partialUnitriangularSubgroup _ hv) b.is_lt fun a ha ↦ absurd ⟨a, ha⟩ hkf,
        one_apply_ne hkb]
  have hs' : (((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (besselFrame b) 1 =
      ((v : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (besselFrame b) 1 := by
    rw [hvh, Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, hhf]
  refine mulVec_single_one_eq_single_one_iff.1 ?_ i
  simp only [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec]
  rw [hs', huv, ← hs']
  rw [mulVec_mulVec, Subgroup.coe_inv, Units.mul_inv, one_mulVec]

include hT hτ in
/-- **`S` normalises `U⁰`.** -/
theorem besselS_le_normalizer_besselU0 :
    besselS ϱ T ≤ Subgroup.normalizer (besselU0 ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) := by
  refine fun s hs ↦ Subgroup.mem_normalizer_iff.2 fun u ↦
    ⟨conj_mem_besselU0_of_mem_besselS hT hτ hs, fun hu ↦ ?_⟩
  simpa [mul_assoc] using conj_mem_besselU0_of_mem_besselS hT hτ (inv_mem hs) hu

end Factorisation

end TauCeti
