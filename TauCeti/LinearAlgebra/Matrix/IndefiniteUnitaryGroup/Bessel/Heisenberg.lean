/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.SiegelTransvection
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Star.Pi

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

* `ν_a(v, β) ∈ 𝒩_a`, and every element of `𝒩_a` is some `ν_a(v, β)`, with unique parameters;
* `ν_a(0, 0) = 1`, `ν_a(v, β) ν_a(v', β') = ν_a(v + v', β + β' + τ h(v', v) - star τ h(v, v'))` and
  `ν_a(v, β)⁻¹ = ν_a(-v, -β + (τ - star τ) h(v, v))`;
* `u ↦ u e*_a` is a bijection from `𝒩_a` onto the vectors `y ∈ V_a` with `h(y, y) = 0` and
  `h(e_a, y) = 1`;
* every `u ∈ 𝒩_{<j}` is a product `u₀ u₁ ⋯ u_{j-1}` with `u_l ∈ 𝒩_l` and unique factors; in
  particular `U = 𝒩₀ ⋯ 𝒩_{ϱ-1}` with unique factors;
* `S = U H`.

The split form need not be invertible. Only the parametrisation by `β` needs `τ`: the structural
results use the Siegel transformations `S(e_a, v, c)` with `c + star c + h(v, v) = 0`, which lie in
`𝒩_a` as well. These factorisations are the induction along the floors on which the big cell of
`G_T` and the invariant measures on `U` are built; that `S` normalises `U⁰` is
`TauCeti.besselS_le_normalizer_besselU0`.

## Main definitions

* `TauCeti.heisenbergElement hT hτ a v hv β hβ`: the Heisenberg element `ν_a(v, β)`.

## Main results

* `TauCeti.siegelTransvection_single_inl_mulVec`, `TauCeti.siegelTransvection_single_inl_apply`,
  `TauCeti.siegelTransvection_single_inl_mem_floorUnipotent`: the action and the entries of the
  Siegel transformation `S(e_a, v, c)`, which lies in `𝒩_a` for `v ∈ V_{a+1}`.
* `TauCeti.heisenbergElement_mulVec`, `TauCeti.heisenbergElement_mulVec_eStar`,
  `TauCeti.heisenbergElement_apply`: the action and the entries of `ν_a(v, β)`.
* `TauCeti.heisenbergElement_mem_floorUnipotent`,
  `TauCeti.mem_floorUnipotent_iff_exists_eq_heisenbergElement`: `𝒩_a` is the set of the
  `ν_a(v, β)`; `TauCeti.heisenbergElement_inj`: the parameters are unique.
* `TauCeti.heisenbergElement_zero`, `TauCeti.heisenbergElement_mul`,
  `TauCeti.heisenbergElement_inv`: the group law in the parameters.
* `TauCeti.bijOn_mulVec_eStar_floorUnipotent`: `u ↦ u e*_a` maps `𝒩_a` bijectively onto the
  isotropic `y ∈ V_a` with `h(e_a, y) = 1`.
* `TauCeti.exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent`,
  `TauCeti.exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow`: an element of `Q_j` is `γ ν`
  with `γ ∈ H_j` and `ν ∈ 𝒩_{<j}`, obtained by peeling off one floor at a time.
* `TauCeti.existsUnique_prod_ofFn_of_mem_unipotentBelow`,
  `TauCeti.existsUnique_prod_ofFn_of_mem_besselU`: `𝒩_{<j} = 𝒩₀ ⋯ 𝒩_{j-1}` and
  `U = 𝒩₀ ⋯ 𝒩_{ϱ-1}`, with unique factors.
* `TauCeti.mem_besselS_iff_exists_mul`: `S = U H`.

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
`New.Floors.FloorGroups.existsUnique_prod_of_mem_besselU`, `New.mem_besselS`).
* M. Eichler, *Quadratische Formen und orthogonale Gruppen*, Grundlehren der mathematischen
  Wissenschaften 63, Springer (1952), for Eichler transformations.
-/

public section

open Matrix

namespace TauCeti

/-! ### The Siegel transformations `S(e_a, v, c)` -/

section Siegel

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {a : Fin ϱ}

/-- The Siegel transformation `S(e_a, v, c)` of the split form sends `w` to
`w + w(e*_a) v + (c w(e*_a) - h(v, w)) e_a`. -/
theorem siegelTransvection_single_inl_mulVec (v : BesselIndex ϱ κ → R) (c : R)
    (w : BesselIndex ϱ κ → R) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v c *ᵥ w =
      w + w (.inr (.inr a)) • v +
        (c * w (.inr (.inr a)) - star v ⬝ᵥ splitGram ϱ T *ᵥ w) • Pi.single (.inl a) 1 := by
  rw [siegelTransvection_mulVec, starRingEnd_comp_eq_star, starRingEnd_comp_eq_star,
    star_single_inl_dotProduct_splitGram_mulVec]
  module

/-- The entry `(i, j)` of the Siegel transformation `S(e_a, v, c)` of the split form is
`δ_{ij} + δ_{e*_a, j} (v_i + c δ_{i, e_a}) - (star v J)_j δ_{i, e_a}`, where `J` is the Gram
matrix of the split form. -/
theorem siegelTransvection_single_inl_apply (v : BesselIndex ϱ κ → R) (c : R)
    (i j : BesselIndex ϱ κ) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v c i j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j +
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr a)) j *
          (v i + c * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a)) -
        (star v ᵥ* splitGram ϱ T) j *
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) := by
  have h := congrFun (siegelTransvection_single_inl_mulVec (T := T) (a := a) v c (Pi.single j 1)) i
  rw [mulVec_single_one, col_apply] at h
  rw [h, dotProduct_mulVec (star v) _ (Pi.single j 1), dotProduct_single_one]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  ring

/-- **The Siegel transformation `S(e_a, v, c)` lies in `𝒩_a`** for a vector `v` supported on the
floors above `a`. -/
theorem siegelTransvection_single_inl_mem_floorUnipotent (hJ : (splitGram ϱ T).IsHermitian)
    (hx : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = 0) {v : BesselIndex ϱ κ → R}
    (hxv : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ v = 0) {c : R}
    (hc : c + star c + star v ⬝ᵥ splitGram ϱ T *ᵥ v = 0) (hv : ∀ i, besselFloor i ≤ a → v i = 0) :
    unitaryGroupOf.siegelTransvection hJ hx hxv hc ∈ floorUnipotent ϱ T a := by
  -- The entries of `star v J` vanish on the floors at most `a`.
  have hvJ {j : BesselIndex ϱ κ} (hj : besselFloor j ≤ a) : (star v ᵥ* splitGram ϱ T) j = 0 :=
    vecMul_splitGram_apply_eq_zero_of_besselFloor_le T a.is_lt
      (fun i hi ↦ by rw [Pi.star_apply, hv i hi, star_zero]) hj
  refine mem_floorUnipotent.2 ⟨(mem_floorFixingSubgroup ϱ T).2 fun i j hj ↦ ?_,
    mem_unipotentBelow.2 fun i j hij ↦ ?_⟩
  · have hj' : (.inr (.inr a) : BesselIndex ϱ κ) ≠ j := by
      rintro rfl
      simp at hj
    rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_single_inl_apply,
      one_apply_ne hj', hvJ hj.le]
    ring
  · rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_single_inl_apply]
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

/-- An isotropic vector `y` supported on the floors at least `a` with `h(e_a, y) = 1` is the
image of `e*_a` under the Siegel transformation `S(e_a, v, y(e_a))`, where `v` is the part of `y`
on the floors above `a`, and `y(e_a) + star y(e_a) + h(v, v) = 0`. -/
theorem exists_siegelTransvection_single_inl_mulVec_eStar_eq (hT : T.IsHermitian)
    {y : BesselIndex ϱ κ → R} (h₀ : ∀ j, besselFloor j < a → y j = 0)
    (h₁ : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1)
    (h₂ : star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0) :
    ∃ v : BesselIndex ϱ κ → R, (∀ i, besselFloor i ≤ a → v i = 0) ∧
      y (.inl a) + star (y (.inl a)) + star v ⬝ᵥ splitGram ϱ T *ᵥ v = 0 ∧
      (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v (y (.inl a)) *ᵥ
        Pi.single (.inr (.inr a)) 1 = y := by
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
  have hve : star v ⬝ᵥ splitGram ϱ T *ᵥ Pi.single (.inr (.inr a)) 1 = 0 :=
    star_dotProduct_splitGram_mulVec_eq_zero_of_besselFloor T a.is_lt hv fun i hi ↦
      Pi.single_eq_of_ne (by rintro rfl; simp at hi) _
  refine ⟨v, hv, ?_, ?_⟩
  · rw [← h₂, ← hxx, hy]
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, hxv, hvx]
    ring
  · rw [siegelTransvection_single_inl_mulVec, hve, Pi.single_eq_same, one_smul, mul_one, sub_zero]
    conv_rhs => rw [hy, hx_def]
    module

end Siegel

/-! ### The Heisenberg elements -/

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
  rw [val_heisenbergElement, siegelTransvection_single_inl_mulVec]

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
  rw [val_heisenbergElement, siegelTransvection_single_inl_apply]

/-- **`ν_a(v, β)` lies in `𝒩_a`.** -/
theorem heisenbergElement_mem_floorUnipotent :
    heisenbergElement hT hτ a v hv β hβ ∈ floorUnipotent ϱ T a :=
  siegelTransvection_single_inl_mem_floorUnipotent _ _ _ _ hv

/-- **The parameters of a Heisenberg element are unique**: `ν_a(v, β) = ν_a(v', β')` exactly when
`v = v'` and `β = β'`. -/
theorem heisenbergElement_inj {v' : BesselIndex ϱ κ → R} {hv' : ∀ i, besselFloor i ≤ a → v' i = 0}
    {β' : R} {hβ' : star β' = -β'} :
    heisenbergElement hT hτ a v hv β hβ = heisenbergElement hT hτ a v' hv' β' hβ' ↔
      v = v' ∧ β = β' := by
  refine ⟨fun h ↦ ?_, fun ⟨hvv, hββ⟩ ↦ by subst hvv hββ; rfl⟩
  -- Compare the images of `e*_a`: `v` is their part on the floors above `a`, and `β - τ h(v, v)`
  -- their entry at `e_a`.
  have he := heisenbergElement_mulVec_eStar (hT := hT) (hτ := hτ) (hv := hv) (hβ := hβ)
  rw [h, heisenbergElement_mulVec_eStar] at he
  obtain rfl : v = v' := by
    ext i
    by_cases hi : besselFloor i ≤ a
    · rw [hv i hi, hv' i hi]
    · have h₁ : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
      have h₂ : i ≠ .inl a := by rintro rfl; simp at hi
      simpa [h₁, h₂] using (congrFun he i).symm
  have hea := congrFun he (.inl a)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (.inl a : BesselIndex ϱ κ) ≠ .inr (.inr a) by simp),
    hv _ (show besselFloor (.inl a : BesselIndex ϱ κ) ≤ a by simp), add_zero, zero_add,
    mul_one, sub_left_inj] at hea
  exact ⟨rfl, hea.symm⟩

end Heisenberg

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
  obtain ⟨v, hv, hiso, hy⟩ := exists_siegelTransvection_single_inl_mulVec_eStar_eq hT h₀ h₁ h₂
  have hvv := (isHermitian_splitGram (ϱ := ϱ) hT).star_dotProduct_mulVec_comm v v
  refine ⟨v, hv, y (.inl a) + τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v), ?_, ?_⟩
  · rw [star_add, star_mul', hvv]
    linear_combination hiso + (star v ⬝ᵥ splitGram ϱ T *ᵥ v) * hτ
  · rwa [val_heisenbergElement, add_sub_cancel_right]

include hT in
/-- **`𝒩_a` is parametrised by the image of `e*_a`.** Let `T` be hermitian. For `a < ϱ`, the map
`u ↦ u e*_a` is a bijection from `𝒩_a` onto the isotropic vectors `y` supported on the floors at
least `a` with `h(e_a, y) = 1`. -/
theorem bijOn_mulVec_eStar_floorUnipotent (a : Fin ϱ) :
    Set.BijOn (fun u : unitaryGroupOf (splitGram ϱ T) ↦
        ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
          Pi.single (.inr (.inr a)) 1)
      (floorUnipotent ϱ T a)
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1} := by
  refine ⟨fun u hu ↦ ⟨fun j hj ↦ ?_, ?_, ?_⟩, fun u hu u' hu' huu' ↦ ?_, fun y ⟨h₀, h₂, h₁⟩ ↦ ?_⟩
  · dsimp only
    obtain ⟨hH, hN⟩ := mem_floorUnipotent.1 hu
    have hja : j ≠ .inl a := by rintro rfl; simp at hj
    have hjs : j ≠ .inr (.inr a) := by rintro rfl; simp at hj
    rw [mulVec_single_one, col_apply,
      apply_eStar_col_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup
        (unipotentBelow_le_partialUnitriangularSubgroup _ _ hN) hH hj.le hja,
      one_apply_ne hjs]
  · dsimp only
    rw [(mem_unitaryGroupOf_iff_forall_dotProduct.1 u.property) _ _,
      star_single_eStar_dotProduct_splitGram_mulVec]
    simp
  · dsimp only
    obtain ⟨hH, hN⟩ := mem_floorUnipotent.1 hu
    rw [star_single_inl_dotProduct_splitGram_mulVec, mulVec_single_one, col_apply,
      apply_eStar_col_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup
        (unipotentBelow_le_partialUnitriangularSubgroup _ _ hN) hH (by simp) (by simp),
      one_apply_eq]
  · -- `u⁻¹ u'` lies in `H_{a+1} ∩ 𝒩_{<a+1}`, which is trivial.
    dsimp only at huu'
    obtain ⟨hH', hN'⟩ := mem_floorUnipotent.1 hu'
    refine inv_mul_eq_one.1 (Subgroup.disjoint_def.1
      (disjoint_floorFixingSubgroup_unipotentBelow (a + 1))
      (inv_mul_mem_floorFixingSubgroup_succ
        (unipotentBelow_le_partialUnitriangularSubgroup _ _ hN') hH' hu huu')
      (mul_mem (inv_mem (mem_floorUnipotent.1 hu).2) hN'))
  · obtain ⟨v, hv, hc, hy⟩ := exists_siegelTransvection_single_inl_mulVec_eStar_eq hT h₀ h₁ h₂
    have hx : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ
        splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = 0 := by
      rw [star_single_inl_dotProduct_splitGram_mulVec]; simp
    have hxv : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
      rw [star_single_inl_dotProduct_splitGram_mulVec]; exact hv _ (besselFloor_eStar a).le
    exact ⟨_, siegelTransvection_single_inl_mem_floorUnipotent (isHermitian_splitGram hT) hx hxv
      hc hv, by dsimp only; rwa [unitaryGroupOf.val_siegelTransvection]⟩

/-- **`𝒩_a` is the group of the Heisenberg elements of the floor `a`.** Let `T` be hermitian and
`τ + star τ = 1`. For `a < ϱ`, an isometry lies in `𝒩_a` exactly when it is `ν_a(v, β)` for a
vector `v` supported on the floors above `a` and some `β` with `star β = -β`. -/
theorem mem_floorUnipotent_iff_exists_eq_heisenbergElement {u : unitaryGroupOf (splitGram ϱ T)} :
    u ∈ floorUnipotent ϱ T a ↔ ∃ (v : BesselIndex ϱ κ → R) (hv : ∀ i, besselFloor i ≤ a → v i = 0)
      (β : R) (hβ : star β = -β), u = heisenbergElement hT hτ a v hv β hβ := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨h₀, h₂, h₁⟩ := (bijOn_mulVec_eStar_floorUnipotent hT a).mapsTo hu
    obtain ⟨v, hv, β, hβ, hy⟩ := exists_heisenbergElement_mulVec_eStar_eq hT hτ h₀ h₁ h₂
    exact ⟨v, hv, β, hβ, (bijOn_mulVec_eStar_floorUnipotent hT a).injOn hu
      heisenbergElement_mem_floorUnipotent hy.symm⟩
  · rintro ⟨v, hv, β, hβ, rfl⟩
    exact heisenbergElement_mem_floorUnipotent

end Parametrisation

/-! ### The group law of the Heisenberg elements -/

section GroupLaw

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {τ : R} {hT : T.IsHermitian} {hτ : τ + star τ = 1}
  {a : Fin ϱ} {v : BesselIndex ϱ κ → R} {hv : ∀ i, besselFloor i ≤ a → v i = 0} {β : R}
  {hβ : star β = -β}

/-- `ν_a(0, 0) = 1`. -/
theorem heisenbergElement_zero :
    heisenbergElement hT hτ a 0 (fun _ _ ↦ rfl) 0 (by rw [star_zero, neg_zero]) = 1 :=
  (bijOn_mulVec_eStar_floorUnipotent hT a).injOn heisenbergElement_mem_floorUnipotent
    (one_mem _) (by
      rw [heisenbergElement_mulVec_eStar, Subgroup.coe_one, Units.val_one, one_mulVec]
      simp)

/-- **The group law of the Heisenberg elements**:
`ν_a(v, β) ν_a(v', β') = ν_a(v + v', β + β' + τ h(v', v) - star τ h(v, v'))`. -/
theorem heisenbergElement_mul {v' : BesselIndex ϱ κ → R}
    {hv' : ∀ i, besselFloor i ≤ a → v' i = 0} {β' : R} {hβ' : star β' = -β'} :
    heisenbergElement hT hτ a v hv β hβ * heisenbergElement hT hτ a v' hv' β' hβ' =
      heisenbergElement hT hτ a (v + v') (fun i hi ↦ by rw [Pi.add_apply, hv i hi, hv' i hi,
          add_zero])
        (β + β' + (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v) -
          star τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v')))
        (by
          rw [star_add, star_add, star_sub, star_mul', star_mul', star_star, hβ, hβ',
            (isHermitian_splitGram hT).star_dotProduct_mulVec_comm,
            (isHermitian_splitGram hT).star_dotProduct_mulVec_comm]
          ring) := by
  -- This is the multiplication law of the Siegel transformations `S(e_a, ·, ·)`.
  refine Subtype.ext <| Units.ext ?_
  rw [Subgroup.coe_mul, Units.val_mul, val_heisenbergElement, val_heisenbergElement,
    val_heisenbergElement, siegelTransvection_mul_siegelTransvection
      (by rw [starRingEnd_comp_eq_star, star_single_inl_dotProduct_splitGram_mulVec]; simp)
      (by rw [starRingEnd_comp_eq_star, star_single_inl_dotProduct_splitGram_mulVec]
          exact hv' _ (besselFloor_eStar a).le)
      (by rw [starRingEnd_comp_eq_star]
          exact star_dotProduct_splitGram_mulVec_eq_zero_of_besselFloor T a.is_lt hv fun i hi ↦
            Pi.single_eq_of_ne (by rintro rfl; simp at hi) _),
    starRingEnd_comp_eq_star]
  congr 1
  simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add]
  linear_combination (star v ⬝ᵥ splitGram ϱ T *ᵥ v') * hτ

/-- The inverse of a Heisenberg element: `ν_a(v, β)⁻¹ = ν_a(-v, -β + (τ - star τ) h(v, v))`. -/
theorem heisenbergElement_inv :
    (heisenbergElement hT hτ a v hv β hβ)⁻¹ =
      heisenbergElement hT hτ a (-v) (fun i hi ↦ by rw [Pi.neg_apply, hv i hi, neg_zero])
        (-β + (τ - star τ) * (star v ⬝ᵥ splitGram ϱ T *ᵥ v))
        (by
          rw [star_add, star_neg, star_mul', star_sub, star_star, hβ,
            (isHermitian_splitGram hT).star_dotProduct_mulVec_comm]
          ring) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [heisenbergElement_mul]
  refine (heisenbergElement_inj.2 ⟨add_neg_cancel v, ?_⟩).trans heisenbergElement_zero
  simp only [star_neg, neg_dotProduct, mulVec_neg, dotProduct_neg]
  ring

end GroupLaw

/-! ### The factorisation of `𝒩_{<j}`, and the Bessel subgroup -/

section Factorisation

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (hT : T.IsHermitian)

include hT in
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
    · have hja : j ≠ .inl a := by rintro rfl; simp at hj
      have hjs : j ≠ .inr (.inr a) := by rintro rfl; simp at hj
      rw [mulVec_single_one, col_apply,
        apply_eStar_col_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup hQ' hH'
          hj.le hja,
        one_apply_ne hjs]
    · rw [(mem_unitaryGroupOf_iff_forall_dotProduct.1 (s⁻¹).property) _ _,
        star_single_eStar_dotProduct_splitGram_mulVec]
      simp
    · rw [star_single_inl_dotProduct_splitGram_mulVec, mulVec_single_one, col_apply,
        apply_eStar_col_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup hQ' hH'
          (by simp) (by simp),
        one_apply_eq]
  obtain ⟨ν, hν, hνs⟩ := (bijOn_mulVec_eStar_floorUnipotent hT a).surjOn hy
  refine ⟨s * ν, ?_, ν⁻¹, inv_mem hν, (mul_inv_cancel_right s ν).symm⟩
  rw [← Subgroup.inv_mem_iff, _root_.mul_inv_rev]
  exact inv_mul_mem_floorFixingSubgroup_succ hQ' hH' hν hνs

include hT in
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
      exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent hT hγQ hγ
    exact ⟨γ', hγ', μ * ν, mul_mem (mem_floorUnipotent.1 hμ).2 hν', mul_assoc _ _ _⟩

include hT in
/-- **`𝒩_{<j} = 𝒩_0 ⋯ 𝒩_{j-1}` with unique factors.** Let `T` be hermitian. Every element `u` of
`𝒩_{<j}` is a product `u₀ u₁ ⋯ u_{j-1}` with `u_l ∈ 𝒩_l`, and the factors are unique. -/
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
    obtain ⟨γ, hγ, ν, hν, h_inv⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT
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
      -- Both factorisations of `u` are through `𝒩_{<j}` and `H_j`, which intersect trivially.
      have h := ((Subgroup.mul_injective_of_disjoint
        (disjoint_floorFixingSubgroup_unipotentBelow j).symm).eq_iff
          (a := (⟨_, prod_ofFn_mem_unipotentBelow fun l : Fin j ↦ hx_mem l.castSucc⟩,
            ⟨_, (mem_floorUnipotent.1 (hx_mem (Fin.last j))).1⟩))
          (b := (⟨_, inv_mem hν⟩, ⟨_, inv_mem hγ⟩))).1 (hx_prod.symm.trans h_eq)
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      -- `Fin.init x l` is `x l.castSucc` by definition.
      have h_init : Fin.init x = y := hy_unique _ ⟨fun l ↦ hx_mem l.castSucc, h.1.symm⟩
      rw [← h_init, ← h.2, Fin.snoc_init_self]

include hT in
/-- **`U = 𝒩_0 ⋯ 𝒩_{ϱ-1}` with unique factors.** -/
theorem existsUnique_prod_ofFn_of_mem_besselU {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) :
    ∃! x : Fin ϱ → unitaryGroupOf (splitGram ϱ T),
      (∀ l : Fin ϱ, x l ∈ floorUnipotent ϱ T l) ∧ u = (List.ofFn x).prod :=
  existsUnique_prod_ofFn_of_mem_unipotentBelow hT ((unipotentBelow_eq_besselU le_rfl).ge hu)

include hT in
/-- **`S = U H`.** Let `T` be hermitian. The Bessel subgroup `S` consists of the products `u h`
with `u ∈ U` and `h ∈ H`. -/
theorem mem_besselS_iff_exists_mul {s : unitaryGroupOf (splitGram ϱ T)} :
    s ∈ besselS ϱ T ↔ ∃ u ∈ besselU ϱ T, ∃ h ∈ besselH ϱ T, s = u * h := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · -- `s = h ν = (h ν h⁻¹) h`, and `H ⊆ S` normalises `U`.
    obtain ⟨h, hh, ν, hν, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hs
    have hνU : ν ∈ besselU ϱ T := unipotentBelow_le_besselU _ hν
    exact ⟨h * ν * h⁻¹, conj_mem_besselU_of_mem_besselS (besselH_le_besselS hh) hνU, h, hh,
      (inv_mul_cancel_right (h * ν) h).symm⟩
  · rintro ⟨u, hu, h, hh, rfl⟩
    exact mul_mem (besselU_le_partialUnitriangularSubgroup _ hu) (besselH_le_besselS hh)

end Factorisation

end TauCeti
