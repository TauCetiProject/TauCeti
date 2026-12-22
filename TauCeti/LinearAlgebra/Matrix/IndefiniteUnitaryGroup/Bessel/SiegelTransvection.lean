/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.SiegelTransvection
import TauCeti.Algebra.Star.Pi

/-!
# Siegel transformations along the hyperbolic basis in the unipotent Bessel group

Let `J` be the split form of `ϱ` hyperbolic planes `⟨e_a, e*_a⟩` and a middle block `T`, with
`h(y, y') = star y ⬝ᵥ J *ᵥ y'`, frame `f = (e₀, …, e_{ϱ-1}, z)` and unipotent Bessel group `U`
(`TauCeti.besselU`). For `x` in the span of the `e_a`, the Siegel (Eichler) transformation
`S(x, w, c) : y ↦ y + h(x, y) (w + c x) - h(w, y) x` (`Matrix.unitaryGroupOf.siegelTransvection`)
lies in `U` as soon as the coordinate `x_{e_a}` and the coordinate `w_{e*_b}` are never both nonzero
for `b ≤ a`; in particular when `x` is a combination of the `e_b` with `b < a` and `w` is orthogonal
to these `e_b`. The sum `σ` of its entries just above the diagonal on the frame
(`TauCeti.besselSimpleRootSum`) is `-Σ_a x_{e_a} h(w, f_{a+1})`.

## Main results

* `TauCeti.siegelTransvection_splitGram_apply`: the entries of `S(x, w, c)`.
* `TauCeti.siegelTransvection_mem_besselU`, `TauCeti.siegelTransvection_mem_besselU_of_lt`:
  `S(x, w, c) ∈ U`.
* `TauCeti.besselSimpleRootSum_siegelTransvection`: the value of `σ` on `S(x, w, c)`.

Adapted from `New.exists_mem_besselU_eq_eichlerMap` and the private lemmas
`New.eichlerMap_inl_zero_mem_besselU` and `New.simpleRootSum_eq_of_eq_eichlerMap_inl_zero`
(`src/New/Spanning/Unfolding/BesselLevelStructure.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. The Eichler map `y ↦ y + h(v, y) x - h(x, y) (v + ς x)` there is `S(x, -v, -ς)`.
-/

public section

open Matrix

namespace TauCeti

section SiegelUnipotent

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The entry `(i, j)` of the Siegel transformation `S(x, w, c)` of the split form is
`δ_{ij} + (w_i + c x_i) (star x J)_j - x_i (star w J)_j`. -/
theorem siegelTransvection_splitGram_apply (x w : BesselIndex ϱ κ → R) (c : R)
    (i j : BesselIndex ϱ κ) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 x w c i j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j +
        (w i + c * x i) * (star x ᵥ* splitGram ϱ T) j - x i * (star w ᵥ* splitGram ϱ T) j := by
  simp [siegelTransvection_def, vecMulVec_apply, starRingEnd_comp_eq_star]

omit [DecidableEq κ] in
/-- For `x` in the span of the `e_a`, the form `h(x, ·)` reads only the `e*`-coordinates:
`(star x J)_j` vanishes unless `j` is some `e*_a`. -/
theorem star_vecMul_splitGram_eq_zero_of_apply_inr_eq_zero {x : BesselIndex ϱ κ → R}
    (hx : ∀ i, x (.inr i) = 0) {j : BesselIndex ϱ κ} (hj : ∀ a : Fin ϱ, j ≠ .inr (.inr a)) :
    (star x ᵥ* splitGram ϱ T) j = 0 := by
  rcases j with a | k | a
  · simp [hx]
  · simp [vecMul, dotProduct, Fintype.sum_sum_type, hx]
  · exact absurd rfl (hj a)

/-- **Siegel transformations along the `e_a` in `U`.** Let `x` lie in the span of the `e_a`, and
suppose that `x_{e_a}` and `w_{e*_b}` are never both nonzero for `b ≤ a`. Then the Siegel
transformation `S(x, w, c) : y ↦ y + h(x, y) (w + c x) - h(w, y) x` lies in the unipotent Bessel
group `U`. -/
theorem siegelTransvection_mem_besselU (hJ : (splitGram ϱ T).IsHermitian)
    {x w : BesselIndex ϱ κ → R} {c : R} (hx : star x ⬝ᵥ splitGram ϱ T *ᵥ x = 0)
    (hxw : star x ⬝ᵥ splitGram ϱ T *ᵥ w = 0) (hc : c + star c + star w ⬝ᵥ splitGram ϱ T *ᵥ w = 0)
    (hxe : ∀ i, x (.inr i) = 0)
    (hlow : ∀ a b : Fin ϱ, b ≤ a → x (.inl a) = 0 ∨ w (.inr (.inr b)) = 0) :
    unitaryGroupOf.siegelTransvection hJ hx hxw hc ∈ besselU ϱ T := by
  refine (mem_besselU_iff_forall_le ϱ T).2 fun i j hij ↦ ?_
  rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_splitGram_apply]
  -- Both products vanish: in each, the coefficient of `x` and a coordinate `e*_b` of `w` meet
  -- with `b ≤ a`, or a coordinate of `x` off the `e_a` appears.
  have h₁ : (w i + c * x i) * (star x ᵥ* splitGram ϱ T) j = 0 := by
    rcases j with d | k | d
    · simp [hxe]
    · rw [star_vecMul_splitGram_eq_zero_of_apply_inr_eq_zero hxe (by simp), mul_zero]
    · rw [vecMul_splitGram_apply_eStar, Pi.star_apply]
      rcases i with b | k | b
      · simp only [splitLevel_inl, splitLevel_eStar] at hij
        omega
      · simp only [splitLevel_middle, splitLevel_eStar] at hij
        omega
      · simp only [splitLevel_eStar] at hij
        rw [hxe, mul_zero, add_zero]
        rcases hlow d b (Fin.le_def.2 (by omega)) with h | h <;> simp [h]
  have h₂ : x i * (star w ᵥ* splitGram ϱ T) j = 0 := by
    rcases i with a | i
    · rcases j with d | k | d
      · rw [vecMul_splitGram_apply_inl, Pi.star_apply]
        simp only [splitLevel_inl] at hij
        rcases hlow a d (Fin.le_def.2 hij) with h | h <;> simp [h]
      · simp only [splitLevel_inl, splitLevel_middle] at hij
        omega
      · simp only [splitLevel_inl, splitLevel_eStar] at hij
        omega
    · rw [hxe, zero_mul]
  rw [h₁, h₂, add_zero, sub_zero]

/-- The sum `σ` of the entries just above the diagonal on the frame of a Siegel transformation
`S(x, w, c)` along `x` in the span of the `e_a` is `-Σ_a x_{e_a} h(w, f_{a+1})`. -/
theorem besselSimpleRootSum_siegelTransvection (hJ : (splitGram ϱ T).IsHermitian)
    {x w : BesselIndex ϱ κ → R} {c : R} (hx : star x ⬝ᵥ splitGram ϱ T *ᵥ x = 0)
    (hxw : star x ⬝ᵥ splitGram ϱ T *ᵥ w = 0) (hc : c + star c + star w ⬝ᵥ splitGram ϱ T *ᵥ w = 0)
    (hxe : ∀ i, x (.inr i) = 0) :
    besselSimpleRootSum (unitaryGroupOf.siegelTransvection hJ hx hxw hc) =
      -∑ a : Fin ϱ, x (.inl a) * (star w ᵥ* splitGram ϱ T) (besselFrame a.succ) := by
  rw [besselSimpleRootSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_splitGram_apply,
    Matrix.one_apply_ne (besselFrame_injective.ne (Fin.castSucc_lt_succ (i := a)).ne),
    star_vecMul_splitGram_eq_zero_of_apply_inr_eq_zero hxe, besselFrame_castSucc]
  · ring
  · intro b
    generalize a.succ = k
    induction k using Fin.lastCases <;> simp [BesselIndex.z]

/-- The Siegel transformation `S(x, w, c)` lies in `U` when `x` is a combination of the `e_b` with
`b < a` and `w` is orthogonal to these `e_b`, that is, `w_{e*_b} = 0` for `b < a`. -/
theorem siegelTransvection_mem_besselU_of_lt (hJ : (splitGram ϱ T).IsHermitian)
    {x w : BesselIndex ϱ κ → R} {c : R} (hx : star x ⬝ᵥ splitGram ϱ T *ᵥ x = 0)
    (hxw : star x ⬝ᵥ splitGram ϱ T *ᵥ w = 0) (hc : c + star c + star w ⬝ᵥ splitGram ϱ T *ᵥ w = 0)
    (hxe : ∀ i, x (.inr i) = 0) {a : ℕ} (hxa : ∀ b : Fin ϱ, a ≤ b → x (.inl b) = 0)
    (hwa : ∀ b : Fin ϱ, (b : ℕ) < a → w (.inr (.inr b)) = 0) :
    unitaryGroupOf.siegelTransvection hJ hx hxw hc ∈ besselU ϱ T :=
  siegelTransvection_mem_besselU hJ hx hxw hc hxe fun b d hdb ↦
    (le_or_gt a b).imp (hxa b) fun hb ↦ hwa d (lt_of_le_of_lt (Fin.le_def.1 hdb) hb)

end SiegelUnipotent

end TauCeti
