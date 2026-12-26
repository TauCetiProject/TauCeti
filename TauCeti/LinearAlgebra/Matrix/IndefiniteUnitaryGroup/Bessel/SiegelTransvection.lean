/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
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

* `TauCeti.siegelTransvection_mem_besselU`, `TauCeti.siegelTransvection_mem_besselU_of_lt`:
  `S(x, w, c) ∈ U`.
* `TauCeti.besselSimpleRootSum_siegelTransvection`: the value of `σ` on `S(x, w, c)`.
* `TauCeti.exists_mem_besselU_siegelTransvection_besselFrameMatrix`: for `J` Hermitian, a
  combination `f x` of the frame vanishing above `j < ϱ` and `w` orthogonal to the first `j + 1`
  frame vectors, `S(f x, w, c) ∈ U` with `σ = -Σ_a x_a h(w, f_{a+1})`.

Adapted from `New.exists_mem_besselU_eq_eichlerMap` and the private lemmas
`New.eichlerMap_inl_zero_mem_besselU` and `New.simpleRootSum_eq_of_eq_eichlerMap_inl_zero`
(`src/New/Spanning/Unfolding/BesselLevelStructure.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. The Eichler map `y ↦ y + h(v, y) x - h(x, y) (v + ς x)` there is `S(x, -v, -ς)`.
The version along frame combinations is adapted from part of the proof of
`New.Filling.pairOccursAt_succ` (`src/New/Spanning/Unfolding/Climbing.lean`) at the same commit.
-/

public section

open Matrix

namespace TauCeti

section SiegelUnipotent

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

omit [Fintype κ] [DecidableEq κ] in
/-- For `x` in the span of the `e_a`, so is `star x`. -/
private theorem star_apply_inr_eq_zero {x : BesselIndex ϱ κ → R} (hx : ∀ i, x (.inr i) = 0)
    (i : (κ ⊕ Unit) ⊕ Fin ϱ) : star x (.inr i) = 0 := by
  rw [Pi.star_apply, hx, star_zero]

/-- The entry `(i, j)` of the Siegel transformation `S(x, w, c)` for the split form is
`δ_{ij} + (w_i + c x_i) (star x J)_j - x_i (star w J)_j`. -/
private theorem siegelTransvection_splitGram_one_apply (x w : BesselIndex ϱ κ → R) (c : R)
    (i j : BesselIndex ϱ κ) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 x w c i j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i j +
        (w i + c * x i) * (star x ᵥ* splitGram ϱ T) j - x i * (star w ᵥ* splitGram ϱ T) j := by
  rw [siegelTransvection_apply, starRingEnd_comp_eq_star, starRingEnd_comp_eq_star, one_mul]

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
  rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_splitGram_one_apply]
  -- Both products vanish: in each, the coefficient of `x` and a coordinate `e*_b` of `w` meet
  -- with `b ≤ a`, or a coordinate of `x` off the `e_a` appears.
  have h₁ : (w i + c * x i) * (star x ᵥ* splitGram ϱ T) j = 0 := by
    rcases j with d | k | d
    · simp [hxe]
    · rw [vecMul_splitGram_apply_eq_zero_of_apply_inr_eq_zero T (star_apply_inr_eq_zero hxe)
        (by simp), mul_zero]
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
  rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_splitGram_one_apply,
    Matrix.one_apply_ne (besselFrame_injective.ne (Fin.castSucc_lt_succ (i := a)).ne),
    vecMul_splitGram_apply_eq_zero_of_apply_inr_eq_zero T (star_apply_inr_eq_zero hxe),
    besselFrame_castSucc]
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

/-- **A Siegel transformation along a frame combination.** Let `J` be Hermitian, let `x` vanish
above `j < ϱ` and let `W` be orthogonal to the first `j + 1` frame vectors: `h(W, f_i) = 0` for
`i ≤ j`. Then for `c + star c + h(W, W) = 0` the Siegel transformation `S(f x, W, c)` lies in
`U`, and its value of `σ` is `-Σ_a x_a h(W, f_{a+1})`. -/
theorem exists_mem_besselU_siegelTransvection_besselFrameMatrix
    (hJ : (splitGram ϱ T).IsHermitian) {j : Fin ϱ} {x : Fin (ϱ + 1) → R}
    (hx : ∀ i, j.castSucc < i → x i = 0) {W : BesselIndex ϱ κ → R}
    (hm : ∀ i < j.succ, (star W ᵥ* splitGram ϱ T) (besselFrame i) = 0) {c : R}
    (hc : c + star c + star W ⬝ᵥ splitGram ϱ T *ᵥ W = 0) :
    ∃ u ∈ besselU ϱ T,
      besselSimpleRootSum u =
        -∑ a : Fin ϱ, x a.castSucc * (star W ᵥ* splitGram ϱ T) (besselFrame a.succ) ∧
      ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
        (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (besselFrameMatrix *ᵥ x) W c := by
  have hlast : x (Fin.last ϱ) = 0 := hx _ (Fin.castSucc_lt_last j)
  have hxe : ∀ i, (besselFrameMatrix (κ := κ) *ᵥ x) (.inr i) = 0 := by
    rintro ((i | ⟨⟩) | i) <;> simp [hlast]
  have hxx : star (besselFrameMatrix *ᵥ x) ⬝ᵥ splitGram ϱ T *ᵥ (besselFrameMatrix *ᵥ x) = 0 := by
    rw [dotProduct_mulVec]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with a | k
    · rw [vecMul_splitGram_apply_inl, Pi.star_apply, hxe, star_zero, zero_mul]
    · rw [hxe, mul_zero]
  have hxw : star (besselFrameMatrix *ᵥ x) ⬝ᵥ splitGram ϱ T *ᵥ W = 0 := by
    rw [← hJ.star_dotProduct_mulVec_comm, dotProduct_mulVec,
      dotProduct_besselFrameMatrix_mulVec_eq_zero hx hm, star_zero]
  refine ⟨unitaryGroupOf.siegelTransvection hJ hxx hxw hc,
    siegelTransvection_mem_besselU_of_lt hJ hxx hxw hc hxe (a := j + 1) (fun b hb ↦ ?_)
      fun b hb ↦ ?_, ?_, unitaryGroupOf.val_siegelTransvection hJ hxx hxw hc⟩
  · rw [← besselFrame_castSucc, besselFrameMatrix_mulVec_apply_besselFrame]
    exact hx _ (Fin.lt_def.2 (by simp only [Fin.val_castSucc]; omega))
  · have h := hm b.castSucc (Fin.lt_def.2 (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
    rwa [besselFrame_castSucc, vecMul_splitGram_apply_inl, Pi.star_apply, star_eq_zero] at h
  · rw [besselSimpleRootSum_siegelTransvection hJ hxx hxw hc hxe]
    simp_rw [← besselFrame_castSucc, besselFrameMatrix_mulVec_apply_besselFrame]

end SiegelUnipotent

end TauCeti
