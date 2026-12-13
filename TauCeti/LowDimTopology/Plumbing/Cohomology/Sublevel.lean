/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Cohomology.Basic

/-!
# Homogeneous lattice cochains are the cubical cochains of the sublevel sets

Let `w` be a face-monotone weight on the cubes of the lattice `V → ℤ`. For an integer `n`, the
sublevel set `S_n` is the cube complex of the cubes of weight at most `n`; it is a subcomplex,
since faces weigh no more than the cube. Its cubical cochains with coefficients in `R` are the
functions on cubes vanishing off `S_n` (`TauCeti.PlumbingCube.sublevelCochains`), with the
oriented cubical coboundary of `S_n` (`TauCeti.PlumbingCube.sublevelCoboundary`).

This file proves the chain-level half of Némethi's Theorem 3.1.12(a): the homogeneous cochains of
degree `2 n` of the lattice cochain complex *are* the cubical cochains of `S_n`. A homogeneous
cochain `φ` of degree `2 n` takes on each cube `C` a value of degree `2 n - 2 w(C)` in the tower,
that is, a multiple `a_φ(C) U^(w(C) - n)` of `U^(w(C) - n)`; this vanishes when `w(C) > n`, and
`φ ↦ a_φ` is a linear equivalence (`TauCeti.PlumbingCube.latticeCochainGradingEquiv`). Under it:

* the weighted coboundary `δ_w` becomes the cubical coboundary of `S_n`
  (`TauCeti.PlumbingCube.latticeCochainGradingEquiv_latticeCoboundary`): the power of `U` on a face
  in `δ_w` is exactly what moves its value from degree `2 n - 2 w(face)` to `2 n - 2 w(C)`;
* multiplication by `U`, from degree `2 n` to degree `2 n - 2`, becomes the restriction of cochains
  from `S_n` to `S_(n-1)` (`TauCeti.PlumbingCube.latticeCochainGradingEquiv_X_smul`).

So, degree by degree, the lattice cochain complex is the cubical cochain complex of the sublevel
sets, with `U` acting by restriction. This identification is at the cochain level only: the
resulting identification of the cohomology (Némethi, Theorem 3.1.12(a)), the form in which Némethi
proves its blow-up invariance, follows from it but is not proved here. As a consequence of the
cochain-level identification the cubical coboundary of `S_n` squares to zero
(`TauCeti.PlumbingCube.sublevelCoboundary_sublevelCoboundary`).

## Main definitions

* `TauCeti.PlumbingCube.sublevelCochains`: the cubical cochains of `S_n` with coefficients in `R`.
* `TauCeti.PlumbingCube.sublevelCoboundary`: the oriented cubical coboundary of `S_n`.
* `TauCeti.PlumbingCube.latticeCochainGradingEquiv`: the homogeneous lattice cochains of degree
  `2 n` as the cubical cochains of `S_n`.

## Main results

* `TauCeti.PlumbingCube.latticeCochainGradingEquiv_latticeCoboundary`: the equivalence intertwines
  `δ_w` with the cubical coboundary of `S_n`.
* `TauCeti.PlumbingCube.latticeCochainGradingEquiv_X_smul`: it turns `U` into restriction to
  `S_(n-1)`.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*, Publ. RIMS **44** (2008),
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §3.1.11 (the sublevel sets `S_n`) and
  the chain-level identification behind Theorem 3.1.12(a) (the homogeneous cochains as the
  cochains of `S_n`).
-/

public section

open Polynomial

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} {R : Type*} [CommRing R]

variable (R) in
/-- The **cubical cochains of the sublevel set** `S_n = {C | w C ≤ n}` with coefficients in `R`:
the functions on cubes vanishing on the cubes of weight greater than `n`. -/
def sublevelCochains (w : PlumbingCube V → ℤ) (n : ℤ) : Submodule R (PlumbingCube V → R) where
  carrier := {f | ∀ C : PlumbingCube V, n < w C → f C = 0}
  add_mem' hf hg C hC := by rw [Pi.add_apply, hf C hC, hg C hC, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a f hf C hC := by rw [Pi.smul_apply, hf C hC, smul_zero]

theorem mem_sublevelCochains_iff {w : PlumbingCube V → ℤ} {n : ℤ} {f : PlumbingCube V → R} :
    f ∈ sublevelCochains R w n ↔ ∀ C : PlumbingCube V, n < w C → f C = 0 :=
  Iff.rfl

/-- The coefficient of a homogeneous cochain of degree `2 n` on a cube `C`: the coefficient of
`U^(w(C) - n)` in its value, and `0` off the sublevel set `S_n`. -/
private noncomputable def gradingCoeff (w : PlumbingCube V → ℤ) (n : ℤ)
    (φ : PlumbingCube V → TowerPlus R) (C : PlumbingCube V) : R :=
  if w C ≤ n then TowerPlus.coeff (n - w C).toNat (φ C) else 0

private theorem mem_piece_two_mul_toNat {w : PlumbingCube V → ℤ} {n : ℤ} {C : PlumbingCube V}
    (hC : w C ≤ n) {t : TowerPlus R} (ht : t ∈ TowerPlus.piece (2 * n - 2 * w C)) :
    t ∈ TowerPlus.piece (2 * ((n - w C).toNat : ℤ)) := by
  rwa [Int.toNat_of_nonneg (by omega), mul_sub]

variable (R) in
/-- **The homogeneous lattice cochains of degree `2 n` are the cubical cochains of `S_n`**
(the chain-level identification behind Némethi, Theorem 3.1.12(a)): a homogeneous cochain of
degree `2 n` takes on each cube `C` of `S_n` a multiple `a U^(w(C) - n)` of `U^(w(C) - n)`, and
vanishes off `S_n`; it corresponds to the cochain `C ↦ a` of `S_n`. -/
noncomputable def latticeCochainGradingEquiv (w : PlumbingCube V → ℤ) (n : ℤ) :
    latticeCochainGrading R w (2 * n) ≃ₗ[R] sublevelCochains R w n where
  toFun φ := ⟨gradingCoeff w n φ, fun C hC => by simp [gradingCoeff, not_le.mpr hC]⟩
  invFun f := ⟨fun C => TowerPlus.single (n - w C).toNat (f.val C),
    mem_latticeCochainGrading_iff.mpr fun C => by
      by_cases hC : w C ≤ n
      · rw [show 2 * n - 2 * w C = 2 * ((n - w C).toNat : ℤ) by omega]
        exact TowerPlus.single_mem_piece _ _
      · rw [f.property C (not_le.mp hC), map_zero]
        exact zero_mem _⟩
  map_add' φ ψ := Subtype.ext <| funext fun C => by
    simp only [gradingCoeff, Submodule.coe_add, Pi.add_apply, map_add]
    split_ifs <;> simp
  map_smul' a φ := Subtype.ext <| funext fun C => by
    simp only [gradingCoeff, SetLike.val_smul, Pi.smul_apply, map_smul, RingHom.id_apply,
      smul_eq_mul]
    split_ifs <;> simp
  left_inv φ := Subtype.ext <| funext fun C => by
    by_cases hC : w C ≤ n
    · simp only [gradingCoeff, hC, ↓reduceIte]
      exact (TowerPlus.mem_piece_iff.mp (mem_piece_two_mul_toNat hC
        (mem_latticeCochainGrading_iff.mp φ.property C))).symm
    · simp only [gradingCoeff, hC, ↓reduceIte, map_zero]
      exact (TowerPlus.eq_zero_of_mem_piece (fun d => by omega)
        (mem_latticeCochainGrading_iff.mp φ.property C)).symm
  right_inv f := Subtype.ext <| funext fun C => by
    by_cases hC : w C ≤ n
    · simp [gradingCoeff, hC]
    · simp only [gradingCoeff, hC, ↓reduceIte]
      exact (f.property C (not_le.mp hC)).symm

/-- The cochain of `S_n` attached to a homogeneous cochain `φ` of degree `2 n` takes on a cube `C`
of `S_n` the coefficient of `U^(w(C) - n)` in `φ(C)`, and `0` on the cubes off `S_n`. -/
theorem latticeCochainGradingEquiv_apply (w : PlumbingCube V → ℤ) (n : ℤ)
    (φ : latticeCochainGrading R w (2 * n)) (C : PlumbingCube V) :
    (latticeCochainGradingEquiv R w n φ : PlumbingCube V → R) C =
      if w C ≤ n then TowerPlus.coeff (n - w C).toNat ((φ : PlumbingCube V → TowerPlus R) C)
      else 0 :=
  (rfl)

/-- On a cube of `S_n`, the cochain of `S_n` attached to a homogeneous cochain `φ` of degree `2 n`
is the coefficient of `U^(w(C) - n)` in `φ(C)`. -/
theorem latticeCochainGradingEquiv_apply_of_le (w : PlumbingCube V → ℤ) (n : ℤ)
    (φ : latticeCochainGrading R w (2 * n)) {C : PlumbingCube V} (hC : w C ≤ n) :
    (latticeCochainGradingEquiv R w n φ : PlumbingCube V → R) C =
      TowerPlus.coeff (n - w C).toNat ((φ : PlumbingCube V → TowerPlus R) C) := by
  rw [latticeCochainGradingEquiv_apply, ite_eq_left hC]

/-- Off `S_n`, the cochain of `S_n` attached to a homogeneous cochain of degree `2 n` vanishes. -/
theorem latticeCochainGradingEquiv_apply_of_lt (w : PlumbingCube V → ℤ) (n : ℤ)
    (φ : latticeCochainGrading R w (2 * n)) {C : PlumbingCube V} (hC : n < w C) :
    (latticeCochainGradingEquiv R w n φ : PlumbingCube V → R) C = 0 := by
  rw [latticeCochainGradingEquiv_apply, ite_eq_right (not_le.mpr hC)]

/-- The homogeneous cochain of degree `2 n` attached to a cochain `f` of `S_n` takes the value
`f(C) U^(w(C) - n)` on `C`. -/
theorem latticeCochainGradingEquiv_symm_apply (w : PlumbingCube V → ℤ) (n : ℤ)
    (f : sublevelCochains R w n) (C : PlumbingCube V) :
    ((latticeCochainGradingEquiv R w n).symm f : PlumbingCube V → TowerPlus R) C =
      TowerPlus.single (n - w C).toNat ((f : PlumbingCube V → R) C) :=
  (rfl)

/-- **Multiplication by `U` is restriction from `S_n` to `S_(n-1)`.** -/
theorem latticeCochainGradingEquiv_X_smul (w : PlumbingCube V → ℤ) (n : ℤ)
    (φ : latticeCochainGrading R w (2 * n)) (C : PlumbingCube V) :
    (latticeCochainGradingEquiv R w (n - 1)
        ⟨(X : R[X]) • (φ : PlumbingCube V → TowerPlus R), by
          rw [show 2 * (n - 1) = 2 * n - 2 by ring]
          exact X_smul_mem_latticeCochainGrading φ.property⟩ : PlumbingCube V → R) C =
      if w C ≤ n - 1 then (latticeCochainGradingEquiv R w n φ : PlumbingCube V → R) C else 0 := by
  by_cases hC : w C ≤ n - 1
  · rw [ite_eq_left hC, latticeCochainGradingEquiv_apply_of_le _ _ _ hC,
      latticeCochainGradingEquiv_apply_of_le _ _ _ (by omega), Submodule.coe_mk, Pi.smul_apply,
      TowerPlus.coeff_X_smul, show (n - 1 - w C).toNat + 1 = (n - w C).toNat by omega]
  · rw [ite_eq_right hC, latticeCochainGradingEquiv_apply_of_lt _ _ _ (not_le.mp hC)]

-- The coefficient of the term `U ^ (w C - w F) φ(F)` of `δ_w φ` at `C` is the coefficient of `φ`
-- at the face `F`.
private theorem coeff_X_pow_smul_face {w : PlumbingCube V → ℤ} {n : ℤ}
    {φ : latticeCochainGrading R w (2 * n)} {C F : PlumbingCube V} (hF : w F ≤ w C)
    (hC : w C ≤ n) :
    TowerPlus.coeff (n - w C).toNat
        ((X : R[X]) ^ (w C - w F).toNat • (φ : PlumbingCube V → TowerPlus R) F) =
      (latticeCochainGradingEquiv R w n φ : PlumbingCube V → R) F := by
  rw [TowerPlus.coeff_X_pow_smul, latticeCochainGradingEquiv_apply_of_le _ _ _ (hF.trans hC),
    show (n - w C).toNat + (w C - w F).toNat = (n - w F).toNat by omega]

variable [LinearOrder V]

variable (R) in
/-- The **oriented cubical coboundary of the sublevel set** `S_n`: on a cube `C` of `S_n`, the
signed sum over the directions `v` of `C`, in position `i`, of `(-1) ^ i (f(C⁻ᵥ) - f(C⁺ᵥ))`; and `0`
off `S_n`. -/
noncomputable def sublevelCoboundary (w : PlumbingCube V → ℤ) (n : ℤ) :
    (PlumbingCube V → R) →ₗ[R] PlumbingCube V → R where
  toFun f C := if w C ≤ n then
      C.directions.attach.sum fun v => (-1 : R) ^ C.directionIndex v *
        (f (C.lowerFace v v.property) - f (C.upperFace v v.property))
    else 0
  map_add' f g := funext fun C => by
    simp only [Pi.add_apply]
    split_ifs
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [add_zero]
  map_smul' a f := funext fun C => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [mul_zero]

theorem sublevelCoboundary_apply_of_le (w : PlumbingCube V → ℤ) (n : ℤ) (f : PlumbingCube V → R)
    {C : PlumbingCube V} (hC : w C ≤ n) :
    sublevelCoboundary R w n f C =
      C.directions.attach.sum fun v => (-1 : R) ^ C.directionIndex v *
        (f (C.lowerFace v v.property) - f (C.upperFace v v.property)) :=
  ite_eq_left hC

theorem sublevelCoboundary_apply_of_lt (w : PlumbingCube V → ℤ) (n : ℤ) (f : PlumbingCube V → R)
    {C : PlumbingCube V} (hC : n < w C) : sublevelCoboundary R w n f C = 0 :=
  ite_eq_right (not_le.mpr hC)

/-- The cubical coboundary of `S_n` takes values in the cochains of `S_n`. -/
theorem sublevelCoboundary_mem_sublevelCochains (w : PlumbingCube V → ℤ) (n : ℤ)
    (f : PlumbingCube V → R) : sublevelCoboundary R w n f ∈ sublevelCochains R w n :=
  fun _ hC => sublevelCoboundary_apply_of_lt w n f hC

/-- **The weighted coboundary is the cubical coboundary of `S_n`** (the chain-level identification
behind Némethi, Theorem 3.1.12(a)):
under the identification of the homogeneous lattice cochains of degree `2 n` with the cochains of
`S_n`, Némethi's coboundary `δ_w` becomes the oriented cubical coboundary of `S_n`. -/
theorem latticeCochainGradingEquiv_latticeCoboundary {w : PlumbingCube V → ℤ}
    (hw : IsFaceMonotone w) (n : ℤ) (φ : latticeCochainGrading R w (2 * n)) :
    (latticeCochainGradingEquiv R w n
        ⟨latticeCoboundary R w φ, latticeCoboundary_mem_latticeCochainGrading hw φ.property⟩ :
          PlumbingCube V → R) =
      sublevelCoboundary R w n (latticeCochainGradingEquiv R w n φ) := by
  funext C
  by_cases hC : w C ≤ n
  · rw [latticeCochainGradingEquiv_apply_of_le _ _ _ hC, sublevelCoboundary_apply_of_le _ _ _ hC,
      Submodule.coe_mk, latticeCoboundary_apply_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmono := (isFaceMonotone_iff w).1 hw C v v.property
    rw [TowerPlus.coeff_neg_one_pow_smul, map_sub, coeff_X_pow_smul_face hmono.1 hC,
      coeff_X_pow_smul_face hmono.2 hC]
  · rw [sublevelCoboundary_apply_of_lt _ _ _ (not_le.mp hC),
      latticeCochainGradingEquiv_apply_of_lt _ _ _ (not_le.mp hC)]

/-- The cubical coboundary of `S_n` only reads a function on `S_n`: it does not change when the
function is set to zero off `S_n`. -/
private theorem sublevelCoboundary_restrict {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (n : ℤ) (f : PlumbingCube V → R) :
    sublevelCoboundary R w n (fun C => if w C ≤ n then f C else 0) =
      sublevelCoboundary R w n f := by
  funext C
  by_cases hC : w C ≤ n
  · rw [sublevelCoboundary_apply_of_le _ _ _ hC, sublevelCoboundary_apply_of_le _ _ _ hC]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmono := (isFaceMonotone_iff w).1 hw C v v.property
    rw [ite_eq_left (hmono.1.trans hC), ite_eq_left (hmono.2.trans hC)]
  · rw [sublevelCoboundary_apply_of_lt _ _ _ (not_le.mp hC),
      sublevelCoboundary_apply_of_lt _ _ _ (not_le.mp hC)]

/-- **The cubical coboundary of `S_n` squares to zero**, transported from `δ_w ∘ δ_w = 0` along
`TauCeti.PlumbingCube.latticeCochainGradingEquiv`. -/
theorem sublevelCoboundary_sublevelCoboundary {w : PlumbingCube V → ℤ} (hw : IsFaceMonotone w)
    (n : ℤ) (f₀ : PlumbingCube V → R) :
    sublevelCoboundary R w n (sublevelCoboundary R w n f₀) = 0 := by
  rw [← sublevelCoboundary_restrict hw n f₀]
  set f : PlumbingCube V → R := fun C => if w C ≤ n then f₀ C else 0
  have hf : f ∈ sublevelCochains R w n := fun C hC => ite_eq_right (not_le.mpr hC)
  set φ := (latticeCochainGradingEquiv R w n).symm ⟨f, hf⟩
  have hφ : (latticeCochainGradingEquiv R w n φ : PlumbingCube V → R) = f := by simp [φ]
  have h1 := latticeCochainGradingEquiv_latticeCoboundary hw n φ
  have h2 := latticeCochainGradingEquiv_latticeCoboundary hw n
    ⟨latticeCoboundary R w φ, latticeCoboundary_mem_latticeCochainGrading hw φ.property⟩
  rw [hφ] at h1
  have h3 : ∀ h, (⟨latticeCoboundary R w (latticeCoboundary R w φ), h⟩ :
      latticeCochainGrading R w (2 * n)) = 0 := fun _ =>
    Subtype.ext (latticeCoboundary_latticeCoboundary hw _)
  rw [← h1, ← h2]
  dsimp only
  rw [h3, map_zero, Submodule.coe_zero]

end PlumbingCube

end TauCeti
