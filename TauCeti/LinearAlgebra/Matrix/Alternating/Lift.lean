/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal
public import TauCeti.LinearAlgebra.Matrix.Determinant.Half
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# Lifting matrices which preserve a quadratic form

Let `A` be a commutative ring and `M` a square matrix over `A`, with quadratic form
`q(x) = xᵀ M x`. Two matrices have the same quadratic form exactly when their difference is
alternating (`Matrix.IsAltMod ⊥`). So an invertible matrix `g` preserves `q` when `gᵀ M g - M` is
alternating. This file lifts such matrices through a quotient `A → A ⧸ I` with `I ^ 2 = 0`, with no
assumption on `2`.

If `G` is an arbitrary lift of `g`, then `G⁻ᵀ M G⁻¹ - M` has the quadratic form of a matrix `C` with
entries in `I`. If `E` has entries in `I`, then `(1 + E)ᵀ M (1 + E)` has the same quadratic form as
`M + (M + Mᵀ) E`. So `(1 + E) G` preserves `q` as soon as `(M + Mᵀ) E` and `C` have the same
quadratic form.

* If `M + Mᵀ`, the Gram matrix of the polar form, is invertible, then `E = (M + Mᵀ)⁻¹ C` solves this
  equation (`Matrix.GeneralLinearGroup.exists_map_eq_and_isAltMod_of_isUnit_det_add_transpose`).
* In odd rank `M + Mᵀ` is not invertible when `2` is not. For the form `x²` in characteristic two it
  is zero. Suppose instead that `C` has the quadratic form of `(M + Mᵀ) E + c M` for a scalar `c` in
  `I`. Then `(1 + E) G` multiplies `q` by `1 - c`. Now let `d = Matrix.halfDet M` be a unit, and let
  `det g = 1`. Comparing half-determinants gives `det ((1 + E) G) ^ 2 = (1 - c) ^ n`. As `n` is odd,
  this shows that `1 - c` is the square of `1 + w` for an explicit `w` in `I`, and that
  `(1 - w) (1 + E) G` preserves `q` and has determinant exactly `1`
  (`Matrix.GeneralLinearGroup.exists_map_eq_and_isAltMod_and_det_eq_one`).

## Main results

* `Matrix.GeneralLinearGroup.exists_map_eq_and_isAltMod_sub_smul_of_forall_exists`: lifting up
  to a scalar.
* `Matrix.GeneralLinearGroup.exists_map_eq_and_isAltMod_of_isUnit_det_add_transpose`: lifting
  when the polar form is perfect.
* `Matrix.GeneralLinearGroup.exists_map_eq_and_isAltMod_and_det_eq_one`: lifting in odd rank,
  with determinant one.

## References

* The Stacks Project, Tag 00TH, for the infinitesimal lifting criterion for formal smoothness.
-/

public section

namespace Matrix

variable {ι A : Type*} [CommRing A]

variable [Fintype ι]

namespace GeneralLinearGroup

variable [DecidableEq ι] {I : Ideal A}

/-! ### Square-zero lifting -/

omit [Fintype ι] [DecidableEq ι] in
/-- A product of two elements of a square-zero ideal is zero. -/
private theorem scalar_mul_eq_zero_of_sq (hI : I ^ 2 = ⊥) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    x * y = 0 := by
  rw [← Ideal.mem_bot, ← hI, sq]
  exact Ideal.mul_mem_mul hx hy

omit [DecidableEq ι] in
/-- A product of two matrices with entries in a square-zero ideal is zero. -/
private theorem mul_eq_zero_of_sq (hI : I ^ 2 = ⊥) {X Y : Matrix ι ι A} (hX : ∀ i j, X i j ∈ I)
    (hY : ∀ i j, Y i j ∈ I) : X * Y = 0 :=
  mul_eq_zero_of_mul_eq_bot (sq I ▸ hI) hX hY

/-- The computation behind the lifting: if `C` has the quadratic form of `(M + Mᵀ) E + c M`, with
all entries in a square-zero ideal, then `(1 + E)ᵀ M (1 + E)` has the quadratic form of
`(1 - c) (M + C)`. -/
private theorem isAltMod_one_add_transpose_mul_mul (hI : I ^ 2 = ⊥) {M E C : Matrix ι ι A} {c : A}
    (hE : ∀ i j, E i j ∈ I) (hC : ∀ i j, C i j ∈ I) (hc : c ∈ I)
    (h : IsAltMod ⊥ (C - ((M + Mᵀ) * E + c • M))) (Z : Matrix ι ι A) :
    IsAltMod ⊥ ((1 + E)ᵀ * M * (1 + E) - (1 - c) • (M + (C + (Z - Zᵀ)))) := by
  have hEME : Eᵀ * (M * E) = 0 :=
    mul_eq_zero_of_sq hI (fun i j ↦ hE j i) (mul_apply_mem_left hE M)
  have hcC : c • C = 0 := Matrix.ext fun i j ↦
    scalar_mul_eq_zero_of_sq hI hc (hC i j)
  have e : (1 + E)ᵀ * M * (1 + E) - (1 - c) • (M + (C + (Z - Zᵀ))) =
      -(C - ((M + Mᵀ) * E + c • M)) - (Z - Zᵀ) - (Mᵀ * E - (Mᵀ * E)ᵀ) + c • (Z - Zᵀ) := by
    have hx : (1 + E)ᵀ * M * (1 + E) = M + (Mᵀ * E)ᵀ + M * E + Eᵀ * (M * E) := by
      rw [transpose_add, transpose_one, transpose_mul, transpose_transpose]
      noncomm_ring
    rw [hx, hEME, sub_smul, one_smul, smul_add, smul_add, hcC, Matrix.add_mul]
    abel
  rw [e]
  exact ((h.neg.sub (isAltMod_sub_transpose ⊥ Z)).sub (isAltMod_sub_transpose ⊥ _)).add
    ((isAltMod_sub_transpose ⊥ Z).smul c)

/-- **Lifting a matrix which preserves a quadratic form, up to a scalar.** Let `I ^ 2 = 0`, let
`J ≤ I` be an ideal, and suppose that every matrix `C` with entries in `I` has the quadratic form of
`(M + Mᵀ) E + c M` for some `E` with entries in `I` and some `c ∈ J`. Then an invertible matrix over
`A ⧸ I` which preserves the form `xᵀ M x` lifts to an invertible matrix over `A` which multiplies
this form by `1 - c`, for some `c ∈ J`. -/
theorem exists_map_eq_and_isAltMod_sub_smul_of_forall_exists (hI : I ^ 2 = ⊥) (M : Matrix ι ι A)
    {J : Ideal A} (hJI : J ≤ I)
    (hM : ∀ C : Matrix ι ι A, (∀ i j, C i j ∈ I) → ∃ (E : Matrix ι ι A) (c : A),
      (∀ i j, E i j ∈ I) ∧ c ∈ J ∧ IsAltMod ⊥ (C - ((M + Mᵀ) * E + c • M)))
    (g : GL ι (A ⧸ I))
    (hg : IsAltMod ⊥ (g.valᵀ * M.map (Ideal.Quotient.mk I) * g.val -
      M.map (Ideal.Quotient.mk I))) :
    ∃ (G : GL ι A) (c : A), map (Ideal.Quotient.mk I) G = g ∧ c ∈ J ∧
      IsAltMod ⊥ (G.valᵀ * M * G.val - (1 - c) • M) := by
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    ⟨fun _ ↦ (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).mp⟩
  obtain ⟨G, rfl⟩ := map_surjective (n := ι) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective g
  set H : Matrix ι ι A := (G⁻¹ : GL ι A).val with hH
  have hGH : G.val * H = 1 := by rw [hH, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hHG : H * G.val = 1 := by rw [hH, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hGHt : Hᵀ * G.valᵀ = 1 := by rw [← transpose_mul, hGH, transpose_one]
  have hHGt : G.valᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  -- The form of `G⁻¹` differs from that of `1` by a matrix alternating modulo `I`.
  have hN : IsAltMod I (Hᵀ * M * H - M) := by
    have h : IsAltMod I (G.valᵀ * M * G.val - M) := by
      rw [← isAltMod_bot_map_mk_iff]
      simpa [Matrix.map_sub _ (map_sub _), Matrix.map_mul, transpose_map] using hg
    have h' := (h.transpose_mul_mul H).neg
    have e : Hᵀ * (G.valᵀ * M * G.val - M) * H = M - Hᵀ * M * H := by
      calc _ = (Hᵀ * G.valᵀ) * M * (G.val * H) - Hᵀ * M * H := by noncomm_ring
        _ = _ := by rw [hGHt, hGH, Matrix.one_mul, Matrix.mul_one]
    rwa [e, neg_sub] at h'
  obtain ⟨C, Z, hC, hZ⟩ := hN.exists_eq_add_sub_transpose
  obtain ⟨E, c, hE, hc, hCE⟩ := hM C hC
  have hEE : E * E = 0 := mul_eq_zero_of_sq hI hE hE
  let U : GL ι A := ⟨1 + E, 1 - E, TauCeti.one_add_mul_one_sub_of_mul_self_eq_zero hEE,
    TauCeti.one_sub_mul_one_add_of_mul_self_eq_zero hEE⟩
  have hU : map (Ideal.Quotient.mk I) U = 1 := Units.ext <| Matrix.ext fun i j ↦ by
    have h : Ideal.Quotient.mk I (E i j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hE i j)
    simp [U, h, Matrix.one_apply, apply_ite (Ideal.Quotient.mk I)]
  refine ⟨U * G, c, by rw [_root_.map_mul, hU, one_mul], hc, ?_⟩
  -- After conjugation by `G`, compare the forms of `1 + E` and `G⁻¹`.
  have key : IsAltMod ⊥ ((1 + E)ᵀ * M * (1 + E) - (1 - c) • (Hᵀ * M * H)) := by
    rw [← add_sub_cancel M (Hᵀ * M * H), hZ]
    exact isAltMod_one_add_transpose_mul_mul hI hE hC (hJI hc) hCE Z
  have h := key.transpose_mul_mul G.val
  have e : G.valᵀ * ((1 + E)ᵀ * M * (1 + E) - (1 - c) • (Hᵀ * M * H)) * G.val =
      (U * G).valᵀ * M * (U * G).val - (1 - c) • M := by
    have h1 : G.valᵀ * (Hᵀ * M * H) * G.val = M := by
      calc _ = (G.valᵀ * Hᵀ) * M * (H * G.val) := by noncomm_ring
        _ = M := by rw [hHGt, hHG, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h1, Units.val_mul,
      transpose_mul]
    simp only [U, Matrix.mul_assoc]
  rwa [e] at h

/-- **Lifting when the polar form is perfect.** If `I ^ 2 = 0` and `M + Mᵀ` is invertible, an
invertible matrix over `A ⧸ I` which preserves the quadratic form `xᵀ M x` lifts to an invertible
matrix over `A` which preserves it. -/
theorem exists_map_eq_and_isAltMod_of_isUnit_det_add_transpose (hI : I ^ 2 = ⊥) {M : Matrix ι ι A}
    (hM : IsUnit (M + Mᵀ).det) (g : GL ι (A ⧸ I))
    (hg : IsAltMod ⊥ (g.valᵀ * M.map (Ideal.Quotient.mk I) * g.val -
      M.map (Ideal.Quotient.mk I))) :
    ∃ G : GL ι A, map (Ideal.Quotient.mk I) G = g ∧
      IsAltMod ⊥ (G.valᵀ * M * G.val - M) := by
  obtain ⟨G, c, hG, hc, h⟩ := exists_map_eq_and_isAltMod_sub_smul_of_forall_exists hI M (J := ⊥)
    bot_le (fun C hC ↦ ⟨(M + Mᵀ)⁻¹ * C, 0, mul_apply_mem_left hC _, zero_mem _, by
      rw [zero_smul, add_zero, mul_nonsing_inv_cancel_left _ _ hM, sub_self]
      exact .zero⟩) g hg
  rw [Ideal.mem_bot] at hc
  rw [hc, sub_zero, one_smul] at h
  exact ⟨G, hG, h⟩

/-- **Lifting in odd rank, with determinant one.** Let `I ^ 2 = 0`, let `Matrix.halfDet M` be a unit
(so that the rank is odd, unless `A` is the zero ring), and suppose that every matrix `C` with
entries in `I` has the quadratic form of `(M + Mᵀ) E + c M` for some `E` and `c` with entries in
`I`. Then an invertible matrix over `A ⧸ I` of determinant one which preserves the form `xᵀ M x`
lifts to an invertible matrix over `A` of determinant one which preserves it. -/
theorem exists_map_eq_and_isAltMod_and_det_eq_one (hI : I ^ 2 = ⊥) {M : Matrix ι ι A}
    (hd : IsUnit M.halfDet)
    (hM : ∀ C : Matrix ι ι A, (∀ i j, C i j ∈ I) → ∃ (E : Matrix ι ι A) (c : A),
      (∀ i j, E i j ∈ I) ∧ c ∈ I ∧ IsAltMod ⊥ (C - ((M + Mᵀ) * E + c • M)))
    (g : GL ι (A ⧸ I))
    (hg : IsAltMod ⊥ (g.valᵀ * M.map (Ideal.Quotient.mk I) * g.val -
      M.map (Ideal.Quotient.mk I)))
    (hg1 : g.val.det = 1) :
    ∃ G : GL ι A, map (Ideal.Quotient.mk I) G = g ∧
      IsAltMod ⊥ (G.valᵀ * M * G.val - M) ∧ G.val.det = 1 := by
  by_cases hι : Odd (Fintype.card ι)
  swap
  · -- In even rank `halfDet M = 0`, so `A` is the zero ring.
    have : Subsingleton A := by
      rwa [halfDet_of_not_odd hι, isUnit_zero_iff, subsingleton_iff_zero_eq_one] at hd
    have := Ideal.Quotient.mk_surjective (I := I) |>.subsingleton
    exact ⟨1, Units.ext (Subsingleton.elim _ _), by
      rw [Subsingleton.elim (_ - _) 0]; exact .zero, Subsingleton.elim _ _⟩
  obtain ⟨G, c, rfl, hc, h⟩ :=
    exists_map_eq_and_isAltMod_sub_smul_of_forall_exists hI M le_rfl hM g hg
  have hmul {x y : A} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 :=
    scalar_mul_eq_zero_of_sq hI hx hy
  obtain ⟨k, hk⟩ := hι
  -- `δ = det G - 1` lies in `I`.
  obtain ⟨δ, hδ⟩ : ∃ δ, G.val.det = 1 + δ := ⟨_, (add_sub_cancel _ _).symm⟩
  have hδI : δ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, eq_sub_of_add_eq' hδ.symm, map_sub, map_one, sub_eq_zero,
      ← hg1, RingHom.map_det, RingHom.mapMatrix_apply, val_map_apply]
  -- Compare half-determinants.
  have hdet : 2 * δ + (2 * k + 1) * c = 0 := by
    have h1 := halfDet_eq_of_isAltMod_bot h
    rw [halfDet_transpose_mul_mul, halfDet_smul, hd.mul_left_inj, hδ, sq, hk, sub_eq_add_neg,
      TauCeti.one_add_pow_of_sq_eq_zero (by rw [neg_sq, sq, hmul hc hc]), nsmul_eq_mul] at h1
    push_cast at h1
    linear_combination h1 - hmul hδI hδI
  set w := δ + k * c
  have hwI : w ∈ I := add_mem hδI (I.mul_mem_left _ hc)
  have hww : w * w = 0 := hmul hwI hwI
  have hcw : 1 - c = 1 + 2 * w := by linear_combination -hdet
  let u : Aˣ := ⟨1 - w, 1 + w, by linear_combination -hww, by linear_combination -hww⟩
  have hu : Units.map (Ideal.Quotient.mk I : A →* A ⧸ I) u = 1 :=
    Units.ext <| by simp [u, Ideal.Quotient.eq_zero_iff_mem.mpr hwI]
  have hval : (scalar ι u * G).val = (1 - w) • G.val := coe_scalar_mul u G
  refine ⟨scalar ι u * G, by rw [_root_.map_mul, map_scalar, hu, _root_.map_one, one_mul], ?_, ?_⟩
  · have h1 := h.smul ((1 - w) * (1 - w))
    rw [smul_sub, smul_smul, hcw, show (1 - w) * (1 - w) * (1 + 2 * w) = 1 by
      linear_combination (2 * w - 3) * hww, one_smul] at h1
    rwa [hval, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · rw [hval, det_smul, hδ, hk, sub_eq_add_neg,
      TauCeti.one_add_pow_of_sq_eq_zero (by rw [neg_sq, sq, hww]), nsmul_eq_mul]
    push_cast
    linear_combination (-(k : A)) * hdet - (2 * k + 1) * hmul hwI hδI

end GeneralLinearGroup

end Matrix
