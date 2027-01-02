/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The dyadic diagonal in `GL_p` of the adeles

Let `E` be a number field and `p` a finite type. For `x ∈ ℤ^p` the **dyadic diagonal**
`δ_x ∈ GL_p(𝔸_E)` is the diagonal matrix `diag(2_∞ ^ x i)` of powers of the idele `2_∞`
(`TauCeti.GlobalNumberFields.twoInf`): its entries are `2 ^ x i` at every infinite place and `1`
at every finite place. It is written by its archimedean and finite components, as an element of
`GL_p(𝔸_{E,∞}) × GL_p(𝔸_{E,f})`, in the form in which it appears in
`TauCeti.IsotropicSplitting.exists_isCompact_parabolic_normal_form`. The map `x ↦ δ_x` is a
homomorphism from `ℤ^p` (`TauCeti.dyadicDiagonal_zero`, `TauCeti.dyadicDiagonal_add`).

## Main definitions

* `TauCeti.dyadicDiagonal`: the dyadic diagonal `δ_x`.

## Main results

* `TauCeti.coe_dyadicDiagonal_fst`, `TauCeti.dyadicDiagonal_snd`: `δ_x` has entries `2 ^ x i` at
  the infinite places and is `1` at the finite places.
* `Matrix.GeneralLinearGroup.map_snd_diagonal_twoInf_zpow`,
  `Matrix.GeneralLinearGroup.map_ratRealComponent_diagonal_twoInf_zpow`: the matrix
  `diag(2_∞ ^ x i)` over `𝔸_E` is `1` at the finite places, and for `E = ℚ` its real component is
  `diag(2 ^ x i)`.
* `TauCeti.dyadicDiagonal_add`, `TauCeti.dyadicDiagonal_neg`: `δ_{x + y} = δ_x δ_y` and
  `δ_{-x} = δ_x⁻¹`.
* `TauCeti.norm_coe_dyadicDiagonal_fst_apply_le`: at an infinite place the entries of the row `i` of
  `δ_x` have absolute value at most `2 ^ x i`.
* `TauCeti.norm_coe_inv_dyadicDiagonal_fst_apply_le`: the entries of `δ_x⁻¹` are bounded at the
  infinite places when `x` is bounded below.
* `TauCeti.star_dyadicDiagonal_fst`: `δ_x` is self-adjoint at the infinite places.
* `TauCeti.ofInfiniteIdele_det_mul_ofFiniteIdele_det_dyadicDiagonal`: the determinant of `δ_x` is
  the idele `2_∞ ^ ∑ i, x i`.
* `TauCeti.sqrt_ideleNorm_det_dyadicDiagonal`: if `E` is totally complex with `f` infinite places,
  then `√|det δ_x|_𝔸 = (2 ^ f) ^ ∑ i, x i`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.Core.dyadicDiag` in `grh/src/Lib/Adelic/Reduction/MinkowskiTheorems.lean`. There the adele
ring is a single ring; here `GL_p(𝔸)` is written by its archimedean and finite components.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {p : Type*} [Fintype p] [DecidableEq p]

variable (E) in
/-- The **dyadic diagonal** `δ_x = diag(2_∞ ^ x i) ∈ GL_p(𝔸)` of `x ∈ ℤ^p`, with entries `2 ^ x i`
at every infinite place and `1` at every finite place, by its archimedean and finite
components. -/
def dyadicDiagonal (x : p → ℤ) : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] :=
  GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
    (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i)

/-- The definition of the dyadic diagonal `δ_x`. -/
theorem dyadicDiagonal_def (x : p → ℤ) :
    dyadicDiagonal E x = GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
      (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i) :=
  (rfl)

/-- The archimedean component of `δ_x` is the diagonal matrix with entries `2 ^ x i`. -/
@[simp]
theorem coe_dyadicDiagonal_fst (x : p → ℤ) :
    ((dyadicDiagonal E x).1 : Matrix p p (InfiniteAdeleRing E)) =
      diagonal fun i ↦ algebraMap E (InfiniteAdeleRing E) (2 ^ x i) := by
  ext i j
  by_cases h : i = j <;> simp [dyadicDiagonal_def, h]

/-- The finite component of `δ_x` is `1`. -/
@[simp]
theorem dyadicDiagonal_snd (x : p → ℤ) : (dyadicDiagonal E x).2 = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  rcases eq_or_ne i j with rfl | h
  · simp [dyadicDiagonal_def]
  · simp [dyadicDiagonal_def, h]

-- The next two lemmas are not tagged `simp`, since the `simp` lemma `TauCeti.map_diagGL` already
-- rewrites their left sides, by moving the ring homomorphism to the diagonal entries.
/-- The finite component of the adelic matrix `diag(2_∞ ^ x i)` is `1`. -/
theorem _root_.Matrix.GeneralLinearGroup.map_snd_diagonal_twoInf_zpow (x : p → ℤ) :
    GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E])
      (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i) = 1 := by
  simpa only [dyadicDiagonal_def, GeneralLinearGroup.prodEquiv_apply] using
    dyadicDiagonal_snd (E := E) x

/-- The real component of the adelic matrix `diag(2_∞ ^ x i)` over `ℚ` is `diag(2 ^ x i)`. -/
theorem _root_.Matrix.GeneralLinearGroup.map_ratRealComponent_diagonal_twoInf_zpow (x : p → ℤ) :
    GeneralLinearGroup.map AdeleRing.ratRealComponent
        (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf ℚ ^ x i) =
      GeneralLinearGroup.diagonal fun i ↦ Units.mk0 (2 : ℝ) two_ne_zero ^ x i := by
  ext i j
  obtain rfl | h := eq_or_ne i j
  · rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_diagonal_apply, diagonal_apply_eq,
      GlobalNumberFields.coe_twoInf_zpow, ← AdeleRing.ratEquiv_fst, AdeleRing.coe_ratEquiv,
      Prod.map_fst, AlgHomClass.commutes]
    simp
  · simp [h]

/-- `δ_0 = 1`. -/
@[simp]
theorem dyadicDiagonal_zero : dyadicDiagonal E (0 : p → ℤ) = 1 := by
  simp [dyadicDiagonal_def, ← Pi.one_def]

/-- `δ_{x + y} = δ_x δ_y`. -/
theorem dyadicDiagonal_add (x y : p → ℤ) :
    dyadicDiagonal E (x + y) = dyadicDiagonal E x * dyadicDiagonal E y := by
  simp only [dyadicDiagonal_def, ← map_mul, Pi.add_apply, _root_.zpow_add, Pi.mul_def]

/-- `δ_{-x} = δ_x⁻¹`. -/
theorem dyadicDiagonal_neg (x : p → ℤ) : dyadicDiagonal E (-x) = (dyadicDiagonal E x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← dyadicDiagonal_add, neg_add_cancel, dyadicDiagonal_zero])

/-- At an infinite place `w` the entries of the row `i` of `δ_x` have absolute value at most
`2 ^ x i`. -/
theorem norm_coe_dyadicDiagonal_fst_apply_le (x : p → ℤ) (i j : p) (w : InfinitePlace E) :
    ‖((dyadicDiagonal E x).1 : Matrix p p (InfiniteAdeleRing E)) i j w‖ ≤ 2 ^ x i := by
  rw [coe_dyadicDiagonal_fst]
  rcases eq_or_ne i j with rfl | h
  · have h2 : w 2 = 2 := by exact_mod_cast w.map_natCast 2
    rw [diagonal_apply_eq, InfiniteAdeleRing.norm_algebraMap_apply, map_zpow₀, h2]
  · rw [diagonal_apply_ne _ h, Pi.zero_apply, norm_zero]
    positivity

/-- If `d ≤ 2 x i`, then at every infinite place the entries of the row `i` of `δ_x⁻¹` have
absolute value at most `2 ^ (-(d / 2))`. -/
theorem norm_coe_inv_dyadicDiagonal_fst_apply_le {d : ℤ} {x : p → ℤ} {i : p} (h : d ≤ 2 * x i)
    (j : p) (w : InfinitePlace E) :
    ‖(((dyadicDiagonal E x).1⁻¹ : GL p (InfiniteAdeleRing E)) :
      Matrix p p (InfiniteAdeleRing E)) i j w‖ ≤ 2 ^ (-(d / 2)) := by
  have h_entry := norm_coe_dyadicDiagonal_fst_apply_le (E := E) (-x) i j w
  rw [dyadicDiagonal_neg, Prod.fst_inv] at h_entry
  refine h_entry.trans (zpow_le_zpow_right₀ (one_le_two (α := ℝ)) ?_)
  simp only [Pi.neg_apply]
  omega

/-- The archimedean component of a dyadic diagonal is self-adjoint, for any star structures on `E`
and `E_∞` compatible with `algebraMap`. -/
theorem star_dyadicDiagonal_fst [StarRing E] [StarRing (InfiniteAdeleRing E)]
    [StarModule E (InfiniteAdeleRing E)] (x : p → ℤ) :
    star (dyadicDiagonal E x).1 = (dyadicDiagonal E x).1 := by
  refine Units.ext ?_
  simp only [Units.coe_star, star_eq_conjTranspose, coe_dyadicDiagonal_fst,
    diagonal_conjTranspose]
  refine congrArg _ (funext fun i ↦ ?_)
  simp only [Pi.star_apply, ← algebraMap_star_comm, star_zpow₀, star_ofNat]

/-- The determinant of `δ_x`, as an idele, is `2_∞ ^ ∑ i, x i`. -/
theorem ofInfiniteIdele_det_mul_ofFiniteIdele_det_dyadicDiagonal (x : p → ℤ) :
    IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det (dyadicDiagonal E x).1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det (dyadicDiagonal E x).2) =
      GlobalNumberFields.twoInf E ^ ∑ i, x i := by
  refine Units.ext (Prod.ext ?_ ?_)
  · simp [GeneralLinearGroup.val_det_apply, ← map_prod,
      Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (IsUnit.mk0 (2 : E) two_ne_zero)]
  · simp

/-- If `E` is totally complex with `f` infinite places, the square root of the idele norm of the
determinant of `δ_x` is `(2 ^ f) ^ ∑ i, x i`. -/
theorem sqrt_ideleNorm_det_dyadicDiagonal [IsTotallyComplex E] (x : p → ℤ) :
    √((GlobalNumberFields.ideleNorm
      (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det (dyadicDiagonal E x).1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det (dyadicDiagonal E x).2)) :
          NNReal) : ℝ) =
      ((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ ∑ i, x i := by
  rw [ofInfiniteIdele_det_mul_ofFiniteIdele_det_dyadicDiagonal,
    GlobalNumberFields.coe_ideleNorm_twoInf_zpow,
    IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace, pow_mul', ← zpow_natCast (_ ^ _) 2,
    zpow_comm, zpow_natCast, Real.sqrt_sq (by positivity)]

end TauCeti
