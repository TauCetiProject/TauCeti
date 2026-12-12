/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Steinberg.Basic

import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Semisimple
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic

/-!
# The Steinberg class function of `GL_{n+1}(k)` and its values

Over a finite field `k`, the **Steinberg class function**
`TauCeti.HallAlgebra.steinbergClassFunction` on `GL (Fin (n + 1)) k` is the alternating sum
`∑ s : Finset (Fin n), (-1) ^ (n - s.card) • P_s.indClassFunction 1`, where
`P_s := blockTriangularGroup k (fun i ↦ (s.filter (·.castSucc < i)).card)` is the standard
parabolic (block-triangular) subgroup determined by the cut set `s`.

Reading `TauCeti.HallAlgebra.toClassFunction_moebius_eq_sum_indClassFunction` in terms of
`steinbergClassFunction` gives `moebius.toClassFunction (Fin (n + 1)) = (-1) ^ (n + 1) • St_{n+1}`
and transfers the vanishing and torus-value formulas for `moebius` directly to `St_{n+1}`:
* `St_{n+1}` vanishes on every `g ∈ GL (Fin (n + 1)) k` whose endomorphism `Matrix.toLin' g.val`
  is not semisimple.
* If `z` generates a finite field extension `F = k[z]` and `Matrix.toLin' g.val` is conjugate over
  `k` to multiplication by `z` on a finite-dimensional `F`-vector space `V` of dimension `d`, then
  `St_{n+1}(g) = (-1) ^ (n + 1 + d) * |F| ^ binom(d, 2)` (equivalently
  `(-1) ^ (n + 1) * ∏_{0 ≤ i < d} (-|F| ^ i)`).
* At an element with irreducible characteristic polynomial, `St_{n+1}(g) = (-1)^n` by
  `Matrix.GeneralLinearGroup.steinbergClassFunction_apply_of_irreducible_charpoly`. Here
  `TauCeti.HallAlgebra.steinbergClassFunction_apply` uses the Hall value on a two-element lattice.
* At the identity, `St_{n+1}(1) = |k| ^ binom(n + 1, 2)`.

## Main definitions

* `TauCeti.HallAlgebra.steinbergClassFunction`: the alternating sum of parabolic permutation
  characters on `GL (Fin (n + 1)) k`.

## Main results

* `TauCeti.HallAlgebra.steinbergClassFunction_def`: defining parabolic-sum formula for
  `steinbergClassFunction n`.
* `TauCeti.HallAlgebra.toClassFunction_moebius_eq_neg_one_pow_smul_steinbergClassFunction`:
  `moebius.toClassFunction (Fin (n + 1)) = (-1) ^ (n + 1) • steinbergClassFunction n`.
* `TauCeti.HallAlgebra.steinbergClassFunction_eq_neg_one_pow_smul_toClassFunction_moebius`:
  `steinbergClassFunction n = (-1) ^ (n + 1) • moebius.toClassFunction (Fin (n + 1))`.
* `TauCeti.HallAlgebra.steinbergClassFunction_apply`: pointwise evaluation of
  `steinbergClassFunction n` in terms of `moebius`.
* `TauCeti.HallAlgebra.steinbergClassFunction_apply_eq_zero_of_not_isSemisimple`: vanishing of
  `steinbergClassFunction n` off semisimple elements of `GL (Fin (n + 1)) k`.
* `TauCeti.HallAlgebra.steinbergClassFunction_apply_of_lsmul`: value of `steinbergClassFunction n`
  on an element conjugate to scalar multiplication by a primitive element `z` of a finite extension
  `F = k[z]` on an `F`-vector space `V`.
* `TauCeti.HallAlgebra.steinbergClassFunction_apply_one`: degree formula
  `(steinbergClassFunction n).val 1 = |k| ^ (n + 1).choose 2`.

## References

* R. W. Carter, *Finite groups of Lie type: conjugacy classes and complex characters*, Wiley (1985),
  §6.4.
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
-/

public section

open Matrix
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k]

/-- The **Steinberg class function** on `GL (Fin (n + 1)) k`, defined as the alternating sum over
cut sets `s : Finset (Fin n)` of `(-1) ^ (n - s.card)` times the parabolic permutation character
induced from `blockTriangularGroup k (fun i ↦ (s.filter (·.castSucc < i)).card)`. -/
noncomputable def steinbergClassFunction (n : ℕ) : ClassFunction ℂ (GL (Fin (n + 1)) k) :=
  ∑ s : Finset (Fin n), (-1 : ℂ) ^ (n - s.card) •
    (blockTriangularGroup k
      (fun i : Fin (n + 1) ↦ (s.filter (·.castSucc < i)).card)).indClassFunction
        ⟨1, ClassFunction.mem_iff.mpr fun _ _ ↦ rfl⟩

/-- Defining parabolic-sum formula for `steinbergClassFunction`. -/
theorem steinbergClassFunction_def (n : ℕ) :
    steinbergClassFunction (k := k) n =
      ∑ s : Finset (Fin n), (-1 : ℂ) ^ (n - s.card) •
        (blockTriangularGroup k
          (fun i : Fin (n + 1) ↦ (s.filter (·.castSucc < i)).card)).indClassFunction
            ⟨1, ClassFunction.mem_iff.mpr fun _ _ ↦ rfl⟩ :=
  (rfl)

/-- The restriction of `moebius` to `GL (Fin (n + 1)) k` is `(-1) ^ (n + 1)` times the Steinberg
class function. -/
theorem toClassFunction_moebius_eq_neg_one_pow_smul_steinbergClassFunction (n : ℕ) :
    moebius.toClassFunction (Fin (n + 1)) =
      (-1 : ℂ) ^ (n + 1) • steinbergClassFunction (k := k) n := by
  rw [toClassFunction_moebius_eq_sum_indClassFunction, steinbergClassFunction_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_smul, ← pow_add]
  have hle : s.card ≤ n := (Finset.card_le_univ s).trans (by simp)
  congr 1
  rw [neg_one_pow_eq_pow_mod_two (s.card + 1), neg_one_pow_eq_pow_mod_two (n + 1 + (n - s.card))]
  congr 1
  omega

/-- The Steinberg class function on `GL (Fin (n + 1)) k` equals `(-1) ^ (n + 1)` times the
restriction of `moebius`. -/
theorem steinbergClassFunction_eq_neg_one_pow_smul_toClassFunction_moebius (n : ℕ) :
    steinbergClassFunction (k := k) n =
      (-1 : ℂ) ^ (n + 1) • moebius.toClassFunction (Fin (n + 1)) := by
  rw [toClassFunction_moebius_eq_neg_one_pow_smul_steinbergClassFunction, smul_smul, ← mul_pow]
  norm_num

/-- Pointwise evaluation of `steinbergClassFunction n` in terms of `moebius`. -/
theorem steinbergClassFunction_apply (n : ℕ) (g : GL (Fin (n + 1)) k) :
    (steinbergClassFunction (k := k) n).val g =
      (-1 : ℂ) ^ (n + 1) *
        (moebius : HallAlgebra k) (SimilarityClass.ofEnd (Matrix.toLin' g.val)) := by
  rw [steinbergClassFunction_eq_neg_one_pow_smul_toClassFunction_moebius]
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, toClassFunction_apply, smul_eq_mul]

/-- The Steinberg class function on `GL (Fin (n + 1)) k` vanishes at every element whose linear
endomorphism is not semisimple. -/
theorem steinbergClassFunction_apply_eq_zero_of_not_isSemisimple {n : ℕ}
    {g : GL (Fin (n + 1)) k} (hg : ¬ Module.End.IsSemisimple (Matrix.toLin' g.val)) :
    (steinbergClassFunction (k := k) n).val g = 0 := by
  rw [steinbergClassFunction_apply]
  have hzero : (moebius : HallAlgebra k) (SimilarityClass.ofEnd (Matrix.toLin' g.val)) = 0 := by
    by_contra hne
    exact hg (Module.End.isSemisimple_of_moebius_ne_zero _ hne)
  rw [hzero, mul_zero]

/-- **Steinberg character values on primary semisimple elements.** Let `F = k[z]` be a finite
extension generated by `z : F`, and let `g ∈ GL (Fin (n + 1)) k` be conjugate over `k` via
`e : V ≃ₗ[k] (Fin (n + 1) → k)` to scalar multiplication by `z` on an `F`-vector space `V` of
dimension `d = Module.finrank F V`. Then
`St_{n+1}(g) = (-1) ^ (n + 1 + d) * |F| ^ binom(d, 2)`. -/
theorem steinbergClassFunction_apply_of_lsmul {F V : Type*} [Field F] [Algebra k F]
    [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V] {n : ℕ}
    {z : F} (hz : Algebra.adjoin k {z} = ⊤) (e : V ≃ₗ[k] (Fin (n + 1) → k))
    {g : GL (Fin (n + 1)) k} (hg : e.conj (Algebra.lsmul k k V z) = Matrix.toLin' g.val) :
    (steinbergClassFunction (k := k) n).val g =
      (-1 : ℂ) ^ (n + 1 + Module.finrank F V) *
        (Nat.card F : ℂ) ^ (Module.finrank F V).choose 2 := by
  have : Module.Finite k V := Module.Finite.equiv e.symm
  rw [steinbergClassFunction_apply, ← hg, SimilarityClass.ofEnd_conj, moebius_ofEnd_lsmul hz,
    Lagrange.eval_nodal_range_pow_at_zero, ← mul_assoc, ← pow_add]

/-- The degree of the Steinberg class function on `GL (Fin (n + 1)) k` is `|k| ^ binom(n + 1, 2)`.
-/
@[simp]
theorem steinbergClassFunction_apply_one (n : ℕ) :
    (steinbergClassFunction (k := k) n).val 1 = (Nat.card k : ℂ) ^ (n + 1).choose 2 := by
  rw [steinbergClassFunction_apply, Units.val_one, Matrix.toLin'_apply', Matrix.mulVecLin_one,
    ← Module.End.one_eq_id, moebius_ofEnd_one, Module.finrank_fin_fun, ← mul_assoc, ← mul_pow]
  norm_num

end TauCeti.HallAlgebra

open TauCeti.HallAlgebra in
/-- Over a finite field, `steinbergClassFunction_apply` turns the Hall Möbius value `-1`
into the elliptic value `(-1)^n` of `steinbergClassFunction` in rank `n + 1`. -/
@[simp]
theorem Matrix.GeneralLinearGroup.steinbergClassFunction_apply_of_irreducible_charpoly
    {k : Type*} [Field k] [Finite k] {n : ℕ} (g : GL (Fin (n + 1)) k)
    (hg : Irreducible g.val.charpoly) :
    (steinbergClassFunction (k := k) n).val g = (-1 : ℂ) ^ n := by
  rw [steinbergClassFunction_apply, Module.End.moebius_ofEnd_of_irreducible_charpoly, pow_succ]
  · simp
  · simpa only [Matrix.toLin'_apply', Matrix.charpoly_mulVecLin] using hg
