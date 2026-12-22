/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.ReflectedTranspose

/-!
# The elementary subgroup preserves the standard-form value once the last row does

Let `A` be a commutative ring, `I` an ideal of `A`, `n ≥ 1` and `κ : GL_n(A, I) → C` a
homomorphism to a group satisfying the hypotheses of `Ideal.standardFormValue_reflectedTranspose`:
the hypotheses of `Ideal.StandardForm.value_eq_value`, invariance under conjugation by the
permutation matrix of the rotation `finRotate n`, and a kernel stable under transposition. Write
`f = Ideal.standardFormValue I κ` for the value function on `GL (n + 1) A` and `N` for its
conjugation stabilizer, the matrices `g` with `f (g x g⁻¹) = f x` for every `x`.

For `n ≥ 2`, the elementary matrices `e_{i,j}(c)` with `j ≠ 0` and `i ≠ n` lie in `N`
(`Ideal.transvectionUnit_mem_conjStabilizer`), and `N` is stable under the reflected transpose
(`Ideal.unop_reflectedTranspose_mem_conjStabilizer`), which sends `e_{i,j}(c)` to
`e_{σ j, σ i}(c)` for `σ` the transposition of `0` and `n`. This file shows that these facts reduce
the containment of the whole elementary subgroup in `N` to a single family of last-row elementary
matrices `e_{n,j}(c)`, for one interior index `j`, that is `j ≠ 0` and `j ≠ n`, and all `c ∈ A`
(`Ideal.elementarySubgroup_le_conjStabilizer_iff`):

* the commutator `[e_{n,j}(c), e_{j,k}(1)] = e_{n,k}(c)` gives every other interior index `k`;
* the reflected transpose carries `e_{n,k}(c)` to the first-column matrix `e_{k,0}(c)`;
* the commutator `[e_{n,j}(c), e_{j,0}(1)] = e_{n,0}(c)` gives the lower left corner.

Equivalently, `N` contains the elementary subgroup exactly when it contains the signed Weyl word
`e_{j,n}(1) e_{n,j}(-1) e_{j,n}(1)`, the signed transposition of `j` and the last index
(`Ideal.transvectionWeylElement_mem_conjStabilizer_iff`): conjugation by it carries the last-column
matrix `e_{j,n}(-c)`, which lies in `N`, to `e_{n,j}(c)`. For `j = n - 1` this is the signed
transposition of the last two coordinates, the final interchange in the argument of Bass, Milnor
and Serre (§10). Once it is established, `N` contains the signed cyclic permutation matrix
`TauCeti.signedCycleGL n`, which is elementary, so the value function is a homomorphism on
`GL_{n+1}(A, I)` whenever every matrix of `GL_{n+1}(A, I)` has a standard form
(`Ideal.standardFormValueHom`).

## Main results

* `Ideal.elementarySubgroup_le_conjStabilizer_iff`: the elementary subgroup lies in `N` if and only
  if `e_{n,j}(c)` does for every `c ∈ A`, for any one interior index `j`.
* `Ideal.transvectionWeylElement_mem_conjStabilizer_iff`: the elementary subgroup lies in `N` if
  and only if the signed transposition of an interior index `j` and the last index does.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §§9–10.
-/

public section

open Matrix Function TauCeti

variable {A : Type*} [CommRing A]

namespace Ideal

variable {n : ℕ} [NeZero n] {I : Ideal A} {C : Type*} [Group C]
  {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
      ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
  (hrot : ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    (x' : GL (Fin n) A) =
      permutationGL (finRotate n) * (x : GL (Fin n) A) * (permutationGL (finRotate n))⁻¹ →
        κ x' = κ x)
  (htr : ∀ x, κ x = 1 →
    κ (GeneralLinearGroup.transposeMulEquivKerMap (Fin n) (Ideal.Quotient.mk I) x).unop = 1)

include hrel hconj hrot htr in
/-- **The last row decides the elementary subgroup**: for an interior index `j`, that is `j ≠ 0`
and `j ≠ n`, conjugation by every elementary matrix preserves the values of the value function if
and only if conjugation by the last-row elementary matrices `e_{n,j}(c)`, `c ∈ A`, does. The other
last-row matrices `e_{n,k}(c)` are commutators of `e_{n,j}(c)` with interior elementary matrices,
the reflected transpose carries them to the first-column matrices `e_{k,0}(c)`, and `e_{n,0}(c)`
is the commutator of `e_{n,j}(c)` with `e_{j,0}(1)`; all other elementary matrices already preserve
the values. -/
theorem elementarySubgroup_le_conjStabilizer_iff {j : Fin (n + 1)} (hj₀ : j ≠ 0)
    (hj : j ≠ Fin.last n) :
    elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ) ↔
      ∀ c : A, transvectionUnit hj.symm c ∈ conjStabilizer (I.standardFormValue κ) := by
  refine ⟨fun h c ↦ h (transvectionUnit_mem_elementarySubgroup _ c), fun h ↦ ?_⟩
  have hn : 2 ≤ n := by
    simp only [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hj₀ hj
    omega
  -- The elementary matrices off the first column and the last row.
  have hgood {i k : Fin (n + 1)} (hik : i ≠ k) (hk₀ : k ≠ 0) (hi : i ≠ Fin.last n) (c : A) :
      transvectionUnit hik c ∈ conjStabilizer (I.standardFormValue κ) :=
    transvectionUnit_mem_conjStabilizer hrel hconj hn hik hk₀ hi c
  -- The last row, off the first column.
  have hlast {k : Fin (n + 1)} (hk : Fin.last n ≠ k) (hk₀ : k ≠ 0) (c : A) :
      transvectionUnit hk c ∈ conjStabilizer (I.standardFormValue κ) := by
    rcases eq_or_ne j k with rfl | hjk
    · exact h c
    rw [← mul_one c, ← commutatorElement_transvectionUnit hj.symm hjk hk c 1,
      commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem (h c) (hgood hjk hk₀ hj 1)) (inv_mem (h c)))
      (inv_mem (hgood hjk hk₀ hj 1))
  -- The first column, off the last row, by the reflected transpose.
  have hfirst {k : Fin (n + 1)} (hk₀ : k ≠ 0) (hk : k ≠ Fin.last n) (c : A) :
      transvectionUnit hk₀ c ∈ conjStabilizer (I.standardFormValue κ) := by
    have h' := unop_reflectedTranspose_mem_conjStabilizer κ hrel hconj hrot htr
      (hlast hk.symm hk₀ c)
    rwa [GeneralLinearGroup.unop_reflectedTranspose_transvectionUnit,
      transvectionUnit_congr _ hk₀ (Equiv.swap_apply_of_ne_of_ne hk₀ hk)
        (Equiv.swap_apply_right _ _)] at h'
  rw [elementarySubgroup_def, Subgroup.closure_le]
  rintro _ ⟨i, k, hik, c, rfl⟩
  rcases eq_or_ne k 0 with rfl | hk₀
  · rcases eq_or_ne i (Fin.last n) with rfl | hi
    · -- The lower left corner `e_{n,0}(c)`.
      rw [← mul_one c, ← commutatorElement_transvectionUnit hj.symm hj₀ hik c 1,
        commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem (h c) (hfirst hj₀ hj 1)) (inv_mem (h c)))
        (inv_mem (hfirst hj₀ hj 1))
    · exact hfirst hik hi c
  · rcases eq_or_ne i (Fin.last n) with rfl | hi
    · exact hlast hik hk₀ c
    · exact hgood hik hk₀ hi c

include hrel hconj hrot htr in
/-- **The last interchange decides the elementary subgroup**: for an interior index `j`, that is
`j ≠ 0` and `j ≠ n`, conjugation by every elementary matrix preserves the values of the value
function if and only if conjugation by the signed transposition `e_{j,n}(1) e_{n,j}(-1) e_{j,n}(1)`
of `j` and the last index does. Conjugation by this signed Weyl word carries `e_{j,n}(-c)`, which
preserves the values, to `e_{n,j}(c)`. -/
theorem transvectionWeylElement_mem_conjStabilizer_iff {j : Fin (n + 1)} (hj₀ : j ≠ 0)
    (hj : j ≠ Fin.last n) :
    transvectionWeylElement hj ∈ conjStabilizer (I.standardFormValue κ) ↔
      elementarySubgroup (Fin (n + 1)) A ≤ conjStabilizer (I.standardFormValue κ) := by
  refine ⟨fun h ↦ (elementarySubgroup_le_conjStabilizer_iff hrel hconj hrot htr hj₀ hj).2
    fun c ↦ ?_, fun h ↦ h (transvectionWeylElement_mem_elementarySubgroup hj)⟩
  have hn : 2 ≤ n := by
    simp only [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hj₀ hj
    omega
  rw [← neg_neg c, ← transvectionWeylElement_mul_transvectionUnit_mul_inv_self hj (-c),
    ← transvectionWeylElement_inv hj]
  exact mul_mem (mul_mem h (transvectionUnit_mem_conjStabilizer hrel hconj hn hj
    Fin.last_pos'.ne' hj (-c))) (inv_mem h)

end Ideal
