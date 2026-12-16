/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.G2.ShortRoot.IntegralToralClosure.Braid
public import TauCeti.Algebra.Lie.G2.ShortRoot.IntegralToralClosure.SimpleWeylPoint

/-!
# The longest Weyl representative in the integral short-root G₂ carrier

The Weyl group of type `G₂` is dihedral of order twelve, and its longest element `(s₀ s₁)³` acts
on the root lattice as `-1`. This file studies the corresponding product of the pinned rank-one
words `nᵢ = xᵢ(1) x₋ᵢ(-1) xᵢ(1)`,

```text
n = (n₀ n₁)³ = (n₁ n₀)³,
```

in the integral short-root carrier, over every commutative ring. In the weight basis of the
seven-dimensional module its matrix is the antidiagonal matrix with entries
`1, -1, 1, -1, 1, -1, 1`, so that

* `n` is an involution;
* conjugation by `n` reverses both indices of a matrix and multiplies the entry at `(a, b)` by
  `(-1) ^ (a + b)`;
* `n` inverts every point of the weight torus;
* `n` exchanges each numbered simple root subgroup with its opposite, negating the parameter.

Because the two expressions of `n` agree, `n` is fixed by every endomorphism of the carrier
that exchanges `n₀` and `n₁`. In characteristic three the exceptional isogeny is such an
endomorphism, which makes `n` the Weyl representative of the Ree groups `²G₂(q)`.

Nothing here identifies the carrier with an independently pinned group scheme of type `G₂`, or
computes the normalizer of the weight torus.

## Main declarations

* `TauCeti.G2ShortRoot.IntegralToralClosure.longestWeylPoint`: the point `(n₀ n₁)³`.
* `TauCeti.G2ShortRoot.IntegralToralClosure.coe_longestWeylPoint`: its matrix.
* `TauCeti.G2ShortRoot.IntegralToralClosure.longestWeylPoint_mul_self`: it is an involution.
* `TauCeti.G2ShortRoot.IntegralToralClosure.coe_longestWeylPoint_mul_mul_inv_apply`: the entries
  of a conjugate by it.
* `TauCeti.G2ShortRoot.IntegralToralClosure.longestWeylPoint_conj_weightTorusPoints` and
  `TauCeti.G2ShortRoot.IntegralToralClosure.longestWeylPoint_conj_rootSubgroupPoints`: its action
  on the weight torus and on the numbered simple root subgroups.
* `TauCeti.G2ShortRoot.IntegralToralClosure.longestWeylPoint_notMem_range_weightTorusPoints`: it
  is not a point of the weight torus.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §§7.2 and 13.7.
* R. Steinberg, *Lectures on Chevalley Groups*, §3, Lemma 20, and §11.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate IX.
-/

public section

open scoped Matrix

namespace TauCeti.G2ShortRoot.IntegralToralClosure

universe v

noncomputable section

/-- The representative `(n₀ n₁)³` of the longest element of the Weyl group of type `G₂`, in the
pinned rank-one words `nᵢ = xᵢ(1) x₋ᵢ(-1) xᵢ(1)`. -/
def longestWeylPoint (A : Type v) [CommRing A] : points A :=
  (simpleWeylPoint 0 A * simpleWeylPoint 1 A) ^ 3

/-- The longest Weyl representative is the cube of the product of the two pinned rank-one
words. -/
theorem longestWeylPoint_def (A : Type v) [CommRing A] :
    longestWeylPoint A = (simpleWeylPoint 0 A * simpleWeylPoint 1 A) ^ 3 :=
  (rfl)

/-- The longest Weyl representative is also the cube of the product of the two pinned rank-one
words in the other order: this is the braid relation of type `G₂`. -/
theorem longestWeylPoint_eq_simpleWeylPoint_one_mul_simpleWeylPoint_zero_pow (A : Type v)
    [CommRing A] :
    longestWeylPoint A = (simpleWeylPoint 1 A * simpleWeylPoint 0 A) ^ 3 := by
  rw [longestWeylPoint_def, simpleWeylPoint_def, simpleWeylPoint_def]
  exact rootSubgroupPoints_braid A

/-- The integral matrix of the longest Weyl representative: the antidiagonal matrix with entries
`1, -1, 1, -1, 1, -1, 1`. -/
def longestWeylPointMatrix : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun a b => if b = a.rev then (-1) ^ (a : ℕ) else 0

/-- The entries of the integral matrix of the longest Weyl representative. -/
@[simp]
theorem longestWeylPointMatrix_apply (a b : Fin 7) :
    longestWeylPointMatrix a b = if b = a.rev then (-1) ^ (a : ℕ) else 0 :=
  (rfl)

private theorem simpleWeylPointMatrix_mul_pow :
    (simpleWeylPointMatrix 0 * simpleWeylPointMatrix 1) ^ 3 = longestWeylPointMatrix := by
  rw [simpleWeylPointMatrix_zero, simpleWeylPointMatrix_one, pow_three]
  decide +kernel

private theorem longestWeylPointMatrix_mul_self :
    longestWeylPointMatrix * longestWeylPointMatrix = 1 := by
  decide +kernel

private theorem longestWeylPointMatrix_transpose :
    longestWeylPointMatrix.transpose = longestWeylPointMatrix := by
  decide +kernel

/-- The longest Weyl representative is the constant antidiagonal matrix with entries
`1, -1, 1, -1, 1, -1, 1`, over every commutative ring. -/
@[simp]
theorem coe_longestWeylPoint (A : Type v) [CommRing A] :
    ((longestWeylPoint A : Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) =
      longestWeylPointMatrix.map (Int.castRingHom A) := by
  rw [longestWeylPoint_def, Subgroup.coe_pow, Subgroup.coe_mul, Units.val_pow_eq_pow_val,
    Units.val_mul, coe_simpleWeylPoint, coe_simpleWeylPoint, ← Matrix.map_mul, ← Matrix.map_pow,
    simpleWeylPointMatrix_mul_pow]

/-- **The longest Weyl representative is an involution**, over every commutative ring. -/
@[simp]
theorem longestWeylPoint_mul_self (A : Type v) [CommRing A] :
    longestWeylPoint A * longestWeylPoint A = 1 := by
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, coe_longestWeylPoint, ← Matrix.map_mul,
    longestWeylPointMatrix_mul_self, Matrix.map_one _ (map_zero _) (map_one _), Subgroup.coe_one,
    Units.val_one]

/-- The longest Weyl representative is its own inverse. -/
theorem inv_longestWeylPoint (A : Type v) [CommRing A] :
    (longestWeylPoint A)⁻¹ = longestWeylPoint A :=
  inv_eq_of_mul_eq_one_left (longestWeylPoint_mul_self A)

variable {A : Type v} [CommRing A]

private theorem longestWeylPointMatrix_map_apply (a b : Fin 7) :
    longestWeylPointMatrix.map (Int.castRingHom A) a b =
      if b = a.rev then (-1 : A) ^ (a : ℕ) else 0 := by
  rw [Matrix.map_apply, longestWeylPointMatrix_apply]
  split_ifs <;> simp

private theorem longestWeylPointMatrix_map_apply' (a b : Fin 7) :
    longestWeylPointMatrix.map (Int.castRingHom A) a b =
      if a = b.rev then (-1 : A) ^ (b : ℕ) else 0 := by
  rw [← longestWeylPointMatrix_map_apply b a, Matrix.map_apply, Matrix.map_apply,
    ← Matrix.transpose_apply longestWeylPointMatrix, longestWeylPointMatrix_transpose]

/-- **Left multiplication by the longest Weyl representative reverses the rows of a matrix**,
with the sign `(-1) ^ a` at the row `a`. -/
theorem coe_longestWeylPoint_mul_apply (g : Matrix.GeneralLinearGroup (Fin 7) A) (a b : Fin 7) :
    (((longestWeylPoint A : Matrix.GeneralLinearGroup (Fin 7) A) * g :
        Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) a b =
      (-1) ^ (a : ℕ) * (g : Matrix (Fin 7) (Fin 7) A) a.rev b := by
  rw [Units.val_mul, coe_longestWeylPoint, Matrix.mul_apply]
  simp only [longestWeylPointMatrix_map_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **Conjugation by the longest Weyl representative reverses both indices of a matrix**, with
the sign `(-1) ^ (a + b)` at the entry `(a, b)`. In particular it exchanges upper and lower
triangular matrices. -/
theorem coe_longestWeylPoint_mul_mul_inv_apply (g : Matrix.GeneralLinearGroup (Fin 7) A)
    (a b : Fin 7) :
    (((longestWeylPoint A : Matrix.GeneralLinearGroup (Fin 7) A) * g *
        (longestWeylPoint A : Matrix.GeneralLinearGroup (Fin 7) A)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) a b =
      (-1) ^ ((a : ℕ) + b) * (g : Matrix (Fin 7) (Fin 7) A) a.rev b.rev := by
  rw [← Subgroup.coe_inv, inv_longestWeylPoint, Units.val_mul, Units.val_mul,
    coe_longestWeylPoint, Matrix.mul_apply]
  simp only [longestWeylPointMatrix_map_apply', mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply]
  simp only [longestWeylPointMatrix_map_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [pow_add]
  ring

/-- **The longest Weyl representative inverts the weight torus**, as the longest element of the
Weyl group acts by `-1` on the character lattice. -/
@[simp]
theorem longestWeylPoint_conj_weightTorusPoints (s : Fin 2 → Aˣ) :
    longestWeylPoint A * weightTorusPoints A s * (longestWeylPoint A)⁻¹ =
      (weightTorusPoints A s)⁻¹ := by
  rw [← map_inv]
  apply Subtype.ext
  apply Units.ext
  ext a b
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    coe_longestWeylPoint_mul_mul_inv_apply, coe_weightTorusPoints_eq_diagonal,
    coe_weightTorusPoints_eq_diagonal]
  by_cases hab : a = b
  · subst hab
    simp [Even.neg_one_pow (Even.add_self (a : ℕ)), weight_rev, torusCharacter_neg,
      torusCharacter_inv]
  · rw [Matrix.diagonal_apply_ne _ hab,
      Matrix.diagonal_apply_ne _ (fun h => hab (Fin.rev_injective h)), mul_zero]

/-- The longest Weyl representative normalizes the weight torus of the integral carrier. -/
theorem longestWeylPoint_mem_normalizer_weightTorusPoints (A : Type v) [CommRing A] :
    longestWeylPoint A ∈ Subgroup.normalizer (weightTorusPoints A).range :=
  (weightTorusPoints A).mem_normalizer_range_of_surjective inv_surjective fun s => by
    rw [longestWeylPoint_conj_weightTorusPoints, map_inv]

/-- Over a nontrivial ring the longest Weyl representative is not a point of the weight torus:
its matrix vanishes on the diagonal away from the middle index. -/
theorem longestWeylPoint_notMem_range_weightTorusPoints [Nontrivial A] :
    longestWeylPoint A ∉ (weightTorusPoints A).range := by
  rintro ⟨s, hs⟩
  have h := congrArg (fun g : points A =>
    ((g : Matrix.GeneralLinearGroup (Fin 7) A) : Matrix (Fin 7) (Fin 7) A) 0 0) hs
  rw [coe_weightTorusPoints_eq_diagonal, Matrix.diagonal_apply_eq, coe_longestWeylPoint,
    longestWeylPointMatrix_map_apply] at h
  exact (torusCharacter s (weight 0)).ne_zero (h.trans (by simp))

private theorem rootMatrix_swap (k : Fin 2 ⊕ Fin 2) :
    longestWeylPointMatrix * rootMatrix k * longestWeylPointMatrix = -rootMatrix k.swap := by
  rcases k with i | i <;> fin_cases i <;>
    simp only [Sum.swap_inl, Sum.swap_inr, rootMatrix_inl, rootMatrix_inr] <;> decide +kernel

private theorem rootDividedSquareMatrix_swap (k : Fin 2 ⊕ Fin 2) :
    longestWeylPointMatrix * rootDividedSquareMatrix k * longestWeylPointMatrix =
      rootDividedSquareMatrix k.swap := by
  rcases k with i | i <;> fin_cases i <;>
    simp only [Sum.swap_inl, Sum.swap_inr, rootDividedSquareMatrix_inl,
      rootDividedSquareMatrix_inr] <;> decide +kernel

/-- **The longest Weyl representative exchanges each numbered simple root subgroup with its
opposite**, negating the root parameter: `n x_{±αᵢ}(t) n⁻¹ = x_{∓αᵢ}(-t)`. -/
@[simp]
theorem longestWeylPoint_conj_rootSubgroupPoints (k : Fin 2 ⊕ Fin 2) (u : Multiplicative A) :
    longestWeylPoint A * rootSubgroupPoints k A u * (longestWeylPoint A)⁻¹ =
      rootSubgroupPoints k.swap A u⁻¹ := by
  have hX := congrArg (Int.castRingHom A).mapMatrix (rootMatrix_swap k)
  have hY := congrArg (Int.castRingHom A).mapMatrix (rootDividedSquareMatrix_swap k)
  have h1 := congrArg (Int.castRingHom A).mapMatrix longestWeylPointMatrix_mul_self
  simp only [map_mul, map_neg, map_one, RingHom.mapMatrix_apply] at hX hY h1
  apply Subtype.ext
  apply Units.ext
  rw [inv_longestWeylPoint, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul,
    coe_longestWeylPoint, coe_rootSubgroupPoints, coe_rootSubgroupPoints, toAdd_inv]
  simp only [Int.coe_castRingHom] at hX hY h1 ⊢
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, h1, hX, hY, neg_sq,
    smul_neg, neg_smul]

end

end TauCeti.G2ShortRoot.IntegralToralClosure
