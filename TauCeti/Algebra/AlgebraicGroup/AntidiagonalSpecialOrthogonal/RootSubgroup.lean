/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.Lie.Sl2.Gauss

/-!
# Root subgroups of `SO_l^J`

Let `J_l` be the antidiagonal matrix and `SO_l^J = {g ∈ SL_l : g J_l gᵀ = J_l}`
(`TauCeti.AntidiagonalSpecialOrthogonal`). Write `i' = l - 1 - i` (`Fin.rev i`) for the mirror
image of an index. For indices `i ≠ j` with `j ≠ i'`, neither of which is the middle index of
odd `l`, put

```text
N_ij = E_ij - E_{j' i'},    x_ij(a) = 1 + a N_ij.
```

Then `N_ij J_l` is antisymmetric, `N_ij J_l N_ijᵀ = 0` and `N_ij² = 0`, so `x_ij(a)` preserves
`J_l`, has determinant one, and `a ↦ x_ij(a)` is a homomorphism `𝔾ₐ → SO_l^J`. This file promotes
it to a morphism of affine group schemes over every commutative ring. For `i, j < l / 2`, `x_ij` is
the root subgroup of the root `ε_i - ε_j` of the diagonal torus
(`TauCeti.AntidiagonalSpecialOrthogonal.diagonalTorus`); for `i < l / 2 ≤ j` (so `j' < l / 2`) it
is that of `ε_i + ε_{j'}`, and for `j < l / 2 ≤ i` that of `-(ε_{i'} + ε_j)`. Since
`N_{j' i'} = -N_ij`, the pairs `(i, j)` and `(j', i')` give the same root subgroup with opposite
parameter, `x_{j' i'}(a) = x_ij(-a)`; this covers the pairs with `i, j ≥ l / 2`. In `1`-indexed
notation, `x_{ε_i - ε_j}(a) = I + a(E_ij - E_{l+1-j, l+1-i})`.

Each root subgroup is a closed subgroup scheme of `SO_l^J`. For `i < j` the matrix `x_ij(a)` is
upper triangular, and the root subgroup factors through the upper triangular subgroup of `SO_l^J`
as a closed subgroup scheme.

The construction follows `TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic`: the
natural homomorphism on algebra-valued points determines the coordinate Hopf-algebra morphism by
full faithfulness of the functor of points. The factorization through the upper triangular
subgroup follows `TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.RootSubgroup`.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.RootSubgroupIndex`: an index pair `(i, j)` as above, with
  `RootSubgroupIndex.opposite` the pair `(j, i)` of the opposite root.
* `TauCeti.AntidiagonalSpecialOrthogonal.rootMatrix`: the matrix `x_ij(a)`, with
  `rootMatrix_mul_formMatrix_mul_transpose` and `det_rootMatrix`.
* `TauCeti.AntidiagonalSpecialOrthogonal.rootMatrix_mul_rootMatrix_of_j_eq_i`,
  `TauCeti.AntidiagonalSpecialOrthogonal.commute_rootMatrix_rootMatrix` and
  `TauCeti.AntidiagonalSpecialOrthogonal.commute_rootMatrix_rootMatrix_of_j_eq_rev_i`: the
  commutator relations.
* `TauCeti.AntidiagonalSpecialOrthogonal.rootMatrix_mul_rootMatrix_opposite`: the relation between
  `x_ij` and `x_ji`.
* `TauCeti.AntidiagonalSpecialOrthogonal.rootSubgroupCoordinateMap` and
  `TauCeti.AntidiagonalSpecialOrthogonal.rootSubgroup`: the coordinate morphism and the
  group-scheme morphism `𝔾ₐ → SO_l^J`, a closed immersion, with
  `pointsMulEquiv_rootSubgroupPoints` on points.
* `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.rootSubgroup`: for `i < j`, the factored
  morphism `𝔾ₐ → B`, a closed immersion, with `rootSubgroup_comp_inclusion` and
  `pointsMulEquiv_rootSubgroupCoordinateMap` on points.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the root subgroups of the
  orthogonal groups in the antidiagonal model.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix WithConv

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u v w

/-! ### The matrices -/

/-- **An index pair for a root subgroup of `SO_l^J`**: two distinct indices `i ≠ j`, neither of
which is the middle index `i = l - 1 - i` of odd `l`, with `j ≠ l - 1 - i`, so that
`E_ij ≠ E_{j' i'}`. -/
@[ext]
structure RootSubgroupIndex (l : ℕ) where
  /-- The row index of the elementary matrix `E_ij`. -/
  i : Fin l
  /-- The column index of the elementary matrix `E_ij`. -/
  j : Fin l
  ne : i ≠ j
  i_ne_rev : i ≠ Fin.rev i
  j_ne_rev : j ≠ Fin.rev j
  j_ne_rev_i : j ≠ Fin.rev i

namespace RootSubgroupIndex

variable {l : ℕ} (r : RootSubgroupIndex l)

/-- The index `(j, i)` of the root opposite to that of `(i, j)`. -/
def opposite : RootSubgroupIndex l :=
  ⟨r.j, r.i, r.ne.symm, r.j_ne_rev, r.i_ne_rev,
    fun h ↦ r.j_ne_rev_i (by rw [h, Fin.rev_rev])⟩

@[simp]
theorem i_opposite : r.opposite.i = r.j :=
  (rfl)

@[simp]
theorem j_opposite : r.opposite.j = r.i :=
  (rfl)

/-- Taking the opposite index twice gives the index back. -/
@[simp]
theorem opposite_opposite : r.opposite.opposite = r :=
  (rfl)

/-- The row index `i` of a root index `(i, j)` is not the mirror image of `j`. -/
theorem i_ne_rev_j : r.i ≠ r.j.rev := by
  simpa only [i_opposite, j_opposite] using r.opposite.j_ne_rev_i

end RootSubgroupIndex

section Matrices

variable {A : Type w} [CommRing A] {l : ℕ}

/-- `E_ij J_l = E_{i j'}`. -/
theorem single_mul_formMatrix (i j : Fin l) :
    Matrix.single i j (1 : A) * formMatrix A l = Matrix.single i (Fin.rev j) 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [single_apply, formMatrix_apply, and_true, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp_all
  · intro b _ hb
    simp [hb.symm]
  · simp

/-- The nilpotent matrix `N_ij = E_ij - E_{j' i'}`. -/
def rootNilpotent (i j : Fin l) : Matrix (Fin l) (Fin l) A :=
  Matrix.single i j 1 - Matrix.single (Fin.rev j) (Fin.rev i) 1

/-- The nilpotent matrix `N_ij` is `E_ij - E_{j' i'}`. -/
theorem rootNilpotent_def (i j : Fin l) :
    rootNilpotent (A := A) i j = Matrix.single i j 1 - Matrix.single (Fin.rev j) (Fin.rev i) 1 :=
  (rfl)

/-- `N_ij J_l = E_{i j'} - E_{j' i}`. -/
theorem rootNilpotent_mul_formMatrix (i j : Fin l) :
    rootNilpotent (A := A) i j * formMatrix A l =
      Matrix.single i (Fin.rev j) 1 - Matrix.single (Fin.rev j) i 1 := by
  rw [rootNilpotent, sub_mul, single_mul_formMatrix, single_mul_formMatrix, Fin.rev_rev]

/-- `J_l N_ijᵀ = -(N_ij J_l)`: the matrix `N_ij J_l` is antisymmetric. -/
theorem formMatrix_mul_transpose_rootNilpotent (i j : Fin l) :
    formMatrix A l * (rootNilpotent (A := A) i j)ᵀ = -(rootNilpotent i j * formMatrix A l) := by
  rw [← transpose_formMatrix A l, ← transpose_mul, transpose_formMatrix,
    rootNilpotent_mul_formMatrix, transpose_sub, transpose_single, transpose_single, neg_sub]

variable (r : RootSubgroupIndex l)

/-- `N_ij J_l N_ijᵀ = 0`. -/
theorem rootNilpotent_mul_formMatrix_mul_transpose :
    rootNilpotent (A := A) r.i r.j * formMatrix A l * (rootNilpotent r.i r.j)ᵀ = 0 := by
  have hrev : Fin.rev r.j ≠ Fin.rev r.i := fun h => r.ne (Fin.rev_injective h).symm
  rw [rootNilpotent_mul_formMatrix, rootNilpotent, transpose_sub, transpose_single,
    transpose_single, sub_mul, mul_sub, mul_sub,
    single_mul_single_of_ne _ _ _ _ (Ne.symm r.j_ne_rev),
    single_mul_single_of_ne _ _ _ _ hrev,
    single_mul_single_of_ne _ _ _ _ r.ne,
    single_mul_single_of_ne _ _ _ _ r.i_ne_rev]
  simp

/-- `N_ij² = 0`. -/
theorem rootNilpotent_mul_self :
    rootNilpotent (A := A) r.i r.j * rootNilpotent r.i r.j = 0 := by
  have hrev : Fin.rev r.i ≠ Fin.rev r.j := fun h => r.ne (Fin.rev_injective h)
  rw [rootNilpotent, sub_mul, mul_sub, mul_sub,
    single_mul_single_of_ne _ _ _ _ (Ne.symm r.ne),
    single_mul_single_of_ne _ _ _ _ r.j_ne_rev,
    single_mul_single_of_ne _ _ _ _ (Ne.symm r.i_ne_rev),
    single_mul_single_of_ne _ _ _ _ hrev]
  simp

/-- **The root matrix** `x_ij(a) = 1 + a N_ij = 1 + a(E_ij - E_{j' i'})`. -/
def rootMatrix (a : A) : Matrix (Fin l) (Fin l) A :=
  1 + a • rootNilpotent r.i r.j

/-- The root matrix is `1 + a N_ij`. -/
theorem rootMatrix_def (a : A) : rootMatrix r a = 1 + a • rootNilpotent r.i r.j :=
  (rfl)

/-- `x_ij(0) = 1`. -/
@[simp]
theorem rootMatrix_zero : rootMatrix r (0 : A) = 1 := by
  rw [rootMatrix, zero_smul, add_zero]

/-- `x_ij(a + b) = x_ij(a) x_ij(b)`. -/
theorem rootMatrix_add (a b : A) : rootMatrix r (a + b) = rootMatrix r a * rootMatrix r b := by
  simp only [rootMatrix, add_mul, mul_add, one_mul, mul_one, smul_mul_smul, rootNilpotent_mul_self,
    smul_zero, add_smul]
  abel

/-- **`x_ij(a)` preserves `J_l`**: `x_ij(a) J_l x_ij(a)ᵀ = J_l`. -/
theorem rootMatrix_mul_formMatrix_mul_transpose (a : A) :
    rootMatrix r a * formMatrix A l * (rootMatrix r a)ᵀ = formMatrix A l := by
  simp [rootMatrix, add_mul, mul_add, formMatrix_mul_transpose_rootNilpotent,
    rootNilpotent_mul_formMatrix_mul_transpose]

/-- `x_ij(a)` is the product of the two commuting transvections `1 + a E_ij` and
`1 - a E_{j' i'}`. -/
theorem rootMatrix_eq_transvection_mul_transvection (a : A) :
    rootMatrix r a = transvection r.i r.j a * transvection (Fin.rev r.j) (Fin.rev r.i) (-a) := by
  simp [transvection, rootMatrix, rootNilpotent, mul_add, add_mul,
    single_mul_single_of_ne _ _ _ _ r.j_ne_rev, single_neg, sub_eq_add_neg, add_assoc]

/-- **`x_ij(a)` has determinant one.** -/
@[simp]
theorem det_rootMatrix (a : A) : (rootMatrix r a).det = 1 := by
  rw [rootMatrix_eq_transvection_mul_transvection, det_mul, det_transvection_of_ne _ _ r.ne,
    det_transvection_of_ne _ _ fun h => r.ne (Fin.rev_injective h).symm, mul_one]

/-- For `i < j`, the root matrix `x_ij(a)` is upper triangular. -/
theorem isUpperTriangular_rootMatrix (h : r.i < r.j) (a : A) :
    (rootMatrix r a).IsUpperTriangular := by
  intro p q hpq
  have h1 := blockTriangular_single (b := id) h.le (1 : A) hpq
  have h2 := blockTriangular_single (b := id) (i := Fin.rev r.j) (j := Fin.rev r.i)
    (Fin.rev_le_rev.mpr h.le) (1 : A) hpq
  simp [rootMatrix, rootNilpotent, Matrix.one_apply_ne (show p ≠ q from hpq.ne'), h1, h2]

/-- The entry of `x_ij(a)` at `(i, j)` is `a`. -/
@[simp]
theorem rootMatrix_apply_i_j (a : A) : rootMatrix r a r.i r.j = a := by
  have h : ¬(Fin.rev r.j = r.i ∧ Fin.rev r.i = r.j) := fun h ↦
    r.i_ne_rev_j h.1.symm
  simp [rootMatrix, rootNilpotent, Matrix.one_apply_ne r.ne, h]

/-- The entry of `x_ij(a)` at `(j', i')` is `-a`. -/
@[simp]
theorem rootMatrix_apply_rev_rev (a : A) :
    rootMatrix r a (Fin.rev r.j) (Fin.rev r.i) = -a := by
  have h : ¬(r.i = Fin.rev r.j ∧ r.j = Fin.rev r.i) := fun h => r.j_ne_rev_i h.2
  have h' : Fin.rev r.j ≠ Fin.rev r.i := fun h => r.ne (Fin.rev_injective h).symm
  simp [rootMatrix, rootNilpotent, Matrix.one_apply_ne h', h]

/-- Mapping a root matrix entrywise along a ring homomorphism gives the root matrix of the image
parameter. -/
theorem map_rootMatrix {B : Type v} [CommRing B] (f : A →+* B) (a : A) :
    (rootMatrix r a).map f = rootMatrix r (f a) := by
  ext p q
  simp [rootMatrix, rootNilpotent, Matrix.one_apply, Matrix.single_apply, apply_ite f]

/-- The root matrix acts by `x ↦ x + a x_j e_i - a x_{i'} e_{j'}`. -/
theorem rootMatrix_mulVec (a : A) (x : Fin l → A) :
    rootMatrix r a *ᵥ x = x + Pi.single r.i (a * x r.j) + Pi.single r.j.rev (-(a * x r.i.rev)) := by
  ext p
  simp only [rootMatrix_def, rootNilpotent_def, add_mulVec, one_mulVec, smul_mulVec, sub_mulVec,
    single_mulVec_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-! ### The commutator relations -/

/-- **The commutator of two root matrices whose roots add to a root**:
`x_ij(a) x_jk(b) = x_ik(ab) x_jk(b) x_ij(a)`. -/
theorem rootMatrix_mul_rootMatrix_of_j_eq_i (r s t : RootSubgroupIndex l) (hrs : r.j = s.i)
    (hi : t.i = r.i) (hj : t.j = s.j) (a b : A) :
    rootMatrix r a * rootMatrix s b =
      rootMatrix t (a * b) * (rootMatrix s b * rootMatrix r a) := by
  have h1 := r.ne
  have h2 : r.j ≠ s.j := hrs ▸ s.ne
  have h3 : r.i ≠ s.j := hi ▸ hj ▸ t.ne
  have h4 := r.j_ne_rev_i
  have h5 : s.j ≠ r.j.rev := hrs ▸ s.j_ne_rev_i
  refine mulVec_injective (funext fun x ↦ ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [rootMatrix_mulVec, hi, hj, ← hrs, Pi.add_apply, Pi.single_apply, Fin.rev_rev,
    Fin.rev_eq_iff, h1, h2.symm, h3, h3.symm, h4, Fin.rev_ne_iff.mp h4.symm, h5,
    Fin.rev_ne_iff.mp h5.symm, r.i_ne_rev, s.j_ne_rev, ite_true, ite_false]
  split_ifs <;> ring

/-- **Two root matrices commute** when the products of their nilpotent parts vanish: `x_ij(a)` and
`x_pq(b)` commute if `j ≠ p`, `q ≠ i`, `j ≠ q'` and `p ≠ i'`. The row indices `i`, `p` may agree,
and so may the column indices `j`, `q`. -/
theorem commute_rootMatrix_rootMatrix (r s : RootSubgroupIndex l) (h1 : r.j ≠ s.i)
    (h2 : s.j ≠ r.i) (h3 : r.j ≠ s.j.rev) (h4 : s.i ≠ r.i.rev) (a b : A) :
    Commute (rootMatrix r a) (rootMatrix s b) := by
  refine mulVec_injective (funext fun x ↦ ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [rootMatrix_mulVec, Pi.add_apply, Pi.single_apply, Fin.rev_rev,
    Fin.rev_eq_iff, h1, h1.symm, h2, h2.symm, h3, Fin.rev_ne_iff.mp h3.symm, h4,
    Fin.rev_ne_iff.mp h4.symm, ite_false]
  split_ifs <;> ring

/-- The root matrices `x_ij(a)` and `x_{k i'}(b)` commute for every `k`. For `k = j` the sum of
their roots is twice the weight of `i`, which is not a root. -/
theorem commute_rootMatrix_rootMatrix_of_j_eq_rev_i (r s : RootSubgroupIndex l)
    (hj : s.j = r.i.rev) (a b : A) : Commute (rootMatrix r a) (rootMatrix s b) := by
  have h1 := r.ne
  have h2 := r.j_ne_rev_i
  by_cases hi : s.i = r.j
  swap
  · exact commute_rootMatrix_rootMatrix r s (Ne.symm hi) (hj ▸ r.i_ne_rev.symm)
      (by rw [hj, Fin.rev_rev]; exact h1.symm) (hj ▸ s.ne) a b
  refine mulVec_injective (funext fun x ↦ ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [rootMatrix_mulVec, hi, hj, Pi.add_apply, Pi.single_apply, Fin.rev_rev,
    Fin.rev_eq_iff, h1, h1.symm, h2, Fin.rev_ne_iff.mp h2.symm, r.i_ne_rev, ite_true,
    ite_false]
  split_ifs <;> ring

/-! ### The relation between opposite root matrices -/

/-- `N_ij N_ji = E_ii + E_{j' j'}`. -/
private theorem rootNilpotent_mul_rootNilpotent_opposite :
    rootNilpotent (A := A) r.i r.j * rootNilpotent r.j r.i =
      single r.i r.i 1 + single r.j.rev r.j.rev 1 := by
  simp [rootNilpotent_def, sub_mul, mul_sub, single_mul_single_of_ne _ _ _ _ r.j_ne_rev_i,
    single_mul_single_of_ne _ _ _ _ r.j_ne_rev_i.symm]

/-- `N_ij N_ji N_ij = N_ij`. -/
private theorem rootNilpotent_mul_rootNilpotent_mul_rootNilpotent :
    rootNilpotent (A := A) r.i r.j * rootNilpotent r.j r.i * rootNilpotent r.i r.j =
      rootNilpotent r.i r.j := by
  rw [rootNilpotent_mul_rootNilpotent_opposite]
  simp [rootNilpotent_def, add_mul, mul_sub, single_mul_single_of_ne _ _ _ _ r.i_ne_rev_j,
    single_mul_single_of_ne _ _ _ _ r.i_ne_rev_j.symm]

/-- **The relation between opposite long root matrices**: if `c = 1 + ab` is invertible with inverse
`c'`, then `x_ij(a) x_ji(b) = x_ji(c' b) h x_ij(c' a)`, where `h` is the diagonal matrix with `c` at
`i` and `j'`, `c'` at `j` and `i'`, and `1` elsewhere. -/
theorem rootMatrix_mul_rootMatrix_opposite (r : RootSubgroupIndex l) {a b c c' : A}
    (hc : c = 1 + a * b) (hcc : c * c' = 1) {d : Fin l → A} (hi : d r.i = c) (hj : d r.j = c')
    (hi' : d r.i.rev = c') (hj' : d r.j.rev = c)
    (hd : ∀ k, k ≠ r.i → k ≠ r.j → k ≠ r.i.rev → k ≠ r.j.rev → d k = 1) :
    rootMatrix r a * rootMatrix r.opposite b =
      rootMatrix r.opposite (c' * b) * diagonal d * rootMatrix r (c' * a) := by
  have hdiag : diagonal d =
      1 + (c - 1) • (rootNilpotent r.i r.j * rootNilpotent r.j r.i) +
        (c' - 1) • (rootNilpotent r.j r.i * rootNilpotent r.i r.j) := by
    have hopp := rootNilpotent_mul_rootNilpotent_opposite (A := A) r.opposite
    simp only [RootSubgroupIndex.i_opposite, RootSubgroupIndex.j_opposite] at hopp
    rw [rootNilpotent_mul_rootNilpotent_opposite, hopp]
    simp only [← diagonal_one, ← diagonal_single, ← diagonal_smul, diagonal_add]
    congr 1
    funext k
    have h1 := r.ne
    have h2 := r.i_ne_rev
    have h3 := r.j_ne_rev
    have h4 := r.j_ne_rev_i
    have h5 := r.i_ne_rev_j
    obtain rfl | k1 := eq_or_ne k r.i
    · simp [hi, h1, h2, h5]
    obtain rfl | k2 := eq_or_ne k r.j
    · simp [hj, h1.symm, h3, h4]
    obtain rfl | k3 := eq_or_ne k r.i.rev
    · simp [hi', h1, h2.symm, h4.symm]
    obtain rfl | k4 := eq_or_ne k r.j.rev
    · simp [hj', h1.symm, h3.symm, h5.symm]
    · simp [hd k k1 k2 k3 k4, k1, k2, k3, k4]
  have hFF := rootNilpotent_mul_self (A := A) r.opposite
  have hFEF := rootNilpotent_mul_rootNilpotent_mul_rootNilpotent (A := A) r.opposite
  simp only [RootSubgroupIndex.i_opposite, RootSubgroupIndex.j_opposite] at hFF hFEF
  have h := Sl2.gauss_of_mul_self_eq_zero (rootNilpotent_mul_self r) hFF
    (rootNilpotent_mul_rootNilpotent_mul_rootNilpotent r) hFEF a b
    ⟨c, c', hcc, (mul_comm c' c).trans hcc⟩ hc
  rw [Units.inv_mk, Units.val_mk, Units.val_mk, ← hdiag] at h
  simpa only [rootMatrix_def, RootSubgroupIndex.i_opposite, RootSubgroupIndex.j_opposite,
    mul_comm c'] using h

end Matrices

/-! ### The homomorphism on points -/

section Points

variable {l : ℕ} (r : RootSubgroupIndex l) (A : Type w) [CommRing A]

/-- The root subgroup `a ↦ x_ij(a)` as a homomorphism into `GL_l(A)`. -/
def rootHom : Multiplicative A →* GL (Fin l) A where
  toFun a :=
    ⟨rootMatrix r a.toAdd, rootMatrix r (-a.toAdd),
      by rw [← rootMatrix_add, add_neg_cancel, rootMatrix_zero],
      by rw [← rootMatrix_add, neg_add_cancel, rootMatrix_zero]⟩
  map_one' := Units.ext (rootMatrix_zero r)
  map_mul' a b := Units.ext (rootMatrix_add r a.toAdd b.toAdd)

variable {A}

/-- The matrix of `rootHom` at `a` is the root matrix `x_ij(a)`. -/
@[simp]
theorem coe_rootHom (a : Multiplicative A) :
    (rootHom r A a : Matrix (Fin l) (Fin l) A) = rootMatrix r a.toAdd :=
  (rfl)

/-- The root subgroup lands in the points of `SO_l^J`. -/
theorem rootHom_mem_pointsSubgroup (a : Multiplicative A) :
    rootHom r A a ∈ pointsSubgroup l A :=
  (mem_pointsSubgroup_iff _).mpr
    ⟨det_rootMatrix r _, rootMatrix_mul_formMatrix_mul_transpose r _⟩

/-- **The root subgroup on points**, `a ↦ x_ij(a)`, as a homomorphism into the points of
`SO_l^J`. -/
def rootPoints : Multiplicative A →* pointsSubgroup l A :=
  (rootHom r A).codRestrict _ (rootHom_mem_pointsSubgroup r)

/-- The underlying invertible matrix of `rootPoints` at `a` is `rootHom` at `a`. -/
@[simp]
theorem coe_rootPoints (a : Multiplicative A) :
    ((rootPoints r a : pointsSubgroup l A) : GL (Fin l) A) = rootHom r A a :=
  (rfl)

/-- The root subgroup on points is natural in the value ring. -/
theorem pointsSubgroupMap_rootPoints {B : Type v} [CommRing B] (f : A →+* B)
    (a : Multiplicative A) :
    pointsSubgroupMap f (rootPoints r a) = rootPoints r (Multiplicative.ofAdd (f a.toAdd)) := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_pointsSubgroupMap, coe_rootPoints, coe_rootPoints]
  ext p q
  rw [Matrix.GeneralLinearGroup.map_apply, coe_rootHom, coe_rootHom, toAdd_ofAdd,
    ← map_rootMatrix, Matrix.map_apply]

end Points

/-! ### Hopf points and the group-scheme morphism -/

section HopfPoints

variable {R : Type u} [CommRing R] {l : ℕ} (r : RootSubgroupIndex l)
variable {A : Type w} [CommRing A] [Algebra R A]
variable {B : Type v} [CommRing B] [Algebra R B]

/-- The root subgroup on Hopf points: an `A`-point of `𝔾ₐ` goes to the `A`-point of `SO_l^J` given
by its root matrix. -/
noncomputable def rootSubgroupPoints :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R l →ₐ[R] A) :=
  (pointsMulEquiv R l (A := A)).symm.toMonoidHom.comp
    ((rootPoints r).comp (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).toMonoidHom)

/-- Under the point equivalence of `SO_l^J`, a root point is the root matrix of its additive
parameter. -/
@[simp↓]
theorem pointsMulEquiv_rootSubgroupPoints
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    pointsMulEquiv R l (A := A) (rootSubgroupPoints r q) =
      rootPoints r (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) q) := by
  rw [rootSubgroupPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- The root subgroup on Hopf points is natural in the value algebra. -/
theorem mapValue_rootSubgroupPoints (φ : A →ₐ[R] B)
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R l) φ (rootSubgroupPoints r q) =
      rootSubgroupPoints r (AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) φ q) := by
  apply (pointsMulEquiv R l (A := B)).injective
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_rootSubgroupPoints,
    pointsMulEquiv_rootSubgroupPoints, pointsSubgroupMap_rootPoints]
  congr 1
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd, AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue, AlgHom.coe_toRingHom]

/-- The natural transformation of group-valued points given by the root subgroup. -/
noncomputable def rootSubgroupPointsMap :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R l) where
  app A := GrpCat.ofHom (rootSubgroupPoints (A := A) r)
  naturality _ _ φ := by
    ext q
    exact (mapValue_rootSubgroupPoints r φ.hom q).symm

/-- A component of the natural root points map is the root point homomorphism. -/
@[simp]
theorem rootSubgroupPointsMap_app (A : CommAlgCat.{w} R) :
    (rootSubgroupPointsMap (R := R) r).app A = GrpCat.ofHom (rootSubgroupPoints r) :=
  (rfl)

end HopfPoints

section Scheme

variable {R : Type u} [CommRing R] {l : ℕ} (r : RootSubgroupIndex l)

/-- **The coordinate morphism `O(SO_l^J) → O(𝔾ₐ)` of the root subgroup**, recovered from its
natural action on points. -/
noncomputable def rootSubgroupCoordinateMap :
    coordinateHopfAlgebra R l ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.homOfPointsMap (rootSubgroupPointsMap.{u, u} (R := R) r)

/-- Precomposition by the root coordinate morphism is the natural root map on points. -/
theorem mapPointsFunctor_rootSubgroupCoordinateMap :
    (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
      (rootSubgroupCoordinateMap (R := R) r) :
      HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
        HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R l)) =
      rootSubgroupPointsMap.{u, u} r :=
  CommHopfAlgCat.mapPointsFunctor_homOfPointsMap _

/-- Over any value-algebra universe, the root coordinate morphism induces the root point
homomorphism. -/
@[simp↓]
theorem mapPointsFunctor_rootSubgroupCoordinateMap_app (A : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (rootSubgroupCoordinateMap (R := R) r)).app A q =
      rootSubgroupPoints r q := by
  rw [rootSubgroupCoordinateMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app,
    rootSubgroupPointsMap_app]
  -- Applying `GrpCat.ofHom (rootSubgroupPoints r)` is applying `rootSubgroupPoints r`;
  -- `GrpCat.ofHom_apply` does not fire because the source is spelled `pointsFunctor.obj`.
  refine (mapValue_rootSubgroupPoints r q.ofConv _).trans ?_
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- **The root subgroup `x_ij : 𝔾ₐ → SO_l^J`**, as a morphism of affine group schemes over the
base ring. -/
noncomputable def rootSubgroup : AdditiveGroup.groupScheme R ⟶ groupScheme R l :=
  eqToHom (AdditiveGroup.groupScheme_def R) ≫
    (hopfSpec (CommRingCat.of R)).map (rootSubgroupCoordinateMap r).op ≫
    eqToHom (groupScheme_def R l).symm

/-- The root subgroup is relative spectrum applied contravariantly to its coordinate morphism. -/
theorem rootSubgroup_def :
    rootSubgroup (R := R) r =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (hopfSpec (CommRingCat.of R)).map (rootSubgroupCoordinateMap r).op ≫
        eqToHom (groupScheme_def R l).symm :=
  (rfl)

/-- **The generic point of the root subgroup**: restricting functions from `GL_l` to `SO_l^J` and
then to the root subgroup sends the generic matrix to the root matrix of the coordinate of
`𝔾ₐ`. -/
theorem pointToGeneralLinear_coordinateMap_comp_rootSubgroupCoordinateMap :
    ((GeneralLinear.pointToGeneralLinear l
        (toConv (coordinateMap R l ≫ rootSubgroupCoordinateMap r).hom.toAlgHom) :
        GL (Fin l) (AdditiveGroup.coordinateHopfAlgebra R)) :
      Matrix (Fin l) (Fin l) (AdditiveGroup.coordinateHopfAlgebra R)) =
      rootMatrix r (SymmetricAlgebra.ι R R 1) := by
  let q₀ : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R]
      AdditiveGroup.coordinateHopfAlgebra R) := toConv (AlgHom.id R _)
  have happ := mapPointsFunctor_rootSubgroupCoordinateMap_app r
    (CommAlgCat.of R (AdditiveGroup.coordinateHopfAlgebra R)) q₀
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, AlgHom.id_comp] at happ
  have hpt : GeneralLinear.pointToGeneralLinear l
      (toConv (coordinateMap R l ≫ rootSubgroupCoordinateMap r).hom.toAlgHom) =
      (pointsMulEquiv R l (A := AdditiveGroup.coordinateHopfAlgebra R)
        (rootSubgroupPoints r q₀) : GL (Fin l) _) := by
    rw [← pointsMulEquiv_coe, ← happ, CommHopfAlgCat.quotientPointsHom_apply,
      ← GeneralLinear.pointsMulEquiv_apply, coordinateMap_def, CommHopfAlgCat.hom_comp,
      BialgHom.comp_toAlgHom, WithConv.ofConv_toConv]
  rw [hpt, pointsMulEquiv_rootSubgroupPoints, coe_rootPoints, coe_rootHom]
  simp [q₀]

/-- The root coordinate morphism sends the coordinate at `(a, b)` to the `(a, b)` entry of the root
matrix of the coordinate of `𝔾ₐ`. -/
@[simp↓]
theorem rootSubgroupCoordinateMap_coordinateMap_genericMatrix (a b : Fin l) :
    (rootSubgroupCoordinateMap r).hom
        ((coordinateMap R l).hom (GeneralLinear.genericMatrix R l a b)) =
      rootMatrix r (SymmetricAlgebra.ι R R 1) a b := by
  rw [← pointToGeneralLinear_coordinateMap_comp_rootSubgroupCoordinateMap,
    GeneralLinear.pointToGeneralLinear_apply, GeneralLinear.genericMatrix_apply,
    WithConv.ofConv_toConv, CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom]

/-- The root coordinate morphism is surjective: the entry at `(i, j)` restricts to the coordinate
of `𝔾ₐ`. -/
theorem rootSubgroupCoordinateMap_surjective :
    Function.Surjective (rootSubgroupCoordinateMap (R := R) r).hom := by
  apply (rootSubgroupCoordinateMap (R := R) r).hom.toAlgHom.surjective_of_ι_one_mem_range
  exact ⟨_, (rootSubgroupCoordinateMap_coordinateMap_genericMatrix r r.i r.j).trans
    (rootMatrix_apply_i_j r _)⟩

/-- **The root subgroup is a closed subgroup scheme of `SO_l^J`.** -/
instance isClosedImmersion_rootSubgroup :
    IsClosedImmersion (rootSubgroup (R := R) r).hom.hom.left := by
  rw [rootSubgroup_def]
  exact (CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_comp_eqToHom_iff
    (AdditiveGroup.groupScheme_def R) (groupScheme_def R l) _).mpr
    (rootSubgroupCoordinateMap_surjective r)

end Scheme

/-! ### Positive roots and the upper triangular subgroup -/

namespace UpperTriangular

variable (R : Type u) [CommRing R] {l : ℕ} (r : RootSubgroupIndex l)

/-- For `i < j`, restricting functions from `GL_l` to `SO_l^J` and then to the root subgroup kills
the defining Hopf ideal of the upper triangular subgroup of `SO_l^J`. -/
theorem definingHopfIdeal_toIdeal_le_ker_rootSubgroupCoordinateMap (h : r.i < r.j) :
    (definingHopfIdeal R l).toIdeal ≤
      RingHom.ker (AntidiagonalSpecialOrthogonal.coordinateMap R l ≫
        rootSubgroupCoordinateMap r).hom.toAlgHom.toRingHom := by
  rw [← GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker,
    hopfIdealPointsSubgroup_definingHopfIdeal, mem_pointsSubgroup_iff,
    AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff,
    pointToGeneralLinear_coordinateMap_comp_rootSubgroupCoordinateMap]
  exact ⟨⟨det_rootMatrix r _, rootMatrix_mul_formMatrix_mul_transpose r _⟩,
    isUpperTriangular_rootMatrix r h _⟩

/-- **The coordinate morphism `O(B) → O(𝔾ₐ)` of a positive root subgroup**, for `i < j`, where
`B` is the upper triangular subgroup of `SO_l^J`. -/
noncomputable def rootSubgroupCoordinateMap (h : r.i < r.j) :
    coordinateHopfAlgebra R l ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.liftQuotient (definingHopfIdeal R l)
    (AntidiagonalSpecialOrthogonal.coordinateMap R l ≫
      AntidiagonalSpecialOrthogonal.rootSubgroupCoordinateMap r)
    (definingHopfIdeal_toIdeal_le_ker_rootSubgroupCoordinateMap R r h)

/-- Restricting from `SO_l^J` to the upper triangular subgroup and then to a positive root
subgroup is restriction to that root subgroup. -/
@[reassoc (attr := simp)]
theorem coordinateMap_comp_rootSubgroupCoordinateMap (h : r.i < r.j) :
    coordinateMap R l ≫ rootSubgroupCoordinateMap R r h =
      AntidiagonalSpecialOrthogonal.rootSubgroupCoordinateMap r := by
  rw [coordinateMap_def]
  exact CommHopfAlgCat.quotientMapOfLe_comp_liftQuotient_eq _ _ _ _ _
    (by rw [AntidiagonalSpecialOrthogonal.coordinateMap_def])

/-- The coordinate morphism of a positive root subgroup of the upper triangular subgroup is
surjective, since its composite with restriction from `SO_l^J` is. -/
theorem rootSubgroupCoordinateMap_surjective (h : r.i < r.j) :
    Function.Surjective (rootSubgroupCoordinateMap R r h).hom := by
  have hs := AntidiagonalSpecialOrthogonal.rootSubgroupCoordinateMap_surjective (R := R) r
  rw [← coordinateMap_comp_rootSubgroupCoordinateMap R r h, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.coe_comp] at hs
  exact hs.of_comp

/-- **The positive root subgroup `x_ij : 𝔾ₐ → B`**, for `i < j`, where `B` is the upper
triangular subgroup of `SO_l^J`. -/
noncomputable def rootSubgroup (h : r.i < r.j) : AdditiveGroup.groupScheme R ⟶ groupScheme R l :=
  eqToHom (AdditiveGroup.groupScheme_def R) ≫
    (hopfSpec (CommRingCat.of R)).map (rootSubgroupCoordinateMap R r h).op

/-- A positive root subgroup is relative spectrum applied to its coordinate morphism. -/
theorem rootSubgroup_def (h : r.i < r.j) :
    rootSubgroup R r h =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (hopfSpec (CommRingCat.of R)).map (rootSubgroupCoordinateMap R r h).op :=
  (rfl)

/-- **A positive root subgroup of `SO_l^J` factors through the upper triangular subgroup.** -/
@[reassoc (attr := simp)]
theorem rootSubgroup_comp_inclusion (h : r.i < r.j) :
    rootSubgroup R r h ≫ inclusion R l = AntidiagonalSpecialOrthogonal.rootSubgroup r := by
  rw [rootSubgroup_def, inclusion_def, CommHopfAlgCat.quotientSpecMapOfLe_def,
    AntidiagonalSpecialOrthogonal.rootSubgroup_def, Category.assoc, ← Functor.map_comp,
    ← op_comp, ← coordinateMap_def, coordinateMap_comp_rootSubgroupCoordinateMap]
  simp only [eqToHom_refl, Category.comp_id]

/-- A positive root subgroup is a closed subgroup scheme of the upper triangular subgroup. -/
instance isClosedImmersion_rootSubgroup (h : r.i < r.j) :
    IsClosedImmersion (rootSubgroup R r h).hom.hom.left := by
  rw [rootSubgroup]
  exact (CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_iff
    (AdditiveGroup.groupScheme_def R) _).mpr (rootSubgroupCoordinateMap_surjective R r h)

/-- **A positive root subgroup of the upper triangular subgroup on points**: the factored root map
gives the same root matrix `x_ij(a)` on algebra-valued points. -/
@[simp]
theorem pointsMulEquiv_rootSubgroupCoordinateMap {A : Type w} [CommRing A] [Algebra R A]
    (h : r.i < r.j)
    (f : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R)
      (CommAlgCat.of R A)) :
    (pointsMulEquiv R l (A := A)
        (toConv (f.ofConv.comp (rootSubgroupCoordinateMap R r h).hom)) : GL (Fin l) A) =
      rootHom r A (AdditiveGroup.gaPointsMulEquiv f) := by
  have hquot := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (definingHopfIdeal R l) (rootSubgroupCoordinateMap R r h)
    (AntidiagonalSpecialOrthogonal.coordinateMap R l ≫
      AntidiagonalSpecialOrthogonal.rootSubgroupCoordinateMap r)
    (by rw [← coordinateMap_comp_coordinateMap, Category.assoc,
      coordinateMap_comp_rootSubgroupCoordinateMap]) (CommAlgCat.of R A) f
  have hSO := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (AntidiagonalSpecialOrthogonal.definingHopfIdeal R l)
    (AntidiagonalSpecialOrthogonal.rootSubgroupCoordinateMap r)
    (AntidiagonalSpecialOrthogonal.coordinateMap R l ≫
      AntidiagonalSpecialOrthogonal.rootSubgroupCoordinateMap r)
    (by rw [AntidiagonalSpecialOrthogonal.coordinateMap_def]) (CommAlgCat.of R A) f
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply (rootSubgroupCoordinateMap R r h)
    (CommAlgCat.of R A) f] at hquot
  rw [← pointsMulEquiv_coe, ← hquot, hSO, mapPointsFunctor_rootSubgroupCoordinateMap_app,
    AntidiagonalSpecialOrthogonal.pointsMulEquiv_coe, pointsMulEquiv_rootSubgroupPoints,
    coe_rootPoints]

end UpperTriangular

end TauCeti.AntidiagonalSpecialOrthogonal
