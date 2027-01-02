/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.ShortRootSubgroup
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.TorusAction
public import TauCeti.LinearAlgebra.QuadraticForm.Split

/-!
# Integral root matrices of the split quadratic form

Let `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` be the standard split form on `Rˡ`
(`TauCeti.QuadraticForm.splitForm`), over any commutative ring `R`, with no assumption on `2`. Write
`i' = l - 1 - i`. This file defines the root matrices of its special orthogonal group, acting on
column vectors:

* for a long root index `(i, j)` (`TauCeti.AntidiagonalSpecialOrthogonal.RootSubgroupIndex`), the
  matrix `1 + a (E_ij - E_{j' i'})`;
* for a short root index `(i, m)` (`TauCeti.AntidiagonalSpecialOrthogonal.ShortRootIndex`), which
  exists only for odd `l` and has `m` the middle index, the matrix
  `1 + 2a E_im - a E_{m i'} - a² E_{i i'}`.

They have determinant one, preserve `q_l`, are additive in `a`, are scaled by the torus through the
roots, and satisfy the commutator relations with integral coefficients. The short root matrices
differ from those of `SO_l^J` (`TauCeti.AntidiagonalSpecialOrthogonal.shortRootMatrix`), which need
`1/2`: the form `q_l` has middle term `x_m²`, and the polar form of `q_l` has entry `2` there.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.SplitFormRootIndex`: a long or a short root index.
* `TauCeti.AntidiagonalSpecialOrthogonal.splitFormRootMatrix`: the root matrix `x_α(a)`.
* `TauCeti.AntidiagonalSpecialOrthogonal.isUpperTriangular_splitFormRootMatrix`: `x_α(a)` is upper
  triangular when the row index of `α` is smaller than its column index.
* `TauCeti.AntidiagonalSpecialOrthogonal.splitForm_splitFormRootMatrix_mulVec` and
  `TauCeti.AntidiagonalSpecialOrthogonal.det_splitFormRootMatrix`: `x_α(a)` lies in
  `ker(det) ⊆ O(q_l)`, which is `SO(q_l)` for odd `l`. For even `l ≥ 2`, where `SO(q_l)` is the
  kernel of the Dickson invariant, membership is
  `splitEvenDickson_splitPointsMulEquiv_eq_zero_of_eq_splitFormRootHom` in
  `SplitForm/Root/Subgroup/Even.lean`.
* `TauCeti.AntidiagonalSpecialOrthogonal.diagonal_mul_splitFormRootMatrix_mul_diagonal_inv`: the
  action of the torus.
* `TauCeti.AntidiagonalSpecialOrthogonal.rootMatrix_mul_splitFormShortRootMatrix_of_j_eq_i` and
  `TauCeti.AntidiagonalSpecialOrthogonal.splitFormShortRootMatrix_mul_splitFormShortRootMatrix`:
  the commutator relations involving a short root. For two long roots they are
  `TauCeti.AntidiagonalSpecialOrthogonal.rootMatrix_mul_rootMatrix_of_j_eq_i` and its companions.
* `splitFormShortRootMatrix_mul_splitFormShortRootMatrix_opposite`, in the same namespace: the
  relation between opposite short root matrices.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the root subgroups of the
  orthogonal groups in the antidiagonal model.
-/

public section

open Matrix
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti

namespace AntidiagonalSpecialOrthogonal

universe v w

variable {A : Type w} [CommRing A] {l : ℕ}

/-! ### Long root matrices -/

section Long

variable (r : RootSubgroupIndex l)

/-- **The long root matrices preserve `q_l`.** -/
@[simp]
theorem splitForm_rootMatrix_mulVec (a : A) (x : Fin l → A) :
    splitForm A l (rootMatrix r a *ᵥ x) = splitForm A l x := by
  rw [rootMatrix_mulVec, QuadraticMap.map_add (splitForm A l),
    QuadraticMap.map_add (splitForm A l),
    QuadraticForm.polar_splitForm_single, QuadraticForm.polar_splitForm_single,
    QuadraticForm.splitForm_single, QuadraticForm.splitForm_single]
  simp only [r.i_ne_rev, r.j_ne_rev.symm, Fin.rev_rev, ite_false, Pi.add_apply,
    Pi.single_eq_of_ne r.ne.symm]
  ring

end Long

/-! ### Short root matrices -/

section Short

variable (s : ShortRootIndex l)

/-- **The integral short root matrix** `1 + 2a E_im - a E_{m i'} - a² E_{i i'}` of `q_l`, for odd
`l` and `m` the middle index. -/
def splitFormShortRootMatrix (a : A) : Matrix (Fin l) (Fin l) A :=
  1 + single s.i s.m (2 * a) - single s.m s.i.rev a - single s.i s.i.rev (a * a)

/-- The integral short root matrix is `1 + 2a E_im - a E_{m i'} - a² E_{i i'}`. -/
theorem splitFormShortRootMatrix_def (a : A) :
    splitFormShortRootMatrix s a =
      1 + single s.i s.m (2 * a) - single s.m s.i.rev a - single s.i s.i.rev (a * a) :=
  (rfl)

/-- The short root matrix acts by `x ↦ x + (2a x_m - a² x_{i'}) e_i - a x_{i'} e_m`. -/
theorem splitFormShortRootMatrix_mulVec (a : A) (x : Fin l → A) :
    splitFormShortRootMatrix s a *ᵥ x =
      x + Pi.single s.i (2 * a * x s.m - a * a * x s.i.rev) +
        Pi.single s.m (-(a * x s.i.rev)) := by
  ext p
  simp only [splitFormShortRootMatrix_def, add_mulVec, sub_mulVec, one_mulVec, single_mulVec_eq,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The short root matrices preserve `q_l`.** -/
@[simp]
theorem splitForm_splitFormShortRootMatrix_mulVec (a : A) (x : Fin l → A) :
    splitForm A l (splitFormShortRootMatrix s a *ᵥ x) = splitForm A l x := by
  rw [splitFormShortRootMatrix_mulVec, QuadraticMap.map_add (splitForm A l),
    QuadraticMap.map_add (splitForm A l),
    QuadraticForm.polar_splitForm_single, QuadraticForm.polar_splitForm_single,
    QuadraticForm.splitForm_single, QuadraticForm.splitForm_single]
  simp only [s.i_ne_rev, s.rev_m, ite_true, ite_false, Pi.add_apply, Pi.single_eq_of_ne s.ne.symm]
  ring

/-- `x_i(0) = 1`. -/
@[simp]
theorem splitFormShortRootMatrix_zero : splitFormShortRootMatrix s (0 : A) = 1 := by
  simp [splitFormShortRootMatrix_def]

/-- `x_i(a + b) = x_i(a) x_i(b)`. -/
theorem splitFormShortRootMatrix_add (a b : A) :
    splitFormShortRootMatrix s (a + b) =
      splitFormShortRootMatrix s a * splitFormShortRootMatrix s b := by
  refine mulVec_injective (funext fun x ↦ ?_)
  have h1 := s.ne.symm
  have h2 := s.i_ne_rev.symm
  have h3 := s.rev_ne_m
  rw [← mulVec_mulVec]
  ext p
  simp only [splitFormShortRootMatrix_mulVec, Pi.add_apply, Pi.single_apply, h1, h2, h3,
    ite_true, ite_false]
  split_ifs <;> ring

/-- The short root matrix is a product of three transvections. -/
private theorem splitFormShortRootMatrix_eq_transvection_mul (a : A) :
    splitFormShortRootMatrix s a =
      transvection s.i s.m (2 * a) * transvection s.m s.i.rev (-a) *
        transvection s.i s.i.rev (a * a) := by
  rw [splitFormShortRootMatrix_def]
  simp only [transvection, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ s.ne.symm,
    single_mul_single_of_ne _ _ _ _ s.i_ne_rev.symm, add_zero]
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, single_apply]
  split_ifs <;> ring

/-- **The short root matrices have determinant one.** -/
@[simp]
theorem det_splitFormShortRootMatrix (a : A) : (splitFormShortRootMatrix s a).det = 1 := by
  rw [splitFormShortRootMatrix_eq_transvection_mul, det_mul, det_mul,
    det_transvection_of_ne _ _ s.ne, det_transvection_of_ne _ _ s.rev_ne_m.symm,
    det_transvection_of_ne _ _ s.i_ne_rev, mul_one, mul_one]

/-- The entry of `x_i(a)` at `(m, i')` is `-a`. -/
@[simp]
theorem splitFormShortRootMatrix_apply_m_rev (a : A) :
    splitFormShortRootMatrix s a s.m s.i.rev = -a := by
  simp [splitFormShortRootMatrix_def, Matrix.one_apply_ne s.rev_ne_m.symm, s.ne]

/-- Mapping a short root matrix entrywise along a ring homomorphism maps its parameter. -/
theorem map_splitFormShortRootMatrix {B : Type v} [CommRing B] (f : A →+* B) (a : A) :
    (splitFormShortRootMatrix s a).map f = splitFormShortRootMatrix s (f a) := by
  ext p q
  simp [splitFormShortRootMatrix_def, Matrix.one_apply, Matrix.single_apply, apply_ite f,
    map_ofNat f 2]

/-- **The torus scales the short root matrices**: if `d_{k'} = d_k⁻¹` for every `k`, then
`d x_i(a) d⁻¹ = x_i(d_i d_m⁻¹ a)`. The hypothesis gives `d_m² = 1`; on the diagonal torus
`d_m = 1`. -/
theorem diagonal_mul_splitFormShortRootMatrix_mul_diagonal_inv (d : Fin l → Aˣ)
    (hd : ∀ k, d k.rev = (d k)⁻¹) (a : A) :
    diagonal (fun k ↦ (d k : A)) * splitFormShortRootMatrix s a *
        diagonal (fun k ↦ (((d k)⁻¹ : Aˣ) : A)) =
      splitFormShortRootMatrix s ((d s.i : A) * (((d s.m)⁻¹ : Aˣ) : A) * a) := by
  refine mulVec_injective (funext fun x ↦ ?_)
  have hi : (((d s.i.rev)⁻¹ : Aˣ) : A) = d s.i := by rw [hd, inv_inv]
  have hm : (d s.m : A) = (((d s.m)⁻¹ : Aˣ) : A) := by rw [← hd, s.rev_m]
  have hm' : (d s.m : A) * (((d s.m)⁻¹ : Aˣ) : A) = 1 := Units.mul_inv _
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [splitFormShortRootMatrix_mulVec, mulVec_diagonal, Pi.add_apply, Pi.single_apply, hi,
    mul_add, Units.mul_inv_cancel_left]
  by_cases h1 : p = s.i
  · subst h1
    simp only [ite_true, ite_eq_right s.ne]
    linear_combination (d s.i * d s.i * a * a * x s.i.rev : A) *
      (hm' - (((d s.m)⁻¹ : Aˣ) : A) * hm)
  by_cases h2 : p = s.m
  · subst h2
    simp only [ite_true, ite_eq_right h1]
    linear_combination -(d s.i * a * x s.i.rev : A) * hm
  simp only [ite_eq_right h1, ite_eq_right h2, mul_zero]

end Short

/-! ### Commutator relations involving a short root -/

section Commutator

/-- **The commutator of a long and a short root matrix whose roots add to a short root**:
`x_ij(a) x_j(b) = x_j(b) x_i(ab) x_{i j'}(-ab²) x_ij(a)`. -/
theorem rootMatrix_mul_splitFormShortRootMatrix_of_j_eq_i (r t : RootSubgroupIndex l)
    (s u : ShortRootIndex l) (hs : r.j = s.i) (hu : u.i = r.i) (hti : t.i = r.i)
    (htj : t.j = r.j.rev) (a b : A) :
    rootMatrix r a * splitFormShortRootMatrix s b =
      splitFormShortRootMatrix s b * (splitFormShortRootMatrix u (a * b) *
        (rootMatrix t (-(a * (b * b))) * rootMatrix r a)) := by
  have h1 := r.ne
  have h2 := r.j_ne_rev_i
  obtain ⟨h3, h4⟩ := s.ne_m_and_rev_ne_m_of_ne_rev r.i_ne_rev
  obtain ⟨h5, h6⟩ := s.ne_m_and_rev_ne_m_of_ne_rev r.j_ne_rev
  refine mulVec_injective (funext fun x ↦ ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [rootMatrix_mulVec, splitFormShortRootMatrix_mulVec, ← hs, hu, hti, htj, s.m_eq u,
    Pi.add_apply, Pi.single_apply, Fin.rev_inj, Fin.rev_rev, h1, h2.symm,
    (Fin.rev_ne_iff.mp h2.symm).symm, r.i_ne_rev.symm, r.j_ne_rev.symm, h3.symm, h4, h5, h5.symm,
    h6, h6.symm, ite_true, ite_false]
  split_ifs <;> ring

/-- **A long and a short root matrix commute** when the short root index matches neither
the column index of the long root nor the mirror image of its row index. -/
theorem commute_rootMatrix_splitFormShortRootMatrix (r : RootSubgroupIndex l)
    (s : ShortRootIndex l) (h1 : s.i ≠ r.j) (h2 : s.i ≠ r.i.rev) (a b : A) :
    Commute (rootMatrix r a) (splitFormShortRootMatrix s b) := by
  obtain ⟨h3, h4⟩ := s.ne_m_and_rev_ne_m_of_ne_rev r.i_ne_rev
  obtain ⟨h5, h6⟩ := s.ne_m_and_rev_ne_m_of_ne_rev r.j_ne_rev
  refine mulVec_injective (funext fun x ↦ ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [rootMatrix_mulVec, splitFormShortRootMatrix_mulVec, Pi.add_apply, Pi.single_apply,
    Fin.rev_inj, h1, h1.symm, h2.symm, (Fin.rev_ne_iff.mp h2.symm).symm, h3.symm, h4, h5, h6.symm,
    ite_false]
  split_ifs <;> ring

/-- **The commutator of two short root matrices**: `x_i(a) x_k(b) = x_{i k'}(-2ab) x_k(b) x_i(a)`
for `k ≠ i, i'`. -/
theorem splitFormShortRootMatrix_mul_splitFormShortRootMatrix (s u : ShortRootIndex l)
    (t : RootSubgroupIndex l) (hi : t.i = s.i) (hj : t.j = u.i.rev) (a b : A) :
    splitFormShortRootMatrix s a * splitFormShortRootMatrix u b =
      rootMatrix t (-(2 * a * b)) *
        (splitFormShortRootMatrix u b * splitFormShortRootMatrix s a) := by
  have h1 : s.i ≠ u.i.rev := hi ▸ hj ▸ t.ne
  obtain ⟨h3, h4⟩ := s.ne_m_and_rev_ne_m_of_ne_rev s.i_ne_rev
  obtain ⟨h5, h6⟩ := s.ne_m_and_rev_ne_m_of_ne_rev u.i_ne_rev
  refine mulVec_injective (funext fun x ↦ ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [rootMatrix_mulVec, splitFormShortRootMatrix_mulVec, hi, hj, s.m_eq u, Pi.add_apply,
    Pi.single_apply, Fin.rev_rev, h1.symm, (Fin.rev_ne_iff.mp h1.symm).symm, s.i_ne_rev.symm,
    u.i_ne_rev.symm, h3.symm, h4, h5.symm, h6, ite_true, ite_false]
  split_ifs <;> ring

end Commutator

/-! ### The relation between opposite short root matrices -/

/-- **The relation between opposite short root matrices**: if `c = 1 + ab` is invertible with
inverse `c'`, then `x_i(a) x_{i'}(-b) = x_{i'}(-c' b) h x_i(c' a)`, where `h` is the diagonal
matrix with `c²` at `i`, `c'²` at `i'`, and `1` elsewhere. -/
theorem splitFormShortRootMatrix_mul_splitFormShortRootMatrix_opposite (s : ShortRootIndex l)
    {a b c c' : A} (hc : c = 1 + a * b) (hcc : c * c' = 1) {d : Fin l → A} (hi : d s.i = c ^ 2)
    (hi' : d s.i.rev = c' ^ 2) (hd : ∀ k, k ≠ s.i → k ≠ s.i.rev → d k = 1) :
    splitFormShortRootMatrix s a * splitFormShortRootMatrix s.opposite (-b) =
      splitFormShortRootMatrix s.opposite (-(c' * b)) * diagonal d *
        splitFormShortRootMatrix s (c' * a) := by
  have h1 := s.ne
  have h2 := s.i_ne_rev
  have h3 := s.rev_ne_m
  have hm : d s.m = 1 := hd _ h1.symm h3.symm
  refine mulVec_injective (funext fun x ↦ ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [splitFormShortRootMatrix_mulVec, mulVec_diagonal, ShortRootIndex.i_opposite,
    ShortRootIndex.m_opposite, Fin.rev_rev, Pi.add_apply, Pi.single_apply, h1, h1.symm, h3,
    h3.symm, hi, hm, ite_true, ite_false, add_zero]
  by_cases e1 : p = s.i
  · subst e1; simp only [h1, h2, hi, ite_true, ite_false]; grind
  by_cases e2 : p = s.i.rev
  · subst e2; simp only [h3, h2.symm, hi', ite_true, ite_false]; grind
  by_cases e3 : p = s.m
  · subst e3; simp only [h1.symm, h3.symm, hm, ite_true, ite_false]; grind
  simp only [e1, e2, e3, hd p e1 e2, ite_false]
  ring

/-! ### Root matrices of all roots -/

/-- **An index for a root of `SO(q_l)`**: a long root index, or, for odd `l`, a short root
index. -/
inductive SplitFormRootIndex (l : ℕ) where
  /-- A long root index `(i, j)`. -/
  | long (r : RootSubgroupIndex l)
  /-- A short root index `(i, m)`. -/
  | short (s : ShortRootIndex l)

namespace SplitFormRootIndex

/-- The row index of a root: `i` for `(i, j)` and `(i, m)`. -/
def i : SplitFormRootIndex l → Fin l
  | long r => r.i
  | short s => s.i

/-- The column index of a root: `j` for `(i, j)`, and the middle index for `(i, m)`. -/
def j : SplitFormRootIndex l → Fin l
  | long r => r.j
  | short s => s.m

@[simp] theorem i_long (r : RootSubgroupIndex l) : (long r).i = r.i := (rfl)
@[simp] theorem i_short (s : ShortRootIndex l) : (short s).i = s.i := (rfl)
@[simp] theorem j_long (r : RootSubgroupIndex l) : (long r).j = r.j := (rfl)
@[simp] theorem j_short (s : ShortRootIndex l) : (short s).j = s.m := (rfl)

end SplitFormRootIndex

/-- **The root matrix** `x_α(a)` of `SO(q_l)`: `1 + a (E_ij - E_{j' i'})` for a long root, and
`1 + 2a E_im - a E_{m i'} - a² E_{i i'}` for a short root. -/
def splitFormRootMatrix (α : SplitFormRootIndex l) (a : A) : Matrix (Fin l) (Fin l) A :=
  match α with
  | .long r => rootMatrix r a
  | .short s => splitFormShortRootMatrix s a

/-- The root matrix of a long root. -/
@[simp]
theorem splitFormRootMatrix_long (r : RootSubgroupIndex l) (a : A) :
    splitFormRootMatrix (.long r) a = rootMatrix r a :=
  (rfl)

/-- The root matrix of a short root. -/
@[simp]
theorem splitFormRootMatrix_short (s : ShortRootIndex l) (a : A) :
    splitFormRootMatrix (.short s) a = splitFormShortRootMatrix s a :=
  (rfl)

variable (α : SplitFormRootIndex l)

/-- **The root matrix of a positive root is upper triangular**: `x_α(a)` is upper triangular when
the row index of `α` is smaller than its column index. -/
theorem isUpperTriangular_splitFormRootMatrix (h : α.i < α.j) (a : A) :
    (splitFormRootMatrix α a).IsUpperTriangular := by
  cases α with
  | long r =>
    rw [splitFormRootMatrix_long]
    exact isUpperTriangular_rootMatrix r
      (by rwa [SplitFormRootIndex.i_long, SplitFormRootIndex.j_long] at h) a
  | short s =>
    rw [splitFormRootMatrix_short, splitFormShortRootMatrix_def]
    rw [SplitFormRootIndex.i_short, SplitFormRootIndex.j_short] at h
    have hm : s.m < s.i.rev := by
      rw [← s.rev_m]
      exact Fin.rev_lt_rev.mpr h
    exact ((blockTriangular_one.add (blockTriangular_single h.le _)).sub
      (blockTriangular_single hm.le _)).sub (blockTriangular_single (h.trans hm).le _)

/-- `x_α(0) = 1`. -/
@[simp]
theorem splitFormRootMatrix_zero : splitFormRootMatrix α (0 : A) = 1 := by
  cases α <;> simp

/-- `x_α(a + b) = x_α(a) x_α(b)`. -/
theorem splitFormRootMatrix_add (a b : A) :
    splitFormRootMatrix α (a + b) = splitFormRootMatrix α a * splitFormRootMatrix α b := by
  cases α
  · exact rootMatrix_add _ a b
  · exact splitFormShortRootMatrix_add _ a b

/-- **The root matrices preserve `q_l`.** -/
@[simp]
theorem splitForm_splitFormRootMatrix_mulVec (a : A) (x : Fin l → A) :
    splitForm A l (splitFormRootMatrix α a *ᵥ x) = splitForm A l x := by
  cases α
  · exact splitForm_rootMatrix_mulVec _ a x
  · exact splitForm_splitFormShortRootMatrix_mulVec _ a x

/-- **The root matrices have determinant one.** -/
@[simp]
theorem det_splitFormRootMatrix (a : A) : (splitFormRootMatrix α a).det = 1 := by
  cases α <;> simp

/-- The entry of `x_α(a)` at `(j', i')` is `-a`, for long and short roots. -/
@[simp]
theorem splitFormRootMatrix_apply_rev_rev (a : A) :
    splitFormRootMatrix α a α.j.rev α.i.rev = -a := by
  cases α with
  | long r => simp
  | short s => simp [s.rev_m]

/-- Mapping a root matrix entrywise along a ring homomorphism maps its parameter. -/
theorem map_splitFormRootMatrix {B : Type v} [CommRing B] (f : A →+* B) (a : A) :
    (splitFormRootMatrix α a).map f = splitFormRootMatrix α (f a) := by
  cases α
  · exact map_rootMatrix _ f a
  · exact map_splitFormShortRootMatrix _ f a

/-- **The torus acts on the root matrices through the roots**: if `d_{k'} = d_k⁻¹` for every `k`,
then `d x_α(a) d⁻¹ = x_α(d_i d_j⁻¹ a)`. -/
theorem diagonal_mul_splitFormRootMatrix_mul_diagonal_inv (d : Fin l → Aˣ)
    (hd : ∀ k, d k.rev = (d k)⁻¹) (a : A) :
    diagonal (fun k ↦ (d k : A)) * splitFormRootMatrix α a *
        diagonal (fun k ↦ (((d k)⁻¹ : Aˣ) : A)) =
      splitFormRootMatrix α ((d α.i : A) * (((d α.j)⁻¹ : Aˣ) : A) * a) := by
  cases α with
  | long r => exact diagonal_mul_rootMatrix_mul_diagonal_inv r d hd a
  | short s => exact diagonal_mul_splitFormShortRootMatrix_mul_diagonal_inv s d hd a

end AntidiagonalSpecialOrthogonal

end TauCeti
