/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular.OrderedProduct

/-!
# Unitriangular joint eigenvectors of commuting triangular matrices

Let `T` be a finite partially ordered set and `X i`, for `i` in an index type `ι`, a family of
pairwise commuting square matrices indexed by `T` that are lower triangular for the partial order:
the entry `X i s t` vanishes unless `t ≤ s`, so `X i` sends the basis vector `e_t` to
`X i t t • e_t` plus a combination of the `e_s` with `t < s`. Suppose the diagonal entries
separate `t` from the larger indices by units: for every `u > t` some `X i t t - X i u u` is a unit.
Then `t` has a unique joint eigenvector `triangularEigenvector X t` of the form
`e_t + ∑ (t < s), a_s • e_s`, and its eigenvalue for `X i` is the diagonal entry `X i t t`. If this
holds for every `t`, these vectors are a basis. For uniqueness alone the coefficients may form any
ring, and it is enough that the differences `X i t t - X i u u` are left regular, that is, that they
can be cancelled on the left.

When the diagonal entries separate all pairs of distinct indices and a matrix `G` is invariant, in
the sense that `(X i)ᵀ * G = G * X i` for every `i`, these eigenvectors are orthogonal for the
bilinear form of `G`. The change of basis to them is unitriangular, so the determinant of `G` is
the product of the values of the form on the eigenvectors.

This is the linear algebra behind the seminormal bases and the Gram determinants of cellular
algebras equipped with a family of Jucys–Murphy elements: the cell representation of each
Jucys–Murphy element is triangular on the cellular basis, and the Gram matrix of the cell form is
invariant under it.

## Main definitions

* `TauCeti.triangularEigenvector X t`: a joint eigenvector `e_t + ∑ (t < s), a_s • e_s` of the
  family `X` when one exists, and `0` when there is none.
* `TauCeti.triangularEigenbasis`: the unitriangular joint eigenvectors, as a basis of `T → R`.

## Main results

* `TauCeti.triangularEigenvector_spec`, `TauCeti.triangularEigenvector_eq_zero`: the choice made
  by `TauCeti.triangularEigenvector` for an arbitrary family.
* `TauCeti.triangularEigenvector_apply_self`, `TauCeti.triangularEigenvector_apply_of_not_le`,
  `TauCeti.mulVec_triangularEigenvector`: the defining properties of the eigenvector.
* `TauCeti.eq_triangularEigenvector`: its uniqueness over any ring, for diagonal entries that differ
  by left regular elements.
* `TauCeti.triangularEigenbasis_apply`: the vectors of the eigenbasis are the eigenvectors.
* `TauCeti.triangularEigenvector_dotProduct_mulVec_eq_zero`: the eigenvectors are orthogonal for
  an invariant bilinear form.
* `TauCeti.det_eq_prod_triangularEigenvector_dotProduct_mulVec`: the determinant of an invariant
  matrix is the product of its values on the eigenvectors.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*, J. Reine Angew. Math.
  619 (2008), 141–173, Section 3.
-/

public section

open Finset

namespace TauCeti

open Matrix

variable {ι T R : Type*} [Fintype T] [PartialOrder T]

section Semiring

variable [Semiring R]

open Classical in
/-- The **unitriangular joint eigenvector** at `t` of a family `X` of square matrices: the vector
`v` with `v t = 1`, supported on the indices `s ≥ t`, and with `X i *ᵥ v = X i t t • v` for every
`i`. When the matrices commute, are lower triangular (`X i s r = 0` unless `r ≤ s`) and their
diagonal entries separate `t` from the larger indices by units, such a vector exists and is unique
(`TauCeti.eq_triangularEigenvector`). In general this chooses a vector with these properties
whenever one exists, and is `0` when none exists. -/
noncomputable def triangularEigenvector (X : ι → Matrix T T R) (t : T) : T → R :=
  if h : ∃ v : T → R, v t = 1 ∧ (∀ s, ¬ t ≤ s → v s = 0) ∧ ∀ i, X i *ᵥ v = X i t t • v then
    h.choose
  else 0

/-- When some vector `v` has `v t = 1`, is supported on the indices `s ≥ t`, and is an eigenvector
of each `X i` for the diagonal entry `X i t t`, the vector `triangularEigenvector X t` has these
properties. -/
theorem triangularEigenvector_spec {X : ι → Matrix T T R} {t : T}
    (h : ∃ v : T → R, v t = 1 ∧ (∀ s, ¬ t ≤ s → v s = 0) ∧ ∀ i, X i *ᵥ v = X i t t • v) :
    triangularEigenvector X t t = 1 ∧ (∀ s, ¬ t ≤ s → triangularEigenvector X t s = 0) ∧
      ∀ i, X i *ᵥ triangularEigenvector X t = X i t t • triangularEigenvector X t := by
  rw [triangularEigenvector, dite_eq_left h]
  exact h.choose_spec

/-- When no vector `v` has `v t = 1`, is supported on the indices `s ≥ t`, and is an eigenvector
of each `X i` for the diagonal entry `X i t t`, the vector `triangularEigenvector X t` is `0`. -/
theorem triangularEigenvector_eq_zero {X : ι → Matrix T T R} {t : T}
    (h : ¬ ∃ v : T → R, v t = 1 ∧ (∀ s, ¬ t ≤ s → v s = 0) ∧ ∀ i, X i *ᵥ v = X i t t • v) :
    triangularEigenvector X t = 0 := by
  rw [triangularEigenvector, dite_eq_right h]

end Semiring

section Ring

variable [Ring R] {X : ι → Matrix T T R}

/-- Two vectors supported on the indices `s ≥ t`, agreeing at `t`, and both joint eigenvectors of
`X` with the eigenvalues `X i t t`, are equal, provided `X` is lower triangular and its diagonal
entries separate `t` from the larger indices by left regular elements. -/
private theorem eq_of_joint_eigenvector (hX : ∀ i s r, ¬ r ≤ s → X i s r = 0) {t : T}
    (hsep : ∀ u, t < u → ∃ i, IsLeftRegular (X i t t - X i u u)) {v w : T → R}
    (hvw : v t = w t) (hv : ∀ s, ¬ t ≤ s → v s = 0) (hw : ∀ s, ¬ t ≤ s → w s = 0)
    (hve : ∀ i, X i *ᵥ v = X i t t • v) (hwe : ∀ i, X i *ᵥ w = X i t t • w) : v = w := by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ := Function.ne_iff.1 (sub_ne_zero.2 hne)
  have hz : (univ.filter fun s ↦ (v - w) s ≠ 0).Nonempty := ⟨s, by simpa using hs⟩
  obtain ⟨m, hm⟩ := (univ.filter fun s ↦ (v - w) s ≠ 0).exists_minimal hz
  have hm0 : (v - w) m ≠ 0 := by simpa using hm.1
  have htm : t < m := by
    refine lt_of_le_of_ne (by_contra fun h ↦ hm0 (by simp [hv m h, hw m h])) ?_
    rintro rfl
    exact hm0 (by simp [hvw])
  obtain ⟨i, hi⟩ := hsep m htm
  have hmin : ∀ r ∈ {s | (v - w) s ≠ 0}, r ≤ m → r = m := fun r hr hrm ↦
    le_antisymm hrm (hm.2 (by simpa using hr) hrm)
  have key := mulVec_apply_of_minimal (hX i) (U := {s | (v - w) s ≠ 0}) (v := v - w)
    (fun s hs ↦ by simpa using hs) hmin
  rw [mulVec_sub, hve i, hwe i, ← smul_sub, Pi.smul_apply, smul_eq_mul] at key
  exact hm0 (hi.mul_left_eq_zero_iff.1 (by rw [sub_mul, key, sub_self]))

/-- **Uniqueness of the unitriangular joint eigenvector**: a vector with coordinate `1` at `t`,
supported on the indices `s ≥ t`, and an eigenvector of each `X i` for the diagonal entry
`X i t t`, is `triangularEigenvector X t`, provided `X` is lower triangular and its diagonal
entries separate `t` from the larger indices by left regular elements, for instance by units.
Neither the matrices nor the coefficients need to commute. -/
theorem eq_triangularEigenvector (hX : ∀ i s r, ¬ r ≤ s → X i s r = 0) {t : T}
    (hsep : ∀ u, t < u → ∃ i, IsLeftRegular (X i t t - X i u u)) {v : T → R} (hvt : v t = 1)
    (hv : ∀ s, ¬ t ≤ s → v s = 0) (hve : ∀ i, X i *ᵥ v = X i t t • v) :
    v = triangularEigenvector X t := by
  obtain ⟨h1, h2, h3⟩ := triangularEigenvector_spec ⟨v, hvt, hv, hve⟩
  exact eq_of_joint_eigenvector hX hsep (hvt.trans h1.symm) hv h2 hve h3

end Ring

variable [CommRing R] {X : ι → Matrix T T R}

/-- The existence of the unitriangular joint eigenvector, as the image of `e_t` under the product
of the commuting factors `(X i t t - X i u u)⁻¹ • (X i - X i u u)`, one for each `u > t`. -/
private theorem exists_joint_eigenvector (hX : ∀ i s r, ¬ r ≤ s → X i s r = 0)
    (hcomm : ∀ i j, Commute (X i) (X j)) {t : T}
    (hsep : ∀ u, t < u → ∃ i, IsUnit (X i t t - X i u u)) :
    ∃ v : T → R, v t = 1 ∧ (∀ s, ¬ t ≤ s → v s = 0) ∧ ∀ i, X i *ᵥ v = X i t t • v := by
  classical
  choose σ hσ using hsep
  -- The factor attached to `u > t`; it is `1` for the other indices.
  let F : T → Matrix T T R := fun u ↦
    if h : t < u then (↑(hσ u h).unit⁻¹ : R) • (X (σ u h) - X (σ u h) u u • 1) else 1
  have hF_tri (u : T) : ∀ s r, ¬ r ≤ s → F u s r = 0 := by
    intro s r hrs
    have hne : s ≠ r := fun h ↦ hrs h.ge
    by_cases h : t < u <;> simp [F, h, hX _ s r hrs, one_apply_ne hne]
  have hX_comm_F (i : ι) (u : T) : Commute (X i) (F u) := by
    by_cases h : t < u
    · simpa [F, h] using
        ((hcomm i _).sub_right (Commute.smul_right (Commute.one_right _) _)).smul_right _
    · simp [F, h]
  have comm (S : Finset T) : (S : Set T).Pairwise (Function.onFun Commute F) := by
    intro u _ w _ _
    by_cases h : t < u
    · simp only [Function.onFun, F, h, dite_true]
      exact Commute.smul_left (Commute.sub_left (hX_comm_F _ w)
        (Commute.smul_left (Commute.one_left _) _)) _
    · simp [Function.onFun, F, h]
  set S : Finset T := univ.filter (t < ·) with hS_def
  have hS : IsUpperSet (S : Set T) := fun a b hab ha ↦ by
    simp only [hS_def, coe_filter, mem_univ, true_and] at ha ⊢
    exact ha.trans_le hab
  have hSt : ∀ u ∈ S, t < u := fun u hu ↦ by simpa [hS_def] using hu
  have hP := noncommProd_triangular hF_tri S (comm S) (t := t)
    fun u hu ↦ by simp [F, hSt u hu, IsUnit.val_inv_mul]
  refine ⟨S.noncommProd F (comm S) *ᵥ Pi.single t 1, by simp [hP.2], fun s hs ↦ ?_, fun i ↦ ?_⟩
  · simp [hP.1 s t hs]
  -- `X i *ᵥ e_t` is `X i t t • e_t` plus a vector supported above `t`, which the product kills.
  have h0 := noncommProd_mulVec_eq_zero_of_isUpperSet hF_tri S (comm S) hS
    (fun u hu ↦ by simp [F, hSt u hu]) (v := X i *ᵥ Pi.single t 1 - X i t t • Pi.single t 1)
    fun s hs ↦ by
      have hts : ¬ t < s := by simpa [hS_def] using hs
      by_cases hst : s = t
      · subst hst
        simp
      · simp [hX i s t fun h ↦ hts (lt_of_le_of_ne h (Ne.symm hst)), hst]
  rw [mulVec_sub, mulVec_smul, sub_eq_zero] at h0
  rw [mulVec_mulVec, (noncommProd_commute S F (comm S) (X i) fun u _ ↦ hX_comm_F i u).eq,
    ← mulVec_mulVec, h0]

section Eigenvector

variable (hX : ∀ i s r, ¬ r ≤ s → X i s r = 0) (hcomm : ∀ i j, Commute (X i) (X j)) {t : T}
  (hsep : ∀ u, t < u → ∃ i, IsUnit (X i t t - X i u u))
include hX hcomm hsep

/-- The unitriangular joint eigenvector at `t` has coordinate `1` at `t`. -/
theorem triangularEigenvector_apply_self : triangularEigenvector X t t = 1 :=
  (triangularEigenvector_spec (exists_joint_eigenvector hX hcomm hsep)).1

/-- The unitriangular joint eigenvector at `t` is supported on the indices `s ≥ t`. -/
theorem triangularEigenvector_apply_of_not_le {s : T} (hts : ¬ t ≤ s) :
    triangularEigenvector X t s = 0 :=
  (triangularEigenvector_spec (exists_joint_eigenvector hX hcomm hsep)).2.1 s hts

/-- The unitriangular joint eigenvector at `t` is an eigenvector of `X i` for the diagonal entry
`X i t t`. -/
theorem mulVec_triangularEigenvector (i : ι) :
    X i *ᵥ triangularEigenvector X t = X i t t • triangularEigenvector X t :=
  (triangularEigenvector_spec (exists_joint_eigenvector hX hcomm hsep)).2.2 i

end Eigenvector

section Eigenbasis

variable (hX : ∀ i s r, ¬ r ≤ s → X i s r = 0) (hcomm : ∀ i j, Commute (X i) (X j))
  (hsep : ∀ s u, s < u → ∃ i, IsUnit (X i s s - X i u u))
include hX hcomm hsep

/-- The change of basis to the unitriangular joint eigenvectors, the matrix whose column `t` is
`triangularEigenvector X t`, has determinant `1`. -/
private theorem det_of_triangularEigenvector [DecidableEq T] :
    (Matrix.of fun s t ↦ triangularEigenvector X t s).det = 1 := by
  rw [det_eq_prod_diag_of_apply_eq_zero_of_not_le fun s t hts ↦ by
    simp [triangularEigenvector_apply_of_not_le hX hcomm (hsep t) hts]]
  simp [fun t ↦ triangularEigenvector_apply_self hX hcomm (hsep t)]

/-- The **unitriangular joint eigenbasis** of a commuting family `X` of lower triangular matrices
whose diagonal entries separate comparable indices by units: the basis of `T → R` whose vector
at `t` is `triangularEigenvector X t` (`TauCeti.triangularEigenbasis_apply`). -/
noncomputable def triangularEigenbasis : Module.Basis T R (T → R) :=
  letI := Classical.decEq T
  letI : Invertible (Matrix.of fun s t ↦ triangularEigenvector X t s).det :=
    invertibleOne.copy _ (det_of_triangularEigenvector hX hcomm hsep)
  (Pi.basisFun R T).map <|
    (Matrix.of fun s t ↦ triangularEigenvector X t s).toLinearEquiv' (invertibleOfDetInvertible _)

/-- The vector at `t` of the unitriangular joint eigenbasis is `triangularEigenvector X t`. -/
@[simp]
theorem triangularEigenbasis_apply (t : T) :
    triangularEigenbasis hX hcomm hsep t = triangularEigenvector X t := by
  classical
  ext s
  simp only [triangularEigenbasis, Module.Basis.map_apply, Pi.basisFun_apply]
  rw [← LinearEquiv.coe_toLinearMap, Matrix.toLinearEquiv'_apply, Matrix.mulVecLin_apply]
  simp

end Eigenbasis

section Gram

variable (hX : ∀ i s r, ¬ r ≤ s → X i s r = 0)
  (hcomm : ∀ i j, Commute (X i) (X j)) (hsep : ∀ s u, s ≠ u → ∃ i, IsUnit (X i s s - X i u u))
  {G : Matrix T T R} (hG : ∀ i, (X i)ᵀ * G = G * X i)
include hX hcomm hsep hG

/-- The unitriangular joint eigenvectors of distinct indices are orthogonal for the bilinear form
of a matrix `G` invariant under the family, provided the diagonal entries separate all pairs of
distinct indices by units. -/
theorem triangularEigenvector_dotProduct_mulVec_eq_zero {s t : T} (hst : s ≠ t) :
    triangularEigenvector X s ⬝ᵥ (G *ᵥ triangularEigenvector X t) = 0 := by
  have hsep' : ∀ s u, s < u → ∃ i, IsUnit (X i s s - X i u u) := fun s u h ↦ hsep s u h.ne
  obtain ⟨i, hi⟩ := hsep s t hst
  -- Move `X i` across the form: `(X i f_s) ⬝ G f_t = f_s ⬝ (X i)ᵀ G f_t = f_s ⬝ G (X i f_t)`.
  have key : (X i *ᵥ triangularEigenvector X s) ⬝ᵥ (G *ᵥ triangularEigenvector X t) =
      triangularEigenvector X s ⬝ᵥ (G *ᵥ (X i *ᵥ triangularEigenvector X t)) := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, hG i, ← mulVec_mulVec]
  rw [mulVec_triangularEigenvector hX hcomm (hsep' s),
    mulVec_triangularEigenvector hX hcomm (hsep' t),
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at key
  refine hi.mul_right_injective ?_
  simp only [mul_zero, sub_mul, key, sub_self]

/-- **The determinant of an invariant matrix**: if `G` is invariant under a commuting family `X`
of lower triangular matrices whose diagonal entries separate all pairs of distinct indices by
units, then `det G` is the product of the values of the bilinear form of `G` on the unitriangular
joint eigenvectors. -/
theorem det_eq_prod_triangularEigenvector_dotProduct_mulVec [DecidableEq T] :
    G.det = ∏ t, triangularEigenvector X t ⬝ᵥ (G *ᵥ triangularEigenvector X t) := by
  have hsep' : ∀ s u, s < u → ∃ i, IsUnit (X i s s - X i u u) := fun s u h ↦ hsep s u h.ne
  -- The change of basis to the eigenvectors, with columns `f t`, is unitriangular.
  set U : Matrix T T R := Matrix.of fun s t ↦ triangularEigenvector X t s with hU_def
  have hU : U.det = 1 := det_of_triangularEigenvector hX hcomm hsep'
  have hdiag : Uᵀ * G * U =
      diagonal fun t ↦ triangularEigenvector X t ⬝ᵥ (G *ᵥ triangularEigenvector X t) := by
    ext s t
    have hentry : (Uᵀ * G * U) s t =
        triangularEigenvector X s ⬝ᵥ (G *ᵥ triangularEigenvector X t) := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, transpose_apply, hU_def, of_apply, dotProduct, mulVec]
    rw [hentry]
    by_cases hst : s = t
    · subst hst
      simp
    · rw [diagonal_apply_ne _ hst,
        triangularEigenvector_dotProduct_mulVec_eq_zero hX hcomm hsep hG hst]
  have := congrArg det hdiag
  rwa [det_mul, det_mul, det_transpose, hU, one_mul, mul_one, det_diagonal] at this

end Gram

end TauCeti
