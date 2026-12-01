/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# The centralizer of `diag(1, -1, …, -1)` in a special orthogonal group

An orthogonal matrix `B` of size `m` has determinant `det B` with `(det B)² = 1`, so the
block-diagonal matrix `diag(det B, B)` of size `m + 1`, with `det B` in the corner indexed by `0`,
is special orthogonal. This gives an injective group morphism
`O(m) →* SO(m + 1)`, `B ↦ diag(det B, B)` (`Matrix.SpecialOrthogonalGroup.detBlockSucc`), over
any commutative ring.

Its image consists of the special orthogonal matrices whose column `0` vanishes below the corner
(`Matrix.SpecialOrthogonalGroup.mem_range_detBlockSucc_iff`): such a matrix is `diag(c, B)` with
`B` orthogonal, and `c det B = 1` together with `(det B)² = 1` forces `c = det B`. When two is a
non-zero-divisor, these are exactly the matrices commuting with
`D = diag(1, -1, …, -1)` (`Matrix.commute_diagonal_cons_one_neg_one_iff`): an entry `A i j`
commutes past `D` exactly when `D i i = D j j` or `A i j = 0`. So whenever `D` is special
orthogonal, as for `m` even, its centralizer in `SO(m + 1)` is a copy of `O(m)`
(`Matrix.SpecialOrthogonalGroup.range_detBlockSucc_eq_centralizer`,
`Matrix.SpecialOrthogonalGroup.centralizerMulEquiv`).

For `m = 2` this is the centralizer of the rotation `u = diag(1, -1, -1)` by the angle `π` in
`SO(3)`: it is `O(2)`, which is disconnected over `ℝ`. So, unlike the stabilizers of elements of
the Lie algebra of a compact connected Lie group, centralizers of group elements need not be
connected; the topological statements are in `TauCeti.Topology.Algebra.OrthogonalGroup`.

## Main definitions

* `Matrix.SpecialOrthogonalGroup.detBlockSucc`: the embedding `B ↦ diag(det B, B)` of `O(m)` in
  `SO(m + 1)`.
* `Matrix.SpecialOrthogonalGroup.centralizerMulEquiv`: the centralizer of `diag(1, -1, …, -1)` in
  `SO(m + 1)` is isomorphic to `O(m)`.

## Main results

* `Matrix.SpecialOrthogonalGroup.mem_range_detBlockSucc_iff`: the image of `detBlockSucc` is the
  set of special orthogonal matrices whose column `0` vanishes below the corner.
* `Matrix.commute_diagonal_cons_one_neg_one_iff`: the matrices commuting with
  `diag(1, -1, …, -1)` are those whose row and column `0` vanish off the corner.
* `Matrix.SpecialOrthogonalGroup.range_detBlockSucc_eq_centralizer`: the image of `detBlockSucc`
  is the centralizer of `diag(1, -1, …, -1)`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 2 (centralizers of tori and of elements).
-/

public section

open Fin

namespace Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

/-- **The matrices commuting with `diag(1, -1, …, -1)`.** When two is a non-zero-divisor, a square
matrix `A` of size `m + 1` commutes with the diagonal matrix `D` with entries `1, -1, …, -1`
exactly when the entries of its column `0` and of its row `0` vanish off the corner:
`(A D) i j = A i j D j j` and `(D A) i j = D i i A i j`, and `D i i - D j j` is `±2` when exactly
one of `i` and `j` is `0`, and `0` otherwise. -/
theorem commute_diagonal_cons_one_neg_one_iff (h2 : IsRegular (2 : R))
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} :
    Commute A (diagonal (Fin.cons 1 fun _ ↦ -1)) ↔
      (∀ i : Fin m, A i.succ 0 = 0) ∧ ∀ j : Fin m, A 0 j.succ = 0 := by
  -- `x = -x` forces `x = 0`, since `2 x = 2 · 0`.
  have hneg (x : R) : x = -x ↔ x = 0 := by
    refine ⟨fun h ↦ h2.left (show 2 * x = 2 * 0 by
      rw [mul_zero, two_mul]
      nth_rewrite 2 [h]
      exact add_neg_cancel x), fun h ↦ by simp [h]⟩
  have hneg' (x : R) : -x = x ↔ x = 0 := eq_comm.trans (hneg x)
  simp only [Commute, SemiconjBy, ← Matrix.ext_iff, mul_diagonal, diagonal_mul,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mul_one, one_mul, mul_neg, neg_mul,
    true_and, hneg, hneg', implies_true, and_true]
  exact and_comm

namespace SpecialOrthogonalGroup

attribute [local instance] starRingOfComm

variable (R m) in
/-- The **embedding** `B ↦ diag(det B, B)` of the orthogonal group `O(m)` in the special orthogonal
group `SO(m + 1)`: the determinant of `B` occupies the corner indexed by `0`, and `B` the indices
`Fin.succ`. It is `Matrix.UnitaryGroup.prodBlockSucc` applied to `(det B, B)`, for the trivial
star. -/
def detBlockSucc : orthogonalGroup (Fin m) R →* specialOrthogonalGroup (Fin (m + 1)) R :=
  (((unitaryGroup (Fin (m + 1)) R).subtype.comp ((UnitaryGroup.prodBlockSucc R m).comp
    (UnitaryGroup.detUnitary.prod (MonoidHom.id _)))).codRestrict _ fun B ↦
      mem_specialOrthogonalGroup_iff.2
        ⟨(UnitaryGroup.prodBlockSucc R m (UnitaryGroup.detUnitary B, B)).property, by
          rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.prod_apply,
            MonoidHom.id_apply, Submonoid.coe_subtype, UnitaryGroup.coe_prodBlockSucc,
            det_reindex_self, det_fromBlocks_zero₂₁, det_diagonal, Fin.prod_univ_one,
            UnitaryGroup.coe_detUnitary]
          exact Unitary.star_mul_self_of_mem (det_of_mem_unitary B.property)⟩)

/-- The matrix `diag(det B, B)` is `Matrix.UnitaryGroup.prodBlockSucc` applied to `(det B, B)`. -/
theorem coe_detBlockSucc_eq_prodBlockSucc (B : orthogonalGroup (Fin m) R) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      UnitaryGroup.prodBlockSucc R m (UnitaryGroup.detUnitary B, B) :=
  (rfl)

theorem coe_detBlockSucc (B : orthogonalGroup (Fin m) R) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      reindex (finSumFinEquiv.trans (finCongr (add_comm 1 m)))
        (finSumFinEquiv.trans (finCongr (add_comm 1 m)))
        (fromBlocks (diagonal fun _ ↦ (B : Matrix (Fin m) (Fin m) R).det) 0 0
          (B : Matrix (Fin m) (Fin m) R)) := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.coe_prodBlockSucc,
    UnitaryGroup.coe_detUnitary]

@[simp]
theorem detBlockSucc_apply_zero_zero (B : orthogonalGroup (Fin m) R) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 0 =
      (B : Matrix (Fin m) (Fin m) R).det := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.prodBlockSucc_apply_zero_zero]
  exact UnitaryGroup.coe_detUnitary B

@[simp]
theorem detBlockSucc_apply_zero_succ (B : orthogonalGroup (Fin m) R) (j : Fin m) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 j.succ = 0 := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.prodBlockSucc_apply_zero_succ]

@[simp]
theorem detBlockSucc_apply_succ_zero (B : orthogonalGroup (Fin m) R) (i : Fin m) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ 0 = 0 := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.prodBlockSucc_apply_succ_zero]

@[simp]
theorem detBlockSucc_apply_succ_succ (B : orthogonalGroup (Fin m) R) (i j : Fin m) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ j.succ =
      (B : Matrix (Fin m) (Fin m) R) i j := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.prodBlockSucc_apply_succ_succ]

/-- The lower-right block of `diag(det B, B)` is `B`. -/
theorem submatrix_succ_succ_detBlockSucc (B : orthogonalGroup (Fin m) R) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R).submatrix Fin.succ Fin.succ =
      B := by
  ext i j
  simp

variable (R m) in
/-- The embedding `B ↦ diag(det B, B)` of `O(m)` in `SO(m + 1)` is injective. -/
theorem detBlockSucc_injective : Function.Injective (detBlockSucc R m) := fun A B h ↦ by
  have := congrArg (fun g : specialOrthogonalGroup (Fin (m + 1)) R ↦
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) R).submatrix Fin.succ Fin.succ) h
  simp only [submatrix_succ_succ_detBlockSucc] at this
  exact Subtype.ext this

/-- **The image of `B ↦ diag(det B, B)`.** A special orthogonal matrix of size `m + 1` is
`diag(det B, B)` for an orthogonal `B` exactly when the entries of its column `0` vanish below the
corner. Such a matrix is a block-diagonal unitary matrix `diag(c, B)` for the trivial star
(`Matrix.UnitaryGroup.mem_range_prodBlockSucc_iff`), and `c det B = 1` with `(det B)² = 1` gives
`c = det B`. -/
theorem mem_range_detBlockSucc_iff {g : specialOrthogonalGroup (Fin (m + 1)) R} :
    g ∈ (detBlockSucc R m).range ↔
      ∀ i : Fin m, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ 0 = 0 := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨B, rfl⟩ i
    exact detBlockSucc_apply_succ_zero B i
  obtain ⟨⟨c, B⟩, hcB⟩ := (UnitaryGroup.mem_range_prodBlockSucc_iff
    (A := specialOrthogonalGroup.toOrthogonalGroup g)).2 (by simpa using hg)
  have hcoe : (UnitaryGroup.prodBlockSucc R m (c, B) : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = g :=
    by simpa using congrArg Subtype.val hcB
  -- The determinant of `g = diag(c, B)` is `c det B = 1`.
  have hdet : (c : R) * (B : Matrix (Fin m) (Fin m) R).det = 1 := by
    have h := (mem_specialOrthogonalGroup_iff.1 g.property).2
    rw [← hcoe, UnitaryGroup.coe_prodBlockSucc, det_reindex_self, det_fromBlocks_zero₂₁,
      det_diagonal, Fin.prod_univ_one] at h
    exact h
  -- For the trivial star, `star (det B) * det B = 1` reads `(det B)² = 1`.
  have hB : (B : Matrix (Fin m) (Fin m) R).det * (B : Matrix (Fin m) (Fin m) R).det = 1 :=
    Unitary.star_mul_self_of_mem (det_of_mem_unitary B.property)
  have hc : c = UnitaryGroup.detUnitary B := Subtype.ext <| by
    rw [UnitaryGroup.coe_detUnitary]
    calc (c : R) = c * ((B : Matrix (Fin m) (Fin m) R).det *
          (B : Matrix (Fin m) (Fin m) R).det) := by
          rw [hB, mul_one]
      _ = (B : Matrix (Fin m) (Fin m) R).det := by rw [← mul_assoc, hdet, one_mul]
  exact ⟨B, Subtype.ext (by rw [coe_detBlockSucc_eq_prodBlockSucc, ← hc, hcoe])⟩

/-- **The centralizer of `diag(1, -1, …, -1)` in `SO(m + 1)` is `O(m)`.** When two is a
non-zero-divisor and `u` is the special orthogonal matrix `diag(1, -1, …, -1)`, as for `m` even,
the special orthogonal matrices commuting with `u` are exactly the matrices `diag(det B, B)` with
`B` orthogonal. -/
theorem range_detBlockSucc_eq_centralizer (h2 : IsRegular (2 : R))
    {u : specialOrthogonalGroup (Fin (m + 1)) R}
    (hu : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = diagonal (Fin.cons 1 fun _ ↦ -1)) :
    (detBlockSucc R m).range = Subgroup.centralizer {u} := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, mem_range_detBlockSucc_iff]
  rw [← Submonoid.commute_coe_coe, hu, commute_diagonal_cons_one_neg_one_iff h2]
  refine ⟨fun hg ↦ ⟨hg, ?_⟩, And.left⟩
  obtain ⟨B, rfl⟩ := mem_range_detBlockSucc_iff.2 hg
  exact detBlockSucc_apply_zero_succ B

/-- **The centralizer of `diag(1, -1, …, -1)` in `SO(m + 1)` is isomorphic to `O(m)`**, through
`B ↦ diag(det B, B)`, when two is a non-zero-divisor and `u = diag(1, -1, …, -1)` is special
orthogonal. For `m = 2` this identifies the centralizer of `diag(1, -1, -1)` in `SO(3)` with
`O(2)`. -/
noncomputable def centralizerMulEquiv (h2 : IsRegular (2 : R))
    {u : specialOrthogonalGroup (Fin (m + 1)) R}
    (hu : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = diagonal (Fin.cons 1 fun _ ↦ -1)) :
    Subgroup.centralizer {u} ≃* orthogonalGroup (Fin m) R :=
  (MulEquiv.subgroupCongr (range_detBlockSucc_eq_centralizer h2 hu).symm).trans
    (MonoidHom.ofInjective (detBlockSucc_injective R m)).symm

/-- The inverse of `centralizerMulEquiv` is `B ↦ diag(det B, B)`. -/
@[simp]
theorem coe_centralizerMulEquiv_symm_apply (h2 : IsRegular (2 : R))
    {u : specialOrthogonalGroup (Fin (m + 1)) R}
    (hu : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = diagonal (Fin.cons 1 fun _ ↦ -1))
    (B : orthogonalGroup (Fin m) R) :
    ((centralizerMulEquiv h2 hu).symm B : specialOrthogonalGroup (Fin (m + 1)) R) =
      detBlockSucc R m B :=
  (rfl)

/-- `centralizerMulEquiv` sends a matrix of the centralizer to its lower-right block. -/
@[simp]
theorem coe_centralizerMulEquiv_apply (h2 : IsRegular (2 : R))
    {u : specialOrthogonalGroup (Fin (m + 1)) R}
    (hu : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = diagonal (Fin.cons 1 fun _ ↦ -1))
    (g : Subgroup.centralizer {u}) :
    (centralizerMulEquiv h2 hu g : Matrix (Fin m) (Fin m) R) =
      ((g : specialOrthogonalGroup (Fin (m + 1)) R) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) R).submatrix Fin.succ Fin.succ := by
  conv_rhs => rw [← (centralizerMulEquiv h2 hu).symm_apply_apply g]
  rw [coe_centralizerMulEquiv_symm_apply, submatrix_succ_succ_detBlockSucc]

end SpecialOrthogonalGroup

end Matrix
