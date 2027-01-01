/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints

import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.ProP
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Congruence subgroups of the general linear group

Under the identification `TauCeti.GeneralLinear.pointsMulEquiv` of the points of `GL_n` with
invertible matrices, the congruence subgroup of level `I` is the classical principal congruence
subgroup `{g ∈ GL_n(A) : g ≡ 1 mod I}`, the kernel of reduction of matrix entries modulo `I`.

## Main declarations

* `TauCeti.GeneralLinear.map_congruenceSubgroup`: the image of the congruence subgroup of level
  `I` is the kernel of `Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)`.
* `TauCeti.GeneralLinear.mem_congruenceSubgroup_iff`: a point lies in the congruence subgroup of
  level `I` exactly when its matrix is congruent to the identity matrix entrywise modulo `I`.
* `Matrix.GeneralLinearGroup.pow_pow_mem_ker_map_quotientMk_pow_succ`: for `p ∈ I` and any finite
  index type `m`, if `g ∈ GL_m(A)` is congruent to `1` modulo `I`, then `g ^ p ^ n` is congruent to
  `1` modulo `I ^ (n + 1)`.
* `Matrix.GeneralLinearGroup.relIndex_map_ker_map_quotientMk_ne_zero`: if `A ⧸ I` is finite, the
  image of the principal congruence subgroup of level `I` under any ring homomorphism has finite
  index in the image of `GL_m(A)`.
-/

public section

namespace TauCeti

namespace GeneralLinear

variable {R : Type*} [CommRing R] (n : ℕ) {A : Type*} [CommRing A] [Algebra R A]

/-- Under `pointsMulEquiv`, the congruence subgroup of level `I` of `GL_n` is the kernel of the
reduction map `GL_n(A) → GL_n(A ⧸ I)`. -/
theorem map_congruenceSubgroup (I : Ideal A) :
    (HopfAlgebra.congruenceSubgroup R (coordinateHopfAlgebra R n) I).map
        (pointsMulEquiv (R := R) (A := A) n).toMonoidHom =
      (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker := by
  ext g
  rw [Subgroup.mem_map_equiv, HopfAlgebra.mem_congruenceSubgroup_iff_mapValue_eq_one,
    MonoidHom.mem_ker, ← (pointsMulEquiv (R := R) (A := A ⧸ I) n).map_eq_one_iff,
    pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, ← AlgHom.toRingHom_eq_coe,
    Ideal.Quotient.mkₐ_toRingHom]

/-- A point of `GL_n` lies in the congruence subgroup of level `I` exactly when its matrix is
congruent to the identity matrix entrywise modulo `I`. -/
theorem mem_congruenceSubgroup_iff {I : Ideal A}
    {x : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)} :
    x ∈ HopfAlgebra.congruenceSubgroup R (coordinateHopfAlgebra R n) I ↔
      ∀ i j, (pointsMulEquiv n x : Matrix (Fin n) (Fin n) A) i j -
        (1 : Matrix (Fin n) (Fin n) A) i j ∈ I := by
  rw [← Subgroup.mem_map_iff_mem (f := (pointsMulEquiv (R := R) (A := A) n).toMonoidHom)
    (pointsMulEquiv n).injective, map_congruenceSubgroup, MulEquiv.coe_toMonoidHom]
  exact Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff I

/-- **Powers of `p` deepen congruences of invertible matrices.** If `(p : A) ∈ I` and an invertible
matrix `g` is congruent to the identity modulo `I`, then `g ^ p ^ n` is congruent to the identity
modulo `I ^ (n + 1)`. This is `TauCeti.HopfAlgebra.pow_pow_mem_congruenceSubgroup_pow_succ` for
`GL_m`, with an arbitrary finite index type `m`. -/
theorem _root_.Matrix.GeneralLinearGroup.pow_pow_mem_ker_map_quotientMk_pow_succ {m : Type*}
    [Fintype m] [DecidableEq m] {I : Ideal A} {p : ℕ} (hp : (p : A) ∈ I)
    {g : Matrix.GeneralLinearGroup m A}
    (hg : g ∈ (Matrix.GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) (n : ℕ) :
    g ^ p ^ n ∈ (Matrix.GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (I ^ (n + 1)))).ker := by
  -- Reindexing by `m ≃ Fin #m` identifies `GL m A` with the points of `GL_#m`, compatibly with the
  -- congruence subgroups.
  let Φ := (Matrix.GeneralLinearGroup.reindex A (Fintype.equivFin m)).trans
    (pointsMulEquiv (R := ℤ) (A := A) (Fintype.card m)).symm
  have hΦ (J : Ideal A) (h : Matrix.GeneralLinearGroup m A) :
      Φ h ∈ HopfAlgebra.congruenceSubgroup ℤ (coordinateHopfAlgebra ℤ (Fintype.card m)) J ↔
        h ∈ (Matrix.GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk J)).ker := by
    rw [MulEquiv.trans_apply, ← Subgroup.mem_map_equiv, map_congruenceSubgroup, MonoidHom.mem_ker,
      ← Matrix.GeneralLinearGroup.reindex_map, map_eq_one_iff _ (MulEquiv.injective _),
      MonoidHom.mem_ker]
  rw [← hΦ, map_pow]
  exact HopfAlgebra.pow_pow_mem_congruenceSubgroup_pow_succ hp ((hΦ I g).mpr hg) n

/-- If `A ⧸ I` is finite, then for every ring homomorphism `f : A → B` the image in `GL_m(B)` of the
principal congruence subgroup of level `I` of `GL_m(A)` has finite index in the image of
`GL_m(A)`. -/
theorem _root_.Matrix.GeneralLinearGroup.relIndex_map_ker_map_quotientMk_ne_zero {m B : Type*}
    [Fintype m] [DecidableEq m] [CommRing B] {f : A →+* B} {I : Ideal A} [Finite (A ⧸ I)] :
    ((Matrix.GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker.map
      (Matrix.GeneralLinearGroup.map f)).relIndex
        (Matrix.GeneralLinearGroup.map (n := m) f).range ≠ 0 := by
  rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right]
  exact (Subgroup.finiteIndex_of_le le_sup_left).index_ne_zero

end GeneralLinear

end TauCeti
