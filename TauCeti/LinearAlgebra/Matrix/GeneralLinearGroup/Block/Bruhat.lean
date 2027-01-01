/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Bruhat decomposition for two standard parabolic subgroups

Let `P_b` and `P_c` be the standard parabolic subgroups of `GL m k` attached to two rankings `b`
and `c` of the finite type `m`, that is, the groups of block triangular matrices for `b` and `c`.
Every double coset in `P_b \ GL m k / P_c` contains a permutation matrix, so there are only finitely
many. The rankings need not be monotone for a common linear order on `m`; for example `c` may be the
opposite of `b`.

The parabolic subgroup `P_b` is in good position with respect to the conjugate `w P_c w⁻¹` by a
permutation matrix `w`: the projection of `P_b` onto its Levi subgroup maps `P_b ∩ w P_c w⁻¹` into
itself. Hence `P_b ∩ w P_c w⁻¹` is the semidirect product of its intersections with the Levi
subgroup and with the unipotent radical of `P_b`. In the work of Bernstein and Zelevinsky this is
the condition that the subgroup be decomposable.

## Main results

* `TauCeti.exists_mem_doubleCoset_blockTriangularGroup_permutationGL`: the decomposition.
* `TauCeti.exists_doubleCosetMk_permutationGL_eq`: the same for the quotient of double cosets.
* `TauCeti.finite_doubleCosetQuotient_blockTriangularGroup`: there are finitely many double cosets.
* `TauCeti.leviProjection_conj_permutationGL_mem`: the intersection `P_b ∩ w P_c w⁻¹` is stable
  under the Levi projection of `P_b`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §2.11–2.12, p. 448.
-/

public section

open Matrix

namespace TauCeti

variable {m α β : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] [LinearOrder β]

omit [DecidableEq m] in
/-- Every ranking of a finite type is monotone for a suitable numbering. -/
private theorem exists_equiv_fin_monotone (b : m → α) :
    ∃ e : Fin (Fintype.card m) ≃ m, Monotone (b ∘ e) :=
  ⟨(Tuple.sort (b ∘ (Fintype.equivFin m).symm)).trans (Fintype.equivFin m).symm,
    Tuple.monotone_sort (b ∘ (Fintype.equivFin m).symm)⟩

/-- A numbering for which `b` is monotone carries upper triangular matrices to block triangular
ones. -/
private theorem reindexGL_mem_blockTriangularGroup {R : Type*} [CommRing R] {n : ℕ} {b : m → α}
    {e : Fin n ≃ m} (he : Monotone (b ∘ e)) {u : GL (Fin n) R}
    (hu : u ∈ upperTriangularGroup (Fin n) R) : e.reindexGL R u ∈ blockTriangularGroup R b := by
  refine mem_blockTriangularGroup_iff.2 fun i j hij ↦ ?_
  rw [Equiv.coe_reindexGL, submatrix_apply]
  exact UpperTriangularGroup.mem_iff.1 hu (he.reflect_lt (by simpa using hij))

/-- **The Bruhat decomposition for two standard parabolic subgroups**: every invertible matrix over
a field is a product `p w q` of a block triangular matrix `p` for `b`, a permutation matrix `w` and
a block triangular matrix `q` for `c`. -/
theorem exists_mem_doubleCoset_blockTriangularGroup_permutationGL {k : Type*} [Field k]
    (b : m → α) (c : m → β) (g : GL m k) :
    ∃ w : Equiv.Perm m, g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) w)
      (blockTriangularGroup k b : Set (GL m k)) (blockTriangularGroup k c) := by
  obtain ⟨e, he⟩ := exists_equiv_fin_monotone b
  obtain ⟨f, hf⟩ := exists_equiv_fin_monotone c
  -- `σ` carries the second numbering to the first one
  let σ : Equiv.Perm m := f.symm.trans e
  obtain ⟨τ, hτ⟩ := exists_mem_doubleCoset_permutationGL
    (e.symm.reindexGL k (g * permutationGL σ⁻¹))
  obtain ⟨u, hu, v, hv, h⟩ := DoubleCoset.mem_doubleCoset.1 hτ
  refine ⟨(e.symm.trans τ).trans e * σ, DoubleCoset.mem_doubleCoset.2
    ⟨_, reindexGL_mem_blockTriangularGroup he hu, _, reindexGL_mem_blockTriangularGroup hf hv, ?_⟩⟩
  have h₁ : e.reindexGL k (permutationGL τ) = permutationGL ((e.symm.trans τ).trans e) := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.Perm.inv_def, e.eq_symm_apply]
  have h₂ : permutationGL σ * f.reindexGL k v * (permutationGL σ)⁻¹ = e.reindexGL k v := by
    rw [permutationGL_mul_mul_inv, ← MulEquiv.trans_apply, Equiv.reindexGL_trans_reindexGL]
    congr 2
    ext i
    simp [σ]
  have h₃ := congrArg (e.reindexGL k) h
  rw [← Equiv.reindexGL_symm, MulEquiv.apply_symm_apply, map_mul (e.reindexGL k) (u * _),
    map_mul, h₁, ← h₂, map_inv, mul_inv_eq_iff_eq_mul] at h₃
  simpa only [map_mul, mul_assoc, inv_mul_cancel, mul_one] using h₃

/-- Every double coset of two standard parabolic subgroups of `GL m k` is that of a permutation
matrix. -/
theorem exists_doubleCosetMk_permutationGL_eq {k : Type*} [Field k] (b : m → α) (c : m → β)
    (D : DoubleCoset.Quotient (blockTriangularGroup k b : Set (GL m k))
      (blockTriangularGroup k c)) :
    ∃ w : Equiv.Perm m, DoubleCoset.mk (blockTriangularGroup k b) (blockTriangularGroup k c)
      (permutationGL w) = D :=
  let ⟨w, hw⟩ := exists_mem_doubleCoset_blockTriangularGroup_permutationGL b c D.out
  ⟨w, (DoubleCoset.mk_eq_of_doubleCoset_eq (DoubleCoset.doubleCoset_eq_of_mem hw)).symm.trans
    (DoubleCoset.out_eq' D)⟩

/-- There are finitely many double cosets of two standard parabolic subgroups of `GL m k`. -/
instance finite_doubleCosetQuotient_blockTriangularGroup {k : Type*} [Field k] (b : m → α)
    (c : m → β) : Finite (DoubleCoset.Quotient (blockTriangularGroup k b : Set (GL m k))
      (blockTriangularGroup k c)) :=
  Finite.of_surjective _ (exists_doubleCosetMk_permutationGL_eq b c)

/-- **The Levi projection preserves the intersection with a conjugate.** If `p` is block triangular
for `b` and lies in `w P_c w⁻¹`, for a permutation matrix `w` and the group `P_c` of block
triangular matrices for `c`, then the block diagonal part of `p` for `b` also lies in `w P_c w⁻¹`.
-/
theorem leviProjection_conj_permutationGL_mem {R : Type*} [CommRing R] {b : m → α} {c : m → β}
    (w : Equiv.Perm m) {p : blockTriangularGroup R b}
    (hp : (permutationGL (k := R) w)⁻¹ * (p : GL m R) * permutationGL w ∈
      blockTriangularGroup R c) :
    (permutationGL (k := R) w)⁻¹ * (leviProjection b R p : GL m R) * permutationGL w ∈
      blockTriangularGroup R c := by
  rw [mem_blockTriangularGroup_iff] at hp ⊢
  intro i j hij
  have h := hp hij
  rw [coe_permutationGL_inv_mul_mul_permutationGL_apply] at h ⊢
  rw [coe_leviProjection, blockDiagonalPart_apply, h, ite_self]

end TauCeti
