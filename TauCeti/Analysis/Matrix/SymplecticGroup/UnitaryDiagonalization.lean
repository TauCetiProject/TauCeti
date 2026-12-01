/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.Polar.Symplectic
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Diagonal.Diagonalization

/-!
# Diagonalizing unitary symplectic matrices by unitary symplectic matrices

The compact symplectic group `Sp(m) = U(2m) ∩ Sp(2m, ℂ)` consists of the complex matrices of size
`2m` that are both unitary and symplectic. Its diagonal elements are the matrices
`diag(u₁, …, uₘ, u₁⁻¹, …, uₘ⁻¹)` with every `uᵢ` on the unit circle, and they form a maximal
torus. This file proves that every element of `Sp(m)` is conjugate into this torus by an element
of `Sp(m)` itself: for every unitary symplectic matrix `M` there are a unitary symplectic matrix
`W` and points `u₁, …, uₘ` of the circle with

`W⋆ M W = diag(u₁, …, uₘ, u₁⁻¹, …, uₘ⁻¹)`.

This is the spectral theorem for `Sp(m)`, the symplectic analogue of the unitary diagonalization
of a unitary matrix (`Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal`), and the
statement that every element of the compact connected group `Sp(m)` lies in a conjugate of its
maximal torus. The matrices are indexed by `Fin m ⊕ Fin m`, the coordinates of Mathlib's
`Matrix.symplecticGroup`.

The argument has three steps. A unitary matrix is diagonalizable, so `M` is diagonalized by
some invertible matrix; since `M` is symplectic, it is then diagonalized by a symplectic matrix
`P`, with paired eigenvalues `M P = P diag(u, u⁻¹)`
(`Matrix.exists_mem_symplecticGroup_mul_map_eq_map_mul_diagonal`). The columns of `P` are
eigenvectors of the unitary matrix `M`, so the `uᵢ` have modulus one and `D = diag(u, u⁻¹)` is
unitary. Finally, the unitary factor `W` of the polar decomposition of `P` is symplectic
(`SymplecticGroup.polarUnitary_mem`), and it still intertwines the unitaries `D` and `M`
(`Units.polarUnitary_mul_eq_mul_polarUnitary_of_mem_unitary`), so `M W = W D`. This last step holds
for any two unitary matrices intertwined by a symplectic matrix, and is recorded separately: two
unitary matrices conjugate in the complex symplectic group are conjugate in `Sp(m)`.

## Main results

* `Matrix.exists_mem_unitaryGroup_mem_symplecticGroup_mul_eq_mul`: unitary matrices intertwined by
  a symplectic matrix are intertwined by a unitary symplectic matrix.

* `Matrix.exists_mem_unitaryGroup_mem_symplecticGroup_star_mul_mul_eq_diagonal`: a unitary
  symplectic matrix is conjugate, by a unitary symplectic matrix, to
  `diag(u₁, …, uₘ, u₁⁻¹, …, uₘ⁻¹)` with every `uᵢ` on the circle.

## References

* Brian C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, Graduate Texts
  in Mathematics 222, Springer, 2015, Section 11.7 (the maximal torus of `Sp(n)`) and Section 2.5
  (polar decompositions of matrix groups closed under conjugate transpose).
* T. Bröcker, T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, §1 and §3.
-/

public section

open scoped MatrixOrder

namespace Matrix

/-- **Unitary matrices conjugate by a symplectic matrix are conjugate by a unitary symplectic
matrix.** Over `ℝ` or `ℂ`, if a symplectic matrix `P` intertwines unitary matrices, `M P = P N`,
then so does the unitary factor `W` of its polar decomposition, which is unitary and
symplectic. -/
theorem exists_mem_unitaryGroup_mem_symplecticGroup_mul_eq_mul {l 𝕜 : Type*} [Fintype l]
    [DecidableEq l] [RCLike 𝕜] {M N P : Matrix (l ⊕ l) (l ⊕ l) 𝕜}
    (hM : M ∈ unitaryGroup (l ⊕ l) 𝕜) (hN : N ∈ unitaryGroup (l ⊕ l) 𝕜)
    (hP : P ∈ symplecticGroup l 𝕜) (h : M * P = P * N) :
    ∃ W ∈ unitaryGroup (l ⊕ l) 𝕜, W ∈ symplecticGroup l 𝕜 ∧ M * W = W * N := by
  obtain ⟨P, rfl⟩ := (isUnit_iff_isUnit_det P).2 (SymplecticGroup.symplectic_det hP)
  exact ⟨P.polarUnitary, P.polarUnitary.prop, SymplecticGroup.polarUnitary_mem hP,
    (P.polarUnitary_mul_eq_mul_polarUnitary_of_mem_unitary hN hM h.symm).symm⟩

variable {m : ℕ}

/-- **Unitary symplectic matrices are diagonalizable by unitary symplectic matrices.** For a
unitary matrix `M` in Mathlib's symplectic group `Matrix.symplecticGroup (Fin m) ℂ`, there are a
unitary symplectic matrix `W` and points `u₁, …, uₘ` of the unit circle with
`W⋆ M W = diag(u₁, …, uₘ, u₁⁻¹, …, uₘ⁻¹)`. -/
theorem exists_mem_unitaryGroup_mem_symplecticGroup_star_mul_mul_eq_diagonal
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ} (hMu : M ∈ unitaryGroup (Fin m ⊕ Fin m) ℂ)
    (hMs : M ∈ symplecticGroup (Fin m) ℂ) :
    ∃ W ∈ unitaryGroup (Fin m ⊕ Fin m) ℂ, W ∈ symplecticGroup (Fin m) ℂ ∧
      ∃ u : Fin m → Circle,
        star W * M * W = diagonal fun x ↦ ((Sum.elim u (fun i ↦ (u i)⁻¹) x : Circle) : ℂ) := by
  -- Unitary diagonalization: `M U = U diag(t)` for a unitary `U`.
  have := isStarNormal_of_mem_unitary hMu
  obtain ⟨U, hU, t, ht⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal M
  have hMU : M * U = U * diagonal t := by
    rw [← ht, ← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem hU, one_mul]
  have ht0 (i : Fin m ⊕ Fin m) : t i ≠ 0 := by
    have hunit : diagonal t ∈ unitaryGroup (Fin m ⊕ Fin m) ℂ :=
      ht ▸ mul_mem (mul_mem (Unitary.star_mem hU) hMu) hU
    intro h0
    have := Pi.mem_unitary_iff.mp (diagonal_mem_unitary.mp hunit) i
    rw [h0, Unitary.mem_iff_star_mul_self, star_zero, zero_mul] at this
    exact zero_ne_one this
  -- Symplectic diagonalization: `M P = P D` for a symplectic `P` and a paired diagonal `D`.
  obtain ⟨P, hP, v, hPv⟩ := exists_mem_symplecticGroup_mul_map_eq_map_mul_diagonal (k := ℂ) hMs
    (P₀ := U) (Unitary.isUnit_coe (U := ⟨U, hU⟩)) (t := fun i ↦ Units.mk0 (t i) (ht0 i))
    (by simpa using hMU)
  simp only [Algebra.algebraMap_self, RingHom.coe_id, map_id] at hPv
  set e : Fin m ⊕ Fin m → ℂ := fun x ↦ ((Sum.elim v (fun i ↦ (v i)⁻¹) x : ℂˣ) : ℂ) with he
  have hPu : IsUnit P := (isUnit_iff_isUnit_det P).2 (SymplecticGroup.symplectic_det hP)
  -- The columns of `P` are eigenvectors of the unitary `M`, so `D = diag(e)` is unitary.
  have he_mem (x : Fin m ⊕ Fin m) : e x ∈ unitary ℂ := by
    refine Unitary.mem_iff_star_mul_self.2 <| star_mul_self_eq_one_of_mem_unitaryGroup hMu
      (x := P *ᵥ Pi.single x 1) ?_ ?_
    · rw [mulVec_mulVec, hPv, ← mulVec_mulVec, diagonal_mulVec_single, mul_one, ← mulVec_smul,
        ← Pi.single_smul', smul_eq_mul, mul_one]
    · intro h0
      simpa using mulVec_injective_iff_isUnit.2 hPu (h0.trans (mulVec_zero P).symm)
  have hD : diagonal e ∈ unitaryGroup (Fin m ⊕ Fin m) ℂ :=
    diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 he_mem)
  -- A unitary symplectic matrix `W` also satisfies `M W = W D`.
  obtain ⟨W, hWu, hWs, hW⟩ :=
    exists_mem_unitaryGroup_mem_symplecticGroup_mul_eq_mul hMu hD hP hPv
  let u (i : Fin m) : Circle :=
    ⟨v i, mem_sphere_zero_iff_norm.2 (CStarRing.norm_of_mem_unitary (he_mem (.inl i)))⟩
  have hu (i : Fin m) : (u i : ℂ) = v i := rfl
  refine ⟨W, hWu, hWs, u, ?_⟩
  rw [mul_assoc, hW, ← mul_assoc, Unitary.star_mul_self_of_mem hWu, one_mul]
  congr 1
  funext x
  rcases x with i | i <;> simp [he, hu]

end Matrix
