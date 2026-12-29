/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.SymplecticGroup

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Cartan

/-!
# The polar decomposition of a symplectic matrix

Over `𝕜 = ℝ` or `ℂ`, a symplectic matrix `A`, one with `A J Aᵀ = J`, is invertible, so it has a
polar decomposition `A = P U` with `P = √(A Aᴴ)` positive definite and `U` unitary (see
`TauCeti/Analysis/Matrix/Polar.lean`). This file proves that both factors are again symplectic, so
that `U` lies in the intersection of the symplectic and unitary groups. Over `ℝ` this intersection
is the orthogonal symplectic group, the realified unitary group; over `ℂ` it is the compact
symplectic group `Sp(n)`. This is the input for the maximal compact subgroups of the real and
complex symplectic groups. Over `ℝ`, every real power `P ^ s` of the positive factor is symplectic
too, so `t ↦ P ^ (1 - t) U` is a path inside the symplectic group from `A` to `U`; this is the input
for the connectedness of the real symplectic group.

For the two factors, write the symplectic condition as `(A⁻¹)ᵀ = J A J⁻¹`. Inverse transpose
carries the polar decomposition `A = P U` to the polar decomposition `(A⁻¹)ᵀ = (P⁻¹)ᵀ (U⋆)ᵀ`
(`Matrix.GeneralLinearGroup.sqrt_inverseTranspose` and
`Matrix.GeneralLinearGroup.polarUnitary_inverseTranspose`), and conjugation by the unitary matrix
`J` carries it to the polar decomposition `J A J⁻¹ = (J P J⁻¹) (J U J⁻¹)`. By uniqueness of the
polar decomposition, `(P⁻¹)ᵀ = J P J⁻¹` and `(U⋆)ᵀ = J U J⁻¹`, which are the symplectic conditions
for `P` and for `U`. Over `ℂ` the condition involves the transpose rather than the conjugate
transpose, which is why the factors of `(A⁻¹)ᵀ` are needed and not those of `A⋆`.

The real powers rest on a sharper identity for a positive semidefinite real symplectic matrix `S`.
Being symmetric, it satisfies `S J S = J`, so conjugation by `J` inverts it: `J S J⁻¹ = S⁻¹`. Since
`J` is orthogonal, conjugation by `J` commutes with the continuous functional calculus, which turns
this into `J S ^ s J⁻¹ = S ^ (-s)` for every real `s`, and that is the symplectic condition for the
symmetric matrix `S ^ s`.

## Main results

* `SymplecticGroup.sqrt_mul_star_mem`: the positive factor `√(A Aᴴ)` of a symplectic matrix is
  symplectic.
* `SymplecticGroup.polarUnitary_mem`: the unitary factor of a symplectic matrix is symplectic.
* `TauCeti.GLSymplectic.toUnits_polarUnitary_mem`: the same, for an element of the subgroup
  `TauCeti.GLSymplectic` of the general linear group.
* `Matrix.exists_mem_unitaryGroup_mem_symplecticGroup_mul_eq_mul`: unitary matrices intertwined by
  a symplectic matrix are intertwined by a unitary symplectic matrix.
* `SymplecticGroup.rpow_neg_eq_J_conj_rpow`: for a real symplectic matrix `S`,
  `S ^ (-s) = J S ^ s J⁻¹`.
* `SymplecticGroup.rpow_mem`: every real power of a positive semidefinite real symplectic matrix is
  symplectic.
* `SymplecticGroup.exists_mul_transpose_eq`: a positive semidefinite real symplectic matrix is
  `g gᵀ` for a symplectic matrix `g`.
* `SymplecticGroup.exists_mul_eq_neg_mul_J`: a real symplectic matrix `A` with `J A` positive
  semidefinite is conjugate to `-J` by a symplectic matrix.
* `SymplecticGroup.joinedIn_polarUnitary`: a real symplectic matrix is joined to its orthogonal
  factor by a path of symplectic matrices.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 2.2 (the symplectic
  linear group and the polar decomposition of its elements).
* Brian C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, Graduate Texts
  in Mathematics 222, Springer, 2015, Section 2.5 (polar decompositions of matrix groups closed
  under conjugate transpose).
-/

public section

open scoped MatrixOrder

open Matrix

namespace SymplecticGroup

variable {l : Type*} [Fintype l] [DecidableEq l]

section RCLike

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The matrix `J` as a unitary matrix. -/
private def unitaryJ : unitary (Matrix (l ⊕ l) (l ⊕ l) 𝕜) :=
  ⟨J l 𝕜, J_mem_unitaryGroup l 𝕜⟩

private theorem coe_unitaryJ : ((unitaryJ : unitary (Matrix (l ⊕ l) (l ⊕ l) 𝕜)) :
    Matrix (l ⊕ l) (l ⊕ l) 𝕜) = J l 𝕜 :=
  (rfl)

/-- On an invertible symplectic matrix, inverse transpose is conjugation by `J`
(`TauCeti.GLSymplectic.coe_cartanInvolution`), here with `J` as a unitary, so that `J⁻¹ = J⋆`. -/
private theorem inverseTranspose_eq {A : GL (l ⊕ l) 𝕜}
    (hA : (A : Matrix (l ⊕ l) (l ⊕ l) 𝕜) ∈ symplecticGroup l 𝕜) :
    GeneralLinearGroup.inverseTranspose A =
      Unitary.toUnits unitaryJ * A * Unitary.toUnits (star unitaryJ) := by
  rw [← TauCeti.GLSymplectic.coe_cartanInvolution
      ⟨A, TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.2 hA⟩,
    TauCeti.GLSymplectic.cartanInvolution_apply]
  refine Units.ext ?_
  simp [TauCeti.GLSymplectic.coe_symJ, coe_unitaryJ, coe_units_inv, J_inv, star_J]

/-- **The unitary polar factor of a symplectic matrix is symplectic.** If `A = P U` is the polar
decomposition of an invertible symplectic matrix over `ℝ` or `ℂ`, then `U` is symplectic as well as
unitary. -/
theorem polarUnitary_mem {A : GL (l ⊕ l) 𝕜}
    (hA : (A : Matrix (l ⊕ l) (l ⊕ l) 𝕜) ∈ symplecticGroup l 𝕜) :
    ((Units.polarUnitary A : unitary (Matrix (l ⊕ l) (l ⊕ l) 𝕜)) : Matrix (l ⊕ l) (l ⊕ l) 𝕜) ∈
      symplecticGroup l 𝕜 := by
  -- the unitary factor of `(A⁻¹)ᵀ = J A J⁻¹` is both `J U J⁻¹` and the conjugate `(U⋆)ᵀ` of `U`
  have h := GeneralLinearGroup.polarUnitary_inverseTranspose A
  rw [inverseTranspose_eq hA, Units.polarUnitary_unitary_mul_mul_unitary] at h
  set U := Units.polarUnitary A
  have hJU : J l 𝕜 * U * star (J l 𝕜) = (star (U : Matrix (l ⊕ l) (l ⊕ l) 𝕜))ᵀ := by
    rw [star_eq_conjTranspose (U : Matrix (l ⊕ l) (l ⊕ l) 𝕜), conjTranspose_transpose,
      ← UnitaryGroup.map_star_coe, ← h]
    simp [coe_unitaryJ]
  exact mem_of_J_conj_eq_transpose (Unitary.star_mul_self_of_mem U.property) (by rwa [J_inv,
      ← star_J])

/-- **The unitary polar factor of a symplectic matrix is symplectic**, for an element of the
subgroup `TauCeti.GLSymplectic` of the general linear group. -/
theorem _root_.TauCeti.GLSymplectic.toUnits_polarUnitary_mem {A : GL (l ⊕ l) 𝕜}
    (hA : A ∈ TauCeti.GLSymplectic l 𝕜) :
    Unitary.toUnits (Units.polarUnitary A) ∈ TauCeti.GLSymplectic l 𝕜 :=
  TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.2
    (polarUnitary_mem (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.1 hA))

/-- **Unitary matrices conjugate by a symplectic matrix are conjugate by a unitary symplectic
matrix.** Over `ℝ` or `ℂ`, if a symplectic matrix `P` intertwines unitary matrices, `M P = P N`,
then so does the unitary factor `W` of its polar decomposition, which is unitary and
symplectic. -/
theorem _root_.Matrix.exists_mem_unitaryGroup_mem_symplecticGroup_mul_eq_mul
    {M N P : Matrix (l ⊕ l) (l ⊕ l) 𝕜}
    (hM : M ∈ unitaryGroup (l ⊕ l) 𝕜) (hN : N ∈ unitaryGroup (l ⊕ l) 𝕜)
    (hP : P ∈ symplecticGroup l 𝕜) (h : M * P = P * N) :
    ∃ W ∈ unitaryGroup (l ⊕ l) 𝕜, W ∈ symplecticGroup l 𝕜 ∧ M * W = W * N := by
  obtain ⟨P, rfl⟩ := (isUnit_iff_isUnit_det P).2 (symplectic_det hP)
  exact ⟨P.polarUnitary, P.polarUnitary.prop, polarUnitary_mem hP,
    (P.polarUnitary_mul_eq_mul_polarUnitary_of_mem_unitary hN hM h.symm).symm⟩

/-- **The positive polar factor of a symplectic matrix is symplectic.** If `A` is symplectic over
`ℝ` or `ℂ`, then so is `√(A Aᴴ)`. -/
theorem sqrt_mul_star_mem {A : Matrix (l ⊕ l) (l ⊕ l) 𝕜} (hA : A ∈ symplecticGroup l 𝕜) :
    CFC.sqrt (A * star A) ∈ symplecticGroup l 𝕜 := by
  obtain ⟨A, rfl⟩ := (isUnit_iff_isUnit_det A).2 (symplectic_det hA)
  set P := CFC.sqrt ((A : Matrix (l ⊕ l) (l ⊕ l) 𝕜) * star (A : Matrix (l ⊕ l) (l ⊕ l) 𝕜))
  -- the positive factor of `(A⁻¹)ᵀ = J A J⁻¹` is both `J P J⁻¹` and `(P⁻¹)ᵀ`
  have h := GeneralLinearGroup.sqrt_inverseTranspose A
  rw [inverseTranspose_eq hA, Units.sqrt_unitary_mul_mul_unitary, coe_unitaryJ] at h
  have hP : IsUnit P.det :=
    (isUnit_iff_isUnit_det P).1 (GeneralLinearGroup.posDef_sqrt_mul_star A).isUnit
  exact mem_of_J_conj_eq_transpose (nonsing_inv_mul P hP) (by rwa [J_inv, ← star_J])

end RCLike

section Real

variable {S : Matrix (l ⊕ l) (l ⊕ l) ℝ}

/-- **Conjugation by `J` inverts the real powers of a symplectic matrix.** For a symplectic matrix
`S` and every real `s`, `S ^ (-s) = J S ^ s J⁻¹`; for `s = 1` and `S` positive semidefinite this
is `S⁻¹ = J S J⁻¹`. When `S` is not positive semidefinite both sides are `0` by convention. -/
theorem rpow_neg_eq_J_conj_rpow (hSp : S ∈ symplecticGroup l ℝ) (s : ℝ) :
    S ^ (-s) = J l ℝ * S ^ s * (J l ℝ)⁻¹ := by
  by_cases hS : 0 ≤ S
  swap
  · simp [CFC.rpow_def, cfc_apply_of_not_predicate S hS]
  obtain ⟨S', rfl⟩ := (isUnit_iff_isUnit_det S).2 (symplectic_det hSp)
  -- For symmetric `S`, the symplectic inverse formula `S⁻¹ = -J Sᵀ J` reads `S⁻¹ = J S Jᵀ`.
  have hSym : (S' : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = S' := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.1 hS).isHermitian
  have hinv : J l ℝ * S' * star (J l ℝ) = ↑S'⁻¹ := by
    rw [coe_units_inv, inv_eq_symplectic_inv _ hSp, hSym, star_J]
    simp only [mul_neg, neg_mul]
  -- Conjugation by the orthogonal matrix `J` commutes with real powers.
  have h := CFC.rpow_unitary_mul_mul_star ⟨J l ℝ, J_mem_unitaryGroup l ℝ⟩ (S' : Matrix _ _ ℝ) s
  rw [Subtype.coe_mk, hinv, ← CFC.rpow_neg S' s hS, star_J] at h
  rw [h, J_inv]

/-- **Every real power of a positive symplectic matrix is symplectic.** For a positive
semidefinite symplectic matrix `S`, the matrix `S ^ s` is symplectic for every real `s`. -/
theorem rpow_mem (hS : S.PosSemidef) (hSp : S ∈ symplecticGroup l ℝ) (s : ℝ) :
    S ^ s ∈ symplecticGroup l ℝ := by
  have hpos : IsStrictlyPositive S := IsStrictlyPositive.iff_of_unital.2
    ⟨hS.nonneg, (isUnit_iff_isUnit_det S).2 (symplectic_det hSp)⟩
  have hSym : (S ^ s)ᵀ = S ^ s := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.1 (CFC.rpow_nonneg (a := S) (y := s))).isHermitian
  -- `J S ^ s = S ^ (-s) J`, so `S ^ s J S ^ s = S ^ s S ^ (-s) J = J`.
  have hJ : J l ℝ * S ^ s = S ^ (-s) * J l ℝ :=
    ((eq_J_conj_iff_mul_J_eq _ _).1 (rpow_neg_eq_J_conj_rpow hSp s)).symm
  rw [mem_iff, hSym, mul_assoc, hJ, ← mul_assoc, CFC.rpow_mul_rpow_neg s hpos, one_mul]

/-- **A positive semidefinite symplectic matrix is `g gᵀ` for a symplectic matrix `g`**, for example
its positive square root. -/
theorem exists_mul_transpose_eq (hS : S.PosSemidef) (hSp : S ∈ symplecticGroup l ℝ) :
    ∃ g ∈ symplecticGroup l ℝ, g * gᵀ = S := by
  refine ⟨S ^ (1 / 2 : ℝ), rpow_mem hS hSp _, ?_⟩
  have hSym : (S ^ (1 / 2 : ℝ))ᵀ = S ^ (1 / 2 : ℝ) := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.1 (CFC.rpow_nonneg (a := S) (y := 1 / 2))).isHermitian
  rw [hSym, ← CFC.rpow_add ((isUnit_iff_isUnit_det S).2 (symplectic_det hSp)), add_halves,
    CFC.rpow_one S hS.nonneg]

/-- **Positive symplectic complex structures are conjugate.** A symplectic matrix `A` for which the
form `(x, y) ↦ xᵀ J A y` is symmetric and positive semidefinite satisfies `A = g (-J) g⁻¹` for a
symplectic matrix `g`; in particular `A ^ 2 = -1`. -/
theorem exists_mul_eq_neg_mul_J {A : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hA : A ∈ symplecticGroup l ℝ)
    (hpos : (J l ℝ * A).PosSemidef) : ∃ g ∈ symplecticGroup l ℝ, A * g = -(g * J l ℝ) := by
  -- `A J = Jᵀ (J A) J` is positive semidefinite and symplectic.
  have hAJ : (A * J l ℝ).PosSemidef := by
    have h := hpos.conjTranspose_mul_mul_same (J l ℝ)
    rwa [conjTranspose_eq_transpose_of_trivial, J_transpose, ← Matrix.mul_assoc, Matrix.neg_mul,
      J_squared, neg_neg, Matrix.one_mul] at h
  obtain ⟨g, hg, hgS⟩ := exists_mul_transpose_eq hAJ (mul_mem hA (J_mem l ℝ))
  refine ⟨g, hg, ?_⟩
  have hAg : A = -(g * gᵀ * J l ℝ) := by
    rw [hgS, Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  rw [hAg, Matrix.neg_mul, Matrix.mul_assoc g, Matrix.mul_assoc g, mem_iff'.1 hg]

/-- **The positive factor contracts inside the symplectic group.** An invertible symplectic
matrix `A = P U` is joined to its orthogonal factor `U` by the path `t ↦ P ^ (1 - t) U` of
symplectic matrices. -/
theorem joinedIn_polarUnitary {A : GL (l ⊕ l) ℝ}
    (hA : (A : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∈ symplecticGroup l ℝ) :
    JoinedIn (symplecticGroup l ℝ : Set (Matrix (l ⊕ l) (l ⊕ l) ℝ)) A
      (Units.polarUnitary A : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
  set P := CFC.sqrt ((A : Matrix (l ⊕ l) (l ⊕ l) ℝ) * star (A : Matrix (l ⊕ l) (l ⊕ l) ℝ))
  have hP : P.PosDef := Matrix.GeneralLinearGroup.posDef_sqrt_mul_star A
  refine JoinedIn.ofLine (f := fun t : ℝ ↦ P ^ (1 - t) * Units.polarUnitary A)
    ((hP.continuous_const_rpow.comp (continuous_sub_left 1)).mul continuous_const).continuousOn
    ?_ ?_ ?_
  · simp only [sub_zero, CFC.rpow_one P hP.posSemidef.nonneg]
    exact Units.sqrt_mul_star_mul_polarUnitary A
  · simp only [sub_self, CFC.rpow_zero P hP.posSemidef.nonneg, one_mul]
  · rintro _ ⟨t, -, rfl⟩
    exact Submonoid.mul_mem _ (rpow_mem hP.posSemidef (sqrt_mul_star_mem hA) _)
      (polarUnitary_mem hA)

end Real

end SymplecticGroup
