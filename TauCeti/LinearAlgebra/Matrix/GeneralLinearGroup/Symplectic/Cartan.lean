/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

/-!
# The inverse-transpose involution of the symplectic group

On the symplectic group, inverse transpose is conjugation by the standard alternating
matrix `J`. It therefore preserves the group over every commutative ring. Over the reals,
its fixed subgroup is the orthogonal symplectic subgroup, identified with the realified
unitary group by `TauCeti.GLSymplectic.inf_unitarySubgroup`.

Conjugation by any invertible multiple of `J` is inverse transpose too
(`TauCeti.GLSymplectic.mul_mul_inv_eq_inverseTranspose`, and
`TauCeti.GLSymplecticFin.mul_mul_inv_eq_inverseTranspose` in `Fin (m + m)` coordinates).

The construction reuses `Matrix.GeneralLinearGroup.inverseTranspose` and `MulAut.conj`.
Its infinitesimal counterpart is negative transpose on the symplectic Lie algebra.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition,
  Section 2.2 (the symplectic linear group).
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.GLSymplectic

variable {l : Type*} [Fintype l] [DecidableEq l] {R : Type*} [CommRing R]

/-- **Conjugation by an invertible multiple of `J` is inverse transpose on symplectic matrices.** -/
theorem mul_mul_inv_eq_inverseTranspose {c : R} {a g : GL (l ⊕ l) R} (ha : a.val = c • J l R)
    (hg : g ∈ GLSymplectic l R) : a * g * a⁻¹ = inverseTranspose g := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  have hinv : (g⁻¹.val)ᵀ * g.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  rw [Units.val_mul, Units.val_mul, coe_inverseTranspose, ha, Matrix.smul_mul, Matrix.mul_smul]
  nth_rw 2 [← mem_iff'.1 hg]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- The inverse-transpose involution on the symplectic group, realized as conjugation by `J`. -/
def cartanInvolution : GLSymplectic l R ≃* GLSymplectic l R :=
  MulAut.conj (symJ l R)

/-- The symplectic inverse-transpose involution is inner. -/
theorem cartanInvolution_apply (g : GLSymplectic l R) :
    cartanInvolution g = symJ l R * g * (symJ l R)⁻¹ :=
  (rfl)

/-- In ambient general-linear coordinates the involution is inverse transpose. -/
@[simp]
theorem coe_cartanInvolution (g : GLSymplectic l R) :
    (cartanInvolution g : GL (l ⊕ l) R) = inverseTranspose (g : GL (l ⊕ l) R) := by
  rw [cartanInvolution_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  exact mul_mul_inv_eq_inverseTranspose (c := 1) (by rw [coe_symJ, one_smul]) g.property

/-- The matrix of the inverse of `θ g = (gᵀ)⁻¹` is `gᵀ`. -/
theorem coe_cartanInvolution_inv (g : GLSymplectic l R) :
    (((cartanInvolution g : GL (l ⊕ l) R)⁻¹ : GL (l ⊕ l) R) :
      Matrix (l ⊕ l) (l ⊕ l) R) = ((g : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ := by
  rw [coe_cartanInvolution, ← map_inv, coe_inverseTranspose, inv_inv]

/-- The matrix of `(θ g)⁻¹ g` is `gᵀ g`. -/
theorem coe_cartanInvolution_inv_mul (g : GLSymplectic l R) :
    ((((cartanInvolution g)⁻¹ * g : GLSymplectic l R) : GL (l ⊕ l) R) :
      Matrix (l ⊕ l) (l ⊕ l) R) =
      ((g : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * (g : GL (l ⊕ l) R) := by
  rw [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, coe_cartanInvolution_inv]

/-- Applying the symplectic inverse-transpose involution twice is the identity. -/
@[simp]
theorem cartanInvolution_cartanInvolution (g : GLSymplectic l R) :
    cartanInvolution (cartanInvolution g) = g := by
  apply Subtype.ext
  simp only [coe_cartanInvolution, inverseTranspose_inverseTranspose]

/-- The symplectic inverse-transpose involution is its own inverse automorphism. -/
@[simp]
theorem cartanInvolution_symm :
    (cartanInvolution : GLSymplectic l R ≃* GLSymplectic l R).symm = cartanInvolution := by
  apply MulEquiv.ext
  intro g
  rw [MulEquiv.symm_apply_eq, cartanInvolution_cartanInvolution]

/-- The fixed points are exactly the orthogonal symplectic elements. -/
@[simp]
theorem cartanInvolution_eq_self_iff (g : GLSymplectic l R) :
    cartanInvolution g = g ↔
      ((g : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) ∈ orthogonalGroup (l ⊕ l) R := by
  rw [← Subtype.coe_inj, coe_cartanInvolution, ← Units.val_inj,
    coe_inverseTranspose, mem_orthogonalGroup_iff]
  constructor
  · intro h
    have ht := congrArg Matrix.transpose h
    simp only [transpose_transpose] at ht
    rw [← ht, Units.mul_inv]
  · intro h
    have hinv : ((g.val⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
        (g.val : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ := by
      exact left_inv_eq_right_inv (Units.inv_mul g.val) h
    simp [hinv]

end TauCeti.GLSymplectic

namespace TauCeti.GLSymplecticFin

variable {m : ℕ} {R : Type*} [CommRing R]

/-- **Conjugation by an invertible multiple of `Jₘ` is inverse transpose on symplectic matrices**,
in `Fin (m + m)` coordinates. -/
theorem mul_mul_inv_eq_inverseTranspose {c : R} {a g : GL (Fin (m + m)) R}
    (ha : a.val = c • JFin m R) (hg : g ∈ GLSymplecticFin m R) :
    a * g * a⁻¹ = inverseTranspose g := by
  apply (Equiv.reindexGL finSumFinEquiv.symm R).injective
  rw [map_mul, map_mul, map_inv, ← inverseTranspose_reindexGL]
  refine GLSymplectic.mul_mul_inv_eq_inverseTranspose (c := c) ?_ (mem_iff_reindexGL.1 hg)
  rw [Equiv.coe_reindexGL, Equiv.symm_symm, ha, Matrix.submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, JFin_submatrix]

end TauCeti.GLSymplecticFin
