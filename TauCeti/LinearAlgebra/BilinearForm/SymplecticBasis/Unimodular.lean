/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.BilinearForm.ElementaryDivisors
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks

/-!
# Symplectic bases of unimodular alternating forms

An alternating bilinear form `B` on a finitely generated module `M` over a principal ideal domain
`R` is **unimodular** when its adjoint `M → Hom(M, R)` is an isomorphism, that is, when `B` is a
perfect pairing (`LinearMap.IsPerfPair`). Then `M` is free, being isomorphic to its dual, and has
a **symplectic basis**: a basis indexed by
`Fin m ⊕ Fin m` in which the matrix of `B` is the standard symplectic matrix `Matrix.J`. Writing
`aᵢ` for the basis vector at `inr i` and `bᵢ` for the one at `inl i`, this says
`B aᵢ bⱼ = δᵢⱼ` and `B aᵢ aⱼ = B bᵢ bⱼ = 0`, and in particular `M` has even rank `2m`.
Conversely a form with a symplectic basis is a perfect pairing, so over a principal ideal domain
the unimodular alternating forms are exactly those with a symplectic basis.

Over a field every nondegenerate form is unimodular, and this is the symplectic basis theorem
`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J`. Over `ℤ` nondegeneracy is weaker: the
form with matrix `[[0, 2], [-2, 0]]` on `ℤ²` is nondegenerate, but has no symplectic basis. The
integral case is the normal form of the intersection pairing on the first cohomology of a closed
oriented surface, which is unimodular by Poincaré duality, and of the Riemann form of a principal
polarization of a complex torus.

The proof is the unimodular case of the elementary divisor normal form
`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_fromBlocks_of_nondegenerate`. In a basis
`e₁, …, e_g, f₁, …, f_g` with `B (eᵢ, fᵢ) = dᵢ = -B (fᵢ, eᵢ)` and all other pairings zero, the
Gram matrix has determinant `(d₁ ⋯ d_g)²`, which is a unit for a perfect pairing
(`Module.Basis.isUnit_det_of_isPerfPair`). So every `dᵢ` is a unit, and `fᵢ, dᵢ⁻¹ eᵢ` is a
symplectic basis.

Over `ℤ` the determinant of the Gram matrix of a unimodular alternating form is `1` in every
basis, as the square of a unit; conversely a Gram determinant `1` makes the form unimodular.

## Main results

* `LinearMap.BilinForm.isPerfPair_of_toMatrix_eq_J`: a form with matrix `Matrix.J` in some basis
  is a perfect pairing, over any commutative ring.
* `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_of_isPerfPair`: **a unimodular alternating
  form on a finitely generated module over a principal ideal domain has a symplectic basis.**
* `LinearMap.BilinForm.IsAlt.isPerfPair_iff_exists_basis_toMatrix_eq_J`: over a principal ideal
  domain, an alternating form is unimodular exactly when it has a symplectic basis.
* `LinearMap.BilinForm.IsAlt.det_toMatrix_eq_one_of_isPerfPair`: the Gram matrix of a unimodular
  alternating form on a free `ℤ`-module of finite rank has determinant `1` in every basis.
* `LinearMap.BilinForm.IsAlt.isPerfPair_iff_det_toMatrix_eq_one`: an alternating form on a free
  `ℤ`-module of finite rank is unimodular exactly when its Gram determinant in a given basis is
  `1`.

## References

* G. Frobenius, *Theorie der linearen Formen mit ganzen Coefficienten*, J. Reine Angew. Math. 86
  (1879), 146–208.
* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302 (2004),
  Chapter 3 (the elementary divisors of an alternating form; principal polarizations).
-/

public section

open Matrix Module

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

/-- **A form with a symplectic basis is a perfect pairing**: if `B` has the standard symplectic
matrix `Matrix.J` in a finite basis, its adjoint `M → Hom(M, R)` is an isomorphism. -/
theorem isPerfPair_of_toMatrix_eq_J {l : Type*} [Fintype l] [DecidableEq l]
    {b : Basis (l ⊕ l) R M} (hb : BilinForm.toMatrix b B = Matrix.J l R) : B.IsPerfPair := by
  have h : IsUnit (BilinForm.toMatrix b B).det := by
    rw [hb]
    exact isUnit_det_J l R
  -- `BilinForm.toMatrix b` is by definition `LinearMap.toMatrix₂ b b`.
  exact b.isPerfPair_of_isUnit_det b B h

end CommRing

section PID

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] [Module.Finite R M] {B : BilinForm R M}

/-- **Symplectic basis theorem for unimodular forms.** An alternating bilinear form on a finitely
generated module over a principal ideal domain whose adjoint `M → Hom(M, R)` is an isomorphism has
a basis indexed by `Fin m ⊕ Fin m` in which its matrix is the standard symplectic matrix
`Matrix.J`. The module is free because it is isomorphic to its dual, hence torsion-free. -/
theorem IsAlt.exists_basis_toMatrix_eq_J_of_isPerfPair (hB : B.IsAlt) [hp : B.IsPerfPair] :
    ∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) R M), BilinForm.toMatrix b B = Matrix.J (Fin m) R := by
  have : IsReflexive R M := .of_isPerfPair B
  obtain ⟨g, b, d, -, -, hb⟩ :=
    hB.exists_basis_toMatrix_eq_fromBlocks_of_nondegenerate hp.nondegenerate
  -- The Gram determinant `(d₁ ⋯ d_g)²` of a perfect pairing is a unit, so every `dᵢ` is one.
  have hdet : IsUnit (BilinForm.toMatrix b B).det := b.isUnit_det_of_isPerfPair b B hp
  rw [hb, det_fromBlocks_zero₁₁_zero₂₂, det_neg, det_diagonal] at hdet
  have hu : ∀ i, IsUnit (d i) := fun i =>
    isUnit_of_dvd_unit (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) _)
      (isUnit_of_mul_isUnit_left hdet)
  have hbv : ∀ x y, B (b x) (b y) = fromBlocks 0 (diagonal d) (-diagonal d) 0 x y :=
    fun x y => by rw [← toMatrix_apply, hb]
  -- The basis `f₁, …, f_g, d₁⁻¹ e₁, …, d_g⁻¹ e_g` is symplectic.
  refine ⟨g, (b.unitsSMul (Sum.elim (fun i => (hu i).unit⁻¹) 1)).reindex (Equiv.sumComm _ _),
    Matrix.ext fun x y => ?_⟩
  simp only [toMatrix_apply, Basis.reindex_apply, Basis.unitsSMul_apply, Units.smul_def, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hbv]
  rcases x with x | x <;> rcases y with y | y <;> by_cases h : x = y <;>
    simp [h, Matrix.J, (hu y).val_inv_mul]

/-- **Unimodular alternating forms are those with a symplectic basis.** Over a principal ideal
domain, an alternating bilinear form on a finitely generated module is a perfect pairing exactly
when its matrix in some basis is the standard symplectic matrix `Matrix.J`. -/
theorem IsAlt.isPerfPair_iff_exists_basis_toMatrix_eq_J (hB : B.IsAlt) :
    B.IsPerfPair ↔
      ∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) R M), BilinForm.toMatrix b B = Matrix.J (Fin m) R :=
  ⟨fun _ => hB.exists_basis_toMatrix_eq_J_of_isPerfPair,
    fun ⟨_, _, hb⟩ => isPerfPair_of_toMatrix_eq_J hb⟩

end PID

section Int

variable {M : Type*} [AddCommGroup M] {B : BilinForm ℤ M} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Gram determinant of a unimodular integral alternating form is `1`**, in every basis. -/
theorem IsAlt.det_toMatrix_eq_one_of_isPerfPair (hB : B.IsAlt) [B.IsPerfPair] (c : Basis ι ℤ M) :
    (BilinForm.toMatrix c B).det = 1 := by
  have : Module.Finite ℤ M := .of_basis c
  obtain ⟨m, b, hb⟩ := hB.exists_basis_toMatrix_eq_J_of_isPerfPair
  -- `J = [[0, D], [-D, 0]]` with `D = diag(-1, …, -1)`.
  have hJ : BilinForm.toMatrix b B =
      fromBlocks 0 (diagonal fun _ => -1) (-diagonal fun _ => -1) 0 := by
    rw [hb]
    ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [Matrix.J, h]
  rw [det_toMatrix_eq_prod_sq_of_toMatrix_eq_fromBlocks hJ c]
  simp [← pow_mul]

/-- **An integral alternating form is unimodular exactly when its Gram determinant is `1`**, in
any basis. Since the determinant of an alternating integral form is a square, `-1` does not
occur. -/
theorem IsAlt.isPerfPair_iff_det_toMatrix_eq_one (hB : B.IsAlt) (c : Basis ι ℤ M) :
    B.IsPerfPair ↔ (BilinForm.toMatrix c B).det = 1 := by
  refine ⟨fun _ => hB.det_toMatrix_eq_one_of_isPerfPair c, fun h => ?_⟩
  have hu : IsUnit (BilinForm.toMatrix c B).det := by
    rw [h]
    exact isUnit_one
  -- `BilinForm.toMatrix c` is by definition `LinearMap.toMatrix₂ c c`.
  exact c.isPerfPair_of_isUnit_det c B hu

end Int

end LinearMap.BilinForm
