/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.BilinearForm.ElementaryDivisors
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Restrict
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Matrix.BilinearForm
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
Conversely a form with a symplectic basis is a perfect pairing
(`LinearMap.BilinForm.isPerfPair_of_toMatrix_eq_J`), so over a principal ideal domain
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

More generally, a family `v` indexed by `κ ⊕ κ` whose Gram matrix is `Matrix.J` extends to a
symplectic basis. Its span splits off orthogonally over any commutative ring
(`LinearMap.BilinForm.isCompl_span_range_orthogonal_of_apply_eq_J`), the orthogonal complement is
again unimodular, and a symplectic basis of the complement, adjoined to `v`, is one of `M`. This
is the integral form of Witt's extension theorem for hyperbolic families, through which the
symplectic group of a unimodular lattice acts transitively on its hyperbolic sequences of each
length.

Over `ℤ` the determinant of the Gram matrix of a unimodular alternating form is `1` in every
basis, as the square of a unit; conversely a Gram determinant `1` makes the form unimodular.

## Main results

* `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_of_isPerfPair`: **a unimodular alternating
  form on a finitely generated module over a principal ideal domain has a symplectic basis.**
* `LinearMap.BilinForm.IsAlt.isPerfPair_iff_exists_basis_toMatrix_eq_J`: over a principal ideal
  domain, an alternating form is unimodular exactly when it has a symplectic basis.
* `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_sumMap_inl_eq_of_isPerfPair`: over a
  principal ideal domain, every family with Gram matrix `Matrix.J`, such as a sequence of mutually
  orthogonal hyperbolic pairs, is part of a symplectic basis of a unimodular alternating form.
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
  have hdet := b.isUnit_det_of_isPerfPair b B hp
  rw [← toMatrix_eq_toMatrix₂, hb, det_fromBlocks_zero₁₁, det_neg, det_diagonal] at hdet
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

/-- **A symplectic family extends to a symplectic basis.** Let `B` be a unimodular alternating
form on a finitely generated module over a principal ideal domain, and let `v` be a family indexed
by `κ ⊕ κ` whose Gram matrix is the standard symplectic matrix `Matrix.J`, such as a hyperbolic
pair or a sequence of mutually orthogonal hyperbolic pairs. Then `v` is part of a symplectic
basis: there is a basis indexed by `(κ ⊕ Fin m) ⊕ (κ ⊕ Fin m)` in which the matrix of `B` is
`Matrix.J` and whose vector at `Sum.map inl inl x` is `v x`.

Over `ℤ` it says that every sequence of mutually orthogonal hyperbolic pairs in a unimodular
alternating lattice is part of a symplectic basis of the lattice. -/
theorem IsAlt.exists_basis_toMatrix_eq_J_sumMap_inl_eq_of_isPerfPair (hB : B.IsAlt)
    [hp : B.IsPerfPair]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {v : κ ⊕ κ → M}
    (hv : ∀ x y, B (v x) (v y) = Matrix.J κ R x y) :
    ∃ (m : ℕ) (b : Basis ((κ ⊕ Fin m) ⊕ (κ ⊕ Fin m)) R M),
      BilinForm.toMatrix b B = Matrix.J (κ ⊕ Fin m) R ∧ ∀ x, b (Sum.map .inl .inl x) = v x := by
  have hPZ := B.isCompl_span_range_orthogonal_of_apply_eq_J hv
  -- The orthogonal complement `Z` of the span of `v` is complementary to its own orthogonal
  -- complement, the span of `v`, so `B` restricts to a unimodular form on it.
  set Z := B.orthogonal (Submodule.span R (Set.range v))
  have hZ : IsCompl Z (B.orthogonal Z) := by
    rw [B.orthogonal_orthogonal_of_sup_eq_top hB.isRefl hp.nondegenerate.2 _ hPZ.sup_eq_top]
    exact hPZ.symm
  have := B.isPerfPair_restrict_of_isCompl_orthogonal Z hZ
  obtain ⟨m, c, hc⟩ := (hB.restrict Z).exists_basis_toMatrix_eq_J_of_isPerfPair
  have hc' (x y) : B (c x) (c y) = Matrix.J (Fin m) R x y := by
    rw [← hc, toMatrix_apply, restrict_apply, LinearMap.domRestrict_apply]
  obtain ⟨b, hb, hbd⟩ :=
    hB.isRefl.exists_basis_toMatrix_eq_J_of_basis_orthogonal_span_range hv c hc'
  exact ⟨m, b, hb, fun x => by rcases x with x | x <;> simp [hbd]⟩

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
  refine c.isPerfPair_of_isUnit_det c B ?_
  rw [← toMatrix_eq_toMatrix₂, h]
  exact isUnit_one

end Int

end LinearMap.BilinForm
