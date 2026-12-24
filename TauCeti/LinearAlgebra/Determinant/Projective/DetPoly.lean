/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Polynomial
public import TauCeti.LinearAlgebra.Charpoly.Projective
import TauCeti.LinearAlgebra.Determinant.ConstantRank
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The determinant polynomial of a family of endomorphisms of a projective module

Let `M` be a finite projective module over a commutative ring `R` and let `φ k`, `k : κ`, be a
finite family of endomorphisms of `M`. The **determinant polynomial**
`LinearMap.projectiveDetPoly φ` is the determinant `LinearMap.projectiveDet` of the generic
combination `∑ k, X k • φ k`, acting on `MvPolynomial κ R ⊗[R] M`. For a free module and the family
of the values of a linear map `L → End M` on a basis of `L` it is `LinearMap.detPoly`
(`LinearMap.projectiveDetPoly_comp_basis`); in general its image over every algebra over which `M`
becomes free is the determinant polynomial of the free module obtained there
(`LinearMap.projectiveDetPoly_baseChange`). It is therefore the polynomial `Det_{O|M}` of a finite
locally free module `M` with an action of an order `O`, glued from local trivializations.

## Main definitions

* `LinearMap.projectiveDetPoly φ`: the determinant polynomial of `φ`.

## Main results

* `LinearMap.aeval_projectiveDetPoly`: in any commutative `R`-algebra `A` its value at `c : κ → A`
  is the determinant of `∑ k, c k • φ k` on `A ⊗[R] M`.
* `LinearMap.projectiveDetPoly_baseChange`: it commutes with base change.
* `LinearMap.projectiveDetPoly_congr`: families intertwined by a linear equivalence have the same
  determinant polynomial.
* `LinearMap.projectiveDetPoly_sum_smul`: passing to linear combinations of the family
  substitutes linear forms for the variables, so the determinant polynomials of two families with
  the same span determine each other.
* `LinearMap.projectiveDetPoly_smul_one`: scalars `c k` acting on a module of constant rank `d`
  have determinant polynomial `(∑ k, c k X k) ^ d`.
* `LinearMap.aeval_projectiveDetPoly_eq_projectiveCharpolyRev`: if a combination of the family is
  the identity, the determinant polynomial determines the characteristic polynomial of every
  combination of the family.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §5, pp. 389–390.
* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), Definition 1.1.2.17, p. 19.
-/

public section

open Module MvPolynomial TensorProduct

namespace LinearMap

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [Fintype κ]

/-- The **determinant polynomial** of a finite family `φ` of endomorphisms of a finite projective
module: the determinant of the generic combination `∑ k, X k • φ k` of the family. -/
noncomputable def projectiveDetPoly (φ : κ → Module.End R M) : MvPolynomial κ R :=
  projectiveDet (∑ k, (X k : MvPolynomial κ R) • (φ k).baseChange (MvPolynomial κ R))

theorem projectiveDetPoly_def (φ : κ → Module.End R M) :
    projectiveDetPoly φ =
      projectiveDet (∑ k, (X k : MvPolynomial κ R) • (φ k).baseChange (MvPolynomial κ R)) :=
  (rfl)

/-- **Evaluation in an algebra.** In a commutative `R`-algebra `A`, the determinant polynomial
evaluates at `c : κ → A` to the determinant of `∑ k, c k • φ k` acting on `A ⊗[R] M`. -/
theorem aeval_projectiveDetPoly (A : Type*) [CommRing A] [Algebra R A] (φ : κ → Module.End R M)
    (c : κ → A) :
    aeval c (projectiveDetPoly φ) = projectiveDet (∑ k, c k • (φ k).baseChange A) := by
  -- `A` is an algebra over the polynomial ring through the evaluation at `c`
  algebraize [(aeval c : MvPolynomial κ R →ₐ[R] A).toRingHom]
  have hc (p : MvPolynomial κ R) : algebraMap (MvPolynomial κ R) A p = aeval c p := rfl
  have : IsScalarTower R (MvPolynomial κ R) A := .of_algebraMap_eq fun r ↦ by simp [hc]
  let e := AlgebraTensorModule.cancelBaseChange R (MvPolynomial κ R) A A M
  rw [← hc, projectiveDetPoly_def, ← projectiveDet_baseChange, ← projectiveDet_conj _ e]
  congr 1
  ext m
  simp [e, smul_tmul', ← algebraMap_smul A (X _ : MvPolynomial κ R), hc]

/-- The determinant polynomial evaluates at `c : κ → R` to the determinant of `∑ k, c k • φ k`. -/
@[simp]
theorem eval_projectiveDetPoly (φ : κ → Module.End R M) (c : κ → R) :
    eval c (projectiveDetPoly φ) = projectiveDet (∑ k, c k • φ k) := by
  rw [← aeval_eq_eval, aeval_projectiveDetPoly,
    ← projectiveDet_conj (∑ k, c k • φ k) (TensorProduct.lid R M).symm]
  congr 1
  ext m
  simp

/-- **Compatibility with the free case.** For a linear map `ψ : L → End M` into the endomorphisms
of a finite free module and a basis `b` of `L`, the determinant polynomial of the family `ψ (b k)`
is `LinearMap.detPoly ψ b`. -/
theorem projectiveDetPoly_comp_basis {L : Type*} [AddCommGroup L] [Module R L] [Module.Free R M]
    [DecidableEq κ] (ψ : L →ₗ[R] Module.End R M) (b : Basis κ R L) :
    projectiveDetPoly (fun k ↦ ψ (b k)) = detPoly ψ b := by
  rw [projectiveDetPoly_def, projectiveDet_eq_det, detPoly_eq_det_sum_X_smul]

/-- **Invariance under isomorphism.** Families of endomorphisms intertwined by a linear equivalence
have the same determinant polynomial. -/
theorem projectiveDetPoly_congr {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] {φ : κ → Module.End R M} {ψ : κ → Module.End R N} (e : M ≃ₗ[R] N)
    (h : ∀ k x, e (φ k x) = ψ k (e x)) : projectiveDetPoly φ = projectiveDetPoly ψ := by
  rw [projectiveDetPoly_def, projectiveDetPoly_def,
    ← projectiveDet_conj _ (e.baseChange R (MvPolynomial κ R) M N)]
  congr 1
  ext m
  simp [h]

/-- **Base change.** The determinant polynomial of the base change of a family to a commutative
`R`-algebra `A` is the image of its determinant polynomial. -/
@[simp]
theorem projectiveDetPoly_baseChange (A : Type*) [CommRing A] [Algebra R A]
    (φ : κ → Module.End R M) :
    projectiveDetPoly (fun k ↦ (φ k).baseChange A) =
      MvPolynomial.map (algebraMap R A) (projectiveDetPoly φ) := by
  let e := AlgebraTensorModule.cancelBaseChange R A (MvPolynomial κ A) (MvPolynomial κ A) M
  have hmap (p : MvPolynomial κ R) :
      MvPolynomial.map (algebraMap R A) p = aeval (X : κ → MvPolynomial κ A) p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p k hp => rw [map_mul, map_mul, hp, map_X, aeval_X]
  rw [hmap, aeval_projectiveDetPoly, projectiveDetPoly_def, ← projectiveDet_conj _ e]
  congr 1
  ext m
  simp [e]

/-- **Linear combinations substitute linear forms.** The determinant polynomial of the family
`j ↦ ∑ k, a j k • φ k` is obtained from that of `φ` by substituting `∑ j, a j k X j` for `X k`. -/
theorem projectiveDetPoly_sum_smul {κ' : Type*} [Fintype κ'] (a : κ' → κ → R)
    (φ : κ → Module.End R M) :
    projectiveDetPoly (fun j ↦ ∑ k, a j k • φ k) =
      aeval (fun k ↦ ∑ j, C (a j k) * X j : κ → MvPolynomial κ' R) (projectiveDetPoly φ) := by
  rw [aeval_projectiveDetPoly, projectiveDetPoly_def]
  congr 1
  simp_rw [baseChange_sum, baseChange_smul, Finset.sum_smul, Finset.smul_sum, ← smul_eq_C_mul,
    smul_assoc, smul_comm (X _ : MvPolynomial κ' R)]
  exact Finset.sum_comm

/-- **Scalar families.** If `φ k` is multiplication by `c k` on a module of constant rank `d`, the
determinant polynomial is the `d`-th power of the linear form `∑ k, c k X k`. -/
theorem projectiveDetPoly_smul_one {d : ℕ} (hd : ∀ p, rankAtStalk (R := R) M p = d) (c : κ → R) :
    projectiveDetPoly (fun k ↦ c k • (1 : Module.End R M)) = (∑ k, C (c k) * X k) ^ d := by
  rw [projectiveDetPoly_def, ← projectiveDet_smul_id (R := MvPolynomial κ R)
    (M := MvPolynomial κ R ⊗[R] M) (fun p ↦ (rankAtStalk_baseChange p).trans (hd _))]
  congr 1
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext m
  simp [smul_tmul', ← smul_eq_C_mul]

/-- **The characteristic polynomial from the determinant polynomial.** If the combination
`∑ k, u k • φ k` is the identity, then the reversed characteristic polynomial `det (1 - X f)` of
`f = ∑ k, c k • φ k` is the value of the determinant polynomial at the coefficients
`u k - c k X`. -/
theorem aeval_projectiveDetPoly_eq_projectiveCharpolyRev {φ : κ → Module.End R M} {u : κ → R}
    (hu : ∑ k, u k • φ k = 1) (c : κ → R) :
    aeval (fun k ↦ Polynomial.C (u k) - Polynomial.C (c k) * Polynomial.X) (projectiveDetPoly φ) =
      projectiveCharpolyRev (∑ k, c k • φ k) := by
  rw [aeval_projectiveDetPoly, projectiveCharpolyRev_def]
  congr 1
  have h (a : R) (f : Module.End R M) :
      (a • f).baseChange (Polynomial R) = Polynomial.C a • f.baseChange (Polynomial R) := by
    rw [baseChange_smul, ← Polynomial.algebraMap_eq, algebraMap_smul]
  rw [← baseChange_one R, ← hu]
  simp_rw [baseChange_sum, h, Finset.smul_sum, smul_smul]
  refine LinearMap.ext fun x ↦ ?_
  simp [sub_smul, mul_comm Polynomial.X]

end LinearMap
