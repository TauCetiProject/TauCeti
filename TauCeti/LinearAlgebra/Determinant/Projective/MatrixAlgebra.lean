/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import TauCeti.LinearAlgebra.Determinant.Projective.DetPoly

import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.LinearAlgebra.Determinant.Projective.Operations
import TauCeti.LinearAlgebra.Determinant.Projective.TensorProduct
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic

/-!
# The determinant polynomial of a module over a product of matrix algebras

Let `S = ∏ i, M_{m i}(R)` be a finite product of matrix algebras over a commutative ring `R`, of
sizes `m i` which may differ. By Morita equivalence, if no `m i` is empty, every `S ⊗[R] A`-module,
for an `R`-algebra `A`, is of the form `∏ i, Q i ^ m i` for `A`-modules `Q i`, on which a family `x`
of matrices acts by
`(x v) i a = ∑ b, x i a b • v i b`. In this file the modules `Q i` are finite projective, and we
compute the determinant polynomial (`LinearMap.projectiveDetPoly`) of the action of a finite family
`ρ k` of elements of `S`: if `Q i` has constant rank `d i`, it is the image in `A` of

`∏ i, det (∑ k, X k • ρ k i) ^ d i`.

If the family spans `S`, the converse holds: the determinant polynomial has this value only if
`Q i` has constant rank `d i` for all `i`. So for a split semisimple algebra the determinant
condition of Kottwitz on a module is a condition on the ranks of its isotypic components. It is not
enough that the family generate `S` as an algebra: the single element `(1, 0)` of `S = R × R` has
the determinant polynomial `X ^ d 0 * 0 ^ d 1`, which is zero as soon as `d 1` is positive.

## Main results

* `LinearMap.projectiveDet_lsmul_matrix`: the determinant of a matrix acting on `Q ^ m`.
* `LinearMap.projectiveDetPoly_lsmul_pi_matrix`: the determinant polynomial of a family of elements
  of `∏ i, M_{m i}(R)` acting on `∏ i, Q i ^ m i`.
* `LinearMap.projectiveDetPoly_eq_prod_of_linearEquiv_pi_matrix`: the determinant polynomial of a
  family which acts in some coordinates on a module as elements of `∏ i, M_{m i}(R)`.
* `LinearMap.projectiveDetPoly_lsmul_pi_matrix_eq_iff`: for a spanning family it determines the
  ranks of the `Q i`.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §5, pp. 389–390.
* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, London Math. Soc.
  Monographs 36 (2013), §1.1.2.
-/

public section

open Module MvPolynomial TensorProduct
open scoped Matrix.Module

namespace LinearMap

variable {A : Type*} [CommRing A]

/-- **The determinant of a matrix acting on `Q ^ m`** is the `d`-th power of the determinant of the
matrix when `Q` is a finite projective module of constant rank `d`. -/
theorem projectiveDet_lsmul_matrix {m Q : Type*} [Fintype m] [DecidableEq m] [AddCommGroup Q]
    [Module A Q] [Module.Finite A Q] [Module.Projective A Q] {d : ℕ}
    (hd : ∀ p, rankAtStalk (R := A) Q p = d) (B : Matrix m m A) :
    projectiveDet (Algebra.lsmul A A (m → Q) B) = B.det ^ d := by
  have h : (Algebra.lsmul A A (m → Q) B : Module.End A (m → Q)) =
      (TensorProduct.piScalarRight A A Q m).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (Matrix.toLin' B) ∘ₗ
          (TensorProduct.piScalarRight A A Q m).symm.toLinearMap := by
    rw [← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm]
    refine TensorProduct.ext' fun q v ↦ funext fun i ↦ ?_
    simp [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]
  rw [h, projectiveDet_conj, projectiveDet_tensorProductMap hd (n := Fintype.card m)
    (fun p ↦ by
      have := p.nontrivial
      simp [rankAtStalk_eq_finrank_of_free]), projectiveDet_id, one_pow, one_mul,
    projectiveDet_eq_det, Matrix.toLin'_apply', Matrix.det_mulVecLin]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module A (Q i)]
  [∀ i, Module.Finite A (Q i)] [∀ i, Module.Projective A (Q i)]

/-- The determinant of a family of matrices `B i` acting on `∏ i, Q i ^ m i`, for finite
projective modules `Q i` of constant ranks `d i`, is `∏ i, det (B i) ^ d i`. -/
theorem projectiveDet_lsmul_pi_matrix {d : ι → ℕ}
    (hd : ∀ i p, rankAtStalk (R := A) (Q i) p = d i) (B : ∀ i, Matrix (m i) (m i) A) :
    projectiveDet (Algebra.lsmul A A (∀ i, m i → Q i) B) = ∏ i, (B i).det ^ d i := by
  have h : (Algebra.lsmul A A (∀ i, m i → Q i) B : Module.End A (∀ i, m i → Q i)) =
      piMap fun i ↦ Algebra.lsmul A A (m i → Q i) (B i) :=
    LinearMap.ext fun x ↦ funext fun i ↦ by
      simp only [Algebra.lsmul_coe, Pi.smul_apply', coe_piMap, Pi.map_apply]
  rw [h, projectiveDet_piMap]
  exact Finset.prod_congr rfl fun i _ ↦ projectiveDet_lsmul_matrix (hd i) (B i)

/-- The determinant of a linear combination `∑ k, c k • ρ k` of families of matrices, with
coefficients in an algebra `S` over `A`, acting on the extension of scalars to `S` of
`∏ i, Q i ^ m i`. The modules `Q i` need to have constant rank only over `S`. -/
theorem projectiveDet_sum_smul_baseChange_lsmul_pi_matrix (S : Type*) [CommRing S] [Algebra A S]
    {d : ι → ℕ} (hd : ∀ i p, rankAtStalk (R := S) (S ⊗[A] Q i) p = d i)
    (ρ : κ → ∀ i, Matrix (m i) (m i) A) (c : κ → S) :
    projectiveDet (∑ k, c k • (Algebra.lsmul A A (∀ i, m i → Q i) (ρ k)).baseChange S) =
      ∏ i, (∑ k, c k • (ρ k i).map (algebraMap A S)).det ^ d i := by
  classical
  let e : S ⊗[A] (∀ i, m i → Q i) ≃ₗ[S] ∀ i, m i → S ⊗[A] Q i :=
    (piRight A S S fun i ↦ m i → Q i).trans
      (LinearEquiv.piCongrRight fun i ↦ piRight A S S fun _ ↦ Q i)
  have he (x : S) (v : ∀ i, m i → Q i) : e (x ⊗ₜ v) = fun i a ↦ x ⊗ₜ v i a := by
    ext i a
    simp [e]
  rw [← projectiveDet_lsmul_pi_matrix hd (fun i ↦ ∑ k, c k • (ρ k i).map (algebraMap A S)),
    ← projectiveDet_conj _ e]
  congr 1
  rw [← LinearMap.comp_assoc, LinearEquiv.comp_toLinearMap_symm_eq]
  refine AlgebraTensorModule.ext fun x v ↦ ?_
  ext i a
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    LinearEquiv.coe_toLinearMap, baseChange_tmul, he, Algebra.lsmul_coe, Finset.sum_apply,
    Pi.smul_apply, Pi.smul_apply', Matrix.Module.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.map_apply, Finset.sum_smul, tmul_sum, Finset.smul_sum, smul_eq_mul, mul_smul,
    algebraMap_smul, tmul_smul]
  exact Finset.sum_comm

variable {R : Type*} [CommRing R] [Algebra R A] (ρ : κ → ∀ i, Matrix (m i) (m i) R)

/-- **The determinant polynomial of a module over a product of matrix algebras.** Let `ρ k` be a
finite family of elements of `∏ i, M_{m i}(R)`, acting on `∏ i, Q i ^ m i` for finite projective
modules `Q i` of constant ranks `d i` over an `R`-algebra `A`. Its determinant polynomial is the
image of the polynomial `∏ i, det (∑ k, X k • ρ k i) ^ d i` over `R`. -/
theorem projectiveDetPoly_lsmul_pi_matrix {d : ι → ℕ}
    (hd : ∀ i p, rankAtStalk (R := A) (Q i) p = d i) :
    projectiveDetPoly (fun k ↦ Algebra.lsmul A A (∀ i, m i → Q i)
        fun i ↦ (ρ k i).map (algebraMap R A)) =
      MvPolynomial.map (algebraMap R A)
        (∏ i, (∑ k, (X k : MvPolynomial κ R) • (ρ k i).map C).det ^ d i) := by
  rw [projectiveDetPoly_def]
  refine (projectiveDet_sum_smul_baseChange_lsmul_pi_matrix (MvPolynomial κ A)
    (fun i p ↦ (rankAtStalk_baseChange p).trans (hd i _)) _ X).trans ?_
  simp only [map_prod, map_pow, RingHom.map_det]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  ext1 a b
  simp [Matrix.sum_apply]

/-- **The determinant polynomial in coordinates.** Let `N` be a module with coordinates
`∏ i, (R ^ d i) ^ m i` in which the family `φ` acts as elements `ρ k` of `∏ i, M_{m i}(R)`. The
determinant polynomial of `φ` is `∏ i, det (∑ k, X k • ρ k i) ^ d i`. -/
theorem projectiveDetPoly_eq_prod_of_linearEquiv_pi_matrix {R N ι κ : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N] [Fintype ι]
    [Fintype κ] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {d : ι → ℕ}
    (E : N ≃ₗ[R] ∀ i, m i → Fin (d i) → R) {φ : κ → Module.End R N}
    {ρ : κ → ∀ i, Matrix (m i) (m i) R} (h : ∀ k x, E (φ k x) = ρ k • E x) :
    projectiveDetPoly φ =
      ∏ i, (∑ k, (X k : MvPolynomial κ R) • (ρ k i).map C).det ^ d i := by
  have hd (i : ι) (p : PrimeSpectrum R) : Module.rankAtStalk (R := R) (Fin (d i) → R) p = d i := by
    have := p.nontrivial
    simp [Module.rankAtStalk_eq_finrank_of_free]
  rw [projectiveDetPoly_congr E (ψ := fun k ↦ Algebra.lsmul R R (∀ i, m i → Fin (d i) → R) (ρ k)) h]
  have h' := projectiveDetPoly_lsmul_pi_matrix ρ hd
  simp only [Algebra.algebraMap_self, MvPolynomial.map_id, RingHom.coe_id, Matrix.map_id] at h'
  exact h'

/-- **The determinant condition prescribes ranks.** Let the finite family `ρ` span
`∏ i, M_{m i}(R)`, with all `m i` nonempty. The determinant polynomial of its action on
`∏ i, Q i ^ m i`, for finite projective modules `Q i` over an `R`-algebra `A`, is the image of
`∏ i, det (∑ k, X k • ρ k i) ^ d i` exactly when every `Q i` has constant rank `d i`. -/
theorem projectiveDetPoly_lsmul_pi_matrix_eq_iff [∀ i, Nonempty (m i)] {d : ι → ℕ}
    (hρ : Submodule.span R (Set.range ρ) = ⊤) :
    projectiveDetPoly (fun k ↦ Algebra.lsmul A A (∀ i, m i → Q i)
        fun i ↦ (ρ k i).map (algebraMap R A)) =
      MvPolynomial.map (algebraMap R A)
        (∏ i, (∑ k, (X k : MvPolynomial κ R) • (ρ k i).map C).det ^ d i) ↔
      ∀ i p, rankAtStalk (R := A) (Q i) p = d i := by
  classical
  refine ⟨fun h j p ↦ ?_, projectiveDetPoly_lsmul_pi_matrix ρ⟩
  let K := p.asIdeal.ResidueField
  have hr (i : ι) (q : PrimeSpectrum (Polynomial K)) :
      rankAtStalk (R := Polynomial K) (Polynomial K ⊗[A] Q i) q = rankAtStalk (Q i) p := by
    rw [rankAtStalk_baseChange]
    -- the point `q` of `Spec K[X]` lies over the only point of `Spec K`, hence over `p`
    refine congrArg _ (PrimeSpectrum.ext ?_)
    rw [PrimeSpectrum.comap_asIdeal, IsScalarTower.algebraMap_eq A K (Polynomial K),
      ← Ideal.comap_comap, Ideal.eq_bot_of_prime (q.asIdeal.comap (algebraMap K (Polynomial K))),
      ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
  -- a combination of the family that is `X` on the `j`th factor and `1` on the others
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
    (hρ ▸ Submodule.mem_top (x := 1))
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
    (hρ ▸ Submodule.mem_top (x := Pi.single j 1))
  let c (k : κ) : Polynomial K := algebraMap R _ (u k) + algebraMap R _ (v k) * (Polynomial.X - 1)
  have hsum (w : κ → R) (i : ι) :
      ∑ k, algebraMap R (Polynomial K) (w k) • (ρ k i).map (algebraMap R (Polynomial K)) =
        ((∑ k, w k • ρ k) i).map (algebraMap R (Polynomial K)) := by
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.map_sum_smul]
  have hc (i : ι) : (∑ k, c k • (ρ k i).map (algebraMap R (Polynomial K))) =
      (if i = j then Polynomial.X else 1 : Polynomial K) • 1 := by
    simp only [c, add_smul, mul_comm _ (Polynomial.X - 1 : Polynomial K), mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, hsum, hu, hv]
    rcases eq_or_ne i j with rfl | hij
    · rw [Pi.single_eq_same, Pi.one_apply, Matrix.map_one _ (map_zero _) (map_one _),
        ite_eq_left rfl, sub_smul, one_smul, add_sub_cancel]
    · rw [Pi.single_eq_of_ne hij, Pi.one_apply, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_zero _ (map_zero _), smul_zero, add_zero, ite_eq_right hij, one_smul]
  have h' := congrArg (aeval c) h
  have hmap (k : κ) (i : ι) : ((ρ k i).map (algebraMap R A)).map (algebraMap A (Polynomial K)) =
      (ρ k i).map (algebraMap R (Polynomial K)) := by
    rw [Matrix.map_map, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  rw [aeval_projectiveDetPoly, projectiveDet_sum_smul_baseChange_lsmul_pi_matrix _ hr,
    aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def] at h'
  simp only [map_prod, map_pow, Matrix.aeval_det_sum_X_smul_map_C, hmap, hc, Matrix.det_smul,
    Matrix.det_one, mul_one, ← pow_mul] at h'
  rw [Finset.prod_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp),
    Finset.prod_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp), ite_eq_left rfl] at h'
  simpa using congrArg Polynomial.natDegree h'

end LinearMap
