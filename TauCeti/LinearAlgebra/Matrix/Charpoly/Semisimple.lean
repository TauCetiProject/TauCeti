/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.Algebra.Group.Conj
public import TauCeti.LinearAlgebra.Charpoly.Semisimple
-- Non-public: the existence of a semisimple matrix with a given characteristic polynomial is
-- proved by multiplication by roots on a product of `AdjoinRoot`s.
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Radical.Basic
import TauCeti.LinearAlgebra.Charpoly.Pi

/-!
# Conjugacy of semisimple matrices

`Matrix.isConj_iff_charpoly_eq_of_isSemisimple` applies the semisimple endomorphism
classification to matrices. Its `Matrix.GeneralLinearGroup` version uses `IsConj.units_val_iff`.

Over a field, every monic polynomial `f` of degree `n` is the characteristic polynomial of a
semisimple `n × n` matrix (`Polynomial.Monic.exists_isSemisimple_charpoly_eq`): multiplication by
the tuple of roots on `∏ᵢ K[X]/(pᵢ)`, for the irreducible factors `pᵢ` of `f` counted with
multiplicity, is annihilated by the squarefree radical of `f`. With the classification, the
conjugacy classes of semisimple `n × n` matrices are therefore in bijection with the monic
polynomials of degree `n`.

## Main results

* `Matrix.isSemisimple_toLin'_iff_of_isConj`: semisimplicity is invariant under conjugation.
* `Matrix.isConj_iff_charpoly_eq_of_isSemisimple`,
  `Matrix.GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple`: semisimple matrices are
  conjugate exactly when their characteristic polynomials agree.
* `Polynomial.Monic.exists_isSemisimple_charpoly_eq`: every monic polynomial is the characteristic
  polynomial of a semisimple matrix.
-/

public section

namespace Matrix

/-- Conjugate square matrices have simultaneously semisimple associated endomorphisms. -/
theorem isSemisimple_toLin'_iff_of_isConj {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (h : IsConj A B) :
    Module.End.IsSemisimple A.toLin' ↔ Module.End.IsSemisimple B.toLin' := by
  obtain ⟨c, hc⟩ := h
  -- The linear equivalence `x ↦ c *ᵥ x` intertwines `A *ᵥ ·` and `B *ᵥ ·`.
  have he (v : n → R) : toLin'OfInv c.inv_mul c.mul_inv v = c *ᵥ v :=
    funext (toLin'OfInv_apply _ _ v)
  refine (toLin'OfInv c.inv_mul c.mul_inv).isSemisimple_iff _ _ (LinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, toLin'_apply', mulVecLin_apply,
    mulVec_mulVec, hc.eq]

/-- Two square matrices `A` and `B` over a field, with semisimple associated
endomorphisms, are conjugate by an invertible matrix exactly when their characteristic
polynomials agree. -/
theorem isConj_iff_charpoly_eq_of_isSemisimple {K n : Type*}
    [Field K] [Fintype n] [DecidableEq n] (A : Matrix n n K) {B : Matrix n n K}
    (hA : Module.End.IsSemisimple A.toLin') (hB : Module.End.IsSemisimple B.toLin') :
    IsConj A B ↔ A.charpoly = B.charpoly := by
  constructor
  · rintro ⟨P, hP⟩
    exact (Matrix.charpoly_eq_of_mul_eq_mul (Matrix.isUnits_det_units P).ne_zero hP.eq.symm).symm
  · intro h
    obtain ⟨e, he⟩ := (hA.exists_linearEquiv_comp_eq_iff_charpoly_eq hB).2
      (by simpa only [toLin'_apply', charpoly_mulVecLin] using h)
    let E : Matrix n n K ≃ₐ[K] Module.End K (n → K) := toLinAlgEquiv'
    have hc : IsConj (E A) (E B) := by
      refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, LinearMap.ext fun x ↦ ?_⟩
      simpa only [E, mul_apply_eq_comp, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv,
        toLinAlgEquiv'_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        toLin'_apply', mulVecLin_apply] using LinearMap.congr_fun he x
    exact E.toMulEquiv.isConj_apply_iff.mp hc

/-- Two invertible matrices with semisimple endomorphisms are conjugate in the general
linear group exactly when their underlying matrices have equal characteristic polynomials. -/
theorem GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple {K n : Type*}
    [Field K] [Fintype n] [DecidableEq n] (A : GeneralLinearGroup n K) {B : GeneralLinearGroup n K}
    (hA : Module.End.IsSemisimple A.val.toLin') (hB : Module.End.IsSemisimple B.val.toLin') :
    IsConj A B ↔ A.val.charpoly = B.val.charpoly :=
  IsConj.units_val_iff.symm.trans (A.val.isConj_iff_charpoly_eq_of_isSemisimple hA hB)

end Matrix

namespace Polynomial

/-- Over a field, every monic polynomial of degree `n` is the characteristic polynomial of a
semisimple `n × n` matrix. -/
theorem Monic.exists_isSemisimple_charpoly_eq {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = Fintype.card ι) :
    ∃ A : Matrix ι ι K, Module.End.IsSemisimple A.toLin' ∧ A.charpoly = f := by
  classical
  -- The monic irreducible factors of `f`, with multiplicity, listed as a family `p`.
  set l := (UniqueFactorizationMonoid.normalizedFactors f).toList
  let p : Fin l.length → K[X] := fun i ↦ l[i]
  have hmem (i) : p i ∈ UniqueFactorizationMonoid.normalizedFactors f :=
    Multiset.mem_toList.mp (List.getElem_mem _)
  have hirr (i) : Irreducible (p i) :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (hmem i)
  have hmonic (i) : (p i).Monic := by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor _ (hmem i)]
    exact monic_normalize (hirr i).ne_zero
  have hprod : ∏ i, p i = f := by
    rw [show ∏ i, p i = l.prod from Fin.prod_univ_getElem l, Multiset.prod_toList,
      UniqueFactorizationMonoid.prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]
  -- Multiplication `T` by the tuple of roots on `∏ᵢ K[X]/(pᵢ)` has characteristic polynomial `f`.
  have : ∀ i, Module.Finite K (AdjoinRoot (p i)) := fun i ↦
    (AdjoinRoot.powerBasis (hmonic i).ne_zero).finite
  let T := Algebra.lmul K (∀ i, AdjoinRoot (p i)) fun i ↦ AdjoinRoot.root (p i)
  have hT : T.charpoly = f := by
    rw [Algebra.charpoly_lmul_pi, ← hprod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.charpoly_toMatrix _ (AdjoinRoot.powerBasis (hmonic i).ne_zero).basis,
      ← Algebra.leftMulMatrix_apply, ← AdjoinRoot.powerBasis_gen (hmonic i).ne_zero,
      charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen_of_monic (hmonic i)]
  -- `T` is a root of the squarefree radical of `f`, which every `pᵢ` divides.
  have hTs : T.IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (UniqueFactorizationMonoid.squarefree_radical (a := f)) ?_
    rw [aeval_algHom_apply, map_eq_zero_iff _ (Algebra.lmul_injective (R := K))]
    funext i
    rw [aeval_pi, AlgHom.pi_apply, AdjoinRoot.aeval_eq, Pi.zero_apply, AdjoinRoot.mk_eq_zero,
      UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible (hirr i) hf.ne_zero, ← hprod]
    exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  -- Transport `T` to a matrix along a basis indexed by `ι`.
  have hdim : Module.finrank K (∀ i, AdjoinRoot (p i)) = Fintype.card ι := by
    rw [← LinearMap.charpoly_natDegree, hT, hdeg]
  let b := (Module.finBasisOfFinrankEq K _ hdim).reindex (Fintype.equivFin ι).symm
  refine ⟨LinearMap.toMatrix b b T, ?_, by rw [LinearMap.charpoly_toMatrix, hT]⟩
  refine (b.equivFun.isSemisimple_iff T _ ?_).mp hTs
  ext x
  simp [LinearMap.toMatrix_mulVec_repr]

end Polynomial
