/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.PolynomialLaw.MatrixDet
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.LinearAlgebra.Matrix.Determinant.AlgebraEndomorphism
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.PolynomialLaw.Determinant
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Reduced norm by faithfully flat descent

The determinant of a matrix splitting over a faithfully flat algebra descends to a polynomial law
on the original algebra. The descended law is characterized by its determinant formula on matrix
splittings. It retains the degree and multiplicativity of the determinant, including over
nonreduced coefficient algebras.

The law is constructed by `TauCeti.GaloisModules.reducedNormLaw`. The theorem
`TauCeti.GaloisModules.existsUnique_reducedNormLaw_of_splitting` characterizes it by its
values after faithfully flat matrix splittings.

## References

* A. Grothendieck, *Le groupe de Brauer I : algèbres d'Azumaya et interprétations diverses*,
  Séminaire Bourbaki 290, Théorème 5.10 and §5.13.
-/

open Algebra.TensorProduct (includeLeft includeRight productMap productMap_left productMap_right)
open scoped TensorProduct

namespace TauCeti.GaloisModules

universe u

variable {A B S T : Type u} {R : Type*} [CommRing A] [Ring R] [Algebra A R]
  [CommRing B] [Algebra A B] [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]
  {d : ℕ}

private theorem splitDet_mem_range [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : S ⊗[A] R) :
    (e.baseChangeMatrix (includeRight : B →ₐ[A] S ⊗[A] B)
      ((includeLeft : S →ₐ[A] S ⊗[A] B).toLinearMap.rTensor R x)).det ∈
        Set.range (algebraMap S (S ⊗[A] B)) := by
  let C := S ⊗[A] B
  let i : S →ₐ[A] C := includeLeft
  let j : B →ₐ[A] C := includeRight
  let l : C →ₐ[S] C ⊗[S] C := includeLeft
  let r : C →ₐ[S] C ⊗[S] C := includeRight
  -- The two pullbacks agree on x, and their matrices differ by an algebra automorphism.
  have hlr : (l.restrictScalars A).comp i = (r.restrictScalars A).comp i := by
    ext s
    exact (l.commutes s).trans (r.commutes s).symm
  rw [← (Algebra.IsEffective.of_faithfullyFlat S C).eqLocus_includeLeft_includeRight,
    SetLike.mem_coe, RingHom.mem_eqLocus]
  have h : l (e.baseChangeMatrix j (i.toLinearMap.rTensor R x)).det =
      r (e.baseChangeMatrix j (i.toLinearMap.rTensor R x)).det := by
    rw [← AlgHom.restrictScalars_apply A l, ← AlgHom.restrictScalars_apply A r,
      e.map_det_baseChangeMatrix, e.map_det_baseChangeMatrix,
      ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
      ← AlgHom.comp_toLinearMap, ← AlgHom.comp_toLinearMap, hlr]
    exact e.det_baseChangeMatrix_eq _ e _ _
  exact h

private noncomputable def descendedDet [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : S ⊗[A] R) : S :=
  (splitDet_mem_range e x).choose

private theorem algebraMap_descendedDet [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : S ⊗[A] R) :
    algebraMap S (S ⊗[A] B) (descendedDet e x) =
      (e.baseChangeMatrix (includeRight : B →ₐ[A] S ⊗[A] B)
        ((includeLeft : S →ₐ[A] S ⊗[A] B).toLinearMap.rTensor R x)).det :=
  (splitDet_mem_range e x).choose_spec

private theorem map_descendedDet [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] T) (g : S →ₐ[A] T) (x : S ⊗[A] R) :
    g (descendedDet e x) = (e.baseChangeMatrix f (g.toLinearMap.rTensor R x)).det := by
  let p := productMap g f
  have hp := congrArg p (algebraMap_descendedDet e x)
  rw [e.map_det_baseChangeMatrix, ← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap,
    productMap_left, productMap_right] at hp
  simpa [p, Algebra.TensorProduct.algebraMap_apply] using hp

private theorem descendedDet_natural [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (g : S →ₐ[A] T) (x : S ⊗[A] R) :
    g (descendedDet e x) = descendedDet e (g.toLinearMap.rTensor R x) := by
  let i : T →ₐ[A] T ⊗[A] B := includeLeft
  let j : B →ₐ[A] T ⊗[A] B := includeRight
  apply FaithfulSMul.algebraMap_injective T (T ⊗[A] B)
  calc
    i (g (descendedDet e x)) =
        (e.baseChangeMatrix j ((i.comp g).toLinearMap.rTensor R x)).det :=
      map_descendedDet e j (i.comp g) x
    _ = i (descendedDet e (g.toLinearMap.rTensor R x)) := by
      rw [map_descendedDet e j i, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]

public section

/-- A degree-`d` reduced-norm law agrees with the determinant after every faithfully flat
splitting into `d × d` matrices. -/
def IsReducedNormLaw (d : ℕ) (N : PolynomialLaw A R A) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra A S] [Module.FaithfullyFlat A S]
    (e : S ⊗[A] R ≃ₐ[S] Matrix (Fin d) (Fin d) S) (x : S ⊗[A] R),
    Algebra.TensorProduct.rid A S S (N.toFun S x) = (e x).det

/-- The determinant formula on faithfully flat matrix splittings characterizes the reduced-norm
property. -/
theorem isReducedNormLaw_iff {N : PolynomialLaw A R A} :
    IsReducedNormLaw d N ↔
      ∀ (S : Type u) [CommRing S] [Algebra A S] [Module.FaithfullyFlat A S]
        (e : S ⊗[A] R ≃ₐ[S] Matrix (Fin d) (Fin d) S) (x : S ⊗[A] R),
        Algebra.TensorProduct.rid A S S (N.toFun S x) = (e x).det :=
  (Iff.rfl)

/-- The reduced norm of an algebra with a faithfully flat matrix splitting, as a polynomial law.
Its extension to any matrix splitting is the matrix determinant. -/
noncomputable def reducedNormLaw [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) : PolynomialLaw A R A where
  toFun' S _ _ x :=
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    (Algebra.TensorProduct.rid A S S).symm (descendedDet e x)
  isCompat' {S} _ _ {T} _ _ g := funext fun x ↦ by
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    let : CommRing T := (algebraMap A T).commSemiringToCommRing
    apply (Algebra.TensorProduct.rid A T T).injective
    simp only [Function.comp_apply, Algebra.TensorProduct.rid_symm_apply,
      LinearMap.rTensor_tmul, Algebra.TensorProduct.rid_tmul, one_smul,
      AlgHom.toLinearMap_apply]
    exact descendedDet_natural e g x

private theorem eq_of_includeLeft_rid (B : Type u) [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {V : Type u} [CommRing V] [Algebra A V] {x y : V ⊗[A] A}
    (h : (includeLeft : V →ₐ[A] V ⊗[A] B) (Algebra.TensorProduct.rid A V V x) =
      (includeLeft : V →ₐ[A] V ⊗[A] B) (Algebra.TensorProduct.rid A V V y)) : x = y :=
  (Algebra.TensorProduct.rid A V V).injective
    (FaithfulSMul.algebraMap_injective V (V ⊗[A] B) h)

private theorem map_rid_reducedNormLaw_toFun' [Module.FaithfullyFlat A B]
    {V : Type u} [CommSemiring V] [Algebra A V]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] T) (g : V →ₐ[A] T) (x : V ⊗[A] R) :
    g (Algebra.TensorProduct.rid A V V ((reducedNormLaw e).toFun' V x)) =
      (e.baseChangeMatrix f (g.toLinearMap.rTensor R x)).det := by
  let : CommRing V := (algebraMap A V).commSemiringToCommRing
  simpa only [reducedNormLaw, AlgEquiv.apply_symm_apply] using map_descendedDet e f g x

/-- After any matrix splitting of the same size, the descended law evaluates to the determinant.
The comparison splitting can be over an arbitrary commutative coefficient algebra. -/
theorem reducedNormLaw_toFun_eq_det [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (e' : S ⊗[A] R ≃ₐ[S] Matrix (Fin d) (Fin d) S) (x : S ⊗[A] R) :
    Algebra.TensorProduct.rid A S S ((reducedNormLaw e).toFun S x) = (e' x).det := by
  let i : S →ₐ[A] S ⊗[A] B := includeLeft
  let j : B →ₐ[A] S ⊗[A] B := includeRight
  apply FaithfulSMul.algebraMap_injective S (S ⊗[A] B)
  rw [← PolynomialLaw.toFun'_eq_toFun]
  calc
    i (Algebra.TensorProduct.rid A S S ((reducedNormLaw e).toFun' S x)) =
        (e.baseChangeMatrix j (i.toLinearMap.rTensor R x)).det :=
      map_rid_reducedNormLaw_toFun' e j i x
    _ = (e'.baseChangeMatrix (i.comp (AlgHom.id A S)) (i.toLinearMap.rTensor R x)).det :=
      e.det_baseChangeMatrix_eq j e' _ _
    _ = i (e' x).det := by rw [← e'.map_det_baseChangeMatrix, e'.baseChangeMatrix_id]

/-- The law descended from a faithfully flat matrix splitting has the reduced-norm property. -/
theorem isReducedNormLaw_reducedNormLaw [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) : IsReducedNormLaw d (reducedNormLaw e) :=
  isReducedNormLaw_iff.mpr fun _ _ _ _ e' x ↦ reducedNormLaw_toFun_eq_det e e' x

/-- After a faithfully flat splitting, the ground value of a reduced-norm law is the
determinant of the image of the original element. -/
theorem IsReducedNormLaw.algebraMap_ground_eq_det {N : PolynomialLaw A R A}
    (hN : IsReducedNormLaw d N) [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : R) :
    algebraMap A B (N.ground x) = (e (1 ⊗ₜ[A] x)).det := by
  rw [← N.rid_toFun_one_tmul]
  exact (isReducedNormLaw_iff.mp hN) B e _

/-- The ground value of the descended law maps to the determinant under its splitting. -/
theorem algebraMap_reducedNormLaw_ground_eq_det [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : R) :
    algebraMap A B ((reducedNormLaw e).ground x) = (e (1 ⊗ₜ[A] x)).det :=
  (isReducedNormLaw_reducedNormLaw e).algebraMap_ground_eq_det e x

/-- A faithfully flat matrix splitting determines the reduced-norm polynomial law uniquely. -/
theorem IsReducedNormLaw.eq {N P : PolynomialLaw A R A} (hN : IsReducedNormLaw d N)
    (hP : IsReducedNormLaw d P) [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) : N = P := by
  ext V _ _ x
  -- Lift to polynomial coefficients so that the comparison splitting is faithfully flat over A.
  obtain ⟨n, ψ, y, rfl⟩ := PolynomialLaw.exists_lift x
  rw [← PolynomialLaw.isCompat_apply', ← PolynomialLaw.isCompat_apply']
  congr 1
  let W := MvPolynomial (Fin n) A
  let : Module.FaithfullyFlat A W :=
    Module.FaithfullyFlat.of_linearEquiv A _ (MvPolynomial.basisMonomials (Fin n) A).repr
  let : Module.FaithfullyFlat A (W ⊗[A] B) := Module.FaithfullyFlat.trans A W _
  let i : W →ₐ[A] W ⊗[A] B := includeLeft
  let j : B →ₐ[A] W ⊗[A] B := includeRight
  let eW := e.baseChangeMatrix j
  apply eq_of_includeLeft_rid B
  -- apply_tensorProduct_rid uses the A-algebra version of rid, with the same underlying map.
  change i (Algebra.TensorProduct.rid A A W _) = i (Algebra.TensorProduct.rid A A W _)
  rw [i.apply_tensorProduct_rid, i.apply_tensorProduct_rid,
    PolynomialLaw.isCompat_apply', PolynomialLaw.isCompat_apply',
    PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun]
  exact ((isReducedNormLaw_iff.mp hN) _ eW _).trans ((isReducedNormLaw_iff.mp hP) _ eW _).symm

/-- The descended law is independent of the faithfully flat splitting of a given size. -/
theorem reducedNormLaw_eq [Module.FaithfullyFlat A B] [Module.FaithfullyFlat A S]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (e' : S ⊗[A] R ≃ₐ[S] Matrix (Fin d) (Fin d) S) :
    reducedNormLaw e = reducedNormLaw e' :=
  (isReducedNormLaw_reducedNormLaw e).eq (isReducedNormLaw_reducedNormLaw e') e

/-- If a faithfully flat matrix splitting exists, there is exactly one reduced-norm law. -/
theorem existsUnique_reducedNormLaw_of_splitting [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) :
    ∃! N : PolynomialLaw A R A, IsReducedNormLaw d N :=
  ⟨reducedNormLaw e, isReducedNormLaw_reducedNormLaw e,
    fun _ h ↦ h.eq (isReducedNormLaw_reducedNormLaw e) e⟩

/-- The reduced norm is homogeneous of the matrix size of the splitting. -/
theorem isHomogeneousOfDegree_reducedNormLaw [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) :
    (reducedNormLaw e).IsHomogeneousOfDegree d := by
  rw [PolynomialLaw.isHomogeneousOfDegree_iff]
  intro V _ _ s x
  let : CommRing V := (algebraMap A V).commSemiringToCommRing
  apply eq_of_includeLeft_rid B
  simp only [map_smul, smul_eq_mul, map_mul, map_pow,
    map_rid_reducedNormLaw_toFun' e (includeRight : B →ₐ[A] V ⊗[A] B),
    AlgHom.rTensor_toLinearMap_apply_smul, Matrix.det_smul, Fintype.card_fin]

/-- The reduced norm sends `1` to `1` and preserves products after scalar extension. -/
theorem isMultiplicative_reducedNormLaw [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) :
    (reducedNormLaw e).IsMultiplicative where
  toFun'_one V _ _ := by
    let : CommRing V := (algebraMap A V).commSemiringToCommRing
    apply eq_of_includeLeft_rid B
    simp only [map_rid_reducedNormLaw_toFun' e (includeRight : B →ₐ[A] V ⊗[A] B),
      AlgHom.rTensor_toLinearMap_apply, map_one, Matrix.det_one]
  toFun'_mul {V} _ _ x y := by
    let : CommRing V := (algebraMap A V).commSemiringToCommRing
    apply eq_of_includeLeft_rid B
    simp only [map_mul, map_rid_reducedNormLaw_toFun' e (includeRight : B →ₐ[A] V ⊗[A] B),
      AlgHom.rTensor_toLinearMap_apply, Matrix.det_mul]

/-- A reduced-norm law is homogeneous of the degree of any faithfully flat splitting. -/
theorem IsReducedNormLaw.isHomogeneousOfDegree {N : PolynomialLaw A R A}
    (hN : IsReducedNormLaw d N) [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) : N.IsHomogeneousOfDegree d := by
  rw [hN.eq (isReducedNormLaw_reducedNormLaw e) e]
  exact isHomogeneousOfDegree_reducedNormLaw e

/-- A reduced-norm law is multiplicative when a faithfully flat splitting exists. -/
theorem IsReducedNormLaw.isMultiplicative {N : PolynomialLaw A R A}
    (hN : IsReducedNormLaw d N) [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) : N.IsMultiplicative := by
  rw [hN.eq (isReducedNormLaw_reducedNormLaw e) e]
  exact isMultiplicative_reducedNormLaw e

/-- A reduced-norm law raises central scalars to the power given by the splitting degree. -/
theorem IsReducedNormLaw.ground_algebraMap {N : PolynomialLaw A R A}
    (hN : IsReducedNormLaw d N) [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (a : A) :
    N.ground (algebraMap A R a) = a ^ d := by
  let D : Determinant A R d := ⟨N, hN.isHomogeneousOfDegree e, hN.isMultiplicative e⟩
  simpa only [← D.ground_toLaw] using D.map_algebraMap a

/-- On central scalars the reduced norm is the degree-`d` power map. -/
@[simp]
theorem reducedNormLaw_ground_algebraMap [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (a : A) :
    (reducedNormLaw e).ground (algebraMap A R a) = a ^ d :=
  (isReducedNormLaw_reducedNormLaw e).ground_algebraMap e a

/-- The determinant law on a matrix algebra has the reduced-norm property. -/
theorem isReducedNormLaw_det (A : Type u) [CommRing A] (d : ℕ) :
    IsReducedNormLaw d (PolynomialLaw.det (Fin d) A) := by
  rw [isReducedNormLaw_iff]
  intro S _ _ _ e x
  rw [PolynomialLaw.det_toFun, Algebra.TensorProduct.rid_tmul, one_smul]
  let c := TauCeti.Algebra.matrixBaseChangeAlgEquiv A S (Fin d)
  simpa [c] using (TauCeti.det_apply_matrix (c.symm.trans e) (c x)).symm

/-- On a matrix algebra, the law obtained by descent is the determinant law, independently of
the chosen splitting. -/
@[simp]
theorem reducedNormLaw_matrix [Module.FaithfullyFlat A B]
    (e : B ⊗[A] Matrix (Fin d) (Fin d) A ≃ₐ[B] Matrix (Fin d) (Fin d) B) :
    reducedNormLaw e = PolynomialLaw.det (Fin d) A :=
  (isReducedNormLaw_reducedNormLaw e).eq (isReducedNormLaw_det A d) e

end

end TauCeti.GaloisModules
