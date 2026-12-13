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
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.Matrix.Determinant.AlgebraEndomorphism
import TauCeti.LinearAlgebra.TensorProduct.Tower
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

private noncomputable def splitMatrix (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] S) : S ⊗[A] R →ₐ[S] Matrix (Fin d) (Fin d) S :=
  AlgHom.liftEquiv A S R _ (f.mapMatrix.comp
    ((e.toAlgHom.restrictScalars A).comp Algebra.TensorProduct.includeRight))

private theorem splitMatrix_tmul (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] S) (s : S) (x : R) :
    splitMatrix e f (s ⊗ₜ x) = s • (e (1 ⊗ₜ x)).map f := by
  simp [splitMatrix]

private theorem splitMatrix_bijective (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] S) : Function.Bijective (splitMatrix e f) := by
  let : Algebra B S := f.toAlgebra
  let : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let E := (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv A B R S).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
      (TauCeti.Algebra.matrixBaseChangeAlgEquiv B S (Fin d)))
  have h : splitMatrix e f = E.toAlgHom := by
    apply AlgHom.toLinearMap_injective
    ext s x
    simp [E, splitMatrix_tmul, RingHom.algebraMap_toAlgebra]
  rw [h]
  exact E.bijective

private theorem splitMatrix_natural (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] S) (g : S →ₐ[A] T) (x : S ⊗[A] R) :
    (splitMatrix e f x).map g = splitMatrix e (g.comp f) (g.toLinearMap.rTensor R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    ext i j
    simp [splitMatrix_tmul, Matrix.smul_apply, smul_eq_mul]
  | add x y hx hy => simp [Matrix.map_add, hx, hy]

private theorem det_splitMatrix_eq (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] S) {C : Type u} [CommRing C] [Algebra A C]
    (e' : C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C) (g : C →ₐ[A] S) (x : S ⊗[A] R) :
    (splitMatrix e f x).det = (splitMatrix e' g x).det := by
  let E := AlgEquiv.ofBijective (splitMatrix e' g) (splitMatrix_bijective e' g)
  let σ := (splitMatrix e f).comp E.symm.toAlgHom
  simpa [σ, E] using TauCeti.det_apply_matrix σ (E x)

private theorem splitMatrix_id (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) :
    splitMatrix e (AlgHom.id A B) = e.toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext b x
  simp [splitMatrix_tmul]

private theorem det_splitMatrix_natural (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] S) (g : S →ₐ[A] T) (x : S ⊗[A] R) :
    g (splitMatrix e f x).det =
      (splitMatrix e (g.comp f) (g.toLinearMap.rTensor R x)).det := by
  rw [g.map_det, AlgHom.mapMatrix_apply, splitMatrix_natural]

private theorem splitDet_mem_range [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : S ⊗[A] R) :
    (splitMatrix e (includeRight : B →ₐ[A] S ⊗[A] B)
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
  rw [← (Algebra.IsEffective.of_faithfullyFlat S C).eqLocus_includeLeft_includeRight]
  have h : l (splitMatrix e j (i.toLinearMap.rTensor R x)).det =
      r (splitMatrix e j (i.toLinearMap.rTensor R x)).det := by
    rw [← AlgHom.restrictScalars_apply A l, ← AlgHom.restrictScalars_apply A r,
      det_splitMatrix_natural, det_splitMatrix_natural,
      ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
      ← AlgHom.comp_toLinearMap, ← AlgHom.comp_toLinearMap, hlr]
    exact det_splitMatrix_eq e _ e _ _
  exact h

private noncomputable def descendedDet [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : S ⊗[A] R) : S :=
  (splitDet_mem_range e x).choose

private theorem algebraMap_descendedDet [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : S ⊗[A] R) :
    algebraMap S (S ⊗[A] B) (descendedDet e x) =
      (splitMatrix e (includeRight : B →ₐ[A] S ⊗[A] B)
        ((includeLeft : S →ₐ[A] S ⊗[A] B).toLinearMap.rTensor R x)).det :=
  (splitDet_mem_range e x).choose_spec

private theorem map_descendedDet [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] T) (g : S →ₐ[A] T) (x : S ⊗[A] R) :
    g (descendedDet e x) = (splitMatrix e f (g.toLinearMap.rTensor R x)).det := by
  let p := productMap g f
  have hp := congrArg p (algebraMap_descendedDet e x)
  rw [det_splitMatrix_natural, ← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap,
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
        (splitMatrix e j ((i.comp g).toLinearMap.rTensor R x)).det :=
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

private theorem map_rid_reducedNormLaw_toFun' [Module.FaithfullyFlat A B]
    {V : Type u} [CommSemiring V] [Algebra A V]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B)
    (f : B →ₐ[A] T) (g : V →ₐ[A] T) (x : V ⊗[A] R) :
    g (Algebra.TensorProduct.rid A V V ((reducedNormLaw e).toFun' V x)) =
      (splitMatrix e f (g.toLinearMap.rTensor R x)).det := by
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
        (splitMatrix e j (i.toLinearMap.rTensor R x)).det :=
      map_rid_reducedNormLaw_toFun' e j i x
    _ = (splitMatrix e' (i.comp (AlgHom.id A S)) (i.toLinearMap.rTensor R x)).det :=
      det_splitMatrix_eq e j e' _ _
    _ = i (e' x).det := by rw [← det_splitMatrix_natural, splitMatrix_id, AlgEquiv.coe_toAlgHom]

/-- The law descended from a faithfully flat matrix splitting has the reduced-norm property. -/
theorem isReducedNormLaw_reducedNormLaw [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) : IsReducedNormLaw d (reducedNormLaw e) :=
  isReducedNormLaw_iff.mpr fun _ _ _ _ e' x ↦ reducedNormLaw_toFun_eq_det e e' x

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
  let eW := AlgEquiv.ofBijective (splitMatrix e j) (splitMatrix_bijective e j)
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective W (W ⊗[A] B)
  apply (Algebra.TensorProduct.rid A A W).injective
  apply hi
  rw [i.apply_tensorProduct_rid, i.apply_tensorProduct_rid,
    PolynomialLaw.isCompat_apply', PolynomialLaw.isCompat_apply',
    PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun]
  exact ((isReducedNormLaw_iff.mp hN) _ eW _).trans ((isReducedNormLaw_iff.mp hP) _ eW _).symm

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
  let i : V →ₐ[A] V ⊗[A] B := includeLeft
  let j : B →ₐ[A] V ⊗[A] B := includeRight
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective V (V ⊗[A] B)
  apply (Algebra.TensorProduct.rid A V V).injective
  apply hi
  simp only [map_smul, smul_eq_mul, map_mul, map_pow, map_rid_reducedNormLaw_toFun' e j i,
    AlgHom.rTensor_toLinearMap_apply_smul, Matrix.det_smul, Fintype.card_fin]

/-- The reduced norm sends `1` to `1` and preserves products after scalar extension. -/
theorem isMultiplicative_reducedNormLaw [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) :
    (reducedNormLaw e).IsMultiplicative where
  toFun'_one V _ _ := by
    let : CommRing V := (algebraMap A V).commSemiringToCommRing
    let i : V →ₐ[A] V ⊗[A] B := includeLeft
    let j : B →ₐ[A] V ⊗[A] B := includeRight
    have hi : Function.Injective i := FaithfulSMul.algebraMap_injective V (V ⊗[A] B)
    apply (Algebra.TensorProduct.rid A V V).injective
    apply hi
    simp only [map_rid_reducedNormLaw_toFun' e j i, AlgHom.rTensor_toLinearMap_apply,
      map_one, Matrix.det_one]
  toFun'_mul {V} _ _ x y := by
    let : CommRing V := (algebraMap A V).commSemiringToCommRing
    let i : V →ₐ[A] V ⊗[A] B := includeLeft
    let j : B →ₐ[A] V ⊗[A] B := includeRight
    have hi : Function.Injective i := FaithfulSMul.algebraMap_injective V (V ⊗[A] B)
    apply (Algebra.TensorProduct.rid A V V).injective
    apply hi
    simp only [map_mul, map_rid_reducedNormLaw_toFun' e j i, AlgHom.rTensor_toLinearMap_apply,
      Matrix.det_mul]

/-- On central scalars the reduced norm is the degree-`d` power map. -/
@[simp]
theorem reducedNormLaw_ground_algebraMap [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (a : A) :
    (reducedNormLaw e).ground (algebraMap A R a) = a ^ d := by
  rw [Algebra.algebraMap_eq_smul_one, (isHomogeneousOfDegree_reducedNormLaw e).ground_smul,
    (isMultiplicative_reducedNormLaw e).ground_one, smul_eq_mul, mul_one]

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
