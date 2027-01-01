/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basis
public import TauCeti.Algebra.Lie.Presentation.Serre.Injective
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Chevalley.Frame.Components
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Serre's relations in a Chevalley Lie algebra

Let `P` be a finite root datum with base `b`, and `c` a table of Chevalley constants. The simple
coroots and the root vectors of the simple roots and of their negatives satisfy Serre's relations in
`A ⊗ ChevalleyLieAlgebra c`, over every commutative ring `A`. The cocharacter lattice need not be
finitely generated. Over `ℚ` these vectors form a `LieAlgebra.Basis` of the derived ideal, which is
finite-dimensional, so they satisfy the relations (`TauCeti.isSerreSystem_lieBasis`); the relations
descend to `ℤ` and extend from there to `A`.

Let `P` be a finite root datum with finitely generated cocharacter lattice, `b` a base of `P` and
`c` a table of Chevalley constants. Over a field `K` of characteristic zero, the derived ideal of
the Chevalley Lie algebra `K ⊗ ChevalleyLieAlgebra c` is presented by Serre's relations for the
transposed Cartan matrix of `b`. The root system may be reducible, and the root datum may have a
central torus.

The derived ideal is Killing (`RootPairing.ChevalleyLieAlgebra.isKilling_derivedSeries_one`), and
the root vectors of the simple roots and of their negatives form a `LieAlgebra.Basis` of it with
matrix `b.cartanMatrix` (`RootPairing.Base.chevalleyLieBasis`), so Serre's theorem
(`LieAlgebra.Basis.serreLiftEquiv`) applies.

## Main definitions

* `RootPairing.Base.serreDerivedEquiv`: the presentation of the derived ideal by Serre's relations.

## Main results

* `RootPairing.Base.isSerreSystem_root`: Serre's relations in `ChevalleyLieAlgebra c`, over `ℤ`.
* `RootPairing.Base.isSerreSystem_tmul_root`: Serre's relations in `A ⊗ ChevalleyLieAlgebra c`, over
  every commutative ring `A`.
* `RootPairing.Hom.isSerreSystem_tmul_root`: the same for the roots of `P` that correspond to the
  simple roots of a Dynkin type `t` under a morphism to its pinned simply connected root datum.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI, §4 and appendix
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  §§18, 25
-/

public section

open LieAlgebra TauCeti TensorProduct
open scoped Matrix

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (b : P.Base) (c : P.ChevalleyConstants)

private theorem isSerreSystem_root_rat :
    IsSerreSystem ℚ b.cartanMatrixᵀ
      (fun i ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (P.coroot i))
      (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
      (fun i ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm i i)) := by
  classical
  have := ChevalleyLieAlgebra.finite_derivedSeries_one c ℚ
  have h := (isSerreSystem_lieBasis (b.chevalleyLieBasis c ℚ)).map
    (derivedSeries ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) 1).incl
  rw [chevalleyLieBasis_A] at h
  convert h using 1 <;> ext i <;> simp

/-- **Serre's relations in the integral Chevalley Lie algebra.** The simple coroots and the root
vectors of the simple roots and their negatives satisfy Serre's relations over `ℤ` for the
transposed Cartan matrix of the base. The root datum is finite, and its cocharacter lattice need not
be finitely generated. -/
theorem isSerreSystem_root :
    IsSerreSystem ℤ b.cartanMatrixᵀ (fun i ↦ ChevalleyLieAlgebra.cartan c (P.coroot i))
      (fun i ↦ ChevalleyLieAlgebra.root c i)
      (fun i ↦ ChevalleyLieAlgebra.root c (P.reflectionPerm i i)) := by
  refine .of_injective (ChevalleyLieAlgebra.frameHom c (LieEquiv.refl (R := ℚ)))
    (ChevalleyLieAlgebra.frameHom_injective c _) ?_
  simpa [Function.comp_def] using (b.isSerreSystem_root_rat c).changeScalars (S := ℤ)

/-- **Serre's relations in the scalar extensions of the Chevalley Lie algebra.** Over every
commutative ring `A`, the simple coroots and the root vectors of the simple roots and their
negatives satisfy Serre's relations for the transposed Cartan matrix of the base. The root datum is
finite, and its cocharacter lattice need not be finitely generated. -/
theorem isSerreSystem_tmul_root (A : Type*) [CommRing A] :
    IsSerreSystem A b.cartanMatrixᵀ
      (fun i ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (P.coroot i))
      (fun i ↦ (1 : A) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
      (fun i ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm i i)) := by
  simpa [Function.comp_def] using ((b.isSerreSystem_root c).map
    (TauCeti.LieAlgebra.includeRight ℤ (ChevalleyLieAlgebra c) A)).changeScalars (S := A)

variable (K : Type*) [Field K] [CharZero K] [Module.Finite ℤ Y]

/-- **The derived ideal of the Chevalley Lie algebra over a field `K` of characteristic zero is
presented by Serre's relations** for the transposed Cartan matrix of a base, for every table `c` of
Chevalley constants of a finite root datum with finitely generated cocharacter lattice `Y`. The
generators go to the coroots and the root vectors of the simple roots and their negatives. -/
noncomputable def serreDerivedEquiv [DecidableEq b.support] :
    Matrix.ToLieAlgebra K b.cartanMatrixᵀ ≃ₗ⁅K⁆
      derivedSeries K (K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1 :=
  have : Module.Finite K (derivedSeries K (K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) :=
    finite_of_isKilling
  (b.chevalleyLieBasis c K).serreLiftEquiv (by simp)

section SerreDerivedEquiv

variable [DecidableEq b.support] (i : b.support)

@[simp]
theorem serreDerivedEquiv_serreH :
    b.serreDerivedEquiv c K (serreH K b.cartanMatrixᵀ i) = c.derivedCoroot K i := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_serreE :
    b.serreDerivedEquiv c K (serreE K b.cartanMatrixᵀ i) = c.derivedRoot K i := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_serreF :
    b.serreDerivedEquiv c K (serreF K b.cartanMatrixᵀ i) =
      c.derivedRoot K (P.reflectionPerm i i) := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_symm_derivedCoroot :
    (b.serreDerivedEquiv c K).symm (c.derivedCoroot K i) = serreH K b.cartanMatrixᵀ i :=
  (b.serreDerivedEquiv c K).symm_apply_eq.2 (b.serreDerivedEquiv_serreH c K i).symm

@[simp]
theorem serreDerivedEquiv_symm_derivedRoot :
    (b.serreDerivedEquiv c K).symm (c.derivedRoot K i) = serreE K b.cartanMatrixᵀ i :=
  (b.serreDerivedEquiv c K).symm_apply_eq.2 (b.serreDerivedEquiv_serreE c K i).symm

@[simp]
theorem serreDerivedEquiv_symm_derivedRoot_reflectionPerm :
    (b.serreDerivedEquiv c K).symm (c.derivedRoot K (P.reflectionPerm i i)) =
      serreF K b.cartanMatrixᵀ i :=
  (b.serreDerivedEquiv c K).symm_apply_eq.2 (b.serreDerivedEquiv_serreF c K i).symm

end SerreDerivedEquiv

end RootPairing.Base

namespace RootPairing.Hom

/-- The root vectors of the roots of `P` that correspond to the simple roots of type `t` under a
morphism to the pinned simply connected root datum satisfy the Serre relations of type `t`. -/
theorem isSerreSystem_tmul_root {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootPairing ι ℤ X Y} {t : DynkinType} {ht : t.Valid}
    (f : P.Hom (t.simplyConnectedRootDatum ht)) (c : P.ChevalleyConstants) (A : Type*)
    [CommRing A] :
    IsSerreSystem A t.cartanMatrixᵀ
      (fun i ↦ (1 : A) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c
        (P.coroot (f.indexEquiv.symm (t.simpleIndex ht i))))
      (fun i ↦ (1 : A) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (f.indexEquiv.symm (t.simpleIndex ht i)))
      (fun i ↦ (1 : A) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c
        (P.reflectionPerm (f.indexEquiv.symm (t.simpleIndex ht i))
          (f.indexEquiv.symm (t.simpleIndex ht i)))) := by
  have he (i j) : P.pairing (f.indexEquiv.symm i) (f.indexEquiv.symm j) =
      (t.simplyConnectedRootDatum ht).pairing i j := by
    simpa using (f.pairing (i := f.indexEquiv.symm i) (j := f.indexEquiv.symm j)).symm
  let b : P.Base := (t.simplyConnectedBase ht).mapOfPairingIn f.indexEquiv.symm
    (pairingIn_eq_of_pairing_eq he)
  let s (i : Fin t.rank) : b.support := ⟨f.indexEquiv.symm (t.simpleIndex ht i), by simp [b]⟩
  have hs : Function.Injective s := fun i j h ↦ by simpa [s] using h
  have hA : b.cartanMatrixᵀ.submatrix s s = t.cartanMatrixᵀ := by
    ext i j
    simp [Base.cartanMatrix, Base.cartanMatrixIn_def, s, he]
  simpa [hA, Function.comp_def, s] using (b.isSerreSystem_tmul_root c A).submatrix hs

end RootPairing.Hom
