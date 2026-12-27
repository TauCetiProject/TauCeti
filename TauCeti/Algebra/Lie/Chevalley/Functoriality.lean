/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Algebra.Lie.Chevalley.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.BaseEquiv
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom
import TauCeti.Algebra.Lie.Chevalley.Basis
import TauCeti.Algebra.Lie.Chevalley.Lift
import TauCeti.Algebra.Lie.Chevalley.Reductive
import TauCeti.Algebra.Lie.Presentation.Serre.Basis

/-!
# Chevalley Lie algebras are functorial in the Cartan datum

Let `D` and `D'` be Cartan data with the same index type, identified with finite root data `P` and
`P'` with bases, and let `φ : D → D'` be a morphism: a map `Y → Y'` of coweight lattices that
preserves the simple coroots and the pairings with the simple roots, between data with the same
symmetrizer. An example is the map of cocharacter lattices of a central isogeny. Over a field `K`
of characteristic zero, `φ` induces a homomorphism from the Chevalley Lie algebra of `P` to that of
`P'`. It sends the Cartan vector of `y` to that of `φ y`, and the root vectors of `αᵢ` and `-αᵢ` to
those of `αᵢ'` and `-αᵢ'`. The tables of Chevalley constants on the two sides are arbitrary. The
images of the root vectors of the other roots depend on the two tables and are not computed here.

## Main definitions

* `TauCeti.CartanDatum.Hom.chevalleyMap`: the homomorphism of Lie algebras.

## Main results

* `RootPairing.Base.isSerreSystem_root`: the simple coroots and the root vectors of the simple roots
  and their negatives satisfy Serre's relations.
* `TauCeti.CartanDatum.Hom.chevalleyMap_cartan`, `TauCeti.CartanDatum.Hom.chevalleyMap_root` and
  `TauCeti.CartanDatum.Hom.chevalleyMap_root_reflectionPerm`: its values on the generators.
* `TauCeti.CartanDatum.Hom.chevalleyMap_id`, `TauCeti.CartanDatum.Hom.chevalleyMap_comp`:
  functoriality.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
-/

public section

open RootPairing
open scoped Matrix TensorProduct

namespace RootPairing.Base

variable {κ X Y : Type*} [Finite κ] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum κ X Y}
  (b : P.Base) (c : P.ChevalleyConstants) (K : Type*) [Field K] [CharZero K]

/-- The simple coroots and the root vectors of the simple roots and their negatives satisfy Serre's
relations in the Chevalley Lie algebra over `K`. -/
theorem isSerreSystem_root :
    TauCeti.IsSerreSystem K b.cartanMatrixᵀ
      (fun i ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (P.coroot i))
      (fun i ↦ (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
      (fun i ↦ 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm i i)) := by
  classical
  have := ChevalleyLieAlgebra.finite_derivedSeries_one c K
  have h := (TauCeti.isSerreSystem_lieBasis (b.chevalleyLieBasis c K)).map
    (LieAlgebra.derivedSeries K (K ⊗[ℤ] ChevalleyLieAlgebra c) 1).incl
  rw [chevalleyLieBasis_A] at h
  convert h using 1 <;> ext i <;> simp

end RootPairing.Base

namespace TauCeti.CartanDatum.Hom

variable {ι κ κ' κ'' X Y X' Y' X'' Y'' : Type*} [Finite κ] [Finite κ'] [Finite κ'']
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X'']
  [AddCommGroup Y''] [Module.Finite ℤ Y]
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} {D'' : CartanDatum ι X'' Y''}
  {P : RootDatum κ X Y} {P' : RootDatum κ' X' Y'} {P'' : RootDatum κ'' X'' Y''}
  {b : P.Base} {b' : P'.Base} {b'' : P''.Base} (ψ : D'.Hom D'') (φ : D.Hom D')
  (σ : D.BaseEquiv b) (σ' : D'.BaseEquiv b') (σ'' : D''.BaseEquiv b'')
  (c : P.ChevalleyConstants) (c' : P'.ChevalleyConstants) (c'' : P''.ChevalleyConstants)
  (K : Type*) [Field K] [CharZero K]

/-- The map `y ↦ H_(φ y)`. -/
private noncomputable def cartanMap : Y →ₗ[ℤ] K ⊗[ℤ] ChevalleyLieAlgebra c' :=
  TensorProduct.mk ℤ K _ 1 ∘ₗ ChevalleyLieAlgebra.cartan c' ∘ₗ φ.toLinearMap

omit [Finite κ] [Module.Finite ℤ Y] [CharZero K] in
private theorem cartanMap_apply (y : Y) :
    φ.cartanMap c' K y = 1 ⊗ₜ ChevalleyLieAlgebra.cartan c' (φ.toLinearMap y) := (rfl)

omit [Finite κ] [Module.Finite ℤ Y] in
private theorem isSerreSystem_cartanMap :
    IsSerreSystem K b.cartanMatrixᵀ (fun i ↦ φ.cartanMap c' K (P.coroot i))
      (fun i ↦ 1 ⊗ₜ ChevalleyLieAlgebra.root c' (σ' (σ.toEquiv.symm i)))
      (fun i ↦ 1 ⊗ₜ ChevalleyLieAlgebra.root c' (P'.reflectionPerm (σ' (σ.toEquiv.symm i))
        (σ' (σ.toEquiv.symm i)))) := by
  have h := (b'.isSerreSystem_root c' K).submatrix (f := σ' ∘ σ.toEquiv.symm)
    (σ'.injective.comp σ.toEquiv.symm.injective)
  convert h using 1
  · ext i j
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    simp [φ.cartan_eq]
  · ext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    simp [cartanMap_apply]
  · rfl
  · rfl

/-- **The homomorphism of Chevalley Lie algebras over `K` of a morphism of Cartan data**: it sends
the Cartan vector of `y` to that of `φ y`, and the root vectors of the simple roots and their
negatives to the root vectors with the same indices. The two Cartan data are identified with finite
root data with bases, and the tables of Chevalley constants are arbitrary. -/
noncomputable def chevalleyMap :
    K ⊗[ℤ] ChevalleyLieAlgebra c →ₗ⁅K⁆ K ⊗[ℤ] ChevalleyLieAlgebra c' :=
  let : DecidableEq b.support := Classical.decEq _
  b.chevalleyLift c (θ := φ.cartanMap c' K)
    (fun y z ↦ by simp [cartanMap_apply])
    (φ.isSerreSystem_cartanMap σ σ' c' K)
    (fun y i ↦ by
      obtain ⟨i, rfl⟩ := σ.surjective i
      simp [cartanMap_apply, σ.toLinearMap_eq, σ'.toLinearMap_eq, ← TensorProduct.tmul_smul])
    (fun y i ↦ by
      obtain ⟨i, rfl⟩ := σ.surjective i
      rw [cartanMap_apply, LieAlgebra.ExtendScalars.bracket_tmul,
        ChevalleyLieAlgebra.cartan_lie_root, P'.root_reflectionPerm, P'.reflection_apply_self]
      simp [σ.toLinearMap_eq, σ'.toLinearMap_eq, ← TensorProduct.tmul_smul,
        ← TensorProduct.tmul_neg])

@[simp]
theorem chevalleyMap_cartan (y : Y) :
    φ.chevalleyMap σ σ' c c' K (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y) =
      1 ⊗ₜ ChevalleyLieAlgebra.cartan c' (φ.toLinearMap y) := by
  let : DecidableEq b.support := Classical.decEq _
  exact b.chevalleyLift_cartan ..

@[simp]
theorem chevalleyMap_root (i : ι) :
    φ.chevalleyMap σ σ' c c' K (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i)) =
      1 ⊗ₜ ChevalleyLieAlgebra.root c' (σ' i) := by
  let : DecidableEq b.support := Classical.decEq _
  exact (b.chevalleyLift_root ..).trans (by simp)

@[simp]
theorem chevalleyMap_root_reflectionPerm (i : ι) :
    φ.chevalleyMap σ σ' c c' K (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))) =
      1 ⊗ₜ ChevalleyLieAlgebra.root c' (P'.reflectionPerm (σ' i) (σ' i)) := by
  let : DecidableEq b.support := Classical.decEq _
  exact (b.chevalleyLift_root_reflectionPerm ..).trans (by simp)

/-- The identity morphism of a Cartan datum induces the identity, for one table of constants. -/
@[simp]
theorem chevalleyMap_id : (Hom.id D).chevalleyMap σ σ c c K = LieHom.id := by
  refine b.chevalley_hom_ext c (by simp) (fun i ↦ ?_) fun i ↦ ?_ <;>
    obtain ⟨i, rfl⟩ := σ.surjective i <;> simp

/-- The homomorphism of a composite is the composite of the homomorphisms, for every table of
constants in the middle. -/
theorem chevalleyMap_comp [Module.Finite ℤ Y'] :
    (ψ.comp φ).chevalleyMap σ σ'' c c'' K =
      (ψ.chevalleyMap σ' σ'' c' c'' K).comp (φ.chevalleyMap σ σ' c c' K) := by
  refine b.chevalley_hom_ext c (by simp) (fun i ↦ ?_) fun i ↦ ?_ <;>
    obtain ⟨i, rfl⟩ := σ.surjective i <;> simp

end TauCeti.CartanDatum.Hom
