/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Algebra.Lie.Chevalley.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.BaseEquiv
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom
import TauCeti.Algebra.Lie.BaseChange.Cancel
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Chevalley.BaseChange
import TauCeti.Algebra.Lie.Chevalley.Lift

/-!
# Chevalley Lie algebras are functorial in the Cartan datum

Let `D` and `D'` be Cartan data with the same index type, identified with finite root data `P` and
`P'` with bases, and let `φ : D → D'` be a morphism: a map `Y → Y'` of coweight lattices that
preserves the simple coroots and the pairings with the simple roots, between data with the same
symmetrizer. An example is the map of cocharacter lattices of a central isogeny. Assume that the
source lattice `Y` is finitely generated; nothing is assumed on `Y'`. Over a commutative
`ℚ`-algebra `K`, `φ` induces a homomorphism from the Chevalley Lie algebra of `P` to that of `P'`.
It sends the Cartan vector of `y` to that of `φ y`, and the root vectors of `αᵢ` and `-αᵢ` to those
of `αᵢ'` and `-αᵢ'`. The tables of Chevalley constants on the two sides are arbitrary. The images of
the root vectors of the other roots depend on the two tables and are not computed here.

The homomorphism is constructed over `ℚ` from generators and relations, and extended to `K`. It
respects composition with a morphism `D' → D''` if the intermediate lattice `Y'` is finitely
generated too, so that the homomorphism of that morphism is defined.

## Main definitions

* `TauCeti.CartanDatum.Hom.chevalleyMap`: the homomorphism of Lie algebras.

## Main results

* `TauCeti.CartanDatum.Hom.chevalleyMap_cartan`, `TauCeti.CartanDatum.Hom.chevalleyMap_root` and
  `TauCeti.CartanDatum.Hom.chevalleyMap_root_reflectionPerm`: its values on the generators.
* `TauCeti.CartanDatum.Hom.chevalleyMap_extendScalars`: it commutes with a change of the coefficient
  algebra. So it is the extension of scalars of the homomorphism over `ℚ`.
* `TauCeti.CartanDatum.Hom.chevalleyMap_id`, `TauCeti.CartanDatum.Hom.chevalleyMap_comp`:
  functoriality.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
-/

public section

open RootPairing
open scoped Matrix TensorProduct

namespace TauCeti.CartanDatum.Hom

variable {ι κ κ' κ'' X Y X' Y' X'' Y'' : Type*} [Finite κ] [Finite κ'] [Finite κ'']
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X'']
  [AddCommGroup Y''] [Module.Finite ℤ Y]
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} {D'' : CartanDatum ι X'' Y''}
  {P : RootDatum κ X Y} {P' : RootDatum κ' X' Y'} {P'' : RootDatum κ'' X'' Y''}
  {b : P.Base} {b' : P'.Base} {b'' : P''.Base} (ψ : D'.Hom D'') (φ : D.Hom D')
  (σ : D.BaseEquiv b) (σ' : D'.BaseEquiv b') (σ'' : D''.BaseEquiv b'')
  (c : P.ChevalleyConstants) (c' : P'.ChevalleyConstants) (c'' : P''.ChevalleyConstants)
  (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The map `y ↦ H_(φ y)`. -/
private noncomputable def cartanMap : Y →ₗ[ℤ] ℚ ⊗[ℤ] ChevalleyLieAlgebra c' :=
  TensorProduct.mk ℤ ℚ _ 1 ∘ₗ ChevalleyLieAlgebra.cartan c' ∘ₗ φ.toLinearMap

omit [Finite κ] [Module.Finite ℤ Y] in
private theorem cartanMap_apply (y : Y) :
    φ.cartanMap c' y = 1 ⊗ₜ ChevalleyLieAlgebra.cartan c' (φ.toLinearMap y) := (rfl)

omit [Finite κ] [Module.Finite ℤ Y] in
private theorem isSerreSystem_cartanMap :
    IsSerreSystem ℚ b.cartanMatrixᵀ (fun i ↦ φ.cartanMap c' (P.coroot i))
      (fun i ↦ 1 ⊗ₜ ChevalleyLieAlgebra.root c' (σ' (σ.toEquiv.symm i)))
      (fun i ↦ 1 ⊗ₜ ChevalleyLieAlgebra.root c' (P'.reflectionPerm (σ' (σ.toEquiv.symm i))
        (σ' (σ.toEquiv.symm i)))) := by
  have h := (b'.isSerreSystem_tmul_root c' ℚ).submatrix (f := σ' ∘ σ.toEquiv.symm)
    (σ'.injective.comp σ.toEquiv.symm.injective)
  convert h using 1
  · ext i j
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    simp [φ.cartan_eq]
  · ext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    simp [cartanMap_apply]
  · simp only [Function.comp_def]
  · simp only [Function.comp_def]

/-- The homomorphism over `ℚ`. -/
private noncomputable def ratMap :
    ℚ ⊗[ℤ] ChevalleyLieAlgebra c →ₗ⁅ℚ⁆ ℚ ⊗[ℤ] ChevalleyLieAlgebra c' :=
  let : DecidableEq b.support := Classical.decEq _
  b.chevalleyLift c (θ := φ.cartanMap c')
    (fun y z ↦ by simp only [cartanMap_apply, ChevalleyLieAlgebra.tmul_cartan_lie_tmul_cartan])
    (φ.isSerreSystem_cartanMap σ σ' c')
    (fun y i ↦ by
      obtain ⟨i, rfl⟩ := σ.surjective i
      rw [cartanMap_apply, ChevalleyLieAlgebra.tmul_cartan_lie_tmul_root]
      simp [σ.toLinearMap_eq, σ'.toLinearMap_eq, Int.cast_smul_eq_zsmul])
    (fun y i ↦ by
      obtain ⟨i, rfl⟩ := σ.surjective i
      rw [cartanMap_apply, ChevalleyLieAlgebra.tmul_cartan_lie_tmul_root_reflectionPerm]
      simp [σ.toLinearMap_eq, σ'.toLinearMap_eq, Int.cast_smul_eq_zsmul])

@[simp]
private theorem ratMap_cartan (y : Y) :
    φ.ratMap σ σ' c c' (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y) =
      1 ⊗ₜ ChevalleyLieAlgebra.cartan c' (φ.toLinearMap y) := by
  let : DecidableEq b.support := Classical.decEq _
  exact b.chevalleyLift_cartan ..

@[simp]
private theorem ratMap_root (i : ι) :
    φ.ratMap σ σ' c c' (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i)) =
      1 ⊗ₜ ChevalleyLieAlgebra.root c' (σ' i) := by
  let : DecidableEq b.support := Classical.decEq _
  exact (b.chevalleyLift_root ..).trans (by simp)

@[simp]
private theorem ratMap_root_reflectionPerm (i : ι) :
    φ.ratMap σ σ' c c' (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))) =
      1 ⊗ₜ ChevalleyLieAlgebra.root c' (P'.reflectionPerm (σ' i) (σ' i)) := by
  let : DecidableEq b.support := Classical.decEq _
  exact (b.chevalleyLift_root_reflectionPerm ..).trans (by simp)

@[simp]
private theorem ratMap_id : (Hom.id D).ratMap σ σ c c = LieHom.id := by
  refine b.chevalley_hom_ext c (by simp) (fun i ↦ ?_) fun i ↦ ?_ <;>
    obtain ⟨i, rfl⟩ := σ.surjective i <;> simp

private theorem ratMap_comp [Module.Finite ℤ Y'] :
    (ψ.comp φ).ratMap σ σ'' c c'' =
      (ψ.ratMap σ' σ'' c' c'').comp (φ.ratMap σ σ' c c') := by
  refine b.chevalley_hom_ext c (by simp) (fun i ↦ ?_) fun i ↦ ?_ <;>
    obtain ⟨i, rfl⟩ := σ.surjective i <;> simp

/-- **The homomorphism of Chevalley Lie algebras over a `ℚ`-algebra `K` of a morphism of Cartan
data**: it sends the Cartan vector of `y` to that of `φ y`, and the root vectors of the simple roots
and their negatives to the root vectors with the same indices. The two Cartan data are identified
with finite root data with bases, and the tables of Chevalley constants are arbitrary. The source
cocharacter lattice `Y` is assumed to be finitely generated, the target lattice `Y'` is not. -/
noncomputable def chevalleyMap : K ⊗[ℤ] ChevalleyLieAlgebra c →ₗ⁅K⁆ K ⊗[ℤ] ChevalleyLieAlgebra c' :=
  (TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange ℤ ℚ K _).toLieHom.comp
    (((φ.ratMap σ σ' c c').baseChange K).comp
      (TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange ℤ ℚ K _).symm.toLieHom)

private theorem chevalleyMap_apply (x : K ⊗[ℤ] ChevalleyLieAlgebra c) :
    φ.chevalleyMap σ σ' c c' K x =
      TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange ℤ ℚ K _
        ((φ.ratMap σ σ' c c').baseChange K
          ((TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange ℤ ℚ K _).symm x)) := (rfl)

/-- The homomorphism sends the Cartan vector `H_y` to `H_(φ y)`. -/
@[simp]
theorem chevalleyMap_cartan (y : Y) :
    φ.chevalleyMap σ σ' c c' K (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y) =
      1 ⊗ₜ ChevalleyLieAlgebra.cartan c' (φ.toLinearMap y) := by
  simp [chevalleyMap_apply]

/-- The homomorphism sends the root vector of a simple root to the root vector of the simple root
with the same index. -/
@[simp]
theorem chevalleyMap_root (i : ι) :
    φ.chevalleyMap σ σ' c c' K (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i)) =
      1 ⊗ₜ ChevalleyLieAlgebra.root c' (σ' i) := by
  simp [chevalleyMap_apply]

/-- The homomorphism sends the root vector of the negative of a simple root to the root vector of
the negative of the simple root with the same index. -/
@[simp]
theorem chevalleyMap_root_reflectionPerm (i : ι) :
    φ.chevalleyMap σ σ' c c' K (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))) =
      1 ⊗ₜ ChevalleyLieAlgebra.root c' (P'.reflectionPerm (σ' i) (σ' i)) := by
  simp [chevalleyMap_apply]

/-- **The homomorphism commutes with a change of the coefficient algebra** along `g : K → K'`. For
`K = ℚ` this determines the homomorphism over every `K'` from the one over `ℚ`, since the elements
`1 ⊗ x` span `K' ⊗ ChevalleyLieAlgebra c`. -/
theorem chevalleyMap_extendScalars {K' : Type*} [CommRing K'] [Algebra ℚ K'] (g : K →ₐ[ℤ] K')
    (x : K ⊗[ℤ] ChevalleyLieAlgebra c) :
    φ.chevalleyMap σ σ' c c' K' (LieAlgebra.ExtendScalars.map g LieHom.id x) =
      LieAlgebra.ExtendScalars.map g LieHom.id (φ.chevalleyMap σ σ' c c' K x) := by
  have h (a : K) (z : ℚ ⊗[ℤ] ChevalleyLieAlgebra c') :
      TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange ℤ ℚ K' _ (g a ⊗ₜ z) =
        LieAlgebra.ExtendScalars.map g LieHom.id
          (TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange ℤ ℚ K _ (a ⊗ₜ z)) := by
    induction z with
    | tmul s y => simp [map_rat_smul]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
  induction x with
  | tmul a x => simp [chevalleyMap_apply, h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The identity morphism of a Cartan datum induces the identity, for one table of constants. -/
@[simp]
theorem chevalleyMap_id : (Hom.id D).chevalleyMap σ σ c c K = LieHom.id :=
  LieHom.ext fun x ↦ by simp [chevalleyMap_apply]

/-- The homomorphism of a composite is the composite of the homomorphisms, for every table of
constants in the middle. The source lattice `Y` and the intermediate lattice `Y'` are assumed to be
finitely generated. -/
theorem chevalleyMap_comp [Module.Finite ℤ Y'] :
    (ψ.comp φ).chevalleyMap σ σ'' c c'' K =
      (ψ.chevalleyMap σ' σ'' c' c'' K).comp (φ.chevalleyMap σ σ' c c' K) :=
  LieHom.ext fun x ↦ by
    simp [chevalleyMap_apply, ψ.ratMap_comp φ σ σ' σ'' c c' c'', LieHom.baseChange_comp]

end TauCeti.CartanDatum.Hom
