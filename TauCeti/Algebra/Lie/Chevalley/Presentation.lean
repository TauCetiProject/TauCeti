/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
public import TauCeti.Algebra.Lie.KacMoody.CoweightLattice
public import TauCeti.Algebra.Lie.KacMoody.Pinning
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.BaseEquiv

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Lie.Chevalley.BaseChange
import TauCeti.Algebra.Lie.Chevalley.Serre
import TauCeti.Algebra.Lie.Reductive.Pinning

/-!
# The Chevalley Lie algebra is the Kac--Moody algebra of its Cartan datum

Let `P` be a finite root datum with base, identified with a Cartan datum `D` on the same lattices
`X` and `Y`, and let `bY` be a finite `ℤ`-basis of the coweight lattice `Y`, indexed by `κ'`. The
Lie algebra presented by the Chevalley and Serre relations on the rational realization
`D.realization bY`, with Cartan space `ℚ^κ' ≃ ℚ ⊗ Y`, is isomorphic to the rational Chevalley Lie
algebra `ℚ ⊗ ChevalleyLieAlgebra c` of `P`, for every table `c` of Chevalley constants. Both have
the whole of `ℚ ⊗ Y` as Cartan subalgebra, so they are reductive and in general not semisimple.

The Cartan vectors and the root vectors of the simple roots and their negatives are a pinning of the
Chevalley Lie algebra along the realization of `D`, and `D` is of finite type because the Chevalley
Lie algebra is finite-dimensional. The isomorphism is the presentation of a pinned Lie algebra of
finite type, `TauCeti.KacMoody.IsPinning.presentationEquiv`.

## Main definitions

* `TauCeti.CartanDatum.BaseEquiv.presentedLieEquiv`: the isomorphism.

## Main results

* `TauCeti.CartanDatum.BaseEquiv.isPinning_chevalley`: the pinning.
* `TauCeti.CartanDatum.BaseEquiv.presentedLieEquiv_coweightElement`,
  `TauCeti.CartanDatum.BaseEquiv.presentedLieEquiv_positiveGenerator`,
  `TauCeti.CartanDatum.BaseEquiv.presentedLieEquiv_negativeGenerator`: its values on the
  generators, and `TauCeti.CartanDatum.BaseEquiv.presentedLieEquiv_cartanElement` on the whole
  Cartan space. The first three have versions for the inverse.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §1.3 and Theorem 9.11.
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §18.
-/

public section

open Module RootPairing
open scoped Matrix TensorProduct

namespace TauCeti.CartanDatum.BaseEquiv

variable {ι κ κ' X Y : Type*} [Finite κ] [Finite κ'] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} {P : RootDatum κ X Y} {b : P.Base} (σ : D.BaseEquiv b)
  (c : P.ChevalleyConstants) (bY : Basis κ' ℤ Y)

local notation "𝔤" => ℚ ⊗[ℤ] ChevalleyLieAlgebra c

/-- The Cartan vectors of the Chevalley Lie algebra, as a linear map on the coweights. -/
local notation "cartanMap" =>
  TensorProduct.mk ℤ ℚ (ChevalleyLieAlgebra c) 1 ∘ₗ ChevalleyLieAlgebra.cartan c

private theorem cartanMap_apply (y : Y) :
    cartanMap y = 1 ⊗ₜ ChevalleyLieAlgebra.cartan c y := by
  rw [LinearMap.comp_apply, TensorProduct.mk_apply]

include σ in
private theorem satisfiesRelations_chevalley :
    KacMoody.SatisfiesRelations (D.realization bY)
      ((bY.isBaseChange_coordinateMap ℚ).lift cartanMap)
      (fun i ↦ 1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i))
      (fun i ↦ 1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))) := by
  refine D.satisfiesRelations_lift bY
    (fun y z ↦ by
      rw [cartanMap_apply, cartanMap_apply, ChevalleyLieAlgebra.tmul_cartan_lie_tmul_cartan])
    ?_ (fun y i ↦ ?_)
    fun y i ↦ ?_
  · have h := (b.isSerreSystem_tmul_root c ℚ).submatrix (f := σ) σ.injective
    convert h using 1
    · ext i j
      simp
    · ext i
      simp
    · simp only [Function.comp_def]
    · simp only [Function.comp_def]
  · rw [cartanMap_apply, ChevalleyLieAlgebra.tmul_cartan_lie_tmul_root]
    simp [σ.toLinearMap_eq, Int.cast_smul_eq_zsmul]
  · rw [cartanMap_apply, ChevalleyLieAlgebra.tmul_cartan_lie_tmul_root_reflectionPerm]
    simp [σ.toLinearMap_eq, Int.cast_smul_eq_zsmul]

/-- **The pinning of the Chevalley Lie algebra** along the rational realization of the Cartan datum:
the `ℚ`-linear extension of the Cartan vectors of the coweights, and the root vectors of the simple
roots and of their negatives. -/
theorem isPinning_chevalley :
    KacMoody.IsPinning (D.realization bY)
      ((bY.isBaseChange_coordinateMap ℚ).lift cartanMap)
      (fun i ↦ 1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i))
      (fun i ↦ 1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))) where
  toSatisfiesRelations := σ.satisfiesRelations_chevalley c bY
  injective := by
    have h : LinearIndependent ℚ fun k ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (bY k) := by
      simpa only [Function.comp_apply] using
        Module.Flat.linearIndependent_one_tmul (S := ℚ) <| bY.linearIndependent.map'
          (ChevalleyLieAlgebra.cartan c)
          (LinearMap.ker_eq_bot.2 (ChevalleyLieAlgebra.cartan_injective c))
    rw [bY.isBaseChange_coordinateMap_lift]
    simp only [cartanMap_apply]
    exact (Pi.basisFun ℚ κ').injective_constr_of_linearIndependent h
  lieSpan_eq_top := by
    rw [eq_top_iff, ← b.lieSpan_cartan_union_root_eq_top c ℚ, LieSubalgebra.lieSpan_le]
    rintro _ ((⟨y, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact LieSubalgebra.subset_lieSpan (.inl (.inl ⟨bY.coordinateMap ℚ y,
        (IsBaseChange.lift_eq _ _ y).trans (cartanMap_apply c y)⟩))
    · obtain ⟨j, rfl⟩ := σ.surjective i
      exact LieSubalgebra.subset_lieSpan (.inl (.inr ⟨j, rfl⟩))
    · obtain ⟨j, rfl⟩ := σ.surjective i
      exact LieSubalgebra.subset_lieSpan (.inr ⟨j, rfl⟩)

include σ in
private theorem finite_index : Finite ι :=
  .of_equiv _ σ.toEquiv.symm

include σ c bY in
private theorem isFiniteCartan [Fintype ι] [DecidableEq ι] : D.cartan.IsFiniteCartan :=
  have : Module.Finite ℤ Y := .of_basis bY
  (σ.isPinning_chevalley c bY).isFiniteCartan D.cartan_apply_self

/-- **The Lie algebra presented by the rational realization of a Cartan datum is the rational
Chevalley Lie algebra** of a finite root datum identified with it, for every finite `ℤ`-basis `bY`
of the coweight lattice and every table of Chevalley constants. If `bY` is indexed by `κ'`, the
Cartan space of the realization is `ℚ^κ' ≃ ℚ ⊗ Y`. -/
noncomputable def presentedLieEquiv :
    KacMoody.PresentedLieAlgebra (D.realization bY) ≃ₗ⁅ℚ⁆ 𝔤 :=
  let : Fintype ι := @Fintype.ofFinite ι σ.finite_index
  let : DecidableEq ι := Classical.decEq ι
  (σ.isPinning_chevalley c bY).presentationEquiv (σ.isFiniteCartan c bY)

private theorem presentedLieEquiv_apply (x : KacMoody.PresentedLieAlgebra (D.realization bY)) :
    σ.presentedLieEquiv c bY x = KacMoody.lift (σ.satisfiesRelations_chevalley c bY) x := by
  let : Fintype ι := @Fintype.ofFinite ι σ.finite_index
  let : DecidableEq ι := Classical.decEq ι
  rw [presentedLieEquiv]
  exact congrFun ((σ.isPinning_chevalley c bY).coe_presentationEquiv (σ.isFiniteCartan c bY)) x

/-- On the Cartan space the isomorphism is the `ℚ`-linear extension of the Cartan vectors of the
coweights. -/
@[simp]
theorem presentedLieEquiv_cartanElement (x : κ' → ℚ) :
    σ.presentedLieEquiv c bY (KacMoody.cartanElement (D.realization bY) x) =
      (bY.isBaseChange_coordinateMap ℚ).lift cartanMap x := by
  rw [presentedLieEquiv_apply, KacMoody.lift_cartanElement]

/-- The Cartan element of a coweight goes to its Cartan vector. -/
@[simp]
theorem presentedLieEquiv_coweightElement (y : Y) :
    σ.presentedLieEquiv c bY (D.coweightElement bY y) =
      1 ⊗ₜ ChevalleyLieAlgebra.cartan c y := by
  rw [← cartanElement_coordinateMap, presentedLieEquiv_cartanElement, IsBaseChange.lift_eq,
    cartanMap_apply]

/-- The raising generator `eᵢ` goes to the root vector of `αᵢ`. -/
@[simp]
theorem presentedLieEquiv_positiveGenerator (i : ι) :
    σ.presentedLieEquiv c bY (KacMoody.positiveGenerator (D.realization bY) i) =
      1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i) := by
  rw [presentedLieEquiv_apply, KacMoody.lift_positiveGenerator]

/-- The lowering generator `fᵢ` goes to the root vector of `-αᵢ`. -/
@[simp]
theorem presentedLieEquiv_negativeGenerator (i : ι) :
    σ.presentedLieEquiv c bY (KacMoody.negativeGenerator (D.realization bY) i) =
      1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i)) := by
  rw [presentedLieEquiv_apply, KacMoody.lift_negativeGenerator]

/-- The inverse sends the Cartan vector of a coweight to its Cartan element. -/
@[simp]
theorem presentedLieEquiv_symm_cartan (y : Y) :
    (σ.presentedLieEquiv c bY).symm (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y) =
      D.coweightElement bY y := by
  rw [LieEquiv.symm_apply_eq, presentedLieEquiv_coweightElement]

/-- The inverse sends the root vector of `αᵢ` to the raising generator `eᵢ`. -/
@[simp]
theorem presentedLieEquiv_symm_root (i : ι) :
    (σ.presentedLieEquiv c bY).symm (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i)) =
      KacMoody.positiveGenerator (D.realization bY) i := by
  rw [LieEquiv.symm_apply_eq, presentedLieEquiv_positiveGenerator]

/-- The inverse sends the root vector of `-αᵢ` to the lowering generator `fᵢ`. -/
@[simp]
theorem presentedLieEquiv_symm_root_reflectionPerm (i : ι) :
    (σ.presentedLieEquiv c bY).symm
      (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))) =
        KacMoody.negativeGenerator (D.realization bY) i := by
  rw [LieEquiv.symm_apply_eq, presentedLieEquiv_negativeGenerator]

end TauCeti.CartanDatum.BaseEquiv
