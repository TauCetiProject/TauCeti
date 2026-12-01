/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Killing
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom
public import TauCeti.Algebra.Lie.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.LinearHom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.Lie.BaseChange.Basic

/-!
# The automorphism group of a finite-dimensional Lie algebra

Let `L` be a finite-dimensional Lie algebra over a field `K` of dimension `n`. Choosing a basis
identifies `L` with `Kⁿ`, transporting the standard representation of `GLₙ` to `L` and hence via
`TauCeti.Comodule.linearHom` to `Hom_K(L ⊗_K L, L)`. The stabilizer of the Lie bracket
`β : L ⊗_K L →ₗ[K] L` in `GLₙ`, formed by `TauCeti.Comodule.stabilizerHopfIdeal`, is a closed
affine subgroup scheme `Aut(L) ⊆ GLₙ`, whose coordinate Hopf algebra is the quotient of `O(GLₙ)`
by `TauCeti.GeneralLinear.lieAutomorphismHopfIdeal`.

Over any field `K`:

* Its `A`-points are characterized via
  `TauCeti.Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint` as the
  invertible linear transformations of `A ⊗_K L` preserving the extended Lie bracket
  (`TauCeti.GeneralLinear.mem_quotientPointsSubgroup_lieAutomorphismHopfIdeal_iff`).
* Differentiating the stabilizer condition via
  `TauCeti.Comodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff` identifies the Lie algebra of
  `Aut(L)` with the Lie algebra `LieDerivation K L L` of derivations of `L`
  (`TauCeti.GeneralLinear.lieAutomorphismLieEquiv`).

Over an algebraically closed field `K`, taking the identity component yields a connected finite-type
coordinate Hopf algebra `O(Aut(L)°)` (`TauCeti.GeneralLinear.lieAutomorphismIdentityComponent`)
whose spectrum is the identity-component group scheme `Aut(L)°`. By
`TauCeti.HopfIdeal.lieSubalgebra_identityComponentHopfIdeal_eq_top`, the identity component has the
same tangent Lie algebra as `Aut(L)`. When `L` has nondegenerate Killing form, every derivation of
`L` is inner (`LieDerivation.IsKilling.exists_eq_ad`), so `Lie(Aut(L)°) ≃ₗ⁅K⁆ L`
(`TauCeti.GeneralLinear.lieAutomorphismIdentityComponentCotangentDualLieEquiv`). In particular,
every finite-dimensional Lie algebra with nondegenerate Killing form over an algebraically closed
field is realized as the tangent Lie algebra of a connected finite-type affine algebraic group.

## Main declarations

* `TauCeti.GeneralLinear.standardComoduleOnLieAlgebra`: the `O(GLₙ)`-comodule structure on `L`.
* `TauCeti.GeneralLinear.lieAutomorphismHopfIdeal`: the Hopf ideal in `O(GLₙ)` cutting out `Aut(L)`.
* `TauCeti.GeneralLinear.mem_quotientPointsSubgroup_lieAutomorphismHopfIdeal_iff`:
  functor-of-points characterization of `Aut(L)`.
* `TauCeti.GeneralLinear.lieAutomorphismLieEquiv`: `Lie(Aut(L)) ≃ₗ⁅K⁆ LieDerivation K L L`.
* `TauCeti.GeneralLinear.lieAutomorphismGroup` and
  `TauCeti.GeneralLinear.lieAutomorphismIdentityComponent`: the coordinate Hopf algebras of `Aut(L)`
  and `Aut(L)°`, whose prime spectra represent those affine algebraic groups.
* `TauCeti.GeneralLinear.lieAutomorphismIdentityComponentCotangentDualLieEquiv`: when `L` has
  nondegenerate Killing form, `(CotangentSpace K O(Aut(L)°))* ≃ₗ⁅K⁆ L`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a, 10.a, and Chapter 10.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v

noncomputable section

section Definition

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- The basis equivalence `L ≃ₗ[K] Kⁿ` used to embed `Aut(L)` into `GLₙ`. -/
private def lieBasisEquiv : L ≃ₗ[K] (Fin (Module.finrank K L) → K) :=
  (Module.finBasis K L).equivFun

/-- The `O(GLₙ)`-comodule structure on `L`, transported from the standard comodule on `Kⁿ` via
`Module.finBasis K L`. -/
@[implicit_reducible]
def standardComoduleOnLieAlgebra :
    Comodule K (coordinateHopfAlgebra K (Module.finrank K L)) L :=
  let _ := standardComodule K (Module.finrank K L)
  Comodule.Transport (lieBasisEquiv K L).symm

/-- The coaction of `standardComoduleOnLieAlgebra` is transported from the standard comodule along
`Module.finBasis K L`. -/
theorem standardComoduleOnLieAlgebra_coact (x : L) :
    (standardComoduleOnLieAlgebra K L).coact x =
      let _ := standardComodule K (Module.finrank K L)
      TensorProduct.map (Module.finBasis K L).equivFun.symm.toLinearMap LinearMap.id
        (Comodule.coact (R := K) (C := coordinateHopfAlgebra K (Module.finrank K L))
          ((Module.finBasis K L).equivFun x)) := by
  unfold standardComoduleOnLieAlgebra
  let _ := standardComodule K (Module.finrank K L)
  exact Comodule.transport_coact_apply (lieBasisEquiv K L).symm x

/-- **The defining Hopf ideal of `Aut(L)`.** It cuts out the stabilizer of the Lie bracket
`L ⊗_K L →ₗ[K] L` inside `GLₙ`, where `n = finrank K L`. -/
def lieAutomorphismHopfIdeal :
    HopfIdeal K (coordinateHopfAlgebra K (Module.finrank K L)) :=
  letI := standardComoduleOnLieAlgebra K L
  letI := Comodule.tensor (R := K) (C := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L) (N := L)
  letI := Comodule.linearHom (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L ⊗[K] L) (N := L)
  Comodule.stabilizerHopfIdeal K (coordinateHopfAlgebra K (Module.finrank K L))
    (TauCeti.lieBracketLinearMap K L)

/-- The defining formula for `lieAutomorphismHopfIdeal` as the stabilizer Hopf ideal of the Lie
bracket linear map. -/
theorem lieAutomorphismHopfIdeal_def :
    lieAutomorphismHopfIdeal K L =
      (letI := standardComoduleOnLieAlgebra K L
       letI := Comodule.tensor (R := K) (C := coordinateHopfAlgebra K (Module.finrank K L))
         (M := L) (N := L)
       letI := Comodule.linearHom (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
         (M := L ⊗[K] L) (N := L)
       Comodule.stabilizerHopfIdeal K (coordinateHopfAlgebra K (Module.finrank K L))
         (TauCeti.lieBracketLinearMap K L)) := by
  unfold lieAutomorphismHopfIdeal
  rfl

/-- An `A`-point of `GLₙ` lies in `Aut(L)` if and only if its action on `A ⊗_K L` preserves the
extended Lie bracket. -/
theorem mem_quotientPointsSubgroup_lieAutomorphismHopfIdeal_iff
    {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {A : Type*} [CommRing A] [Algebra K A]
    (g : WithConv (coordinateHopfAlgebra K (Module.finrank K L) →ₐ[K] A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.of K (coordinateHopfAlgebra K (Module.finrank K L)))
        (lieAutomorphismHopfIdeal K L) (CommAlgCat.of K A) ↔
      letI := standardComoduleOnLieAlgebra K L
      ∀ u v : A ⊗[K] L,
        Comodule.endOfPoint L g.ofConv ⁅u, v⁆ =
          ⁅Comodule.endOfPoint L g.ofConv u, Comodule.endOfPoint L g.ofConv v⁆ := by
  let _ := standardComoduleOnLieAlgebra K L
  let _ := Comodule.tensor (R := K) (C := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L) (N := L)
  let _ := Comodule.linearHom (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L ⊗[K] L) (N := L)
  rw [lieAutomorphismHopfIdeal_def,
    Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint,
    Comodule.endOfPoint_linearHom_one_tmul_eq_iff]
  have hpure (u v : A ⊗[K] L) :
      ((Comodule.endOfPoint L g.ofConv).comp ((TauCeti.lieBracketLinearMap K L).baseChange A))
          ((TensorProduct.AlgebraTensorModule.distribBaseChange K A L L).symm (u ⊗ₜ[A] v)) =
        Comodule.endOfPoint L g.ofConv ⁅u, v⁆ ∧
      (((TauCeti.lieBracketLinearMap K L).baseChange A).comp
          (Comodule.endOfPoint (L ⊗[K] L) g.ofConv))
          ((TensorProduct.AlgebraTensorModule.distribBaseChange K A L L).symm (u ⊗ₜ[A] v)) =
        ⁅Comodule.endOfPoint L g.ofConv u, Comodule.endOfPoint L g.ofConv v⁆ := by
    have ht := LinearMap.congr_fun (Comodule.endOfPoint_tensor (V := L) (W := L) g.ofConv)
      (u ⊗ₜ[A] v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul] at ht
    refine ⟨?_, ?_⟩
    · simp only [LinearMap.comp_apply,
        LieAlgebra.ExtendScalars.lieBracketLinearMap_baseChange_distribBaseChange_symm_tmul]
    · simp only [LinearMap.comp_apply, ← ht,
        LieAlgebra.ExtendScalars.lieBracketLinearMap_baseChange_distribBaseChange_symm_tmul]
  constructor
  · intro h u v
    have he := LinearMap.congr_fun h
      ((TensorProduct.AlgebraTensorModule.distribBaseChange K A L L).symm (u ⊗ₜ[A] v))
    rw [(hpure u v).1, (hpure u v).2] at he
    exact he.symm
  · intro h
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ :=
      (TensorProduct.AlgebraTensorModule.distribBaseChange K A L L).symm.surjective z
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    | tmul u v =>
      rw [(hpure u v).1, (hpure u v).2, h u v]

section LieEquivSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differentiated action `d ↦ Comodule.differential d` identifies `Lie(GLₙ)` with
`End_K(L)`. -/
private def differentialEndLieEquiv {K : Type u} [Field K] {L : Type v}
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    Derivation K (coordinateHopfAlgebra K (Module.finrank K L))
        (Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K (Module.finrank K L)) K) ≃ₗ⁅K⁆
      Module.End K L :=
  (standardComoduleDifferentialEndLieEquiv K (Module.finrank K L)).trans
    (lieBasisEquiv K L).symm.lieConj

/-- On `L`, `differentialEndLieEquiv` acts by the differentiated representation of
`standardComoduleOnLieAlgebra`. -/
private theorem differentialEndLieEquiv_apply {K : Type u} [Field K] {L : Type v}
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (d : Derivation K (coordinateHopfAlgebra K (Module.finrank K L))
      (Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K (Module.finrank K L)) K)) :
    differentialEndLieEquiv (K := K) (L := L) d =
      (letI := standardComoduleOnLieAlgebra K L
       Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L)) d) := by
  let _ := standardComodule K (Module.finrank K L)
  ext x
  simp only [differentialEndLieEquiv, LieEquiv.trans_apply, LinearEquiv.lieConj_apply,
    LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    standardComoduleDifferentialEndLieEquiv_apply]
  unfold standardComoduleOnLieAlgebra
  have htr := Comodule.differential_transport (R := K)
    (H := coordinateHopfAlgebra K (Module.finrank K L)) (lieBasisEquiv K L).symm d x
  simpa only [LinearEquiv.symm_symm] using htr.symm

/-- A tangent vector `d` to `GLₙ` lies in the Lie algebra of `Aut(L)` if and only if its
differentiated action on `L` is a Lie derivation of `L`. -/
theorem mem_lieSubalgebra_lieAutomorphismHopfIdeal_iff
    {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (d : Derivation K (coordinateHopfAlgebra K (Module.finrank K L))
      (Bialgebra.CounitAlgebra K (coordinateHopfAlgebra K (Module.finrank K L)) K)) :
    d ∈ (lieAutomorphismHopfIdeal K L).lieSubalgebra (B := K) ↔
      letI := standardComoduleOnLieAlgebra K L
      ∀ x y : L,
        Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
            d ⁅x, y⁆ =
          ⁅Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
              d x, y⁆ +
            ⁅x, Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
              d y⁆ := by
  let _ := standardComoduleOnLieAlgebra K L
  let _ := Comodule.tensor (R := K) (C := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L) (N := L)
  let _ := Comodule.linearHom (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
    (M := L ⊗[K] L) (N := L)
  rw [lieAutomorphismHopfIdeal_def, Comodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff]
  have htmul (x y : L) :
      (Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L)) d
          (TauCeti.lieBracketLinearMap K L)) (x ⊗ₜ[K] y) =
        Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
            d ⁅x, y⁆ -
          (⁅Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
              d x, y⁆ +
            ⁅x, Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
              d y⁆) := by
    rw [Comodule.differential_linearHom_apply, Comodule.differential_tensor_tmul, map_add,
      TauCeti.lieBracketLinearMap_tmul, TauCeti.lieBracketLinearMap_tmul,
      TauCeti.lieBracketLinearMap_tmul]
  constructor
  · intro h x y
    have hxy := LinearMap.congr_fun h (x ⊗ₜ[K] y)
    rw [htmul, LinearMap.zero_apply, sub_eq_zero] at hxy
    exact hxy
  · intro h
    refine TensorProduct.ext' fun x y ↦ ?_
    rw [htmul, LinearMap.zero_apply, sub_eq_zero]
    exact h x y

/-- **The Lie algebra of `Aut(L)`.** Differentiating the representation on `L` identifies the Lie
algebra of `Aut(L)` with the Lie algebra of derivations of `L`. -/
def lieAutomorphismLieEquiv :
    (lieAutomorphismHopfIdeal K L).lieSubalgebra (B := K) ≃ₗ⁅K⁆ LieDerivation K L L where
  toFun d :=
    letI := standardComoduleOnLieAlgebra K L
    { toLinearMap := Comodule.differential (R := K)
        (H := coordinateHopfAlgebra K (Module.finrank K L)) d.val
      leibniz' := fun x y ↦ by
        have h := (mem_lieSubalgebra_lieAutomorphismHopfIdeal_iff d.val).mp d.property x y
        rw [h, ← lie_skew y (Comodule.differential (R := K)
          (H := coordinateHopfAlgebra K (Module.finrank K L)) d.val x)]
        abel }
  invFun D :=
    ⟨(differentialEndLieEquiv (K := K) (L := L)).symm (D : Module.End K L), by
      rw [mem_lieSubalgebra_lieAutomorphismHopfIdeal_iff]
      intro x y
      let _ := standardComoduleOnLieAlgebra K L
      have h : Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
            ((differentialEndLieEquiv (K := K) (L := L)).symm (D : Module.End K L)) =
          (D : Module.End K L) := by
        rw [← differentialEndLieEquiv_apply, LieEquiv.apply_symm_apply]
      simp only [h]
      simpa [add_comm] using D.apply_lie_eq_add x y⟩
  left_inv d := Subtype.ext <| by
    let _ := standardComoduleOnLieAlgebra K L
    dsimp only
    rw [← differentialEndLieEquiv_apply, LieEquiv.symm_apply_apply]
  right_inv D := LieDerivation.ext fun x ↦ by
    let _ := standardComoduleOnLieAlgebra K L
    have h : Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
          ((differentialEndLieEquiv (K := K) (L := L)).symm (D : Module.End K L)) =
        (D : Module.End K L) := by
      rw [← differentialEndLieEquiv_apply, LieEquiv.apply_symm_apply]
    exact LinearMap.congr_fun h x
  map_add' d₁ d₂ := LieDerivation.ext fun x ↦ by simp
  map_smul' c d := LieDerivation.ext fun x ↦ by simp
  map_lie' {d₁ d₂} := LieDerivation.ext fun x ↦ by
    let _ := standardComoduleOnLieAlgebra K L
    simp [LieSubalgebra.coe_bracket, LieHom.map_lie, LieRing.of_associative_ring_bracket]

/-- Applying `lieAutomorphismLieEquiv` evaluates to the differentiated action on `L`. -/
@[simp]
theorem lieAutomorphismLieEquiv_apply
    (d : (lieAutomorphismHopfIdeal K L).lieSubalgebra (B := K)) (x : L) :
    lieAutomorphismLieEquiv K L d x =
      (letI := standardComoduleOnLieAlgebra K L
       Comodule.differential (R := K) (H := coordinateHopfAlgebra K (Module.finrank K L))
         d.val x) := by
  unfold lieAutomorphismLieEquiv
  rfl

end LieEquivSection

/-- For a Lie algebra with nondegenerate Killing form, `LieDerivation.ad K L` gives a Lie
equivalence `L ≃ₗ⁅K⁆ LieDerivation K L L`. -/
private def adDerivationLieEquiv [LieAlgebra.IsKilling K L] :
    L ≃ₗ⁅K⁆ LieDerivation K L L :=
  LieEquiv.ofBijective (LieDerivation.ad K L)
    ⟨LieDerivation.injective_ad_of_center_eq_bot (LieAlgebra.center_eq_bot K L),
     LieDerivation.IsKilling.exists_eq_ad⟩

/-- Applying `adDerivationLieEquiv` gives the inner derivation `LieDerivation.ad K L`. -/
private theorem adDerivationLieEquiv_apply [LieAlgebra.IsKilling K L] (x : L) :
    adDerivationLieEquiv K L x = LieDerivation.ad K L x :=
  rfl

/-- Applying `LieDerivation.ad K L` to the inverse of `adDerivationLieEquiv` recovers the
derivation. -/
private theorem ad_adDerivationLieEquiv_symm [LieAlgebra.IsKilling K L]
    (D : LieDerivation K L L) :
    LieDerivation.ad K L ((adDerivationLieEquiv K L).symm D) = D :=
  (adDerivationLieEquiv K L).apply_symm_apply D

/-- When `L` has nondegenerate Killing form, the Lie algebra of `Aut(L)` is canonically
Lie-equivalent to `L` itself via the adjoint representation `L ≃ₗ⁅K⁆ LieDerivation K L L`. -/
def lieAutomorphismLieEquivSelf [LieAlgebra.IsKilling K L] :
    (lieAutomorphismHopfIdeal K L).lieSubalgebra (B := K) ≃ₗ⁅K⁆ L :=
  (lieAutomorphismLieEquiv K L).trans (adDerivationLieEquiv K L).symm

/-- `lieAutomorphismLieEquivSelf` maps a tangent vector to the element whose adjoint derivation is
the differentiated action. -/
@[simp]
theorem ad_lieAutomorphismLieEquivSelf [LieAlgebra.IsKilling K L]
    (d : (lieAutomorphismHopfIdeal K L).lieSubalgebra (B := K)) :
    LieDerivation.ad K L (lieAutomorphismLieEquivSelf K L d) = lieAutomorphismLieEquiv K L d :=
  ad_adDerivationLieEquiv_symm K L (lieAutomorphismLieEquiv K L d)

/-- **Coordinate Hopf algebra of `Aut(L)`.**
Its prime spectrum `Spec O(Aut(L))` is the affine automorphism group scheme `Aut(L)` over `K`. -/
abbrev lieAutomorphismGroup : FiniteTypeCommHopfAlgCat.{u, u} K :=
  FiniteTypeCommHopfAlgCat.quotient
    (FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K (Module.finrank K L)))
    (lieAutomorphismHopfIdeal K L)

/-- Defining presentation of the coordinate Hopf algebra of `Aut(L)` as a quotient of `O(GLₙ)`. -/
theorem lieAutomorphismGroup_eq :
    lieAutomorphismGroup K L =
      FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K (Module.finrank K L)))
        (lieAutomorphismHopfIdeal K L) :=
  rfl

/-- The coordinate quotient morphism `O(GLₙ) ⟶ O(Aut(L))`, dual to the closed immersion
`Aut(L) ↪ GLₙ`. -/
def lieAutomorphismGroupCoordinateMap :
    FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K (Module.finrank K L)) ⟶
      lieAutomorphismGroup K L :=
  FiniteTypeCommHopfAlgCat.mkQuotient
    (FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K (Module.finrank K L)))
    (lieAutomorphismHopfIdeal K L)

/-- The kernel of `lieAutomorphismGroupCoordinateMap` is `lieAutomorphismHopfIdeal`. -/
theorem lieAutomorphismGroupCoordinateMap_ker :
    RingHom.ker
        (FiniteTypeCommHopfAlgCat.toBialgHom
          (lieAutomorphismGroupCoordinateMap K L)).toAlgHom.toRingHom =
      (lieAutomorphismHopfIdeal K L).toIdeal := by
  unfold lieAutomorphismGroupCoordinateMap
  exact FiniteTypeCommHopfAlgCat.mkQuotient_ker
    (FiniteTypeCommHopfAlgCat.of K (coordinateHopfAlgebra K (Module.finrank K L)))
    (lieAutomorphismHopfIdeal K L)

/-- The cotangent-dual Lie algebra of `Aut(L)` identified with `LieDerivation K L L` via the
quotient tangent identification. -/
def lieAutomorphismGroupCotangentDualLieEquiv :
    Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismGroup K L)) ≃ₗ⁅K⁆
      LieDerivation K L L :=
  (Derivation.cotangentDualLieEquiv (R := K) (H := lieAutomorphismGroup K L)).trans <|
    ((lieAutomorphismHopfIdeal K L).quotientLieEquiv (B := K)).trans
      (lieAutomorphismLieEquiv K L)

/-- `lieAutomorphismGroupCotangentDualLieEquiv` factors through `Derivation.cotangentDualLieEquiv`,
`HopfIdeal.quotientLieEquiv`, and `lieAutomorphismLieEquiv`. -/
theorem lieAutomorphismGroupCotangentDualLieEquiv_apply
    (x : Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismGroup K L))) :
    lieAutomorphismGroupCotangentDualLieEquiv K L x =
      lieAutomorphismLieEquiv K L
        ((lieAutomorphismHopfIdeal K L).quotientLieEquiv (B := K)
          (Derivation.cotangentDualLieEquiv (R := K) (H := lieAutomorphismGroup K L) x)) := by
  unfold lieAutomorphismGroupCotangentDualLieEquiv
  rfl

section IdentityComponent

variable [IsAlgClosed K]

/-- **Coordinate Hopf algebra of `Aut(L)°`.**
A connected finite-type commutative Hopf algebra over `K` whose spectrum is the identity-component
group scheme `Aut(L)°`. -/
abbrev lieAutomorphismIdentityComponent : FiniteTypeCommHopfAlgCat.{u, u} K :=
  FiniteTypeCommHopfAlgCat.identityComponent (lieAutomorphismGroup K L)

/-- Defining presentation of `lieAutomorphismIdentityComponent` as the identity-component
coordinate Hopf algebra of `Aut(L)`. -/
theorem lieAutomorphismIdentityComponent_eq :
    lieAutomorphismIdentityComponent K L =
      FiniteTypeCommHopfAlgCat.identityComponent (lieAutomorphismGroup K L) :=
  rfl

/-- The coordinate morphism `O(Aut(L)) ⟶ O(Aut(L)°)` cutting out the identity component. -/
def lieAutomorphismIdentityComponentCoordinateMap :
    lieAutomorphismGroup K L ⟶ lieAutomorphismIdentityComponent K L :=
  FiniteTypeCommHopfAlgCat.identityComponentCoordinateMap (lieAutomorphismGroup K L)

/-- The cotangent-dual Lie algebra of `Aut(L)°` identified with `LieDerivation K L L`. -/
def lieAutomorphismIdentityComponentCotangentDualLieEquivDeriv :
    Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismIdentityComponent K L)) ≃ₗ⁅K⁆
      LieDerivation K L L :=
  (HopfIdeal.identityComponentCotangentDualLieEquiv (lieAutomorphismGroup K L)).trans
    (lieAutomorphismGroupCotangentDualLieEquiv K L)

/-- `lieAutomorphismIdentityComponentCotangentDualLieEquivDeriv` factors through
`HopfIdeal.identityComponentCotangentDualLieEquiv` and
`lieAutomorphismGroupCotangentDualLieEquiv`. -/
theorem lieAutomorphismIdentityComponentCotangentDualLieEquivDeriv_apply
    (x : Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismIdentityComponent K L))) :
    lieAutomorphismIdentityComponentCotangentDualLieEquivDeriv K L x =
      lieAutomorphismGroupCotangentDualLieEquiv K L
        (HopfIdeal.identityComponentCotangentDualLieEquiv (lieAutomorphismGroup K L) x) := by
  unfold lieAutomorphismIdentityComponentCotangentDualLieEquivDeriv
  rfl

/-- **The Lie algebra of `Aut(L)°` when `L` has nondegenerate Killing form.** Over an algebraically
closed field, the cotangent dual of `O(Aut(L)°)` is Lie-equivalent to `L`. -/
def lieAutomorphismIdentityComponentCotangentDualLieEquiv [LieAlgebra.IsKilling K L] :
    Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismIdentityComponent K L)) ≃ₗ⁅K⁆ L :=
  (lieAutomorphismIdentityComponentCotangentDualLieEquivDeriv K L).trans
    (adDerivationLieEquiv K L).symm

/-- Applying `LieDerivation.ad K L` after
`lieAutomorphismIdentityComponentCotangentDualLieEquiv` recovers the derivation in
`lieAutomorphismIdentityComponentCotangentDualLieEquivDeriv`. -/
@[simp]
theorem ad_lieAutomorphismIdentityComponentCotangentDualLieEquiv [LieAlgebra.IsKilling K L]
    (x : Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismIdentityComponent K L))) :
    LieDerivation.ad K L (lieAutomorphismIdentityComponentCotangentDualLieEquiv K L x) =
      lieAutomorphismIdentityComponentCotangentDualLieEquivDeriv K L x :=
  ad_adDerivationLieEquiv_symm K L
    (lieAutomorphismIdentityComponentCotangentDualLieEquivDeriv K L x)

/-- The Lie algebra of `Aut(L)°` has nondegenerate Killing form whenever `L` does. -/
instance instIsKillingLieAutomorphismIdentityComponentCotangentDual [LieAlgebra.IsKilling K L] :
    LieAlgebra.IsKilling K
      (Module.Dual K (Bialgebra.CotangentSpace K (lieAutomorphismIdentityComponent K L))) :=
  (lieAutomorphismIdentityComponentCotangentDualLieEquiv K L).symm.isKilling

end IdentityComponent

end Definition

end

end TauCeti.GeneralLinear
