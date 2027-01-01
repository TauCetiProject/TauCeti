/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
import TauCeti.RepresentationTheory.Intertwining.Transport

/-!
# The adjoint representation of a semidirect product

Let `G = Spec H` be an affine group over `R` with Lie algebra `𝔤`, and let a group `Θ` act on `G` by
automorphisms `ρ`. By functoriality `Θ` acts on the points `G(A)`
(`TauCeti.CommHopfAlgCat.pointsAction`) and on `𝔤` (`TauCeti.CommHopfAlgCat.tangentAction`). The
two actions are compatible with the adjoint action of `G(A)` on `A ⊗ 𝔤`:

  `θ • Ad(g) z = Ad(θ • g) (θ • z)`.

So they define a representation of `G(A) ⋊ Θ` on `A ⊗ 𝔤`, in which `(g, θ)` acts as
`z ↦ Ad(g) (θ • z)`. This is the restriction of the adjoint representation of the group `G ⋊ Θ`,
which has the same Lie algebra as `G` if `Θ` is finite. For the dual group of a reductive group over
a local field, with the action of a finite Galois group that preserves a pinning, it is the adjoint
representation of the L-group. Weil–Deligne parameters are defined with this representation.

## Main definitions

* `TauCeti.CommHopfAlgCat.tangentAction`: the action of `Θ` on the Lie algebra of `G`.
* `TauCeti.CommHopfAlgCat.semidirectAdjoint`: the representation of `G(A) ⋊ Θ` on `A ⊗ 𝔤`.
* `TauCeti.CommHopfAlgCat.semidirectAdjointDerivation`: the same representation, on the space of
  derivations, and `TauCeti.CommHopfAlgCat.semidirectAdjointDerivationEquiv`: the equivalence of the
  two.

## Main results

* `TauCeti.CommHopfAlgCat.baseChange_tangentAction_endOfPoint`: compatibility of the action of `Θ`
  with the adjoint action.
* `TauCeti.CommHopfAlgCat.semidirectAdjoint_eq_endOfPoint`: if `θ` acts trivially on `G`, then
  `(g, θ)` acts as `Ad(g)`.
* `AlgHom.rTensor_semidirectAdjoint`: naturality in the coefficient algebra `A`.
* `TauCeti.CommHopfAlgCat.semidirectAdjoint_congr`: the action of `(g, θ)` depends on `θ` only
  through its action on `G`.
* `TauCeti.CommHopfAlgCat.semidirectAdjointDerivation_lie`: the action is by automorphisms of Lie
  algebras.
* `TauCeti.CommHopfAlgCat.semidirectAdjoint_baseChangeAction_cotangentDualTowerEquiv`:
  compatibility with base change.
* `TauCeti.CommHopfAlgCat.semidirectAdjoint_mem_nilpotentConePoints_iff`: the nilpotent cone is
  stable under `G(A) ⋊ Θ`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.2](https://arxiv.org/abs/2102.13459)
* A. Borel, *Automorphic L-functions*, in *Automorphic forms, representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

open Derivation SemidirectProduct

universe u v

attribute [local instance] Derivation.adjointComodule

section TangentAction

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {Θ : Type*} [Monoid Θ]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- An action of `Θ` on the group `Spec H` by automorphisms gives an action of `Θ` on its Lie
algebra: `θ` acts as the differential of the automorphism by which it acts on the points. In
coordinates this automorphism is the composition with the inverse of `ρ θ`. -/
noncomputable def tangentAction (ρ : Θ →* Aut H) : Representation R Θ 𝔤 where
  toFun θ := dualCotangentMap ((ρ θ)⁻¹).asIso.hom.hom
  map_one' := by
    rw [map_one, inv_one, Aut.one_asIso, Iso.refl_hom, hom_id_eq_bialgHom_id,
      dualCotangentMap_id, Module.End.one_eq_id]
  map_mul' θ θ' := by
    rw [map_mul, mul_inv_rev, Aut.mul_asIso, Iso.trans_hom, CommHopfAlgCat.hom_comp,
      dualCotangentMap_comp, Module.End.mul_eq_comp]

/-- An element of `Θ` acts on the Lie algebra as a differential. -/
theorem tangentAction_apply (ρ : Θ →* Aut H) (θ : Θ) :
    tangentAction ρ θ = dualCotangentMap ((ρ θ)⁻¹).asIso.hom.hom :=
  (rfl)

/-- Elements that act in the same way on the group act in the same way on the Lie algebra. -/
theorem tangentAction_congr {Θ' : Type*} [Monoid Θ'] {ρ : Θ →* Aut H} {ρ' : Θ' →* Aut H} {θ : Θ}
    {θ' : Θ'} (h : ρ' θ' = ρ θ) : tangentAction ρ' θ' = tangentAction ρ θ := by
  rw [tangentAction_apply, tangentAction_apply, h]

/-- An element of `Θ` that acts trivially on the group acts trivially on the Lie algebra. -/
theorem tangentAction_eq_one {ρ : Θ →* Aut H} {θ : Θ} (hθ : ρ θ = 1) : tangentAction ρ θ = 1 := by
  rw [tangentAction_congr (ρ := ρ) (θ := 1) (by rw [hθ, map_one]), map_one]

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {A : Type*} [CommRing A] [Algebra R A]

/-- **The actions of `Θ` and of the points on the Lie algebra are compatible**:
`θ • Ad(g) z = Ad(θ • g) (θ • z)`. -/
theorem baseChange_tangentAction_endOfPoint (ρ : Θ →* Aut H) (θ : Θ) (g : WithConv (H →ₐ[R] A))
    (z : A ⊗[R] 𝔤) :
    (tangentAction ρ θ).baseChange A (Comodule.endOfPoint 𝔤 g.ofConv z) =
      Comodule.endOfPoint 𝔤 (pointsAction ρ A θ g).ofConv
        ((tangentAction ρ θ).baseChange A z) := by
  rw [pointsAction_apply, tangentAction_apply]
  simp only [LinearMap.baseChange_eq_lTensor]
  exact BialgHom.lTensor_dualCotangentMap_endOfPoint _ g z

end TangentAction

section SemidirectAdjoint

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {Θ : Type*} [Group Θ]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **The adjoint representation of a semidirect product.** If `Θ` acts on the group `Spec H` by
automorphisms, then `(g, θ)` in the semidirect product of the `A`-points by `Θ` acts on `A ⊗ 𝔤` as
`z ↦ Ad(g) (θ • z)`. -/
noncomputable def semidirectAdjoint (ρ : Θ →* Aut H) (A : Type*) [CommRing A] [Algebra R A] :
    Representation A (WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ) (A ⊗[R] 𝔤) where
  toFun x := Comodule.endOfPoint 𝔤 x.left.ofConv ∘ₗ (tangentAction ρ x.right).baseChange A
  map_one' := by
    ext
    simp
  map_mul' x y := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [mul_left, mul_right, LinearMap.comp_apply, map_mul,
      Comodule.endOfPoint_convMul, Module.End.mul_eq_comp, LinearMap.baseChange_comp,
      baseChange_tangentAction_endOfPoint]

variable {A : Type*} [CommRing A] [Algebra R A]

theorem semidirectAdjoint_apply (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ) (z : A ⊗[R] 𝔤) :
    semidirectAdjoint ρ A x z =
      Comodule.endOfPoint 𝔤 x.left.ofConv ((tangentAction ρ x.right).baseChange A z) :=
  (rfl)

/-- The points act through the adjoint representation. -/
@[simp]
theorem semidirectAdjoint_inl (ρ : Θ →* Aut H) (g : WithConv (H →ₐ[R] A)) :
    semidirectAdjoint ρ A (inl g) = Comodule.endOfPoint 𝔤 g.ofConv := by
  ext
  simp [semidirectAdjoint_apply]

/-- The group `Θ` acts through its action on the Lie algebra. -/
@[simp]
theorem semidirectAdjoint_inr (ρ : Θ →* Aut H) (θ : Θ) :
    semidirectAdjoint ρ A (inr θ) = (tangentAction ρ θ).baseChange A := by
  ext
  simp [semidirectAdjoint_apply]

/-- An element of the semidirect product whose component in `Θ` acts trivially on the group acts on
the Lie algebra through its component in the group of points. -/
theorem semidirectAdjoint_eq_endOfPoint {ρ : Θ →* Aut H}
    {x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ} (hx : ρ x.right = 1) :
    semidirectAdjoint ρ A x = Comodule.endOfPoint 𝔤 x.left.ofConv := by
  ext
  simp [semidirectAdjoint_apply, tangentAction_eq_one hx]

/-- Two elements of semidirect products by groups `Θ` and `Θ'`, with the same component in the group
of points and with components in `Θ` and `Θ'` that act in the same way on the group, act in the same
way on the Lie algebra. -/
theorem semidirectAdjoint_congr {Θ' : Type*} [Group Θ'] {ρ : Θ →* Aut H} {ρ' : Θ' →* Aut H}
    {x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ}
    {x' : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ' A] Θ'} (hl : x'.left = x.left)
    (hr : ρ' x'.right = ρ x.right) : semidirectAdjoint ρ' A x' = semidirectAdjoint ρ A x :=
  LinearMap.ext fun z ↦ by
    rw [semidirectAdjoint_apply, semidirectAdjoint_apply, hl, tangentAction_congr hr]

/-- The adjoint representation of the semidirect product is natural in the coefficient algebra. -/
theorem _root_.AlgHom.rTensor_semidirectAdjoint {B : Type*} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (ρ : Θ →* Aut H) (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ)
    (z : A ⊗[R] 𝔤) :
    f.toLinearMap.rTensor 𝔤 (semidirectAdjoint ρ A x z) =
      semidirectAdjoint ρ B ⟨AlgHom.mapValue f x.left, x.right⟩ (f.toLinearMap.rTensor 𝔤 z) := by
  simp only [semidirectAdjoint_apply, LinearMap.baseChange_eq_lTensor]
  have h := LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint 𝔤 f x.left.ofConv)
    ((tangentAction ρ x.right).lTensor A z)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at h
  rw [h, ← LinearMap.lTensor_rTensor_comm, AlgHom.mapValue_apply, WithConv.ofConv_toConv]

/-- In terms of derivations, the element `(g, θ)` acts on the Lie algebra as the composite of
`Ad(g)` and the differential of the automorphism `θ` of the group. -/
theorem tangentScalarExtensionEquiv_semidirectAdjoint (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ) (z : A ⊗[R] 𝔤) :
    tangentScalarExtensionEquiv (semidirectAdjoint ρ A x z) =
      adjointRepresentation R H A x.left
        (derivationComp ((ρ x.right)⁻¹).asIso.hom.hom (tangentScalarExtensionEquiv z)) := by
  rw [semidirectAdjoint_apply, adjointRepresentation_apply,
    pointInCounitAlgebra_eq_pointsMulEquiv_symm, tangentAction_apply,
    LinearMap.baseChange_eq_lTensor, ← tangentScalarExtensionEquiv_lTensor_dualCotangentMap,
    adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv]

variable (A) in
/-- **The adjoint representation of a semidirect product on derivations.** This is the
representation `semidirectAdjoint`, on the Lie algebra of `Spec H` with values in `A` as a space of
derivations. -/
noncomputable def semidirectAdjointDerivation (ρ : Θ →* Aut H) :
    Representation A (WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ)
      (Derivation R H (Bialgebra.CounitAlgebra R H A)) :=
  (semidirectAdjoint ρ A).transport tangentScalarExtensionEquiv

/-- The isomorphism of `A ⊗ 𝔤` with the space of derivations intertwines `semidirectAdjoint` and
`semidirectAdjointDerivation`. -/
@[simp]
theorem semidirectAdjointDerivation_tangentScalarExtensionEquiv (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ) (z : A ⊗[R] 𝔤) :
    semidirectAdjointDerivation A ρ x (tangentScalarExtensionEquiv z) =
      tangentScalarExtensionEquiv (semidirectAdjoint ρ A x z) := by
  simp [semidirectAdjointDerivation]

variable (A) in
/-- The isomorphism of `A ⊗ 𝔤` with the space of derivations, as an equivalence of representations
from `semidirectAdjoint` to `semidirectAdjointDerivation`. -/
noncomputable def semidirectAdjointDerivationEquiv (ρ : Θ →* Aut H) :
    (semidirectAdjoint ρ A).Equiv (semidirectAdjointDerivation A ρ) :=
  Representation.transportEquiv _ tangentScalarExtensionEquiv

/-- The equivalence `semidirectAdjointDerivationEquiv` acts by `tangentScalarExtensionEquiv`. -/
@[simp]
theorem semidirectAdjointDerivationEquiv_apply (ρ : Θ →* Aut H) (z : A ⊗[R] 𝔤) :
    semidirectAdjointDerivationEquiv A ρ z = tangentScalarExtensionEquiv z :=
  Representation.transportEquiv_apply _ _ z

/-- The element `(g, θ)` acts on derivations as the composite of `Ad(g)` and the differential of the
automorphism `θ` of the group. -/
theorem semidirectAdjointDerivation_apply (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H A)) :
    semidirectAdjointDerivation A ρ x d = adjointRepresentation R H A x.left
      (derivationComp ((ρ x.right)⁻¹).asIso.hom.hom d) := by
  obtain ⟨z, rfl⟩ := tangentScalarExtensionEquiv.surjective d
  rw [semidirectAdjointDerivation_tangentScalarExtensionEquiv,
    tangentScalarExtensionEquiv_semidirectAdjoint]

/-- The points act on derivations through the adjoint representation. -/
@[simp]
theorem semidirectAdjointDerivation_inl (ρ : Θ →* Aut H) (g : WithConv (H →ₐ[R] A)) :
    semidirectAdjointDerivation A ρ (inl g) = adjointRepresentation R H A g := by
  ext1 d
  obtain ⟨z, rfl⟩ := tangentScalarExtensionEquiv.surjective d
  rw [semidirectAdjointDerivation_tangentScalarExtensionEquiv, semidirectAdjoint_inl,
    adjointRepresentation_apply, pointInCounitAlgebra_eq_pointsMulEquiv_symm,
    adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv]

/-- The group `Θ` acts on derivations through the differentials of its automorphisms of the group.
-/
@[simp]
theorem semidirectAdjointDerivation_inr (ρ : Θ →* Aut H) (θ : Θ)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H A)) :
    semidirectAdjointDerivation A ρ (inr θ) d = derivationComp ((ρ θ)⁻¹).asIso.hom.hom d := by
  rw [semidirectAdjointDerivation_apply, left_inr, right_inr, map_one, one_apply_eq_self]

/-- The semidirect product acts on the Lie algebra by automorphisms of Lie algebras. -/
theorem semidirectAdjointDerivation_lie (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ)
    (d d' : Derivation R H (Bialgebra.CounitAlgebra R H A)) :
    semidirectAdjointDerivation A ρ x ⁅d, d'⁆ =
      ⁅semidirectAdjointDerivation A ρ x d, semidirectAdjointDerivation A ρ x d'⁆ := by
  simp only [semidirectAdjointDerivation_apply, adjointRepresentation_apply,
    ← derivationCompLieHom_apply, LieHom.map_lie, adDerivation_lie]

end SemidirectAdjoint

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {H : _root_.CommHopfAlgCat.{v} R}
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The action of `Θ` on the Lie algebra commutes with base change. -/
theorem baseChange_tangentAction_cotangentDualTowerEquiv {Θ : Type*} [Monoid Θ] (ρ : Θ →* Aut H)
    (θ : Θ) {A : Type*} [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    (tangentAction (baseChangeAction S ρ) θ).baseChange A (cotangentDualTowerEquiv R S H A z) =
      cotangentDualTowerEquiv R S H A ((tangentAction ρ θ).baseChange A z) := by
  have h : tangentAction (baseChangeAction S ρ) θ = Derivation.dualCotangentMap
      (Bialgebra.TensorProduct.map (BialgHom.id S S) (ρ θ).asIso.inv.hom) := by
    rw [tangentAction_apply, Aut.inv_asIso, Iso.symm_hom, baseChangeAction_asIso_inv,
      hom_baseChangeMap]
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    simp [h, tangentAction_apply, ← dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul]

variable [Module.Finite S (Bialgebra.CotangentSpace S (S ⊗[R] H))]
  [Module.Projective S (Bialgebra.CotangentSpace S (S ⊗[R] H))]

/-- **The adjoint representation of a semidirect product commutes with base change**: the point of
the base change of `Spec H` given by `g`, together with `θ`, acts on `A ⊗ 𝔤_S` as `(g, θ)` acts on
`A ⊗ 𝔤`. -/
theorem semidirectAdjoint_baseChangeAction_cotangentDualTowerEquiv {Θ : Type*} [Group Θ]
    (ρ : Θ →* Aut H) {A : Type (max u v)} [CommRing A] [Algebra S A] [Algebra R A]
    [IsScalarTower R S A] (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ)
    (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    semidirectAdjoint (baseChangeAction S ρ) A
        ⟨AlgHom.baseChangePointsMulEquiv x.left, x.right⟩ (cotangentDualTowerEquiv R S H A z) =
      cotangentDualTowerEquiv R S H A (semidirectAdjoint ρ A x z) := by
  rw [semidirectAdjoint_apply, semidirectAdjoint_apply,
    baseChange_tangentAction_cotangentDualTowerEquiv, AlgHom.baseChangePointsMulEquiv_apply_ofConv]
  -- The carrier of the bundled base change of `H` is `S ⊗[R] H` by definition.
  exact endOfPoint_liftEquiv_cotangentDualTowerEquiv x.left.ofConv _

end BaseChange

section Cone

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {Θ : Type*} [Group Θ]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] {A : Type*} [CommRing A] [Algebra k A]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- The nilpotent cone is stable under the semidirect product of the points by `Θ`. -/
@[simp]
theorem semidirectAdjoint_mem_nilpotentConePoints_iff (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[k] A) ⋊[pointsAction ρ A] Θ) {z : A ⊗[k] 𝔤} :
    semidirectAdjoint ρ A x z ∈ nilpotentConePoints k H A ↔ z ∈ nilpotentConePoints k H A := by
  -- It is enough to prove one implication for all `x`, because `x` is invertible.
  have h (y : WithConv (H →ₐ[k] A) ⋊[pointsAction ρ A] Θ) {w : A ⊗[k] 𝔤}
      (hw : w ∈ nilpotentConePoints k H A) :
      semidirectAdjoint ρ A y w ∈ nilpotentConePoints k H A := by
    rw [semidirectAdjoint_apply, AlgHom.endOfPoint_mem_nilpotentConePoints_iff, tangentAction_apply]
    exact BialgHom.baseChange_dualCotangentMap_mem_nilpotentConePoints _ hw
  refine ⟨fun hz ↦ ?_, h x⟩
  simpa using h x⁻¹ hz

/-- Every element of the semidirect product maps the nilpotent cone to itself. -/
theorem mapsTo_semidirectAdjoint_nilpotentConePoints (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[k] A) ⋊[pointsAction ρ A] Θ) :
    Set.MapsTo (semidirectAdjoint ρ A x) (nilpotentConePoints k H A) (nilpotentConePoints k H A) :=
  fun _ ↦ (semidirectAdjoint_mem_nilpotentConePoints_iff ρ x).mpr

end Cone

end TauCeti.CommHopfAlgCat
