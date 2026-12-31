/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Induced
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Induction
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule

/-!
# Representations induced from one factor of a power

Let `U` be a subgroup of a finite group `Γ`, let `U` act on an affine group `G = Spec H` over a
commutative ring `R` through `ρ : U →* Aut H`, and let `Γ` act on the power `G ^ (Γ ⧸ U)` by the
induced action `CommHopfAlgCat.inducedAction ρ s`, for a left transversal `s` of `U`. The projection
of the power to the factor of the coset of `1` is equivariant for `U`, so it gives a homomorphism
`G ^ (Γ ⧸ U) ⋊ U → G ⋊ U`. This file pulls back a representation `V` of `G ⋊ U` along this
homomorphism and induces the result from `G ^ (Γ ⧸ U) ⋊ U` to `G ^ (Γ ⧸ U) ⋊ Γ`.

For `R = ℂ` this is a construction of representations of the L-group of a Weil restriction. Let
`E/F` be a finite separable extension, `Γ` the Galois group of a finite Galois extension of `F` that
contains `E`, and `U` the subgroup that fixes `E`. If `G` is the dual group of a reductive group
`G'` over `E` that splits over the large field, then `G ^ (Γ ⧸ U)` with the induced action is the
dual group of `Res_{E/F} G'`. The construction gives a representation of the L-group of
`Res_{E/F} G'` of dimension `[E : F] * dim V` for each representation `V` of the L-group of `G'`.

The group `G ⋊ U` itself is a subgroup of `G ^ (Γ ⧸ U) ⋊ Γ`, but in general its index is infinite,
and induction from it does not preserve finite dimension.

## Main definitions

* `TauCeti.ConstantGroup.factorProjection`: the homomorphism `G ^ (Γ ⧸ U) ⋊ U → G ⋊ U` on coordinate
  Hopf algebras.
* `TauCeti.ConstantGroup.factorInduced`: the representation of `G ^ (Γ ⧸ U) ⋊ Γ` induced from the
  pullback of a representation of `G ⋊ U`.
* `TauCeti.ConstantGroup.factorInducedInlHom`: the morphism from its restriction to `G ^ (Γ ⧸ U)`
  to the direct sum of the pullbacks of `V` along the projections to the factors.

## Main results

* `TauCeti.ConstantGroup.finrank_factorInduced`: the rank is `[Γ : U]` times the rank of `V`.
* `TauCeti.ConstantGroup.factorInducedInlHom_bijective`: the restriction to `G ^ (Γ ⧸ U)` is the
  direct sum over the factors.
* `TauCeti.ConstantGroup.weightSpace_factorInduced_ne_bot_iff` and
  `TauCeti.ConstantGroup.weightSpace_factorInduced_ne_bot_iff_exists_eq`: each weight is a weight
  of `V`, placed in one of the factors.

## References

* A. Borel, *Automorphic L-functions*, §§4–5, for the L-group of a Weil restriction.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, for the use of such representations to test temperedness.
-/

public section

open CategoryTheory CommHopfAlgCat

namespace TauCeti.ConstantGroup

open TauCeti.CommHopfAlgCat TauCeti.Comodule

universe u

noncomputable section

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Γ : Type u} [Group Γ]
  [Finite Γ] {U : Subgroup Γ} (ρ : U →* Aut H) (s : U.LeftTransversal)

/-- **The projection to one factor.** The homomorphism `G ^ (Γ ⧸ U) ⋊ U → G ⋊ U`, on coordinate Hopf
algebras, that is the identity on `U` and the equivariant projection
`CommHopfAlgCat.includeBaseFactor` to the factor of the coset of `1`. -/
def factorProjection : (action ρ).coordinateHopfAlgebra ⟶
    (action ((inducedAction.{u, u} ρ s).comp U.subtype)).coordinateHopfAlgebra :=
  mapNormal (includeBaseFactor.{u, u} ρ s) fun x ↦ by
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, includeBaseFactor_inducedAction_coe.{u, u}]

/-- The projection to one factor is a case of `TauCeti.ConstantGroup.mapNormal`. -/
theorem factorProjection_def : factorProjection ρ s =
    mapNormal (includeBaseFactor.{u, u} ρ s) fun x ↦ by
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply,
        includeBaseFactor_inducedAction_coe.{u, u}] :=
  (rfl)

/-- The projection to one factor restricts to `CommHopfAlgCat.includeBaseFactor` on
`G ^ (Γ ⧸ U)`. -/
@[reassoc (attr := simp)]
theorem factorProjection_comp_coordinateInl :
    factorProjection ρ s ≫
        (action ((inducedAction.{u, u} ρ s).comp U.subtype)).coordinateInl =
      (action ρ).coordinateInl ≫ includeBaseFactor.{u, u} ρ s := by
  rw [factorProjection, mapNormal_comp_coordinateInl]

/-- The projection to one factor is the identity on `U`. -/
@[reassoc (attr := simp)]
theorem factorProjection_comp_coordinateInr :
    factorProjection ρ s ≫
        (action ((inducedAction.{u, u} ρ s).comp U.subtype)).coordinateInr =
      (action ρ).coordinateInr := by
  rw [factorProjection, mapNormal_comp_coordinateInr]

/-- The projection to one factor commutes with the projections to `U`. -/
@[reassoc (attr := simp)]
theorem coordinateRightHom_comp_factorProjection :
    (action ρ).coordinateRightHom ≫ factorProjection ρ s =
      (action ((inducedAction.{u, u} ρ s).comp U.subtype)).coordinateRightHom := by
  rw [factorProjection, coordinateRightHom_comp_mapNormal]

/-- Let `r` be the representative of the coset `t`. Conjugation by `r⁻¹` on `G ^ (Γ ⧸ U)`, followed
by the projection to the factor of the coset of `1`, is the projection to the factor `t`. -/
@[reassoc (attr := simp)]
theorem factorProjection_comp_coordinateInlConj (t : Γ ⧸ U) :
    factorProjection ρ s ≫ coordinateInlConj (inducedAction.{u, u} ρ s) U.subtype
        (U.leftTransversalRep s t)⁻¹ =
      (action ρ).coordinateInl ≫ includeFactor R (fun _ : Γ ⧸ U ↦ H) t := by
  rw [factorProjection, mapNormal_comp_coordinateInlConj, inv_inv,
    includeBaseFactor_inducedAction_leftTransversalRep.{u, u}]

section Module

variable (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R (action ρ).coordinateHopfAlgebra V]

/-- The conjugate by `r⁻¹` of the pullback of `V` to `G ^ (Γ ⧸ U) ⋊ U`, where `r` is the
representative of the coset `t`, is the pullback of `V` along the projection to the factor `t`. -/
theorem corestrict_coordinateInlConj_corestrict_factorProjection (t : Γ ⧸ U) :
    letI := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
    Corestrict (M := V) (coordinateInlConj (inducedAction.{u, u} ρ s) U.subtype
        (U.leftTransversalRep s t)⁻¹).hom.toCoalgHom =
      Corestrict (M := V)
        ((action ρ).coordinateInl ≫ includeFactor R (fun _ : Γ ⧸ U ↦ H) t).hom.toCoalgHom := by
  rw [← factorProjection_comp_coordinateInlConj ρ s t, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_toCoalgHom]
  ext1
  simp only [corestrict_coact, corestrictCoact_comp]

variable [Module.Flat R H]

/-- **The representation induced from one factor.** The representation `V` of `G ⋊ U` is pulled back
to `G ^ (Γ ⧸ U) ⋊ U` along the projection to the factor of the coset of `1`, and then induced to
`G ^ (Γ ⧸ U) ⋊ Γ`. -/
abbrev factorInduced :=
  letI := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  induced (restrictActing (inducedAction.{u, u} ρ s) U.subtype).hom.toCoalgHom V

/-- **The rank of the representation induced from one factor** is `[Γ : U]` times the rank of
`V`. -/
theorem finrank_factorInduced [StrongRankCondition R] [Module.Free R V] :
    Module.finrank R (factorInduced ρ s V) = U.index * Module.finrank R V := by
  let := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  rw [factorInduced, finrank_induced_restrictActing _ U.subtype_injective, U.range_subtype]

/-- If `V` is finite over `R`, then so is the representation induced from one factor. -/
instance finite_factorInduced [Module.Finite R V] : Module.Finite R (factorInduced ρ s V) :=
  letI := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  finite_induced_restrictActing _ U.subtype_injective V

section Restriction

variable [Fintype (Γ ⧸ U)] [DecidableEq (Γ ⧸ U)]

/-- **The restriction to the normal factor.** The restriction to `G ^ (Γ ⧸ U)` of the representation
induced from one factor maps to the direct sum over the cosets `t` of the pullbacks of `V` along the
projections to the factors `t`. The component at `t` is the evaluation at `r⁻¹`, for the
representative `r` of `t`. This is an isomorphism, by
`TauCeti.ConstantGroup.factorInducedInlHom_bijective`. -/
def factorInducedInlHom :
    letI := Corestrict (M := factorInduced ρ s V)
      (action (inducedAction.{u, u} ρ s)).coordinateInl.hom.toCoalgHom
    letI := pi (fun _ : Γ ⧸ U ↦ V) fun t ↦ Corestrict (M := V)
      ((action ρ).coordinateInl ≫ includeFactor R (fun _ : Γ ⧸ U ↦ H) t).hom.toCoalgHom
    Hom R (tensorPower R H (Γ ⧸ U)) (factorInduced ρ s V) (Γ ⧸ U → V) :=
  letI := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  letI := Corestrict (M := factorInduced ρ s V)
    (action (inducedAction.{u, u} ρ s)).coordinateInl.hom.toCoalgHom
  -- This is `inducedInlHom` for the representatives `r⁻¹`. The two coactions on `Γ ⧸ U → V` are
  -- equal, but not by definition, so the linear map and its property are taken apart.
  letI L : {L : factorInduced ρ s V →ₗ[R] (Γ ⧸ U → V) //
      TensorProduct.map L LinearMap.id ∘ₗ coact =
        (pi (fun _ : Γ ⧸ U ↦ V) fun t ↦ Corestrict (M := V)
          (coordinateInlConj (inducedAction.{u, u} ρ s) U.subtype
            (U.leftTransversalRep s t)⁻¹).hom.toCoalgHom).coact ∘ₗ L} :=
    letI := pi (fun _ : Γ ⧸ U ↦ V) fun t ↦ Corestrict (M := V)
      (coordinateInlConj (inducedAction.{u, u} ρ s) U.subtype
        (U.leftTransversalRep s t)⁻¹).hom.toCoalgHom
    letI f := inducedInlHom (inducedAction.{u, u} ρ s) U.subtype V
      fun t : Γ ⧸ U ↦ (U.leftTransversalRep s t)⁻¹
    ⟨f.toLinearMap, f.map_coact⟩
  letI := pi (fun _ : Γ ⧸ U ↦ V) fun t ↦ Corestrict (M := V)
    ((action ρ).coordinateInl ≫ includeFactor R (fun _ : Γ ⧸ U ↦ H) t).hom.toCoalgHom
  { toLinearMap := L.val
    map_coact := L.property.trans <|
      congrArg (fun c ↦ (pi (fun _ : Γ ⧸ U ↦ V) c).coact ∘ₗ L.val) <|
        funext (corestrict_coordinateInlConj_corestrict_factorProjection ρ s V) }

-- This is not `@[simp]`: `simp` rewrites the carrier of `coordinateHopfAlgebra` in the type of the
-- left-hand side.
/-- The component of `factorInducedInlHom` at the coset `t` is the value at `r⁻¹`, where `r` is the
representative of `t`. -/
theorem factorInducedInlHom_apply (F : factorInduced ρ s V) (t : Γ ⧸ U) :
    letI := Corestrict (M := factorInduced ρ s V)
      (action (inducedAction.{u, u} ρ s)).coordinateInl.hom.toCoalgHom
    letI := pi (fun _ : Γ ⧸ U ↦ V) fun t ↦ Corestrict (M := V)
      ((action ρ).coordinateInl ≫ includeFactor R (fun _ : Γ ⧸ U ↦ H) t).hom.toCoalgHom
    factorInducedInlHom ρ s V F t = TensorProduct.lid R V
      (pointCochain V (semidirectPoint (inducedAction.{u, u} ρ s) R
        (SemidirectProduct.inr (U.leftTransversalRep s t)⁻¹)).ofConv F) := by
  let := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  -- By definition `factorInducedInlHom` has the linear map of `inducedInlHom` for the
  -- representatives `r⁻¹`. The two differ only in the coaction on `Γ ⧸ U → V`.
  exact inducedInlHom_apply (inducedAction.{u, u} ρ s) (j := U.subtype) (M := V)
    (t := fun t ↦ (U.leftTransversalRep s t)⁻¹) F t

/-- The restriction to `G ^ (Γ ⧸ U)` of the representation induced from one factor is the direct sum
of the pullbacks of `V` along the projections to the factors. -/
theorem factorInducedInlHom_bijective :
    letI := Corestrict (M := factorInduced ρ s V)
      (action (inducedAction.{u, u} ρ s)).coordinateInl.hom.toCoalgHom
    letI := pi (fun _ : Γ ⧸ U ↦ V) fun t ↦ Corestrict (M := V)
      ((action ρ).coordinateInl ≫ includeFactor R (fun _ : Γ ⧸ U ↦ H) t).hom.toCoalgHom
    Function.Bijective (factorInducedInlHom ρ s V) := by
  let := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  convert inducedInlHom_bijective (inducedAction.{u, u} ρ s) (j := U.subtype) (M := V)
    (t := fun t ↦ (U.leftTransversalRep s t)⁻¹) (U.bijective_mul_leftTransversalRep_inv s) using 1
  funext F t
  rw [factorInducedInlHom_apply]
  exact (inducedInlHom_apply (inducedAction.{u, u} ρ s) (j := U.subtype) (M := V)
    (t := fun t ↦ (U.leftTransversalRep s t)⁻¹) F t).symm

end Restriction

/-- **The weights of the representation induced from one factor.** Let a homomorphism
`D(X) → G ^ (Γ ⧸ U)` be given. The weights of `D(X)` on the representation induced from one factor
are the weights of `D(X)` on `V` through the projections to the factors. -/
theorem weightSpace_factorInduced_ne_bot_iff {X : Type*}
    (π : tensorPower R H (Γ ⧸ U) →ₗc[R] MonoidAlgebra R X) (x : X) :
    DiagonalizableGroup.weightSpace (factorInduced ρ s V)
        (π.comp (action (inducedAction.{u, u} ρ s)).coordinateInl.hom.toCoalgHom) x ≠ ⊥ ↔
      ∃ t : Γ ⧸ U, DiagonalizableGroup.weightSpace V
        ((π.comp (includeFactor R (fun _ : Γ ⧸ U ↦ H) t).hom.toCoalgHom).comp
          (action ρ).coordinateInl.hom.toCoalgHom) x ≠ ⊥ := by
  let := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  refine (weightSpace_induced_restrictActing_ne_bot_iff _ V
    (t := fun t ↦ (U.leftTransversalRep s t)⁻¹) (U.bijective_mul_leftTransversalRep_inv s)
      π x).trans (exists_congr fun t ↦ ?_)
  rw [DiagonalizableGroup.weightSpace_corestrict, CoalgHom.comp_assoc, CoalgHom.comp_assoc,
    ← BialgHom.comp_toCoalgHom, ← BialgHom.comp_toCoalgHom, ← _root_.CommHopfAlgCat.hom_comp,
    ← _root_.CommHopfAlgCat.hom_comp, factorProjection_comp_coordinateInlConj]

/-- **Each weight is a weight of `V`, placed in one of the factors.** Let `D(X) → G` and
`D(Y) → G ^ (Γ ⧸ U)` be homomorphisms such that the component of the second one at the factor `t` is
the composite of the first one with the homomorphism `D(Y) → D(X)` given by `e t : X → Y`. For
example `D(X)` is a maximal torus of `G`, `D(Y)` is its power, and `e t` puts a character into the
factor `t`. Then the weights of `D(Y)` on the representation induced from one factor are the
characters `e t x` for the cosets `t` and the weights `x` of `D(X)` on `V`. -/
theorem weightSpace_factorInduced_ne_bot_iff_exists_eq {X Y : Type*} [Monoid X] [Monoid Y]
    {π : tensorPower R H (Γ ⧸ U) →ₗc[R] MonoidAlgebra R Y} {π₀ : H →ₗc[R] MonoidAlgebra R X}
    {e : Γ ⧸ U → X →* Y}
    (hπ : ∀ t, π.comp (includeFactor R (fun _ : Γ ⧸ U ↦ H) t).hom.toCoalgHom =
      (MonoidAlgebra.mapDomainBialgHom R (e t)).toCoalgHom.comp π₀) (y : Y) :
    DiagonalizableGroup.weightSpace (factorInduced ρ s V)
        (π.comp (action (inducedAction.{u, u} ρ s)).coordinateInl.hom.toCoalgHom) y ≠ ⊥ ↔
      ∃ t x, e t x = y ∧
        DiagonalizableGroup.weightSpace V (π₀.comp (action ρ).coordinateInl.hom.toCoalgHom) x ≠
          ⊥ := by
  simp only [weightSpace_factorInduced_ne_bot_iff, hπ, CoalgHom.comp_assoc,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp, ne_eq, iSup_eq_bot, not_forall,
    Set.mem_preimage, Set.mem_singleton_iff, exists_prop]

end Module

end

end TauCeti.ConstantGroup
