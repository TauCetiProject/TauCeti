/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.MapNormal
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Pi
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule

/-!
# Induction for semidirect products with finite constant groups

Let a finite group `Γ` act on an affine group `Spec H` over a commutative ring `R` by
`ρ : Γ →* Aut H`, and let `j : Δ → Γ` be a homomorphism of finite groups. This file studies the
induction of algebraic representations, `M ↦ TauCeti.Comodule.induced (restrictActing ρ j) M`, along
the homomorphism `Spec H ⋊ Δ_R → Spec H ⋊ Γ_R` given by `j`
(`TauCeti.ConstantGroup.restrictActing`), when `j` is injective. The main example is the inclusion
of a dual group with the action of the Galois group of an extension `E` of a field `F` into the dual
group with the action of the Galois group of `F`.

Representatives in `Γ` of the right cosets of the image of `Δ` are a right transversal, in the sense
of `BialgHom.IsRightTransversal`. So the restriction of the representation induced from `M` to the
normal factor `Spec H` is the direct sum over the representatives `γ` of the conjugates of `M`, on
which `n` acts as `γ n γ⁻¹` does on `M`. If `M` is free, then the rank of the induced representation
is `[Γ : Δ]` times the rank of `M`.

## Main definitions

* `TauCeti.ConstantGroup.coordinateInlConj`: the homomorphism `n ↦ γ n γ⁻¹` from `Spec H` to
  `Spec H ⋊ Δ_R` on coordinate Hopf algebras.
* `TauCeti.ConstantGroup.inducedInlHom`: the morphism from the restriction of an induced
  representation to `Spec H` to a direct sum of conjugates.

## Main results

* `TauCeti.ConstantGroup.mapDomain_coordinateInlConj`: the homomorphism `n ↦ γ n γ⁻¹` on points.
* `TauCeti.ConstantGroup.isRightTransversal_restrictActing` and
  `TauCeti.ConstantGroup.isRightTransversal_restrictActing_of_isComplement`: coset representatives
  are a right transversal.
* `TauCeti.ConstantGroup.finrank_induced_restrictActing`: the rank of an induced representation.
* `TauCeti.ConstantGroup.inducedInlHom_bijective`: the restriction of an induced representation to
  `Spec H` is the direct sum of the conjugates.
* `TauCeti.ConstantGroup.weightSpace_induced_restrictActing_ne_bot_iff`: the weights of an induced
  representation, for a homomorphism from a diagonalizable group to `Spec H`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.6 (semidirect products) and
  I.3.3 (induction).
* A. Borel, *Automorphic L-functions*, §2, for the L-group.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.ConstantGroup

open TauCeti.CommHopfAlgCat TauCeti.Comodule

universe u

noncomputable section

variable {R : Type u} [CommRing R] {Γ Δ : Type u} [Finite Γ] [Group Γ] [Finite Δ] [Group Δ]
variable {H : _root_.CommHopfAlgCat.{u} R} (ρ : Γ →* Aut H) (j : Δ →* Γ)

/-- For a function `x` on `Spec H ⋊ Γ_R`, the function `l ↦ x (l γ)` on `Spec H ⋊ Δ_R` has the
component `x (j δ * γ)` at `δ`. -/
theorem semidirectProductAlgEquiv_restrictMulRight_restrictActing (γ : Γ)
    (x : (action ρ).coordinateHopfAlgebra) (δ : Δ) :
    semidirectProductAlgEquiv (ρ.comp j) ((restrictActing ρ j).hom.restrictMulRight
        (semidirectPoint ρ R (SemidirectProduct.inr γ)) x) δ =
      semidirectProductAlgEquiv ρ x (j δ * γ) := by
  -- The left side is the value at the universal point `(id, δ)` of `Spec H ⋊ Δ_R`.
  have h := congrArg (fun p ↦ p.ofConv x)
    (BialgHom.toConv_comp_restrictMulRight (restrictActing ρ j).hom
      (semidirectPoint ρ R (SemidirectProduct.inr γ))
      (semidirectPoint (ρ.comp j) H ⟨toConv (AlgHom.id R H), δ⟩).ofConv)
  rw [toConv_ofConv, mapDomain_restrictActing_semidirectPoint, mapValue_semidirectPoint_inr,
    ← map_mul, ofConv_semidirectPoint_apply, ofConv_toConv, AlgHom.comp_apply,
    ofConv_semidirectPoint_apply] at h
  simpa using h

/-- **Coset representatives.** Let every element of `Γ` be `j δ * t i` for exactly one `δ` and one
`i`. Then the elements `t i` are a right transversal of `Spec H ⋊ Δ_R` in `Spec H ⋊ Γ_R`. -/
theorem isRightTransversal_restrictActing {ι : Type*} {t : ι → Γ}
    (ht : Function.Bijective fun p : Δ × ι ↦ j p.1 * t p.2) :
    (restrictActing ρ j).hom.IsRightTransversal fun i ↦
      semidirectPoint ρ R (SemidirectProduct.inr (t i)) := by
  let e : (action ρ).coordinateHopfAlgebra ≃ (ι → (action (ρ.comp j)).coordinateHopfAlgebra) :=
    (semidirectProductAlgEquiv ρ).toEquiv.trans <|
      ((Equiv.ofBijective _ ht).arrowCongr (.refl H)).symm.trans <|
      ((Equiv.prodComm _ _).arrowCongr (.refl H)).trans <| (Equiv.curry _ _ _).trans <|
      (Equiv.refl ι).arrowCongr (semidirectProductAlgEquiv (ρ.comp j)).symm.toEquiv
  refine BialgHom.isRightTransversal_iff.mpr ?_
  convert e.bijective using 1
  funext x i
  apply (semidirectProductAlgEquiv (ρ.comp j)).injective
  funext δ
  rw [semidirectProductAlgEquiv_restrictMulRight_restrictActing]
  simp [e]

/-- Let `Δ → Γ` be injective, and let `T` be a set of representatives of the right cosets of the
image of `Δ`. Then `T` is a right transversal of `Spec H ⋊ Δ_R` in `Spec H ⋊ Γ_R`. -/
theorem isRightTransversal_restrictActing_of_isComplement {j : Δ →* Γ} (hj : Function.Injective j)
    {T : Set Γ} (hT : Subgroup.IsComplement (j.range : Set Γ) T) :
    (restrictActing ρ j).hom.IsRightTransversal fun t : T ↦
      semidirectPoint ρ R (SemidirectProduct.inr (t : Γ)) :=
  isRightTransversal_restrictActing ρ j <|
    hT.comp (((MonoidHom.ofInjective hj).toEquiv.prodCongr (.refl T)).bijective)

/-- **The conjugates of a representation.** The homomorphism `Spec H → Spec H ⋊ Δ_R` that sends `n`
to `γ n γ⁻¹`, on coordinate algebras. -/
def coordinateInlConj (γ : Γ) : (action (ρ.comp j)).coordinateHopfAlgebra ⟶ H :=
  (action (ρ.comp j)).coordinateInl ≫ (ρ γ⁻¹).asIso.hom

omit [Finite Γ] in
/-- On functions, `coordinateInlConj` applies `ρ γ⁻¹` to the component at the identity of `Δ`. -/
theorem coordinateInlConj_apply (γ : Γ) (x : (action (ρ.comp j)).coordinateHopfAlgebra) :
    (coordinateInlConj ρ j γ).hom x =
      (ρ γ⁻¹).asIso.hom.hom (semidirectProductAlgEquiv (ρ.comp j) x 1) := by
  rw [← coordinateInl_apply, coordinateInlConj, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]

omit [Finite Γ] in
/-- The conjugate by the identity is the inclusion of the normal factor. -/
@[simp]
theorem coordinateInlConj_one :
    coordinateInlConj ρ j 1 = (action (ρ.comp j)).coordinateInl := by
  simp [coordinateInlConj]

omit [Finite Γ] in
/-- On points, `coordinateInlConj` is the homomorphism `n ↦ γ n γ⁻¹`: conjugation by `γ` acts on
`Spec H` through `ρ`. -/
theorem mapDomain_coordinateInlConj {A : Type u} [CommRing A] [Algebra R A] (γ : Γ)
    (n : WithConv (H →ₐ[R] A)) :
    BialgHom.mapDomain (coordinateInlConj ρ j γ).hom n =
      semidirectPoint (ρ.comp j) A ⟨pointsAction ρ A γ n, 1⟩ := by
  ext x
  rw [BialgHom.mapDomain_apply_apply, ofConv_semidirectPoint_apply, pointsAction_apply_apply,
    coordinateInlConj_apply, map_inv]

omit [Finite Γ] in
/-- The homomorphism `n ↦ γ n γ⁻¹` from `Spec H` to `Spec H ⋊ Δ_R`, followed by a homomorphism
`Spec H ⋊ Δ_R → Spec H' ⋊ Δ_R` given by a `Δ`-equivariant homomorphism `f : Spec H → Spec H'`, is
`n ↦ f (γ n γ⁻¹)`. -/
@[reassoc]
theorem mapNormal_comp_coordinateInlConj {H' : _root_.CommHopfAlgCat.{u} R} {ρ' : Δ →* Aut H'}
    {φ : H' ⟶ H} (h : ∀ δ, (ρ' δ).asIso.hom ≫ φ = φ ≫ (ρ.comp j δ).asIso.hom) (γ : Γ) :
    mapNormal φ h ≫ coordinateInlConj ρ j γ =
      (action ρ').coordinateInl ≫ φ ≫ (ρ γ⁻¹).asIso.hom := by
  rw [coordinateInlConj, mapNormal_comp_coordinateInl_assoc]

/-- The relation `γ n = (γ n γ⁻¹) γ` in `Spec H ⋊ Γ_R`, for the universal point `n` of `Spec H`. -/
theorem mapValue_semidirectPoint_inr_mul_mapDomain_coordinateInl (γ : Γ) :
    AlgHom.mapValue (Algebra.ofId R H) (semidirectPoint ρ R (SemidirectProduct.inr γ)) *
        BialgHom.mapDomain (action ρ).coordinateInl.hom (toConv (AlgHom.id R H)) =
      BialgHom.mapDomain (restrictActing ρ j).hom
          (toConv ((coordinateInlConj ρ j γ).hom :
            (action (ρ.comp j)).coordinateHopfAlgebra →ₐ[R] H)) *
        AlgHom.mapValue (Algebra.ofId R H) (semidirectPoint ρ R (SemidirectProduct.inr γ)) := by
  have h : toConv ((coordinateInlConj ρ j γ).hom :
      (action (ρ.comp j)).coordinateHopfAlgebra →ₐ[R] H) =
      semidirectPoint (ρ.comp j) H
        ⟨pointsAction ρ H γ (toConv (AlgHom.id R H)), 1⟩ := by
    rw [← mapDomain_coordinateInlConj, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]
  rw [h, mapDomain_restrictActing_semidirectPoint, ← semidirectPoint_inl,
    mapValue_semidirectPoint_inr, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp

section Induced

variable {j : Δ →* Γ} (hj : Function.Injective j) {M : Type*} [AddCommMonoid M] [Module R M]
  [Comodule R (action (ρ.comp j)).coordinateHopfAlgebra M] [Module.Flat R H]

variable (M) in
include hj in
/-- **The rank of an induced representation.** Let `Δ → Γ` be injective, and let `M` be a
representation of `Spec H ⋊ Δ_R` that is free over `R`. The representation of `Spec H ⋊ Γ_R` induced
from `M` has rank `[Γ : Δ]` times the rank of `M`. -/
theorem finrank_induced_restrictActing [StrongRankCondition R] [Module.Free R M] :
    Module.finrank R (induced (restrictActing ρ j).hom.toCoalgHom M) =
      j.range.index * Module.finrank R M := by
  obtain ⟨T, hT, -⟩ := j.range.exists_isComplement_right 1
  rw [finrank_induced M (isRightTransversal_restrictActing_of_isComplement ρ hj hT), hT.card_right]

variable (M) in
include hj in
/-- If `Δ → Γ` is injective, then the representation of `Spec H ⋊ Γ_R` induced from a representation
of `Spec H ⋊ Δ_R` that is finite over `R` is finite over `R`. -/
theorem finite_induced_restrictActing [Module.Finite R M] :
    Module.Finite R (induced (restrictActing ρ j).hom.toCoalgHom M) := by
  obtain ⟨T, hT, -⟩ := j.range.exists_isComplement_right 1
  exact finite_induced_of_bijective
    (isRightTransversal_restrictActing_of_isComplement ρ hj hT).bijective_map_comp_comul

variable (M) (j) in
/-- **The restriction of an induced representation to the normal factor.** The restriction to
`Spec H` of the representation induced from `M` maps, by evaluation at the elements `t i` of `Γ`, to
the direct sum of the conjugates of the restriction of `M`: on the summand of `i`, a point `n` of
`Spec H` acts through `(t i) n (t i)⁻¹`. For coset representatives `t i` this is an isomorphism, by
`TauCeti.ConstantGroup.inducedInlHom_bijective`. -/
def inducedInlHom {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → Γ) :
    letI := Corestrict (M := induced (restrictActing ρ j).hom.toCoalgHom M)
      (action ρ).coordinateInl.hom.toCoalgHom
    letI := pi (fun _ : ι ↦ M) fun i ↦
      Corestrict (M := M) (coordinateInlConj ρ j (t i)).hom.toCoalgHom
    Hom R H (induced (restrictActing ρ j).hom.toCoalgHom M) (ι → M) :=
  inducedPiHom M (action ρ).coordinateInl.hom (fun i ↦ (coordinateInlConj ρ j (t i)).hom)
    fun i ↦ mapValue_semidirectPoint_inr_mul_mapDomain_coordinateInl ρ j (t i)

variable (j) in
-- This is not `@[simp]`: `simp` rewrites the carrier of `coordinateHopfAlgebra` in the type of the
-- left-hand side.
/-- The components of `inducedInlHom` are the values at the elements `t i` of `Γ`. -/
theorem inducedInlHom_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → Γ)
    (F : induced (restrictActing ρ j).hom.toCoalgHom M) (i : ι) :
    letI := Corestrict (M := induced (restrictActing ρ j).hom.toCoalgHom M)
      (action ρ).coordinateInl.hom.toCoalgHom
    letI := pi (fun _ : ι ↦ M) fun i ↦
      Corestrict (M := M) (coordinateInlConj ρ j (t i)).hom.toCoalgHom
    inducedInlHom ρ j M t F i = TensorProduct.lid R M
      (pointCochain M (semidirectPoint ρ R (SemidirectProduct.inr (t i))).ofConv F) := by
  rw [inducedInlHom, inducedPiHom_apply]

/-- The restriction to `Spec H` of the representation induced from `M` is the direct sum of the
conjugates of `M` by coset representatives. -/
theorem inducedInlHom_bijective {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → Γ}
    (ht : Function.Bijective fun p : Δ × ι ↦ j p.1 * t p.2) :
    letI := Corestrict (M := induced (restrictActing ρ j).hom.toCoalgHom M)
      (action ρ).coordinateInl.hom.toCoalgHom
    letI := pi (fun _ : ι ↦ M) fun i ↦
      Corestrict (M := M) (coordinateInlConj ρ j (t i)).hom.toCoalgHom
    Function.Bijective (inducedInlHom ρ j M t) :=
  inducedPiHom_bijective (isRightTransversal_restrictActing ρ j ht) _ _ _

variable (M) in
/-- **The weights of an induced representation.** Let a homomorphism `D(X) → Spec H` be given, and
let `t i` be representatives of the right cosets of the image of `Δ` in `Γ`. The weights of `D(X)`
on the representation induced from `M` are the weights on `M` of the conjugates of this homomorphism
by the `t i`. -/
theorem weightSpace_induced_restrictActing_ne_bot_iff {X ι : Type*} {t : ι → Γ}
    (ht : Function.Bijective fun p : Δ × ι ↦ j p.1 * t p.2) (π : H →ₗc[R] MonoidAlgebra R X)
    (x : X) :
    DiagonalizableGroup.weightSpace (induced (restrictActing ρ j).hom.toCoalgHom M)
        (π.comp (action ρ).coordinateInl.hom.toCoalgHom) x ≠ ⊥ ↔
      ∃ i, DiagonalizableGroup.weightSpace M
        (π.comp (coordinateInlConj ρ j (t i)).hom.toCoalgHom) x ≠ ⊥ := by
  classical
  have : Finite ι :=
    .of_surjective _ (Prod.snd_surjective.comp (Equiv.ofBijective _ ht).symm.surjective)
  have := Fintype.ofFinite ι
  let := Corestrict (M := induced (restrictActing ρ j).hom.toCoalgHom M)
    (action ρ).coordinateInl.hom.toCoalgHom
  let c (i : ι) := Corestrict (M := M) (coordinateInlConj ρ j (t i)).hom.toCoalgHom
  let := pi (fun _ : ι ↦ M) c
  have hb := inducedInlHom_bijective ρ (M := M) ht
  rw [← DiagonalizableGroup.weightSpace_corestrict,
    ← (Submodule.map_injective_of_injective hb.injective).ne_iff' (Submodule.map_bot _),
    ← DiagonalizableGroup.weightSpace_eq_map_of_surjective π (inducedInlHom ρ j M t) hb.surjective,
    DiagonalizableGroup.weightSpace_pi_ne_bot_iff c π x]
  simp only [c, DiagonalizableGroup.weightSpace_corestrict]

include hj in
/-- **A representation contributes its weights to the induced representation.** Let `Δ → Γ` be
injective. Every weight of `D(X) → Spec H` on a representation `M` of `Spec H ⋊ Δ_R` is a weight on
the representation of `Spec H ⋊ Γ_R` induced from `M`. -/
theorem weightSpace_induced_restrictActing_ne_bot {X : Type*} {π : H →ₗc[R] MonoidAlgebra R X}
    {x : X} (hx : DiagonalizableGroup.weightSpace M
      (π.comp (action (ρ.comp j)).coordinateInl.hom.toCoalgHom) x ≠ ⊥) :
    DiagonalizableGroup.weightSpace (induced (restrictActing ρ j).hom.toCoalgHom M)
      (π.comp (action ρ).coordinateInl.hom.toCoalgHom) x ≠ ⊥ := by
  obtain ⟨T, hT, h1⟩ := j.range.exists_isComplement_right 1
  refine (weightSpace_induced_restrictActing_ne_bot_iff ρ M (t := ((↑) : T → Γ))
    (hT.comp ((MonoidHom.ofInjective hj).toEquiv.prodCongr (.refl T)).bijective) π x).mpr
      ⟨⟨1, h1⟩, ?_⟩
  rwa [coordinateInlConj_one]

end Induced

end

end TauCeti.ConstantGroup
