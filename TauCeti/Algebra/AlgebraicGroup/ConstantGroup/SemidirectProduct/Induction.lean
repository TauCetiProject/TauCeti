/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.FiniteIndex

/-!
# Induction for semidirect products with finite constant groups

Let a finite group `Γ` act on an affine group `Spec H` over a commutative ring `R` by
`ρ : Γ →* Aut H`, and let `j : Δ → Γ` be a homomorphism of finite groups. This file constructs the
homomorphism `Spec H ⋊ Δ_R → Spec H ⋊ Γ_R` given by `j` and studies the induction of algebraic
representations along it, `M ↦ TauCeti.Comodule.induced (restrictActing ρ j) M`, when `j` is
injective. The main example is the inclusion of a dual group with the action of the Galois group of
an extension `E` of a field `F` into the dual group with the action of the Galois group of `F`.

Representatives in `Γ` of the right cosets of the image of `Δ` are a right transversal, in the sense
of `BialgHom.IsRightTransversal`. So the rank of the representation induced from `M` is `[Γ : Δ]`
times the rank of `M`, and its restriction to the normal factor `Spec H` is the direct sum over the
representatives `γ` of the conjugates of `M`, on which `n` acts as `γ n γ⁻¹` does on `M`.

## Main definitions

* `TauCeti.ConstantGroup.restrictActing`: the homomorphism `Spec H ⋊ Δ_R → Spec H ⋊ Γ_R` on
  coordinate Hopf algebras.
* `TauCeti.ConstantGroup.coordinateInlConj`: the homomorphism `n ↦ γ n γ⁻¹` from `Spec H` to
  `Spec H ⋊ Δ_R` on coordinate Hopf algebras.
* `TauCeti.ConstantGroup.inducedInlHom`: the morphism from the restriction of an induced
  representation to `Spec H` to a direct sum of conjugates.

## Main results

* `TauCeti.ConstantGroup.restrictActing_id` and
  `TauCeti.ConstantGroup.restrictActing_comp_restrictActing`: functoriality in the acting group.
* `TauCeti.ConstantGroup.isRightTransversal_restrictActing` and
  `TauCeti.ConstantGroup.isRightTransversal_restrictActing_of_isComplement`: coset representatives
  are a right transversal.
* `TauCeti.ConstantGroup.finrank_induced_restrictActing`: the rank of an induced representation.
* `TauCeti.ConstantGroup.inducedInlHom_bijective`: the restriction of an induced representation to
  `Spec H` is the direct sum of the conjugates.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.6 (semidirect products) and
  I.3.3 (induction).
* A. Borel, *Automorphic L-functions*, §2, for the L-group.
-/

public section

open CategoryTheory WithConv
open scoped MonoidalCategory TensorProduct

namespace TauCeti.ConstantGroup

open TauCeti.CommHopfAlgCat TauCeti.Comodule

universe u

noncomputable section

variable {R : Type u} [CommRing R] {Γ Δ : Type u} [Finite Γ] [Group Γ] [Finite Δ] [Group Δ]
variable {H : _root_.CommHopfAlgCat.{u} R} (ρ : Γ →* Aut H) (j : Δ →* Γ)

/-- **Change of the acting group.** The restriction of functions along the homomorphism
`Spec H ⋊ Δ_R → Spec H ⋊ Γ_R`, `(n, δ) ↦ (n, j δ)`, given by a homomorphism `j : Δ → Γ`. -/
def restrictActing : (action ρ).coordinateHopfAlgebra ⟶ (action (ρ.comp j)).coordinateHopfAlgebra :=
  GrpObj.Action.coordinateMap (action_comp_hom ρ j)

/-- A function on `Spec H ⋊ Γ_R` is a function from `Γ` to `H`. Its restriction along
`restrictActing` is the composite with `j`. -/
theorem semidirectProductAlgEquiv_restrictActing (x : (action ρ).coordinateHopfAlgebra) (δ : Δ) :
    semidirectProductAlgEquiv (ρ.comp j) ((restrictActing ρ j).hom x) δ =
      semidirectProductAlgEquiv ρ x (j δ) := by
  have h (Θ : Type u) [Finite Θ] [Group Θ] (φ : Θ →* Aut H) (y : (action φ).coordinateHopfAlgebra)
      (θ : Θ) : semidirectProductAlgEquiv φ y θ = Algebra.TensorProduct.lift (AlgHom.id R H)
        ((Algebra.ofId R H).comp (eval R Θ θ)) (fun _ _ ↦ .all _ _)
          ((action φ).coordinateAlgEquiv y) :=
    (lift_ofId_comp_eval_coordinateAlgEquiv φ (AlgHom.id R H) θ y).symm
  rw [h, h, restrictActing, GrpObj.Action.coordinateAlgEquiv_coordinateMap]
  induction (action ρ).coordinateAlgEquiv x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [functionAlgEquiv_coordinateMap_apply, -functionAlgEquiv_apply]

/-- The restriction of a function on `Spec H ⋊ Γ_R` to `Spec H ⋊ Δ_R` and then to `Spec H` is its
restriction to `Spec H`. -/
@[reassoc (attr := simp)]
theorem restrictActing_comp_coordinateInl :
    restrictActing ρ j ≫ (action (ρ.comp j)).coordinateInl = (action ρ).coordinateInl := by
  rw [restrictActing, GrpObj.Action.coordinateMap_comp_coordinateInl, Category.comp_id]

/-- The restriction of a function on `Spec H ⋊ Γ_R` to `Spec H ⋊ Δ_R` and then to `Δ_R` is its
restriction to `Γ_R`, followed by the map `O(Γ_R) → O(Δ_R)` given by `j`. -/
@[reassoc (attr := simp)]
theorem restrictActing_comp_coordinateInr :
    restrictActing ρ j ≫ (action (ρ.comp j)).coordinateInr =
      (action ρ).coordinateInr ≫ _root_.CommHopfAlgCat.ofHom (coordinateBialgHom R Δ Γ j) := by
  rw [restrictActing, GrpObj.Action.coordinateMap_comp_coordinateInr]

/-- The projections of `Spec H ⋊ Δ_R` and `Spec H ⋊ Γ_R` to the acting groups are compatible with
`restrictActing`. -/
@[reassoc (attr := simp)]
theorem coordinateRightHom_comp_restrictActing :
    (action ρ).coordinateRightHom ≫ restrictActing ρ j =
      _root_.CommHopfAlgCat.ofHom (coordinateBialgHom R Δ Γ j) ≫
        (action (ρ.comp j)).coordinateRightHom := by
  rw [restrictActing, GrpObj.Action.coordinateRightHom_comp_coordinateMap]

/-- The identity of the acting group induces the identity. -/
@[simp]
theorem restrictActing_id : restrictActing ρ (.id Γ) = 𝟙 (action ρ).coordinateHopfAlgebra := by
  ext x
  apply (semidirectProductAlgEquiv ρ).injective
  funext γ
  -- The coordinate algebras for `ρ.comp (.id Γ)` and `ρ` agree by definition.
  exact semidirectProductAlgEquiv_restrictActing ρ (.id Γ) x γ

/-- Changes of the acting group compose. -/
@[reassoc (attr := simp)]
theorem restrictActing_comp_restrictActing {Θ : Type u} [Finite Θ] [Group Θ] (i : Θ →* Δ) :
    restrictActing ρ j ≫ restrictActing (ρ.comp j) i = restrictActing ρ (j.comp i) := by
  ext x
  apply (semidirectProductAlgEquiv (ρ.comp (j.comp i))).injective
  funext θ
  -- The coordinate algebras for `(ρ.comp j).comp i` and `ρ.comp (j.comp i)` agree by definition.
  exact ((semidirectProductAlgEquiv_restrictActing (ρ.comp j) i _ θ).trans
    (semidirectProductAlgEquiv_restrictActing ρ j x (i θ))).trans
    (semidirectProductAlgEquiv_restrictActing ρ (j.comp i) x θ).symm

variable {j} in
/-- If `j` is injective, then the homomorphism `Spec H ⋊ Δ_R → Spec H ⋊ Γ_R` is a closed immersion:
every function on the source is the restriction of a function on the target. -/
theorem restrictActing_surjective (hj : Function.Injective j) :
    Function.Surjective (restrictActing ρ j).hom := fun y ↦ by
  refine ⟨(semidirectProductAlgEquiv ρ).symm
    (Function.extend j (semidirectProductAlgEquiv (ρ.comp j) y) 0), ?_⟩
  apply (semidirectProductAlgEquiv (ρ.comp j)).injective
  ext δ
  rw [semidirectProductAlgEquiv_restrictActing, AlgEquiv.apply_symm_apply, hj.extend_apply]

section Points

variable {A : Type u} [CommRing A] [Algebra R A]

/-- On points, `restrictActing` is the homomorphism `(n, δ) ↦ (n, j δ)`. -/
theorem mapDomain_restrictActing_semidirectPoint
    (n : WithConv (H →ₐ[R] A)) (δ : Δ) :
    BialgHom.mapDomain (restrictActing ρ j).hom (semidirectPoint (ρ.comp j) A ⟨n, δ⟩) =
      semidirectPoint ρ A ⟨n, j δ⟩ := by
  ext x
  rw [BialgHom.mapDomain_apply_apply, ofConv_semidirectPoint_apply, ofConv_semidirectPoint_apply,
    semidirectProductAlgEquiv_restrictActing]

end Points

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
    ext x
    rw [ofConv_semidirectPoint_apply, pointsAction_apply_apply, ofConv_toConv,
      BialgHom.coe_toAlgHom, coordinateInlConj_apply, map_inv]
    simp
  rw [h, mapDomain_restrictActing_semidirectPoint, ← semidirectPoint_inl,
    mapValue_semidirectPoint_inr, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp

section Induced

variable {j : Δ →* Γ} (hj : Function.Injective j) {M : Type*} [AddCommMonoid M] [Module R M]
  [Comodule R (action (ρ.comp j)).coordinateHopfAlgebra M] [Module.Flat R H]

variable (M) in
include hj in
/-- **The rank of an induced representation.** The representation of `Spec H ⋊ Γ_R` induced from a
representation `M` of `Spec H ⋊ Δ_R` has rank `[Γ : Δ]` times the rank of `M`. -/
theorem finrank_induced_restrictActing [StrongRankCondition R] [Module.Free R M]
    [Module.Finite R M] :
    Module.finrank R (induced (restrictActing ρ j).hom.toCoalgHom M) =
      j.range.index * Module.finrank R M := by
  obtain ⟨T, hT, -⟩ := j.range.exists_isComplement_right 1
  rw [finrank_induced M (isRightTransversal_restrictActing_of_isComplement ρ hj hT), hT.card_right]

variable (M) in
include hj in
/-- The representation of `Spec H ⋊ Γ_R` induced from a finite representation of `Spec H ⋊ Δ_R` is
finite. -/
theorem finite_induced_restrictActing [Module.Finite R M] :
    Module.Finite R (induced (restrictActing ρ j).hom.toCoalgHom M) := by
  obtain ⟨T, hT, -⟩ := j.range.exists_isComplement_right 1
  exact finite_induced M (isRightTransversal_restrictActing_of_isComplement ρ hj hT)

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

end Induced

end

end TauCeti.ConstantGroup
