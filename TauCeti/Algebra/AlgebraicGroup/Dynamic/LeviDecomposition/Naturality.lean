/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Functor
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Basic
public import TauCeti.Algebra.Category.Grp.SemidirectProduct
public import TauCeti.GroupTheory.GroupExtension.Splitting
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability

/-!
# Naturality of the dynamic Levi decomposition

The dynamic Levi decomposition identifies the parabolic subgroup attached to a cocharacter with
the semidirect product of its unipotent and Levi subgroups. This file proves that the
identification commutes with extension of the commutative value algebra.

For a cocharacter `l`, extension along `A ⟶ B` preserves the conjugation action of `Z(l)` on
`U(l)`. Hence the maps on the two factors combine to a homomorphism between their semidirect
products. These homomorphisms form a group-valued functor, and the pointwise Levi decompositions
assemble into a natural isomorphism

```text
U(l)(-) ⋊ Z(l)(-) ≅ P(l)(-).
```

This is the functorial bridge between the pointwise decomposition and the represented weight
parabolic, Levi, and unipotent subgroups of `GLₙ`.

## Main declarations

* `TauCeti.Cocharacter.leviSemidirectFunctor`: the dynamic semidirect product as a group-valued
  functor, the semidirect product of the unipotent and Levi functors, with
  `TauCeti.Cocharacter.leviSemidirectFunctor_map_apply`: extension of the value algebra on the
  semidirect product acts coordinatewise.
* `TauCeti.Cocharacter.limitToLeviNatTrans`: the dynamic limit as a natural transformation from
  the parabolic functor to the Levi functor.
* `TauCeti.Cocharacter.leviToParabolicNatTrans`: the Levi inclusions as a natural transformation
  splitting the dynamic limit.
* `TauCeti.Cocharacter.leviDecompositionNatIso`: the dynamic Levi decomposition as a natural
  isomorphism of group-valued functors.
* `TauCeti.Cocharacter.leviGroupExtension_inl_comp_mapUnipotent`,
  `TauCeti.Cocharacter.leviGroupExtension_rightHom_comp_mapParabolic` and
  `TauCeti.Cocharacter.leviGroupExtensionSplitting_comp_mapLevi`: extension of the value algebra
  commutes with the inclusion, projection and splitting of the dynamic Levi group extension.
* `TauCeti.Cocharacter.mul_mem_range_mapValue_iff`: a product `u z` of points of `U(l)` and `Z(l)`
  is defined over a subring exactly when both factors are.

## References

* G. R. Kempf, *Instability in invariant theory*, Annals of Mathematics 108 (1978), §2.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Cocharacter

universe u v w

noncomputable section

variable {R : Type u} {H : Type v}
variable [CommRing R] [CommRing H] [HopfAlgebra R H]
variable (l : H →ₐc[R] LaurentPolynomial R)

/-- Extension of the value algebra commutes with the Levi-valued dynamic limit. -/
@[simp]
theorem mapLevi_limitToLevi {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (g : parabolic A l) :
    mapLevi l φ (limitToLevi A l g) = limitToLevi B l (mapParabolic l φ g) := by
  apply Subtype.ext
  rw [coe_mapLevi_apply, coe_limitToLevi_apply, coe_limitToLevi_apply]
  rw [mapValue_limit φ.hom g]
  congr 1
  apply Subtype.ext
  exact (coe_mapParabolic_apply l φ g).symm

/-- The dynamic limit homomorphisms `P(l)(A) → Z(l)(A)` form a natural transformation in the
commutative value algebra `A`. -/
noncomputable def limitToLeviNatTrans : parabolicFunctor l ⟶ leviFunctor l where
  app A := GrpCat.ofHom (X := parabolic A l) (Y := levi A l) (limitToLevi A l)
  naturality {A B} φ := by
    rw [parabolicFunctor_map, leviFunctor_map]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (mapLevi_limitToLevi l φ g).symm

/-- The component of the dynamic limit natural transformation is the pointwise limit
homomorphism. -/
@[simp]
theorem limitToLeviNatTrans_app (A : CommAlgCat.{w} R) :
    (limitToLeviNatTrans l).app A = GrpCat.ofHom (limitToLevi A l) := (rfl)

/-- Extension of the value algebra commutes with inclusion of the dynamic unipotent subgroup
into the dynamic parabolic. -/
@[simp]
theorem mapParabolic_unipotentToParabolic {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (g : unipotent A l) :
    mapParabolic l φ (unipotentToParabolic A l g) =
      unipotentToParabolic B l (mapUnipotent l φ g) := by
  apply Subtype.ext
  rw [coe_mapParabolic_apply, coe_unipotentToParabolic_apply,
    coe_unipotentToParabolic_apply, coe_mapUnipotent_apply]

/-- Extension of the value algebra commutes with inclusion of the dynamic Levi subgroup into the
dynamic parabolic. -/
@[simp]
theorem mapParabolic_leviToParabolic {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (g : levi A l) :
    mapParabolic l φ (leviToParabolic A l g) = leviToParabolic B l (mapLevi l φ g) := by
  apply Subtype.ext
  rw [coe_mapParabolic_apply, coe_leviToParabolic_apply,
    coe_leviToParabolic_apply, coe_mapLevi_apply]

/-- The inclusions `Z(l)(A) → P(l)(A)` form a natural transformation in the commutative value
algebra `A`. -/
noncomputable def leviToParabolicNatTrans : leviFunctor l ⟶ parabolicFunctor l where
  app A := GrpCat.ofHom (X := levi A l) (Y := parabolic A l) (leviToParabolic A l)
  naturality {A B} φ := by
    rw [leviFunctor_map, parabolicFunctor_map]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (mapParabolic_leviToParabolic l φ g).symm

/-- The component of the natural Levi inclusion is the pointwise subgroup inclusion. -/
@[simp]
theorem leviToParabolicNatTrans_app (A : CommAlgCat.{w} R) :
    (leviToParabolicNatTrans l).app A = GrpCat.ofHom (leviToParabolic A l) := (rfl)

/-- The natural Levi inclusion is a section of the dynamic limit. -/
@[simp]
theorem leviToParabolicNatTrans_comp_limitToLeviNatTrans :
    leviToParabolicNatTrans l ≫ limitToLeviNatTrans l = 𝟙 (leviFunctor l) := by
  ext A z
  exact limitToLevi_leviToParabolic A l z

/-- Extension of the value algebra preserves the conjugation action of the dynamic Levi subgroup
on the dynamic unipotent subgroup. -/
@[simp]
theorem mapUnipotent_leviConjugation {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (z : levi A l) (g : unipotent A l) :
    mapUnipotent l φ (leviConjugation A l z g) =
      leviConjugation B l (mapLevi l φ z) (mapUnipotent l φ g) := by
  apply Subtype.ext
  simp only [coe_mapUnipotent_apply, coe_leviConjugation_apply,
    coe_mapLevi_apply, map_mul, Subgroup.coe_inv, map_inv]

/-- Extension of the value algebra commutes with the kernel inclusion of the dynamic Levi group
extension. -/
theorem leviGroupExtension_inl_comp_mapUnipotent {A B : CommAlgCat.{w} R} (φ : A ⟶ B) :
    (leviGroupExtension B l).inl.comp (mapUnipotent l φ) =
      (mapParabolic l φ).comp (leviGroupExtension A l).inl :=
  MonoidHom.ext fun u ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, leviGroupExtension_inl_apply,
      leviGroupExtension_inl_apply, mapParabolic_unipotentToParabolic]

/-- Extension of the value algebra commutes with the projection of the dynamic Levi group
extension. -/
theorem leviGroupExtension_rightHom_comp_mapParabolic {A B : CommAlgCat.{w} R} (φ : A ⟶ B) :
    (leviGroupExtension B l).rightHom.comp (mapParabolic l φ) =
      (mapLevi l φ).comp (leviGroupExtension A l).rightHom :=
  MonoidHom.ext fun g ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, leviGroupExtension_rightHom_apply,
      leviGroupExtension_rightHom_apply, mapLevi_limitToLevi]

/-- Extension of the value algebra commutes with the canonical splitting of the dynamic Levi
group extension. -/
theorem leviGroupExtensionSplitting_comp_mapLevi {A B : CommAlgCat.{w} R} (φ : A ⟶ B) :
    (leviGroupExtensionSplitting B l).toMonoidHom.comp (mapLevi l φ) =
      (mapParabolic l φ).comp (leviGroupExtensionSplitting A l).toMonoidHom :=
  MonoidHom.ext fun z ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, GroupExtension.Splitting.toMonoidHom_apply,
      GroupExtension.Splitting.toMonoidHom_apply, leviGroupExtensionSplitting_apply,
      leviGroupExtensionSplitting_apply, mapParabolic_leviToParabolic]

/-- The semidirect product `U(l)(A) ⋊ Z(l)(A)` in the dynamic Levi decomposition, functorial in
the commutative value algebra `A`: the semidirect product of the unipotent and Levi functors. -/
-- The object carrier must unfold when constructing the natural decomposition isomorphism.
@[expose] noncomputable def leviSemidirectFunctor :
    Functor (CommAlgCat.{w} R) GrpCat.{max v w} :=
  GrpCat.semidirectProductFunctor (unipotentFunctor l) (leviFunctor l)
    (fun A ↦ leviConjugation A l) fun _ _ φ z g ↦ by
      rw [unipotentFunctor_map, leviFunctor_map]
      exact mapUnipotent_leviConjugation l φ z g

/-- Extension of the value algebra on the dynamic Levi semidirect product acts coordinatewise. -/
@[simp]
theorem leviSemidirectFunctor_map_apply {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (g : (unipotent A l) ⋊[leviConjugation A l] (levi A l)) :
    (leviSemidirectFunctor l).map φ g = (⟨mapUnipotent l φ g.left, mapLevi l φ g.right⟩ :
      (unipotent B l) ⋊[leviConjugation B l] (levi B l)) :=
  (GrpCat.semidirectProductFunctor_map_apply (unipotentFunctor l) (leviFunctor l)
    (fun A ↦ leviConjugation A l) _ φ g).trans <| by
    rw [unipotentFunctor_map, leviFunctor_map]
    rfl

/-- Extension of the value algebra commutes with the dynamic Levi decomposition equivalence. -/
theorem mapParabolic_leviDecompositionMulEquiv_apply
    {A B : CommAlgCat.{w} R} (φ : A ⟶ B)
    (g : (unipotent A l) ⋊[leviConjugation A l] (levi A l)) :
    mapParabolic l φ (leviDecompositionMulEquiv A l g) =
      leviDecompositionMulEquiv B l ((leviSemidirectFunctor l).map φ g) := by
  simp

/-- **The functorial dynamic Levi decomposition.** The semidirect product of the dynamic
unipotent and Levi subgroup functors is naturally isomorphic to the dynamic parabolic functor. -/
noncomputable def leviDecompositionNatIso :
    leviSemidirectFunctor l ≅ parabolicFunctor l :=
  NatIso.ofComponents (fun A ↦ (leviDecompositionMulEquiv A l).toGrpIso) fun {A B} φ ↦ by
    rw [parabolicFunctor_map]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (mapParabolic_leviDecompositionMulEquiv_apply l φ g).symm

/-- The forward component of the functorial dynamic Levi decomposition is the pointwise
semidirect-product equivalence. -/
@[simp]
theorem leviDecompositionNatIso_hom_app_apply (A : CommAlgCat.{w} R)
    (g : (unipotent A l) ⋊[leviConjugation A l] (levi A l)) :
    (leviDecompositionNatIso l).hom.app A g = leviDecompositionMulEquiv A l g :=
  by unfold leviDecompositionNatIso; rfl

/-- The inverse component of the functorial dynamic Levi decomposition is the inverse pointwise
semidirect-product equivalence. -/
@[simp]
theorem leviDecompositionNatIso_inv_app_apply (A : CommAlgCat.{w} R)
    (g : parabolic A l) :
    (leviDecompositionNatIso l).inv.app A g = (leviDecompositionMulEquiv A l).symm g :=
  by unfold leviDecompositionNatIso; rfl

end

/-- **The Levi decomposition of a point descends to the ring over which the point is defined.** Let
`φ : A → B` be injective, for instance the inclusion of the integers of a local field. A product
`u z` with `u ∈ U(l)(B)` and `z ∈ Z(l)(B)` comes from a point over `A` exactly when both `u` and `z`
do. -/
theorem mul_mem_range_mapValue_iff {R H A B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {l : H →ₐc[R] LaurentPolynomial R}
    {φ : A →ₐ[R] B} (hφ : Function.Injective φ) {u z : WithConv (H →ₐ[R] B)}
    (hu : u ∈ unipotent B l) (hz : z ∈ levi B l) :
    u * z ∈ (AlgHom.mapValue (H := H) φ).range ↔
      u ∈ (AlgHom.mapValue (H := H) φ).range ∧ z ∈ (AlgHom.mapValue (H := H) φ).range := by
  refine ⟨?_, fun h ↦ mul_mem h.1 h.2⟩
  rintro ⟨g, hg⟩
  have hgP : g ∈ parabolic A l := (mapValue_mem_parabolic_iff hφ).mp
    (hg ▸ mul_mem (unipotent_le_parabolic hu) (levi_le_parabolic hz))
  have hz' : z ∈ (AlgHom.mapValue (H := H) φ).range := by
    obtain ⟨huP, hu1⟩ := mem_unipotent_iff.mp hu
    refine ⟨limit A l ⟨g, hgP⟩, ?_⟩
    calc AlgHom.mapValue φ (limit A l ⟨g, hgP⟩)
      _ = limit B l (⟨u, huP⟩ * ⟨z, levi_le_parabolic hz⟩) := by
        rw [mapValue_limit]
        exact congrArg _ (Subtype.ext hg)
      _ = z := by rw [map_mul, hu1, one_mul, limit_of_mem_levi hz]
  exact ⟨(mul_mem_cancel_right hz').mp ⟨g, hg⟩, hz'⟩

end TauCeti.Cocharacter
