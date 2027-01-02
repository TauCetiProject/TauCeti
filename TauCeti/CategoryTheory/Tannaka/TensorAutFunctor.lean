/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars
public import TauCeti.CategoryTheory.Monoidal.Whiskering

/-!
# The tensor-automorphism group functor of a fibre functor

Let `ω : C ⥤ ModuleCat K` be a lax monoidal functor from a monoidal category to modules over a
commutative ring `K`. The main example is a fibre functor `w : C ⥤ FGModuleCat K` of a neutral
Tannakian category followed by the inclusion `forget₂ (FGModuleCat K) (ModuleCat K)`; nothing
below uses finiteness. For a commutative `K`-algebra `R`, the scalar extension
`CategoryTheory.Functor.scalarExtension ω R` is `ω` followed by Mathlib's monoidal extension of
scalars `R ⊗[K] -` (`ModuleCat.extendScalars`); see
`TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp`. This file assembles the monoidal natural
automorphisms of these scalar extensions into a group-valued functor

```text
CommAlgCat K ⥤ GrpCat,    R ↦ Aut^⊗(ω_R),
```

`CategoryTheory.Functor.tensorAutFunctor ω`, whose value at `R` is the group of `R`-points of the
group of tensor automorphisms of `ω`. A morphism of algebras `f : R →ₐ[K] S` acts by base change
of components (`CategoryTheory.Functor.tensorAutMapValue`): it whiskers with extension of scalars
along `f` and identifies `ω_R ⋙ S ⊗[R] -` with `ω_S` through the composition isomorphism of
extension of scalars (`CategoryTheory.Functor.scalarExtensionCompIso`). The functor laws are the
unit and associativity coherences of these isomorphisms.

Let `F : C ⥤ D` be a lax monoidal functor, `ω' : D ⥤ ModuleCat K` a lax monoidal functor and
`ι : F ⋙ ω' ≅ ω` a monoidal natural isomorphism. Restriction along `F` is a homomorphism from the
tensor automorphisms of `ω'` to those of `ω` (`CategoryTheory.Functor.tensorAutMapOfIso`), for
instance when `F` is the inclusion of a monoidal full subcategory. If precomposition with `F` is
fully faithful on lax monoidal functors to `ModuleCat R` for every commutative `K`-algebra `R`, the
two tensor-automorphism functors are isomorphic
(`CategoryTheory.Functor.tensorAutFunctorIsoOfIso`). This applies to `F = e.functor` for an
equivalence `e : C ≌ D` whose functor is strong monoidal, so the group functor depends on the
fibre functor only up to monoidal equivalence.

## Main declarations

* `CategoryTheory.Functor.tensorAutMapValue`: base change of monoidal natural automorphisms of
  scalar extension, with its identity and composition laws.
* `CategoryTheory.Functor.tensorAutFunctor`: the tensor-automorphism group functor.
* `CategoryTheory.Functor.tensorAutMapOfIso`: restriction along a lax monoidal functor, compatible
  with base change.
* `CategoryTheory.Functor.tensorAutEquivOfIso` and
  `CategoryTheory.Functor.tensorAutFunctorIsoOfIso`: transport along a lax monoidal functor with
  fully faithful precomposition, such as a monoidal equivalence, and a monoidal isomorphism of
  fibre functors.

## References

* P. Deligne, J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), §2, Theorem 2.11.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
-/

public section

universe v₁ v₂ u u₁ u₂

namespace CategoryTheory.Functor

open MonoidalCategory

variable {K : Type u} [CommRing K]

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable (ω : C ⥤ ModuleCat.{u} K) [ω.LaxMonoidal]

variable {R S T : Type u} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T]
  [Algebra K T]

/-- Base change of the monoidal natural automorphisms of scalar extension along a morphism of
`K`-algebras: extend the scalars of each component. -/
noncomputable def tensorAutMapValue (f : R →ₐ[K] S) :
    Aut (LaxMonoidalFunctor.of (ω.scalarExtension R)) →*
      Aut (LaxMonoidalFunctor.of (ω.scalarExtension S)) :=
  -- Instance search does not see through the objects of `LaxMonoidalFunctor.of`, so the
  -- monoidality witness is passed explicitly.
  (Aut.autMulEquivOfIso (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _
    (.of (ω.scalarExtension R ⋙ ModuleCat.extendScalars (f : R →+* S))) (.of (ω.scalarExtension S))
    (ω.scalarExtensionCompIso f)
    (inferInstanceAs (NatTrans.IsMonoidal (ω.scalarExtensionCompIso f).hom)))).toMonoidHom.comp
      (Functor.whiskerRightAut _ _)

/-- The components of the base change of a monoidal natural automorphism are the extended
components, conjugated by the composition isomorphism of extension of scalars. -/
@[simp]
theorem tensorAutMapValue_apply_asIso_hom_hom_app (f : R →ₐ[K] S)
    (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) (X : C) :
    (ω.tensorAutMapValue f η).asIso.hom.hom.app X =
      (ModuleCat.extendScalarsComp' (algebraMap K R) (f : R →+* S) (algebraMap K S)
          f.comp_algebraMap.symm).hom.app (ω.obj X) ≫
        (ModuleCat.extendScalars (f : R →+* S)).map (η.asIso.hom.hom.app X) ≫
          (ModuleCat.extendScalarsComp' (algebraMap K R) (f : R →+* S) (algebraMap K S)
            f.comp_algebraMap.symm).inv.app (ω.obj X) := by
  simp only [tensorAutMapValue, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, Aut.autMulEquivOfIso_apply_asIso, Iso.trans_hom, Iso.symm_hom,
    LaxMonoidalFunctor.comp_hom, NatTrans.comp_app]
  rw [Functor.whiskerRightAut_apply_asIso_hom_hom_app]
  -- Normalize the bundling constructors across `LaxMonoidalFunctor.of`.
  dsimp only [LaxMonoidalFunctor.isoMk, LaxMonoidalFunctor.homMk, LaxMonoidalFunctor.of]
  simp only [scalarExtensionCompIso_inv_app, scalarExtensionCompIso_hom_app]

/-- Base change along the identity is the identity. -/
@[simp]
theorem tensorAutMapValue_id (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) :
    ω.tensorAutMapValue (AlgHom.id K R) η = η := by
  ext X : 5
  rw [tensorAutMapValue_apply_asIso_hom_hom_app]
  -- The lemma matches the goal by unfolding `scalarExtension` to extension of scalars after the
  -- fibre functor.
  exact ModuleCat.extendScalarsComp'_conj_id _ _

/-- Base change along a composite is the composite of base changes. -/
@[simp]
theorem tensorAutMapValue_comp (f : R →ₐ[K] S) (g : S →ₐ[K] T)
    (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) :
    ω.tensorAutMapValue (g.comp f) η = ω.tensorAutMapValue g (ω.tensorAutMapValue f η) := by
  ext X : 5
  simp only [tensorAutMapValue_apply_asIso_hom_hom_app]
  -- The lemma matches the goal by unfolding `scalarExtension` to extension of scalars after the
  -- fibre functor.
  exact ModuleCat.extendScalarsComp'_conj_comp f g _ _

/-- The tensor-automorphism group functor of `ω`: a commutative `K`-algebra `R` is sent to the
group of monoidal natural automorphisms of the scalar extension `ω.scalarExtension R`, and a
morphism of algebras acts by base change of components (`tensorAutMapValue`). -/
-- `@[expose]` matches `TauCeti.GeneralLinear.scalarExtensionAutomorphismsFunctor`: natural
-- transformations out of this functor need its object part to unfold across modules.
@[expose] noncomputable def tensorAutFunctor : CommAlgCat.{u} K ⥤ GrpCat.{max u u₁} where
  obj R := GrpCat.of (Aut (LaxMonoidalFunctor.of (ω.scalarExtension R)))
  map φ := GrpCat.ofHom (ω.tensorAutMapValue φ.hom)
  map_id _ := GrpCat.ext fun η ↦ ω.tensorAutMapValue_id η
  map_comp φ ψ := GrpCat.ext fun η ↦ ω.tensorAutMapValue_comp φ.hom ψ.hom η

/-- The tensor-automorphism functor sends an algebra to the monoidal automorphism group of the
scalar extension. -/
@[simp]
theorem tensorAutFunctor_obj (R : CommAlgCat.{u} K) :
    ω.tensorAutFunctor.obj R = GrpCat.of (Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) :=
  (rfl)

/-- The tensor-automorphism functor acts on morphisms by base change. -/
@[simp]
theorem tensorAutFunctor_map {R S : CommAlgCat.{u} K} (φ : R ⟶ S) :
    ω.tensorAutFunctor.map φ = GrpCat.ofHom (ω.tensorAutMapValue φ.hom) :=
  (rfl)

section Restriction

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.LaxMonoidal]
variable {ω} {ω' : D ⥤ ModuleCat.{u} K} [ω'.LaxMonoidal] (ι : F ⋙ ω' ≅ ω)
  [NatTrans.IsMonoidal ι.hom]

/-- Restriction of monoidal automorphisms of scalar extension along a lax monoidal functor `F`,
through a monoidal isomorphism `ι : F ⋙ ω' ≅ ω`. -/
noncomputable def tensorAutMapOfIso (R : Type u) [CommRing R] [Algebra K R] :
    Aut (LaxMonoidalFunctor.of (ω'.scalarExtension R)) →*
      Aut (LaxMonoidalFunctor.of (ω.scalarExtension R)) :=
  (Aut.autMulEquivOfIso (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _
    (.of (F ⋙ ω'.scalarExtension R)) (.of (ω.scalarExtension R))
    (scalarExtensionIsoOfIso F ι R)
    (inferInstanceAs (NatTrans.IsMonoidal (scalarExtensionIsoOfIso F ι R).hom)))).toMonoidHom.comp
      (F.whiskerLeftAut _)

/-- The components of a restricted monoidal automorphism are the components at the image under
`F`, conjugated by the scalar extension of `ι`. -/
@[simp]
theorem tensorAutMapOfIso_apply_asIso_hom_hom_app (R : Type u) [CommRing R] [Algebra K R]
    (η : Aut (LaxMonoidalFunctor.of (ω'.scalarExtension R))) (X : C) :
    (tensorAutMapOfIso F ι R η).asIso.hom.hom.app X =
      (ModuleCat.extendScalars (algebraMap K R)).map (ι.inv.app X) ≫
        η.asIso.hom.hom.app (F.obj X) ≫
          (ModuleCat.extendScalars (algebraMap K R)).map (ι.hom.app X) := by
  simp only [tensorAutMapOfIso, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, Aut.autMulEquivOfIso_apply_asIso,
    Iso.trans_hom, Iso.symm_hom, LaxMonoidalFunctor.comp_hom, NatTrans.comp_app]
  rw [Functor.whiskerLeftAut_apply_asIso_hom_hom_app]
  -- Normalize the bundling constructors before applying the scalar-extension component API.
  dsimp only [LaxMonoidalFunctor.isoMk, LaxMonoidalFunctor.homMk, LaxMonoidalFunctor.of]
  simp only [scalarExtensionIsoOfIso_inv_app, scalarExtensionIsoOfIso_hom_app]

/-- Restriction along a lax monoidal functor commutes with base change of the value algebra. -/
theorem tensorAutMapOfIso_tensorAutMapValue (f : R →ₐ[K] S)
    (η : Aut (LaxMonoidalFunctor.of (ω'.scalarExtension R))) :
    tensorAutMapOfIso F ι S (ω'.tensorAutMapValue f η) =
      ω.tensorAutMapValue f (tensorAutMapOfIso F ι R η) := by
  ext X : 5
  simp only [tensorAutMapOfIso_apply_asIso_hom_hom_app,
    tensorAutMapValue_apply_asIso_hom_hom_app]
  -- The lemma matches the goal by unfolding `scalarExtension` to extension of scalars after the
  -- fibre functor.
  exact ModuleCat.extendScalarsComp'_conj_naturality f _ _ _

end Restriction

section Transport

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.LaxMonoidal]
variable {ω} {ω' : D ⥤ ModuleCat.{u} K} [ω'.LaxMonoidal] (ι : F ⋙ ω' ≅ ω)
  [NatTrans.IsMonoidal ι.hom]

/-- Transport of monoidal automorphisms of scalar extension along a lax monoidal functor `F` and a
monoidal isomorphism `ι : F ⋙ ω' ≅ ω` of fibre functors. Precomposition with `F` has to be fully
faithful on lax monoidal functors to `ModuleCat R`, as it is for the functor of a monoidal
equivalence. -/
noncomputable def tensorAutEquivOfIso (R : Type u) [CommRing R] [Algebra K R]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful] :
    Aut (LaxMonoidalFunctor.of (ω'.scalarExtension R)) ≃*
      Aut (LaxMonoidalFunctor.of (ω.scalarExtension R)) :=
  (F.whiskerLeftAutEquiv _).trans
    (Aut.autMulEquivOfIso (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _
      (.of (F ⋙ ω'.scalarExtension R)) (.of (ω.scalarExtension R))
      (scalarExtensionIsoOfIso F ι R)
      (inferInstanceAs (NatTrans.IsMonoidal (scalarExtensionIsoOfIso F ι R).hom))))

/-- The transport `tensorAutEquivOfIso` is the restriction `tensorAutMapOfIso`. -/
-- Not `simp`: the component formula below is the simp normal form.
theorem tensorAutEquivOfIso_apply (R : Type u) [CommRing R] [Algebra K R]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]
    (η : Aut (LaxMonoidalFunctor.of (ω'.scalarExtension R))) :
    tensorAutEquivOfIso F ι R η = tensorAutMapOfIso F ι R η := by
  rw [tensorAutEquivOfIso, tensorAutMapOfIso, MulEquiv.trans_apply, MonoidHom.comp_apply,
    Functor.whiskerLeftAutEquiv_apply, MulEquiv.coe_toMonoidHom]

/-- The components of a transported monoidal automorphism are the components at the image under
`F`, conjugated by the scalar extension of `ι`. -/
@[simp]
theorem tensorAutEquivOfIso_apply_asIso_hom_hom_app (R : Type u) [CommRing R] [Algebra K R]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]
    (η : Aut (LaxMonoidalFunctor.of (ω'.scalarExtension R))) (X : C) :
    (tensorAutEquivOfIso F ι R η).asIso.hom.hom.app X =
      (ModuleCat.extendScalars (algebraMap K R)).map (ι.inv.app X) ≫
        η.asIso.hom.hom.app (F.obj X) ≫
          (ModuleCat.extendScalars (algebraMap K R)).map (ι.hom.app X) := by
  rw [tensorAutEquivOfIso_apply, tensorAutMapOfIso_apply_asIso_hom_hom_app]

/-- The component at `F.obj X` of the inverse transport of a monoidal automorphism is its component
at `X`, conjugated by the scalar extension of `ι`. -/
@[simp]
theorem tensorAutEquivOfIso_symm_apply_asIso_hom_hom_app (R : Type u) [CommRing R] [Algebra K R]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]
    (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) (X : C) :
    ((tensorAutEquivOfIso F ι R).symm η).asIso.hom.hom.app (F.obj X) =
      (ModuleCat.extendScalars (algebraMap K R)).map (ι.hom.app X) ≫
        η.asIso.hom.hom.app X ≫
          (ModuleCat.extendScalars (algebraMap K R)).map (ι.inv.app X) := by
  obtain ⟨θ, rfl⟩ := (tensorAutEquivOfIso F ι R).surjective η
  let S := ModuleCat.extendScalars (algebraMap K R)
  have h (f : S.obj ((F ⋙ ω').obj X) ⟶ S.obj ((F ⋙ ω').obj X)) :
      f = S.map (ι.hom.app X) ≫ (S.map (ι.inv.app X) ≫ f ≫ S.map (ι.hom.app X)) ≫
        S.map (ι.inv.app X) := by
    simp only [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      Functor.map_id, Category.comp_id, Category.id_comp]
  rw [MulEquiv.symm_apply_apply, tensorAutEquivOfIso_apply_asIso_hom_hom_app]
  -- The component of `θ` is an endomorphism as in `h` by unfolding `scalarExtension`.
  exact h _

/-- The transport `tensorAutEquivOfIso` commutes with base change of the value algebra. -/
theorem tensorAutEquivOfIso_tensorAutMapValue
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} S)).Full]
    [(F.precomposeLaxMonoidal (E := ModuleCat.{u} S)).Faithful]
    (f : R →ₐ[K] S)
    (η : Aut (LaxMonoidalFunctor.of (ω'.scalarExtension R))) :
    tensorAutEquivOfIso F ι S (ω'.tensorAutMapValue f η) =
      ω.tensorAutMapValue f (tensorAutEquivOfIso F ι R η) := by
  rw [tensorAutEquivOfIso_apply, tensorAutEquivOfIso_apply, tensorAutMapOfIso_tensorAutMapValue]

end Transport

section TransportFunctor

variable {D : Type u₁} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.LaxMonoidal]
variable {ω} {ω' : D ⥤ ModuleCat.{u} K} [ω'.LaxMonoidal] (ι : F ⋙ ω' ≅ ω)
  [NatTrans.IsMonoidal ι.hom]
  [∀ R : CommAlgCat.{u} K, (F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Full]
  [∀ R : CommAlgCat.{u} K, (F.precomposeLaxMonoidal (E := ModuleCat.{u} R)).Faithful]

/-- The tensor-automorphism functors of fibre functors that correspond under a lax monoidal functor
`F` are isomorphic if precomposition with `F` is fully faithful on lax monoidal functors to
`ModuleCat R` for every `R`, as it is for the functor of a monoidal equivalence. The two categories
are in the same universe, so that the two functors take values in the same category of groups. -/
noncomputable def tensorAutFunctorIsoOfIso : ω'.tensorAutFunctor ≅ ω.tensorAutFunctor :=
  NatIso.ofComponents (fun R ↦ (tensorAutEquivOfIso F ι R).toGrpIso) fun φ ↦ by
    have h : GrpCat.ofHom (ω'.tensorAutMapValue φ.hom) ≫ (tensorAutEquivOfIso F ι _).toGrpIso.hom =
        (tensorAutEquivOfIso F ι _).toGrpIso.hom ≫ GrpCat.ofHom (ω.tensorAutMapValue φ.hom) := by
      refine GrpCat.hom_ext (MonoidHom.ext fun η ↦ ?_)
      simp only [MulEquiv.toGrpIso_hom, GrpCat.hom_comp, GrpCat.hom_ofHom, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, tensorAutEquivOfIso_tensorAutMapValue]
    rw [tensorAutFunctor_map, tensorAutFunctor_map]
    -- The values of the two functors are the groups in `h` by definition (`tensorAutFunctor_obj`).
    exact h

/-- The components of `tensorAutFunctorIsoOfIso` are the transports `tensorAutEquivOfIso`. -/
@[simp]
theorem tensorAutFunctorIsoOfIso_hom_app (R : CommAlgCat.{u} K) :
    (tensorAutFunctorIsoOfIso F ι).hom.app R = (tensorAutEquivOfIso F ι R).toGrpIso.hom := by
  simp only [tensorAutFunctorIsoOfIso, NatIso.ofComponents_hom_app]

/-- The components of the inverse of `tensorAutFunctorIsoOfIso` are the inverses of the transports
`tensorAutEquivOfIso`. -/
@[simp]
theorem tensorAutFunctorIsoOfIso_inv_app (R : CommAlgCat.{u} K) :
    (tensorAutFunctorIsoOfIso F ι).inv.app R = (tensorAutEquivOfIso F ι R).toGrpIso.inv := by
  simp only [tensorAutFunctorIsoOfIso, NatIso.ofComponents_inv_app]

/-- On elements, the components of `tensorAutFunctorIsoOfIso` are the transports
`tensorAutEquivOfIso`. -/
theorem tensorAutFunctorIsoOfIso_hom_app_apply (R : CommAlgCat.{u} K)
    (η : Aut (LaxMonoidalFunctor.of (ω'.scalarExtension R))) :
    (tensorAutFunctorIsoOfIso F ι).hom.app R η = tensorAutEquivOfIso F ι R η := by
  rw [tensorAutFunctorIsoOfIso_hom_app]
  -- `η` lies in the value at `R` of `ω'.tensorAutFunctor` by definition (`tensorAutFunctor_obj`).
  exact ConcreteCategory.congr_hom (MulEquiv.toGrpIso_hom (X := GrpCat.of _) (Y := GrpCat.of _)
    (tensorAutEquivOfIso F ι R)) η

/-- On elements, the components of the inverse of `tensorAutFunctorIsoOfIso` are the inverses of the
transports `tensorAutEquivOfIso`. -/
theorem tensorAutFunctorIsoOfIso_inv_app_apply (R : CommAlgCat.{u} K)
    (η : Aut (LaxMonoidalFunctor.of (ω.scalarExtension R))) :
    (tensorAutFunctorIsoOfIso F ι).inv.app R η = (tensorAutEquivOfIso F ι R).symm η := by
  rw [tensorAutFunctorIsoOfIso_inv_app]
  -- `η` lies in the value at `R` of `ω.tensorAutFunctor` by definition (`tensorAutFunctor_obj`).
  exact ConcreteCategory.congr_hom (MulEquiv.toGrpIso_inv (X := GrpCat.of _) (Y := GrpCat.of _)
    (tensorAutEquivOfIso F ι R)) η

end TransportFunctor

end CategoryTheory.Functor
