/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-!
# Base change of finite étale schemes and of their coordinate algebras

Under the affine anti-equivalence `TauCeti.FiniteEtaleScheme.spec`, scalar extension of finite étale
algebras along `R → S` corresponds to pullback of finite étale schemes along `Spec S ⟶ Spec R`
(`TauCeti.FiniteEtaleScheme.baseChangeOpCompSpecIso`). So if scalar extension is essentially
surjective, or an equivalence, then the same holds for the actual scheme pullback over the
corresponding affine bases. This allows algebraic lifting results to be used for geometric
restriction functors.

The components of the comparison are those of
`TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv`; no second pullback functor or choice of
affine presentation is introduced.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

universe u

namespace TauCeti.FiniteEtaleScheme

/-- **Scalar extension of finite étale algebras is pullback of finite étale schemes.** For an
`R`-algebra `S` and a finite étale `R`-algebra `A`, the spectrum of `S ⊗[R] A` is naturally the
base change of `Spec A` along `Spec S ⟶ Spec R`. -/
noncomputable def baseChangeOpCompSpecIso (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    (CommAlgCat.FiniteEtale.baseChange.{u} R S).op ⋙ spec (.of S) ≅
      spec (.of R) ⋙ pullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _
    (specObjObjIso (.of S) ((CommAlgCat.FiniteEtale.baseChange R S).obj A.unop) ≪≫
      -- `baseChange` has underlying algebra `S ⊗[R] A` by definition.
      (TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv R A.unop.obj S
        ((CommAlgCat.FiniteEtale.baseChange R S).obj A.unop).obj AlgEquiv.refl).symm ≪≫
      (Over.pullback (Spec.algebraMap R S)).mapIso (specObjObjIso (.of R) A.unop).symm)) (by
    intro A B f
    ext1
    have h₁ := spec_map_hom_comp_specObjObjIso_hom (.of S)
      ((CommAlgCat.FiniteEtale.baseChange R S).map f.unop)
    have h₂ := spec_map_hom_comp_specObjObjIso_hom (.of R) f.unop
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h₂
    have h₃ := congrArg (Over.pullback (Spec.algebraMap R S)).map h₂
    simp only [Functor.map_comp] at h₃
    have h₄ := TauCeti.AlgebraicGeometry.homMk_SpecMap_comp_pullbackSpecIsoOfAlgEquiv_inv
      (R := R) (T := S) (C := ((CommAlgCat.FiniteEtale.baseChange R S).obj B.unop).obj)
      (C' := ((CommAlgCat.FiniteEtale.baseChange R S).obj A.unop).obj) AlgEquiv.refl AlgEquiv.refl
      f.unop.hom.hom ((CommAlgCat.FiniteEtale.baseChange R S).map f.unop).hom.hom
      -- The components of `baseChange` on morphisms are `Algebra.TensorProduct.map` by definition.
      (fun b ↦ (Algebra.TensorProduct.map_tmul _ _ _ _).trans (by rw [map_one]; rfl))
    refine ((reassoc_of% h₁) _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine ((reassoc_of% h₄) _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) h₃.symm)

/-- The components of `baseChangeOpCompSpecIso` are those of
`TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv`, up to the identifications `specObjObjIso` of
the underlying objects. -/
theorem baseChangeOpCompSpecIso_hom_app_hom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (A : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ) :
    ((baseChangeOpCompSpecIso R S).hom.app A).hom =
      (specObjObjIso (.of S) ((CommAlgCat.FiniteEtale.baseChange R S).obj A.unop)).hom ≫
        (TauCeti.AlgebraicGeometry.pullbackSpecIsoOfAlgEquiv R A.unop.obj S
          ((CommAlgCat.FiniteEtale.baseChange R S).obj A.unop).obj AlgEquiv.refl).inv ≫
        (Over.pullback (Spec.algebraMap R S)).map (specObjObjIso (.of R) A.unop).inv :=
  (rfl)

/-- If scalar extension of finite étale algebras is essentially surjective, then so is
pullback of finite étale schemes along the corresponding affine morphism. -/
theorem essSurj_pullback_of_essSurj_baseChange (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [(CommAlgCat.FiniteEtale.baseChange.{u} R S).EssSurj] :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).EssSurj := by
  -- Synthesis does not find the exported instance for `spec (.of S)`; apply it explicitly.
  have := essSurj_spec (.of S)
  have := Functor.essSurj_of_iso (baseChangeOpCompSpecIso R S)
  exact ⟨fun Y ↦ ⟨_, ⟨(spec (.of R) ⋙ pullback _).objObjPreimageIso Y⟩⟩⟩

/-- If scalar extension of finite étale algebras is an equivalence of categories, then so is
pullback of finite étale schemes along the corresponding affine morphism. -/
theorem isEquivalence_pullback_of_isEquivalence_baseChange (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] [(CommAlgCat.FiniteEtale.baseChange.{u} R S).IsEquivalence] :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).IsEquivalence := by
  -- As above, the instances for `spec` have to be applied explicitly.
  have := isEquivalence_spec (.of R)
  have := isEquivalence_spec (.of S)
  have := Functor.isEquivalence_of_iso (baseChangeOpCompSpecIso R S)
  exact Functor.isEquivalence_of_comp_left (spec (.of R)) _

end TauCeti.FiniteEtaleScheme
