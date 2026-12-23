/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Localization
public import TauCeti.Algebra.Homology.MixedComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Localization.Predicate

/-!
# The derived category of mixed complexes

The **derived category of mixed complexes** in a preadditive category `C` with homology is the
localization of the category of mixed complexes at the quasi-isomorphisms, the morphisms inducing
isomorphisms on the homology of the underlying `b`-complexes. For modules over a commutative ring
`k`, mixed complexes are the same as differential graded modules over the exterior algebra
`Λ = k[ε]/ε²` with `ε` of homological degree `1` acting by `B`, and this category is the derived
category `D(Λ)`. The comparison with differential graded modules is not carried out here.

When `C` is abelian, this is not the derived category of the category of mixed complexes in `C`,
whose objects are complexes of mixed complexes and in which homology is computed in mixed
complexes. A mixed complex with vanishing `b`-homology becomes zero in the derived category
(`TauCeti.MixedComplex.DerivedCategory.isZero_Q_obj_iff`), but it need not be zero itself.

We use Mathlib's localization, so its universal property applies to functors and to natural
transformations. The `b`-homology descends to the derived category, and hence a morphism of mixed
complexes becomes invertible there exactly when it is a quasi-isomorphism: no further morphisms of
mixed complexes are inverted.

## Main definitions

* `TauCeti.MixedComplex.DerivedCategory C`: the derived category of mixed complexes.
* `TauCeti.MixedComplex.DerivedCategory.Q`: the localization functor.
* `TauCeti.MixedComplex.DerivedCategory.homologyFunctor`: the `b`-homology in degree `n`, that is
  Hochschild homology `HH_n`, on the derived category.
* `TauCeti.MixedComplex.DerivedCategory.homologyFunctorOf`: more generally, the homology of any
  functor `Φ` from mixed complexes to chain complexes preserving quasi-isomorphisms.
* `TauCeti.MixedComplex.DerivedCategory.homologyFunctorOfMap`: natural transformations between
  such homology functors extend to the derived category.

## Main results

* `TauCeti.MixedComplex.DerivedCategory.isIso_Q_map_iff`: `Q` inverts exactly the
  quasi-isomorphisms.
* `TauCeti.MixedComplex.DerivedCategory.isZero_Q_obj_iff`: a mixed complex becomes zero exactly
  when its `b`-complex is acyclic.
* `TauCeti.MixedComplex.DerivedCategory.isZero_iff_isZero_homologyFunctor_obj`: an object of the
  derived category is zero exactly when its `b`-homology vanishes.
* `TauCeti.MixedComplex.DerivedCategory.exact_homologyFunctorOfMap_app`: exact sequences between
  homology functors, natural in the mixed complex, remain exact on the derived category.

## References

* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), §§2.2-2.4.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [CategoryWithHomology C]

/-- The **derived category of mixed complexes** in `C`: the category of mixed complexes localized
at the quasi-isomorphisms of the underlying `b`-complexes. For modules over a commutative ring this
is the derived category of the exterior algebra on a generator of homological degree `1`. -/
abbrev DerivedCategory := (quasiIso C).Localization

namespace DerivedCategory

/-- The localization functor from mixed complexes to their derived category. -/
noncomputable abbrev Q : MixedComplex C ⥤ DerivedCategory C := (quasiIso C).Q

section HomologyOfLocalizerMorphism

variable {C}
variable (Φ : LocalizerMorphism (quasiIso C)
  (HomologicalComplex.quasiIso C (ComplexShape.down ℤ))) (n : ℤ)

/-- The homology in degree `n` of a functor `Φ` from mixed complexes to chain complexes which
preserves quasi-isomorphisms, as a functor on the derived category of mixed complexes. The functors
`TauCeti.MixedComplex.DerivedCategory.homologyFunctor`, `cyclicHomologyFunctor`,
`negativeCyclicHomologyFunctor` and `periodicCyclicHomologyFunctor` are obtained in this way. -/
noncomputable def homologyFunctorOf : DerivedCategory C ⥤ C :=
  Localization.lift (Φ.functor ⋙ HomologicalComplex.homologyFunctor C _ n)
    (fun _ _ f hf ↦ HomologicalComplex.homologyFunctor_inverts_quasiIso C _ n _ (Φ.map f hf)) (Q C)

@[no_expose]
noncomputable instance : Localization.Lifting (Q C) (quasiIso C)
    (Φ.functor ⋙ HomologicalComplex.homologyFunctor C _ n) (homologyFunctorOf Φ n) :=
  Localization.liftingLift _ _ (Q C)

/-- On mixed complexes, `homologyFunctorOf Φ n` is the homology in degree `n` of `Φ`. -/
noncomputable def homologyFunctorOfFactors :
    Q C ⋙ homologyFunctorOf Φ n ≅ Φ.functor ⋙ HomologicalComplex.homologyFunctor C _ n :=
  Localization.Lifting.iso (Q C) (quasiIso C) _ _

section NatTrans

variable {Φ n} {Ψ Ξ : LocalizerMorphism (quasiIso C)
  (HomologicalComplex.quasiIso C (ComplexShape.down ℤ))} {m l : ℤ}

/-- A transformation `H_n (Φ M) ⟶ H_m (Ψ M)`, natural in the mixed complex `M`, extends uniquely to
the derived category of mixed complexes. -/
noncomputable def homologyFunctorOfMap (τ : Φ.functor ⋙ HomologicalComplex.homologyFunctor C _ n ⟶
    Ψ.functor ⋙ HomologicalComplex.homologyFunctor C _ m) :
    homologyFunctorOf Φ n ⟶ homologyFunctorOf Ψ m :=
  Localization.liftNatTrans (Q C) (quasiIso C) _ _ _ _ τ

/-- On mixed complexes, `homologyFunctorOfMap τ` is `τ`. -/
@[reassoc]
lemma homologyFunctorOfMap_app_Q_obj
    (τ : Φ.functor ⋙ HomologicalComplex.homologyFunctor C _ n ⟶
      Ψ.functor ⋙ HomologicalComplex.homologyFunctor C _ m) (M : MixedComplex C) :
    (homologyFunctorOfMap τ).app ((Q C).obj M) =
      (homologyFunctorOfFactors Φ n).hom.app M ≫ τ.app M ≫
        (homologyFunctorOfFactors Ψ m).inv.app M :=
  Localization.liftNatTrans_app (Q C) (quasiIso C) _ _ _ _ τ M

variable (τ : Φ.functor ⋙ HomologicalComplex.homologyFunctor C _ n ⟶
    Ψ.functor ⋙ HomologicalComplex.homologyFunctor C _ m)
  (σ : Ψ.functor ⋙ HomologicalComplex.homologyFunctor C _ m ⟶
    Ξ.functor ⋙ HomologicalComplex.homologyFunctor C _ l)

instance [IsIso τ] : IsIso (homologyFunctorOfMap τ) :=
  (Localization.liftNatIso (Q C) (quasiIso C) _ _ (homologyFunctorOf Φ n) (homologyFunctorOf Ψ m)
    (asIso τ)).isIso_hom

/-- If `τ` followed by `σ` is zero on mixed complexes, it is zero on the derived category. -/
lemma homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero
    (w : ∀ M, τ.app M ≫ σ.app M = 0) (X : DerivedCategory C) :
    (homologyFunctorOfMap τ).app X ≫ (homologyFunctorOfMap σ).app X = 0 :=
  Localization.liftNatTrans_app_comp_liftNatTrans_app_eq_zero (Q C) (quasiIso C) _ _ _ τ σ w X

/-- If the sequence `H_n (Φ M) ⟶ H_m (Ψ M) ⟶ H_l (Ξ M)` is exact for every mixed complex `M`, it is
exact on the derived category of mixed complexes. -/
lemma exact_homologyFunctorOfMap_app (w : ∀ M, τ.app M ≫ σ.app M = 0)
    (h : ∀ M, (ShortComplex.mk (τ.app M) (σ.app M) (w M)).Exact) (X : DerivedCategory C) :
    (ShortComplex.mk _ _
      (homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero τ σ w X)).Exact :=
  Localization.exact_liftNatTrans_app (Q C) (quasiIso C) _ _ _ τ σ w h X

end NatTrans

section LocalizedFunctor

variable [(HomologicalComplex.quasiIso C (ComplexShape.down ℤ)).HasLocalization]

/-- On mixed complexes, the functor on the derived category of mixed complexes induced by `Φ` is
`Φ`. -/
noncomputable def localizedFunctorFactors :
    Q C ⋙ Φ.localizedFunctor (Q C) HomologicalComplexUpToQuasiIso.Q ≅
      Φ.functor ⋙ HomologicalComplexUpToQuasiIso.Q :=
  Localization.Lifting.iso (Q C) (quasiIso C) _ _

/-- The homology of the functor induced by `Φ` on the derived category of mixed complexes, with
values in chain complexes up to quasi-isomorphism, is `homologyFunctorOf Φ n`. -/
noncomputable def localizedFunctorCompHomologyFunctorIso :
    Φ.localizedFunctor (Q C) HomologicalComplexUpToQuasiIso.Q ⋙
      HomologicalComplexUpToQuasiIso.homologyFunctor C _ n ≅ homologyFunctorOf Φ n :=
  Localization.liftNatIso (Q C) (quasiIso C)
    ((Φ.functor ⋙ HomologicalComplexUpToQuasiIso.Q) ⋙
      HomologicalComplexUpToQuasiIso.homologyFunctor C _ n)
    (Φ.functor ⋙ HomologicalComplex.homologyFunctor C _ n) _ _
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ.functor
      (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C _ n))

end LocalizedFunctor

end HomologyOfLocalizerMorphism

/-- The functor taking a mixed complex to its underlying `b`-complex preserves
quasi-isomorphisms. -/
abbrev forgetLocalizerMorphism :
    LocalizerMorphism (quasiIso C) (HomologicalComplex.quasiIso C (ComplexShape.down ℤ)) :=
  .ofEq (F := forget C) rfl

/-- The `b`-homology in degree `n` of an object of the derived category of mixed complexes. For the
mixed complex of an algebra this is Hochschild homology `HH_n`. -/
noncomputable abbrev homologyFunctor (n : ℤ) : DerivedCategory C ⥤ C :=
  homologyFunctorOf (forgetLocalizerMorphism C) n

variable {C}

/-- The localization functor inverts exactly the quasi-isomorphisms of mixed complexes. -/
@[simp]
theorem isIso_Q_map_iff {M N : MixedComplex C} (f : M ⟶ N) :
    IsIso ((Q C).map f) ↔ quasiIso C f := by
  refine ⟨fun hf ↦ (mem_quasiIso_iff_isIso_homologyMap f).2 fun n ↦ ?_,
    Localization.inverts (Q C) (quasiIso C) f⟩
  exact (NatIso.isIso_map_iff (homologyFunctorOfFactors (forgetLocalizerMorphism C) n) f).1
    (inferInstanceAs (IsIso ((homologyFunctor C n).map ((Q C).map f))))

/-- A mixed complex becomes a zero object of the derived category exactly when its underlying
`b`-complex is acyclic. -/
@[simp]
theorem isZero_Q_obj_iff (M : MixedComplex C) :
    IsZero ((Q C).obj M) ↔ M.complex.Acyclic := by
  refine ⟨fun hM n ↦ ?_, fun hM ↦ ?_⟩
  · -- `Q` identifies the identity of `M` with zero, so both induce the same map on homology.
    let e := homologyFunctorOfFactors (forgetLocalizerMorphism C) n
    have h : HomologicalComplex.homologyMap (Hom.hom (𝟙 M)) n =
        HomologicalComplex.homologyMap (Hom.hom (0 : M ⟶ M)) n :=
      (cancel_epi (e.hom.app M)).1 <| (e.hom.naturality (𝟙 M)).symm.trans <|
        (congrArg (fun f ↦ (homologyFunctor C n).map f ≫ _)
          (hM.eq_of_src ((Q C).map (𝟙 M)) ((Q C).map 0))).trans (e.hom.naturality 0)
    rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
    simpa using h
  · have := (hM 0).hasZeroObject
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := MixedComplex C)
    have hf : quasiIso C (0 : Z ⟶ M) := HomologicalComplex.quasiIso_of_acyclic _
      (HomologicalComplex.acyclic_of_isZero _ (Z.isZero_iff.1 hZ)) hM
    have := (isIso_Q_map_iff _).2 hf
    exact (Localization.isZero_obj (Q C) (quasiIso C) hZ).of_iso (asIso ((Q C).map 0)).symm

instance [HasZeroObject C] : HasZeroObject (DerivedCategory C) :=
  (Localization.isZero_obj (Q C) (quasiIso C) (isZero_zero _)).hasZeroObject

/-- An object of the derived category of mixed complexes is zero exactly when all its `b`-homology
vanishes. -/
theorem isZero_iff_isZero_homologyFunctor_obj (X : DerivedCategory C) :
    IsZero X ↔ ∀ n, IsZero ((homologyFunctor C n).obj X) := by
  have := Localization.essSurj (Q C) (quasiIso C)
  let e := (Q C).objObjPreimageIso X
  rw [← e.isZero_iff, isZero_Q_obj_iff, HomologicalComplex.acyclic_iff]
  refine forall_congr' fun n ↦ ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology,
    ← ((homologyFunctor C n).mapIso e).isZero_iff]
  exact ((homologyFunctorOfFactors (forgetLocalizerMorphism C) n).app _).isZero_iff.symm

end DerivedCategory

end MixedComplex

end TauCeti
