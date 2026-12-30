/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Trivial
public import TauCeti.CategoryTheory.Abelian.RightDerived.CompVanishing

/-!
# The first cohomology along a composite

Let `f : X ⟶ Y`, and let `M` be a module sheaf on `X` with `R¹ f_* M = 0`; nothing is asked of
`Rᵠ f_* M` for `q ≥ 2`. Then `R¹ (f ≫ g)_* M ≅ R¹ g_* (f_* M)` for every `g : Y ⟶ Z`
(`higherDirectImageOneCompIso`), and `H¹(X, M) ≅ H¹(Y, f_* M)` over `R` if `f` is a morphism over
a commutative ring `R` (`cohomologyOneBaseLinearEquivPushforward`).

If `R¹ f_* 𝒪_X = 0` and `f` is an isomorphism on functions over every open of `Y`, then
`R¹ (f ≫ g)_* 𝒪_X ≅ R¹ g_* 𝒪_Y` (`higherDirectImageOneTrivialCompIso`), and `H¹(X, 𝒪_X)` and
`H¹(Y, 𝒪_Y)` have the same finrank over `R` (`finrank_cohomology_one_trivial_eq`).
-/

public section

noncomputable section

open CategoryTheory Limits Functor AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {M : X.Modules}

/-- **The first higher direct image along a composite.** If `R¹ f_* M = 0`, then
`R¹ (f ≫ g)_* M ≅ R¹ g_* (f_* M)`. Nothing is asked of `Rᵠ f_* M` for `q ≥ 2`. -/
def higherDirectImageOneCompIso (hM : IsZero ((f.higherDirectImage 1).obj M)) :
    ((f ≫ g).higherDirectImage 1).obj M ≅
      (g.higherDirectImage 1).obj ((Scheme.Modules.pushforward f).obj M) :=
  ((NatIso.rightDerived (Scheme.Modules.pushforwardComp f g) 1).app M).symm ≪≫
    (Scheme.Modules.pushforward g).rightDerivedOneCompObjIso (Scheme.Modules.pushforward f)
      (fun _ _ ↦ (Functor.rightAcyclic_iff _ _).1 (g.rightAcyclic_pushforward_of_isFlasque _) 0) hM

/-- `higherDirectImageOneCompIso` is `R¹ (f ≫ g)_* M ≅ R¹ (g_* f_*) (M) ≅ R¹ g_* (f_* M)`. -/
theorem higherDirectImageOneCompIso_hom (hM : IsZero ((f.higherDirectImage 1).obj M)) :
    (f.higherDirectImageOneCompIso g hM).hom =
      (NatIso.rightDerived (Scheme.Modules.pushforwardComp f g) 1).inv.app M ≫
        ((Scheme.Modules.pushforward g).rightDerivedOneCompObjIso _ (fun _ _ ↦
          (Functor.rightAcyclic_iff _ _).1 (g.rightAcyclic_pushforward_of_isFlasque _) 0) hM).hom :=
  (rfl)

/-- The isomorphism `R¹ (f ≫ g)_* M ≅ R¹ g_* (f_* M)` is natural in `M` with `R¹ f_* M = 0`. -/
@[reassoc]
theorem higherDirectImageOneCompIso_hom_naturality {N : X.Modules} (φ : M ⟶ N)
    (hM : IsZero ((f.higherDirectImage 1).obj M)) (hN : IsZero ((f.higherDirectImage 1).obj N)) :
    ((f ≫ g).higherDirectImage 1).map φ ≫ (f.higherDirectImageOneCompIso g hN).hom =
      (f.higherDirectImageOneCompIso g hM).hom ≫
        (g.higherDirectImage 1).map ((Scheme.Modules.pushforward f).map φ) := by
  rw [higherDirectImageOneCompIso_hom, higherDirectImageOneCompIso_hom, Category.assoc]
  exact ((CommSq.mk (NatTrans.naturality _ φ)).vert_comp
    (CommSq.mk (Functor.rightDerivedOneCompObjIso_hom_naturality _ _ _ φ hM hN))).w

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [f.IsOver (Spec (.of R))]

/-- **The first cohomology of a direct image.** For `f : X ⟶ Y` over a commutative ring `R` and a
module sheaf `M` with `R¹ f_* M = 0`, there is an `R`-linear `H¹(X, M) ≃ H¹(Y, f_* M)`. -/
def cohomologyOneBaseLinearEquivPushforward (M : X.Modules)
    (hM : IsZero ((f.higherDirectImage 1).obj M)) :
    Cohomology M 1 ≃ₗ[R] Cohomology ((pushforward f).obj M) 1 :=
  ((rightDerivedGlobalSectionsBaseFunctorIso R X 1).symm.app M ≪≫
    (NatIso.rightDerived (pushforwardCompGlobalSectionsBaseIso f) 1).symm.app M ≪≫
    (globalSectionsBaseFunctor R Y).rightDerivedOneCompObjIso (pushforward f) (fun _ _ ↦
      (Functor.rightAcyclic_iff _ _).1 (rightAcyclic_globalSectionsBaseFunctor R _) 0) hM ≪≫
    (rightDerivedGlobalSectionsBaseFunctorIso R Y 1).app _).toLinearEquiv

/-- If `R¹ f_* M = 0`, the equivalence `H¹(X, M) ≃ H¹(Y, f_* M)` over `R` is the composite
`H¹(X, M) ≅ R¹ Γ_R(X, -) (M) ≅ R¹ Γ_R(Y, f_* -) (M) ≅ R¹ Γ_R(Y, -) (f_* M) ≅ H¹(Y, f_* M)`. -/
theorem cohomologyOneBaseLinearEquivPushforward_eq (M : X.Modules)
    (hM : IsZero ((f.higherDirectImage 1).obj M)) :
    f.cohomologyOneBaseLinearEquivPushforward R M hM =
      ((rightDerivedGlobalSectionsBaseFunctorIso R X 1).symm.app M ≪≫
        (NatIso.rightDerived (pushforwardCompGlobalSectionsBaseIso f) 1).symm.app M ≪≫
        (globalSectionsBaseFunctor R Y).rightDerivedOneCompObjIso (pushforward f)
          (fun _ _ ↦ (Functor.rightAcyclic_iff _ _).1
            (rightAcyclic_globalSectionsBaseFunctor R _) 0) hM ≪≫
        (rightDerivedGlobalSectionsBaseFunctorIso R Y 1).app _).toLinearEquiv :=
  (rfl)

/-- The equivalence `H¹(X, M) ≃ H¹(Y, f_* M)` over `R` is natural in `M` with `R¹ f_* M = 0`. -/
theorem cohomologyOneBaseLinearEquivPushforward_naturality {M N : X.Modules} (φ : M ⟶ N)
    (hM : IsZero ((f.higherDirectImage 1).obj M)) (hN : IsZero ((f.higherDirectImage 1).obj N))
    (x : Cohomology M 1) :
    f.cohomologyOneBaseLinearEquivPushforward R N hN (cohomologyMapBaseLinear R X φ 1 x) =
      cohomologyMapBaseLinear R Y ((pushforward f).map φ) 1
        (f.cohomologyOneBaseLinearEquivPushforward R M hM x) := by
  simp only [cohomologyOneBaseLinearEquivPushforward_eq,
    ← integerCoherentCohomologyFunctor_map_hom_natCast]
  exact ConcreteCategory.congr_hom
    ((CommSq.mk ((rightDerivedGlobalSectionsBaseFunctorIso R X 1).inv.naturality φ)).vert_comp
      ((CommSq.mk (NatTrans.naturality _ φ)).vert_comp
      ((CommSq.mk (Functor.rightDerivedOneCompObjIso_hom_naturality _ _ _ φ hM hN)).vert_comp
        (CommSq.mk ((rightDerivedGlobalSectionsBaseFunctorIso R Y 1).hom.naturality _))))).w x

variable {C D S : Scheme.{u}} (c : C ⟶ D) (hf : ∀ U, IsIso (c.app U))
  (hc : IsZero ((c.higherDirectImage 1).obj (InvertibleSheaf.trivial C).obj)) (p : D ⟶ S)

/-- `R¹ (c ≫ p)_* 𝒪_C ≅ R¹ p_* 𝒪_D`, for `c` an isomorphism on functions with `R¹ c_* 𝒪_C = 0`. -/
def higherDirectImageOneTrivialCompIso :
    ((c ≫ p).higherDirectImage 1).obj (InvertibleSheaf.trivial C).obj ≅
      (p.higherDirectImage 1).obj (InvertibleSheaf.trivial D).obj :=
  c.higherDirectImageOneCompIso p hc ≪≫
    (p.higherDirectImage 1).mapIso (c.trivialIsoPushforwardTrivial hf).symm

/-- `higherDirectImageOneTrivialCompIso` is `R¹ (c ≫ p)_* 𝒪_C ≅ R¹ p_* (c_* 𝒪_C) ≅ R¹ p_* 𝒪_D`. -/
theorem higherDirectImageOneTrivialCompIso_hom :
    (c.higherDirectImageOneTrivialCompIso hf hc p).hom = (c.higherDirectImageOneCompIso p hc).hom ≫
      (p.higherDirectImage 1).map (c.trivialIsoPushforwardTrivial hf).inv :=
  (rfl)

include hf hc in
/-- Let `c : C ⟶ D`, over a commutative ring `K`, be an isomorphism on functions over every open of
`D` with `R¹ c_* 𝒪_C = 0`. Then `H¹(C, 𝒪_C)` and `H¹(D, 𝒪_D)` have the same finrank over `K`. -/
theorem finrank_cohomology_one_trivial_eq (K : Type u) [CommRing K]
    [C.Over (Spec (.of K))] [D.Over (Spec (.of K))] [c.IsOver (Spec (.of K))] :
    Module.finrank K (Cohomology (InvertibleSheaf.trivial C).obj 1) =
      Module.finrank K (Cohomology (InvertibleSheaf.trivial D).obj 1) :=
  ((c.cohomologyOneBaseLinearEquivPushforward K _ hc).trans
    (cohomologyBaseLinearEquivOfIso K (c.trivialIsoPushforwardTrivial hf).symm 1)).finrank_eq

end AlgebraicGeometry.Scheme.Hom
