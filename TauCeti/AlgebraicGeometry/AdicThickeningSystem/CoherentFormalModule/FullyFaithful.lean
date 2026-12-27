/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Basic
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.ModuleSections
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Sections
import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Colimits
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Ample
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.CategoryTheory.Functor.MapBijective

/-!
# Full faithfulness of completion on finite locally free sheaves

Let `I` be an ideal sheaf on a scheme `X`. The completion functor sends a finite locally free sheaf
`E` to the coherent formal module `(E / I ^ (n + 1) E)ₙ` on the formal completion of `X` along
`V(I)`. This file relates its full faithfulness to the comparison
`Γ(X, E) ⟶ lim_n Γ(V(I ^ (n + 1)), E|_{V(I ^ (n + 1))})` of global sections with formal sections
(`Scheme.Modules.toFormalSections`), following Stacks, Lemma 52.15.1 (0EKP). Consider the conditions

1. `X` is quasi-affine and the comparison is bijective for `𝒪_X`;
2. `X` has an ample line bundle `L` and the comparison is bijective for `L^{⊗n}` for all large `n`;
3. the comparison is bijective for every finite locally free sheaf on `X`;
4. completion is fully faithful on finite locally free sheaves.

Then (1) ⇒ (2) ⇒ (3) ⇔ (4). Stacks assumes that `X` is Noetherian; this is not needed here, and in
(2) it is enough to have infinitely many `n`.

The formal sections of `𝓗om(E, F)` are the morphisms between the completions of `E` and `F`, for `E`
finite locally free (`Scheme.formalCompletion.completionFunctorHomEquiv`, Stacks, Lemma 30.23.5
(0882)); this relates (3) and (4). It also turns sections of `E` into morphisms from `E^∨` to `𝒪_X`,
and on a scheme with an ample line bundle `L` morphisms out of a finitely presented sheaf are
controlled by those out of the negative powers of `L`
(`Scheme.formalCompletion.bijective_completionFunctor_map_of_isAmple`).

## Main definitions

* `Scheme.formalCompletion.completionFunctorHomEquiv`: morphisms from the completion of a finite
  locally free sheaf `E` to the completion of `F` are the formal sections of `𝓗om(E, F)`,
  naturally in `F` (`completionFunctorHomEquiv_comp_map`) and in `E`
  (`completionFunctorHomEquiv_map_comp`).

## Main results

* `Scheme.formalCompletion.bijective_completionFunctor_map_iff`: completion is bijective on
  morphisms `E ⟶ F` exactly when every formal section of `𝓗om(E, F)` comes from a unique global
  section.
* `Scheme.formalCompletion.full_and_faithful_finiteLocallyFreeCompletionFunctor_iff`: (3) ⇔ (4).
* `Scheme.Modules.bijective_toFormalSections_of_isAmple`: (2) ⇒ (3).
* `Scheme.Modules.bijective_toFormalSections_tensorPow_trivial`: (1) ⇒ (2), with `L = 𝒪_X`, which is
  ample when `X` is quasi-affine.
* `Scheme.Modules.bijective_toFormalSections_of_isQuasiAffine`: (1) ⇒ (3).

On a quasi-affine scheme, (1) and (4) are therefore equivalent
(`full_and_faithful_finiteLocallyFreeCompletionFunctor_iff_of_isQuasiAffine`).

## References

* [The Stacks Project, Lemma 52.15.1](https://stacks.math.columbia.edu/tag/0EKP)
* [The Stacks Project, Lemma 30.23.5](https://stacks.math.columbia.edu/tag/0882)
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Filter

universe u

namespace AlgebraicGeometry.Scheme.formalCompletion

open Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem
open TauCeti.AlgebraicGeometry.Descent TauCeti.CompactCoefficients

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-! ### Morphisms between completions -/

/-- Morphisms `φ` and `ψ` between the levels `n + 1` and `n` of the completions of `M` and `N` are
compatible with the reduction isomorphisms exactly when `φ` restricts to `ψ`. -/
private theorem modulesPullHom_eq_iff_transitionIso {M N : FinitelyPresentedSheaf X} (n : ℕ)
    (φ : (pullback (toScheme X I (n + 1))).obj ((FinitelyPresentedSheaf.toModules X).obj M) ⟶
      (pullback (toScheme X I (n + 1))).obj ((FinitelyPresentedSheaf.toModules X).obj N))
    (ψ : (pullback (toScheme X I n)).obj ((FinitelyPresentedSheaf.toModules X).obj M) ⟶
      (pullback (toScheme X I n)).obj ((FinitelyPresentedSheaf.toModules X).obj N)) :
    modulesPullHom φ ((X.formalCompletion I).ι n) (toScheme X I n) (toScheme X I n)
        (ι_toScheme X I n) (ι_toScheme X I n) = ψ ↔
      (pullback ((X.formalCompletion I).ι n)).map φ ≫
          (((completionFunctor X I).obj N).transitionIso n).hom =
        (((completionFunctor X I).obj M).transitionIso n).hom ≫ ψ := by
  -- The reduction isomorphisms of a completion are the comparisons of iterated pullbacks.
  have h (M : FinitelyPresentedSheaf X) : ((completionFunctor X I).obj M).transitionIso n =
      (pullbackComp ((X.formalCompletion I).ι n) (toScheme X I (n + 1)) ≪≫
        pullbackCongr (ι_toScheme X I n)).app ((FinitelyPresentedSheaf.toModules X).obj M) :=
    completionFunctor_obj_transitionIso X I M n
  rw [h, h, Iso.app_hom, Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app]
  exact (modulesPullHom_eq_iff φ _ _ _ _ _ ψ).trans (Eq.congr_right (Category.assoc _ _ _).symm)

variable (E : FiniteLocallyFreeSheaf X) (F : FinitelyPresentedSheaf X)

/-- **Morphisms between completions are formal sections of the internal Hom** (Stacks, Lemma 30.23.5
(0882), for a finite locally free source): for a finite locally free sheaf `E` and a finitely
presented sheaf `F` on `X`, morphisms from the completion of `E` to the completion of `F` are the
formal sections of `𝓗om(E, F)` along `V(I)`. On the infinitesimal neighbourhood `V(I ^ (n + 1))`,
both are the morphisms between the restrictions of `E` and `F`. -/
@[stacks 0882 "for a finite locally free source"]
def completionFunctorHomEquiv :
    ((completionFunctor X I).obj ((FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E) ⟶
        (completionFunctor X I).obj F) ≃
      ((ihom E.obj).obj ((FinitelyPresentedSheaf.toModules X).obj F)).formalSections I where
  toFun φ := ⟨fun n ↦ (E.pullbackIhomSectionsEquiv (toScheme X I n)
      ((FinitelyPresentedSheaf.toModules X).obj F)).symm (φ.app n),
    (Tower.mem_lim _).mpr fun n ↦
      (E.bigSectionsRestrictLE_pullbackIhomSectionsEquiv_symm (toScheme X I (n + 1))
        ((FinitelyPresentedSheaf.toModules X).obj F) ((X.formalCompletion I).ι n)
          (ι_toScheme X I n) (φ.app (n + 1))).trans <| congrArg _ <|
            (modulesPullHom_eq_iff_transitionIso I
              (M := (FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E) (N := F) n _ _).mpr
                (φ.naturality n)⟩
  invFun x :=
    { app n := E.pullbackIhomSectionsEquiv (toScheme X I n)
        ((FinitelyPresentedSheaf.toModules X).obj F) (x.val n)
      naturality n := (modulesPullHom_eq_iff_transitionIso I
          (M := (FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E) (N := F) n _ _).mp <|
        (E.pullbackIhomSectionsEquiv_bigSectionsRestrictLE (toScheme X I (n + 1))
          ((FinitelyPresentedSheaf.toModules X).obj F) ((X.formalCompletion I).ι n)
            (ι_toScheme X I n) (x.val (n + 1))).symm.trans <|
              congrArg _ ((Tower.mem_lim _).mp x.property n) }
  left_inv φ := CoherentFormalModule.hom_ext fun n ↦
    (E.pullbackIhomSectionsEquiv (toScheme X I n)
      ((FinitelyPresentedSheaf.toModules X).obj F)).apply_symm_apply (φ.app n)
  right_inv x := Tower.lim_ext _ fun n ↦
    (E.pullbackIhomSectionsEquiv (toScheme X I n)
      ((FinitelyPresentedSheaf.toModules X).obj F)).symm_apply_apply (x.val n)

/-- The formal section of `𝓗om(E, F)` of a morphism `φ` between completions is given on
`V(I ^ (n + 1))` by the section of `φ.app n`. -/
@[simp]
theorem coe_completionFunctorHomEquiv_apply
    (φ : (completionFunctor X I).obj ((FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E) ⟶
      (completionFunctor X I).obj F) (n : ℕ) :
    (completionFunctorHomEquiv I E F φ).val n =
      (E.pullbackIhomSectionsEquiv (toScheme X I n)
        ((FinitelyPresentedSheaf.toModules X).obj F)).symm (φ.app n) :=
  (rfl)

/-- The morphism between completions of a formal section `x` of `𝓗om(E, F)` is given on
`V(I ^ (n + 1))` by the morphism of the section `x n`. -/
@[simp]
theorem completionFunctorHomEquiv_symm_apply_app
    (x : ((ihom E.obj).obj ((FinitelyPresentedSheaf.toModules X).obj F)).formalSections I) (n : ℕ) :
    ((completionFunctorHomEquiv I E F).symm x).app n =
      E.pullbackIhomSectionsEquiv (toScheme X I n) ((FinitelyPresentedSheaf.toModules X).obj F)
        (x.val n) :=
  (rfl)

/-- Under `completionFunctorHomEquiv`, the completion of a morphism `φ : E ⟶ F` corresponds to the
family of restrictions of `φ`, viewed as a global section of `𝓗om(E, F)`. -/
theorem completionFunctorHomEquiv_map
    (φ : (FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E ⟶ F) :
    completionFunctorHomEquiv I E F ((completionFunctor X I).map φ) =
      ((ihom E.obj).obj ((FinitelyPresentedSheaf.toModules X).obj F)).toFormalSections I
        (unitHomEquivTop _ (curry' (C := X.Modules) (X := E.obj)
          ((FinitelyPresentedSheaf.toModules X).map φ))) :=
  Tower.lim_ext _ fun n ↦ (Equiv.symm_apply_eq _).mpr <|
    (E.pullbackIhomSectionsEquiv_pullbackSectionsLE (toScheme X I n)
      ((FinitelyPresentedSheaf.toModules X).obj F)
        ((FinitelyPresentedSheaf.toModules X).map φ)).symm.trans <|
          congrArg _ (coe_toFormalSections_apply _ I _ n).symm

variable {F} in
/-- `completionFunctorHomEquiv` is natural in the target: postcomposition with the completion of
`b : F ⟶ F'` corresponds to the map on formal sections induced by `𝓗om(E, b)`. -/
theorem completionFunctorHomEquiv_comp_map {F' : FinitelyPresentedSheaf X} (b : F ⟶ F')
    (φ : (completionFunctor X I).obj ((FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E) ⟶
      (completionFunctor X I).obj F) :
    completionFunctorHomEquiv I E F' (φ ≫ (completionFunctor X I).map b) =
      (formalSectionsTowerMap I
        ((ihom E.obj).map ((FinitelyPresentedSheaf.toModules X).map b))).limMap
          (completionFunctorHomEquiv I E F φ) := by
  refine Tower.lim_ext _ fun n ↦ (Equiv.symm_apply_eq _).mpr ?_
  rw [Tower.Hom.coe_limMap_apply, Tower.Hom.onProduct_apply, formalSectionsTowerMap_app_apply,
    FiniteLocallyFreeSheaf.pullbackIhomSectionsEquiv_map_ihom_map_app]
  -- The levels of the completion of `b` are its pullbacks (`completionFunctor_map_app`).
  exact congrArg (· ≫ (pullback (toScheme X I n)).map ((FinitelyPresentedSheaf.toModules X).map b))
    (Equiv.apply_symm_apply _ (φ.app n)).symm

variable {E} in
/-- `completionFunctorHomEquiv` is natural in the source: precomposition with the completion of
`a : E ⟶ E'` corresponds to the map on formal sections induced by precomposition with `a` on
`𝓗om(E', F)`. -/
theorem completionFunctorHomEquiv_map_comp {E' : FiniteLocallyFreeSheaf X} (a : E ⟶ E')
    (φ : (completionFunctor X I).obj ((FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E') ⟶
      (completionFunctor X I).obj F) :
    completionFunctorHomEquiv I E F
        ((completionFunctor X I).map ((FiniteLocallyFreeSheaf.toFinitelyPresented X).map a) ≫ φ) =
      (formalSectionsTowerMap I
        ((pre a.hom).app ((FinitelyPresentedSheaf.toModules X).obj F))).limMap
          (completionFunctorHomEquiv I E' F φ) := by
  refine Tower.lim_ext _ fun n ↦ (Equiv.symm_apply_eq _).mpr ?_
  rw [Tower.Hom.coe_limMap_apply, Tower.Hom.onProduct_apply, formalSectionsTowerMap_app_apply,
    FiniteLocallyFreeSheaf.pullbackIhomSectionsEquiv_map_pre_app_app]
  -- The levels of the completion of `a` are its pullbacks (`completionFunctor_map_app`).
  exact congrArg ((pullback (toScheme X I n)).map a.hom ≫ ·)
    (Equiv.apply_symm_apply _ (φ.app n)).symm

/-- For a finite locally free sheaf `E` and a finitely presented sheaf `F`, completion is bijective
on morphisms `E ⟶ F` exactly when every formal section of `𝓗om(E, F)` comes from a unique global
section. -/
theorem bijective_completionFunctor_map_iff :
    Function.Bijective ((completionFunctor X I).map :
        ((FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E ⟶ F) → _) ↔
      Function.Bijective
        (((ihom E.obj).obj ((FinitelyPresentedSheaf.toModules X).obj F)).toFormalSections I) := by
  -- Global sections of `𝓗om(E, F)` are the morphisms `E ⟶ F`.
  let e : ((FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E ⟶ F) ≃
      Γ((ihom E.obj).obj ((FinitelyPresentedSheaf.toModules X).obj F), ⊤) :=
    (Functor.FullyFaithful.ofFullyFaithful (FinitelyPresentedSheaf.toModules X)).homEquiv.trans <|
      (curryHomEquiv' (C := X.Modules)).trans (unitHomEquivTop _)
  have h : completionFunctorHomEquiv I E F ∘ (completionFunctor X I).map =
      toFormalSections _ I ∘ e :=
    funext (completionFunctorHomEquiv_map I E F)
  rw [← (completionFunctorHomEquiv I E F).bijective.of_comp_iff', h,
    Function.Bijective.of_comp_iff _ e.bijective]

/-! ### The criterion -/

/-- **Completion is fully faithful on finite locally free sheaves exactly when their sections are
their formal sections** (Stacks, Lemma 52.15.1 (0EKP), (3) ⇔ (4)): the completion functor along
`V(I)` is fully faithful on finite locally free sheaves on `X` if and only if
`Γ(X, E) ⟶ lim_n Γ(V(I ^ (n + 1)), E|_{V(I ^ (n + 1))})` is bijective for every finite locally free
sheaf `E`. -/
@[stacks 0EKP "(3) ⇔ (4)"]
theorem full_and_faithful_finiteLocallyFreeCompletionFunctor_iff :
    (finiteLocallyFreeCompletionFunctor X I).Full ∧
        (finiteLocallyFreeCompletionFunctor X I).Faithful ↔
      ∀ E : FiniteLocallyFreeSheaf X, Function.Bijective (E.obj.toFormalSections I) := by
  have key (E F : FiniteLocallyFreeSheaf X) :
      Function.Bijective ((finiteLocallyFreeCompletionFunctor X I).map : (E ⟶ F) → _) ↔
        Function.Bijective (((ihom E).obj F).obj.toFormalSections I) :=
    (Function.Bijective.of_comp_iff (completionFunctor X I).map
      ((Functor.FullyFaithful.ofFullyFaithful
        (FiniteLocallyFreeSheaf.toFinitelyPresented X)).map_bijective E F)).trans
          (bijective_completionFunctor_map_iff I E
            ((FiniteLocallyFreeSheaf.toFinitelyPresented X).obj F))
  refine ⟨fun ⟨_, _⟩ E ↦ ?_, fun h ↦ ⟨⟨fun {E F} ↦ ((key E F).mpr (h _)).2⟩,
    ⟨fun {E F} ↦ ((key E F).mpr (h _)).1⟩⟩⟩
  -- `E ≅ 𝓗om(𝒪_X, E)`, whose sections are the morphisms `𝒪_X ⟶ E`.
  exact (bijective_toFormalSections_iff_of_iso I ((ObjectProperty.ι _).mapIso
    ((MonoidalClosed.unitNatIso).app E))).mpr <| (key (𝟙_ (FiniteLocallyFreeSheaf X)) E).mp <|
      (Functor.FullyFaithful.ofFullyFaithful
        (finiteLocallyFreeCompletionFunctor X I)).map_bijective _ _

/-- Let `L` be an ample line bundle on `X` and `F` a finitely presented sheaf such that completion
is bijective on morphisms `L^{⊗(-n)} ⟶ F` for infinitely many `n`. Then completion is bijective on
morphisms `G ⟶ F` for every finitely presented sheaf `G`. -/
theorem bijective_completionFunctor_map_of_isAmple {L : InvertibleSheaf X}
    (hL : (LineBundleClass.mk L).IsAmple)
    (h : ∃ᶠ n in atTop, Function.Bijective ((completionFunctor X I).map :
      ((InvertibleSheaf.toFinitelyPresented X).obj (TauCeti.tensorPow L n).dual ⟶ F) → _))
    (G : FinitelyPresentedSheaf X) :
    Function.Bijective ((completionFunctor X I).map : (G ⟶ F) → _) := by
  -- Completion preserves finite colimits, so the sheaves `G` with this property are closed under
  -- finite colimits.
  let P := (completionFunctor X I).leftMapBijective (.singleton F)
  have : P.IsClosedUnderFiniteColimits :=
    ⟨fun J _ _ ↦ (completionFunctor X I).leftMapBijective_isClosedUnderColimitsOfShape _ J⟩
  refine Functor.leftMapBijective_iff.mp (FinitelyPresentedSheaf.prop_of_isAmple P hL
    (h.mono fun n hn ↦ Functor.leftMapBijective_iff.mpr fun Y hY ↦ ?_) G) F
      ((ObjectProperty.singleton_iff _ _).mpr rfl)
  obtain rfl := (ObjectProperty.singleton_iff _ _).mp hY
  exact hn

end

end AlgebraicGeometry.Scheme.formalCompletion

namespace AlgebraicGeometry.Scheme.Modules

open formalCompletion TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- **Sections of vector bundles are formal sections as soon as this holds for high powers of an
ample line bundle** (Stacks, Lemma 52.15.1 (0EKP), (2) ⇒ (3)): if `L` is an ample line bundle on `X`
and every formal section of `L^{⊗n}` along `V(I)` comes from a unique global section for infinitely
many `n`, for instance for all large `n`, then the same holds for every finite locally free sheaf on
`X`. -/
@[stacks 0EKP "(2) ⇒ (3)"]
theorem bijective_toFormalSections_of_isAmple {L : InvertibleSheaf X}
    (hL : (LineBundleClass.mk L).IsAmple)
    (h : ∃ᶠ n in atTop, Function.Bijective ((TauCeti.tensorPow L n).obj.toFormalSections I))
    (E : FiniteLocallyFreeSheaf X) : Function.Bijective (E.obj.toFormalSections I) := by
  let O : FinitelyPresentedSheaf X :=
    (FiniteLocallyFreeSheaf.toFinitelyPresented X).obj (𝟙_ (FiniteLocallyFreeSheaf X))
  -- Sections of `E ≅ 𝓗om(E^∨, 𝒪_X)` are the morphisms `E^∨ ⟶ 𝒪_X`.
  refine (bijective_toFormalSections_iff_of_iso I
    ((ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.evalIso E))).mpr <|
      (bijective_completionFunctor_map_iff I (FiniteLocallyFreeSheaf.dual E) O).mp <|
        bijective_completionFunctor_map_of_isAmple I O hL (h.mono fun n hn ↦ ?_) _
  -- Likewise, morphisms `L^{⊗(-n)} ⟶ 𝒪_X` are the sections of `L^{⊗n}`.
  obtain ⟨e⟩ : Nonempty ((TauCeti.tensorPow L n).obj ≅ (TauCeti.tensorPow L n).dual.dual.obj) :=
    LineBundleClass.mk_eq_mk_iff.mp (by
      rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv])
  exact (bijective_completionFunctor_map_iff I
    ((InvertibleSheaf.toFiniteLocallyFree X).obj (TauCeti.tensorPow L n).dual) O).mpr <|
      (bijective_toFormalSections_iff_of_iso I
        (e ≪≫ eqToIso (InvertibleSheaf.dual_obj _))).mp hn

/-- If every formal section of `𝒪_X` along `V(I)` comes from a unique global section, then the same
holds for all tensor powers of the trivial line bundle. On a quasi-affine scheme the trivial line
bundle is moreover ample (`LineBundleClass.isAmple_one`), which gives Stacks, Lemma 52.15.1 (0EKP),
(1) ⇒ (2). -/
@[stacks 0EKP "(1) ⇒ (2), for `L` the structure sheaf"]
theorem bijective_toFormalSections_tensorPow_trivial
    (h : Function.Bijective ((𝟙_ X.Modules).toFormalSections I)) (n : ℕ) :
    Function.Bijective
      ((TauCeti.tensorPow (InvertibleSheaf.trivial X) n).obj.toFormalSections I) :=
  (bijective_toFormalSections_iff_of_iso I ((ObjectProperty.ι _).mapIso
    (InvertibleSheaf.tensorPowTrivialIso X n) ≪≫ InvertibleSheaf.trivialObjIsoUnit X)).mpr h

/-- **Sections of vector bundles on a quasi-affine scheme are formal sections as soon as this holds
for functions** (Stacks, Lemma 52.15.1 (0EKP), (1) ⇒ (3)): if `X` is quasi-affine and
`Γ(X, 𝒪_X) ⟶ lim_n Γ(V(I ^ (n + 1)), 𝒪)` is bijective, then
`Γ(X, E) ⟶ lim_n Γ(V(I ^ (n + 1)), E|_{V(I ^ (n + 1))})` is bijective for every finite locally free
sheaf `E` on `X`. In terms of functions, the hypothesis is
`Scheme.Modules.bijective_toFormalSections_unit_iff`. -/
@[stacks 0EKP "(1) ⇒ (3)"]
theorem bijective_toFormalSections_of_isQuasiAffine [X.IsQuasiAffine]
    (h : Function.Bijective ((𝟙_ X.Modules).toFormalSections I)) (E : FiniteLocallyFreeSheaf X) :
    Function.Bijective (E.obj.toFormalSections I) :=
  bijective_toFormalSections_of_isAmple I (L := InvertibleSheaf.trivial X)
    (by rw [LineBundleClass.mk_trivial]; exact LineBundleClass.isAmple_one)
      (Frequently.of_forall (bijective_toFormalSections_tensorPow_trivial I h)) E

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.formalCompletion

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- **Full faithfulness of completion on vector bundles over a quasi-affine scheme** (Stacks, Lemma
52.15.1 (0EKP), (1) ⇔ (4)): if `X` is quasi-affine, completion along `V(I)` is fully faithful on
finite locally free sheaves if and only if every formal section of `𝒪_X` along `V(I)` comes from a
unique global section. -/
@[stacks 0EKP "(1) ⇔ (4)"]
theorem full_and_faithful_finiteLocallyFreeCompletionFunctor_iff_of_isQuasiAffine
    [X.IsQuasiAffine] :
    (finiteLocallyFreeCompletionFunctor X I).Full ∧
        (finiteLocallyFreeCompletionFunctor X I).Faithful ↔
      Function.Bijective ((𝟙_ X.Modules).toFormalSections I) :=
  (full_and_faithful_finiteLocallyFreeCompletionFunctor_iff I).trans
    ⟨fun h ↦ h (𝟙_ _), Modules.bijective_toFormalSections_of_isQuasiAffine I⟩

end AlgebraicGeometry.Scheme.formalCompletion
