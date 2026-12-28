/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.LocalCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.Injective.Ext
public import TauCeti.CategoryTheory.Abelian.RightDerived.Colimit
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Local cohomology is the right derived functor of `J`-power torsion

Let `R` be a commutative ring and `J` an ideal of `R`. The `J`-power torsion functor
`Γ_J(M) = ⋃ₙ (0 :_M Jⁿ)` (`localCohomology.torsionFunctor J`) sends a module to its `J`-primary
component `Ideal.primaryComponent M J`, the elements killed by a power of `J`. Mathlib defines the
local cohomology module `H^i_J(M) = (localCohomology J i).obj M` as the colimit over `n` of the
modules `Extⁱ(R ⧸ Jⁿ, M)`. This file proves that `H^i_J` is the `i`-th right derived functor of
`Γ_J` (`localCohomology.isoRightDerivedTorsionFunctor`), naturally in the module.

Evaluation at `1` identifies `Hom(R ⧸ Jⁿ, M)` with the elements of `M` killed by `Jⁿ`, so `Γ_J`
is the filtered colimit of the functors `Hom(R ⧸ Jⁿ, -)` (`localCohomology.isColimitTorsionCocone`).
Right derived functors commute with filtered colimits of functors of modules, because filtered
colimits of modules are exact (`CategoryTheory.Limits.Cocone.isColimitRightDerived`), and the
right derived functors of `Hom(R ⧸ Jⁿ, -)` are the groups `Extⁱ(R ⧸ Jⁿ, -)`
(`CategoryTheory.rightDerivedLinearCoyonedaIsoExt`). On the term of index `n` of the colimit the
comparison is the map `Extⁱ(R ⧸ Jⁿ, M) ⟶ Rⁱ Γ_J(M)` induced by evaluation at `1`
(`localCohomology.ι_isoRightDerivedTorsionFunctor_hom`).

No Noetherian or finiteness hypothesis is needed: the comparison holds for every ideal of every
commutative ring. Such hypotheses enter only when `Rⁱ Γ_J(M)` is compared with the cohomology of
`M~` on `Spec R` with supports in `V(J)`.

## Main definitions

* `localCohomology.torsionFunctor J`: the `J`-power torsion functor `M ↦ Γ_J(M)`.
* `localCohomology.homToTorsionFunctor J n`: evaluation at `1`, `Hom(R ⧸ Jⁿ, -) ⟶ Γ_J`.
* `localCohomology.torsionCocone J`: the cocone of these maps over the diagram `n ↦ Hom(R ⧸ Jⁿ, -)`.
* `localCohomology.isoRightDerivedTorsionFunctor J i`: the natural isomorphism
  `H^i_J ≅ Rⁱ Γ_J`.

## Main results

* `localCohomology.isColimitTorsionCocone`: `Γ_J(M) = colim_n Hom(R ⧸ Jⁿ, M)` for every module `M`.
* `localCohomology.ι_isoRightDerivedTorsionFunctor_hom`: the isomorphism `H^i_J ≅ Rⁱ Γ_J` on the
  term `Extⁱ(R ⧸ Jⁿ, -)` of the colimit.
* `localCohomology.isoRightDerivedTorsionFunctor_hom_app_ιApp_extMk`: the same on the class of a
  cocycle of the chosen injective resolution, which goes to the derived class of its value at `1`.
* `localCohomology.linear_localCohomology`: as a consequence, `H^i_J` is `R`-linear.

## References

* [Stacks Project, Lemma 47.8.2](https://stacks.math.columbia.edu/tag/0954), for a finitely
  generated ideal and in the derived category.
* M. Brodmann and R. Sharp, *Local cohomology: an algebraic introduction with geometric
  applications*, §1.3.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace localCohomology

variable {R : Type u} [CommRing R] (J : Ideal R)

/-- The `J`-power torsion functor `Γ_J`, sending a module `M` to its `J`-primary component
`⋃ₙ (0 :_M Jⁿ)`, the submodule of elements killed by a power of `J`. -/
-- Exposed: elements of `Γ_J(M)` are used as elements of `Ideal.primaryComponent M J`.
@[expose]
noncomputable def torsionFunctor : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (Ideal.primaryComponent M J)
  map f := ModuleCat.ofHom (Ideal.primaryComponent.map J f.hom)

@[simp]
lemma torsionFunctor_obj (M : ModuleCat.{u} R) :
    (torsionFunctor J).obj M = ModuleCat.of R (Ideal.primaryComponent M J) :=
  (rfl)

@[simp]
lemma torsionFunctor_map {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (torsionFunctor J).map f = ModuleCat.ofHom (Ideal.primaryComponent.map J f.hom) :=
  (rfl)

instance : (torsionFunctor J).Additive where
  map_add {_ _ _ _} := by
    ext
    rfl

/-- The `J`-power torsion functor is `R`-linear. -/
instance linear_torsionFunctor : (torsionFunctor J).Linear R where
  map_smul {_ _} _ _ := by
    ext
    rfl

/-- Evaluation at `1`, the natural map `Hom(R ⧸ Jⁿ, M) ⟶ Γ_J(M)`: a map `R ⧸ Jⁿ ⟶ M` sends `1` to
an element killed by `Jⁿ`. -/
noncomputable def homToTorsionFunctor (n : ℕ) :
    (linearCoyoneda R (ModuleCat.{u} R)).obj (op (ModuleCat.of R (R ⧸ J ^ n))) ⟶
      torsionFunctor J where
  app M := ModuleCat.ofHom <|
    Submodule.inclusion (le_iSup (fun i : ℕ ↦ Submodule.torsionBySet R M ↑(J ^ i)) n) ∘ₗ
      ((J ^ n).quotientLinearMapEquivTorsionBySet M).toLinearMap ∘ₗ
        ModuleCat.homLinearEquiv.toLinearMap
  naturality _ _ g := by
    ext f
    apply Subtype.ext
    -- both sides are `g (f 1)`, by the formula for evaluation at `1`
    exact ((J ^ n).coe_quotientLinearMapEquivTorsionBySet_apply _ (f ≫ g).hom).trans
      (congrArg g ((J ^ n).coe_quotientLinearMapEquivTorsionBySet_apply _ f.hom)).symm

/-- Evaluation at `1` sends a map `f : R ⧸ Jⁿ ⟶ M` to `f 1`. -/
-- Not `@[simp]`: `simp` rewrites the carrier `Hom(R ⧸ Jⁿ, M)` of `f` in the left-hand side
-- (`CategoryTheory.linearCoyoneda_obj_obj_carrier`), so it is not in simp normal form.
lemma coe_homToTorsionFunctor_app_apply (n : ℕ) (M : ModuleCat.{u} R)
    (f : ModuleCat.of R (R ⧸ J ^ n) ⟶ M) :
    Subtype.val ((homToTorsionFunctor J n).app M f) = f (1 : R ⧸ J ^ n) :=
  (J ^ n).coe_quotientLinearMapEquivTorsionBySet_apply M f.hom

/-- Evaluation at `1` is injective: a map out of `R ⧸ Jⁿ` is determined by the image of `1`. -/
lemma homToTorsionFunctor_app_injective (n : ℕ) (M : ModuleCat.{u} R) :
    Function.Injective ((homToTorsionFunctor J n).app M) := by
  intro (f : ModuleCat.of R (R ⧸ J ^ n) ⟶ M) (g : ModuleCat.of R (R ⧸ J ^ n) ⟶ M) h
  have h1 : f (1 : R ⧸ J ^ n) = g 1 := (coe_homToTorsionFunctor_app_apply J n M f).symm.trans
    ((congrArg Subtype.val h).trans (coe_homToTorsionFunctor_app_apply J n M g))
  exact ModuleCat.hom_ext (((J ^ n).quotientLinearMapEquivTorsionBySet M).injective
    (Subtype.ext (by simpa only [Ideal.coe_quotientLinearMapEquivTorsionBySet_apply] using h1)))

/-- The cocone exhibiting `Γ_J` as the colimit of the functors `Hom(R ⧸ Jⁿ, -)`, with legs the
evaluations at `1` (`localCohomology.homToTorsionFunctor`). -/
-- Exposed: the type of its legs is computed from the indexing diagram.
@[expose]
noncomputable def torsionCocone :
    Cocone ((ringModIdeals (idealPowersDiagram J)).op ⋙ linearCoyoneda R (ModuleCat.{u} R)) where
  pt := torsionFunctor J
  ι :=
    { app t := homToTorsionFunctor J t.unop.unop
      naturality t t' g := by
        ext M f
        apply Subtype.ext
        -- both sides are `f 1`, as the transition map `R ⧸ Jᵐ ⟶ R ⧸ Jⁿ` sends `1` to `1`
        have h1 {I I' : Ideal R} (h : I ≤ Submodule.comap LinearMap.id I') :
            Submodule.mapQ I I' LinearMap.id h (1 : R ⧸ I) = 1 := by
          rw [← map_one (Ideal.Quotient.mk I), ← Ideal.Quotient.mk_eq_mk, Submodule.mapQ_apply,
            LinearMap.id_apply, Ideal.Quotient.mk_eq_mk, map_one]
        refine (coe_homToTorsionFunctor_app_apply J _ M _).trans ?_
        refine Eq.trans ?_ (coe_homToTorsionFunctor_app_apply J _ M f).symm
        exact congrArg (ConcreteCategory.hom (f : ModuleCat.of R (R ⧸ J ^ t.unop.unop) ⟶ M))
          (h1 (leOfHom ((idealPowersDiagram J).map g.unop))) }

@[simp]
lemma torsionCocone_pt : (torsionCocone J).pt = torsionFunctor J :=
  (rfl)

@[simp]
lemma torsionCocone_ι_app (t : ℕᵒᵖᵒᵖ) :
    (torsionCocone J).ι.app t = homToTorsionFunctor J t.unop.unop :=
  (rfl)

/-- `Γ_J(M)` is the colimit of the modules `Hom(R ⧸ Jⁿ, M)` along evaluation at `1`: every element
killed by a power of `J` is the image of `1` under a map from some `R ⧸ Jⁿ`, and the evaluation
maps are injective. -/
noncomputable def isColimitTorsionCocone (M : ModuleCat.{u} R) :
    IsColimit (((evaluation _ _).obj M).mapCocone (torsionCocone J)) := by
  -- The forgetful functor reflects colimits indexed by `ℕᵒᵖᵒᵖ`, which is filtered and lives in
  -- `Type`, below the universe of `R`.
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} R)) :=
    preservesFilteredColimitsOfSize_shrink.{0, u, 0, u} _
  have : ReflectsColimitsOfShape ℕᵒᵖᵒᵖ (forget (ModuleCat.{u} R)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine isColimitOfReflects (forget (ModuleCat.{u} R))
    (Types.FilteredColimit.isColimitOf _ _ ?_ ?_)
  · rintro ⟨m, hm⟩
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ m).mp hm
    refine ⟨op (op n),
      ModuleCat.ofHom (((J ^ n).quotientLinearMapEquivTorsionBySet M).symm ⟨m, hn⟩), ?_⟩
    apply Subtype.ext
    -- the leg of index `n` sends the preimage of `m` back to `m`
    let e := (J ^ n).quotientLinearMapEquivTorsionBySet M
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨m, hn⟩)).symm.trans
      (((J ^ n).coe_quotientLinearMapEquivTorsionBySet_apply M (e.symm ⟨m, hn⟩)).trans
        (coe_homToTorsionFunctor_app_apply J n M (ModuleCat.ofHom (e.symm ⟨m, hn⟩))).symm)
  · intro i j x y h
    refine ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j, ?_⟩
    apply homToTorsionFunctor_app_injective J _ M
    -- both sides are the images of `x` and `y` under the legs of indices `i` and `j`
    exact (Cocone.w_apply (((evaluation _ _).obj M).mapCocone (torsionCocone J))
      (IsFiltered.leftToMax i j) x).trans (h.trans (Cocone.w_apply
        (((evaluation _ _).obj M).mapCocone (torsionCocone J)) (IsFiltered.rightToMax i j) y).symm)

/-- The functors `Hom(R ⧸ Jⁿ, -)` are additive. -/
instance (t : ℕᵒᵖᵒᵖ) :
    (((ringModIdeals (idealPowersDiagram J)).op ⋙ linearCoyoneda R (ModuleCat.{u} R)).obj
      t).Additive :=
  inferInstanceAs ((linearCoyoneda R (ModuleCat.{u} R)).obj _).Additive

/-- The diagram of the right derived functors of the `Hom(R ⧸ Jⁿ, -)` is the diagram of the
`Extⁱ(R ⧸ Jⁿ, -)` defining local cohomology. -/
private noncomputable def rightDerivedDiagramIsoDiagram (i : ℕ) :
    ((ringModIdeals (idealPowersDiagram J)).op ⋙
        linearCoyoneda R (ModuleCat.{u} R)).rightDerivedDiagram i ≅
      diagram (idealPowersDiagram J) i :=
  NatIso.ofComponents (fun _ ↦ rightDerivedLinearCoyonedaIsoExt R _ i) fun _ ↦
    rightDerivedLinearCoyonedaIsoExt_hom_naturality_left R _ _ i

/-- **Local cohomology is derived torsion.** For any commutative ring `R` and ideal `J`, the local
cohomology functor `H^i_J`, the colimit of the `Extⁱ(R ⧸ Jⁿ, -)`, is naturally isomorphic to the
`i`-th right derived functor of the `J`-power torsion functor `Γ_J`. On the term of index `n` it
is the map induced by evaluation at `1` (`localCohomology.ι_isoRightDerivedTorsionFunctor_hom`). -/
noncomputable def isoRightDerivedTorsionFunctor (i : ℕ) :
    localCohomology J i ≅ (torsionFunctor J).rightDerived i :=
  have : (torsionCocone J).pt.Additive := inferInstanceAs (torsionFunctor J).Additive
  HasColimit.isoOfNatIso (rightDerivedDiagramIsoDiagram J i).symm ≪≫
    colimit.isoColimitCocone
      ⟨_, (torsionCocone J).isColimitRightDerived (isColimitTorsionCocone J) i⟩

/-- Local cohomology is `R`-linear: as a right derived functor of the `R`-linear functor `Γ_J`
(`localCohomology.isoRightDerivedTorsionFunctor`), multiplication by `r` on `M` induces
multiplication by `r` on `H^i_J(M)`. -/
instance linear_localCohomology (i : ℕ) : (localCohomology J i).Linear R :=
  Functor.linear_of_iso R (isoRightDerivedTorsionFunctor J i).symm

/-- On the term `Extⁱ(R ⧸ Jⁿ, -)` of the colimit defining `H^i_J`, the isomorphism
`H^i_J ≅ Rⁱ Γ_J` is the map `Extⁱ(R ⧸ Jⁿ, -) ≅ Rⁱ Hom(R ⧸ Jⁿ, -) ⟶ Rⁱ Γ_J` induced by evaluation
at `1`. -/
@[reassoc]
lemma ι_isoRightDerivedTorsionFunctor_hom (i n : ℕ) :
    colimit.ι (diagram (idealPowersDiagram J) i) (op (op n)) ≫
        (isoRightDerivedTorsionFunctor J i).hom =
      (rightDerivedLinearCoyonedaIsoExt R (ModuleCat.of R (R ⧸ J ^ n)) i).inv ≫
        NatTrans.rightDerived (homToTorsionFunctor J n) i := by
  -- `localCohomology J i` is by definition the colimit of `diagram (idealPowersDiagram J) i`, so
  -- the composite is only type-correct after unfolding it and the steps are chained by `trans`.
  refine (HasColimit.ι_isoOfNatIso_hom_assoc _ _ _).trans ?_
  exact congrArg _ (colimit.isoColimitCocone_ι_hom _ _)

/-- On the class in `Extⁱ(R ⧸ Jⁿ, M)` of a cocycle `u : R ⧸ Jⁿ ⟶ Iⁱ` of the chosen injective
resolution `I` of `M`, the isomorphism `H^i_J ≅ Rⁱ Γ_J` is the derived class, computed by `I`, of
the cocycle `u(1)` of `Γ_J(I)`. -/
lemma isoRightDerivedTorsionFunctor_hom_app_ιApp_extMk (i n : ℕ) (M : ModuleCat.{u} R)
    (u : ModuleCat.of R (R ⧸ J ^ n) ⟶ (injectiveResolution M).cocomplex.X i)
    (hu : u ≫ (injectiveResolution M).cocomplex.d i (i + 1) = 0) :
    (isoRightDerivedTorsionFunctor J i).hom.app M
        (ιApp J i (op (op n)) M ((injectiveResolution M).extMk u (i + 1) rfl hu)) =
      ((injectiveResolution M).isoRightDerivedObj (torsionFunctor J) i).inv
        (HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (homToTorsionFunctor J n) _).app
            (injectiveResolution M).cocomplex) i
          (((injectiveResolution M).linearCoyonedaComplex R
            (ModuleCat.of R (R ⧸ J ^ n))).moduleCatKerHomologyClass (by simp) ⟨u, hu⟩)) := by
  let I := injectiveResolution M
  let H := (linearCoyoneda R (ModuleCat.{u} R)).obj (op (ModuleCat.of R (R ⧸ J ^ n)))
  let κ := (I.linearCoyonedaComplex R (ModuleCat.of R (R ⧸ J ^ n))).moduleCatKerHomologyClass
    (n := i) (m := i + 1) (by simp) ⟨u, hu⟩
  -- the class of `u` in `Ext` is the derived class of `κ`
  have h₁ : (rightDerivedLinearCoyonedaIsoExt R (ModuleCat.of R (R ⧸ J ^ n)) i).inv.app M
      (I.extMk u (i + 1) rfl hu) = (I.isoRightDerivedObj H i).inv κ := by
    rw [← I.homologyLinearCoyonedaEquiv_moduleCatKerHomologyClass (k := R) i ⟨u, hu⟩,
      ← rightDerivedLinearCoyonedaIsoExt_hom_app_isoRightDerivedObj_inv_apply R
        (ModuleCat.of R (R ⧸ J ^ n)) i M]
    exact ((rightDerivedLinearCoyonedaIsoExt R _ i).app M).hom_inv_id_apply _
  -- on the term of index `n`, `H^i_J ≅ Rⁱ Γ_J` is induced by evaluation at `1`
  have h : (isoRightDerivedTorsionFunctor J i).hom.app M
      (ιApp J i (op (op n)) M (I.extMk u (i + 1) rfl hu)) =
      (NatTrans.rightDerived (homToTorsionFunctor J n) i).app M
        ((rightDerivedLinearCoyonedaIsoExt R (ModuleCat.of R (R ⧸ J ^ n)) i).inv.app M
          (I.extMk u (i + 1) rfl hu)) :=
    ConcreteCategory.congr_hom (congr_app (ι_isoRightDerivedTorsionFunctor_hom J i n) M)
      (I.extMk u (i + 1) rfl hu)
  rw [h, h₁, I.rightDerived_app_eq, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Iso.inv_hom_id_apply, HomologicalComplex.homologyFunctor_map]

end localCohomology
