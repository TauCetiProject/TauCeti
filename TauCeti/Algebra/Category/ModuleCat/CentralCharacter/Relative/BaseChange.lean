/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Basic
public import TauCeti.Algebra.Category.ModuleCat.Pseudofunctor

/-!
# Base change of strict character fibers

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`. For a commutative
`k`-algebra `R` and a character `χ : Z → R`, let `C_R(χ)` be the category of modules over
`R ⊗[k] Λ` which are discrete over `Λ` and on which `Z` acts through `χ`
(`TauCeti.relativeDiscreteCentralCharacterModules`). Let `f : R ⟶ S` be a morphism of commutative
`k`-algebras. If `M` is in `C_R(χ)`, then `S ⊗[R] M` is in `C_S(f ∘ χ)`: the vector `s ⊗ m` is
killed by the annihilator of `m` in `Λ`, which is open, and `z` acts on it by
`s ⊗ χ z • m = f (χ z) • (s ⊗ m)`.

So the base-change functors `CommAlgCat.moduleCatBaseChange Λ f` restrict to functors
`B_f(χ) : C_R(χ) ⥤ C_S(f ∘ χ)`, semilinear along `f` on morphisms. They need not be equivalences,
and no flatness is assumed. The unit comparison `R ⊗[R] M ≅ M` and the composition comparison
`T ⊗[R] M ≅ T ⊗[S] (S ⊗[R] M)` restrict as well, and with them the fibers form a pseudofunctor.

The pseudofunctor is constructed over an arbitrary category `J` of parameters: a functor
`F : J ⥤ CommAlgCat k` gives the coefficients `F j`, and `χ j : Z → F j` are characters compatible
with the arrows of `J`. For example, let `X` be a functor of points, sending a commutative
`k`-algebra `R` to a set `X R` of parameters over `R`, each with a character of `Z` with values in
`R`, naturally in `R`. Then `J` is the category of elements of `X`, whose objects are the pairs
`(R, p)` with `p ∈ X R`, and `F` is its projection. The functor `X` may be defined only on some
coefficient algebras, such as the local Artinian ones.

## Main definitions

* `CommAlgCat.relativeDiscreteCentralCharacterBaseChange f h`: the functor `C_R(χ) ⥤ C_S(ψ)`,
  `M ↦ S ⊗[R] M`, for a character `ψ` with `h : f ∘ χ = ψ`.
* `CommAlgCat.relativeDiscreteCentralCharacterBaseChangeId` and
  `CommAlgCat.relativeDiscreteCentralCharacterBaseChangeComp`: the unit and composition comparisons
  of these functors, whose underlying maps are those of all modules.
* `CommAlgCat.relativeDiscreteCentralCharacterFamily F χ hχ`: the pseudofunctor `j ↦ C_(F j)(χ j)`.
* `CommAlgCat.relativeDiscreteCentralCharacterFamilyι F χ hχ`: its inclusion into the pseudofunctor
  of all modules over `F j ⊗[k] Λ`, a strong transformation with identity naturality isomorphisms.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base,
  and their base change.
-/

public section

universe w v u

open CategoryTheory Bicategory TauCeti
open scoped TensorProduct ModuleCat.Algebra

namespace CommAlgCat

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]

section Functor

variable {R S T : CommAlgCat.{u} k}

/-- Base change carries modules with relative strict character `χ` to modules with relative strict
character `f ∘ χ`. -/
theorem relativeCentralCharacterModules_moduleCatBaseChange (f : R ⟶ S)
    {χ : Subalgebra.center k Λ →ₐ[k] R} {M : ModuleCat.{u} (R ⊗[k] Λ)}
    (hM : relativeCentralCharacterModules χ M) :
    relativeCentralCharacterModules (f.hom.comp χ) ((moduleCatBaseChange Λ f).obj M) := by
  rw [relativeCentralCharacterModules_iff] at hM ⊢
  intro z x
  induction x using moduleCatBaseChange_obj_inductionOn with
  | tmul s m =>
    rw [tmul_smul_moduleCatBaseChangeTmul, one_mul, hM z m, ← moduleCatBaseChangeTmul_smul,
      ← algebraMap_smul (S ⊗[k] Λ) (f.hom.comp χ z), algebraMap_smul_moduleCatBaseChangeTmul,
      AlgHom.comp_apply]
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]

variable [TopologicalSpace Λ]

/-- Base change carries the fiber of a relative strict character `χ` to that of `f ∘ χ`. -/
theorem relativeDiscreteCentralCharacterModules_moduleCatBaseChange (f : R ⟶ S)
    {χ : Subalgebra.center k Λ →ₐ[k] R} {M : ModuleCat.{u} (R ⊗[k] Λ)}
    (hM : relativeDiscreteCentralCharacterModules χ M) :
    relativeDiscreteCentralCharacterModules (f.hom.comp χ) ((moduleCatBaseChange Λ f).obj M) := by
  rw [relativeDiscreteCentralCharacterModules_iff] at hM ⊢
  exact ⟨relativeDiscreteModules_moduleCatBaseChange f hM.1,
    relativeCentralCharacterModules_moduleCatBaseChange f hM.2⟩

/-- Let `f ∘ χ'` be the scalar extension of a character `χ` with values in `k`. If the center of `Λ`
acts on the family `Y` through `χ'`, it acts on the reduction of `Y` along `f` through `χ`. -/
theorem centralCharacterModules_discreteReduction {f : R ⟶ S} {χ : Subalgebra.center k Λ →ₐ[k] k}
    {χ' : Subalgebra.center k Λ →ₐ[k] R} (hχ : f.hom.comp χ' = (Algebra.ofId k S).comp χ)
    {Y : (relativeDiscreteModules.{u} k Λ R).FullSubcategory}
    (hY : relativeCentralCharacterModules χ' Y.obj) :
    centralCharacterModules χ ((discreteReduction Λ f).obj Y).obj := by
  rw [discreteReduction_obj_obj]
  -- `forgetCoefficients` is the restriction of scalars in the criterion, by definition
  exact (relativeCentralCharacterModules_ofId_comp_iff χ _).1
    (hχ ▸ relativeCentralCharacterModules_moduleCatBaseChange f hY)

variable {χ : Subalgebra.center k Λ →ₐ[k] R} {ψ : Subalgebra.center k Λ →ₐ[k] S}
  {φ : Subalgebra.center k Λ →ₐ[k] T}

/-- Base change `M ↦ S ⊗[R] M` along `f : R ⟶ S` between strict character fibers, from the
character `χ` to the character `ψ = f ∘ χ`. The target character is given up to an equality, so
that composites of base changes have the expected targets. -/
@[expose] noncomputable def relativeDiscreteCentralCharacterBaseChange (f : R ⟶ S)
    (h : f.hom.comp χ = ψ) :
    (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory ⥤
      (relativeDiscreteCentralCharacterModules.{u} ψ).FullSubcategory :=
  (relativeDiscreteCentralCharacterModules ψ).lift
    ((relativeDiscreteCentralCharacterModules χ).ι ⋙ moduleCatBaseChange Λ f)
    fun M => h ▸ relativeDiscreteCentralCharacterModules_moduleCatBaseChange f M.property

/-- The module underlying a base change in the fibers is the base change of the module. -/
@[simp]
lemma relativeDiscreteCentralCharacterBaseChange_obj_obj (f : R ⟶ S) (h : f.hom.comp χ = ψ)
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((relativeDiscreteCentralCharacterBaseChange f h).obj M).obj =
      (moduleCatBaseChange Λ f).obj M.obj :=
  rfl

/-- The map underlying a base change in the fibers is the base change of the map. -/
@[simp]
lemma relativeDiscreteCentralCharacterBaseChange_map_hom (f : R ⟶ S) (h : f.hom.comp χ = ψ)
    {M N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory} (φ : M ⟶ N) :
    ((relativeDiscreteCentralCharacterBaseChange f h).map φ).hom =
      (moduleCatBaseChange Λ f).map φ.hom :=
  rfl

/-- Forgetting the character after base change is base change after forgetting the character. -/
lemma relativeDiscreteCentralCharacterBaseChange_comp_ι (f : R ⟶ S) (h : f.hom.comp χ = ψ) :
    relativeDiscreteCentralCharacterBaseChange f h ⋙
        (relativeDiscreteCentralCharacterModules.{u} ψ).ι =
      (relativeDiscreteCentralCharacterModules χ).ι ⋙ moduleCatBaseChange Λ f :=
  rfl

/-- Base change between strict character fibers is additive. -/
instance (f : R ⟶ S) (h : f.hom.comp χ = ψ) :
    (relativeDiscreteCentralCharacterBaseChange f h).Additive :=
  inferInstanceAs ((relativeDiscreteCentralCharacterModules ψ).lift
    ((relativeDiscreteCentralCharacterModules χ).ι ⋙ moduleCatBaseChange Λ f) _).Additive

/-- Base change between strict character fibers is semilinear along `f` on morphisms. -/
@[simp]
lemma relativeDiscreteCentralCharacterBaseChange_map_smul (f : R ⟶ S) (h : f.hom.comp χ = ψ)
    {M N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory} (r : R)
    (φ : M ⟶ N) :
    (relativeDiscreteCentralCharacterBaseChange f h).map (r • φ) =
      f.hom r • (relativeDiscreteCentralCharacterBaseChange f h).map φ := by
  ext1
  exact moduleCatBaseChange_map_smul Λ f r φ.hom

/-- Base change along `𝟙 R` is isomorphic to the identity of the fiber of `χ`, by
`r ⊗ m ↦ r • m`. -/
noncomputable def relativeDiscreteCentralCharacterBaseChangeId (χ : Subalgebra.center k Λ →ₐ[k] R) :
    relativeDiscreteCentralCharacterBaseChange (𝟙 R) (AlgHom.id_comp χ) ≅
      𝟭 (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory :=
  ((relativeDiscreteCentralCharacterModules χ).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (moduleCatBaseChangeId Λ R))

/-- The unit comparison of the fibers is that of all modules. -/
@[simp]
lemma relativeDiscreteCentralCharacterBaseChangeId_hom_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((relativeDiscreteCentralCharacterBaseChangeId χ).hom.app M).hom =
      (moduleCatBaseChangeId Λ R).hom.app M.obj :=
  (rfl)

/-- The inverse unit comparison of the fibers is that of all modules. -/
@[simp]
lemma relativeDiscreteCentralCharacterBaseChangeId_inv_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((relativeDiscreteCentralCharacterBaseChangeId χ).inv.app M).hom =
      (moduleCatBaseChangeId Λ R).inv.app M.obj :=
  (rfl)

/-- Base change along a composite `f ≫ g = fg` between strict character fibers is isomorphic to
the composite of the base changes, by `t ⊗ m ↦ t ⊗ (1 ⊗ m)`. -/
noncomputable def relativeDiscreteCentralCharacterBaseChangeComp (f : R ⟶ S) (g : S ⟶ T)
    (fg : R ⟶ T) (hfg : f ≫ g = fg) (hf : f.hom.comp χ = ψ) (hg : g.hom.comp ψ = φ) :
    relativeDiscreteCentralCharacterBaseChange.{w, v, u} fg
        (show fg.hom.comp χ = φ by subst hfg hf hg; exact AlgHom.comp_assoc _ _ _) ≅
      relativeDiscreteCentralCharacterBaseChange f hf ⋙
        relativeDiscreteCentralCharacterBaseChange g hg :=
  ((relativeDiscreteCentralCharacterModules φ).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (moduleCatBaseChangeComp Λ f g fg hfg))

/-- The composition comparison of the fibers is that of all modules. -/
@[simp]
lemma relativeDiscreteCentralCharacterBaseChangeComp_hom_app_hom (f : R ⟶ S) (g : S ⟶ T)
    (fg : R ⟶ T) (hfg : f ≫ g = fg) (hf : f.hom.comp χ = ψ) (hg : g.hom.comp ψ = φ)
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((relativeDiscreteCentralCharacterBaseChangeComp f g fg hfg hf hg).hom.app M).hom =
      (moduleCatBaseChangeComp Λ f g fg hfg).hom.app M.obj :=
  (rfl)

/-- The inverse composition comparison of the fibers is that of all modules. -/
@[simp]
lemma relativeDiscreteCentralCharacterBaseChangeComp_inv_app_hom (f : R ⟶ S) (g : S ⟶ T)
    (fg : R ⟶ T) (hfg : f ≫ g = fg) (hf : f.hom.comp χ = ψ) (hg : g.hom.comp ψ = φ)
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((relativeDiscreteCentralCharacterBaseChangeComp f g fg hfg hf hg).inv.app M).hom =
      (moduleCatBaseChangeComp Λ f g fg hfg).inv.app M.obj :=
  (rfl)

end Functor

section Family

variable [TopologicalSpace Λ] {J : Type*} [Category* J] (F : J ⥤ CommAlgCat.{u} k)
  (χ : ∀ j, Subalgebra.center k Λ →ₐ[k] F.obj j)
  (hχ : ∀ {i j : J} (f : i ⟶ j), (F.map f).hom.comp (χ i) = χ j)

-- `relativeDiscreteCentralCharacterObjectProperty`, `relativeDiscreteCentralCharacterFamily` and
-- `relativeDiscreteCentralCharacterFamilyι` are exposed because the statements of the lemmas below
-- on their components, such as `relativeDiscreteCentralCharacterFamily_map_toFunctor`, are only
-- type-correct once the objects of the family unfold to the categories `C_(F j)(χ j)`, and the
-- components of the inclusion to the inclusion functors.

/-- The strict character fibers `j ↦ C_(F j)(χ j)`, as a property of objects of the pullback along
`F` of the pseudofunctor `R ↦ ModuleCat (R ⊗[k] Λ)`. -/
@[expose] def relativeDiscreteCentralCharacterObjectProperty :
    Pseudofunctor.ObjectProperty
      (F.toPseudofunctor.comp (moduleCatBaseChangePseudofunctor.{w, v, u} k Λ)) where
  prop j := relativeDiscreteCentralCharacterModules.{u} (χ j.as)

include hχ in
/-- Base change carries the strict character fibers of a compatible family of characters to each
other. -/
theorem isClosedUnderMapObj_relativeDiscreteCentralCharacterObjectProperty :
    (relativeDiscreteCentralCharacterObjectProperty F χ).IsClosedUnderMapObj where
  map_obj {i j M} hM f := by
    -- The functor of the pulled back pseudofunctor at `f` is base change along `F.map f.as`.
    have h := relativeDiscreteCentralCharacterModules_moduleCatBaseChange (F.map f.as) hM
    rwa [hχ] at h

/-- The strict character fibers of a family of characters, compatible with base change, as a
pseudofunctor `j ↦ C_(F j)(χ j)`. The functors are the base changes
`CommAlgCat.relativeDiscreteCentralCharacterBaseChange`, and the comparisons are those of all
modules. -/
@[expose] noncomputable def relativeDiscreteCentralCharacterFamily :
    LocallyDiscrete J ⥤ᵖ Cat.{u, max (u + 1) v} :=
  haveI := isClosedUnderMapObj_relativeDiscreteCentralCharacterObjectProperty F χ hχ
  (relativeDiscreteCentralCharacterObjectProperty F χ).fullsubcategory

/-- The inclusion of the strict character fibers into all modules, as a strong transformation of
pseudofunctors with identity naturality isomorphisms. -/
@[expose] noncomputable def relativeDiscreteCentralCharacterFamilyι :
    Pseudofunctor.StrongTrans (relativeDiscreteCentralCharacterFamily F χ hχ)
      (F.toPseudofunctor.comp (moduleCatBaseChangePseudofunctor.{w, v, u} k Λ)) :=
  haveI := isClosedUnderMapObj_relativeDiscreteCentralCharacterObjectProperty F χ hχ
  (relativeDiscreteCentralCharacterObjectProperty F χ).ι

variable {F χ hχ}

@[simp]
lemma relativeDiscreteCentralCharacterFamily_obj (j : LocallyDiscrete J) :
    (relativeDiscreteCentralCharacterFamily F χ hχ).obj j =
      Cat.of (relativeDiscreteCentralCharacterModules.{u} (χ j.as)).FullSubcategory :=
  rfl

@[simp]
lemma relativeDiscreteCentralCharacterFamily_map_toFunctor {i j : LocallyDiscrete J} (f : i ⟶ j) :
    ((relativeDiscreteCentralCharacterFamily F χ hχ).map f).toFunctor =
      relativeDiscreteCentralCharacterBaseChange (F.map f.as) (hχ f.as) :=
  rfl

/-- The unit comparison of the family sends `r ⊗ m` to `r • m`. -/
lemma relativeDiscreteCentralCharacterFamily_mapId_hom_toNatTrans_app_hom_tmul
    (j : LocallyDiscrete J)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ j.as)).FullSubcategory)
    (r : F.obj j.as) (m : M.obj) :
    (((relativeDiscreteCentralCharacterFamily F χ hχ).mapId j).hom.toNatTrans.app M).hom.hom
      (moduleCatBaseChangeTmul Λ (F.map (𝟙 j.as)) r m) = r • m := by
  have := isClosedUnderMapObj_relativeDiscreteCentralCharacterObjectProperty F χ hχ
  -- `relativeDiscreteCentralCharacterFamily F χ hχ` is by definition the pseudofunctor
  -- `fullsubcategory` of `relativeDiscreteCentralCharacterObjectProperty F χ`.
  have h : ((relativeDiscreteCentralCharacterFamily F χ hχ).mapId j).hom.toNatTrans.app M = _ :=
    (relativeDiscreteCentralCharacterObjectProperty F χ).mapId_hom_app M
  rw [h, Pseudofunctor.comp_mapId_eq_mapId']
  -- By definition, `F.toPseudofunctor.map f` is the arrow `F.map f.as`.
  exact moduleCatBaseChangePseudofunctor_mapId'_hom_toNatTrans_app_hom_tmul Λ
    (F.toPseudofunctor.map (𝟙 j)) (obj_ext_of_isDiscrete (F.toPseudofunctor.mapId j).hom) M.obj r m

/-- The inverse unit comparison of the family sends `m` to `1 ⊗ m`. -/
lemma relativeDiscreteCentralCharacterFamily_mapId_inv_toNatTrans_app_hom_apply
    (j : LocallyDiscrete J)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ j.as)).FullSubcategory) (m : M.obj) :
    (((relativeDiscreteCentralCharacterFamily F χ hχ).mapId j).inv.toNatTrans.app M).hom.hom m =
      moduleCatBaseChangeTmul Λ (F.map (𝟙 j.as)) 1 m := by
  have := isClosedUnderMapObj_relativeDiscreteCentralCharacterObjectProperty F χ hχ
  -- `relativeDiscreteCentralCharacterFamily F χ hχ` is by definition the pseudofunctor
  -- `fullsubcategory` of `relativeDiscreteCentralCharacterObjectProperty F χ`.
  have h : ((relativeDiscreteCentralCharacterFamily F χ hχ).mapId j).inv.toNatTrans.app M = _ :=
    (relativeDiscreteCentralCharacterObjectProperty F χ).mapId_inv_app M
  rw [h, Pseudofunctor.comp_mapId_eq_mapId']
  -- By definition, `F.toPseudofunctor.map f` is the arrow `F.map f.as`.
  exact moduleCatBaseChangePseudofunctor_mapId'_inv_toNatTrans_app_hom_apply Λ
    (F.toPseudofunctor.map (𝟙 j)) (obj_ext_of_isDiscrete (F.toPseudofunctor.mapId j).hom) M.obj m

/-- The composition comparison of the family is that of base change of all modules, for the
factorization `F.map f ≫ F.map g = F.map (f ≫ g)`. -/
@[simp]
lemma relativeDiscreteCentralCharacterFamily_mapComp_hom_toNatTrans_app {i j l : LocallyDiscrete J}
    (f : i ⟶ j) (g : j ⟶ l)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ i.as)).FullSubcategory) :
    ((relativeDiscreteCentralCharacterFamily F χ hχ).mapComp f g).hom.toNatTrans.app M =
      (relativeDiscreteCentralCharacterBaseChangeComp (F.map f.as) (F.map g.as) (F.map (f ≫ g).as)
        (F.map_comp f.as g.as).symm (hχ f.as) (hχ g.as)).hom.app M := by
  have := isClosedUnderMapObj_relativeDiscreteCentralCharacterObjectProperty F χ hχ
  -- `relativeDiscreteCentralCharacterFamily F χ hχ` is by definition the pseudofunctor
  -- `fullsubcategory` of `relativeDiscreteCentralCharacterObjectProperty F χ`.
  have h : ((relativeDiscreteCentralCharacterFamily F χ hχ).mapComp f g).hom.toNatTrans.app M = _ :=
    (relativeDiscreteCentralCharacterObjectProperty F χ).mapComp_hom_app f g M
  rw [h, Pseudofunctor.comp_mapComp_eq_mapComp']
  refine ObjectProperty.hom_ext _ ?_
  rw [relativeDiscreteCentralCharacterBaseChangeComp_hom_app_hom]
  -- By definition, `F.toPseudofunctor.map f` is the arrow `F.map f.as`.
  exact moduleCatBaseChangePseudofunctor_mapComp'_hom_toNatTrans_app Λ
    (F.toPseudofunctor.map f) (F.toPseudofunctor.map g) (F.toPseudofunctor.map (f ≫ g))
    (obj_ext_of_isDiscrete (F.toPseudofunctor.mapComp f g).hom).symm M.obj

/-- The inverse composition comparison of the family is that of base change of all modules, for the
factorization `F.map f ≫ F.map g = F.map (f ≫ g)`. -/
@[simp]
lemma relativeDiscreteCentralCharacterFamily_mapComp_inv_toNatTrans_app {i j l : LocallyDiscrete J}
    (f : i ⟶ j) (g : j ⟶ l)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ i.as)).FullSubcategory) :
    ((relativeDiscreteCentralCharacterFamily F χ hχ).mapComp f g).inv.toNatTrans.app M =
      (relativeDiscreteCentralCharacterBaseChangeComp (F.map f.as) (F.map g.as) (F.map (f ≫ g).as)
        (F.map_comp f.as g.as).symm (hχ f.as) (hχ g.as)).inv.app M :=
  -- The components of the isomorphism of functors `Cat.Hom.toNatIso e` and of its inverse are by
  -- definition those of `e.hom` and `e.inv`, so the statement for `hom` gives that for `inv`.
  congrArg Iso.inv <| show (Cat.Hom.toNatIso
      ((relativeDiscreteCentralCharacterFamily F χ hχ).mapComp f g)).app M =
    (relativeDiscreteCentralCharacterBaseChangeComp (F.map f.as) (F.map g.as) (F.map (f ≫ g).as)
      (F.map_comp f.as g.as).symm (hχ f.as) (hχ g.as)).app M from
    Iso.ext (relativeDiscreteCentralCharacterFamily_mapComp_hom_toNatTrans_app f g M)

@[simp]
lemma relativeDiscreteCentralCharacterFamilyι_app_toFunctor (j : LocallyDiscrete J) :
    ((relativeDiscreteCentralCharacterFamilyι F χ hχ).app j).toFunctor =
      (relativeDiscreteCentralCharacterModules.{u} (χ j.as)).ι :=
  rfl

/-- The naturality isomorphisms of the inclusion of the fibers are identities. -/
@[simp]
lemma relativeDiscreteCentralCharacterFamilyι_naturality_hom_toNatTrans_app
    {i j : LocallyDiscrete J} (f : i ⟶ j)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ i.as)).FullSubcategory) :
    ((relativeDiscreteCentralCharacterFamilyι F χ hχ).naturality f).hom.toNatTrans.app M = 𝟙 _ :=
  rfl

/-- The inverses of the naturality isomorphisms of the inclusion of the fibers are identities. -/
@[simp]
lemma relativeDiscreteCentralCharacterFamilyι_naturality_inv_toNatTrans_app
    {i j : LocallyDiscrete J} (f : i ⟶ j)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ i.as)).FullSubcategory) :
    ((relativeDiscreteCentralCharacterFamilyι F χ hχ).naturality f).inv.toNatTrans.app M = 𝟙 _ :=
  rfl

end Family

end CommAlgCat
