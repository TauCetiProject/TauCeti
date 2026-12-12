/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Algebra homomorphisms of holomorphic sections by precomposition

Precomposition by a complex analytic map `f : X → Y` induces unital `ℂ`-algebra homomorphisms on
the rings of sections of `TauCeti.holomorphicStructureSheaf` (`precompAlgHom`) and on its global
sections (`precompTopAlgHom`), upgrading the ring homomorphisms `precomp` and `precompTop`. These
pullbacks are contravariantly functorial, commute with restriction along inclusions of open sets
(`restrictAlgHom`) and with germ pullback (`stalkPrecomp`), and intertwine sheaf restriction to an
open subset `U` with global pullback along `U → X` through the section identification
`openTopSectionsAlgEquiv`.

When `e : X ≃ₘ^ω⟮I, J⟯ Y` is a biholomorphism, global precomposition is a `ℂ`-algebra isomorphism
(`Diffeomorph.holomorphicTopSectionsAlgEquiv`). Sending a self-biholomorphism `e` of `X` to
`(e⁻¹)^*` reverses composition twice and therefore defines a group homomorphism
`holomorphicAutToAlgAut` from `X ≃ₘ^ω⟮I, I⟯ X` to the group of `ℂ`-algebra automorphisms of global
holomorphic functions on `X`.

Whenever global holomorphic sections on the target separate points, two analytic maps inducing the
same global pullback coincide (`eq_of_precompTopAlgHom_eq_of_forall_ne_exists_apply_ne`).
The Stein specializations are developed in
`TauCeti.Geometry.Manifold.Complex.Stein.FunctionAlgebra`.

Two examples illustrate the role of the target hypotheses and the difference between injectivity
and surjectivity of pullback:

* When `Y` is a nonempty compact connected boundaryless complex manifold — in particular the
  Riemann sphere `OnePoint ℂ` — there is a unique `ℂ`-algebra homomorphism from `𝒪_Y(⊤)` to any
  `ℂ`-algebra (`uniqueAlgHomOfCompactSpace`, `uniqueAlgHomOnePoint`), so global pullback from a
  nontrivial such target to any nonempty source fails to be injective
  (`not_injective_precompTopAlgHom_of_compactSpace`, `not_injective_precompTopAlgHom_onePoint`).
* Restriction of holomorphic functions along `{p}ᶜ ≤ ⊤` in `ℂ` — equivalently global pullback along
  the inclusion `{p}ᶜ → ℂ` — is injective by the analytic identity theorem
  (`restrictAlgHom_compl_singleton_injective`, `precompTopAlgHom_compl_singleton_injective`) and
  not surjective because `(z - p)⁻¹` has no entire extension
  (`not_surjective_restrictAlgHom_compl_singleton`,
  `not_surjective_precompTopAlgHom_compl_singleton`).

## Main definitions

* `TauCeti.holomorphicStructureSheaf.precompAlgHom`: precomposition of holomorphic sections along
  an analytic map as a `ℂ`-algebra homomorphism.
* `TauCeti.holomorphicStructureSheaf.precompTopAlgHom`: precomposition of global holomorphic
  sections along an analytic map as a `ℂ`-algebra homomorphism.
* `TauCeti.holomorphicStructureSheaf.openTopSectionsAlgEquiv`: `ℂ`-algebra equivalence between
  sections of `𝒪_X` over an open subset `U` and global sections of `𝒪_U`.
* `Diffeomorph.holomorphicTopSectionsAlgEquiv`: `ℂ`-algebra equivalence on global holomorphic
  sections induced by a `C^ω` diffeomorphism.
* `TauCeti.holomorphicStructureSheaf.holomorphicAutToAlgAut`: group homomorphism `e ↦ (e⁻¹)^*` from
  `X ≃ₘ^ω⟮I, I⟯ X` to the `ℂ`-algebra automorphism group of `𝒪_X(⊤)`.

## Main results

* `TauCeti.holomorphicStructureSheaf.precompTopAlgHom_injective_of_forall_ne_exists_apply_ne`:
  global pullback is injective when global sections on the target separate points.
* `TauCeti.holomorphicStructureSheaf.uniqueAlgHomOnePoint` and
  `TauCeti.holomorphicStructureSheaf.not_injective_precompTopAlgHom_onePoint`: uniqueness of
  `ℂ`-algebra homomorphisms out of `𝒪_{ℙ¹}(⊤)` and failure of injectivity of pullback into
  `OnePoint ℂ`.
* `TauCeti.holomorphicStructureSheaf.precompTopAlgHom_compl_singleton_injective` and
  `TauCeti.holomorphicStructureSheaf.not_surjective_precompTopAlgHom_compl_singleton`: global
  pullback along `{p}ᶜ → ℂ` is injective and not surjective.

## References

* O. Benoist, *Stein spaces and Stein algebras*, arXiv:2410.05521, Proposition 3.4.
* H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter V, §7.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§1, 6.
-/

public noncomputable section

open CategoryTheory Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

section PrecompAlgHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- Precomposition by a complex analytic map, bundled as a `ℂ`-algebra homomorphism on sections of
the holomorphic structure sheaf. -/
def precompAlgHom (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (holomorphicStructureSheaf J Y).obj.obj U →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op (α := Opens X)
        ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))) where
  toRingHom := precomp I X f hf U
  commutes' c := ext fun x ↦
    (precomp_apply I X f hf U (algebraMap ℂ _ c) x).trans
      ((algebraMap_apply U c _).trans (algebraMap_apply _ c x).symm)

/-- Pointwise, `precompAlgHom` evaluates a holomorphic section along `f`. -/
@[simp]
theorem precompAlgHom_apply (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ)
    (g : (holomorphicStructureSheaf J Y).obj.obj U)
    (x : ↥((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))) :
    toFun I X (no_index (op (α := Opens X)
      ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U))))
      (no_index (precompAlgHom I X f hf U g)) x = toFun J Y U g ⟨f x.val, x.property⟩ :=
  precomp_apply I X f hf U g x

/-- Forgetting the `ℂ`-algebra structure on `precompAlgHom` recovers `precomp`. -/
@[simp]
theorem coe_precompAlgHom_toRingHom (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    RingHomClass.toRingHom
      (F := no_index ((holomorphicStructureSheaf J Y).obj.obj U →ₐ[ℂ]
        (holomorphicStructureSheaf I X).obj.obj (op (α := Opens X)
          ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U)))))
      (α := no_index ((holomorphicStructureSheaf J Y).obj.obj U))
      (β := no_index ((holomorphicStructureSheaf I X).obj.obj (op (α := Opens X)
        ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (unop U)))))
      (precompAlgHom I X f hf U) = precomp I X f hf U :=
  (rfl)

/-- Precomposition by a complex analytic map, bundled as a `ℂ`-algebra homomorphism on global
holomorphic sections. -/
def precompTopAlgHom (f : X → Y) (hf : ContMDiff I J ω f) :
    (holomorphicStructureSheaf J Y).obj.obj (op ⊤) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op ⊤) where
  toRingHom := precompTop I X f hf
  commutes' c := ext fun x ↦
    (precompTop_apply I X f hf (algebraMap ℂ _ c) x).trans
      ((algebraMap_apply (op ⊤) c _).trans (algebraMap_apply (op ⊤) c x).symm)

/-- Pointwise, `precompTopAlgHom` sends a global holomorphic section `g` to `g ∘ f`. -/
@[simp]
theorem precompTopAlgHom_apply (f : X → Y) (hf : ContMDiff I J ω f)
    (g : (holomorphicStructureSheaf J Y).obj.obj (op ⊤)) (x : ↥(⊤ : Opens X)) :
    toFun I X (op ⊤) (no_index (precompTopAlgHom I X f hf g)) x =
      toFun J Y (op ⊤) g ⟨f x.val, trivial⟩ :=
  precompTop_apply I X f hf g x

/-- Forgetting the `ℂ`-algebra structure on `precompTopAlgHom` recovers `precompTop`. -/
@[simp]
theorem coe_precompTopAlgHom_toRingHom (f : X → Y) (hf : ContMDiff I J ω f) :
    RingHomClass.toRingHom
      (F := no_index ((holomorphicStructureSheaf J Y).obj.obj (op ⊤) →ₐ[ℂ]
        (holomorphicStructureSheaf I X).obj.obj (op ⊤)))
      (α := no_index ((holomorphicStructureSheaf J Y).obj.obj (op ⊤)))
      (β := no_index ((holomorphicStructureSheaf I X).obj.obj (op ⊤)))
      (precompTopAlgHom I X f hf) = precompTop I X f hf :=
  (rfl)

/-- On `op ⊤`, `precompAlgHom` agrees with `precompTopAlgHom`. -/
@[simp]
theorem precompAlgHom_top (f : X → Y) (hf : ContMDiff I J ω f) :
    precompAlgHom I X f hf (op ⊤) = precompTopAlgHom I X f hf := by
  ext g x
  exact (precompAlgHom_apply I X f hf (op ⊤) g x).trans
    (precompTopAlgHom_apply I X f hf g x).symm

/-- Pulling holomorphic sections back along the identity is the identity `ℂ`-algebra
homomorphism. -/
@[simp]
theorem precompAlgHom_id (U : (Opens X)ᵒᵖ) :
    precompAlgHom I X id contMDiff_id U = AlgHom.id ℂ _ := by
  ext g x
  exact precompAlgHom_apply I X id contMDiff_id U g x

/-- Pulling global holomorphic sections back along the identity is the identity `ℂ`-algebra
homomorphism. -/
@[simp]
theorem precompTopAlgHom_id :
    precompTopAlgHom I X id contMDiff_id = AlgHom.id ℂ _ := by
  ext g x
  exact precompTopAlgHom_apply I X id contMDiff_id g x

/-- `precompAlgHom` commutes with `restrictAlgHom` along an inclusion `V ≤ U` of open subsets. -/
theorem restrictAlgHom_comp_precompAlgHom (f : X → Y) (hf : ContMDiff I J ω f)
    {U V : Opens Y} (h : V ≤ U) :
    (restrictAlgHom I ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).monotone h)).comp
        (precompAlgHom I X f hf (op U)) =
      (precompAlgHom I X f hf (op V)).comp (restrictAlgHom J h) := by
  ext s x
  -- Simp cannot match restriction evaluation through the unexposed section representation.
  rw [AlgHom.comp_apply, AlgHom.comp_apply, restrictAlgHom_apply, precompAlgHom_apply,
    precompAlgHom_apply, restrictAlgHom_apply]

/-- Restricting a global pullback `precompTopAlgHom I X f hf` to `f⁻¹(V)` agrees with restricting
to `V` and applying `precompAlgHom`. -/
theorem restrictAlgHom_comp_precompTopAlgHom (f : X → Y) (hf : ContMDiff I J ω f) (V : Opens Y) :
    (restrictAlgHom I
        (le_top : (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj V ≤ ⊤)).comp
        (precompTopAlgHom I X f hf) =
      (precompAlgHom I X f hf (op V)).comp (restrictAlgHom J (le_top : V ≤ ⊤)) := by
  rw [← precompAlgHom_top]
  exact restrictAlgHom_comp_precompAlgHom I X f hf (le_top : V ≤ ⊤)

/-- Taking the germ of a section pulled back by `precompAlgHom` agrees with `stalkPrecomp` on the
germ. -/
theorem germ_precompAlgHom (f : X → Y) (hf : ContMDiff I J ω f) (x : X) (U : Opens Y)
    (hx : f x ∈ U) (g : (holomorphicStructureSheaf J Y).obj.obj (op U)) :
    ConcreteCategory.hom ((holomorphicStructureSheaf I X).presheaf.germ
        ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U) x hx)
        (precompAlgHom I X f hf (op U) g) =
      stalkPrecomp I X f hf x
        (ConcreteCategory.hom ((holomorphicStructureSheaf J Y).presheaf.germ U (f x) hx) g) :=
  (stalkPrecomp_germ I X f hf x U hx g).symm

/-- Taking the germ of a global section pulled back by `precompTopAlgHom` agrees with
`stalkPrecomp` on the germ. -/
theorem germ_precompTopAlgHom (f : X → Y) (hf : ContMDiff I J ω f) (x : X)
    (g : (holomorphicStructureSheaf J Y).obj.obj (op ⊤)) :
    ConcreteCategory.hom ((holomorphicStructureSheaf I X).presheaf.germ ⊤ x trivial)
        (precompTopAlgHom I X f hf g) =
      stalkPrecomp I X f hf x
        (ConcreteCategory.hom ((holomorphicStructureSheaf J Y).presheaf.germ ⊤ (f x) trivial) g) :=
  (stalkPrecomp_germ_top I X f hf x g).symm

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z]

/-- Pulling holomorphic sections back along `g ∘ f` is pulling back along `g` and then along `f`. -/
@[simp]
theorem precompAlgHom_comp (g : Y → Z) (hg : ContMDiff J K ω g)
    (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Z)ᵒᵖ) :
    AlgHom.comp (R := ℂ) (A := no_index _) (B := no_index _) (C := no_index _)
      (precompAlgHom I X f hf
        (op (α := Opens Y) ((Opens.map (TopCat.ofHom ⟨g, hg.continuous⟩)).obj (unop U))))
      (precompAlgHom J Y g hg U) = precompAlgHom I X (g ∘ f) (hg.comp hf) U := by
  ext s x
  -- Simp cannot match the composite preimage with the iterated one through unexposed sections.
  exact ((precompAlgHom_apply I X f hf _ (precompAlgHom J Y g hg U s) x).trans
    (precompAlgHom_apply J Y g hg U s ⟨f x.val, x.property⟩)).trans
      (precompAlgHom_apply I X (g ∘ f) (hg.comp hf) U s x).symm

/-- Pulling global holomorphic sections back along `g ∘ f` is pulling back along `g` and then
along `f`. -/
@[simp]
theorem precompTopAlgHom_comp (g : Y → Z) (hg : ContMDiff J K ω g)
    (f : X → Y) (hf : ContMDiff I J ω f) :
    AlgHom.comp (R := ℂ) (A := no_index _) (B := no_index _) (C := no_index _)
      (precompTopAlgHom I X f hf) (precompTopAlgHom J Y g hg) =
        precompTopAlgHom I X (g ∘ f) (hg.comp hf) := by
  ext s x
  -- Simp cannot infer the models through the unexposed global-section representation.
  rw [AlgHom.comp_apply, precompTopAlgHom_apply, precompTopAlgHom_apply, precompTopAlgHom_apply]
  rfl

end PrecompAlgHom

section OpenTopSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- A global holomorphic section on an open submanifold `U` gives a section of the ambient
structure sheaf over `U`, as a `ℂ`-algebra homomorphism. -/
def ofOpenTopSectionsAlgHom (U : Opens X) :
    (holomorphicStructureSheaf I U).obj.obj (op ⊤) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op U) where
  toFun t := ofContMDiff (fun x : U ↦ t ⟨x, trivial⟩)
    ((contMDiff t).comp
      ((TauCeti.ContMDiff.subtypeVal_comp_iff (⊤ : Opens U) _).1 contMDiff_id))
  map_one' := by ext x; simp
  map_mul' := by intros; ext x; simp
  map_zero' := by ext x; simp
  map_add' := by intros; ext x; simp
  commutes' := by intros; ext x; simp

/-- `ofOpenTopSectionsAlgHom` evaluates a global section on `U` at `⟨x, trivial⟩`. -/
@[simp]
theorem ofOpenTopSectionsAlgHom_apply (U : Opens X)
    (t : (holomorphicStructureSheaf I U).obj.obj (op ⊤)) (x : U) :
    toFun I X (op U) (no_index (ofOpenTopSectionsAlgHom I U t)) x =
      toFun I U (op ⊤) t ⟨x, trivial⟩ :=
  ofContMDiff_apply (I := I) _ _ x

/-- Sections of `holomorphicStructureSheaf I X` over an open subset `U` are canonically isomorphic
as a `ℂ`-algebra to global sections of `holomorphicStructureSheaf I U`. -/
def openTopSectionsAlgEquiv (U : Opens X) :
    (holomorphicStructureSheaf I X).obj.obj (op U) ≃ₐ[ℂ]
      (holomorphicStructureSheaf I U).obj.obj (op ⊤) :=
  let htop : (⊤ : Opens U) ≤
      (Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).obj U :=
    SetLike.coe_subset_coe.1 fun y _ ↦ y.property
  AlgEquiv.ofAlgHom
    ((restrictAlgHom I htop).comp
      (precompAlgHom I U Subtype.val contMDiff_subtypeVal (op U)))
    (ofOpenTopSectionsAlgHom I U)
    (by
      ext t x
      -- Simp cannot match the restriction through the unexposed section representation.
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, restrictAlgHom_apply,
        precompAlgHom_apply, ofOpenTopSectionsAlgHom_apply])
    (by
      ext s x
      -- Simp cannot match the restriction through the unexposed section representation.
      rw [AlgHom.comp_apply, AlgHom.id_apply, ofOpenTopSectionsAlgHom_apply,
        AlgHom.comp_apply, restrictAlgHom_apply, precompAlgHom_apply])

/-- `openTopSectionsAlgEquiv` evaluates a section on `U` at the underlying point of
`⊤ : Opens U`. -/
@[simp]
theorem openTopSectionsAlgEquiv_apply (U : Opens X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) (x : ↥(⊤ : Opens U)) :
    toFun I U (op ⊤) (no_index (openTopSectionsAlgEquiv I U s)) x = toFun I X (op U) s x.val := by
  rw [openTopSectionsAlgEquiv, AlgEquiv.ofAlgHom_apply, AlgHom.comp_apply]
  exact (restrictAlgHom_apply _ _ x).trans
    (precompAlgHom_apply I U Subtype.val contMDiff_subtypeVal (op U) s _)

/-- `(openTopSectionsAlgEquiv I U).symm` evaluates a global section on `U` at `⟨x, trivial⟩`. -/
@[simp]
theorem openTopSectionsAlgEquiv_symm_apply (U : Opens X)
    (t : (holomorphicStructureSheaf I U).obj.obj (op ⊤)) (x : U) :
    toFun I X (op U) (no_index ((openTopSectionsAlgEquiv I U).symm t)) x =
      toFun I U (op ⊤) t ⟨x, trivial⟩ := by
  rw [openTopSectionsAlgEquiv, AlgEquiv.ofAlgHom_symm_apply]
  exact ofOpenTopSectionsAlgHom_apply I U t x

/-- `openTopSectionsAlgEquiv` intertwines `restrictAlgHom` along `V ≤ U` with `precompTopAlgHom`
along `Opens.inclusion`. -/
theorem openTopSectionsAlgEquiv_comp_restrictAlgHom {U V : Opens X} (h : V ≤ U) :
    (openTopSectionsAlgEquiv I V).toAlgHom.comp (restrictAlgHom I h) =
      (precompTopAlgHom I V (Opens.inclusion h) (contMDiff_inclusion h)).comp
        (openTopSectionsAlgEquiv I U).toAlgHom := by
  ext s x
  -- Explicit rewrites bridge the unexposed section representations that simp cannot match.
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
    openTopSectionsAlgEquiv_apply, restrictAlgHom_apply, precompTopAlgHom_apply,
    openTopSectionsAlgEquiv_apply]

/-- Restricting global sections of `𝒪_X` to an open subset `U` and identifying `𝒪_X(U)` with
`𝒪_U(⊤)` agrees with global pullback along `Subtype.val : U → X`. -/
theorem openTopSectionsAlgEquiv_comp_restrictAlgHom_top (U : Opens X) :
    (openTopSectionsAlgEquiv I U).toAlgHom.comp (restrictAlgHom I (le_top : U ≤ ⊤)) =
      precompTopAlgHom I U Subtype.val contMDiff_subtypeVal := by
  ext s x
  -- Explicit rewrites bridge the unexposed section representations that simp cannot match.
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, openTopSectionsAlgEquiv_apply,
    restrictAlgHom_apply, precompTopAlgHom_apply]

end OpenTopSections

end TauCeti.holomorphicStructureSheaf

namespace Diffeomorph

open TauCeti TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- A `C^ω` diffeomorphism `e : X ≃ₘ^ω⟮I, J⟯ Y` induces a `ℂ`-algebra isomorphism of global
holomorphic sections by precomposition, with inverse given by precomposition with `e.symm`. -/
def holomorphicTopSectionsAlgEquiv (e : X ≃ₘ^ω⟮I, J⟯ Y) :
    (holomorphicStructureSheaf J Y).obj.obj (op ⊤) ≃ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op ⊤) :=
  AlgEquiv.ofAlgHom
    (precompTopAlgHom I X e e.contMDiff)
    (precompTopAlgHom J Y e.symm e.symm.contMDiff)
    (by
      ext s x
      -- Simp cannot infer the models through the unexposed global-section representation.
      rw [AlgHom.comp_apply, AlgHom.id_apply, precompTopAlgHom_apply, precompTopAlgHom_apply]
      simp)
    (by
      ext s x
      -- Simp cannot infer the models through the unexposed global-section representation.
      rw [AlgHom.comp_apply, AlgHom.id_apply, precompTopAlgHom_apply, precompTopAlgHom_apply]
      simp)

/-- Pointwise, `e.holomorphicTopSectionsAlgEquiv` evaluates a global holomorphic section along
`e`. -/
@[simp]
theorem holomorphicTopSectionsAlgEquiv_apply (e : X ≃ₘ^ω⟮I, J⟯ Y)
    (g : (holomorphicStructureSheaf J Y).obj.obj (op ⊤)) (x : ↥(⊤ : Opens X)) :
    toFun I X (op ⊤) (no_index (e.holomorphicTopSectionsAlgEquiv g)) x =
      toFun J Y (op ⊤) g ⟨e x.val, trivial⟩ :=
  precompTopAlgHom_apply I X e e.contMDiff g x

/-- Forgetting the inverse of `e.holomorphicTopSectionsAlgEquiv` recovers `precompTopAlgHom`. -/
@[simp]
theorem holomorphicTopSectionsAlgEquiv_toAlgHom (e : X ≃ₘ^ω⟮I, J⟯ Y) :
    AlgEquiv.toAlgHom (R := ℂ) (A₁ := no_index _) (A₂ := no_index _)
      e.holomorphicTopSectionsAlgEquiv = precompTopAlgHom I X e e.contMDiff :=
  (rfl)

/-- The inverse of `e.holomorphicTopSectionsAlgEquiv` is `e.symm.holomorphicTopSectionsAlgEquiv`. -/
@[simp]
theorem holomorphicTopSectionsAlgEquiv_symm (e : X ≃ₘ^ω⟮I, J⟯ Y) :
    e.holomorphicTopSectionsAlgEquiv.symm = e.symm.holomorphicTopSectionsAlgEquiv :=
  (rfl)

/-- The identity `C^ω` diffeomorphism induces the identity `ℂ`-algebra equivalence on global
holomorphic sections. -/
@[simp]
theorem holomorphicTopSectionsAlgEquiv_refl :
    (Diffeomorph.refl I X ω).holomorphicTopSectionsAlgEquiv = AlgEquiv.refl := by
  ext g x
  exact holomorphicTopSectionsAlgEquiv_apply (Diffeomorph.refl I X ω) g x

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z]

/-- Composition of `C^ω` diffeomorphisms induces the reverse composition of `ℂ`-algebra
equivalences on global holomorphic sections. -/
@[simp]
theorem holomorphicTopSectionsAlgEquiv_trans (e₁ : X ≃ₘ^ω⟮I, J⟯ Y) (e₂ : Y ≃ₘ^ω⟮J, K⟯ Z) :
    (e₁.trans e₂).holomorphicTopSectionsAlgEquiv =
      e₂.holomorphicTopSectionsAlgEquiv.trans e₁.holomorphicTopSectionsAlgEquiv := by
  ext s x
  -- Simp cannot infer the models through the unexposed global-section representation.
  rw [AlgEquiv.trans_apply, holomorphicTopSectionsAlgEquiv_apply,
    holomorphicTopSectionsAlgEquiv_apply, holomorphicTopSectionsAlgEquiv_apply]
  rfl

end Diffeomorph

namespace TauCeti.holomorphicStructureSheaf

section Automorphisms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- Group homomorphism from the group of `C^ω` self-diffeomorphisms of `X` to the group of
`ℂ`-algebra automorphisms of `𝒪_X(⊤)`, sending `e` to `(e⁻¹)^*`. -/
def holomorphicAutToAlgAut :
    (X ≃ₘ^ω⟮I, I⟯ X) →*
      ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ≃ₐ[ℂ]
        (holomorphicStructureSheaf I X).obj.obj (op ⊤)) where
  toFun e := e.symm.holomorphicTopSectionsAlgEquiv
  map_one' := by
    rw [Diffeomorph.one_def, Diffeomorph.symm_refl, Diffeomorph.holomorphicTopSectionsAlgEquiv_refl]
    -- The identity algebra automorphism is definitionally `AlgEquiv.refl`.
    rfl
  map_mul' e₁ e₂ := by
    rw [Diffeomorph.mul_def, Diffeomorph.symm_trans',
      Diffeomorph.holomorphicTopSectionsAlgEquiv_trans]
    -- Multiplication of algebra automorphisms is definitionally reverse `AlgEquiv.trans`.
    rfl

/-- `holomorphicAutToAlgAut` sends a self-diffeomorphism `e` to
`e.symm.holomorphicTopSectionsAlgEquiv`. -/
@[simp]
theorem holomorphicAutToAlgAut_apply (e : X ≃ₘ^ω⟮I, I⟯ X) :
    holomorphicAutToAlgAut I X e = e.symm.holomorphicTopSectionsAlgEquiv :=
  (rfl)

end Automorphisms

section Faithfulness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℂ E' H')
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

variable {I X J} in
/-- If global holomorphic sections on `Y` separate points, two analytic maps `X → Y` inducing the
same `precompTopAlgHom` are equal. -/
theorem eq_of_precompTopAlgHom_eq_of_forall_ne_exists_apply_ne
    (hsep : ∀ ⦃y₁ y₂ : Y⦄, y₁ ≠ y₂ →
      ∃ s : (holomorphicStructureSheaf J Y).obj.obj (op ⊤),
        s ⟨y₁, trivial⟩ ≠ s ⟨y₂, trivial⟩)
    {f g : X → Y} {hf : ContMDiff I J ω f} {hg : ContMDiff I J ω g}
    (h : precompTopAlgHom I X f hf = precompTopAlgHom I X g hg) : f = g := by
  funext x
  by_contra hne
  obtain ⟨s, hs⟩ := hsep hne
  apply hs
  have hx := congrArg (fun φ : (holomorphicStructureSheaf J Y).obj.obj (op ⊤) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op ⊤) ↦ φ s ⟨x, trivial⟩) h
  rwa [precompTopAlgHom_apply, precompTopAlgHom_apply] at hx

variable {J} in
/-- If global holomorphic sections on `Y` separate points, global pullback `precompTopAlgHom` is
injective on `C^ω` maps `X → Y`. -/
theorem precompTopAlgHom_injective_of_forall_ne_exists_apply_ne
    (hsep : ∀ ⦃y₁ y₂ : Y⦄, y₁ ≠ y₂ →
      ∃ s : (holomorphicStructureSheaf J Y).obj.obj (op ⊤),
        s ⟨y₁, trivial⟩ ≠ s ⟨y₂, trivial⟩) :
    Function.Injective
      (fun f : {f : X → Y // ContMDiff I J ω f} ↦ precompTopAlgHom I X f.val f.property) :=
  fun _ _ h ↦ Subtype.ext (eq_of_precompTopAlgHom_eq_of_forall_ne_exists_apply_ne hsep h)

/-- If global holomorphic sections on `X` separate points, the group homomorphism
`holomorphicAutToAlgAut I X` is injective. -/
theorem holomorphicAutToAlgAut_injective_of_forall_ne_exists_apply_ne
    (hsep : ∀ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ →
      ∃ s : (holomorphicStructureSheaf I X).obj.obj (op ⊤),
        s ⟨x₁, trivial⟩ ≠ s ⟨x₂, trivial⟩) :
    Function.Injective (holomorphicAutToAlgAut I X) := by
  intro e₁ e₂ h
  rw [holomorphicAutToAlgAut_apply, holomorphicAutToAlgAut_apply] at h
  have halg : precompTopAlgHom I X e₁.symm e₁.symm.contMDiff =
      precompTopAlgHom I X e₂.symm e₂.symm.contMDiff := by
    rw [← Diffeomorph.holomorphicTopSectionsAlgEquiv_toAlgHom,
      ← Diffeomorph.holomorphicTopSectionsAlgEquiv_toAlgHom, h]
  have hsymm : (e₁.symm : X → X) = e₂.symm :=
    eq_of_precompTopAlgHom_eq_of_forall_ne_exists_apply_ne hsep halg
  refine Diffeomorph.ext fun x ↦ ?_
  rw [← e₂.apply_symm_apply (e₁ x), ← congrFun hsymm (e₁ x), e₁.symm_apply_apply]

end Faithfulness

section CompactTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℂ E' H')
  (Y : Type) [TopologicalSpace Y] [ChartedSpace H' Y]

variable {J Y} in
/-- Global pullback of holomorphic functions from a nontrivial compact connected boundaryless
complex manifold `Y` to a nonempty charted space `X` is not injective: distinct constant maps
induce the same `ℂ`-algebra homomorphism. -/
theorem not_injective_precompTopAlgHom_of_compactSpace [Nonempty X] [J.Boundaryless]
    [IsManifold J 1 Y] [CompactSpace Y] [PreconnectedSpace Y] [Nontrivial Y] :
    ¬ Function.Injective
      (fun f : {f : X → Y // ContMDiff I J ω f} ↦ precompTopAlgHom I X f.val f.property) := by
  intro hinj
  obtain ⟨y₁, y₂, hne⟩ := exists_pair_ne Y
  let x₀ : X := Classical.arbitrary X
  let u := uniqueAlgHomOfCompactSpace J Y ((holomorphicStructureSheaf I X).obj.obj (op ⊤))
  have hφ : precompTopAlgHom I X (fun _ ↦ y₁) contMDiff_const =
      precompTopAlgHom I X (fun _ ↦ y₂) contMDiff_const :=
    (u.uniq _).trans (u.uniq _).symm
  have heq := congrArg (fun f : {f : X → Y // ContMDiff I J ω f} ↦ f.val x₀)
    (hinj (a₁ := ⟨fun _ ↦ y₁, contMDiff_const⟩) (a₂ := ⟨fun _ ↦ y₂, contMDiff_const⟩) hφ)
  exact hne heq

/-- There is a unique unital `ℂ`-algebra homomorphism from the global holomorphic functions on the
Riemann sphere `OnePoint ℂ` to any `ℂ`-algebra `A`. -/
@[instance_reducible]
def uniqueAlgHomOnePoint (A : Type*) [Semiring A] [Algebra ℂ A] :
    Unique ((holomorphicStructureSheaf 𝓘(ℂ) (OnePoint ℂ)).obj.obj (op ⊤) →ₐ[ℂ] A) :=
  let : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) (by simp)
  uniqueAlgHomOfCompactSpace 𝓘(ℂ) (OnePoint ℂ) A

/-- The unique `ℂ`-algebra homomorphism out of `𝒪_{ℙ¹}(⊤)` sends `s` to `algebraMap ℂ A` of its
value at any point `y : OnePoint ℂ`. -/
theorem uniqueAlgHomOnePoint_default_apply (A : Type*) [Semiring A] [Algebra ℂ A]
    (s : (holomorphicStructureSheaf 𝓘(ℂ) (OnePoint ℂ)).obj.obj (op ⊤)) (y : OnePoint ℂ) :
    (uniqueAlgHomOnePoint A).default s = algebraMap ℂ A (s ⟨y, trivial⟩) :=
  let : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) (by simp)
  algHom_apply_of_compactSpace 𝓘(ℂ) (OnePoint ℂ) _ s y

/-- Global pullback of holomorphic functions into the Riemann sphere `OnePoint ℂ` from any nonempty
charted space `X` is not injective. -/
theorem not_injective_precompTopAlgHom_onePoint [Nonempty X] :
    ¬ Function.Injective
      (fun f : {f : X → OnePoint ℂ // ContMDiff I 𝓘(ℂ) ω f} ↦
        precompTopAlgHom I X f.val f.property) := by
  have : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := IsManifold.of_le (n := ω) (by simp)
  have : Nontrivial (OnePoint ℂ) :=
    ⟨((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      fun h ↦ zero_ne_one (OnePoint.coe_injective h)⟩
  exact not_injective_precompTopAlgHom_of_compactSpace I X

end CompactTarget

section PuncturedLine

/-- On a `C^ω` manifold modelled without boundary, restricting holomorphic sections from a
preconnected open set `U` to a nonempty open subset `V ≤ U` is injective by the analytic identity
theorem. -/
theorem restrictAlgHom_injective_of_isPreconnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ω X]
    {U V : Opens X} (h : V ≤ U) (hU : IsPreconnected (U : Set X)) (hV : (V : Set X).Nonempty) :
    Function.Injective (restrictAlgHom I h) := by
  obtain ⟨x₀, hx₀⟩ := hV
  intro s₁ s₂ hs
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hev : toFun I X (op U) s₁ =ᶠ[𝓝 (⟨x₀, h hx₀⟩ : U)] toFun I X (op U) s₂ := by
    filter_upwards [(V.isOpen.preimage continuous_subtypeVal).mem_nhds hx₀] with y hy
    have hyV := congrArg (fun t : (holomorphicStructureSheaf I X).obj.obj (op V) ↦
      t ⟨y.val, hy⟩) hs
    rw [restrictAlgHom_apply, restrictAlgHom_apply] at hyV
    exact hyV
  exact ext fun x ↦ congrFun ((contMDiff s₁).eq_of_eventuallyEq (contMDiff s₂) hev) x

/-- Restricting entire functions on `ℂ` to the punctured plane `{p}ᶜ` is injective. -/
theorem restrictAlgHom_compl_singleton_injective (p : ℂ) :
    Function.Injective
      (restrictAlgHom 𝓘(ℂ) (le_top : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) ≤ ⊤)) :=
  restrictAlgHom_injective_of_isPreconnected 𝓘(ℂ) le_top isPreconnected_univ
    ⟨p + 1, by simp⟩

/-- Global pullback of holomorphic functions along the inclusion `{p}ᶜ → ℂ` is injective. -/
theorem precompTopAlgHom_compl_singleton_injective (p : ℂ) :
    Function.Injective
      (precompTopAlgHom 𝓘(ℂ) (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)
        Subtype.val contMDiff_subtypeVal) := by
  rw [← openTopSectionsAlgEquiv_comp_restrictAlgHom_top, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
  exact (openTopSectionsAlgEquiv 𝓘(ℂ) _).injective.comp
    (restrictAlgHom_compl_singleton_injective p)

/-- Restricting entire functions on `ℂ` to the punctured plane `{p}ᶜ` is not surjective: `(z - p)⁻¹`
is holomorphic on `{p}ᶜ` and is not the restriction of any entire function. -/
theorem not_surjective_restrictAlgHom_compl_singleton (p : ℂ) :
    ¬ Function.Surjective
      (restrictAlgHom 𝓘(ℂ) (le_top : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) ≤ ⊤)) := by
  let U : Opens ℂ := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  let s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤) :=
    ofContMDiff (fun z : (⊤ : Opens ℂ) ↦ z.val - p)
      ((contDiffOn_id.sub contDiffOn_const).contMDiff_comp_subtypeVal)
  let t : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) :=
    ofContMDiff (fun z : U ↦ (z.val - p)⁻¹)
      (((contDiffOn_id.sub contDiffOn_const).inv
        fun z hz ↦ sub_ne_zero.2 hz).contMDiff_comp_subtypeVal)
  intro hsurj
  obtain ⟨g, hg⟩ := hsurj t
  have hmul : restrictAlgHom 𝓘(ℂ) (le_top : U ≤ ⊤) (s * g) =
      restrictAlgHom 𝓘(ℂ) (le_top : U ≤ ⊤) 1 := by
    rw [map_mul, map_one, hg]
    ext z
    rw [mul_apply, restrictAlgHom_apply, one_apply]
    exact (congrArg₂ (· * ·) (ofContMDiff_apply (I := 𝓘(ℂ)) _ _ _)
      (ofContMDiff_apply (I := 𝓘(ℂ)) _ _ z)).trans (mul_inv_cancel₀ (sub_ne_zero.2 z.property))
  have hsg := restrictAlgHom_compl_singleton_injective p hmul
  have hp := congrArg (fun f : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤) ↦ f ⟨p, trivial⟩)
    hsg
  have hs0 : s ⟨p, trivial⟩ = 0 :=
    (ofContMDiff_apply (I := 𝓘(ℂ)) _ _ ⟨p, trivial⟩).trans (sub_self p)
  rw [mul_apply, one_apply, hs0, zero_mul] at hp
  exact zero_ne_one hp

/-- Global pullback of holomorphic functions along the inclusion `{p}ᶜ → ℂ` is not surjective. -/
theorem not_surjective_precompTopAlgHom_compl_singleton (p : ℂ) :
    ¬ Function.Surjective
      (precompTopAlgHom 𝓘(ℂ) (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)
        Subtype.val contMDiff_subtypeVal) := by
  rw [← openTopSectionsAlgEquiv_comp_restrictAlgHom_top, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
  intro hsurj
  apply not_surjective_restrictAlgHom_compl_singleton p
  intro t
  obtain ⟨g, hg⟩ := hsurj (openTopSectionsAlgEquiv 𝓘(ℂ) _ t)
  exact ⟨g, (openTopSectionsAlgEquiv 𝓘(ℂ) _).injective hg⟩

end PuncturedLine

end TauCeti.holomorphicStructureSheaf
