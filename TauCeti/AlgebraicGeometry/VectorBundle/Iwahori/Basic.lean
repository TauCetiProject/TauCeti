/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.HasZeroIdeal.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Finsupp.Order
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Characterization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Retract
import TauCeti.CategoryTheory.MorphismProperty.Finsupp
import TauCeti.CategoryTheory.Thin

/-!
# Iwahori bundles

Let `C` be a curve and `Σ` a finite set of closed points of `C`. An Iwahori bundle of rank `n` over
`C × S` is a vector bundle `E` of rank `n` together with, for every `x ∈ Σ`, a chain of subsheaves
`E ⊃ E(-x/n) ⊃ ⋯ ⊃ E(-(n-1)x/n) ⊃ E(-x)` whose `n` successive quotients are line bundles on
`x × S`. Extending the chains periodically gives the fractional twists `E(∑ₓ (dₓ/n) x)`, one for
every `d : Σ →₀ ℤ`, and it is this periodic system that is defined here.

The definition is made for an arbitrary scheme `X`, in the role of `C × S`, and an arbitrary family
of closed subschemes `Dᵢ`, `i : σ`, in the role of the divisors `x × S`. The `Dᵢ` are given by their
ideal sheaves. They are not assumed to be effective Cartier divisors, because the existence of an
Iwahori bundle implies that they are (`IsIwahoriChain.isEffectiveCartier`). An
Iwahori bundle is a functor `F` from the poset `σ →₀ ℤ` to `𝒪_X`-modules, with `F(d)` playing
the role of `E(∑ᵢ (dᵢ/n) Dᵢ)`, such that

* every `F(d)` is a vector bundle of rank `n`;
* the cokernel of `F(d) ⟶ F(d + i)` is a line bundle on `Dᵢ`;
* the map `F(d) ⟶ F(d + n·i)` is isomorphic to the inclusion `F(d + n·i)(-Dᵢ) ⟶ F(d + n·i)`.

The last condition is periodicity. The isomorphism `F(d) ≅ F(d + n·i)(-Dᵢ)` is unique, because the
inclusion is a monomorphism, so periodicity is a property of `F` and not an additional datum
(`IwahoriBundle.periodIso`), and every morphism of functors commutes with these isomorphisms
(`IwahoriBundle.periodIso_hom_naturality`).

The definition is meant for pairwise disjoint divisors, such as those of distinct points of a curve.
Modifications along disjoint divisors do not interact, so there the system is determined by the
separate chains `E(-(j/n) x)` of the source. That comparison is not proved here.

## Main declarations

* `IsIwahoriChain D n F`: the functor `F : (σ →₀ ℤ) ⥤ X.Modules` is a periodic chain of rank `n`
  along the divisors `Dᵢ`;
* `IsIwahoriChain.isEffectiveCartier`: the `Dᵢ` are effective Cartier divisors;
* `IwahoriBundle D n`: the category of Iwahori bundles;
* `IwahoriBundle.isElementaryModification_map`: the inclusion `E(d) ⟶ E(d + i)` is an elementary
  modification along `Dᵢ`;
* `IwahoriBundle.isIso_stalkFunctor_map`: the inclusion `E(d) ⟶ E(d + i)` is an isomorphism on the
  stalks outside `Dᵢ`;
* `IwahoriBundle.toFixedRank D n d`: the vector bundle `E(d)`, functorially in `E`;
* `IwahoriBundle.toFixedRankMap`: the inclusion `E(d) ⟶ E(d')` of vector bundles;
* `IwahoriBundle.periodIso`: the isomorphism `E(d) ≅ E(d + n·i)(-Dᵢ)`;
* `IwahoriBundle.faithful_toFixedRank`: a morphism is determined by its component on any `E(d)`;
* `IwahoriBundle.full_toFixedRank_one`: in rank one there is no choice of flags, in the sense that
  every morphism `E(d) ⟶ F(d)` extends uniquely to a morphism of Iwahori bundles;
* `IwahoriBundle.isEquivalence_toFixedRank_of_isEmpty`: without divisors, an Iwahori bundle is a
  vector bundle.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.1,
  Definitions 3.1 and 3.2, where the chains are defined for `X × S` over a curve `X`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules.Hom (hasZeroIdeal_iff)

universe w u

noncomputable section

variable {X : Scheme.{u}} {σ : Type w}

/-- A functor `F : (σ →₀ ℤ) ⥤ X.Modules` is an *Iwahori chain* of rank `n` along the closed
subschemes `Dᵢ` of `X` if its members are vector bundles of rank `n`, the cokernel of each unit step
in the direction `i` is a line bundle on `Dᵢ`, and `n` steps in the direction `i` are the inclusion
of the twist by the ideal sheaf of `Dᵢ`. The member `F(d)` stands for `E(∑ᵢ (dᵢ/n) Dᵢ)`. -/
structure IsIwahoriChain (D : σ → X.IdealSheafData) (n : ℕ) (F : (σ →₀ ℤ) ⥤ X.Modules) :
    Prop where
  /-- Every member of the chain is a vector bundle. -/
  isFiniteLocallyFree (d : σ →₀ ℤ) : Scheme.Modules.isFiniteLocallyFree X (F.obj d)
  /-- Every member of the chain has rank `n`. -/
  rank_eq (d : σ →₀ ℤ) (x : X) :
    FiniteLocallyFreeSheaf.rank ⟨F.obj d, isFiniteLocallyFree d⟩ x = n
  /-- The successive quotient `F(d + i) / F(d)` is a line bundle on `Dᵢ`. -/
  exists_cokernel_iso {d d' : σ →₀ ℤ} (i : σ) (f : d ⟶ d') (h : d' = d + Finsupp.single i 1) :
    ∃ L : (D i).subscheme.Modules, SheafOfModules.isInvertible (D i).subscheme L ∧
      Nonempty (cokernel (F.map f) ≅ (Scheme.Modules.pushforward (D i).subschemeι).obj L)
  /-- The map `F(d) ⟶ F(d + n·i)` is the inclusion `F(d + n·i)(-Dᵢ) ⟶ F(d + n·i)`. -/
  hasZeroIdeal_map {d d' : σ →₀ ℤ} (i : σ) (f : d ⟶ d') (h : d' = d + Finsupp.single i (n : ℤ)) :
    (F.map f).HasZeroIdeal (D i)

variable (D : σ → X.IdealSheafData) (n : ℕ)

/-- The category of *Iwahori bundles* of rank `n` on `X` along the closed subschemes `Dᵢ`: the full
subcategory of the functors `(σ →₀ ℤ) ⥤ X.Modules` which are Iwahori chains. -/
abbrev IwahoriBundle : Type _ :=
  ObjectProperty.FullSubcategory (C := (σ →₀ ℤ) ⥤ X.Modules) (IsIwahoriChain D n)

namespace IsIwahoriChain

variable {D n} {F G : (σ →₀ ℤ) ⥤ X.Modules} {d d' : σ →₀ ℤ}

/-- The members of an Iwahori chain are locally free. -/
theorem isLocallyFree (hF : IsIwahoriChain D n F) (d : σ →₀ ℤ) : (F.obj d).IsLocallyFree :=
  (hF.isFiniteLocallyFree d).1

/-- The members of an Iwahori chain are of finite type. -/
theorem isFiniteType (hF : IsIwahoriChain D n F) (d : σ →₀ ℤ) : (F.obj d).IsFiniteType :=
  ((F.obj d).isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.mp
    (hF.isFiniteLocallyFree d)).2

/-- The members of an Iwahori chain of rank zero vanish. -/
theorem isZero_obj (hF : IsIwahoriChain D 0 F) (d : σ →₀ ℤ) : IsZero (F.obj d) :=
  (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero
    ⟨F.obj d, hF.isFiniteLocallyFree d⟩).mpr (hF.rank_eq d)

/-- Every map of an Iwahori chain is injective. -/
theorem mono_map (hF : IsIwahoriChain D n F) (f : d ⟶ d') : Mono (F.map f) := by
  refine MorphismProperty.of_forall_single
    ((MorphismProperty.monomorphisms X.Modules).inverseImage F) (fun i d d' f h ↦ ?_) f
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨fun _ _ _ ↦ (hF.isZero_obj d).eq_of_tgt _ _⟩
  -- The unit step is the first map of a factorization of the period.
  let g : d' ⟶ d + Finsupp.single i (n : ℤ) := homOfLE <| h ▸ by
    gcongr
    exact mod_cast hn
  obtain ⟨e, he⟩ :=
    hasZeroIdeal_iff.mp <| hF.hasZeroIdeal_map i (f ≫ g) rfl
  have := hF.isLocallyFree (d + Finsupp.single i (n : ℤ))
  have := hF.isFiniteType (d + Finsupp.single i (n : ℤ))
  have : Mono (F.map f ≫ F.map g) := by
    rw [← F.map_comp, ← he]
    infer_instance
  exact mono_of_mono (F.map f) (F.map g)

/-- Iwahori chains exist only along effective Cartier divisors. In positive rank the ideal sheaf of
`Dᵢ` is invertible, since tensoring with it takes a member of the chain to another one, and in rank
zero `Dᵢ` is empty, since it carries the zero line bundle. -/
theorem isEffectiveCartier (hF : IsIwahoriChain D n F) (i : σ) : (D i).IsEffectiveCartier := by
  obtain rfl | hn := eq_or_ne n 0
  · obtain ⟨L, hL, ⟨e⟩⟩ := hF.exists_cokernel_iso i (d := 0) (d' := 0 + Finsupp.single i 1)
      (homOfLE (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))) rfl
    have hL0 : IsZero L := by
      have h := (IsZero.of_epi (cokernel.π _) (hF.isZero_obj _)).of_iso e.symm
      exact (IsZero.iff_id_eq_zero _).mpr
        ((Scheme.Modules.pushforward (D i).subschemeι).map_injective (h.eq_of_src _ _))
    have : IsEmpty (D i).subscheme :=
      not_nonempty_iff.mp fun _ ↦ Scheme.Modules.not_isZero_of_isInvertible L hL0
    rw [(D i).isEmpty_subscheme_iff_eq_top.mp this]
    exact Scheme.IdealSheafData.isEffectiveCartier_top X
  obtain ⟨e, -⟩ :=
    hasZeroIdeal_iff.mp <| hF.hasZeroIdeal_map i (d := 0) (d' := 0 + Finsupp.single i (n : ℤ))
      (homOfLE (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (Int.natCast_nonneg n)))) rfl
  let E' : FiniteLocallyFreeSheaf X := ⟨F.obj 0, hF.isFiniteLocallyFree 0⟩
  let E : FiniteLocallyFreeSheaf X := ⟨_, hF.isFiniteLocallyFree (0 + Finsupp.single i (n : ℤ))⟩
  have hE (x : X) : E.rank x = n := hF.rank_eq _ x
  have h : Scheme.Modules.isFiniteLocallyFree X (E.obj ⊗ (D i).sheaf) :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso e E'.property
  have := E.isInvertible_of_rank_tensor_eq (fun x ↦ hE x ▸ hn) h fun x ↦ by
    rw [hE, ← hF.rank_eq 0 x, FiniteLocallyFreeSheaf.rank_eq_of_iso (E := E') (F := ⟨_, h⟩) e]
  exact (D i).isEffectiveCartier_of_isInvertible_sheaf

/-- Morphisms from a member of an Iwahori chain to a sheaf of modules `M` are determined by their
restrictions to any earlier member, provided that `M ⊗ 𝒪_X(-Dᵢ) ⟶ M` is a monomorphism for all `i`,
for instance if `M` is a vector bundle. -/
theorem map_comp_cancel (hF : IsIwahoriChain D n F) (f : d ⟶ d') {M : X.Modules}
    [∀ i, Mono ((D i).tensorSheafι M)] {u v : F.obj d' ⟶ M}
    (h : F.map f ≫ u = F.map f ≫ v) : u = v := by
  let W : MorphismProperty (σ →₀ ℤ) := fun a b f ↦ ∀ w : F.obj b ⟶ M, F.map f ≫ w = 0 → w = 0
  have : W.IsMultiplicative :=
    { id_mem a w hw := by simpa using hw
      comp_mem f g hf hg w hw := hg w (hf _ (by simpa using hw)) }
  refine sub_eq_zero.mp (W.of_forall_single (fun i a b f hab w hw ↦ ?_) f (u - v)
    (by rw [Preadditive.comp_sub, h, sub_self]))
  obtain rfl | hn := n.eq_zero_or_pos
  · exact (hF.isZero_obj b).eq_of_src _ _
  -- The unit step is the last map of a factorization of the period ending at `b`, and the
  -- period is the inclusion `E ⊗ I ⟶ E` for the ideal sheaf `I` of the `i`-th divisor.
  let g : b - Finsupp.single i (n : ℤ) ⟶ a := homOfLE <| by
    rw [hab, sub_le_iff_le_add]
    gcongr
    exact mod_cast hn
  obtain ⟨e, he⟩ :=
    hasZeroIdeal_iff.mp <| hF.hasZeroIdeal_map i (g ≫ f) (sub_add_cancel _ _).symm
  have hw' : (D i).tensorSheafι (F.obj b) ≫ w = 0 := by
    rw [← cancel_epi e.hom, reassoc_of% he, F.map_comp, Category.assoc, hw, comp_zero, comp_zero]
  have hI : w ▷ (D i).sheaf = 0 := by
    rw [← cancel_mono ((D i).tensorSheafι M), Scheme.IdealSheafData.tensorSheafι_naturality,
      hw', zero_comp]
  have := (hF.isEffectiveCartier i).isEquivalence_tensorRight
  exact (tensorRight (D i).sheaf).map_injective (by simp [hI])

/-- Being an Iwahori chain is invariant under isomorphism. -/
theorem of_iso (e : F ≅ G) (hF : IsIwahoriChain D n F) : IsIwahoriChain D n G := by
  have hG (d : σ →₀ ℤ) : Scheme.Modules.isFiniteLocallyFree X (G.obj d) :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso (e.app d) (hF.isFiniteLocallyFree d)
  refine ⟨hG, fun d x ↦ ?_, fun i f h ↦ ?_, fun i f h ↦ ?_⟩
  · rw [← hF.rank_eq d x]
    exact congrArg (fun r ↦ r x) (FiniteLocallyFreeSheaf.rank_eq_of_iso
      (E := ⟨G.obj d, hG d⟩) (F := ⟨F.obj d, hF.isFiniteLocallyFree d⟩) (e.app d).symm)
  · obtain ⟨L, hL, ⟨a⟩⟩ := hF.exists_cokernel_iso i f h
    exact ⟨L, hL, ⟨(cokernel.mapIso _ _ (e.app _) (e.app _) (e.hom.naturality f)).symm ≪≫ a⟩⟩
  · rw [← NatIso.naturality_1 e f]
    exact ((hF.hasZeroIdeal_map i f h).comp_iso (e.app _)).iso_comp (e.app _).symm

end IsIwahoriChain

/-- Iwahori chains are closed under isomorphism. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms (C := (σ →₀ ℤ) ⥤ X.Modules)
    (IsIwahoriChain D n) :=
  ⟨fun e hF ↦ hF.of_iso e⟩

namespace IwahoriBundle

variable {D n} {d d' : σ →₀ ℤ}

instance (E : IwahoriBundle D n) (d : σ →₀ ℤ) : (E.obj.obj d).IsLocallyFree :=
  E.property.isLocallyFree d

instance (E : IwahoriBundle D n) (d : σ →₀ ℤ) : (E.obj.obj d).IsFiniteType :=
  E.property.isFiniteType d

instance (E : IwahoriBundle D n) (f : d ⟶ d') : Mono (E.obj.map f) :=
  E.property.mono_map f

/-- The inclusion `E(d) ⟶ E(d + i)` of members of an Iwahori bundle is an elementary modification
along the inclusion of `Dᵢ`. -/
theorem isElementaryModification_map (E : IwahoriBundle D n) (i : σ) (f : d ⟶ d')
    (h : d' = d + Finsupp.single i 1) :
    (E.obj.map f).IsElementaryModification (D i).subschemeι :=
  ⟨inferInstance, E.property.exists_cokernel_iso i f h⟩

/-- The inclusion `E(d) ⟶ E(d + i)` of members of an Iwahori bundle is an isomorphism on the stalks
at the points outside `Dᵢ`. -/
theorem isIso_stalkFunctor_map (E : IwahoriBundle D n) (i : σ) (f : d ⟶ d')
    (h : d' = d + Finsupp.single i 1) {x : X} (hx : x ∉ (D i).support) :
    IsIso ((Scheme.Modules.stalkFunctor x).map (E.obj.map f)) :=
  (E.isElementaryModification_map i f h).isIso_stalkFunctor_map
    (by rwa [(D i).range_subschemeι, (D i).support.isClosed.closure_eq])

variable (D n) in
/-- The vector bundle `E(d)` of rank `n` in an Iwahori bundle `E`. For `d = 0` this is the
underlying vector bundle of `E`. -/
@[expose, simps! obj_obj_obj map_hom_hom]
def toFixedRank (d : σ →₀ ℤ) : IwahoriBundle D n ⥤ FiniteLocallyFreeSheaf.FixedRank X n :=
  ObjectProperty.lift _
    (ObjectProperty.lift _
      (ObjectProperty.ι _ ⋙ (evaluation (σ →₀ ℤ) X.Modules).obj d)
      fun E ↦ E.property.isFiniteLocallyFree d)
    fun E ↦ (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr (E.property.rank_eq d)

/-- A morphism of Iwahori bundles induces `g` on the vector bundles `E(d)` if and only if its
component at `d` is the morphism of sheaves of modules underlying `g`. -/
theorem toFixedRank_map_eq_iff {E F : IwahoriBundle D n} {φ : E ⟶ F}
    {g : (toFixedRank D n d).obj E ⟶ (toFixedRank D n d).obj F} :
    (toFixedRank D n d).map φ = g ↔ (φ.hom.app d : E.obj.obj d ⟶ F.obj.obj d) = g.hom.hom := by
  rw [← toFixedRank_map_hom_hom]
  -- The two sides are now the same equality of morphisms of sheaves of modules, stated between the
  -- members `E(d)`, `F(d)` and between the values of `toFixedRank`, which are these by definition.
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ by ext : 2; exact h⟩

/-- The inclusion `E(d) ⟶ E(d')` of members of an Iwahori bundle, as a morphism of vector bundles of
rank `n`. -/
-- The body is exposed so that the system of vector bundles `E(d)` with these maps has `E.obj` as
-- its underlying system of modules by definition.
@[expose]
def toFixedRankMap (E : IwahoriBundle D n) (f : d ⟶ d') :
    (toFixedRank D n d).obj E ⟶ (toFixedRank D n d').obj E :=
  ObjectProperty.homMk (ObjectProperty.homMk (E.obj.map f))

/-- The morphism of sheaves of modules underlying `toFixedRankMap`. -/
@[simp]
theorem toFixedRankMap_hom_hom (E : IwahoriBundle D n) (f : d ⟶ d') :
    (E.toFixedRankMap f).hom.hom = E.obj.map f :=
  (rfl)

/-- The inclusion `E(d) ⟶ E(d + i)` of vector bundles is an elementary modification along `Dᵢ`. -/
theorem isElementaryModification_toFixedRankMap (E : IwahoriBundle D n) (i : σ) (f : d ⟶ d')
    (h : d' = d + Finsupp.single i 1) :
    (E.toFixedRankMap f).hom.hom.IsElementaryModification (D i).subschemeι := by
  rw [toFixedRankMap_hom_hom]
  -- The modules underlying the values of `toFixedRank` are the members `E(d)` by definition.
  exact E.isElementaryModification_map i f h

/-- The inclusions of the members of an Iwahori bundle compose. -/
@[reassoc (attr := simp)]
theorem toFixedRankMap_comp (E : IwahoriBundle D n) {d'' : σ →₀ ℤ} (f : d ⟶ d') (g : d' ⟶ d'') :
    E.toFixedRankMap f ≫ E.toFixedRankMap g = E.toFixedRankMap (f ≫ g) := by
  ext : 2
  -- The modules underlying the values of `toFixedRank` are the members `E(d)` by definition.
  exact (E.obj.map_comp f g).symm

/-- The inclusion `E(d) ⟶ E(d)` is the identity. -/
@[simp]
theorem toFixedRankMap_id (E : IwahoriBundle D n) : E.toFixedRankMap (𝟙 d) = 𝟙 _ := by
  ext : 2
  -- The modules underlying the values of `toFixedRank` are the members `E(d)` by definition.
  exact E.obj.map_id d

/-- The inclusions of the members of Iwahori bundles are natural in the bundle. -/
@[reassoc]
theorem toFixedRankMap_naturality {E F : IwahoriBundle D n} (φ : E ⟶ F) (f : d ⟶ d') :
    (toFixedRank D n d).map φ ≫ F.toFixedRankMap f =
      E.toFixedRankMap f ≫ (toFixedRank D n d').map φ := by
  ext : 2
  -- The modules underlying the values of `toFixedRank` are the members `E(d)` by definition.
  exact (φ.hom.naturality f).symm

instance (E : IwahoriBundle D n) (f : d ⟶ d') : Mono (E.toFixedRankMap f).hom.hom :=
  -- The modules underlying the values of `toFixedRank` are the members `E(d)` by definition.
  inferInstanceAs (Mono (E.obj.map f))

section Period

variable (E F : IwahoriBundle D n) (i : σ) (f : d ⟶ d')
  (h : d' = d + Finsupp.single i (n : ℤ))

/-- The period of an Iwahori bundle at the `i`-th divisor `Dᵢ`: the identification of `E(d)` with
the twist `E(d + n·i)(-Dᵢ)`. -/
def periodIso : E.obj.obj d ≅ E.obj.obj d' ⊗ (D i).sheaf :=
  (hasZeroIdeal_iff.mp (E.property.hasZeroIdeal_map i f h)).choose

/-- The period identifies the inclusion `E(d) ⟶ E(d + n·i)` with `E(d + n·i)(-Dᵢ) ⟶ E(d + n·i)`. -/
@[reassoc (attr := simp)]
theorem periodIso_hom_tensorSheafι :
    (E.periodIso i f h).hom ≫ (D i).tensorSheafι (E.obj.obj d') = E.obj.map f :=
  (hasZeroIdeal_iff.mp (E.property.hasZeroIdeal_map i f h)).choose_spec

/-- The inverse of the period followed by the inclusion `E(d) ⟶ E(d + n·i)` is the inclusion
`E(d + n·i)(-Dᵢ) ⟶ E(d + n·i)`. -/
@[reassoc (attr := simp)]
theorem periodIso_inv_map :
    (E.periodIso i f h).inv ≫ E.obj.map f = (D i).tensorSheafι (E.obj.obj d') := by
  rw [Iso.inv_comp_eq, periodIso_hom_tensorSheafι]

/-- The period is the only factorization of the inclusion `E(d) ⟶ E(d + n·i)` through the twist
`E(d + n·i)(-Dᵢ)`. -/
theorem eq_periodIso_hom_iff {g : E.obj.obj d ⟶ E.obj.obj d' ⊗ (D i).sheaf} :
    g = (E.periodIso i f h).hom ↔ g ≫ (D i).tensorSheafι (E.obj.obj d') = E.obj.map f := by
  rw [← cancel_mono ((D i).tensorSheafι (E.obj.obj d')), periodIso_hom_tensorSheafι]

variable {E F} in
/-- Morphisms `φ : E(d) ⟶ F(b)` and `ψ : E(d + n·i) ⟶ F(b + n·i)` commute with the periods if and
only if they commute with the inclusions `E(d) ⟶ E(d + n·i)` and `F(b) ⟶ F(b + n·i)`. -/
theorem comp_periodIso_hom_eq_iff {b b' : σ →₀ ℤ} (g : b ⟶ b')
    (hb : b' = b + Finsupp.single i (n : ℤ)) {φ : E.obj.obj d ⟶ F.obj.obj b}
    {ψ : E.obj.obj d' ⟶ F.obj.obj b'} :
    φ ≫ (F.periodIso i g hb).hom = (E.periodIso i f h).hom ≫ ψ ▷ (D i).sheaf ↔
      E.obj.map f ≫ ψ = φ ≫ F.obj.map g := by
  rw [← cancel_mono ((D i).tensorSheafι (F.obj.obj b')), Category.assoc, Category.assoc,
    periodIso_hom_tensorSheafι, Scheme.IdealSheafData.tensorSheafι_naturality,
    periodIso_hom_tensorSheafι_assoc, eq_comm]

variable {E F} in
/-- Morphisms of Iwahori bundles commute with the periods. -/
@[reassoc (attr := simp)]
theorem periodIso_hom_naturality (φ : E ⟶ F) :
    φ.hom.app d ≫ (F.periodIso i f h).hom =
      (E.periodIso i f h).hom ≫ φ.hom.app d' ▷ (D i).sheaf :=
  (comp_periodIso_hom_eq_iff i f h f h).mpr (φ.hom.naturality f)

/-- The periods commute with the maps of the chain. -/
@[reassoc]
theorem map_periodIso_hom {b b' : σ →₀ ℤ} (g : b ⟶ b') (hb : b' = b + Finsupp.single i (n : ℤ))
    (a : d ⟶ b) (a' : d' ⟶ b') :
    E.obj.map a ≫ (E.periodIso i g hb).hom =
      (E.periodIso i f h).hom ≫ E.obj.map a' ▷ (D i).sheaf :=
  (comp_periodIso_hom_eq_iff i f h g hb).mpr (E.obj.map_comp_map_eq_map_comp_map _ _ _ _)

end Period

/-- A morphism of Iwahori bundles is determined by its component on any one of the bundles
`E(d)`. -/
instance faithful_toFixedRank (d : σ →₀ ℤ) :
    (toFixedRank D n d).Faithful where
  map_injective {E F φ ψ} h := by
    rw [toFixedRank_map_eq_iff, toFixedRank_map_hom_hom] at h
    ext b : 3
    -- Compare on the common lower bound `d ⊓ b`.
    have hinf : φ.hom.app (d ⊓ b) = ψ.hom.app (d ⊓ b) := by
      rw [← cancel_mono (F.obj.map (homOfLE (inf_le_left : d ⊓ b ≤ d))), ← φ.hom.naturality,
        ← ψ.hom.naturality, h]
    apply E.property.map_comp_cancel (homOfLE (inf_le_right : d ⊓ b ≤ b))
    rw [φ.hom.naturality, ψ.hom.naturality, hinf]

section RankOne

variable {E F : IwahoriBundle D 1} {b b' : σ →₀ ℤ}

/-- Morphisms `g : E(d) ⟶ F(d)` and `u : E(b) ⟶ F(b)` agree on every common lower bound of `d` and
`b`, as morphisms to `F(c)` for every common upper bound `c`. -/
private def Agree (g : E.obj.obj d ⟶ F.obj.obj d) (u : E.obj.obj b ⟶ F.obj.obj b) : Prop :=
  ∀ ⦃a c : σ →₀ ℤ⦄ (p : a ⟶ d) (q : a ⟶ b) (r : d ⟶ c) (s : b ⟶ c),
    E.obj.map p ≫ g ≫ F.obj.map r = E.obj.map q ≫ u ≫ F.obj.map s

/-- Agreement with a given morphism is transported along a commutative square. -/
private theorem agree_iff_of_comm
    {g : E.obj.obj d ⟶ F.obj.obj d} {u : E.obj.obj b ⟶ F.obj.obj b}
    {v : E.obj.obj b' ⟶ F.obj.obj b'} (f : b ⟶ b') (sq : E.obj.map f ≫ v = u ≫ F.obj.map f) :
    Agree g u ↔ Agree g v := by
  refine ⟨fun H a c p q r s ↦ ?_, fun H a c p q r s ↦ ?_⟩
  · let m : a ⊓ b ⟶ a := homOfLE inf_le_left
    let m' : a ⊓ b ⟶ b := homOfLE inf_le_right
    apply E.property.map_comp_cancel m
    rw [← E.obj.map_comp_assoc, H (m ≫ p) m' r (f ≫ s), F.obj.map_comp, ← reassoc_of% sq,
      ← E.obj.map_comp_assoc, ← E.obj.map_comp_assoc, Subsingleton.elim (m' ≫ f) (m ≫ q)]
  · let m : c ⟶ c ⊔ b' := homOfLE le_sup_left
    let m' : b' ⟶ c ⊔ b' := homOfLE le_sup_right
    rw [← cancel_mono (F.obj.map m)]
    simp only [Category.assoc, ← F.obj.map_comp]
    rw [H p (q ≫ f) (r ≫ m) m', E.obj.map_comp, Category.assoc, reassoc_of% sq,
      ← F.obj.map_comp, Subsingleton.elim (f ≫ m') (s ≫ m)]

/-- In rank one, every morphism `E(d) ⟶ F(d)` extends to all members of the chains. -/
private theorem exists_agree (g : E.obj.obj d ⟶ F.obj.obj d) (b : σ →₀ ℤ) :
    ∃ u : E.obj.obj b ⟶ F.obj.obj b, Agree g u := by
  let W : MorphismProperty (σ →₀ ℤ) := fun a b _ ↦
    (∃ u : E.obj.obj a ⟶ F.obj.obj a, Agree g u) ↔ ∃ u : E.obj.obj b ⟶ F.obj.obj b, Agree g u
  have : W.IsMultiplicative :=
    { id_mem _ := Iff.rfl
      comp_mem _ _ h₁ h₂ := h₁.trans h₂ }
  have hW {a b : σ →₀ ℤ} (f : a ⟶ b) : W f := by
    refine W.of_forall_single (fun i a b f h ↦ ?_) f
    have h : b = a + Finsupp.single i ((1 : ℕ) : ℤ) := by simpa using h
    have := (E.property.isEffectiveCartier i).isEquivalence_tensorRight
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨(E.periodIso i f h).hom ≫ v ▷ (D i).sheaf ≫
      (F.periodIso i f h).inv, (agree_iff_of_comm f ?_).mpr hv⟩⟩
    · obtain ⟨v, hv⟩ := (tensorRight (D i).sheaf).map_surjective
        ((E.periodIso i f h).inv ≫ u ≫ (F.periodIso i f h).hom)
      rw [Functor.flip_obj_map, curriedTensor_map_app] at hv
      refine ⟨v, (agree_iff_of_comm f ((comp_periodIso_hom_eq_iff i f h f h).mp ?_)).mp hu⟩
      rw [hv, Iso.hom_inv_id_assoc]
    · exact (comp_periodIso_hom_eq_iff i f h f h).mp (by simp)
  refine (hW (homOfLE (inf_le_right : d ⊓ b ≤ b))).mp
    ((hW (homOfLE (inf_le_left : d ⊓ b ≤ d))).mpr ⟨g, fun a c p q r s ↦ ?_⟩)
  rw [Subsingleton.elim p q, Subsingleton.elim r s]

/-- In rank one the flags carry no information: every morphism `E(d) ⟶ F(d)` between members of two
Iwahori bundles of rank one extends to a morphism of Iwahori bundles. In particular an isomorphism
`E(d) ≅ F(d)` extends to an isomorphism `E ≅ F`. -/
instance full_toFixedRank_one (d : σ →₀ ℤ) :
    (toFixedRank D 1 d).Full where
  map_surjective {E F} g := by
    let v : E.obj.obj d ⟶ F.obj.obj d := g.hom.hom
    choose u hu using exists_agree v
    refine ⟨ObjectProperty.homMk { app := u, naturality := fun b b' f ↦ ?_ }, ?_⟩
    · let m : d ⊓ b ⟶ b := homOfLE inf_le_right
      let m' : b' ⟶ d ⊔ b' := homOfLE le_sup_right
      apply E.property.map_comp_cancel m
      rw [← cancel_mono (F.obj.map m')]
      simp only [Category.assoc, ← F.obj.map_comp]
      rw [← hu b (homOfLE inf_le_left) m (homOfLE le_sup_left) (f ≫ m'),
        ← E.obj.map_comp_assoc, ← hu b' (homOfLE inf_le_left) (m ≫ f) (homOfLE le_sup_left) m']
    · rw [toFixedRank_map_eq_iff]
      simpa using (hu d (𝟙 d) (𝟙 d) (𝟙 d) (𝟙 d)).symm

end RankOne

/-- Without divisors there are no flags: evaluation at `d` is an equivalence from Iwahori bundles to
vector bundles of rank `n`. -/
instance isEquivalence_toFixedRank_of_isEmpty [IsEmpty σ] (d : σ →₀ ℤ) :
    (toFixedRank D n d).IsEquivalence where
  full :=
    { map_surjective {E F} g := by
        let e (b c : σ →₀ ℤ) : b ⟶ c := eqToHom (Subsingleton.elim b c)
        let u : E.obj.obj d ⟶ F.obj.obj d := g.hom.hom
        refine ⟨ObjectProperty.homMk
          { app b := E.obj.map (e b d) ≫ u ≫ F.obj.map (e d b)
            naturality b c f := ?_ },
          toFixedRank_map_eq_iff.mpr (?_ : E.obj.map (e d d) ≫ u ≫ F.obj.map (e d d) = u)⟩
        · rw [← E.obj.map_comp_assoc, Category.assoc, Category.assoc, ← F.obj.map_comp,
            Subsingleton.elim (f ≫ e c d) (e b d), Subsingleton.elim (e d b ≫ f) (e d c)]
        · simp }
  essSurj :=
    { mem_essImage M := ⟨⟨(Functor.const _).obj M.obj.obj,
        { isFiniteLocallyFree _ := M.obj.property
          rank_eq _ := (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp M.property
          exists_cokernel_iso i := isEmptyElim i
          hasZeroIdeal_map i := isEmptyElim i }⟩, ⟨Iso.refl _⟩⟩ }

end IwahoriBundle

end

end AlgebraicGeometry

end TauCeti
