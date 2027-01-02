/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant.Galois
public import TauCeti.AlgebraicGeometry.FiniteEtale.FrobeniusCover.Basic
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# The Galois category of covers with partial Frobenius maps

Let `P` be a product of schemes `X i` over a finite field `k`. This file studies the category
`TauCeti.FiniteEtaleScheme.FrobeniusCover` of finite étale covers of `P` with commuting partial
Frobenius maps in the factors. Its finite limits, finite coproducts and quotients by finite groups
are computed on the underlying covers of `P`. If the family is finite, the category is a
`CategoryTheory.PreGaloisCategory`. If in addition the `X i` are connected, the geometric fibre at
any geometric point of `P` is a fibre functor, although `P` itself need not be connected. The
automorphism group of this fibre functor is the group in Drinfeld's lemma, which compares it with
the product of the fundamental groups of the `X i`.

The partial Frobenius maps of a limit or colimit are constructed from its universal property for
morphisms of covers over a morphism of bases, here the action of a tuple of natural numbers on `P`
(`TauCeti.FiniteEtaleScheme.existsUnique_comp_π_eq` and
`TauCeti.FiniteEtaleScheme.existsUnique_ι_comp_eq`). The other axioms follow from the description of
subobjects by open and closed subsets (`CategoryTheory.Functor.LiftsClopens`).

## Main results

* `TauCeti.FiniteEtaleScheme.FrobeniusCover.hasLimitsOfShape`,
  `TauCeti.FiniteEtaleScheme.FrobeniusCover.preservesLimitsOfShape_forget`,
  `TauCeti.FiniteEtaleScheme.FrobeniusCover.hasColimitsOfShape` and
  `TauCeti.FiniteEtaleScheme.FrobeniusCover.preservesColimitsOfShape_forget`: limits which base
  change along the action of every tuple on `P` preserves, and colimits, exist if they exist for
  finite étale covers of `P`, and are computed on underlying covers. In particular this holds for
  finite limits and finite coproducts.
* `PreGaloisCategory (TauCeti.FiniteEtaleScheme.FrobeniusCover ha hc)` for finite families.
* `TauCeti.FiniteEtaleScheme.FrobeniusCover.isConnected_iff`: the connected objects are the nonempty
  covers without nontrivial open and closed subsets stable under the partial Frobenius maps.
* `TauCeti.FiniteEtaleScheme.FrobeniusCover.fiberFunctor_forget_comp_fiber` and
  `TauCeti.FiniteEtaleScheme.FrobeniusCover.galoisCategory`: for finite families of connected
  schemes, geometric fibres are fibre functors and the category is a Galois category.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
* A. Grothendieck, *SGA 1*, Exposé V, §§4–5.
-/

public section

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme.FrobeniusCover

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {ha : Nat.card k = p ^ a} {ι : Type*} {X : ι → Over (Spec (.of k))} {c : Fan X}
  {hc : IsLimit c}

section Limits

variable {J : Type*} [Category* J] {K : J ⥤ FrobeniusCover ha hc}

section Limit

/-- The projections of a cone over the covers underlying covers with partial Frobenius maps. -/
private abbrev proj (t : Cone (K ⋙ forget ha hc)) (j : J) : t.pt ⟶ (K.obj j).cover :=
  t.π.app j

/-- The projections of a cone are compatible with the morphisms of the diagram. -/
private theorem proj_map (t : Cone (K ⋙ forget ha hc)) {i j : J} (v : i ⟶ j) :
    (proj t i).hom.left ≫ (K.map v).hom.hom.left = (proj t j).hom.left :=
  -- `(K ⋙ forget ha hc).map v` is `(K.map v).hom` by definition, see `forget_map`.
  congr(($(t.w v)).hom.left)

variable {t : Cone (K ⋙ forget ha hc)} (ht : IsLimit t)
  [∀ n, PreservesLimit (K ⋙ forget ha hc) (pullback (Scheme.partialFrobeniusPi ha hc n).asHom.left)]

include ht in
/-- `FiniteEtaleScheme.existsUnique_comp_π_eq` for a limit of the covers underlying covers with
partial Frobenius maps, over the action of a tuple `n` on the product. -/
private theorem existsUnique_comp_proj_eq {Z : FiniteEtaleScheme c.pt.left}
    (n : ι → Multiplicative ℕ) (g : ∀ j, Z.obj.left ⟶ (K.obj j).cover.obj.left)
    (hg : ∀ j, g j ≫ (K.obj j).cover.obj.hom =
      Z.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left)
    (hK : ∀ ⦃i j⦄ (v : i ⟶ j), g i ≫ (K.map v).hom.hom.left = g j) :
    ∃! l : Z.obj.left ⟶ t.pt.obj.left,
      l ≫ t.pt.obj.hom = Z.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left ∧
        ∀ j, l ≫ (proj t j).hom.left = g j :=
  -- `(K ⋙ forget ha hc).obj j` is `(K.obj j).cover` and `(K ⋙ forget ha hc).map v` is
  -- `(K.map v).hom` by definition, see `forget_obj` and `forget_map`.
  existsUnique_comp_π_eq _ ht g hg hK

include ht in
/-- Two morphisms to a limit of the covers underlying covers with partial Frobenius maps, over the
action of a tuple `n` on the product, agree if their composites with the projections do. -/
private theorem hom_ext_of_isLimit {Z : FiniteEtaleScheme c.pt.left} (n : ι → Multiplicative ℕ)
    {l l' : Z.obj.left ⟶ t.pt.obj.left}
    (hl : l ≫ t.pt.obj.hom = Z.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left)
    (hl' : l' ≫ t.pt.obj.hom = Z.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left)
    (h : ∀ j, l ≫ (proj t j).hom.left = l' ≫ (proj t j).hom.left) : l = l' :=
  (existsUnique_comp_proj_eq ht n (fun j ↦ l' ≫ (proj t j).hom.left)
    (fun j ↦ by rw [Category.assoc, Over.w, hl'])
    fun i j v ↦ by rw [Category.assoc, proj_map]).unique ⟨hl, h⟩ ⟨hl', fun _ ↦ rfl⟩

include ht in
/-- The actions of a tuple on covers with partial Frobenius maps induce an endomorphism of a limit
of the underlying covers. -/
private theorem exists_act_of_isLimit (n : ι → Multiplicative ℕ) :
    ∃ l : t.pt.obj.left ⟶ t.pt.obj.left,
      l ≫ t.pt.obj.hom = t.pt.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left ∧
        ∀ j, l ≫ (proj t j).hom.left = (proj t j).hom.left ≫ ((K.obj j).act n).asHom :=
  (existsUnique_comp_proj_eq ht n (fun j ↦ (proj t j).hom.left ≫ ((K.obj j).act n).asHom)
    (fun j ↦ by rw [Category.assoc, act_hom, Over.w_assoc])
    fun i j v ↦ by rw [Category.assoc, (K.map v).comm, reassoc_of% proj_map t v]).exists

include ht in
/-- A morphism `l` to a limit of the underlying covers whose composites `g j` with the projections
commute with the action of a tuple commutes with the induced endomorphism `e` of the limit. -/
private theorem act_comp_of_isLimit {T : FrobeniusCover ha hc} (l : T.cover ⟶ t.pt)
    (g : ∀ j, T ⟶ K.obj j)
    (hg : ∀ j, l.hom.left ≫ (proj t j).hom.left = (g j).hom.hom.left) {n : ι → Multiplicative ℕ}
    {e : t.pt.obj.left ⟶ t.pt.obj.left}
    (he : e ≫ t.pt.obj.hom = t.pt.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left)
    (he' : ∀ j, e ≫ (proj t j).hom.left = (proj t j).hom.left ≫ ((K.obj j).act n).asHom) :
    (T.act n).asHom ≫ l.hom.left = l.hom.left ≫ e :=
  hom_ext_of_isLimit ht n (by rw [Category.assoc, Over.w, act_hom])
    (by rw [Category.assoc, he, Over.w_assoc]) fun j ↦ by
      rw [Category.assoc, hg, (g j).comm, Category.assoc, he', reassoc_of% hg]

/-- A limit of the covers underlying covers with partial Frobenius maps, with the induced partial
Frobenius maps. -/
-- By definition, its underlying cover is `t.pt` and the tuple `n` acts by
-- `(exists_act_of_isLimit ht n).choose`. The proofs of its axioms and `limitCover_act_proj` use
-- this.
private noncomputable def limitCover : FrobeniusCover ha hc :=
  have h₁ (n) := (exists_act_of_isLimit ht n).choose_spec.1
  have h₂ (n) := (exists_act_of_isLimit ht n).choose_spec.2
  { cover := t.pt
    act :=
      { toFun n := .of (exists_act_of_isLimit ht n).choose
        map_one' := End.ext <| hom_ext_of_isLimit ht 1 (h₁ 1) (by simp) fun j ↦
          (h₂ 1 j).trans (by simp)
        map_mul' m n := End.ext <| hom_ext_of_isLimit ht (m * n) (h₁ _)
          (by simp [h₁, reassoc_of% h₁]) fun j ↦ (h₂ _ j).trans (by
            simp only [map_mul, End.mul_asHom, Category.assoc, h₂, reassoc_of% h₂]) }
    act_hom := h₁
    act_const_ofAdd_one := hom_ext_of_isLimit ht _ (h₁ _)
      (by rw [Scheme.partialFrobeniusPi_const_ofAdd_one, Scheme.qPowerFrobeniusOver_left,
        Scheme.qPowerFrobenius_naturality])
      fun j ↦ (h₂ _ j).trans (by
        rw [act_const_ofAdd_one]
        exact (Scheme.qPowerFrobenius_naturality ..).symm) }

/-- The induced action on a limit is compatible with the projections. -/
private theorem limitCover_act_proj (n : ι → Multiplicative ℕ) (j : J) :
    ((limitCover ht).act n).asHom ≫ (proj t j).hom.left =
      (proj t j).hom.left ≫ ((K.obj j).act n).asHom :=
  -- The tuple `n` acts by `(exists_act_of_isLimit ht n).choose` by definition, see `limitCover`.
  (exists_act_of_isLimit ht n).choose_spec.2 j

/-- The forgetful functor creates limits which base change along the action of every tuple
preserves. -/
@[instance_reducible]
private noncomputable def createsLimitForget : CreatesLimit K (forget ha hc) :=
  -- The functor `forget ha hc` sends the lifted cone to `t` and the lift of a cone `s` to its
  -- underlying morphism by definition, see `forget_obj` and `forget_map`.
  createsLimitOfReflectsIso fun t ht ↦
    { liftedCone :=
        { pt := limitCover ht
          π :=
            { app j := ⟨proj t j, fun n ↦ limitCover_act_proj ht n j⟩
              naturality _ _ v := hom_ext (t.π.naturality v) } }
      validLift := Iso.refl _
      makesLimit := .ofFaithful (forget ha hc) ht
        (fun s ↦
          { hom := ht.lift ((forget ha hc).mapCone s)
            comm n := act_comp_of_isLimit ht _ s.π.app
              (fun j ↦ congr(($(ht.fac ((forget ha hc).mapCone s) j)).hom.left))
              ((limitCover ht).act_hom n) (limitCover_act_proj ht n) })
        fun _ ↦ rfl }

end Limit

section Colimit

/-- The coprojections of a cocone under the covers underlying covers with partial Frobenius
maps. -/
private abbrev coproj (t : Cocone (K ⋙ forget ha hc)) (j : J) : (K.obj j).cover ⟶ t.pt :=
  t.ι.app j

/-- The coprojections of a cocone are compatible with the morphisms of the diagram. -/
private theorem map_coproj (t : Cocone (K ⋙ forget ha hc)) {i j : J} (v : i ⟶ j) :
    (K.map v).hom.hom.left ≫ (coproj t j).hom.left = (coproj t i).hom.left :=
  -- `(K ⋙ forget ha hc).map v` is `(K.map v).hom` by definition, see `forget_map`.
  congr(($(t.w v)).hom.left)

variable {t : Cocone (K ⋙ forget ha hc)} (ht : IsColimit t)

include ht in
/-- `FiniteEtaleScheme.existsUnique_ι_comp_eq` for a colimit of the covers underlying covers with
partial Frobenius maps, over the action of a tuple `n` on the product. -/
private theorem existsUnique_coproj_comp_eq {Z : FiniteEtaleScheme c.pt.left}
    (n : ι → Multiplicative ℕ) (g : ∀ j, (K.obj j).cover.obj.left ⟶ Z.obj.left)
    (hg : ∀ j, g j ≫ Z.obj.hom =
      (K.obj j).cover.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left)
    (hK : ∀ ⦃i j⦄ (v : i ⟶ j), (K.map v).hom.hom.left ≫ g j = g i) :
    ∃! l : t.pt.obj.left ⟶ Z.obj.left,
      l ≫ Z.obj.hom = t.pt.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left ∧
        ∀ j, (coproj t j).hom.left ≫ l = g j :=
  -- `(K ⋙ forget ha hc).obj j` is `(K.obj j).cover` and `(K ⋙ forget ha hc).map v` is
  -- `(K.map v).hom` by definition, see `forget_obj` and `forget_map`.
  existsUnique_ι_comp_eq _ ht g hg hK

include ht in
/-- Two morphisms from a colimit of the covers underlying covers with partial Frobenius maps, over
the action of a tuple `n` on the product, agree if their composites with the coprojections do. -/
private theorem hom_ext_of_isColimit {Z : FiniteEtaleScheme c.pt.left} (n : ι → Multiplicative ℕ)
    {l l' : t.pt.obj.left ⟶ Z.obj.left}
    (hl : l ≫ Z.obj.hom = t.pt.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left)
    (hl' : l' ≫ Z.obj.hom = t.pt.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left)
    (h : ∀ j, (coproj t j).hom.left ≫ l = (coproj t j).hom.left ≫ l') : l = l' :=
  (existsUnique_coproj_comp_eq ht n (fun j ↦ (coproj t j).hom.left ≫ l')
    (fun j ↦ by rw [Category.assoc, hl', Over.w_assoc])
    fun i j v ↦ by rw [reassoc_of% map_coproj t v]).unique ⟨hl, h⟩ ⟨hl', fun _ ↦ rfl⟩

include ht in
/-- The actions of a tuple on covers with partial Frobenius maps induce an endomorphism of a colimit
of the underlying covers. -/
private theorem exists_act_of_isColimit (n : ι → Multiplicative ℕ) :
    ∃ l : t.pt.obj.left ⟶ t.pt.obj.left,
      l ≫ t.pt.obj.hom = t.pt.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left ∧
        ∀ j, (coproj t j).hom.left ≫ l = ((K.obj j).act n).asHom ≫ (coproj t j).hom.left :=
  (existsUnique_coproj_comp_eq ht n (fun j ↦ ((K.obj j).act n).asHom ≫ (coproj t j).hom.left)
    (fun j ↦ by rw [Category.assoc, Over.w, act_hom])
    fun i j v ↦ by rw [← (K.map v).comm_assoc, map_coproj t v]).exists

include ht in
/-- A morphism `l` from a colimit of the underlying covers whose composites `g j` with the
coprojections commute with the action of a tuple commutes with the induced endomorphism `e` of the
colimit. -/
private theorem comp_act_of_isColimit {T : FrobeniusCover ha hc} (l : t.pt ⟶ T.cover)
    (g : ∀ j, K.obj j ⟶ T)
    (hg : ∀ j, (coproj t j).hom.left ≫ l.hom.left = (g j).hom.hom.left) {n : ι → Multiplicative ℕ}
    {e : t.pt.obj.left ⟶ t.pt.obj.left}
    (he : e ≫ t.pt.obj.hom = t.pt.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left)
    (he' : ∀ j, (coproj t j).hom.left ≫ e = ((K.obj j).act n).asHom ≫ (coproj t j).hom.left) :
    e ≫ l.hom.left = l.hom.left ≫ (T.act n).asHom :=
  hom_ext_of_isColimit ht n (by rw [Category.assoc, Over.w, he])
    (by rw [Category.assoc, act_hom, Over.w_assoc]) fun j ↦ by
      rw [reassoc_of% he' j, hg, (g j).comm, reassoc_of% hg]

/-- A colimit of the covers underlying covers with partial Frobenius maps, with the induced partial
Frobenius maps. -/
-- By definition, its underlying cover is `t.pt` and the tuple `n` acts by
-- `(exists_act_of_isColimit ht n).choose`. The proofs of its axioms and `coproj_colimitCover_act`
-- use this.
private noncomputable def colimitCover : FrobeniusCover ha hc :=
  have h₁ (n) := (exists_act_of_isColimit ht n).choose_spec.1
  have h₂ (n) := (exists_act_of_isColimit ht n).choose_spec.2
  { cover := t.pt
    act :=
      { toFun n := .of (exists_act_of_isColimit ht n).choose
        map_one' := End.ext <| hom_ext_of_isColimit ht 1 (h₁ 1) (by simp) fun j ↦
          (h₂ 1 j).trans (by simp)
        map_mul' m n := End.ext <| hom_ext_of_isColimit ht (m * n) (h₁ _)
          (by simp [h₁, reassoc_of% h₁]) fun j ↦ (h₂ _ j).trans (by
            simp only [map_mul, End.mul_asHom, Category.assoc, h₂, reassoc_of% h₂]) }
    act_hom := h₁
    act_const_ofAdd_one := hom_ext_of_isColimit ht _ (h₁ _)
      (by rw [Scheme.partialFrobeniusPi_const_ofAdd_one, Scheme.qPowerFrobeniusOver_left,
        Scheme.qPowerFrobenius_naturality])
      fun j ↦ (h₂ _ j).trans (by
        rw [act_const_ofAdd_one]
        exact Scheme.qPowerFrobenius_naturality ..) }

/-- The induced action on a colimit is compatible with the coprojections. -/
private theorem coproj_colimitCover_act (n : ι → Multiplicative ℕ) (j : J) :
    (coproj t j).hom.left ≫ ((colimitCover ht).act n).asHom =
      ((K.obj j).act n).asHom ≫ (coproj t j).hom.left :=
  -- The tuple `n` acts by `(exists_act_of_isColimit ht n).choose` by definition, see
  -- `colimitCover`.
  (exists_act_of_isColimit ht n).choose_spec.2 j

/-- The forgetful functor creates colimits. -/
@[instance_reducible]
private noncomputable def createsColimitForget : CreatesColimit K (forget ha hc) :=
  -- As for limits, `forget ha hc` sends the lifted cocone to `t` by definition.
  createsColimitOfReflectsIso fun t ht ↦
    { liftedCocone :=
        { pt := colimitCover ht
          ι :=
            { app j := ⟨coproj t j, fun n ↦ (coproj_colimitCover_act ht n j).symm⟩
              naturality _ _ v := hom_ext (t.ι.naturality v) } }
      validLift := Iso.refl _
      makesColimit := .ofFaithful (forget ha hc) ht
        (fun s ↦
          { hom := ht.desc ((forget ha hc).mapCocone s)
            comm n := comp_act_of_isColimit ht _ s.ι.app
              (fun j ↦ congr(($(ht.fac ((forget ha hc).mapCocone s) j)).hom.left))
              ((colimitCover ht).act_hom n) (coproj_colimitCover_act ht n) })
        fun _ ↦ rfl }

end Colimit

variable (J)

/-- Covers with partial Frobenius maps have limits of shape `J` if finite étale covers have them and
base change along the action of every tuple on the product preserves them. -/
instance hasLimitsOfShape [HasLimitsOfShape J (FiniteEtaleScheme c.pt.left)]
    [∀ n, PreservesLimitsOfShape J (pullback (Scheme.partialFrobeniusPi ha hc n).asHom.left)] :
    HasLimitsOfShape J (FrobeniusCover ha hc) where
  has_limit K :=
    have := createsLimitForget (K := K)
    hasLimit_of_created K (forget ha hc)

/-- Limits of covers with partial Frobenius maps which base change along the action of every tuple
on the product preserves are computed on the underlying covers. -/
instance preservesLimitsOfShape_forget [HasLimitsOfShape J (FiniteEtaleScheme c.pt.left)]
    [∀ n, PreservesLimitsOfShape J (pullback (Scheme.partialFrobeniusPi ha hc n).asHom.left)] :
    PreservesLimitsOfShape J (forget ha hc) where
  preservesLimit {K} :=
    have := createsLimitForget (K := K)
    inferInstance

/-- Covers with partial Frobenius maps have colimits of shape `J` if finite étale covers have
them. -/
instance hasColimitsOfShape [HasColimitsOfShape J (FiniteEtaleScheme c.pt.left)] :
    HasColimitsOfShape J (FrobeniusCover ha hc) where
  has_colimit K :=
    have := createsColimitForget (K := K)
    hasColimit_of_created K (forget ha hc)

/-- Colimits of covers with partial Frobenius maps are computed on the underlying covers. -/
instance preservesColimitsOfShape_forget [HasColimitsOfShape J (FiniteEtaleScheme c.pt.left)] :
    PreservesColimitsOfShape J (forget ha hc) where
  preservesColimit {K} :=
    have := createsColimitForget (K := K)
    inferInstance

instance : HasFiniteLimits (FrobeniusCover ha hc) := ⟨fun _ _ _ ↦ inferInstance⟩

/-- Finite limits of covers with partial Frobenius maps are computed on the underlying covers. -/
instance : PreservesFiniteLimits (forget ha hc) := ⟨fun _ _ _ ↦ inferInstance⟩

instance : HasFiniteCoproducts (FrobeniusCover ha hc) := ⟨fun _ ↦ inferInstance⟩

/-- Finite coproducts of covers with partial Frobenius maps are computed on the underlying
covers. -/
instance : PreservesFiniteCoproducts (forget ha hc) := ⟨fun _ ↦ inferInstance⟩

end Limits

section PreGaloisCategory

variable {T T' : FrobeniusCover ha hc}

/-- A morphism of covers with partial Frobenius maps whose underlying morphism of schemes is
surjective is an epimorphism. -/
theorem epi_of_surjective (g : T ⟶ T') [Surjective g.hom.hom.left] : Epi g :=
  -- `(forget ha hc).map g` is `g.hom` by definition, see `forget_map`.
  (forget ha hc).epi_of_epi_map (FiniteEtaleScheme.epi_of_surjective g.hom)

/-- A cover with partial Frobenius maps is initial if and only if its underlying scheme is empty. -/
@[simp]
theorem isInitial_iff_isEmpty (T : FrobeniusCover ha hc) :
    Nonempty (IsInitial T) ↔ IsEmpty T.cover.obj.left :=
  -- `(forget ha hc).obj T` is `T.cover` by definition.
  (forget ha hc).nonempty_isInitial_iff_isEmpty_left T

section Restrict

variable {Z : FiniteEtaleScheme c.pt.left} (i : Z ⟶ T.cover) [Mono i.hom.left]
  (v : (ι → Multiplicative ℕ) → (Z.obj.left ⟶ Z.obj.left))
  (hv : ∀ n, v n ≫ i.hom.left = i.hom.left ≫ (T.act n).asHom)

/-- A subobject `Z` of the cover underlying `T` to which the actions of all tuples restrict, with
the restricted actions. -/
-- By definition, its underlying cover is `Z` and the tuple `n` acts by `v n`. The proofs of its
-- axioms and the lemmas on `restrictι` use this.
private noncomputable def restrict : FrobeniusCover ha hc where
  cover := Z
  act :=
    { toFun n := .of (v n)
      map_one' := End.ext <| (cancel_mono i.hom.left).mp (by simp [hv])
      map_mul' m n := End.ext <| (cancel_mono i.hom.left).mp (by simp [hv, reassoc_of% hv]) }
  act_hom n := by
    have h : v n ≫ Z.obj.hom = Z.obj.hom ≫ (Scheme.partialFrobeniusPi ha hc n).asHom.left := by
      rw [← Over.w i.hom, reassoc_of% hv n, act_hom, Category.assoc]
    -- The tuple `n` acts by `v n` by definition.
    exact h
  act_const_ofAdd_one := (cancel_mono i.hom.left).mp <| (hv _).trans <| by
    rw [act_const_ofAdd_one]
    exact (Scheme.qPowerFrobenius_naturality ..).symm

/-- The inclusion of `restrict i v hv`. -/
private def restrictι : restrict i v hv ⟶ T := ⟨i, hv⟩

private instance : Mono (restrictι i v hv) :=
  have : Mono i.hom := (Over.forget _).mono_of_mono_map ‹_›
  have : Mono i := (finiteEtaleSchemeProperty _).ι.mono_of_mono_map ‹_›
  -- `(forget ha hc).map (restrictι i v hv)` is `i` by definition.
  (forget ha hc).mono_of_mono_map ‹Mono i›

/-- A morphism to `T` which factors through the subobject `Z` of the underlying cover factors
through `restrict i v hv`. -/
private theorem exists_comp_restrictι_eq (g : T' ⟶ T) (q : T'.cover ⟶ Z) (hq : q ≫ i = g.hom) :
    ∃ q', q' ≫ restrictι i v hv = g := by
  have hq' : q.hom.left ≫ i.hom.left = g.hom.hom.left := congr(($hq).hom.left)
  have hqv (n) : (T'.act n).asHom ≫ q.hom.left = q.hom.left ≫ v n := by
    rw [← cancel_mono i.hom.left, Category.assoc, Category.assoc, hv, hq', g.comm,
      reassoc_of% hq']
  -- The morphism underlying `restrictι i v hv` is `i` by definition.
  exact ⟨⟨q, hqv⟩, hom_ext hq⟩

end Restrict

/-- An open and closed subscheme of a cover with partial Frobenius maps which is stable under the
actions of all tuples has partial Frobenius maps, and morphisms with image in it factor through
it. -/
private theorem exists_mono_of_isClopen {W : Set T.cover.obj.left} (hW : IsClopen W)
    (hWT : ∀ n, (T.act n).asHom ⁻¹' W = W) :
    ∃ (Y : FrobeniusCover ha hc) (i : Y ⟶ T), Mono i ∧ Set.range i.hom.hom.left = W ∧
      ∀ {T' : FrobeniusCover ha hc} (g : T' ⟶ T), Set.range g.hom.hom.left ⊆ W →
        ∃ q, q ≫ i = g := by
  let U : T.cover.obj.left.Opens := ⟨W, hW.isOpen⟩
  let i := clopenSubschemeι U hW.isClosed
  have hU (n) : U ≤ (T.act n).asHom ⁻¹ᵁ U := (hWT n).ge
  have hv (n) := IsOpenImmersion.lift_fac i.hom.left (i.hom.left ≫ (T.act n).asHom)
    (range_clopenSubschemeι_hom_left_comp_subset U hW.isClosed (hU n))
  -- The morphism underlying `restrictι i _ hv` is `i` by definition.
  exact ⟨_, restrictι i _ hv, inferInstance, range_clopenSubschemeι_hom_left U hW.isClosed,
    fun g hg ↦ exists_comp_restrictι_eq _ _ hv g _ (clopenSubschemeLift_ι U hW.isClosed g.hom hg)⟩

variable [Finite ι]

/-- A subset of a cover of a product of finitely many schemes is stable under the actions of all
tuples if and only if it is stable under the partial Frobenius map of every factor. -/
theorem forall_act_preimage_eq_iff [DecidableEq ι] {W : Set T.cover.obj.left} :
    (∀ n, (T.act n).asHom ⁻¹' W = W) ↔
      ∀ i, (T.act (Pi.mulSingle i (.ofAdd 1))).asHom ⁻¹' W = W := by
  refine ⟨fun h i ↦ h _, fun h n ↦ ?_⟩
  obtain ⟨α, rfl⟩ : ∃ α : ι → ℕ, Multiplicative.ofAdd ∘ α = n := ⟨Multiplicative.toAdd ∘ n, rfl⟩
  induction α using multiIndex_induction_add_single with
  | zero => simp
  | add_single α i hα =>
    have hαi : Multiplicative.ofAdd ∘ (α + Pi.single i 1) =
        (Multiplicative.ofAdd ∘ α) * Pi.mulSingle i (.ofAdd 1) := by
      ext j
      obtain rfl | hj := eq_or_ne j i <;> simp [*]
    rw [hαi, map_mul, End.mul_asHom, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp,
      hα, h]

/-- The image of a morphism of covers with partial Frobenius maps is stable under the actions of all
tuples. -/
theorem act_preimage_range (g : T ⟶ T') (n : ι → Multiplicative ℕ) :
    (T'.act n).asHom ⁻¹' Set.range g.hom.hom.left = Set.range g.hom.hom.left :=
  -- `toEquivariant ha hc n` keeps the underlying morphism of `g`, and the endomorphism of
  -- `(toEquivariant ha hc n).obj T'` is the action of `n`, by definition, see
  -- `toEquivariant_map_hom` and `toEquivariant_obj_act`.
  Equivariant.act_preimage_range ((toEquivariant ha hc n).map g)

variable (ha hc) in
/-- The stable open and closed subsets of covers with partial Frobenius maps are subobjects. -/
theorem liftsClopens_forget :
    (forget ha hc).LiftsClopens fun T W ↦ ∀ n, (T.act n).asHom ⁻¹' W = W where
  -- `(forget ha hc).obj T` is `T.cover` and `(forget ha hc).map g` is `g.hom` by definition, see
  -- `forget_obj` and `forget_map`.
  range g := act_preimage_range g
  compl h n := congr(($(h n))ᶜ)
  exists_mono hW hWT := exists_mono_of_isClopen hW hWT

/-- **Covers of a product with partial Frobenius maps form a pre-Galois category.** -/
instance : PreGaloisCategory (FrobeniusCover ha hc) where
  hasQuotientsByFiniteGroups _ := inferInstance
  monoInducesIsoOnDirectSummand i :=
    (liftsClopens_forget ha hc).exists_isColimit_binaryCofanMk_of_mono i

/-- A morphism of covers with partial Frobenius maps is an epimorphism if and only if its underlying
morphism of schemes is surjective. -/
theorem epi_iff_surjective (g : T ⟶ T') : Epi g ↔ Surjective g.hom.hom.left :=
  -- `(forget ha hc).map g` is `g.hom` by definition, see `forget_map`.
  (liftsClopens_forget ha hc).epi_iff_surjective g

/-- The morphism of schemes underlying an epimorphism of covers with partial Frobenius maps is
surjective. -/
instance surjective_hom_left (g : T ⟶ T') [Epi g] : Surjective g.hom.hom.left :=
  (epi_iff_surjective g).mp ‹_›

instance : (forget ha hc).PreservesEpimorphisms where
  -- `(forget ha hc).map g` is `g.hom` by definition, see `forget_map`.
  preserves g _ := FiniteEtaleScheme.epi_of_surjective g.hom

instance : Balanced (FrobeniusCover ha hc) :=
  (forget ha hc).balanced_of_preserves

/-- **Connected covers with partial Frobenius maps.** A cover with partial Frobenius maps is a
connected object if and only if it is nonempty and its only open and closed subsets stable under the
partial Frobenius map of every factor are the trivial ones. The underlying scheme need not be
connected. -/
theorem isConnected_iff [DecidableEq ι] (T : FrobeniusCover ha hc) :
    PreGaloisCategory.IsConnected T ↔ Nonempty T.cover.obj.left ∧
      ∀ W : Set T.cover.obj.left, IsClopen W →
        (∀ i, (T.act (Pi.mulSingle i (.ofAdd 1))).asHom ⁻¹' W = W) → W = ∅ ∨ W = Set.univ := by
  simp_rw [← forall_act_preimage_eq_iff]
  -- `(forget ha hc).obj T` is `T.cover` by definition.
  exact (liftsClopens_forget ha hc).isConnected_iff T

end PreGaloisCategory

section FiberFunctor

variable [Finite ι] [∀ i, PreconnectedSpace (X i).left]

/-- **Geometric fibres of covers with partial Frobenius maps.** For finitely many connected schemes
`X i` over a finite field, the geometric fibre at any geometric point of their product is a fibre
functor on the finite étale covers of the product with partial Frobenius maps. -/
instance fiberFunctor_forget_comp_fiber {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ c.pt.left) : FiberFunctor (forget ha hc ⋙ fiber z) where
  preservesQuotientsByFiniteGroups _ := inferInstance
  reflectsIsos.reflects α h := by
    classical
    -- `(forget ha hc).map α` is `α.hom` by definition, see `forget_map`.
    have h' : IsIso ((fiber z).map α.hom) := h
    rw [fiber_def, Functor.comp_map] at h'
    have : IsIso ((pullback z).map α.hom) :=
      isIso_of_reflects_iso _ (equivOfIsSepClosed _).functor
    -- The points over which `α` is not an isomorphism form an open and closed subset stable under
    -- the partial Frobenius maps. If it is nonempty, it is everything. For its stability, `α` is
    -- regarded as an equivariant morphism, with the same underlying morphism by definition, see
    -- `toEquivariant_map_hom`.
    have : IsIso α.hom := isIso_of_forall_isIso_pullback_map_of_nonempty_imp α.hom
      (fun _ : Unit ↦ z) (fun h ↦ by
        rw [(Scheme.eq_empty_or_eq_univ_of_partialFrobeniusPi_preimage_eq_self ha hc
          (isClopen_image_finrank_hom_left_ne_one α.hom) fun i ↦
            Equivariant.preimage_image_finrank_hom_left_ne_one
              ((toEquivariant ha hc _).map α)).resolve_left h.ne_empty]
        exact ⟨(), Classical.arbitrary _, Set.mem_univ _⟩) fun _ ↦ inferInstance
    have : IsIso ((forget ha hc).map α) := by rwa [forget_map]
    exact isIso_of_reflects_iso α (forget ha hc)

/-- **Covers with partial Frobenius maps form a Galois category**: for finitely many connected
schemes `X i` over a finite field, so do the finite étale covers of their product with partial
Frobenius maps. -/
instance galoisCategory [∀ i, Nonempty (X i).left] : GaloisCategory (FrobeniusCover ha hc) where
  hasFiberFunctor :=
    have : Surjective c.pt.hom := .of_isLimit_fan hc
    have ⟨x, _⟩ := c.pt.hom.surjective (Classical.arbitrary _)
    ⟨_, fiberFunctor_forget_comp_fiber (c.pt.left.fromSpecAlgebraicClosure x)⟩

end FiberFunctor

end TauCeti.FiniteEtaleScheme.FrobeniusCover
