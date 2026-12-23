/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomotopyCategory
public import TauCeti.CategoryTheory.Idempotents.FunctorExtension
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Retract
import TauCeti.CategoryTheory.Idempotents.Karoubi

/-!
# Finite domination of cochain complexes

Let `F : A ⥤ U` be an additive functor. A *finite domination* of a cochain complex `V` over `U`
consists of a cochain complex `D` over `A` with finitely many nonzero terms and of chain maps
`V ⟶ F(D) ⟶ V` whose composite is homotopic to the identity of `V`
(`TauCeti.FiniteChainDomination`). The composite `F(D) ⟶ V ⟶ F(D)` is then idempotent up to
homotopy, but in general not idempotent, so it does not define a complex over the idempotent
completion `Karoubi A`.

Ranicki's theorem `TauCeti.FiniteDomination.rectification` repairs this when `F` is fully faithful
and `A` has binary biproducts: a finitely dominated complex `V` becomes, over `Karoubi U`, homotopy
equivalent to a complex over `Karoubi A` with finitely many nonzero terms. If idempotents already
split in `A`, then `V` is homotopy equivalent to such a complex over `A` itself
(`TauCeti.FiniteDomination.exists_homotopyEquiv_of_isIdempotentComplete`).

For finitely generated free modules inside all projective modules, this is the algebraic form of
Wall's theorem that a finitely dominated chain complex of projective modules is chain homotopy
equivalent to a bounded complex of finitely generated projective modules, whose Euler
characteristic is the finiteness obstruction.

The proof here is not the explicit matrix construction of Ranicki. It rests on the stability under
retracts of the bounded complexes over an idempotent-complete category
(`CategoryTheory.Functor.isStableUnderRetracts_essImage_mapHomotopyCategoryBounded_comp_ι`).

## Main definitions

* `TauCeti.FiniteChainDomination`: finite domination data.
* `TauCeti.FiniteChainDomination.homotopyIdempotent`: the endomorphism `F(D) ⟶ V ⟶ F(D)`, with
  `TauCeti.FiniteChainDomination.homotopyIdempotentCompSelf` the homotopy to its square.
* `TauCeti.FiniteChainDomination.ofModel`, `ofContractible`, `ofHomotopyRetract`,
  `ofHomotopyEquiv`, `biprod` and `map`: finite complexes over `A` and contractible complexes are
  finitely dominated, and finite domination passes to retracts up to homotopy, along homotopy
  equivalences, to direct sums and along additive functors. The components of the resulting
  homotopies are given by simp lemmas, such as `TauCeti.FiniteChainDomination.biprod_homotopy_hom`.

## Main results

* `TauCeti.FiniteDomination.rectification`: **Ranicki's theorem** on finitely dominated complexes.
* `TauCeti.FiniteDomination.exists_homotopyEquiv_of_isIdempotentComplete`: its form for an
  idempotent-complete category.

## References

* A. Ranicki, *The algebraic theory of finiteness obstruction*, Math. Scand. **57** (1985),
  105–126, Section 3, Propositions 3.1 and 3.2.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace TauCeti

variable {A U : Type*} [Category* A] [Category* U] [Preadditive A] [Preadditive U]

/-- A finite domination, along an additive functor `F : A ⥤ U`, of a cochain complex `V` over `U`:
a cochain complex over `A` which vanishes outside a finite set of degrees, together with chain maps
from `V` to its image under `F` and back whose composite is homotopic to the identity of `V`. -/
structure FiniteChainDomination (F : A ⥤ U) [F.Additive] (V : CochainComplex U ℤ) where
  /-- The dominating complex over `A`. -/
  model : CochainComplex A ℤ
  /-- A finite set of degrees outside which the dominating complex vanishes. -/
  support : Finset ℤ
  /-- The dominating complex vanishes outside `support`. -/
  isZeroOutside : ∀ n, n ∉ support → IsZero (model.X n)
  /-- The chain map to the dominating complex. -/
  toModel : V ⟶ (F.mapHomologicalComplex (.up ℤ)).obj model
  /-- The chain map from the dominating complex. -/
  fromModel : (F.mapHomologicalComplex (.up ℤ)).obj model ⟶ V
  /-- The homotopy exhibiting `V` as a retract up to homotopy of the dominating complex. -/
  homotopy : Homotopy (toModel ≫ fromModel) (𝟙 V)

namespace FiniteChainDomination

variable {F : A ⥤ U} [F.Additive] {V W : CochainComplex U ℤ}

section Idempotent

variable (dom : FiniteChainDomination F V)

/-- The endomorphism of the dominating complex obtained by passing through the dominated one. It is
idempotent up to homotopy (`TauCeti.FiniteChainDomination.homotopyIdempotentCompSelf`), but in
general not idempotent. -/
def homotopyIdempotent :
    (F.mapHomologicalComplex (.up ℤ)).obj dom.model ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj dom.model :=
  dom.fromModel ≫ dom.toModel

lemma homotopyIdempotent_def : dom.homotopyIdempotent = dom.fromModel ≫ dom.toModel := (rfl)

/-- The endomorphism `dom.homotopyIdempotent` of the dominating complex is idempotent up to
homotopy. -/
def homotopyIdempotentCompSelf :
    Homotopy (dom.homotopyIdempotent ≫ dom.homotopyIdempotent) dom.homotopyIdempotent :=
  (Homotopy.ofEq (by simp [homotopyIdempotent_def])).trans
    (((dom.homotopy.compRight dom.toModel).compLeft dom.fromModel).trans
      (Homotopy.ofEq (by simp [homotopyIdempotent_def])))

@[simp]
lemma homotopyIdempotentCompSelf_hom (i j : ℤ) :
    dom.homotopyIdempotentCompSelf.hom i j =
      dom.fromModel.f i ≫ dom.homotopy.hom i j ≫ dom.toModel.f j := by
  simp [homotopyIdempotentCompSelf]

/-- A finitely dominated complex is a retract of the dominating complex in the homotopy
category. -/
def retract : Retract ((HomotopyCategory.quotient U (.up ℤ)).obj V)
    ((HomotopyCategory.quotient U (.up ℤ)).obj
      ((F.mapHomologicalComplex (.up ℤ)).obj dom.model)) where
  i := (HomotopyCategory.quotient U (.up ℤ)).map dom.toModel
  r := (HomotopyCategory.quotient U (.up ℤ)).map dom.fromModel
  retract := by
    rw [← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ dom.homotopy,
      CategoryTheory.Functor.map_id]

@[simp]
lemma retract_i : dom.retract.i = (HomotopyCategory.quotient U (.up ℤ)).map dom.toModel := (rfl)

@[simp]
lemma retract_r : dom.retract.r = (HomotopyCategory.quotient U (.up ℤ)).map dom.fromModel := (rfl)

end Idempotent

variable (F) in
/-- The image of a complex over `A` with finitely many nonzero terms is dominated by that
complex. -/
@[expose, simps model support toModel fromModel]
def ofModel (K : CochainComplex A ℤ) (s : Finset ℤ) (hs : ∀ n, n ∉ s → IsZero (K.X n)) :
    FiniteChainDomination F ((F.mapHomologicalComplex (.up ℤ)).obj K) where
  model := K
  support := s
  isZeroOutside := hs
  toModel := 𝟙 _
  fromModel := 𝟙 _
  homotopy := Homotopy.ofEq (by simp)

variable (F) in
@[simp]
lemma ofModel_homotopy_hom (K : CochainComplex A ℤ) (s : Finset ℤ)
    (hs : ∀ n, n ∉ s → IsZero (K.X n)) (i j : ℤ) : (ofModel F K s hs).homotopy.hom i j = 0 := by
  simp [ofModel]

variable (F) in
/-- A contractible complex is dominated by the zero complex. -/
@[expose, simps model support toModel fromModel]
noncomputable def ofContractible [HasZeroObject A] (h : Homotopy (𝟙 V) 0) :
    FiniteChainDomination F V where
  model := HomologicalComplex.zero
  support := ∅
  isZeroOutside _ _ := isZero_zero A
  toModel := 0
  fromModel := 0
  homotopy := (Homotopy.ofEq (by simp)).trans h.symm

variable (F) in
@[simp]
lemma ofContractible_homotopy_hom [HasZeroObject A] (h : Homotopy (𝟙 V) 0) (i j : ℤ) :
    (ofContractible F h).homotopy.hom i j = -h.hom i j := by
  simp [ofContractible]

/-- A retract up to homotopy of a finitely dominated complex is finitely dominated, by the same
complex. -/
@[expose, simps model support toModel fromModel]
def ofHomotopyRetract (dom : FiniteChainDomination F V) (i : W ⟶ V) (r : V ⟶ W)
    (h : Homotopy (i ≫ r) (𝟙 W)) : FiniteChainDomination F W where
  model := dom.model
  support := dom.support
  isZeroOutside := dom.isZeroOutside
  toModel := i ≫ dom.toModel
  fromModel := dom.fromModel ≫ r
  homotopy := (Homotopy.ofEq (by simp)).trans
    (((dom.homotopy.compRight r).compLeft i).trans ((Homotopy.ofEq (by simp)).trans h))

@[simp]
lemma ofHomotopyRetract_homotopy_hom (dom : FiniteChainDomination F V) (i : W ⟶ V) (r : V ⟶ W)
    (h : Homotopy (i ≫ r) (𝟙 W)) (p q : ℤ) :
    (dom.ofHomotopyRetract i r h).homotopy.hom p q =
      i.f p ≫ dom.homotopy.hom p q ≫ r.f q + h.hom p q := by
  simp [ofHomotopyRetract]

/-- Finite domination is transported along homotopy equivalences. -/
@[expose, simps! model support toModel fromModel]
def ofHomotopyEquiv (dom : FiniteChainDomination F V) (e : HomotopyEquiv V W) :
    FiniteChainDomination F W :=
  dom.ofHomotopyRetract e.inv e.hom e.homotopyInvHomId

@[simp]
lemma ofHomotopyEquiv_homotopy_hom (dom : FiniteChainDomination F V) (e : HomotopyEquiv V W)
    (p q : ℤ) : (dom.ofHomotopyEquiv e).homotopy.hom p q =
      e.inv.f p ≫ dom.homotopy.hom p q ≫ e.hom.f q + e.homotopyInvHomId.hom p q := by
  simp [ofHomotopyEquiv]

/-- The direct sum of two finitely dominated complexes is dominated by the direct sum of the
dominating complexes. -/
@[expose, simps model support toModel fromModel]
noncomputable def biprod [HasBinaryBiproducts A] [HasBinaryBiproducts U]
    (dom : FiniteChainDomination F V) (dom' : FiniteChainDomination F W) :
    FiniteChainDomination F (V ⊞ W) where
  model := dom.model ⊞ dom'.model
  support := dom.support ∪ dom'.support
  isZeroOutside n hn := by
    rw [Finset.mem_union, not_or] at hn
    refine IsZero.of_iso ?_ ((HomologicalComplex.eval A (.up ℤ) n).mapBiprod _ _)
    simpa using ⟨dom.isZeroOutside n hn.1, dom'.isZeroOutside n hn.2⟩
  toModel := biprod.desc
    (dom.toModel ≫ (F.mapHomologicalComplex (.up ℤ)).map biprod.inl)
    (dom'.toModel ≫ (F.mapHomologicalComplex (.up ℤ)).map biprod.inr)
  fromModel := biprod.lift
    ((F.mapHomologicalComplex (.up ℤ)).map biprod.fst ≫ dom.fromModel)
    ((F.mapHomologicalComplex (.up ℤ)).map biprod.snd ≫ dom'.fromModel)
  homotopy := (Homotopy.ofEq (by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [← Functor.map_comp_assoc])).trans
    ((((dom.homotopy.compRight biprod.inl).compLeft biprod.fst).add
      ((dom'.homotopy.compRight biprod.inr).compLeft biprod.snd)).trans
        (Homotopy.ofEq (by simp)))

@[simp]
lemma biprod_homotopy_hom [HasBinaryBiproducts A] [HasBinaryBiproducts U]
    (dom : FiniteChainDomination F V) (dom' : FiniteChainDomination F W) (i j : ℤ) :
    (dom.biprod dom').homotopy.hom i j =
      (Limits.biprod.fst : V ⊞ W ⟶ V).f i ≫ dom.homotopy.hom i j ≫
          (Limits.biprod.inl : V ⟶ V ⊞ W).f j +
        (Limits.biprod.snd : V ⊞ W ⟶ W).f i ≫ dom'.homotopy.hom i j ≫
          (Limits.biprod.inr : W ⟶ V ⊞ W).f j := by
  simp [FiniteChainDomination.biprod]

/-- Finite domination is preserved by additive functors: if `F : A ⥤ U` and `F' : A' ⥤ U'` are
related by additive functors `H : A ⥤ A'` and `G : U ⥤ U'` with `F ⋙ G ≅ H ⋙ F'`, then the image
under `G` of a complex dominated by `D` along `F` is dominated by `H(D)` along `F'`. -/
@[expose, simps model support toModel fromModel]
def map {A' U' : Type*} [Category* A'] [Category* U'] [Preadditive A'] [Preadditive U']
    (dom : FiniteChainDomination F V) {F' : A' ⥤ U'} [F'.Additive] {H : A ⥤ A'} [H.Additive]
    {G : U ⥤ U'} [G.Additive] (e : F ⋙ G ≅ H ⋙ F') :
    FiniteChainDomination F' ((G.mapHomologicalComplex (.up ℤ)).obj V) where
  model := (H.mapHomologicalComplex (.up ℤ)).obj dom.model
  support := dom.support
  isZeroOutside n hn := H.map_isZero (dom.isZeroOutside n hn)
  toModel := (G.mapHomologicalComplex (.up ℤ)).map dom.toModel ≫
    (Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom.app dom.model ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ F')) (.up ℤ)).inv.app dom.model
  fromModel :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ F')) (.up ℤ)).hom.app dom.model ≫
      (Functor.mapHomologicalComplexCompIso e (.up ℤ)).inv.app dom.model ≫
        (G.mapHomologicalComplex (.up ℤ)).map dom.fromModel
  homotopy := (Homotopy.ofEq (by simp)).trans
    ((G.mapHomotopy dom.homotopy).trans (Homotopy.ofEq (by simp)))

@[simp]
lemma map_homotopy_hom {A' U' : Type*} [Category* A'] [Category* U'] [Preadditive A']
    [Preadditive U'] (dom : FiniteChainDomination F V) {F' : A' ⥤ U'} [F'.Additive] {H : A ⥤ A'}
    [H.Additive] {G : U ⥤ U'} [G.Additive] (e : F ⋙ G ≅ H ⋙ F') (i j : ℤ) :
    (dom.map e).homotopy.hom i j = G.map (dom.homotopy.hom i j) := by
  simp [FiniteChainDomination.map]

end FiniteChainDomination

namespace FiniteDomination

variable [HasBinaryBiproducts A] {F : A ⥤ U} [F.Additive] [F.Full] [F.Faithful]
  {V : CochainComplex U ℤ}

/-- **Finitely dominated complexes over an idempotent-complete category.** Let `F : A ⥤ U` be a
fully faithful additive functor, where `A` has binary biproducts and split idempotents. A complex
over `U` finitely dominated along `F` is homotopy equivalent to the image of a complex over `A` with
finitely many nonzero terms. -/
theorem exists_homotopyEquiv_of_isIdempotentComplete [IsIdempotentComplete A]
    (dom : FiniteChainDomination F V) :
    ∃ (E : CochainComplex A ℤ) (s : Finset ℤ), (∀ n, n ∉ s → IsZero (E.X n)) ∧
      Nonempty (HomotopyEquiv V ((F.mapHomologicalComplex (.up ℤ)).obj E)) := by
  have hD : CochainComplex.bounded A dom.model :=
    (CochainComplex.bounded_iff_exists_finset_isZero_X A _).2 ⟨_, dom.isZeroOutside⟩
  obtain ⟨E, ⟨e⟩⟩ := (F.mapHomotopyCategoryBounded ⋙ HomotopyCategory.Bounded.ι U).essImage
    |>.prop_of_retract dom.retract
      ⟨HomotopyCategory.Bounded.mk _ hD, ⟨F.mapHomotopyCategoryBoundedCompι.app _⟩⟩
  obtain ⟨E, rfl⟩ := HomotopyCategory.Bounded.quotient_obj_surjective E
  obtain ⟨s, hs⟩ := (CochainComplex.bounded_iff_exists_finset_isZero_X A _).1 E.property
  exact ⟨E.obj, s, hs, ⟨_root_.HomotopyCategory.homotopyEquivOfIso
    (e.symm ≪≫ (HomotopyCategory.Bounded.ι U).mapIso
      (F.mapHomotopyCategoryBoundedQuotientObjIso E) ≪≫
        eqToIso (HomotopyCategory.Bounded.quotient_obj_obj U _))⟩⟩

/-- **Ranicki's theorem on finitely dominated complexes.** Let `F : A ⥤ U` be a fully faithful
additive functor, where `A` has binary biproducts. A complex over `U` finitely dominated along `F`
is homotopy equivalent, over the idempotent completion of `U`, to the image of a complex over the
idempotent completion of `A` with finitely many nonzero terms. -/
theorem rectification (dom : FiniteChainDomination F V) :
    ∃ (E : CochainComplex (Karoubi A) ℤ) (s : Finset ℤ), (∀ n, n ∉ s → IsZero (E.X n)) ∧
      Nonempty (HomotopyEquiv (((toKaroubi U).mapHomologicalComplex (.up ℤ)).obj V)
        ((((functorExtension₂ A U).obj F).mapHomologicalComplex (.up ℤ)).obj E)) := by
  have hF := (Functor.FullyFaithful.ofFullyFaithful F).functorExtension₂
  have := hF.full
  have := hF.faithful
  exact exists_homotopyEquiv_of_isIdempotentComplete
    (dom.map ((functorExtension₂CompWhiskeringLeftToKaroubiIso A U).app F).symm)

end FiniteDomination

end TauCeti
