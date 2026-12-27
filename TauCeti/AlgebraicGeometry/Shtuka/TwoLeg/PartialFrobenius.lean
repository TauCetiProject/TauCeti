/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.TwoLeg.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Bicartesian

/-!
# Partial Frobenius functors for two-leg shtukas

Let `S` be a scheme over the finite field `k` with Frobenius `Frob_S`, and let `X` be separated over
`k`. A two-leg shtuka is a diagram `E₀ ⟶ E₁ ⟵ E₂ ≅ E₀^τ` of vector bundles on `S × X`, where
`E^τ = (Frob_S × id_X)^* E` is the Frobenius twist. The first map is a modification at the pole and
the second one at the zero. When the relevant legs are disjoint, one of the two modifications can be
moved past the other. Starting the shtuka one modification later then replaces a single leg by its
image under Frobenius. This gives two functors, the _partial Frobenius_ functors.

* If the pole and the zero are disjoint, then the intersection `E₀ ∩ E₂` inside `E₁` is a vector
  bundle, and `E₀ ∩ E₂ ⟶ E₂ ⟵ (E₀ ∩ E₂)^τ` is a shtuka with the same pole, whose zero is
  `Frob_S ≫ zero` (`TauCeti.AlgebraicGeometry.TwoLegShtuka.partialFrobeniusZero`).
* If `Frob_S ≫ pole` and the zero are disjoint, then the amalgamated sum `A` of `E₁` and `E₁^τ` over
  `E₂` is a vector bundle, and `E₁ ⟶ A ⟵ E₁^τ` is a shtuka with the same zero, whose pole is
  `Frob_S ≫ pole` (`TauCeti.AlgebraicGeometry.TwoLegShtuka.partialFrobeniusPole`).

In either order, the composite of the two is the base change along `Frob_S`, that is, the total
Frobenius. In particular the two partial Frobenius functors commute, up to canonical isomorphism.

Disjointness is what makes the two modifications interchangeable: if the graphs of the legs meet,
for instance if `E₀ = E₂` inside `E₁`, the square formed by the intersection need not be a pushout.
To iterate the partial Frobenius functors, the graphs of the Frobenius translates of the two legs
that occur have to be disjoint.

## Main declarations

* `TauCeti.AlgebraicGeometry.TwoLegShtuka.intersection`,
  `TauCeti.AlgebraicGeometry.TwoLegShtuka.amalgam`: the two auxiliary vector bundles.
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.partialFrobeniusZero`,
  `TauCeti.AlgebraicGeometry.TwoLegShtuka.partialFrobeniusPole`: the partial Frobenius functors.
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.amalgamPartialFrobeniusZeroIso`,
  `TauCeti.AlgebraicGeometry.TwoLegShtuka.intersectionPartialFrobeniusPoleIso`: the auxiliary bundle
  of one functor on the image of the other.
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.partialFrobeniusZeroCompPoleIso`,
  `TauCeti.AlgebraicGeometry.TwoLegShtuka.partialFrobeniusPoleCompZeroIso`: their composites are the
  base change along the Frobenius of `S`.
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.partialFrobeniusCommIso`: they commute.

## References

* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Chapter I.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), for the partial Frobenius morphisms of moduli of shtukas.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.TwoLegShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (frobeniusTwist frobeniusTwistIso frobeniusBaseChangeIso
  isElementaryModification_frobeniusTwist_map
  map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app_assoc)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsSeparated f] {S : Over (Spec (.of k))}
  {ha : Nat.card k = p ^ a} {r : ℕ} {pole zero pole' zero' : S ⟶ Over.mk f}

/-! ### The intersection of `E₀` and `E₂` -/

section Intersection

variable (E : TwoLegShtuka ha pole zero r) {E' E'' : TwoLegShtuka ha pole zero r}
  (h : Disjoint (Set.range (graphSection pole)) (Set.range (graphSection zero)))

/-- The intersection `E₀ ∩ E₂` of the two subsheaves `E₀` and `E₂` of `E₁`, that is, the fibre
product of the two modifications of a shtuka. It is a vector bundle when the pole and the zero are
disjoint. -/
def intersection : FiniteLocallyFreeSheaf (pullback S.hom f) where
  obj := pullback E.map₀₁.hom E.map₂₁.hom
  property := Scheme.Modules.isFiniteLocallyFree_of_isPullback_of_isElementaryModification
    (IsPullback.of_hasPullback E.map₀₁.hom E.map₂₁.hom) E.isElementaryModification_map₀₁
    E.isElementaryModification_map₂₁ (disjoint_closure_range_graphSection h)

/-- The inclusion `E₀ ∩ E₂ ⟶ E₀`. -/
def intersectionFst : E.intersection h ⟶ E.E₀ :=
  ObjectProperty.homMk (pullback.fst E.map₀₁.hom E.map₂₁.hom)

/-- The inclusion `E₀ ∩ E₂ ⟶ E₂`. -/
def intersectionSnd : E.intersection h ⟶ E.E₂ :=
  ObjectProperty.homMk (pullback.snd E.map₀₁.hom E.map₂₁.hom)

/-- The square formed by the intersection `E₀ ∩ E₂` and the two modifications is bicartesian in the
category of all modules. -/
theorem bicartesianSq_intersection_hom :
    BicartesianSq (E.intersectionFst h).hom (E.intersectionSnd h).hom E.map₀₁.hom E.map₂₁.hom :=
  E.isElementaryModification_map₀₁.bicartesianSq_of_isPullback E.isElementaryModification_map₂₁
    (disjoint_closure_range_graphSection h) (IsPullback.of_hasPullback _ _)

/-- The square formed by the intersection `E₀ ∩ E₂` and the two modifications is bicartesian. -/
theorem bicartesianSq_intersection :
    BicartesianSq (E.intersectionFst h) (E.intersectionSnd h) E.map₀₁ E.map₂₁ :=
  FiniteLocallyFreeSheaf.bicartesianSq_of_bicartesianSq_hom (E.bicartesianSq_intersection_hom h)

/-- The intersection `E₀ ∩ E₂` has the rank of the shtuka. -/
@[simp]
theorem rank_intersection (z : ↥(pullback S.hom f)) : (E.intersection h).rank z = r := by
  simpa using FiniteLocallyFreeSheaf.rank_apply_add_rank_apply_of_bicartesianSq_hom
    (E.bicartesianSq_intersection_hom h) z

/-- The inclusion `E₀ ∩ E₂ ⟶ E₀` is a modification at the zero. -/
theorem isElementaryModification_intersectionFst :
    (E.intersectionFst h).hom.IsElementaryModification (graphSection zero) :=
  (Scheme.Modules.Hom.isElementaryModification_iff_of_bicartesianSq
    (E.bicartesianSq_intersection_hom h)).2 E.isElementaryModification_map₂₁

/-- The inclusion `E₀ ∩ E₂ ⟶ E₂` is a modification at the pole. -/
theorem isElementaryModification_intersectionSnd :
    (E.intersectionSnd h).hom.IsElementaryModification (graphSection pole) :=
  (Scheme.Modules.Hom.isElementaryModification_iff_of_bicartesianSq
    (E.bicartesianSq_intersection_hom h).flip).2 E.isElementaryModification_map₀₁

variable {E}

/-- The restriction of a morphism of shtukas to the intersections `E₀ ∩ E₂`. -/
def intersectionMap (φ : E ⟶ E') : E.intersection h ⟶ E'.intersection h :=
  (E'.bicartesianSq_intersection h).toIsPullback.lift (E.intersectionFst h ≫ φ.hom₀)
    (E.intersectionSnd h ≫ φ.hom₂) (by
      rw [Category.assoc, Category.assoc, ← φ.map₀₁_comm, ← φ.map₂₁_comm,
        (E.bicartesianSq_intersection h).w_assoc])

@[reassoc (attr := simp)]
theorem intersectionMap_intersectionFst (φ : E ⟶ E') :
    intersectionMap h φ ≫ E'.intersectionFst h = E.intersectionFst h ≫ φ.hom₀ :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem intersectionMap_intersectionSnd (φ : E ⟶ E') :
    intersectionMap h φ ≫ E'.intersectionSnd h = E.intersectionSnd h ≫ φ.hom₂ :=
  IsPullback.lift_snd _ _ _ _

variable (E) in
@[simp]
theorem intersectionMap_id : intersectionMap h (𝟙 E) = 𝟙 _ :=
  (E.bicartesianSq_intersection h).toIsPullback.hom_ext (by simp) (by simp)

@[reassoc (attr := simp)]
theorem intersectionMap_comp (φ : E ⟶ E') (ψ : E' ⟶ E'') :
    intersectionMap h (φ ≫ ψ) = intersectionMap h φ ≫ intersectionMap h ψ :=
  (E''.bicartesianSq_intersection h).toIsPullback.hom_ext (by simp) (by simp)

end Intersection

/-! ### The amalgamated sum of `E₁` and its Frobenius twist -/

section Amalgam

variable (E : TwoLegShtuka ha pole zero r) {E' E'' : TwoLegShtuka ha pole zero r}

/-- The Frobenius twist of the modification `E₀ ⟶ E₁` at the pole, as a map
`E₂ ≅ E₀^τ ⟶ E₁^τ`. -/
def twistMap₀₁ : E.E₂ ⟶ (frobeniusTwist f S ha).obj E.E₁ :=
  E.frobeniusIso.inv ≫ (frobeniusTwist f S ha).map E.map₀₁

omit [IsSeparated f] in
@[reassoc (attr := simp)]
theorem frobeniusIso_hom_twistMap₀₁ :
    E.frobeniusIso.hom ≫ E.twistMap₀₁ = (frobeniusTwist f S ha).map E.map₀₁ :=
  E.frobeniusIso.hom_inv_id_assoc _

variable {E} in
omit [IsSeparated f] in
/-- The map `twistMap₀₁` is natural in the shtuka. -/
@[reassoc]
theorem twistMap₀₁_naturality (φ : E ⟶ E') :
    E.twistMap₀₁ ≫ (frobeniusTwist f S ha).map φ.hom₁ = φ.hom₂ ≫ E'.twistMap₀₁ := by
  rw [← cancel_epi E.frobeniusIso.hom, frobeniusIso_hom_twistMap₀₁_assoc, φ.frobeniusIso_comm_assoc,
    frobeniusIso_hom_twistMap₀₁, ← Functor.map_comp, ← Functor.map_comp, φ.map₀₁_comm]

/-- The map `E₂ ⟶ E₁^τ` is a modification at the image `pole'` of the pole under Frobenius. -/
theorem isElementaryModification_twistMap₀₁ (hp : qPowerFrobeniusOver k a ha S ≫ pole = pole') :
    E.twistMap₀₁.hom.IsElementaryModification (graphSection pole') :=
  (Scheme.Modules.Hom.isElementaryModification_hom_iff_of_iso E.frobeniusIso (Iso.refl _)
    (by simp)).1 (isElementaryModification_frobeniusTwist_map E.isElementaryModification_map₀₁ hp)

variable (hp : qPowerFrobeniusOver k a ha S ≫ pole = pole')
  (h : Disjoint (Set.range (graphSection pole')) (Set.range (graphSection zero)))

/-- The amalgamated sum of `E₁` and its Frobenius twist `E₁^τ` over `E₂`, that is, the pushout of
the modification `E₂ ⟶ E₁` at the zero and the twist `E₂ ⟶ E₁^τ` of the modification at the pole.
It is a vector bundle when the zero is disjoint from the image `pole'` of the pole under
Frobenius. -/
def amalgam : FiniteLocallyFreeSheaf (pullback S.hom f) where
  obj := pushout E.map₂₁.hom E.twistMap₀₁.hom
  property := Scheme.Modules.isFiniteLocallyFree_of_isPushout_of_isElementaryModification
    (IsPushout.of_hasPushout E.map₂₁.hom E.twistMap₀₁.hom) E.isElementaryModification_map₂₁
    (E.isElementaryModification_twistMap₀₁ hp) (disjoint_closure_range_graphSection h.symm)

/-- The inclusion of `E₁` in the amalgamated sum of `E₁` and `E₁^τ`. -/
def amalgamInl : E.E₁ ⟶ E.amalgam hp h :=
  ObjectProperty.homMk (pushout.inl E.map₂₁.hom E.twistMap₀₁.hom)

/-- The inclusion of `E₁^τ` in the amalgamated sum of `E₁` and `E₁^τ`. -/
def amalgamInr : (frobeniusTwist f S ha).obj E.E₁ ⟶ E.amalgam hp h :=
  ObjectProperty.homMk (pushout.inr E.map₂₁.hom E.twistMap₀₁.hom)

/-- The square defining the amalgamated sum of `E₁` and `E₁^τ` is bicartesian in the category of all
modules. -/
theorem bicartesianSq_amalgam_hom :
    BicartesianSq E.map₂₁.hom E.twistMap₀₁.hom (E.amalgamInl hp h).hom (E.amalgamInr hp h).hom :=
  (ExactStructure.abelian _).bicartesianSq_of_isPushout_of_isInflation
    ((ExactStructure.abelian_isInflation_iff _).2 E.isElementaryModification_map₂₁.mono)
    (IsPushout.of_hasPushout _ _)

/-- The square defining the amalgamated sum of `E₁` and `E₁^τ` is bicartesian. -/
theorem bicartesianSq_amalgam :
    BicartesianSq E.map₂₁ E.twistMap₀₁ (E.amalgamInl hp h) (E.amalgamInr hp h) :=
  FiniteLocallyFreeSheaf.bicartesianSq_of_bicartesianSq_hom (E.bicartesianSq_amalgam_hom hp h)

/-- The amalgamated sum of `E₁` and `E₁^τ` has the rank of the shtuka. -/
@[simp]
theorem rank_amalgam (z : ↥(pullback S.hom f)) : (E.amalgam hp h).rank z = r := by
  simpa [FiniteLocallyFreeSheaf.rank_pullback_apply] using
    FiniteLocallyFreeSheaf.rank_apply_add_rank_apply_of_bicartesianSq_hom
      (E.bicartesianSq_amalgam_hom hp h) z

/-- The inclusion of `E₁` in the amalgamated sum is a modification at the image `pole'` of the pole
under Frobenius. -/
theorem isElementaryModification_amalgamInl :
    (E.amalgamInl hp h).hom.IsElementaryModification (graphSection pole') :=
  (Scheme.Modules.Hom.isElementaryModification_iff_of_bicartesianSq
    (E.bicartesianSq_amalgam_hom hp h).flip).1 (E.isElementaryModification_twistMap₀₁ hp)

/-- The inclusion of `E₁^τ` in the amalgamated sum is a modification at the zero. -/
theorem isElementaryModification_amalgamInr :
    (E.amalgamInr hp h).hom.IsElementaryModification (graphSection zero) :=
  (Scheme.Modules.Hom.isElementaryModification_iff_of_bicartesianSq
    (E.bicartesianSq_amalgam_hom hp h)).1 E.isElementaryModification_map₂₁

variable {E}

/-- The map of the amalgamated sums of `E₁` and `E₁^τ` induced by a morphism of shtukas. -/
def amalgamMap (φ : E ⟶ E') : E.amalgam hp h ⟶ E'.amalgam hp h :=
  (E.bicartesianSq_amalgam hp h).toIsPushout.desc (φ.hom₁ ≫ E'.amalgamInl hp h)
    ((frobeniusTwist f S ha).map φ.hom₁ ≫ E'.amalgamInr hp h) (by
      rw [φ.map₂₁_comm_assoc, twistMap₀₁_naturality_assoc, (E'.bicartesianSq_amalgam hp h).w])

@[reassoc (attr := simp)]
theorem amalgamInl_amalgamMap (φ : E ⟶ E') :
    E.amalgamInl hp h ≫ amalgamMap hp h φ = φ.hom₁ ≫ E'.amalgamInl hp h :=
  IsPushout.inl_desc _ _ _ _

@[reassoc (attr := simp)]
theorem amalgamInr_amalgamMap (φ : E ⟶ E') :
    E.amalgamInr hp h ≫ amalgamMap hp h φ =
      (frobeniusTwist f S ha).map φ.hom₁ ≫ E'.amalgamInr hp h :=
  IsPushout.inr_desc _ _ _ _

variable (E) in
@[simp]
theorem amalgamMap_id : amalgamMap hp h (𝟙 E) = 𝟙 _ :=
  (E.bicartesianSq_amalgam hp h).toIsPushout.hom_ext (by simp) (by simp)

@[reassoc (attr := simp)]
theorem amalgamMap_comp (φ : E ⟶ E') (ψ : E' ⟶ E'') :
    amalgamMap hp h (φ ≫ ψ) = amalgamMap hp h φ ≫ amalgamMap hp h ψ :=
  (E.bicartesianSq_amalgam hp h).toIsPushout.hom_ext (by simp) (by simp)

end Amalgam

/-! ### The two partial Frobenius functors -/

/-- **The partial Frobenius at the zero**, for shtukas whose pole and zero are disjoint. It sends
`E₀ ⟶ E₁ ⟵ E₂` to `E₀ ∩ E₂ ⟶ E₂ ⟵ (E₀ ∩ E₂)^τ`. The pole is unchanged and the zero is replaced by
`zero' = Frob_S ≫ zero`, given up to propositional equality. -/
@[expose, simps]
def partialFrobeniusZero (hz : qPowerFrobeniusOver k a ha S ≫ zero = zero')
    (h : Disjoint (Set.range (graphSection pole)) (Set.range (graphSection zero))) :
    TwoLegShtuka ha pole zero r ⥤ TwoLegShtuka ha pole zero' r where
  obj E :=
    { E₀ := E.intersection h
      E₁ := E.E₂
      E₂ := (frobeniusTwist f S ha).obj (E.intersection h)
      rank₀ := E.rank_intersection h
      rank₁ := E.rank₂
      map₀₁ := E.intersectionSnd h
      map₂₁ := (frobeniusTwist f S ha).map (E.intersectionFst h) ≫ E.frobeniusIso.hom
      frobeniusIso := Iso.refl _
      isElementaryModification_map₀₁ := E.isElementaryModification_intersectionSnd h
      isElementaryModification_map₂₁ :=
        (Scheme.Modules.Hom.isElementaryModification_hom_iff_of_iso (Iso.refl _) E.frobeniusIso
          (by simp)).1
          (isElementaryModification_frobeniusTwist_map
            (E.isElementaryModification_intersectionFst h) hz) }
  map φ :=
    { hom₀ := intersectionMap h φ
      hom₁ := φ.hom₂
      hom₂ := (frobeniusTwist f S ha).map (intersectionMap h φ)
      map₀₁_comm := (intersectionMap_intersectionSnd h φ).symm
      map₂₁_comm := by
        rw [Category.assoc, φ.frobeniusIso_comm, ← Functor.map_comp_assoc,
          ← Functor.map_comp_assoc, intersectionMap_intersectionFst]
      frobeniusIso_comm := by simp }
  map_id E := hom_ext (intersectionMap_id E h) rfl (by simp)
  map_comp φ ψ := hom_ext (intersectionMap_comp h φ ψ) rfl (by simp)

/-- **The partial Frobenius at the pole**, for shtukas whose zero is disjoint from
`pole' = Frob_S ≫ pole`, given up to propositional equality. It sends `E₀ ⟶ E₁ ⟵ E₂` to
`E₁ ⟶ A ⟵ E₁^τ`, where `A` is the amalgamated sum of `E₁` and `E₁^τ` over `E₂`. The zero is
unchanged and the pole is replaced by `pole'`. -/
@[expose, simps]
def partialFrobeniusPole (hp : qPowerFrobeniusOver k a ha S ≫ pole = pole')
    (h : Disjoint (Set.range (graphSection pole')) (Set.range (graphSection zero))) :
    TwoLegShtuka ha pole zero r ⥤ TwoLegShtuka ha pole' zero r where
  obj E :=
    { E₀ := E.E₁
      E₁ := E.amalgam hp h
      E₂ := (frobeniusTwist f S ha).obj E.E₁
      rank₀ := E.rank₁
      rank₁ := E.rank_amalgam hp h
      map₀₁ := E.amalgamInl hp h
      map₂₁ := E.amalgamInr hp h
      frobeniusIso := Iso.refl _
      isElementaryModification_map₀₁ := E.isElementaryModification_amalgamInl hp h
      isElementaryModification_map₂₁ := E.isElementaryModification_amalgamInr hp h }
  map φ :=
    { hom₀ := φ.hom₁
      hom₁ := amalgamMap hp h φ
      hom₂ := (frobeniusTwist f S ha).map φ.hom₁
      map₀₁_comm := amalgamInl_amalgamMap hp h φ
      map₂₁_comm := amalgamInr_amalgamMap hp h φ
      frobeniusIso_comm := by simp }
  map_id E := hom_ext rfl (amalgamMap_id E hp h) (by simp)
  map_comp φ ψ := hom_ext rfl (amalgamMap_comp hp h φ ψ) (by simp)

/-! ### The composites of the partial Frobenius functors -/

section Total

variable (E : TwoLegShtuka ha pole zero r)

/-- The isomorphism of `E₂` with the base change of `E₀` along the `q`-power Frobenius of `S`, given
by the Frobenius isomorphism of the shtuka. -/
def frobeniusBaseChangeE₀Iso :
    E.E₂ ≅ (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).obj
      E.E₀ :=
  E.frobeniusIso.symm ≪≫ (frobeniusTwistIso f S ha).app E.E₀

omit [IsSeparated f] in
@[reassoc (attr := simp)]
theorem frobeniusIso_hom_frobeniusBaseChangeE₀Iso_hom :
    E.frobeniusIso.hom ≫ E.frobeniusBaseChangeE₀Iso.hom = (frobeniusTwistIso f S ha).hom.app E.E₀ :=
  E.frobeniusIso.hom_inv_id_assoc _

omit [IsSeparated f] in
@[reassoc (attr := simp)]
theorem frobeniusTwistIso_inv_app_frobeniusIso_hom :
    (frobeniusTwistIso f S ha).inv.app E.E₀ ≫ E.frobeniusIso.hom =
      E.frobeniusBaseChangeE₀Iso.inv :=
  (rfl)

omit [IsSeparated f] in
/-- The isomorphism `frobeniusBaseChangeE₀Iso` identifies the base change of `E₀ ⟶ E₁` along the
Frobenius of `S` with `twistMap₀₁`. -/
@[reassoc]
theorem frobeniusBaseChangeE₀Iso_hom_map :
    E.frobeniusBaseChangeE₀Iso.hom ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          E.map₀₁ =
      E.twistMap₀₁ ≫ (frobeniusTwistIso f S ha).hom.app E.E₁ := by
  rw [← cancel_epi E.frobeniusIso.hom, frobeniusIso_hom_frobeniusBaseChangeE₀Iso_hom_assoc,
    frobeniusIso_hom_twistMap₀₁_assoc]
  exact ((frobeniusTwistIso f S ha).hom.naturality E.map₀₁).symm

omit [IsSeparated f] in
/-- The isomorphism `frobeniusBaseChangeE₀Iso` is compatible with the Frobenius isomorphisms of the
shtuka and of its base change along the Frobenius of `S`. -/
theorem map_frobeniusBaseChangeE₀Iso_hom_comp :
    (frobeniusTwist f S ha).map E.frobeniusBaseChangeE₀Iso.hom ≫
        (frobeniusBaseChangeIso f ha (qPowerFrobeniusOver k a ha S)).hom.app E.E₀ ≫
          (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
            E.frobeniusIso.hom =
      (frobeniusTwistIso f S ha).hom.app E.E₂ := by
  rw [← cancel_epi ((frobeniusTwist f S ha).map E.frobeniusIso.hom), ← Functor.map_comp_assoc,
    frobeniusIso_hom_frobeniusBaseChangeE₀Iso_hom,
    map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app_assoc]
  exact ((frobeniusTwistIso f S ha).hom.naturality E.frobeniusIso.hom).symm

variable (hp : qPowerFrobeniusOver k a ha S ≫ pole = pole')
  (hz : qPowerFrobeniusOver k a ha S ≫ zero = zero')

section ZeroPole

variable (h : Disjoint (Set.range (graphSection pole)) (Set.range (graphSection zero)))

@[simp]
theorem twistMap₀₁_partialFrobeniusZero_obj :
    ((partialFrobeniusZero hz h).obj E).twistMap₀₁ =
      (frobeniusTwist f S ha).map (E.intersectionSnd h) := by
  rw [twistMap₀₁]
  -- The Frobenius isomorphism of the new shtuka is `Iso.refl _` by definition.
  exact Category.id_comp _

/-- The Frobenius twist of the square formed by the intersection `E₀ ∩ E₂`, with `E₀^τ` replaced by
`E₂` and `E₁^τ` by the base change of `E₁` along the Frobenius of `S`. -/
private theorem isPushout_frobeniusTwist_map_intersection :
    IsPushout ((frobeniusTwist f S ha).map (E.intersectionFst h) ≫ E.frobeniusIso.hom)
      ((frobeniusTwist f S ha).map (E.intersectionSnd h))
      (E.twistMap₀₁ ≫ (frobeniusTwistIso f S ha).hom.app E.E₁)
      ((frobeniusTwist f S ha).map E.map₂₁ ≫ (frobeniusTwistIso f S ha).hom.app E.E₁) := by
  have sq := (FiniteLocallyFreeSheaf.bicartesianSq_of_bicartesianSq_hom
    (FiniteLocallyFreeSheaf.bicartesianSq_pullback_map_hom
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
      (E.bicartesianSq_intersection_hom h))).toIsPushout
  exact sq.of_iso (Iso.refl _) E.frobeniusIso (Iso.refl _) ((frobeniusTwistIso f S ha).app E.E₁)
    (by simp) (by simp) (by simp only [Iso.app_hom, frobeniusIso_hom_twistMap₀₁_assoc]) (by simp)

/-- The amalgamated sum of the partial Frobenius at the zero is the base change of `E₁` along the
Frobenius of `S`, that is, the bundle `E₁` of the base change of the shtuka. -/
def amalgamPartialFrobeniusZeroIso :
    ((partialFrobeniusZero hz h).obj E).amalgam hp
        (disjoint_range_graphSection_of_comp_eq _ hp hz h) ≅
      ((baseChange (qPowerFrobeniusOver k a ha S) hp hz).obj E).E₁ :=
  (bicartesianSq_amalgam _ hp _).toIsPushout.isoIsPushout _ _ (by
    rw [twistMap₀₁_partialFrobeniusZero_obj]
    -- `exact` unfolds `partialFrobeniusZero` on objects: its `E₁`, `E₂` and `map₂₁`.
    exact E.isPushout_frobeniusTwist_map_intersection h)

@[simp]
theorem amalgamInl_amalgamPartialFrobeniusZeroIso_hom :
    amalgamInl _ hp _ ≫ (E.amalgamPartialFrobeniusZeroIso hp hz h).hom =
      E.twistMap₀₁ ≫ (frobeniusTwistIso f S ha).hom.app E.E₁ :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

@[simp]
theorem amalgamInr_amalgamPartialFrobeniusZeroIso_hom :
    amalgamInr _ hp _ ≫ (E.amalgamPartialFrobeniusZeroIso hp hz h).hom =
      (frobeniusTwistIso f S ha).hom.app E.E₂ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          E.map₂₁ :=
  (IsPushout.inr_isoIsPushout_hom _ _ _ _).trans
    ((frobeniusTwistIso f S ha).hom.naturality E.map₂₁)

@[simp]
theorem twistMap₀₁_amalgamPartialFrobeniusZeroIso_inv :
    E.twistMap₀₁ ≫ (frobeniusTwistIso f S ha).hom.app E.E₁ ≫
        (E.amalgamPartialFrobeniusZeroIso hp hz h).inv =
      amalgamInl ((partialFrobeniusZero hz h).obj E) hp _ :=
  (Category.assoc _ _ _).symm.trans <|
    (Iso.comp_inv_eq _).2 (E.amalgamInl_amalgamPartialFrobeniusZeroIso_hom hp hz h).symm

@[simp]
theorem frobeniusTwistIso_hom_app_map_map₂₁_amalgamPartialFrobeniusZeroIso_inv :
    (frobeniusTwistIso f S ha).hom.app E.E₂ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          E.map₂₁ ≫ (E.amalgamPartialFrobeniusZeroIso hp hz h).inv =
      amalgamInr ((partialFrobeniusZero hz h).obj E) hp _ :=
  (Category.assoc _ _ _).symm.trans <|
    (Iso.comp_inv_eq _).2 (E.amalgamInr_amalgamPartialFrobeniusZeroIso_hom hp hz h).symm

/-! The reassociated forms are stated by hand. The objects in the four lemmas above agree only after
unfolding the functors, so the forms generated by `reassoc` are not fully reassociated. -/

@[simp]
theorem amalgamInl_amalgamPartialFrobeniusZeroIso_hom_assoc
    {F : FiniteLocallyFreeSheaf (pullback S.hom f)}
    (g : ((baseChange (qPowerFrobeniusOver k a ha S) hp hz).obj E).E₁ ⟶ F) :
    amalgamInl _ hp _ ≫ (E.amalgamPartialFrobeniusZeroIso hp hz h).hom ≫ g =
      E.twistMap₀₁ ≫ (frobeniusTwistIso f S ha).hom.app E.E₁ ≫ g :=
  (CommSq.mk (E.amalgamInl_amalgamPartialFrobeniusZeroIso_hom hp hz h)).w_assoc g

@[simp]
theorem amalgamInr_amalgamPartialFrobeniusZeroIso_hom_assoc
    {F : FiniteLocallyFreeSheaf (pullback S.hom f)}
    (g : ((baseChange (qPowerFrobeniusOver k a ha S) hp hz).obj E).E₁ ⟶ F) :
    amalgamInr _ hp _ ≫ (E.amalgamPartialFrobeniusZeroIso hp hz h).hom ≫ g =
      (frobeniusTwistIso f S ha).hom.app E.E₂ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          E.map₂₁ ≫ g :=
  (CommSq.mk (E.amalgamInr_amalgamPartialFrobeniusZeroIso_hom hp hz h)).w_assoc g

@[simp]
theorem twistMap₀₁_amalgamPartialFrobeniusZeroIso_inv_assoc
    {F : FiniteLocallyFreeSheaf (pullback S.hom f)}
    (g : ((partialFrobeniusZero hz h).obj E).amalgam hp _ ⟶ F) :
    E.twistMap₀₁ ≫ (frobeniusTwistIso f S ha).hom.app E.E₁ ≫
        (E.amalgamPartialFrobeniusZeroIso hp hz h).inv ≫ g =
      amalgamInl ((partialFrobeniusZero hz h).obj E) hp _ ≫ g :=
  (E.amalgamInl_amalgamPartialFrobeniusZeroIso_hom_assoc hp hz h _).symm.trans <|
    congrArg (amalgamInl _ hp _ ≫ ·) (Iso.hom_inv_id_assoc _ g)

@[simp]
theorem frobeniusTwistIso_hom_app_map_map₂₁_amalgamPartialFrobeniusZeroIso_inv_assoc
    {F : FiniteLocallyFreeSheaf (pullback S.hom f)}
    (g : ((partialFrobeniusZero hz h).obj E).amalgam hp _ ⟶ F) :
    (frobeniusTwistIso f S ha).hom.app E.E₂ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          E.map₂₁ ≫ (E.amalgamPartialFrobeniusZeroIso hp hz h).inv ≫ g =
      amalgamInr ((partialFrobeniusZero hz h).obj E) hp _ ≫ g :=
  (E.amalgamInr_amalgamPartialFrobeniusZeroIso_hom_assoc hp hz h _).symm.trans <|
    congrArg (amalgamInr _ hp _ ≫ ·) (Iso.hom_inv_id_assoc _ g)

/-- The isomorphism `amalgamPartialFrobeniusZeroIso` is natural in the shtuka. -/
@[reassoc]
theorem amalgamPartialFrobeniusZeroIso_hom_naturality {E E' : TwoLegShtuka ha pole zero r}
    (φ : E ⟶ E') :
    amalgamMap hp _ ((partialFrobeniusZero hz h).map φ) ≫
        (E'.amalgamPartialFrobeniusZeroIso hp hz h).hom =
      (E.amalgamPartialFrobeniusZeroIso hp hz h).hom ≫
        ((baseChange (qPowerFrobeniusOver k a ha S) hp hz).map φ).hom₁ := by
  -- The two identities are stated on the bundles of `E` and `E'`. The final `exact`s unfold
  -- `partialFrobeniusZero` and `baseChange` on objects, in the types of the morphisms.
  have h₁ : φ.hom₂ ≫ E'.twistMap₀₁ ≫ (frobeniusTwistIso f S ha).hom.app E'.E₁ =
      E.twistMap₀₁ ≫ (frobeniusTwistIso f S ha).hom.app E.E₁ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          φ.hom₁ := by
    rw [← (frobeniusTwistIso f S ha).hom.naturality, twistMap₀₁_naturality_assoc]
  have h₂ : (frobeniusTwist f S ha).map φ.hom₂ ≫ (frobeniusTwistIso f S ha).hom.app E'.E₂ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          E'.map₂₁ =
      (frobeniusTwistIso f S ha).hom.app E.E₂ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          E.map₂₁ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          φ.hom₁ := by
    rw [(frobeniusTwistIso f S ha).hom.naturality_assoc, ← Functor.map_comp, ← Functor.map_comp,
      φ.map₂₁_comm]
  apply (bicartesianSq_amalgam _ hp _).toIsPushout.hom_ext
  · rw [amalgamInl_amalgamMap_assoc, amalgamInl_amalgamPartialFrobeniusZeroIso_hom,
      amalgamInl_amalgamPartialFrobeniusZeroIso_hom_assoc]
    exact h₁
  · rw [amalgamInr_amalgamMap_assoc, amalgamInr_amalgamPartialFrobeniusZeroIso_hom,
      amalgamInr_amalgamPartialFrobeniusZeroIso_hom_assoc]
    exact h₂

/-- The partial Frobenius at the zero followed by the one at the pole is the total Frobenius, the
base change along the `q`-power Frobenius of `S`. -/
def partialFrobeniusZeroCompPoleIso :
    partialFrobeniusZero (r := r) hz h ⋙ partialFrobeniusPole hp
        (disjoint_range_graphSection_of_comp_eq _ hp hz h) ≅
      baseChange (qPowerFrobeniusOver k a ha S) hp hz :=
  -- The compatibilities fit `isoMk` after unfolding the partial Frobenius functors and `baseChange`
  -- on objects. The identity removed by `id_comp` is the Frobenius isomorphism `Iso.refl _` of a
  -- shtuka in the image of `partialFrobeniusPole`.
  NatIso.ofComponents (fun E ↦ isoMk E.frobeniusBaseChangeE₀Iso
      (E.amalgamPartialFrobeniusZeroIso hp hz h) ((frobeniusTwistIso f S ha).app E.E₂)
      ((E.amalgamInl_amalgamPartialFrobeniusZeroIso_hom hp hz h).trans
        E.frobeniusBaseChangeE₀Iso_hom_map.symm)
      (E.amalgamInr_amalgamPartialFrobeniusZeroIso_hom hp hz h)
      ((Category.id_comp _).trans E.map_frobeniusBaseChangeE₀Iso_hom_comp.symm))
    fun φ ↦ hom_ext_of_hom₁ (amalgamPartialFrobeniusZeroIso_hom_naturality hp hz h φ)

section

/-! On `E₀` and `E₂` the components of `partialFrobeniusZeroCompPoleIso` are the comparisons of the
Frobenius twist with base change. On `E₁` it is `amalgamPartialFrobeniusZeroIso`, which is
determined by its restrictions to the two summands of the amalgamated sum. -/

@[simp]
theorem partialFrobeniusZeroCompPoleIso_hom_app_hom₀ :
    ((partialFrobeniusZeroCompPoleIso hp hz h).hom.app E).hom₀ = E.frobeniusBaseChangeE₀Iso.hom :=
  (rfl)

@[simp]
theorem partialFrobeniusZeroCompPoleIso_hom_app_hom₁ :
    ((partialFrobeniusZeroCompPoleIso hp hz h).hom.app E).hom₁ =
      (E.amalgamPartialFrobeniusZeroIso hp hz h).hom :=
  (rfl)

@[simp]
theorem partialFrobeniusZeroCompPoleIso_hom_app_hom₂ :
    ((partialFrobeniusZeroCompPoleIso hp hz h).hom.app E).hom₂ =
      (frobeniusTwistIso f S ha).hom.app E.E₂ :=
  (rfl)

@[simp]
theorem partialFrobeniusZeroCompPoleIso_inv_app_hom₀ :
    ((partialFrobeniusZeroCompPoleIso hp hz h).inv.app E).hom₀ = E.frobeniusBaseChangeE₀Iso.inv :=
  (rfl)

@[simp]
theorem partialFrobeniusZeroCompPoleIso_inv_app_hom₁ :
    ((partialFrobeniusZeroCompPoleIso hp hz h).inv.app E).hom₁ =
      (E.amalgamPartialFrobeniusZeroIso hp hz h).inv :=
  (rfl)

@[simp]
theorem partialFrobeniusZeroCompPoleIso_inv_app_hom₂ :
    ((partialFrobeniusZeroCompPoleIso hp hz h).inv.app E).hom₂ =
      (frobeniusTwistIso f S ha).inv.app E.E₂ :=
  (rfl)

end

end ZeroPole

section PoleZero

variable (h : Disjoint (Set.range (graphSection pole')) (Set.range (graphSection zero)))

@[simp]
theorem twistMap₀₁_partialFrobeniusPole_obj :
    ((partialFrobeniusPole hp h).obj E).twistMap₀₁ =
      (frobeniusTwist f S ha).map (E.amalgamInl hp h) := by
  rw [twistMap₀₁]
  -- The Frobenius isomorphism of the new shtuka is `Iso.refl _` by definition.
  exact Category.id_comp _

/-- The intersection of `E₁` and `E₁^τ` inside their amalgamated sum over `E₂` is `E₂`. -/
def intersectionPartialFrobeniusPoleIso :
    ((partialFrobeniusPole hp h).obj E).intersection h ≅ E.E₂ :=
  -- The square of the amalgamated sum of `E` fits after unfolding `partialFrobeniusPole` on
  -- objects: its `E₀`, `E₁`, `E₂`, `map₀₁` and `map₂₁`. The four lemmas on `intersectionFst` and
  -- `intersectionSnd` below use the same unfolding.
  (bicartesianSq_intersection _ h).toIsPullback.isoIsPullback _ _
    (E.bicartesianSq_amalgam hp h).toIsPullback

@[reassoc (attr := simp)]
theorem intersectionPartialFrobeniusPoleIso_hom_map₂₁ :
    (E.intersectionPartialFrobeniusPoleIso hp h).hom ≫ E.map₂₁ =
      ((partialFrobeniusPole hp h).obj E).intersectionFst h :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)]
theorem intersectionPartialFrobeniusPoleIso_hom_twistMap₀₁ :
    (E.intersectionPartialFrobeniusPoleIso hp h).hom ≫ E.twistMap₀₁ =
      ((partialFrobeniusPole hp h).obj E).intersectionSnd h :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The isomorphism `intersectionPartialFrobeniusPoleIso` is natural in the shtuka. -/
@[reassoc]
theorem intersectionPartialFrobeniusPoleIso_hom_naturality {E E' : TwoLegShtuka ha pole zero r}
    (φ : E ⟶ E') :
    intersectionMap h ((partialFrobeniusPole hp h).map φ) ≫
        (E'.intersectionPartialFrobeniusPoleIso hp h).hom =
      (E.intersectionPartialFrobeniusPoleIso hp h).hom ≫ φ.hom₂ := by
  rw [← cancel_mono E'.map₂₁, Category.assoc, Category.assoc, ← φ.map₂₁_comm,
    intersectionPartialFrobeniusPoleIso_hom_map₂₁,
    intersectionPartialFrobeniusPoleIso_hom_map₂₁_assoc]
  -- `exact` unfolds `partialFrobeniusPole` on objects and morphisms: its `E₀` and `hom₀`.
  exact intersectionMap_intersectionFst h _

private theorem intersectionSnd_partialFrobeniusPole_comp :
    ((partialFrobeniusPole hp h).obj E).intersectionSnd h ≫
        (frobeniusTwistIso f S ha).hom.app E.E₁ =
      ((E.intersectionPartialFrobeniusPoleIso hp h).hom ≫ E.frobeniusBaseChangeE₀Iso.hom) ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          E.map₀₁ := by
  rw [Category.assoc, frobeniusBaseChangeE₀Iso_hom_map]
  -- `exact` unfolds `partialFrobeniusPole` on objects, in the types of the morphisms.
  exact (E.intersectionPartialFrobeniusPoleIso_hom_twistMap₀₁_assoc hp h _).symm

private theorem map_intersectionFst_partialFrobeniusPole_comp :
    ((frobeniusTwist f S ha).map (((partialFrobeniusPole hp h).obj E).intersectionFst h) ≫
        ((partialFrobeniusPole hp h).obj E).frobeniusIso.hom) ≫
        (frobeniusTwistIso f S ha).hom.app E.E₁ =
      ((frobeniusTwist f S ha).map (E.intersectionPartialFrobeniusPoleIso hp h).hom ≫
          (frobeniusTwistIso f S ha).hom.app E.E₂) ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
          E.map₂₁ := by
  rw [Category.assoc _ _ ((FiniteLocallyFreeSheaf.pullback _).map _),
    ← (frobeniusTwistIso f S ha).hom.naturality, ← Functor.map_comp_assoc]
  -- Both steps unfold `partialFrobeniusPole` on objects. The Frobenius isomorphism of the new
  -- shtuka is `Iso.refl _` by definition.
  refine (congrArg (· ≫ (frobeniusTwistIso f S ha).hom.app E.E₁) (Category.comp_id _)).trans ?_
  exact congrArg (fun g ↦ (frobeniusTwist f S ha).map g ≫ (frobeniusTwistIso f S ha).hom.app E.E₁)
    (E.intersectionPartialFrobeniusPoleIso_hom_map₂₁ hp h).symm

private theorem map_intersectionPartialFrobeniusPoleIso_hom_comp :
    (frobeniusTwist f S ha).map (E.intersectionPartialFrobeniusPoleIso hp h).hom ≫
        (frobeniusTwistIso f S ha).hom.app E.E₂ =
      (frobeniusTwist f S ha).map
          ((E.intersectionPartialFrobeniusPoleIso hp h).hom ≫ E.frobeniusBaseChangeE₀Iso.hom) ≫
        (frobeniusBaseChangeIso f ha (qPowerFrobeniusOver k a ha S)).hom.app E.E₀ ≫
          (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
            E.frobeniusIso.hom := by
  rw [Functor.map_comp_assoc, map_frobeniusBaseChangeE₀Iso_hom_comp]

@[reassoc (attr := simp)]
theorem intersectionPartialFrobeniusPoleIso_inv_intersectionFst :
    (E.intersectionPartialFrobeniusPoleIso hp h).inv ≫
      ((partialFrobeniusPole hp h).obj E).intersectionFst h = E.map₂₁ :=
  IsPullback.isoIsPullback_inv_fst _ _ _ _

@[reassoc (attr := simp)]
theorem intersectionPartialFrobeniusPoleIso_inv_intersectionSnd :
    (E.intersectionPartialFrobeniusPoleIso hp h).inv ≫
      ((partialFrobeniusPole hp h).obj E).intersectionSnd h = E.twistMap₀₁ :=
  IsPullback.isoIsPullback_inv_snd _ _ _ _

/-- The partial Frobenius at the pole followed by the one at the zero is the total Frobenius, the
base change along the `q`-power Frobenius of `S`. -/
def partialFrobeniusPoleCompZeroIso :
    partialFrobeniusPole (r := r) hp h ⋙ partialFrobeniusZero hz h ≅
      baseChange (qPowerFrobeniusOver k a ha S) hp hz :=
  -- The compatibilities fit `isoMk` after unfolding the partial Frobenius functors and `baseChange`
  -- on objects. The identity removed by `id_comp` is the Frobenius isomorphism `Iso.refl _` of a
  -- shtuka in the image of `partialFrobeniusZero`.
  NatIso.ofComponents (fun E ↦ isoMk
      (E.intersectionPartialFrobeniusPoleIso hp h ≪≫ E.frobeniusBaseChangeE₀Iso)
      ((frobeniusTwistIso f S ha).app E.E₁)
      ((frobeniusTwist f S ha).mapIso (E.intersectionPartialFrobeniusPoleIso hp h) ≪≫
        (frobeniusTwistIso f S ha).app E.E₂)
      (E.intersectionSnd_partialFrobeniusPole_comp hp h)
      (E.map_intersectionFst_partialFrobeniusPole_comp hp h)
      ((Category.id_comp _).trans <|
        E.map_intersectionPartialFrobeniusPoleIso_hom_comp hp h))
    fun φ ↦ hom_ext_of_hom₁ ((frobeniusTwistIso f S ha).hom.naturality φ.hom₁)

section

/-! The components of `partialFrobeniusPoleCompZeroIso` are the comparisons of the Frobenius twist
with base change, after `E₂` is identified with the intersection of `E₁` and `E₁^τ`. -/

@[simp]
theorem partialFrobeniusPoleCompZeroIso_hom_app_hom₀ :
    ((partialFrobeniusPoleCompZeroIso hp hz h).hom.app E).hom₀ =
      (E.intersectionPartialFrobeniusPoleIso hp h).hom ≫ E.frobeniusBaseChangeE₀Iso.hom :=
  (rfl)

@[simp]
theorem partialFrobeniusPoleCompZeroIso_hom_app_hom₁ :
    ((partialFrobeniusPoleCompZeroIso hp hz h).hom.app E).hom₁ =
      (frobeniusTwistIso f S ha).hom.app E.E₁ :=
  (rfl)

@[simp]
theorem partialFrobeniusPoleCompZeroIso_hom_app_hom₂ :
    ((partialFrobeniusPoleCompZeroIso hp hz h).hom.app E).hom₂ =
      (frobeniusTwist f S ha).map (E.intersectionPartialFrobeniusPoleIso hp h).hom ≫
        (frobeniusTwistIso f S ha).hom.app E.E₂ :=
  (rfl)

@[simp]
theorem partialFrobeniusPoleCompZeroIso_inv_app_hom₀ :
    ((partialFrobeniusPoleCompZeroIso hp hz h).inv.app E).hom₀ =
      E.frobeniusBaseChangeE₀Iso.inv ≫ (E.intersectionPartialFrobeniusPoleIso hp h).inv :=
  (rfl)

@[simp]
theorem partialFrobeniusPoleCompZeroIso_inv_app_hom₁ :
    ((partialFrobeniusPoleCompZeroIso hp hz h).inv.app E).hom₁ =
      (frobeniusTwistIso f S ha).inv.app E.E₁ :=
  (rfl)

@[simp]
theorem partialFrobeniusPoleCompZeroIso_inv_app_hom₂ :
    ((partialFrobeniusPoleCompZeroIso hp hz h).inv.app E).hom₂ =
      (frobeniusTwistIso f S ha).inv.app E.E₂ ≫
        (frobeniusTwist f S ha).map (E.intersectionPartialFrobeniusPoleIso hp h).inv :=
  (rfl)

end

end PoleZero

section Comm

variable (h : Disjoint (Set.range (graphSection pole)) (Set.range (graphSection zero)))
  (h' : Disjoint (Set.range (graphSection pole')) (Set.range (graphSection zero)))

/-- **The two partial Frobenius functors commute**, up to the isomorphism that identifies both
composites with the total Frobenius. -/
def partialFrobeniusCommIso :
    partialFrobeniusZero (r := r) hz h ⋙ partialFrobeniusPole hp
        (disjoint_range_graphSection_of_comp_eq _ hp hz h) ≅
      partialFrobeniusPole hp h' ⋙ partialFrobeniusZero hz h' :=
  partialFrobeniusZeroCompPoleIso hp hz h ≪≫ (partialFrobeniusPoleCompZeroIso hp hz h').symm

@[reassoc (attr := simp)]
theorem partialFrobeniusCommIso_hom_partialFrobeniusPoleCompZeroIso_hom :
    (partialFrobeniusCommIso (r := r) hp hz h h').hom ≫
        (partialFrobeniusPoleCompZeroIso hp hz h').hom =
      (partialFrobeniusZeroCompPoleIso hp hz h).hom := by
  simp [partialFrobeniusCommIso]

@[reassoc (attr := simp)]
theorem partialFrobeniusCommIso_inv_partialFrobeniusZeroCompPoleIso_hom :
    (partialFrobeniusCommIso (r := r) hp hz h h').inv ≫
        (partialFrobeniusZeroCompPoleIso hp hz h).hom =
      (partialFrobeniusPoleCompZeroIso hp hz h').hom := by
  simp [partialFrobeniusCommIso]

end Comm

end Total

end

end TauCeti.AlgebraicGeometry.TwoLegShtuka
