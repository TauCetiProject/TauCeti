/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.ShortExact
import TauCeti.AlgebraicGeometry.GroupScheme.OpenSubgroup
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.ConnectedComponents
import TauCeti.AlgebraicGeometry.Morphisms.Integral.Henselian
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic

/-!
# The connected–étale sequence

Let `R` be a henselian local ring and `G` a finite locally free commutative group scheme over `R`.
The connected component `G⁰` of `G` containing the closed point of the unit section is an open and
closed subgroup scheme, finite locally free over `R`
(`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.identityComponent`), and the quotient `G^ét`
of `G` by `G⁰` is étale (`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.etaleQuotient`). The
resulting short exact sequence `G⁰ ⟶ G ⟶ G^ét` is the *connected–étale sequence* of `G`.

It is functorial in `G`, since `G⁰` is the largest connected subgroup scheme of `G` and `G^ét` its
largest étale quotient, and it is the only short exact sequence `A ⟶ G ⟶ Q` with `A` connected and
`Q` étale. Its formation commutes with base change along local homomorphisms of henselian local
rings, because `G⁰` stays connected after such a base change: the fibre of `G⁰` over the closed
point is a single point, which is rational over the residue field.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.identityComponentFunctor`,
  `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.identityComponentι`: the connected part.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.etaleQuotientFunctor`,
  `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.etaleQuotientπ`: the étale quotient.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.isShortExact_connectedEtale`: the
  connected–étale sequence is short exact.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact.identityComponentIso`,
  `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.IsShortExact.etaleQuotientIso`: uniqueness.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.identityComponentBaseChangeIso`,
  `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.etaleQuotientBaseChangeIso`: compatibility
  with local base change.

## References

* J. Tate, *Finite flat group schemes*, in *Modular Forms and Fermat's Last Theorem*, §3.7.
* B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*, (4.45): the case of a field.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

noncomputable section

variable {R : CommRingCat.{u}} [HenselianLocalRing R]

/-! ### The identity component -/

section IdentityComponent

variable (G : FiniteFlatCommGroupScheme (Spec R))

/-- The image of the closed point under the unit section. -/
private def unitPoint : G.carrier := η[G.toOver].left (closedPoint R)

private def identityOpen : G.carrier.Opens :=
  ⟨connectedComponent G.unitPoint, G.structureMap.isOpen_connectedComponent_of_flat _⟩

private theorem coe_identityOpen :
    (G.identityOpen : Set G.carrier) = connectedComponent G.unitPoint :=
  rfl

private instance : ConnectedSpace G.identityOpen.toScheme :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

private instance : IsClosedImmersion G.identityOpen.ι :=
  G.identityOpen.isClosedImmersion_ι_iff.mpr isClosed_connectedComponent

private theorem isOpenSubgroup_identityOpen :
    (Grp.mk G.toOver).IsOpenSubgroup G.identityOpen := by
  have h1 : Set.range η[G.toOver].left ⊆ Set.range G.identityOpen.ι := by
    rw [Scheme.Opens.range_ι, coe_identityOpen]
    exact (isPreconnected_range η[G.toOver].left.continuous).subset_connectedComponent
      ⟨closedPoint R, rfl⟩
  let e : Spec R ⟶ G.identityOpen.toScheme := IsOpenImmersion.lift _ _ h1
  have he : e ≫ G.identityOpen.ι ≫ G.structureMap = 𝟙 _ := by
    rw [IsOpenImmersion.lift_fac_assoc]
    exact (Over.w η[G.toOver]).trans Over.tensorUnit_hom
  have hes : (G.identityOpen.ι ≫ G.structureMap) (e (closedPoint R)) = closedPoint R :=
    congrArg (fun k : Spec R ⟶ Spec R ↦ k (closedPoint R)) he
  have hconn : ConnectedSpace ↥(pullback (G.identityOpen.ι ≫ G.structureMap)
      (G.identityOpen.ι ≫ G.structureMap)) :=
    connectedSpace_of_isPullback_of_henselianLocalRing he hes
      (Scheme.Hom.specializes_of_apply_eq_closedPoint _ hes) (.of_hasPullback _ _)
  exact Grp.isOpenSubgroup_of_eq_connectedComponent (G := Grp.mk G.toOver) (s := closedPoint R)
    G.coe_identityOpen hconn.toPreconnectedSpace

private def identityGrp : Grp (Over (Spec R)) :=
  (Grp.mk G.toOver).openSubgroup G.isOpenSubgroup_identityOpen

private def identityGrpι : G.identityGrp ⟶ Grp.mk G.toOver :=
  (Grp.mk G.toOver).openSubgroupι G.isOpenSubgroup_identityOpen

private instance : IsOpenImmersion G.identityGrpι.hom.hom.left :=
  Grp.isOpenImmersion_openSubgroupι ..

private instance : IsClosedImmersion G.identityGrpι.hom.hom.left :=
  Grp.isClosedImmersion_openSubgroupι _ _ isClosed_connectedComponent

private theorem identityGrpι_left_comp :
    G.identityGrpι.hom.hom.left ≫ G.structureMap = G.identityGrp.X.hom :=
  Over.w G.identityGrpι.hom.hom

private instance : IsCommMonObj G.identityGrp.X :=
  haveI : IsCommMonObj (Grp.mk G.toOver).X := G.comm
  Grp.isCommMonObj_openSubgroup ..

private instance : IsFinite G.identityGrp.X.hom := G.identityGrpι_left_comp ▸ inferInstance

private instance : Flat G.identityGrp.X.hom := G.identityGrpι_left_comp ▸ inferInstance

private instance : LocallyOfFinitePresentation G.identityGrp.X.hom :=
  G.identityGrpι_left_comp ▸ inferInstance

/-- **The identity component** `G⁰` of a finite locally free commutative group scheme `G` over a
henselian local ring: the connected component of the closed point of the unit section, an open and
closed subgroup scheme. -/
def identityComponent : FiniteFlatCommGroupScheme (Spec R) :=
  ofGrp G.identityGrp

/-- The inclusion of the identity component. -/
def identityComponentι : G.identityComponent ⟶ G :=
  homMk G.identityGrpι

/-- The inclusion of the identity component is an open immersion. -/
instance isOpenImmersion_identityComponentι :
    IsOpenImmersion G.identityComponentι.hom.hom.hom.left :=
  inferInstanceAs (IsOpenImmersion G.identityGrpι.hom.hom.left)

/-- The inclusion of the identity component is a closed immersion. -/
instance isClosedImmersion_identityComponentι :
    IsClosedImmersion G.identityComponentι.hom.hom.hom.left :=
  inferInstanceAs (IsClosedImmersion G.identityGrpι.hom.hom.left)

/-- The image of the identity component is the connected component of the closed point of the unit
section. -/
@[simp]
theorem range_identityComponentι :
    -- `by exact` gives the map its type in terms of `carrier`, the simp normal form.
    Set.range (by exact G.identityComponentι.hom.hom.hom.left :
      G.identityComponent.carrier ⟶ G.carrier) =
      connectedComponent (η[G.toOver].left (closedPoint R)) :=
  Grp.range_openSubgroupι ..

/-- The identity component is connected. -/
instance connectedSpace_identityComponent : ConnectedSpace G.identityComponent.carrier := by
  have h : G.identityComponent.toOver = Over.mk (G.identityOpen.ι ≫ G.structureMap) :=
    (ofGrp_toOver G.identityGrp).trans (Grp.openSubgroup_X ..)
  have : ConnectedSpace G.identityComponent.toOver.left := by
    rw [h]
    exact inferInstanceAs (ConnectedSpace G.identityOpen.toScheme)
  exact this

/-- The inclusion of the identity component is a monomorphism of schemes over the base. -/
instance mono_identityComponentι_hom_hom_hom : Mono G.identityComponentι.hom.hom.hom :=
  Over.mono_of_mono_left _

/-- The inclusion of the identity component is a monomorphism. -/
instance mono_identityComponentι : Mono G.identityComponentι :=
  (toGrp _ ⋙ Grp.forget _).mono_of_mono_map G.mono_identityComponentι_hom_hom_hom

variable {G} {H K : FiniteFlatCommGroupScheme (Spec R)}

/-- A homomorphism from a connected finite flat group scheme factors through the identity component.
Uniqueness follows by cancelling the monomorphism `identityComponentι`. -/
def identityComponentLift [PreconnectedSpace H.carrier] (f : H ⟶ G) : H ⟶ G.identityComponent :=
  homMk ((Grp.mk G.toOver).openSubgroupLift G.isOpenSubgroup_identityOpen f.hom (by
    have : PreconnectedSpace H.toOver.left := ‹PreconnectedSpace H.carrier›
    exact Grp.range_subset_connectedComponent_of_comp_eq_one (G := Grp.mk G.toOver)
      (s := closedPoint R) f.hom.hom.hom η[H.toOver] (IsMonHom.one_hom f.hom.hom.hom)))

/-- Composing the lift with the inclusion of the identity component recovers the original map. -/
@[reassoc (attr := simp)]
theorem identityComponentLift_identityComponentι [PreconnectedSpace H.carrier] (f : H ⟶ G) :
    identityComponentLift f ≫ G.identityComponentι = f :=
  hom_ext _ _ (Grp.openSubgroupLift_openSubgroupι ..)

variable (R) in
/-- The identity component as a functor. -/
@[expose, simps]
def identityComponentFunctor :
    FiniteFlatCommGroupScheme (Spec R) ⥤ FiniteFlatCommGroupScheme (Spec R) where
  obj G := G.identityComponent
  map f := identityComponentLift (identityComponentι _ ≫ f)
  map_id G := by simp [← cancel_mono G.identityComponentι]
  map_comp {_ _ K} f g := by simp [← cancel_mono K.identityComponentι]

variable (R) in
/-- The inclusion of the identity component, as a natural transformation. -/
@[expose, simps]
def identityComponentFunctorι : identityComponentFunctor R ⟶ 𝟭 _ where
  app G := G.identityComponentι
  naturality G _ _ := identityComponentLift_identityComponentι (H := G.identityComponent) _

end IdentityComponent

/-! ### The étale quotient -/

section EtaleQuotient

variable (G : FiniteFlatCommGroupScheme (Spec R))

/-- **The étale quotient** `G^ét` of a finite locally free commutative group scheme `G` over a
henselian local ring: the quotient of `G` by its identity component. -/
def etaleQuotient : FiniteFlatCommGroupScheme (Spec R) :=
  (exists_isShortExact G.identityComponentι).choose

/-- The projection to the étale quotient. -/
def etaleQuotientπ : G ⟶ G.etaleQuotient :=
  (exists_isShortExact G.identityComponentι).choose_spec.choose

/-- **The connected–étale sequence** `G⁰ ⟶ G ⟶ G^ét` is short exact. -/
theorem isShortExact_connectedEtale : IsShortExact G.identityComponentι G.etaleQuotientπ :=
  (exists_isShortExact G.identityComponentι).choose_spec.choose_spec

/-- The étale quotient is étale. -/
instance etale_etaleQuotient : Etale G.etaleQuotient.structureMap :=
  G.isShortExact_connectedEtale.etale_structureMap_iff.mpr inferInstance

/-- The projection to the étale quotient is an epimorphism. -/
instance epi_etaleQuotientπ : Epi G.etaleQuotientπ :=
  G.isShortExact_connectedEtale.epi

variable {G} {H K : FiniteFlatCommGroupScheme (Spec R)}

/-- A homomorphism to an étale finite flat group scheme factors uniquely through the étale
quotient. -/
theorem existsUnique_etaleQuotientπ_comp_eq [Etale H.structureMap] (f : G ⟶ H) :
    ∃! g, G.etaleQuotientπ ≫ g = f :=
  (G.isShortExact_connectedEtale.existsUnique_comp_eq_right_iff f).mpr
    (hom_eq_zero_of_etale (G.identityComponentι ≫ f))

/-- The factorization through the étale quotient of a homomorphism to an étale finite flat group
scheme. Uniqueness follows by cancelling the epimorphism `etaleQuotientπ`. -/
def etaleQuotientDesc [Etale H.structureMap] (f : G ⟶ H) : G.etaleQuotient ⟶ H :=
  (existsUnique_etaleQuotientπ_comp_eq f).choose

/-- Composing the projection with the factorization recovers the original map. -/
@[reassoc (attr := simp)]
theorem etaleQuotientπ_etaleQuotientDesc [Etale H.structureMap] (f : G ⟶ H) :
    G.etaleQuotientπ ≫ etaleQuotientDesc f = f :=
  (existsUnique_etaleQuotientπ_comp_eq f).choose_spec.1

variable (R) in
/-- The étale quotient as a functor. -/
@[expose, simps]
def etaleQuotientFunctor :
    FiniteFlatCommGroupScheme (Spec R) ⥤ FiniteFlatCommGroupScheme (Spec R) where
  obj G := G.etaleQuotient
  map f := etaleQuotientDesc (f ≫ etaleQuotientπ _)
  map_id G := by simp [← cancel_epi G.etaleQuotientπ]
  map_comp {G _ _} f g := by simp [← cancel_epi G.etaleQuotientπ]

variable (R) in
/-- The projection to the étale quotient, as a natural transformation. -/
@[expose, simps]
def etaleQuotientFunctorπ : 𝟭 _ ⟶ etaleQuotientFunctor R where
  app G := G.etaleQuotientπ
  naturality _ H _ := (etaleQuotientπ_etaleQuotientDesc (H := H.etaleQuotient) _).symm

/-- The rank of `G` is the product of the ranks of its identity component and étale quotient. -/
theorem finrank_structureMap_eq_mul_etaleQuotient (s : Spec R) :
    G.structureMap.finrank s =
      G.identityComponent.structureMap.finrank s * G.etaleQuotient.structureMap.finrank s :=
  G.isShortExact_connectedEtale.finrank_structureMap_eq_mul s

end EtaleQuotient

/-! ### Uniqueness and base change -/

namespace IsShortExact

variable {A G Q : FiniteFlatCommGroupScheme (Spec R)} {i : A ⟶ G} {p : G ⟶ Q}
  (h : IsShortExact i p) [PreconnectedSpace A.carrier] [Etale Q.structureMap]

/-- In a short exact sequence `A ⟶ G ⟶ Q` with `A` connected and `Q` étale, `A` is the identity
component of `G`. -/
def identityComponentIso : A ≅ G.identityComponent :=
  have hi := (h.existsUnique_comp_eq_left_iff G.identityComponentι).mpr
    (hom_eq_zero_of_etale (G.identityComponentι ≫ p))
  have := h.mono
  { hom := identityComponentLift i
    inv := hi.choose
    hom_inv_id := by
      rw [← cancel_mono i, Category.assoc, hi.choose_spec.1,
        identityComponentLift_identityComponentι, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono G.identityComponentι, Category.assoc,
        identityComponentLift_identityComponentι, hi.choose_spec.1, Category.id_comp] }

/-- The identification of `A` with the identity component is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem identityComponentIso_hom_identityComponentι :
    h.identityComponentIso.hom ≫ G.identityComponentι = i :=
  identityComponentLift_identityComponentι i

/-- The inverse identification is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem identityComponentIso_inv_comp : h.identityComponentIso.inv ≫ i = G.identityComponentι := by
  rw [Iso.inv_comp_eq, identityComponentIso_hom_identityComponentι]

/-- In a short exact sequence `A ⟶ G ⟶ Q` with `A` connected and `Q` étale, `Q` is the étale
quotient of `G`. -/
def etaleQuotientIso : Q ≅ G.etaleQuotient :=
  have hp := (h.existsUnique_comp_eq_right_iff G.etaleQuotientπ).mpr
    (hom_eq_zero_of_etale (i ≫ G.etaleQuotientπ))
  have := h.epi
  { hom := hp.choose
    inv := etaleQuotientDesc p
    hom_inv_id := by
      rw [← cancel_epi p, reassoc_of% hp.choose_spec.1, etaleQuotientπ_etaleQuotientDesc,
        Category.comp_id]
    inv_hom_id := by
      rw [← cancel_epi G.etaleQuotientπ, etaleQuotientπ_etaleQuotientDesc_assoc,
        hp.choose_spec.1, Category.comp_id] }

/-- The inverse identification is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem etaleQuotientπ_etaleQuotientIso_inv : G.etaleQuotientπ ≫ h.etaleQuotientIso.inv = p :=
  etaleQuotientπ_etaleQuotientDesc p

/-- The identification of `Q` with the étale quotient is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem comp_etaleQuotientIso_hom : p ≫ h.etaleQuotientIso.hom = G.etaleQuotientπ := by
  rw [← Iso.eq_comp_inv, etaleQuotientπ_etaleQuotientIso_inv]

end IsShortExact

section BaseChange

variable {R' : CommRingCat.{u}} (φ : R ⟶ R') [IsLocalHom φ.hom]
  (G : FiniteFlatCommGroupScheme (Spec R))

/-- The identity component stays connected after base change along a local homomorphism from `R` to
any local ring. -/
instance connectedSpace_baseChange_identityComponent [IsLocalRing R'] :
    ConnectedSpace (G.identityComponent.baseChange (Spec.map φ)).carrier := by
  have : ConnectedSpace G.identityComponent.toOver.left := G.connectedSpace_identityComponent
  have : IsIntegralHom G.identityComponent.toOver.hom :=
    inferInstanceAs (IsIntegralHom G.identityComponent.structureMap)
  exact connectedSpace_of_isPullback_of_henselianLocalRing (t₀ := closedPoint R')
    ((Over.w η[G.identityComponent.toOver]).trans Over.tensorUnit_hom) (comap_closedPoint φ.hom)
    specializes_closedPoint (G.identityComponent.isPullback_baseChangeπ (Spec.map φ))

variable [HenselianLocalRing R']

/-- **The identity component commutes with local base change.** -/
def identityComponentBaseChangeIso :
    G.identityComponent.baseChange (Spec.map φ) ≅ (G.baseChange (Spec.map φ)).identityComponent :=
  IsShortExact.identityComponentIso (A := G.identityComponent.baseChange (Spec.map φ))
    (Q := G.etaleQuotient.baseChange (Spec.map φ))
    (G.isShortExact_connectedEtale.baseChange (Spec.map φ))

/-- The comparison of identity components is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem identityComponentBaseChangeIso_hom_identityComponentι :
    (G.identityComponentBaseChangeIso φ).hom ≫ (G.baseChange (Spec.map φ)).identityComponentι =
      (baseChangeFunctor (Spec.map φ)).map G.identityComponentι :=
  IsShortExact.identityComponentIso_hom_identityComponentι
    (A := G.identityComponent.baseChange (Spec.map φ))
    (Q := G.etaleQuotient.baseChange (Spec.map φ))
    (G.isShortExact_connectedEtale.baseChange (Spec.map φ))

/-- The inverse comparison of identity components is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem identityComponentBaseChangeIso_inv_comp :
    (G.identityComponentBaseChangeIso φ).inv ≫
        (baseChangeFunctor (Spec.map φ)).map G.identityComponentι =
      (G.baseChange (Spec.map φ)).identityComponentι := by
  rw [Iso.inv_comp_eq, identityComponentBaseChangeIso_hom_identityComponentι]

/-- **The étale quotient commutes with local base change.** -/
def etaleQuotientBaseChangeIso :
    G.etaleQuotient.baseChange (Spec.map φ) ≅ (G.baseChange (Spec.map φ)).etaleQuotient :=
  IsShortExact.etaleQuotientIso (A := G.identityComponent.baseChange (Spec.map φ))
    (Q := G.etaleQuotient.baseChange (Spec.map φ))
    (G.isShortExact_connectedEtale.baseChange (Spec.map φ))

/-- The comparison of étale quotients is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem baseChangeFunctor_map_etaleQuotientπ_etaleQuotientBaseChangeIso_hom :
    (baseChangeFunctor (Spec.map φ)).map G.etaleQuotientπ ≫ (G.etaleQuotientBaseChangeIso φ).hom =
      (G.baseChange (Spec.map φ)).etaleQuotientπ :=
  IsShortExact.comp_etaleQuotientIso_hom (A := G.identityComponent.baseChange (Spec.map φ))
    (Q := G.etaleQuotient.baseChange (Spec.map φ))
    (G.isShortExact_connectedEtale.baseChange (Spec.map φ))

/-- The inverse comparison of étale quotients is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem etaleQuotientπ_etaleQuotientBaseChangeIso_inv :
    (G.baseChange (Spec.map φ)).etaleQuotientπ ≫ (G.etaleQuotientBaseChangeIso φ).inv =
      (baseChangeFunctor (Spec.map φ)).map G.etaleQuotientπ := by
  rw [Iso.comp_inv_eq, baseChangeFunctor_map_etaleQuotientπ_etaleQuotientBaseChangeIso_hom]

end BaseChange

end

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
