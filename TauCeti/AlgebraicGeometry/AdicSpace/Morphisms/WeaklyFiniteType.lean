/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.FiniteType.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Open
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyHuberStandard
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyStablySheafy
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Adic

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Comap
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy
import TauCeti.RingTheory.Huber.NoetherianType.TopologicallyFiniteType
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Cancel
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Comp

/-!
# Morphisms of adic spaces locally of weakly finite type and of weakly finite type

A morphism `f : X ⟶ Y` of adic spaces is *locally of weakly finite type* (Wedhorn, Definition
8.48(1); Huber 1994, §3) if every point of `X` has an open neighbourhood `U`, mapped by `f` into
an open `V` of `Y`, such that `U ≅ Spa(B, B⁺)` and `V ≅ Spa(A, A⁺)` for Huber pairs, `B` complete
and Hausdorff, under which `f` restricted to `U → V` is the morphism induced by a morphism of
Huber pairs `(A, A⁺) → (B, B⁺)` whose ring homomorphism `A → B` is topologically of finite type
(`TauCeti.Huber.IsTopologicallyFiniteType`). No condition is put on the plus rings: this is what
distinguishes it from `TauCeti.PreAdicSpace.LocallyOfFiniteType`, which asks the morphism of
pairs itself to be topologically of finite type (Wedhorn, Definition 8.42).

The class sits in Huber's hierarchy of finiteness conditions (Huber 1996, §1.2): a morphism
locally of finite type is locally of weakly finite type, and a morphism locally of weakly finite
type is adic, because a homomorphism topologically of finite type is adic. Identities, open
immersions and isomorphisms are locally of weakly finite type, as is the morphism of affinoid adic
spaces induced by a morphism of Huber pairs whose ring homomorphism is topologically of finite
type. Being locally of weakly finite type is not a global condition on affinoids: the ring
homomorphism of an affinoid morphism locally of weakly finite type need not be topologically of
finite type (Wedhorn, Remark 8.52), so the last statement has no converse. Composites of
morphisms locally of weakly finite type are locally of weakly finite type, because homomorphisms
topologically of finite type compose and rational localisations are topologically of finite type.

A morphism is *of weakly finite type* if it is locally of weakly finite type and quasi-compact
(`TauCeti.AdicSpace.QuasiCompact`; Wedhorn, Definition 8.48(1)). Identities, open immersions with
quasi-compact source into a quasi-separated adic space, and morphisms out of the empty adic space
are of weakly finite type, as is the morphism of affinoid adic spaces induced by a morphism of
Huber pairs whose ring homomorphism is topologically of finite type.

Because noetherian type, Huber's standing class, and stable sheafiness ascend along ring
homomorphisms topologically of finite type
(`TauCeti.Huber.IsNoetherianType.of_isTopologicallyFiniteType`,
`TauCeti.Huber.IsHuberStandard.of_isTopologicallyFiniteType`,
`TauCeti.Huber.IsStablySheafyRing.of_isTopologicallyFiniteType`), and topological finite type
cancels on the right along continuous ring homomorphisms
(`TauCeti.Huber.IsTopologicallyFiniteType.of_comp`), `TauCeti.AdicSpace.IsLocallyNoetherian`,
`TauCeti.AdicSpace.IsLocallyHuberStandard`, and `TauCeti.AdicSpace.IsLocallyStablySheafy` ascend
from the target of a morphism locally of weakly finite type (and hence of a morphism locally of
finite type) to its source.

## Main definitions

* `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType`: morphisms of adic spaces locally of weakly finite
  type.
* `TauCeti.AdicSpace.IsWeaklyFiniteType`: morphisms of adic spaces of weakly finite type.

## Main results

* `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.isAdic`: a morphism locally of weakly finite type
  is adic.
* `TauCeti.AdicSpace.LocallyOfFiniteType.locallyOfWeaklyFiniteType`: a morphism locally of
  finite type is locally of weakly finite type.
* `TauCeti.AdicSpace.LocallyOfFiniteType.isAdic`: a morphism locally of finite type is adic.
* `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.of_isOpenImmersion`: open immersions are locally of
  weakly finite type.
* `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.containsIdentities`,
  `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.respectsIso`: identities are locally of weakly finite
  type, and the property is invariant under isomorphisms of the source and of the target; so
  isomorphisms are locally of weakly finite type (`CategoryTheory.MorphismProperty.of_isIso`).
* `TauCeti.AdicSpace.locallyOfWeaklyFiniteType_presentationLimitPreAdicSpaceComap`: the morphism
  `Spa(B, B⁺) ⟶ Spa(A, A⁺)` induced by a morphism of Huber pairs whose ring homomorphism is
  topologically of finite type is locally of weakly finite type.
* `TauCeti.AdicSpace.IsWeaklyFiniteType.isAdic`: a morphism of weakly finite type is adic.
* `TauCeti.AdicSpace.IsWeaklyFiniteType.of_isOpenImmersion`: an open immersion with quasi-compact
  source into a quasi-separated adic space is of weakly finite type.
* `TauCeti.AdicSpace.isWeaklyFiniteType_presentationLimitPreAdicSpaceComap`: the morphism of
  affinoid adic spaces induced by a morphism of Huber pairs whose ring homomorphism is
  topologically of finite type is of weakly finite type.
* `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.exists_complete_chart`: morphisms locally of weakly
  finite type admit charts whose target and source rings are both complete and Hausdorff.
* `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.exists_completeAffinoidOpen_isStablySheafyRing`: if
  moreover the source is locally stably sheafy, the source rings of these charts can be taken
  stably sheafy.
* `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.comp`,
  `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.isMultiplicative`: morphisms locally of weakly
  finite type are stable under composition. The proof refines a chart of the first morphism over a
  rational localisation of a chart of the second
  (`TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.exists_openImmersion_over_rationalLocalization`),
  and recognises the composite by its open-immersion charts
  (`TauCeti.AdicSpace.locallyOfWeaklyFiniteType_of_forall_openImmersion_sq`).
* `TauCeti.AdicSpace.IsLocallyNoetherian.of_locallyOfWeaklyFiniteType` and
  `TauCeti.AdicSpace.IsLocallyNoetherian.of_locallyOfFiniteType`: locally noetherian structure
  ascends along morphisms locally of weakly finite type and locally of finite type.
* `TauCeti.AdicSpace.IsLocallyHuberStandard.of_locallyOfWeaklyFiniteType` and
  `TauCeti.AdicSpace.IsLocallyHuberStandard.of_locallyOfFiniteType`: being locally of Huber's
  standing class ascends along morphisms locally of weakly finite type and locally of finite type.
* `TauCeti.AdicSpace.IsLocallyStablySheafy.of_locallyOfWeaklyFiniteType` and
  `TauCeti.AdicSpace.IsLocallyStablySheafy.of_locallyOfFiniteType`: local stable sheafiness ascends
  along morphisms locally of weakly finite type and locally of finite type.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definitions 8.42 and 8.48, Remark 8.52.
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §3.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), (1.1.1) and §1.2.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti

open Huber

universe u

namespace AdicSpace

open PreAdicSpace ValuationSpectrum

/-- **Morphisms locally of weakly finite type** (Wedhorn, Definition 8.48(1)): a morphism
`f : X ⟶ Y` of adic spaces is *locally of weakly finite type* when every point `x` of `X` has an
open neighbourhood `U`, mapped by `f` into an open `V` of `Y`, together with Huber pairs `(A, A⁺)`
and `(B, B⁺)`, `B` complete and Hausdorff with `Spa(B, B⁺)` having a sheaf as structure presheaf,
a morphism `φ : (A, A⁺) → (B, B⁺)` whose ring homomorphism is topologically of finite type, and
isomorphisms identifying `X` restricted to `U` with `Spa(B, B⁺)` and `Y` restricted to `V` with
`Spa(A, A⁺)`, under which `f` becomes the morphism induced by `φ`; that is, `f` is chart-locally
topologically of finite type on rings (`TauCeti.PreAdicSpace.chartLocally`). -/
def LocallyOfWeaklyFiniteType : MorphismProperty AdicSpace.{u} := fun _ _ f ↦
  chartLocally (fun φ ↦ IsTopologicallyFiniteType φ.toRingHom) f.hom

variable {X Y : AdicSpace.{u}}

/-- Unfolding lemma for `TauCeti.AdicSpace.LocallyOfWeaklyFiniteType`. -/
theorem locallyOfWeaklyFiniteType_iff_chartLocally (f : X ⟶ Y) :
    LocallyOfWeaklyFiniteType f ↔
      chartLocally (fun φ ↦ IsTopologicallyFiniteType φ.toRingHom) f.hom :=
  Iff.rfl

/-- **A morphism locally of weakly finite type is adic** (Huber 1996, §1.2): on each chart it is
induced by a homomorphism topologically of finite type, which is adic. -/
theorem LocallyOfWeaklyFiniteType.isAdic {f : X ⟶ Y} (hf : LocallyOfWeaklyFiniteType f) :
    IsAdic f :=
  (isAdic_iff_chartLocally f).mpr <| chartLocally_mono (fun _ hφ ↦ hφ.isAdicHom)
    ((locallyOfWeaklyFiniteType_iff_chartLocally f).mp hf)

/-- **A morphism of adic spaces locally of finite type is locally of weakly finite type**
(Huber 1996, §1.2; Wedhorn, Definition 8.48): the ring homomorphism of a morphism of Huber pairs
topologically of finite type is topologically of finite type. -/
theorem LocallyOfFiniteType.locallyOfWeaklyFiniteType {f : X ⟶ Y} (hf : LocallyOfFiniteType f) :
    LocallyOfWeaklyFiniteType f :=
  (locallyOfWeaklyFiniteType_iff_chartLocally f).mpr <|
    chartLocally_mono (fun _ hφ ↦ hφ.isTopologicallyFiniteType_toRingHom)
      ((locallyOfFiniteType_iff_chartLocally f).mp hf)

/-- **A morphism of adic spaces locally of finite type is adic** (Huber 1996, §1.2). -/
theorem LocallyOfFiniteType.isAdic {f : X ⟶ Y} (hf : LocallyOfFiniteType f) : IsAdic f :=
  hf.locallyOfWeaklyFiniteType.isAdic

/-- **Open immersions are locally of weakly finite type**: they are locally of finite type. -/
theorem LocallyOfWeaklyFiniteType.of_isOpenImmersion (f : X ⟶ Y)
    [PreAdicSpace.IsOpenImmersion f.hom] : LocallyOfWeaklyFiniteType f :=
  (LocallyOfFiniteType.of_isOpenImmersion f).locallyOfWeaklyFiniteType

/-- **Identities are locally of weakly finite type.** -/
instance LocallyOfWeaklyFiniteType.containsIdentities :
    LocallyOfWeaklyFiniteType.{u}.ContainsIdentities where
  id_mem X := of_isOpenImmersion (𝟙 X)

/-- **Being locally of weakly finite type is invariant under isomorphisms** of the source and of
the target: it is the inverse image of a chart-local property along the inclusion of adic spaces
into pre-adic spaces. -/
instance LocallyOfWeaklyFiniteType.respectsIso :
    MorphismProperty.RespectsIso (@LocallyOfWeaklyFiniteType.{u}) :=
  MorphismProperty.RespectsIso.inverseImage
    (chartLocally fun φ ↦ IsTopologicallyFiniteType φ.toRingHom)
    (ObjectProperty.ι PreAdicSpace.isAdic)

/-- **Affinoid morphisms**: for a morphism of Huber pairs `φ : (A, A⁺) → (B, B⁺)` with `B`
complete and Hausdorff, between pairs whose adic spectra are adic spaces, the morphism
`Spa(B, B⁺) ⟶ Spa(A, A⁺)` induced by `φ` is locally of weakly finite type as soon as the ring
homomorphism of `φ` is topologically of finite type, witnessed over the whole of both spectra.
The converse fails in general (Wedhorn, Remark 8.52). -/
theorem locallyOfWeaklyFiniteType_presentationLimitPreAdicSpaceComap {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] {B : Type u} [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T2Space B]
    [IsHuberRing B] {S : Pair A} {T : Pair B} (P : PairOfDefinition A) (P' : PairOfDefinition B)
    (hP : P.ringOfDefinition ≤ S.plus) (hP' : P'.ringOfDefinition ≤ T.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (hA : PreAdicSpace.isAdic (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)) (φ : Pair.Hom S T)
    (hφ : IsTopologicallyFiniteType φ.toRingHom) :
    LocallyOfWeaklyFiniteType (X := ⟨_, isAdic_presentationLimitPreAdicSpace P' T.plus
        T.isRingOfIntegralElements.isPowerBounded_of_mem hP' hsheaf⟩) (Y := ⟨_, hA⟩)
      (ObjectProperty.homMk (presentationLimitPreAdicSpaceComap φ.toRingHom
        φ.continuous_toRingHom φ.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem
        T.isRingOfIntegralElements.isPowerBounded_of_mem hP hP' hsheaf)) := by
  rw [locallyOfWeaklyFiniteType_iff_chartLocally, ObjectProperty.homMk_hom]
  exact chartLocally_presentationLimitPreAdicSpaceComap P P' hP hP' hsheaf φ hφ

/-! ### Morphisms of weakly finite type -/

/-- **Morphisms of weakly finite type** (Wedhorn, Definition 8.48(1)): a morphism of adic spaces
is *of weakly finite type* when it is locally of weakly finite type and quasi-compact. -/
def IsWeaklyFiniteType : MorphismProperty AdicSpace.{u} := fun _ _ f ↦
  LocallyOfWeaklyFiniteType f ∧ QuasiCompact f

/-- Unfolding lemma for `TauCeti.AdicSpace.IsWeaklyFiniteType`. -/
theorem isWeaklyFiniteType_iff (f : X ⟶ Y) :
    IsWeaklyFiniteType f ↔ LocallyOfWeaklyFiniteType f ∧ QuasiCompact f :=
  Iff.rfl

/-- A morphism of weakly finite type is locally of weakly finite type. -/
theorem IsWeaklyFiniteType.locallyOfWeaklyFiniteType {f : X ⟶ Y} (hf : IsWeaklyFiniteType f) :
    LocallyOfWeaklyFiniteType f :=
  hf.1

/-- A morphism of weakly finite type is quasi-compact. -/
theorem IsWeaklyFiniteType.quasiCompact {f : X ⟶ Y} (hf : IsWeaklyFiniteType f) :
    QuasiCompact f :=
  hf.2

/-- **A morphism of weakly finite type is adic.** -/
theorem IsWeaklyFiniteType.isAdic {f : X ⟶ Y} (hf : IsWeaklyFiniteType f) : IsAdic f :=
  hf.locallyOfWeaklyFiniteType.isAdic

/-- **Identities are of weakly finite type**, including the identity of an adic space that is
not quasi-compact. -/
instance IsWeaklyFiniteType.containsIdentities :
    IsWeaklyFiniteType.{u}.ContainsIdentities where
  id_mem X := ⟨LocallyOfWeaklyFiniteType.id_mem X, QuasiCompact.id_mem X⟩

/-- **Being of weakly finite type is invariant under isomorphisms** of the source and of the
target. -/
instance IsWeaklyFiniteType.respectsIso : IsWeaklyFiniteType.{u}.RespectsIso :=
  MorphismProperty.RespectsIso.inf LocallyOfWeaklyFiniteType QuasiCompact

/-- **An open immersion with quasi-compact source into a quasi-separated adic space is of weakly
finite type.** -/
theorem IsWeaklyFiniteType.of_isOpenImmersion (f : X ⟶ Y) [PreAdicSpace.IsOpenImmersion f.hom]
    [CompactSpace X.obj] [QuasiSeparatedSpace Y.obj] : IsWeaklyFiniteType f :=
  ⟨LocallyOfWeaklyFiniteType.of_isOpenImmersion f, QuasiCompact.of_isOpenImmersion f⟩

/-- Every morphism out of an empty adic space is of weakly finite type. -/
theorem IsWeaklyFiniteType.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] : IsWeaklyFiniteType f :=
  ⟨(locallyOfWeaklyFiniteType_iff_chartLocally f).mpr <| (chartLocally_iff _).mpr fun x ↦
    isEmptyElim x, QuasiCompact.of_isEmpty f⟩

/-- **Affinoid morphisms**: for a morphism of Huber pairs `φ : (A, A⁺) → (B, B⁺)` with `B`
complete and Hausdorff, between pairs whose adic spectra are adic spaces, the morphism
`Spa(B, B⁺) ⟶ Spa(A, A⁺)` induced by `φ` is of weakly finite type as soon as the ring
homomorphism of `φ` is topologically of finite type. Such a homomorphism is adic, so rational
subsets pull back to rational subsets. -/
theorem isWeaklyFiniteType_presentationLimitPreAdicSpaceComap {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] {B : Type u} [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T2Space B]
    [IsHuberRing B] {S : Pair A} {T : Pair B} (P : PairOfDefinition A) (P' : PairOfDefinition B)
    (hP : P.ringOfDefinition ≤ S.plus) (hP' : P'.ringOfDefinition ≤ T.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (hA : PreAdicSpace.isAdic (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)) (φ : Pair.Hom S T)
    (hφ : IsTopologicallyFiniteType φ.toRingHom) :
    IsWeaklyFiniteType (X := ⟨_, isAdic_presentationLimitPreAdicSpace P' T.plus
        T.isRingOfIntegralElements.isPowerBounded_of_mem hP' hsheaf⟩) (Y := ⟨_, hA⟩)
      (ObjectProperty.homMk (presentationLimitPreAdicSpaceComap φ.toRingHom
        φ.continuous_toRingHom φ.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem
        T.isRingOfIntegralElements.isPowerBounded_of_mem hP hP' hsheaf)) :=
  ⟨locallyOfWeaklyFiniteType_presentationLimitPreAdicSpaceComap P P' hP hP' hsheaf hA φ hφ,
    quasiCompact_presentationLimitPreAdicSpaceComap P P' hP hP' hsheaf hA φ
      fun _ hJ ↦ hφ.isAdicHom.isOpen_map hJ⟩

/-! ### Ascent of finiteness conditions on adic spaces -/

section Ascent

open PairOfDefinition

/-- Every point of the source of a morphism locally of weakly finite type admits an affinoid chart
in which *both* the target ring `A` and the source ring `B` are complete and Hausdorff, and
`φ : (A, A⁺) → (B, B⁺)` has `φ.toRingHom` topologically of finite type. -/
theorem LocallyOfWeaklyFiniteType.exists_complete_chart {f : X ⟶ Y}
    (hf : LocallyOfWeaklyFiniteType f) (x : X.obj) :
    ∃ (U : Opens X.obj) (_ : x ∈ U) (V : Opens Y.obj) (_ : U ≤ (Opens.map f.hom.base).obj V)
      (A : Type u) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
      (_ : IsTopologicalRing A) (_ : CompleteSpace A) (_ : T2Space A) (_ : IsHuberRing A)
      (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
      (B : Type u) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : CompleteSpace B) (_ : T2Space B) (_ : IsHuberRing B)
      (T : Pair B) (P' : PairOfDefinition B) (hP' : P'.ringOfDefinition ≤ T.plus)
      (φ : Pair.Hom S T) (_ : IsTopologicallyFiniteType φ.toRingHom)
      (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
        (presentationLimitPresheaf P' T.plus))
      (eU : X.obj.restrict U.isOpenEmbedding ≅
        presentationLimitPreAdicSpace P' T.plus T.isRingOfIntegralElements.isPowerBounded_of_mem
          hP')
      (eV : Y.obj.restrict V.isOpenEmbedding ≅
        presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem
          hP),
      X.obj.ofRestrict _ ≫ f.hom =
        eU.hom ≫ presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
          φ.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem
          T.isRingOfIntegralElements.isPowerBounded_of_mem hP hP' hsheaf ≫
          eV.inv ≫ Y.obj.ofRestrict _ :=
  exists_complete_chart_of_chartLocally (fun φ ↦ IsTopologicallyFiniteType φ.toRingHom)
    (fun _ h ↦ Pair.Hom.isTopologicallyFiniteType_toRingHom_of_comp h)
    ((locallyOfWeaklyFiniteType_iff_chartLocally f).mp hf) x

-- Common chart-refinement step ascending an isomorphism-invariant affinoid property `Q` along a
-- morphism locally of weakly finite type whenever `Q` ascends along homomorphisms topologically of
-- finite type between complete Hausdorff Huber rings.
private theorem LocallyOfWeaklyFiniteType.forall_exists_mem_propOpens {f : X ⟶ Y}
    (hf : LocallyOfWeaklyFiniteType f) (Q : ObjectProperty PreAdicSpace.{u})
    [Q.IsClosedUnderIsomorphisms] (hbasis : Opens.IsBasis (Y.obj.propOpens Q))
    (hQ : ∀ {Z : PreAdicSpace.{u}}, Q Z →
      ∃ (C : Type u) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
        (_ : IsTopologicalRing C) (_ : CompleteSpace C) (_ : T2Space C) (_ : IsHuberRing C)
        (SC : Pair C) (PC : PairOfDefinition C) (hPC : PC.ringOfDefinition ≤ SC.plus),
        Nonempty (Z ≅ presentationLimitPreAdicSpace PC SC.plus
          SC.isRingOfIntegralElements.isPowerBounded_of_mem hPC) ∧
        ∀ {D : Type u} [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
          [CompleteSpace D] [T2Space D] [IsHuberRing D] {β : C →+* D},
          IsTopologicallyFiniteType β →
          ∀ (SD : Pair D) (PD : PairOfDefinition D) (hPD : PD.ringOfDefinition ≤ SD.plus),
            Q (presentationLimitPreAdicSpace PD SD.plus
              SD.isRingOfIntegralElements.isPowerBounded_of_mem hPD)) :
    ∀ x : X.obj, ∃ U ∈ X.obj.propOpens Q, x ∈ U := by
  intro x
  obtain ⟨U, hxU, V, -, A, _, _, _, _, _, _, _, S, P, hP, B, _, _, _, _, _, _, _, T, P', hP',
    φ, hφ, hsheaf, eU, eV, -⟩ := hf.exists_complete_chart x
  have hsheafA := AdicSpace.isSheaf_of_restrict_iso P hP eV
  let q : presentationLimitPreAdicSpace P' T.plus
        T.isRingOfIntegralElements.isPowerBounded_of_mem hP' ⟶
      presentationLimitPreAdicSpace P S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hP :=
    presentationLimitPreAdicSpacePairComap P P' hP hP' hsheaf φ
  obtain ⟨W, hW, hxW⟩ := exists_mem_propOpens_of_iso Q eV.symm
    (exists_mem_propOpens_restrict V.isOpenEmbedding Q hbasis) (q.base (eU.hom.base ⟨x, hxU⟩))
  obtain ⟨C, _, _, _, _, _, _, _, SC, PC, hPC, ⟨eW⟩, htft⟩ := hQ ((mem_propOpens_iff _).mp hW)
  have hsheafC := PreAdicSpace.isSheaf_of_restrict_iso
    ((isSheafy_presentationLimitPreAdicSpace_iff P S.plus _ hP).mpr hsheafA) PC hPC eW
  let D := CompleteAffinoidOpen.ofRestrictIso SC PC hPC hsheafC eW
  obtain ⟨TB, sB, hTB, hxR, _, α, _, hsq⟩ := CompleteAffinoidOpen.exists_ofRationalLocalization_lift
    P' hP' hsheaf (𝟙 _) D q (a₀ := eU.hom.base ⟨x, hxU⟩)
    (d₀ := eW.hom.base ⟨q.base (eU.hom.base ⟨x, hxU⟩), hxW⟩)
    (by
      rw [Category.id_comp]
      exact (CompleteAffinoidOpen.ofRestrictIso_hom_base SC PC hPC hsheafC eW hxW).symm)
  let CY₁ := CompleteAffinoidOpen.ofRationalLocalization P' hP' hsheaf (𝟙 _) TB sB hTB
  let ι := CompleteAffinoidOpen.toRationalLocalizationHom P' hP' hsheaf (𝟙 _) TB sB hTB
  let γ : Pair.Hom S D.pair := presentationLimitHomPairHom P D.pairOfDefinition
    S D.pair hP D.le_plus D.hom
  have hγ : presentationLimitPreAdicSpacePairComap P D.pairOfDefinition hP D.le_plus D.isSheaf γ =
      D.hom :=
    presentationLimitPreAdicSpacePairComap_presentationLimitHomPairHom ..
  have hcomap : presentationLimitPreAdicSpacePairComap P CY₁.pairOfDefinition hP CY₁.le_plus
        CY₁.isSheaf (α.comp γ) =
      presentationLimitPreAdicSpacePairComap P CY₁.pairOfDefinition hP CY₁.le_plus
        CY₁.isSheaf (ι.comp φ) := by
    rw [presentationLimitPreAdicSpacePairComap_comp (P' := D.pairOfDefinition) (hT := D.le_plus)
      (hsheafT := D.isSheaf), hγ, hsq]
    dsimp only [CY₁, ι, q]
    rw [CompleteAffinoidOpen.ofRationalLocalization_hom, Category.comp_id,
      CompleteAffinoidOpen.toRationalLocalizationComap_def,
      ← presentationLimitPreAdicSpacePairComap_comp (P' := P') (hT := hP') (hsheafT := hsheaf)]
  have hpair : α.comp γ = ι.comp φ := by
    have h := congrArg (presentationLimitHomPairHom P CY₁.pairOfDefinition
      S CY₁.pair hP CY₁.le_plus) hcomap
    simpa only [presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap] using h
  have hring : α.toRingHom.comp γ.toRingHom = ι.toRingHom.comp φ.toRingHom := by
    simpa only [Pair.Hom.toRingHom_comp] using congrArg Pair.Hom.toRingHom hpair
  have hαtft : IsTopologicallyFiniteType α.toRingHom :=
    IsTopologicallyFiniteType.of_comp
      (hring ▸ (CompleteAffinoidOpen.isTopologicallyFiniteType_toRationalLocalizationHom
        P' hP' hsheaf (𝟙 _) TB sB hTB).isTopologicallyFiniteType_toRingHom.comp hφ)
      γ.continuous_toRingHom α.continuous_toRingHom
  have hRmem : spaBasicOpen T.plus TB sB ∈
      (presentationLimitPreAdicSpace P' T.plus
        T.isRingOfIntegralElements.isPowerBounded_of_mem hP').propOpens Q := by
    refine spaBasicOpen_mem_propOpens P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hP' Q hTB ?_
    intro _ _ _
    let hden := P'.hasDenominatorPower_of_isOpen_span TB sB (Localization.Away sB) hTB
    exact htft hαtft _ _
      (P'.completionLocalization_ringOfDefinition_le_completedPlusPair T.plus
        T.isRingOfIntegralElements.isPowerBounded_of_mem hP' TB sB _ hden)
  have hUmem := (map_hom_base_mem_propOpens_iff Q eU).mpr hRmem
  exact ⟨U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map eU.hom.base).obj _),
    (mem_propOpens_restrict_iff X.obj U.isOpenEmbedding Q _).mp hUmem, ⟨x, hxU⟩, hxR, rfl⟩

/-- **Charts with stably sheafy source**: if `f : X ⟶ Y` is locally of weakly finite type and `X`
is locally stably sheafy, every point of `X` lies in a complete affinoid chart `Spa(B, B⁺) ⟶ X`
with `B` stably sheafy, mapped by `f` into a complete affinoid chart `Spa(A, A⁺) ⟶ Y`, such that
`f` is induced there by a morphism of Huber pairs `(A, A⁺) → (B, B⁺)` whose ring homomorphism is
topologically of finite type. -/
theorem LocallyOfWeaklyFiniteType.exists_completeAffinoidOpen_isStablySheafyRing {f : X ⟶ Y}
    (hf : LocallyOfWeaklyFiniteType f) (hX : X.IsLocallyStablySheafy) (x : X.obj) :
    ∃ (CX : CompleteAffinoidOpen X.obj) (CY : CompleteAffinoidOpen Y.obj)
      (φ : Pair.Hom CY.pair CX.pair), x ∈ Set.range CX.hom.base ∧
      IsTopologicallyFiniteType φ.toRingHom ∧ IsStablySheafyRing.{u, u} CX.Ring ∧
      CY.pairComap CX φ ≫ CY.hom = CX.hom ≫ f.hom := by
  obtain ⟨U, hxU, V, -, A, _, _, _, _, _, _, _, S, P, hP, B, _, _, _, _, _, _, _, T, P', hP',
    φ, hφ, hsheaf, eU, eV, hfac⟩ := hf.exists_complete_chart x
  have hsheafA := AdicSpace.isSheaf_of_restrict_iso P hP eV
  let CX := CompleteAffinoidOpen.ofRestrictIso T P' hP' hsheaf eU
  let CY := CompleteAffinoidOpen.ofRestrictIso S P hP hsheafA eV
  -- `φ`, read as a morphism between the pairs of the two charts
  let φ' : Pair.Hom CY.pair CX.pair := φ
  have hsq : CY.pairComap CX φ' ≫ CY.hom = CX.hom ≫ f.hom :=
    CompleteAffinoidOpen.ofRestrictIso_pairComap_comp_hom S P hP hsheafA eV T P' hP' hsheaf eU φ
      hfac
  -- the chart is a stably sheafy rational subset of the chart `CX` of `f` around `x`
  obtain ⟨T₀, s, hT₀, hx₁, hB₁⟩ := hX.exists_rationalLocalization_isStablySheafyRing CX
    ⟨eU.hom.base ⟨x, hxU⟩, CompleteAffinoidOpen.ofRestrictIso_hom_base T P' hP' hsheaf eU hxU⟩
  let ι := CX.rationalLocalizationHom T₀ s hT₀
  refine ⟨CX.rationalLocalization T₀ s hT₀, CY, ι.comp φ', hx₁, ?_, hB₁, ?_⟩
  · have hι := (CompleteAffinoidOpen.isTopologicallyFiniteType_toRationalLocalizationHom
      CX.pairOfDefinition CX.le_plus CX.isSheaf CX.hom T₀ s hT₀).isTopologicallyFiniteType_toRingHom
    rw [Pair.Hom.toRingHom_comp]
    exact hι.comp hφ
  · rw [CY.pairComap_comp CX _ φ' ι, Category.assoc, hsq,
      CompleteAffinoidOpen.ofRationalLocalization_hom, Category.assoc,
      ← CompleteAffinoidOpen.pairComap_rationalLocalizationHom]

/-- **Locally noetherian structure ascends along morphisms locally of weakly finite type**
(Huber 1994, §3; Wedhorn, Proposition 6.35 and Definition 8.48): if `f : X ⟶ Y` is locally of
weakly finite type and `Y` is locally noetherian, then `X` is locally noetherian. -/
theorem IsLocallyNoetherian.of_locallyOfWeaklyFiniteType {f : X ⟶ Y}
    (hf : LocallyOfWeaklyFiniteType f) (hY : Y.IsLocallyNoetherian) : X.IsLocallyNoetherian := by
  refine isLocallyNoetherian_iff.mpr <|
    hf.forall_exists_mem_propOpens isNoetherianAffinoid hY.isBasis_noetherianAffinoidOpens
      fun hZ ↦ ?_
  obtain ⟨C, _, _, _, _, _, _, _, _, SC, PC, hPC, eZ⟩ := (isNoetherianAffinoid_iff _).mp hZ
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, SC, PC, hPC, eZ, fun hβ SD PD hPD ↦ ?_⟩
  have := IsNoetherianType.of_isTopologicallyFiniteType hβ
  exact isNoetherianAffinoid_presentationLimitPreAdicSpace SD PD hPD

/-- **Locally noetherian structure ascends along morphisms locally of finite type.** -/
theorem IsLocallyNoetherian.of_locallyOfFiniteType {f : X ⟶ Y}
    (hf : LocallyOfFiniteType f) (hY : Y.IsLocallyNoetherian) :
    X.IsLocallyNoetherian :=
  hY.of_locallyOfWeaklyFiniteType hf.locallyOfWeaklyFiniteType

/-- **Being locally of Huber's standing class ascends along morphisms locally of weakly finite
type** (Huber 1996, (1.1.1) and §1.2): if `f : X ⟶ Y` is locally of weakly finite type and `Y` is
locally of Huber's standing class, then `X` is locally of Huber's standing class. -/
theorem IsLocallyHuberStandard.of_locallyOfWeaklyFiniteType {f : X ⟶ Y}
    (hf : LocallyOfWeaklyFiniteType f) (hY : Y.IsLocallyHuberStandard) :
    X.IsLocallyHuberStandard := by
  refine isLocallyHuberStandard_iff.mpr <|
    hf.forall_exists_mem_propOpens isHuberStandardAffinoid hY.isBasis_huberStandardAffinoidOpens
      fun hZ ↦ ?_
  obtain ⟨C, _, _, _, _, _, _, _, _, SC, PC, hPC, eZ⟩ := (isHuberStandardAffinoid_iff _).mp hZ
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, SC, PC, hPC, eZ, fun hβ SD PD hPD ↦ ?_⟩
  have := IsHuberStandard.of_isTopologicallyFiniteType hβ
  exact isHuberStandardAffinoid_presentationLimitPreAdicSpace SD PD hPD

/-- **Being locally of Huber's standing class ascends along morphisms locally of finite type.** -/
theorem IsLocallyHuberStandard.of_locallyOfFiniteType {f : X ⟶ Y}
    (hf : LocallyOfFiniteType f) (hY : Y.IsLocallyHuberStandard) :
    X.IsLocallyHuberStandard :=
  hY.of_locallyOfWeaklyFiniteType hf.locallyOfWeaklyFiniteType

/-- **Local stable sheafiness ascends along morphisms locally of weakly finite type** (Wedhorn,
Proposition 6.33 and Definition 8.26): if `f : X ⟶ Y` is locally of weakly finite type and `Y` is
locally stably sheafy, then `X` is locally stably sheafy. -/
theorem IsLocallyStablySheafy.of_locallyOfWeaklyFiniteType {f : X ⟶ Y}
    (hf : LocallyOfWeaklyFiniteType f) (hY : Y.IsLocallyStablySheafy) :
    X.IsLocallyStablySheafy := by
  refine isLocallyStablySheafy_iff.mpr <|
    hf.forall_exists_mem_propOpens isStablySheafyAffinoid hY.isBasis_stablySheafyAffinoidOpens
      fun hZ ↦ ?_
  obtain ⟨C, _, _, _, _, _, _, _, hCA, SC, PC, hPC, eZ⟩ := (isStablySheafyAffinoid_iff _).mp hZ
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, SC, PC, hPC, eZ, fun hβ SD PD hPD ↦ ?_⟩
  exact isStablySheafyAffinoid_presentationLimitPreAdicSpace
    (hCA.of_isTopologicallyFiniteType hβ) SD PD hPD

/-- **Local stable sheafiness ascends along morphisms locally of finite type.** -/
theorem IsLocallyStablySheafy.of_locallyOfFiniteType {f : X ⟶ Y}
    (hf : LocallyOfFiniteType f) (hY : Y.IsLocallyStablySheafy) :
    X.IsLocallyStablySheafy :=
  hY.of_locallyOfWeaklyFiniteType hf.locallyOfWeaklyFiniteType

end Ascent

/-! ### Composition -/

section Composition

open CompleteAffinoidOpen

variable {Z : AdicSpace.{u}}

/-- **Open-immersion charts of a morphism locally of weakly finite type**: every point `x` of the
source lies in a complete affinoid open immersion `CX` mapped by `f` into a complete affinoid open
immersion `CY`, over which `f` is induced by a morphism of Huber pairs whose ring homomorphism is
topologically of finite type. -/
theorem LocallyOfWeaklyFiniteType.exists_complete_openImmersion_chart {f : X ⟶ Y}
    (hf : LocallyOfWeaklyFiniteType f) (x : X.obj) :
    ∃ (CY : CompleteAffinoidOpen Y.obj) (CX : CompleteAffinoidOpen X.obj)
      (φ : Pair.Hom CY.pair CX.pair) (_ : IsTopologicallyFiniteType φ.toRingHom)
      (b₀ : CX.space), CX.hom.base b₀ = x ∧ CY.pairComap CX φ ≫ CY.hom = CX.hom ≫ f.hom := by
  obtain ⟨U, hxU, V, -, A, _, _, _, _, _, _, _, S, P, hP, B, _, _, _, _, _, _, _, T, P', hP',
    φ, hφ, hsheaf, eU, eV, hfac⟩ := hf.exists_complete_chart x
  have hsheafA := AdicSpace.isSheaf_of_restrict_iso P hP eV
  exact ⟨ofRestrictIso S P hP hsheafA eV, ofRestrictIso T P' hP' hsheaf eU, φ, hφ,
    eU.hom.base ⟨x, hxU⟩, ofRestrictIso_hom_base T P' hP' hsheaf eU hxU,
    ofRestrictIso_pairComap_comp_hom S P hP hsheafA eV T P' hP' hsheaf eU φ hfac⟩

/-- **Open-immersion chart criterion for `LocallyOfWeaklyFiniteType`**: a morphism `f : X ⟶ Y`
of adic spaces is locally of weakly finite type if every point of `X` lies in a complete affinoid
open-immersion square over `f` induced by a morphism of Huber pairs whose ring homomorphism is
topologically of finite type. -/
theorem locallyOfWeaklyFiniteType_of_forall_openImmersion_sq {f : X ⟶ Y}
    (h : ∀ x : X.obj, ∃ (CY : CompleteAffinoidOpen Y.obj) (CX : CompleteAffinoidOpen X.obj)
      (φ : Pair.Hom CY.pair CX.pair) (_ : IsTopologicallyFiniteType φ.toRingHom)
      (b₀ : CX.space), CX.hom.base b₀ = x ∧ CY.pairComap CX φ ≫ CY.hom = CX.hom ≫ f.hom) :
    LocallyOfWeaklyFiniteType f := by
  refine (locallyOfWeaklyFiniteType_iff_chartLocally f).mpr <| (chartLocally_iff _).mpr fun x ↦ ?_
  obtain ⟨CY, CX, φ, hφ, b₀, hb₀, hsq⟩ := h x
  -- the charts are the ranges of the two open immersions
  let U : Opens X.obj := ⟨Set.range CX.hom.base, CX.hom.isOpenEmbedding.isOpen_range⟩
  let V : Opens Y.obj := ⟨Set.range CY.hom.base, CY.hom.isOpenEmbedding.isOpen_range⟩
  let eU := IsOpenImmersion.isoOfRangeEq (X.obj.ofRestrict U.isOpenEmbedding) CX.hom
    (Opens.set_range_inclusion' U)
  let eV := IsOpenImmersion.isoOfRangeEq (Y.obj.ofRestrict V.isOpenEmbedding) CY.hom
    (Opens.set_range_inclusion' V)
  refine ⟨U, ⟨b₀, hb₀⟩, V, ?_, CY.Ring, inferInstance, inferInstance, inferInstance,
    inferInstance, CY.pair, CY.pairOfDefinition, CY.le_plus, CX.Ring, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    CX.pair, CX.pairOfDefinition, CX.le_plus, φ, hφ, CX.isSheaf, eU, eV, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨(CY.pairComap CX φ).base c, by
      rw [← PreAdicSpace.comp_base_apply, hsq, PreAdicSpace.comp_base_apply]⟩
  · have heU : eU.hom ≫ CX.hom = X.obj.ofRestrict U.isOpenEmbedding :=
      IsOpenImmersion.isoOfRangeEq_hom_comp ..
    have heV : eV.inv ≫ Y.obj.ofRestrict V.isOpenEmbedding = CY.hom :=
      IsOpenImmersion.isoOfRangeEq_inv_comp ..
    rw [heV, ← presentationLimitPreAdicSpacePairComap_def, hsq, ← Category.assoc, heU]

/-- **Chart refinement over a prescribed target chart for `LocallyOfWeaklyFiniteType`**: given
`f : X ⟶ Y` locally of weakly finite type, a complete affinoid open `CY` of `Y` and a point `x`
of `X` with `f(x)` in the image of `CY`, there are a rational localisation `CY₁` of `CY` and a
complete affinoid open `CX` of `X` containing `x` over which `f` is induced by a morphism of Huber
pairs `CY₁ → CX` whose ring homomorphism is topologically of finite type. -/
theorem LocallyOfWeaklyFiniteType.exists_openImmersion_over_rationalLocalization {f : X ⟶ Y}
    (hf : LocallyOfWeaklyFiniteType f) (CY : CompleteAffinoidOpen Y.obj) (x : X.obj)
    {a₀ : CY.space} (ha₀ : CY.hom.base a₀ = f.hom.base x) :
    ∃ (TA : Finset CY.Ring) (sA : CY.Ring)
      (hTA : IsOpen (Ideal.span (TA : Set CY.Ring) : Set CY.Ring))
      (CX : CompleteAffinoidOpen X.obj)
      (β : Pair.Hom (CY.rationalLocalization TA sA hTA).pair CX.pair)
      (_ : IsTopologicallyFiniteType β.toRingHom) (c₀ : CX.space), CX.hom.base c₀ = x ∧
        (CY.rationalLocalization TA sA hTA).pairComap CX β ≫
          (CY.rationalLocalization TA sA hTA).hom = CX.hom ≫ f.hom := by
  obtain ⟨CY', CX₀, φ', hφ', c₀₀, hc₀₀, hsq'⟩ := hf.exists_complete_openImmersion_chart x
  obtain ⟨TA, sA, hTA, -, a₁, α₁, ha₁, hsq_α⟩ := exists_ofRationalLocalization_lift
    CY.pairOfDefinition CY.le_plus CY.isSheaf CY.hom CY' (𝟙 _)
    (by rw [Category.comp_id, ha₀, ← hc₀₀, ← CY'.pairComap_comp_hom_base CX₀ φ' hsq' c₀₀])
  obtain ⟨TC, sC, hTC, β, c₁, hc₁, hsq, hβα⟩ :=
    exists_rationalLocalization_lift_sq (f := f.hom) (g := 𝟙 Y.obj) CY'
      (CY.rationalLocalization TA sA hTA) CX₀ α₁ φ' (ha₁.trans ha₀) hc₀₀ hsq_α (by simpa using hsq')
  refine ⟨TA, sA, hTA, CX₀.rationalLocalization TC sC hTC, β, ?_, c₁, hc₁, hsq⟩
  -- `β ∘ α₁` is `φ'` followed by a rational localisation, so `β` is topologically of finite type
  have hring := congrArg Pair.Hom.toRingHom hβα
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp] at hring
  exact IsTopologicallyFiniteType.of_comp
    (hring ▸ (isTopologicallyFiniteType_toRationalLocalizationHom CX₀.pairOfDefinition
      CX₀.le_plus CX₀.isSheaf CX₀.hom TC sC hTC).isTopologicallyFiniteType_toRingHom.comp hφ')
    α₁.continuous_toRingHom β.continuous_toRingHom

/-- **Composition of morphisms locally of weakly finite type** (Huber 1996, §1.2): if
`f : X ⟶ Y` and `g : Y ⟶ Z` are locally of weakly finite type, then so is `f ≫ g`. -/
theorem LocallyOfWeaklyFiniteType.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : LocallyOfWeaklyFiniteType f) (hg : LocallyOfWeaklyFiniteType g) :
    LocallyOfWeaklyFiniteType (f ≫ g) := by
  refine locallyOfWeaklyFiniteType_of_forall_openImmersion_sq fun x ↦ ?_
  obtain ⟨CZ, CY, ψ, hψ, b₀, hb₀, hsq_g⟩ := hg.exists_complete_openImmersion_chart (f.hom.base x)
  obtain ⟨TB, sB, hTB, CX, β, hβ, c₀, hc₀, hsq_f⟩ :=
    hf.exists_openImmersion_over_rationalLocalization CY x hb₀
  refine ⟨CZ, CX, β.comp ((CY.rationalLocalizationHom TB sB hTB).comp ψ), ?_, c₀, hc₀, by
    rw [ObjectProperty.FullSubcategory.comp_hom]
    exact CZ.pairComap_comp_rationalLocalization_sq CY hTB CX ψ β hsq_g hsq_f⟩
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp]
  exact hβ.comp ((isTopologicallyFiniteType_toRationalLocalizationHom CY.pairOfDefinition
    CY.le_plus CY.isSheaf CY.hom TB sB hTB).isTopologicallyFiniteType_toRingHom.comp hψ)

/-- `LocallyOfWeaklyFiniteType` is stable under composition. -/
instance LocallyOfWeaklyFiniteType.isStableUnderComposition :
    LocallyOfWeaklyFiniteType.{u}.IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

/-- `LocallyOfWeaklyFiniteType` is multiplicative: it contains identities and is stable under
composition. -/
instance LocallyOfWeaklyFiniteType.isMultiplicative :
    LocallyOfWeaklyFiniteType.{u}.IsMultiplicative where

end Composition

end AdicSpace

end TauCeti
