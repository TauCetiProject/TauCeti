/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Predicates on group schemes holding after base change to an fppf cover

Let `P` be a predicate on group schemes over every base scheme, invariant under isomorphism and
stable under base change. A group scheme `G` over `S` satisfies `P` *fppf-locally* when there is
an fppf cover `{Uᵢ ⟶ S}` such that every base change `G_{Uᵢ}` satisfies `P`. Groups of
multiplicative type and tori (`TauCeti.GroupScheme.IsMultiplicativeType`,
`TauCeti.GroupScheme.IsTorus`) are defined this way from diagonalizable groups and split tori.

This file proves the formal properties of this construction, for an arbitrary such `P`:

* `TauCeti.GroupScheme.exists_cover_of_mem`: if `G` satisfies `P`, it does so fppf-locally,
  over the trivial cover.
* `TauCeti.GroupScheme.exists_cover_of_finite_baseChange`: over a field `k`, if `G` satisfies `P`
  after base change to a finite extension `L` of `k`, it does so fppf-locally, over the cover
  `Spec L ⟶ Spec k`.
* `TauCeti.GroupScheme.prop_of_baseChange_of_comp_eq_id`: `G` satisfies `P` if it does after
  base change along a morphism with a section.
* `TauCeti.GroupScheme.exists_cover_iff_of_isAlgClosed`: over an algebraically closed field,
  holding fppf-locally is the same as holding.
* `TauCeti.GroupScheme.exists_cover_of_iso`: holding fppf-locally is invariant under isomorphism.
* `TauCeti.GroupScheme.exists_cover_baseChange`: holding fppf-locally is stable under base change,
  since an fppf cover pulls back to an fppf cover.
* `TauCeti.GroupScheme.exists_cover_of_cover`: holding fppf-locally is fppf-local on the base,
  since fppf covers of the members of an fppf cover compose to an fppf cover.
* `TauCeti.GroupScheme.exists_cover_tensorObj`: if `P` is stable under products, so is holding
  fppf-locally, over a common refinement of the two covers.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}} (P : ∀ {T : Scheme.{u}}, Grp (Over T) → Prop)
  (hiso : ∀ {T : Scheme.{u}} {G H : Grp (Over T)}, (G ≅ H) → P G → P H)
  (hbc : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) {G : Grp (Over T)}, P G →
    P ((Over.pullback f).mapGrp.obj G))

include hbc in
/-- A predicate stable under base change holds after base change to the trivial cover. -/
theorem exists_cover_of_mem {G : Grp (Over S)} (hG : P G) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G) :=
  ⟨Scheme.Hom.cover (P := (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
    (𝟙 S) ⟨inferInstance, inferInstance⟩, fun _ ↦ hbc _ hG⟩

/-- Let `L` be a finite extension of a field `k`. A predicate holding for the base change of a
group scheme `G` over `Spec k` to `Spec L` holds after base change to the members of an fppf cover
of `Spec k`, the single morphism `Spec L ⟶ Spec k`. -/
theorem exists_cover_of_finite_baseChange {k : Type u} [Field k] (L : Type u) [Field L]
    [Algebra k L] [FiniteDimensional k L] {G : Grp (Over (Spec (.of k)))}
    (hG : P ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))).mapGrp.obj G)) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (Spec (.of k)),
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G) := by
  let f : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hf : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact ⟨Scheme.Hom.cover
    (P := (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})) f
    ⟨inferInstance, hf⟩, fun _ ↦ hG⟩

include hiso hbc in
/-- Let `P` be invariant under isomorphism and stable under base change. If `f : T ⟶ S` has a
section and the base change of `G` along `f` satisfies `P`, then `G` satisfies `P`. -/
theorem prop_of_baseChange_of_comp_eq_id {T : Scheme.{u}} {f : T ⟶ S} {s : S ⟶ T}
    (hs : s ≫ f = 𝟙 S) {G : Grp (Over S)} (hG : P ((Over.pullback f).mapGrp.obj G)) : P G :=
  -- Base change along `f` and then along `s` is base change along the identity.
  hiso ((Over.mapGrpPullbackCompOfEq s hs).app G ≪≫
    (Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).app G) (hbc s hG)

include hiso hbc in
/-- Let `P` be invariant under isomorphism and stable under base change. A group scheme over an
algebraically closed field `K` satisfies `P` after base change to the members of an fppf cover of
`Spec K` exactly when it satisfies `P`. -/
theorem exists_cover_iff_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    {G : Grp (Over (Spec (.of K)))} :
    (∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (Spec (.of K)),
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G)) ↔ P G :=
  ⟨fun ⟨𝒰, h⟩ ↦
    -- Some member of the cover has a section.
    let ⟨i, _, hs⟩ := 𝒰.exists_comp_eq_id_of_isAlgClosed
    prop_of_baseChange_of_comp_eq_id P hiso hbc hs (h i),
    exists_cover_of_mem P hbc⟩

include hiso in
/-- Holding after base change to an fppf cover is invariant under isomorphism. -/
theorem exists_cover_of_iso {G H : Grp (Over S)} (e : G ≅ H)
    (hG : ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G)) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj H) :=
  let ⟨𝒰, h⟩ := hG
  ⟨𝒰, fun i ↦ hiso ((Over.pullback (𝒰.f i)).mapGrp.mapIso e) (h i)⟩

include hiso hbc in
/-- Holding after base change to an fppf cover is stable under base change: the cover pulls back
to an fppf cover. -/
theorem exists_cover_baseChange {S' : Scheme.{u}} (f : S' ⟶ S) {G : Grp (Over S)}
    (hG : ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G)) :
    ∃ 𝒱 : Scheme.Cover.{u} Scheme.fppfPrecoverage S',
      ∀ j, P ((Over.pullback (𝒱.f j)).mapGrp.obj ((Over.pullback f).mapGrp.obj G)) := by
  obtain ⟨𝒰, h⟩ := hG
  -- Over `S' ×_S Uᵢ`, base change along `f` and then the first projection is base change along
  -- `Uᵢ ⟶ S` and then the second projection.
  exact ⟨𝒰.pullback₁ f, fun i ↦ hiso
    ((Over.mapGrpPullbackCompOfEq (pullback.snd _ _) rfl).app G ≪≫
      ((Over.mapGrpPullbackCompOfEq (pullback.fst _ _) pullback.condition).app G).symm)
    (hbc (pullback.snd _ _) (h i))⟩

include hiso in
/-- A predicate holding after base change to an fppf cover of each member of an fppf cover holds
after base change to the composite fppf cover. -/
theorem exists_cover_of_cover {G : Grp (Over S)}
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, ∃ 𝒱 : Scheme.Cover.{u} Scheme.fppfPrecoverage (𝒰.X i),
      ∀ j, P ((Over.pullback (𝒱.f j)).mapGrp.obj ((Over.pullback (𝒰.f i)).mapGrp.obj G))) :
    ∃ 𝒲 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ k, P ((Over.pullback (𝒲.f k)).mapGrp.obj G) := by
  choose 𝒱 h𝒱 using h
  exact ⟨Precoverage.ZeroHypercover.bind (J := Scheme.fppfPrecoverage) 𝒰 𝒱, fun ⟨i, j⟩ ↦
    hiso ((Over.mapGrpPullbackComp ((𝒱 i).f j) (𝒰.f i)).app G).symm (h𝒱 i j)⟩

include hiso hbc in
/-- A predicate stable under products, holding for `G` and for `H` after base change to the members
of fppf covers, holds for `G ⊗ H` after base change to the members of a common refinement. -/
theorem exists_cover_tensorObj
    (hprod : ∀ {T : Scheme.{u}} {G H : Grp (Over T)}, P G → P H → P (G ⊗ H))
    {G H : Grp (Over S)}
    (hG : ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G))
    (hH : ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj H)) :
    ∃ 𝒲 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ k, P ((Over.pullback (𝒲.f k)).mapGrp.obj (G ⊗ H)) := by
  obtain ⟨𝒰, hG⟩ := hG
  -- Over each member `Uᵢ` of a cover on which `G` satisfies `P`, pull back a cover on which `H`
  -- does; `G` still satisfies `P` over its members, and base change carries `G ⊗ H` to the
  -- product of base changes.
  refine exists_cover_of_cover P hiso 𝒰 fun i ↦ ?_
  obtain ⟨𝒱, h𝒱⟩ := exists_cover_baseChange P hiso hbc (𝒰.f i) hH
  exact ⟨𝒱, fun j ↦ hiso
    (Functor.Monoidal.μIso (Over.pullback (𝒱.f j)).mapGrp _ _ ≪≫
      (Over.pullback (𝒱.f j)).mapGrp.mapIso
        (Functor.Monoidal.μIso (Over.pullback (𝒰.f i)).mapGrp G H))
    (hprod (hbc _ (hG i)) (h𝒱 j))⟩

end TauCeti.GroupScheme
