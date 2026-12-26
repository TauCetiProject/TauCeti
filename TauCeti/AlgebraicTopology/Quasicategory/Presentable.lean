/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Generation
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Retract
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Initial
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge

/-!
# Accessible and presentable quasicategories

We use a small set of vertices to specify the full subcategory of generators. Its mapping
spaces have small Kan models by local smallness. Generation means that each object, up to
equivalence, is the colimit of a small filtered diagram with values among the generators.
The diagrams and colimits are taken in the quasicategory itself.

At a fixed regular cardinal, the compact objects are exactly the retracts of these generators
in the homotopy category. A presentable quasicategory admits all small colimits and such a
presentation at some regular cardinal, which need not be the first infinite cardinal.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.2 and §5.5.1.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} {κ : Cardinal.{w}}

/-- The vertices in `S` generate `C` under small `κ`-filtered colimits. The condition on
vertices of the diagram says that it factors through the full subcategory on `S`. -/
def GeneratesUnderCardinalFilteredColimits (S : Set (C _⦋0⦌)) (κ : Cardinal.{w}) : Prop :=
  ∀ x : C _⦋0⦌, ∃ K : SSet.{u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧ K.IsCardinalFiltered κ ∧
    ∃ p : K ⟶ C, (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧
      ∃ c : (coslice p) _⦋0⦌, coslice.IsColimit p c ∧
        Nonempty (mk x ≅ mk ((coslice.π p).app _ c))

/-- Unpack generation into a presentation of each vertex by a small filtered diagram. -/
theorem generatesUnderCardinalFilteredColimits_iff (S : Set (C _⦋0⦌)) (κ : Cardinal.{w}) :
    GeneratesUnderCardinalFilteredColimits S κ ↔
    ∀ x : C _⦋0⦌, ∃ K : SSet.{u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧ K.IsCardinalFiltered κ ∧
      ∃ p : K ⟶ C, (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧
        ∃ c : (coslice p) _⦋0⦌, coslice.IsColimit p c ∧
          Nonempty (mk x ≅ mk ((coslice.π p).app _ c)) := Iff.rfl

variable [Quasicategory C]

/-- The whole quasicategory generates itself, using diagrams indexed by the point. -/
theorem generatesUnderCardinalFilteredColimits_univ (C : SSet.{u}) [Quasicategory C]
    (κ : Cardinal.{w}) :
    GeneratesUnderCardinalFilteredColimits (Set.univ : Set (C _⦋0⦌)) κ := by
  intro x
  have (n : ℕ) : Small.{w} ((Δ[0] : SSet.{u}) _⦋n⦌) :=
    small_of_injective stdSimplex.objEquiv.injective
  obtain ⟨c, hc⟩ := coslice.exists_isColimit_const x
  refine ⟨Δ[0], inferInstance, inferInstance, const x, fun _ ↦ Set.mem_univ _, c, hc, ?_⟩
  let k := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have he := (coslice.isColimit_iff_isEquivalence_edge c k).1 hc
  have := he.isIso_homotopyCategoryHomMk
  simpa using (show Nonempty (mk ((const x : Δ[0] ⟶ C).app _ k) ≅
    mk ((coslice.π _).app _ c)) from ⟨asIso (homMk (coslice.edge c k))⟩)

/-- For a generating family of compact objects, the compact objects are precisely
the retracts of members of the family. -/
theorem GeneratesUnderCardinalFilteredColimits.isCardinalCompact_iff {S : Set (C _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits S κ)
    (hc : ∀ y ∈ S, IsCardinalCompact y κ) (x : C _⦋0⦌) :
    IsCardinalCompact x κ ↔ ∃ y ∈ S, Nonempty (Retract (mk x) (mk y)) := by
  constructor
  · intro hx
    obtain ⟨K, _, _, p, hp, c, h, ⟨i⟩⟩ := hS x
    have : IsCardinalCompact ((coslice.π p).app _ c) κ :=
      IsCardinalCompact.of_retract (Retract.ofIso i.symm)
    obtain ⟨k, ⟨r⟩⟩ := IsCardinalCompact.exists_retract κ h
    exact ⟨_, hp k, ⟨(Retract.ofIso i).trans r⟩⟩
  · rintro ⟨y, hy, ⟨r⟩⟩
    have := hc y hy
    exact IsCardinalCompact.of_retract r

/-- A `κ`-accessible quasicategory is locally small, admits small `κ`-filtered colimits
and is generated under them by a small full subcategory of `κ`-compact objects. -/
class IsCardinalAccessible (C : SSet.{u}) [Quasicategory C] (κ : Cardinal.{w}) : Prop where
  /-- The accessibility cardinal is infinite and regular. -/
  isRegular : κ.IsRegular
  /-- Mapping spaces have small Kan models. -/
  isLocallySmall : IsLocallySmall.{w} C
  /-- Small filtered diagrams of the indicated cardinal have colimits. -/
  hasCardinalFilteredColimits : HasCardinalFilteredColimits C κ
  /-- A small family of compact objects generates under filtered colimits. -/
  exists_generators : ∃ S : Set (C _⦋0⦌), Small.{w} S ∧
    (∀ y ∈ S, IsCardinalCompact y κ) ∧ GeneratesUnderCardinalFilteredColimits S κ

/-- A quasicategory is accessible if it is accessible at some regular cardinal. -/
@[univ_out_params, pp_with_univ]
class IsAccessible (C : SSet.{u}) [Quasicategory C] : Prop where
  /-- There is an accessibility cardinal in the given universe. -/
  exists_cardinal : ∃ κ : Cardinal.{w}, IsCardinalAccessible C κ

/-- A presentable quasicategory is accessible and admits all small colimits. -/
@[univ_out_params, pp_with_univ]
class IsPresentable (C : SSet.{max w u}) [Quasicategory C] : Prop
    extends IsAccessible.{w} C, HasColimitsOfSize.{w, u} C

/-- An accessible quasicategory has small mapping spaces. -/
theorem IsAccessible.isLocallySmall (C : SSet.{u}) [Quasicategory C] [IsAccessible.{w} C] :
    IsLocallySmall.{w} C := by
  obtain ⟨_, h⟩ := exists_cardinal.{w} (C := C)
  exact h.isLocallySmall

/-- At an accessibility cardinal the full subcategory of compact objects is generated
under retracts by a small family. -/
theorem IsCardinalAccessible.exists_retract_generators (C : SSet.{u}) [Quasicategory C]
    (κ : Cardinal.{w}) [IsCardinalAccessible C κ] :
    ∃ S : Set (C _⦋0⦌), Small.{w} S ∧ ∀ x : C _⦋0⦌,
      IsCardinalCompact x κ ↔
        ∃ y ∈ S, Nonempty (Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y)) := by
  obtain ⟨S, hS, h, hg⟩ := exists_generators (C := C) (κ := κ)
  exact ⟨S, hS, hg.isCardinalCompact_iff h⟩

/-- The point is accessible at every regular cardinal, in any indexing universe. -/
theorem isCardinalAccessible_stdSimplex_zero (hκ : κ.IsRegular) :
    IsCardinalAccessible (Δ[0] : SSet.{u}) κ where
  isRegular := hκ
  isLocallySmall := by
    let e := stdSimplex.isTerminalUliftFunctorObj₀.{u, w}.uniqueUpToIso
      stdSimplex.isTerminalUliftFunctorObj₀.{w, u}
    exact (isLocallySmall_uliftFunctor_obj_iff.{w, u, w}).1
      ((isLocallySmall_iff_of_iso.{w} e).1
        ((isLocallySmall_uliftFunctor_obj_iff.{w, w, u}).2 inferInstance))
  hasCardinalFilteredColimits := inferInstance
  exists_generators := ⟨Set.univ, inferInstance, fun y _ ↦
    isCardinalCompact_of_isTerminal stdSimplex.isTerminalObj₀ y hκ.aleph0_le,
    generatesUnderCardinalFilteredColimits_univ _ _⟩

/-- The terminal quasicategory is presentable. -/
instance isPresentable_stdSimplex_zero :
    IsPresentable.{w, u} (Δ[0] : SSet.{max w u}) where
  exists_cardinal := ⟨_, isCardinalAccessible_stdSimplex_zero Cardinal.isRegular_aleph0⟩
  toHasColimitsOfSize := inferInstance

end SSet
