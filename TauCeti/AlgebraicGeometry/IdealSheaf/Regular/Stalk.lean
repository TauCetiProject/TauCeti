/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.RingTheory.Regular.Localization.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Spreading a regular sequence from a stalk

A regular sequence generating the stalk of an ideal sheaf gives generators of the same
length on an affine neighborhood.
-/

public section

open CategoryTheory Opposite RingTheory.Sequence

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- A regular sequence generating the stalk ideal at a point in the support spreads to
an affine neighborhood with the same length. -/
theorem exists_isRegular_ofList_eq_ideal_of_stalkIdeal
    (I : X.IdealSheafData) {x : X} (hx : x ∈ I.support)
    {rs : List (X.presheaf.stalk x)} (hr : IsRegular (X.presheaf.stalk x) rs)
    (hI : Ideal.ofList rs = I.stalkIdeal x) :
    ∃ V : X.affineOpens, x ∈ V.val ∧ ∃ us : List Γ(X, V),
      us.length = rs.length ∧ IsRegular Γ(X, V) us ∧ I.ideal V = Ideal.ofList us := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : X.affineOpens := ⟨U, hU⟩
  let p := hU.primeIdealOf ⟨x, hxU⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian W
  have hmap : Ideal.ofList rs = (I.ideal W).map (algebraMap Γ(X, U) (X.presheaf.stalk x)) := by
    exact hI.trans (I.stalkIdeal_eq_map W x hxU)
  obtain ⟨us, hlen, r, hrp, hrgen⟩ :=
    hr.exists_notMem_forall_isWeaklyRegular_map p.asIdeal hmap
  let V := X.affineBasicOpen (U := W) r
  have hxV : x ∈ V.val := (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU⟩ r).mpr hrp
  have := hU.isLocalization_basicOpen r
  let f := algebraMap Γ(X, U) Γ(X, X.basicOpen r)
  obtain ⟨hweak, hgen⟩ := hrgen (.powers r) Γ(X, X.basicOpen r)
    (IsLocalization.Away.algebraMap_isUnit r)
  have he : I.ideal V = Ideal.ofList (us.map f) :=
    (I.map_ideal_basicOpen W r).symm.trans hgen.symm
  have hproper : I.ideal V ≠ ⊤ := by
    intro ht
    have hp := (I.mem_support_iff_ideal_le_primeIdealOf V hxV).mp hx
    rw [ht, top_le_iff] at hp
    exact (V.property.primeIdealOf ⟨x, hxV⟩).isPrime.ne_top hp
  refine ⟨V, hxV, us.map f, (List.length_map ..).trans hlen, ⟨hweak, ?_⟩, he⟩
  rw [smul_eq_mul, Ideal.mul_top]
  intro ht
  exact hproper (he.trans ht.symm)

/-- At a point of a smooth closed subscheme over a field, the ambient stalk modulo
the stalk ideal of that subscheme is a regular local ring. -/
theorem isRegularLocalRing_quotient_stalkIdeal_of_smooth {k : Type u} [Field k]
    {X : Scheme.{u}} (P : X.IdealSheafData) (f : X ⟶ Spec (.of k))
    [Smooth (P.subschemeι ≫ f)] {x : X} (hx : x ∈ P.support) :
    IsRegularLocalRing (X.presheaf.stalk x ⧸ P.stalkIdeal x) := by
  obtain ⟨y, rfl⟩ : x ∈ Set.range P.subschemeι := by rwa [P.range_subschemeι]
  have : IsRegularLocalRing (P.subscheme.presheaf.stalk y) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (P.subschemeι ≫ f) y
  exact IsRegularLocalRing.of_ringEquiv (P.stalkQuotientStalkIdealEquiv y).symm

end AlgebraicGeometry.Scheme.IdealSheafData
