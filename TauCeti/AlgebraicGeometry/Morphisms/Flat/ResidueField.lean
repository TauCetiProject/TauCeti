/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Mono

/-!
# Points of a scheme with flat residue field

For a point `x` of a scheme `X`, the morphism `Spec κ(x) ⟶ X` is flat exactly when the local ring
`𝒪_{X,x}` is a field. The generic points of the irreducible components of a reduced scheme have this
property, so every nonempty reduced scheme has such a point.

## Main results

* `AlgebraicGeometry.Scheme.flat_fromSpecResidueField_iff`: the criterion.
* `AlgebraicGeometry.Scheme.exists_flat_fromSpecResidueField`: a nonempty reduced scheme has a point
  `x` with `Spec κ(x) ⟶ X` flat.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The morphism `Spec κ(x) ⟶ X` is flat exactly when the local ring of `X` at `x` is a field. -/
theorem flat_fromSpecResidueField_iff {x : X} :
    Flat (X.fromSpecResidueField x) ↔ IsField (X.presheaf.stalk x) := by
  refine ⟨fun _ ↦ ?_, fun hx ↦ ?_⟩
  · -- The local homomorphism from `𝒪_{X,x}` to the local ring of `Spec κ(x)`, which is a field, is
    -- faithfully flat, hence injective.
    obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
    let f := X.fromSpecResidueField x
    have hf : f s = x := X.fromSpecResidueField_apply x s
    have hs : IsField ((Spec (X.residueField x)).presheaf.stalk s) :=
      isField_stalk_of_closure_mem_irreducibleComponents _ s (by
        rw [Set.eq_univ_of_forall (s := closure {s}) fun t ↦
          Subsingleton.elim s t ▸ subset_closure rfl, irreducibleComponents_eq_singleton]
        rfl)
    have hinj := (f.faithfullyFlat_stalkMap s (Flat.stalkMap f s)).injective
    suffices h : IsField (X.presheaf.stalk (f s)) from hf ▸ h
    rw [isField_iff_maximalIdeal_eq, eq_bot_iff]
    intro a ha
    refine hinj ?_
    rw [map_zero]
    have hu := (map_mem_nonunits_iff (f.stalkMap s).hom a).2 ha
    by_contra h
    let _ := hs.toField
    exact hu (IsUnit.mk0 _ h)
  · have := isIso_residue_of_isField hx
    exact inferInstanceAs (Flat (Spec.map (X.residue x) ≫ X.fromSpecStalk x))

variable (X) in
/-- A nonempty reduced scheme has a point `x` such that `Spec κ(x) ⟶ X` is flat, for instance the
generic point of an irreducible component. -/
theorem exists_flat_fromSpecResidueField [Nonempty X] [IsReduced X] :
    ∃ x : X, Flat (X.fromSpecResidueField x) := by
  obtain ⟨y⟩ := ‹Nonempty X›
  obtain ⟨x, hx⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := y))
    isClosed_irreducibleComponent
  exact ⟨x, flat_fromSpecResidueField_iff.2 (isField_stalk_of_closure_mem_irreducibleComponents _ x
    (hx.def ▸ irreducibleComponent_mem_irreducibleComponents y))⟩

end AlgebraicGeometry.Scheme
