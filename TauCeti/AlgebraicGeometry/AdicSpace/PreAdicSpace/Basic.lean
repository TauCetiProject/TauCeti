/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.Algebra.Category.Ring.Colimits
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic
public import TauCeti.Topology.Category.TopCommRingCat.CompleteSeparated.Basic

/-!
# Pre-adic spaces

A pre-adic space has a presheaf of complete separated topological rings, local ring stalks,
and a valuation on the residue field at every point. The valuation is a point of the valuation
spectrum, so it is specified only up to equivalence. Stalks and residue fields are taken after
forgetting the topology on the rings; no topology is imposed on a stalk.

This is the object-level input for morphisms of pre-adic spaces and for the sheafy full
subcategory.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, §8.1.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace TauCeti

universe u

/-- A topological space with a presheaf of complete separated topological commutative rings,
local stalks, and a valuation on each stalk's residue field. Stalks are formed after forgetting
the topology on sections. -/
structure PreAdicSpace where
  /-- The underlying presheafed space of complete separated topological rings. -/
  toPresheafedSpace : AlgebraicGeometry.PresheafedSpace
    CompleteSeparatedTopCommRingCat.{u}
  /-- Every stalk of the underlying ring presheaf is local. -/
  isLocalRing : ∀ x : toPresheafedSpace,
    IsLocalRing (((TopCommRingCat.isCompleteSeparated.ι ⋙
      forget₂ TopCommRingCat CommRingCat).mapPresheaf.obj toPresheafedSpace).presheaf.stalk x)
  /-- The valuation of the residue field at each point. -/
  valuation : ∀ x : toPresheafedSpace,
    letI := isLocalRing x
    ValuationSpectrum (IsLocalRing.ResidueField
      (((TopCommRingCat.isCompleteSeparated.ι ⋙
        forget₂ TopCommRingCat CommRingCat).mapPresheaf.obj toPresheafedSpace).presheaf.stalk x))

namespace PreAdicSpace

/-- The underlying topological space of a pre-adic space. -/
abbrev toTopCat (X : PreAdicSpace.{u}) : TopCat := X.toPresheafedSpace.carrier

/-- Points of a pre-adic space are points of its underlying topological space. -/
instance : CoeSort PreAdicSpace.{u} (Type u) := ⟨fun X => X.toTopCat⟩

/-- The presheafed space obtained by forgetting the topology on the sections. -/
noncomputable abbrev toRingPresheafedSpace (X : PreAdicSpace.{u}) :
    AlgebraicGeometry.PresheafedSpace CommRingCat.{u} :=
  (TopCommRingCat.isCompleteSeparated.ι ⋙
    forget₂ TopCommRingCat CommRingCat).mapPresheaf.obj X.toPresheafedSpace

/-- The underlying ring presheaf has local stalks. -/
instance (X : PreAdicSpace.{u}) (x : X) :
    IsLocalRing (X.toRingPresheafedSpace.presheaf.stalk x) := X.isLocalRing x

/-- The valuation on the stalk at `x`: the residue-field valuation pulled back along the
residue map. Its support is the maximal ideal of the stalk, so it is a valuation on the stalk
in Wedhorn's sense, and it determines `X.valuation x`. -/
noncomputable def stalkValuation (X : PreAdicSpace.{u}) (x : X) :
    ValuationSpectrum (X.toRingPresheafedSpace.presheaf.stalk x) :=
  ValuationSpectrum.comap (IsLocalRing.residue _) (X.valuation x)

/-- The stalk valuation is the residue-field valuation pulled back along the residue map. -/
theorem stalkValuation_def (X : PreAdicSpace.{u}) (x : X) :
    X.stalkValuation x = ValuationSpectrum.comap (IsLocalRing.residue _) (X.valuation x) := by
  rfl

/-- The valuation of the residue field `k(x)` compares residues as the stalk valuation compares
germs. -/
theorem valuation_vle_residue_iff (X : PreAdicSpace.{u}) (x : X)
    (f g : X.toRingPresheafedSpace.presheaf.stalk x) :
    (X.valuation x).toValuativeRel.vle (IsLocalRing.residue _ f) (IsLocalRing.residue _ g) ↔
      (X.stalkValuation x).toValuativeRel.vle f g := by
  rw [stalkValuation_def, ValuationSpectrum.comap_vle]

/-- An element of the stalk `𝒪_{X,x}` has residue in the valuation ring `k(x)⁺` of the residue
field exactly when its stalk valuation is at most `1`. -/
theorem residue_mem_valuationSubring_iff (X : PreAdicSpace.{u}) (x : X)
    (f : X.toRingPresheafedSpace.presheaf.stalk x) :
    IsLocalRing.residue _ f ∈ (X.valuation x).valuation.valuationSubring ↔
      (X.stalkValuation x).toValuativeRel.vle f 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← map_one (X.valuation x).valuation,
    ValuationSpectrum.valuation_le_iff, ← map_one (IsLocalRing.residue _),
    valuation_vle_residue_iff]

/-- The support of the stalk valuation is the maximal ideal of the stalk. -/
@[simp]
theorem supp_stalkValuation (X : PreAdicSpace.{u}) (x : X) :
    (X.stalkValuation x).supp = IsLocalRing.maximalIdeal _ := by
  rw [stalkValuation_def, ValuationSpectrum.supp_comap,
    Ideal.eq_bot_of_prime (X.valuation x).supp, ← RingHom.ker_eq_comap_bot,
    IsLocalRing.ker_residue]

/-- Two points of the valuation spectrum of the residue field at `x` agreeing after pullback
to the stalk are equal. -/
theorem valuation_eq_of_comap_residue_eq (X : PreAdicSpace.{u}) (x : X)
    {w : ValuationSpectrum (IsLocalRing.ResidueField (X.toRingPresheafedSpace.presheaf.stalk x))}
    (hw : ValuationSpectrum.comap (IsLocalRing.residue _) w = X.stalkValuation x) :
    w = X.valuation x :=
  ValuationSpectrum.comap_injective IsLocalRing.residue_surjective
    (hw.trans (X.stalkValuation_def x))

/-- Applying the germ map over an open `U` containing `x` to `(m : 𝒪_X(U))` yields
`(m : 𝒪_{X,x})`. -/
theorem germ_natCast (X : PreAdicSpace.{u}) {U : Opens X} (x : X) (hx : x ∈ U) (m : ℕ) :
    X.toRingPresheafedSpace.presheaf.germ U x hx
      (m : (X.toPresheafedSpace.presheaf.obj (Opposite.op U)).obj) =
      (m : X.toRingPresheafedSpace.presheaf.stalk x) :=
  map_natCast (X.toRingPresheafedSpace.presheaf.germ U x hx).hom m

/-- If `(m : 𝒪_X(U))` is a unit over an open `U` containing `x`, then `(m : 𝒪_{X,x})` is a unit
in the stalk at `x`. -/
theorem isUnit_natCast_stalk {X : PreAdicSpace.{u}} {U : Opens X} {m : ℕ}
    (hm : IsUnit (m : (X.toPresheafedSpace.presheaf.obj (Opposite.op U)).obj))
    {x : X} (hx : x ∈ U) :
    IsUnit (m : X.toRingPresheafedSpace.presheaf.stalk x) :=
  X.germ_natCast x hx m ▸ hm.map (X.toRingPresheafedSpace.presheaf.germ U x hx).hom

end PreAdicSpace

end TauCeti

end
