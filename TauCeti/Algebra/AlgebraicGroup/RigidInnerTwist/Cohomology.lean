/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RigidInnerTwist.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CentralRestriction

/-!
# The cohomology class of a rigid inner twist

Let `G` be an affine group over a field `k`, let `L/k` be a field extension, and let
`π : W → Gal(L/k)` be a homomorphism with kernel `N`. A rigid inner twist `(G', ψ, z)` of `G`
realized by `Z ⊆ G(L)` has a class `[z]` in the set `H¹(N → W, Z → G)` of the classes in
`H¹(W, G(L))` of the cocycles with values in `Z` on `N`.

Suppose that `k` is the fixed field of `Gal(L/k)` and that `W` acts on `G(L)` through a surjective
`π`. Then two rigid inner twists are isomorphic exactly when their classes are equal, so the
isomorphism classes embed in `H¹(N → W, Z → G)`. For a commutative group `G` the embedding is a
bijection.

## Main definitions

* `TauCeti.RigidInnerTwist.cohomologyClass`: the class `[z]` of `(G', ψ, z)`.
* `TauCeti.RigidInnerTwist.isoClassToH1`: the class as a function of the isomorphism class.

## Main results

* `TauCeti.RigidInnerTwist.coe_cohomologyClass_map`: pullback induces the usual map on classes.
* `TauCeti.RigidInnerTwist.nonempty_iso_iff`: isomorphism is equality of cohomology classes.
* `TauCeti.RigidInnerTwist.isoClassToH1_injective`: isomorphism classes embed in
  `H¹(N → W, Z → G)`.
* `TauCeti.RigidInnerTwist.isoClassToH1_bijective`: for commutative `G` this is a bijection.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
-/

public section

open CategoryTheory

namespace TauCeti.RigidInnerTwist

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L]
  [Algebra k L] {W : Type*} [Group W] [TopologicalSpace W]
  [MulDistribMulAction W (GaloisPoints k H L)] {π : W →* (L ≃ₐ[k] L)}
  {Z : Subgroup (GaloisPoints k H L)} {P Q : RigidInnerTwist H π Z}

/-- The class in `H¹(N → W, Z → G)` of the cocycle of a rigid inner twist, for the kernel `N` of
`W → Gal(L/k)`. -/
noncomputable def cohomologyClass (P : RigidInnerTwist H π Z) :
    (NonabelianH1.centralRestriction π.ker Z : Set (NonabelianH1 W (GaloisPoints k H L))) :=
  ⟨.mk P.cocycle,
    NonabelianH1.mem_centralRestriction_iff.2 ⟨P.cocycle, P.cocycle_mem, rfl⟩⟩

/-- The cohomology class of `(G', ψ, z)` is the class of `z`. -/
-- Keep the cocycle representative out of simp, so coe_cohomologyClass_ofPure can normalize
-- inflation directly to the map on classes in PureInnerTwist/Cohomology.
theorem coe_cohomologyClass (P : RigidInnerTwist H π Z) :
    (P.cohomologyClass : NonabelianH1 W (GaloisPoints k H L)) = .mk P.cocycle :=
  (rfl)

/-- The underlying class of the rigid inner twist `(G, id, z)` of a commutative group is
the class of `z`. -/
@[simp]
theorem coe_cohomologyClass_ofIsCocomm [Coalgebra.IsCocomm k H] (π : W →* (L ≃ₐ[k] L))
    (Z : Subgroup (GaloisPoints k H L)) (z : NonabelianH1.Cocycle W (GaloisPoints k H L))
    (hz : ∀ n ∈ π.ker, z n ∈ Z) :
    ((ofIsCocomm π Z z hz).cohomologyClass : NonabelianH1 W (GaloisPoints k H L)) = .mk z := by
  rw [coe_cohomologyClass, ofIsCocomm_cocycle]

/-- Pulling a rigid inner twist back along a compatible homomorphism over the Galois group
and enlarging the subgroup induces the usual map on the underlying cohomology class. -/
-- Rewrite explicitly here. Since ofPure is transparent, coe_cohomologyClass_ofPure
-- gives the simp normal form in terms of the pure class.
theorem coe_cohomologyClass_map {W' : Type*} [Group W'] [TopologicalSpace W']
    [MulDistribMulAction W' (GaloisPoints k H L)] {π' : W' →* (L ≃ₐ[k] L)}
    {Z' : Subgroup (GaloisPoints k H L)} (φ : W' →ₜ* W) (hφ : ∀ w, π' w = π (φ w))
    (hact : ∀ (w : W') (g : GaloisPoints k H L), w • g = φ w • g)
    (hZ : Z ≤ Z') (P : RigidInnerTwist H π Z) :
    ((map φ hφ hact hZ P).cohomologyClass : NonabelianH1 W' (GaloisPoints k H L)) =
      NonabelianH1.map φ (.id _) (fun w g ↦ by simpa using (hact w g).symm)
        (P.cohomologyClass : NonabelianH1 W (GaloisPoints k H L)) := by
  rw [coe_cohomologyClass, map_cocycle, coe_cohomologyClass P, NonabelianH1.map_mk]

/-- Isomorphic rigid inner twists have the same cohomology class. -/
theorem Hom.cohomologyClass_eq (a : Hom P Q) : P.cohomologyClass = Q.cohomologyClass :=
  Subtype.ext <| NonabelianH1.mk_eq_mk_iff.mpr
    ⟨a.point⁻¹, fun w ↦ by rw [a.cocycle_eq, inv_inv, smul_inv']⟩

variable (H π Z) in
/-- The cohomology class of an isomorphism class of rigid inner twists. -/
noncomputable def isoClassToH1 : Quotient (isIsomorphicSetoid (RigidInnerTwist H π Z)) →
    (NonabelianH1.centralRestriction π.ker Z : Set (NonabelianH1 W (GaloisPoints k H L))) :=
  Quotient.lift cohomologyClass fun _ _ ⟨e⟩ ↦ Hom.cohomologyClass_eq e.hom

/-- The cohomology class of the isomorphism class of a rigid inner twist is its cohomology class. -/
@[simp]
theorem isoClassToH1_mk (P : RigidInnerTwist H π Z) :
    isoClassToH1 H π Z (Quotient.mk _ P) = P.cohomologyClass :=
  (rfl)

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)] (hπ : Function.Surjective π)
  (hact : ∀ (w : W) (g : GaloisPoints k H L), w • g = π w • g)

include hπ hact

/-- Let `W` act on `G(L)` through a surjective map to `Gal(L/k)`, and let `k` be the fixed field of
`Gal(L/k)`, for instance let `L/k` be Galois. Two rigid inner twists are isomorphic exactly when
their cohomology classes are equal. -/
theorem nonempty_iso_iff : Nonempty (P ≅ Q) ↔ P.cohomologyClass = Q.cohomologyClass := by
  refine ⟨fun ⟨e⟩ ↦ Hom.cohomologyClass_eq e.hom, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := NonabelianH1.mk_eq_mk_iff.mp (congrArg Subtype.val h)
  exact ⟨(Groupoid.isoEquivHom P Q).symm <| homOfPoint hπ hact g⁻¹ fun w ↦ by
    rw [hg, smul_inv', inv_inv]⟩

/-- **Isomorphism classes of rigid inner twists embed in `H¹(N → W, Z → G)`**, if `W` acts on `G(L)`
through a surjective map to `Gal(L/k)` and `k` is the fixed field of `Gal(L/k)`. -/
theorem isoClassToH1_injective : Function.Injective (isoClassToH1 H π Z) := by
  rintro ⟨P⟩ ⟨Q⟩ h
  exact Quotient.sound ((nonempty_iso_iff hπ hact).mpr h)

/-- **For a commutative group `G` the isomorphism classes of rigid inner twists are
`H¹(N → W, Z → G)`** if `W` acts on `G(L)` through a surjective map to `Gal(L/k)` and `k` is the
fixed field of `Gal(L/k)`. A cocycle `z` gives the rigid inner twist `(G, id, z)`. -/
theorem isoClassToH1_bijective [Coalgebra.IsCocomm k H] :
    Function.Bijective (isoClassToH1 H π Z) := by
  refine ⟨isoClassToH1_injective hπ hact, fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := NonabelianH1.mem_centralRestriction_iff.1 hx
  exact ⟨Quotient.mk _ (ofIsCocomm π Z z hz), Subtype.ext <| by
    rw [isoClassToH1_mk, coe_cohomologyClass_ofIsCocomm]⟩

end TauCeti.RigidInnerTwist
