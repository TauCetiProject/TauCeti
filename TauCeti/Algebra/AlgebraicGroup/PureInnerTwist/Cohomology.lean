/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Basic
public import TauCeti.Algebra.AlgebraicGroup.RigidInnerTwist.Cohomology

/-!
# The cohomology class of a pure inner twist

Let `G` be an affine group over a field `k` and let `L/k` be a field extension. A pure inner twist
`(G', ψ, z)` of `G` split by `L` has a class `[z]` in the continuous nonabelian cohomology
`H¹(Gal(L/k), G(L))`.

Suppose that `k` is the fixed field of `Gal(L/k)`, for instance that `L/k` is Galois. This file
proves that two pure inner twists are then isomorphic exactly when their classes are equal, so that
isomorphism classes of pure inner twists embed in `H¹(Gal(L/k), G(L))`. The proof is Galois descent
for the isomorphism `ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹`.

Under the same hypothesis on `L/k`, the embedding is a bijection for a commutative group `G`: every
cocycle `z` gives the pure inner twist `(G, id, z)`. Thus non-isomorphic pure inner twists can have
the same underlying group, and for commutative `G` they all do.

## Main definitions

* `TauCeti.PureInnerTwist.cohomologyClass`: the class `[z]` of `(G', ψ, z)`.
* `TauCeti.PureInnerTwist.isoClassToH1`: the class as a function of the isomorphism class.
* `TauCeti.PureInnerTwist.isoClassEquivH1`: the bijection with `H¹` for commutative `G`.

## Main results

* `TauCeti.PureInnerTwist.nonempty_iso_iff`: isomorphism is equality of cohomology classes.
* `TauCeti.PureInnerTwist.nonempty_iso_trivial_iff`: the trivial pure inner twists are those with
  trivial class.
* `TauCeti.PureInnerTwist.isoClassToH1_injective`: isomorphism classes embed in `H¹`.
* `TauCeti.PureInnerTwist.nonempty_form_iso_of_isCocomm`: pure inner twists of a commutative group
  have that group as underlying group.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
-/

public section

open CategoryTheory

namespace TauCeti.PureInnerTwist

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L]
  [Algebra k L] {P Q : PureInnerTwist H L}

/-- The class in `H¹(Gal(L/k), G(L))` of the cocycle of a pure inner twist. -/
noncomputable def cohomologyClass (P : PureInnerTwist H L) :
    NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L) :=
  (RigidInnerTwist.cohomologyClass P).val

/-- The cohomology class of `(G', ψ, z)` is the class of `z`. -/
theorem cohomologyClass_def (P : PureInnerTwist H L) :
    P.cohomologyClass = NonabelianH1.mk P.cocycle :=
  RigidInnerTwist.coe_cohomologyClass P

/-- The trivial pure inner twist has the trivial class. -/
@[simp]
theorem cohomologyClass_trivial : (trivial H L).cohomologyClass = 1 := by
  rw [cohomologyClass_def, trivial_cocycle, NonabelianH1.mk_one]

/-- The class of the pure inner twist `(G, id, z)` of a commutative group is the class of `z`. -/
@[simp]
theorem cohomologyClass_ofIsCocomm [Coalgebra.IsCocomm k H]
    (z : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    (ofIsCocomm z).cohomologyClass = .mk z := by
  rw [cohomologyClass_def, ofIsCocomm_cocycle]

/-- Isomorphic pure inner twists have the same cohomology class. -/
theorem Hom.cohomologyClass_eq (a : RigidInnerTwist.Hom P Q) :
    P.cohomologyClass = Q.cohomologyClass :=
  congrArg Subtype.val (RigidInnerTwist.Hom.cohomologyClass_eq a)

variable (H L) in
/-- The cohomology class of an isomorphism class of pure inner twists. -/
noncomputable def isoClassToH1 : Quotient (isIsomorphicSetoid (PureInnerTwist H L)) →
    NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L) :=
  Subtype.val ∘ RigidInnerTwist.isoClassToH1 H (MonoidHom.id (L ≃ₐ[k] L)) ⊥

/-- The cohomology class of the isomorphism class of a pure inner twist is its cohomology class. -/
@[simp]
theorem isoClassToH1_mk (P : PureInnerTwist H L) :
    isoClassToH1 H L (Quotient.mk _ P) = P.cohomologyClass :=
  congrArg Subtype.val (RigidInnerTwist.isoClassToH1_mk P)

section Galois

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, two pure inner twists
are isomorphic exactly when their cohomology classes are equal. -/
theorem nonempty_iso_iff : Nonempty (P ≅ Q) ↔ P.cohomologyClass = Q.cohomologyClass := by
  exact (RigidInnerTwist.nonempty_iso_iff (P := P) (Q := Q)
    Function.surjective_id (fun _ _ ↦ rfl)).trans Subtype.ext_iff

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, a pure inner twist is
trivial exactly when its cohomology class is trivial. -/
theorem nonempty_iso_trivial_iff : Nonempty (P ≅ trivial H L) ↔ P.cohomologyClass = 1 := by
  rw [nonempty_iso_iff, cohomologyClass_trivial]

variable (H L) in
/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, isomorphism classes of
pure inner twists of `G` split by `L` embed in `H¹(Gal(L/k), G(L))`. -/
theorem isoClassToH1_injective : Function.Injective (isoClassToH1 H L) := by
  intro x y h
  exact RigidInnerTwist.isoClassToH1_injective (H := H)
    (π := MonoidHom.id (L ≃ₐ[k] L)) (Z := ⊥) Function.surjective_id
    (fun _ _ ↦ rfl) (Subtype.ext h)

section Commutative

variable [Coalgebra.IsCocomm k H]

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, a pure inner twist
`(G', ψ, z)` of a commutative group `G` is isomorphic to `(G, id, z)`. -/
theorem nonempty_iso_ofIsCocomm (P : PureInnerTwist H L) :
    Nonempty (P ≅ ofIsCocomm P.cocycle) := by
  rw [nonempty_iso_iff, cohomologyClass_ofIsCocomm, cohomologyClass_def]

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, the group underlying a
pure inner twist of a commutative group `G` is isomorphic to `G`. -/
theorem nonempty_form_iso_of_isCocomm (P : PureInnerTwist H L) : Nonempty (P.form ≅ H) :=
  P.nonempty_iso_ofIsCocomm.map fun e ↦ (RigidInnerTwist.Hom.iso e.hom).symm

variable (H L) in
/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, isomorphism classes of
pure inner twists of a commutative group `G` split by `L` are in bijection with
`H¹(Gal(L/k), G(L))`. -/
noncomputable def isoClassEquivH1 : Quotient (isIsomorphicSetoid (PureInnerTwist H L)) ≃
    NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L) :=
  .ofBijective (isoClassToH1 H L) ⟨isoClassToH1_injective H L, fun c ↦ by
    obtain ⟨z, rfl⟩ := NonabelianH1.mk_surjective c
    have hz : ∀ n ∈ (MonoidHom.id (L ≃ₐ[k] L)).ker, z n ∈ (⊥ : Subgroup (GaloisPoints k H L)) := by
      simpa only [ofIsCocomm_cocycle] using (ofIsCocomm z).cocycle_mem
    obtain ⟨x, hx⟩ := (RigidInnerTwist.isoClassToH1_bijective (H := H)
      (π := MonoidHom.id (L ≃ₐ[k] L)) (Z := ⊥) Function.surjective_id (fun _ _ ↦ rfl)).2
      ⟨.mk z, NonabelianH1.mem_centralRestriction_iff.2 ⟨z, hz, rfl⟩⟩
    exact ⟨x, congrArg Subtype.val hx⟩⟩

/-- The bijection with `H¹` is the cohomology class. -/
@[simp]
theorem isoClassEquivH1_apply (c : Quotient (isIsomorphicSetoid (PureInnerTwist H L))) :
    isoClassEquivH1 H L c = isoClassToH1 H L c :=
  (rfl)

/-- The class of a cocycle `z` corresponds to the pure inner twist `(G, id, z)`. -/
@[simp]
theorem isoClassEquivH1_symm_mk (z : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    (isoClassEquivH1 H L).symm (.mk z) = Quotient.mk _ (ofIsCocomm z) := by
  rw [Equiv.symm_apply_eq, isoClassEquivH1_apply, isoClassToH1_mk, cohomologyClass_ofIsCocomm]

end Commutative

end Galois

end TauCeti.PureInnerTwist

namespace TauCeti.RigidInnerTwist

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L]
  [Algebra k L] {W : Type*} [Group W] [TopologicalSpace W]
  [MulDistribMulAction W (GaloisPoints k H L)]

/-- The class of an inflated pure inner twist is the inflation of its class. -/
@[simp]
theorem coe_cohomologyClass_ofPure (π : W →ₜ* (L ≃ₐ[k] L)) (Z : Subgroup (GaloisPoints k H L))
    (hact : ∀ (w : W) (g : GaloisPoints k H L), w • g = π w • g) (P : PureInnerTwist H L) :
    ((ofPure π Z hact P).cohomologyClass : NonabelianH1 W (GaloisPoints k H L)) =
      NonabelianH1.map π (.id _) (fun w g ↦ by simpa using (hact w g).symm)
        (PureInnerTwist.cohomologyClass P) := by
  rw [coe_cohomologyClass, ofPure_cocycle, PureInnerTwist.cohomologyClass_def,
    NonabelianH1.map_mk]

end TauCeti.RigidInnerTwist
