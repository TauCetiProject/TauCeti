/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ExtendedPureInnerTwist.Basic

/-!
# Extended pure inner twists and Kottwitz's set `B(G)`

Let `G` be an affine group over a nonarchimedean local field `E`. An extended pure inner twist
`(G', ψ, b)` of `G` has a class in `B(G)`, the `σ`-conjugacy class of `b` in `G(Breve E)`, and this
class is basic. The functor `(G', ψ, b) ↦ b` from the groupoid of extended pure inner twists to the
groupoid of representatives of `B(G)`, whose arrows `b₁ ⟶ b₂` are the `g ∈ G(Breve E)` with
`b₂ = g b₁ σ(g)⁻¹`, is fully faithful. So two extended pure inner twists are isomorphic
exactly when their classes in `B(G)` are equal, and the isomorphism classes embed in the set of
basic elements of `B(G)`.

The classification results and their interface are adapted from the formalization for pure inner
twists in `TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Cohomology`.

## Main definitions

* `TauCeti.ExtendedPureInnerTwist.kottwitzClass`: the class of an extended pure inner twist in
  `B(G)`.
* `TauCeti.ExtendedPureInnerTwist.toKottwitzGroupoid`: the functor to the groupoid of
  representatives of `B(G)`.
* `TauCeti.ExtendedPureInnerTwist.isoClassToKottwitzSet`: the map from isomorphism classes to the
  basic elements of `B(G)`.

## Main results

* `TauCeti.ExtendedPureInnerTwist.fullyFaithfulToKottwitzGroupoid`: the functor is fully faithful.
* `TauCeti.ExtendedPureInnerTwist.nonempty_iso_iff`: two extended pure inner twists are isomorphic
  exactly when their classes in `B(G)` are equal.
* `TauCeti.ExtendedPureInnerTwist.isoClassToKottwitzSet_injective`: isomorphism classes embed in
  the basic elements of `B(G)`.
* `TauCeti.ExtendedPureInnerTwist.nonempty_form_iso_of_isCocomm`: the group underlying an
  extended pure inner twist of a commutative group `G` is isomorphic to `G`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §2.
-/

public section

open CategoryTheory MonoidHom.TwistedConjGroupoid

namespace TauCeti.ExtendedPureInnerTwist

universe u

open GaloisPoints MaxUnramifiedCompletion

section Points

/- The relation of an isomorphism in terms of the convolution group of points. It is stated over
arbitrary rings `k` and `L`, because over `Breve E` itself unification does not identify the several
paths to the ring structure. -/

private theorem equiv_symm_eq_iff {k L H : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [Semiring H] [HopfAlgebra k H] {σ : L ≃ₐ[k] L} {a b g : GaloisPoints k H L} :
    (equiv k H L).symm g * (equiv k H L).symm a *
        (AlgHom.mapValue (σ : L →ₐ[k] L) ((equiv k H L).symm g))⁻¹ = (equiv k H L).symm b ↔
      b = g * a * (σ • g)⁻¹ := by
  have h : AlgHom.mapValue (σ : L →ₐ[k] L) ((equiv k H L).symm g) =
      (equiv k H L).symm (σ • g) := (equiv_symm_smul σ g).symm
  rw [h, ← map_inv, ← map_mul, ← map_mul, EmbeddingLike.apply_eq_iff_eq, eq_comm]

end Points

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : _root_.CommHopfAlgCat.{u} E}
  {P Q : ExtendedPureInnerTwist H}

/-- The class in `B(G)` of the point `b` of an extended pure inner twist `(G', ψ, b)` of `G`. -/
noncomputable def kottwitzClass (P : ExtendedPureInnerTwist H) : KottwitzSet E H :=
  .mk _ ((equiv E H (Breve E)).symm P.brevePoint)

/-- The class of `(G', ψ, b)` is the `σ`-conjugacy class of `b`. -/
theorem kottwitzClass_def (P : ExtendedPureInnerTwist H) :
    P.kottwitzClass = .mk _ ((equiv E H (Breve E)).symm P.brevePoint) :=
  (rfl)

/-- The class of an extended pure inner twist is basic. -/
theorem isBasic_kottwitzClass (P : ExtendedPureInnerTwist H) : P.kottwitzClass.IsBasic := by
  rw [kottwitzClass_def, brevePoint_def]
  exact P.isBasic

/-- The trivial extended pure inner twist has the class of `1`. -/
@[simp]
theorem kottwitzClass_trivial : (trivial : ExtendedPureInnerTwist H).kottwitzClass = .mk _ 1 := by
  rw [kottwitzClass_def, brevePoint_trivial, map_one]

/-- The class of the extended pure inner twist `(G, id, b)` of a commutative group is the class
of `b`. -/
@[simp]
theorem kottwitzClass_ofIsCocomm [Coalgebra.IsCocomm E H] (b : GaloisPoints E H (Unramified E)) :
    (ofIsCocomm b).kottwitzClass =
      .mk _ ((equiv E H (Breve E)).symm (extendScalars E (Unramified E) (Breve E) H b)) := by
  rw [kottwitzClass_def, brevePoint_def, ofIsCocomm_point]

/-- The functor from the groupoid of extended pure inner twists of `G` to the groupoid of
representatives of `B(G)`. It sends `(G', ψ, b)` to `b` and an isomorphism `(f, g)` to `g`. -/
-- Exposed because the type of the automorphisms of the image of a twist depends on the objects.
@[expose] noncomputable def toKottwitzGroupoid :
    ExtendedPureInnerTwist H ⥤ KottwitzGroupoid E H where
  obj P := objEquiv _ ((equiv E H (Breve E)).symm P.brevePoint)
  map a := homMk ((equiv E H (Breve E)).symm (Hom.point a))
    (by exact equiv_symm_eq_iff.mpr (Hom.brevePoint_eq a))
  map_id P := by
    ext1
    rw [conjugator_homMk, id_point, map_one, conjugator_id]
  map_comp a b := by
    ext1
    rw [conjugator_homMk, comp_point, map_mul, conjugator_comp, conjugator_homMk, conjugator_homMk]

/-- The representative of `(G', ψ, b)` is `b`. -/
@[simp]
theorem toKottwitzGroupoid_obj (P : ExtendedPureInnerTwist H) :
    (toKottwitzGroupoid (H := H)).obj P = objEquiv _ ((equiv E H (Breve E)).symm P.brevePoint) :=
  (rfl)

/-- The conjugator of the image of an isomorphism `(f, g)` is `g`. -/
@[simp]
theorem conjugator_toKottwitzGroupoid_map (a : P ⟶ Q) :
    conjugator ((toKottwitzGroupoid (H := H)).map a) = (equiv E H (Breve E)).symm (Hom.point a) :=
  conjugator_homMk _ _

/-- **The functor `(G', ψ, b) ↦ b` is fully faithful**: the isomorphisms of extended pure inner
twists `(G'₁, ψ₁, b₁) ≅ (G'₂, ψ₂, b₂)` are the `g ∈ G(Breve E)` with `b₂ = g b₁ σ(g)⁻¹`. -/
noncomputable def fullyFaithfulToKottwitzGroupoid :
    (toKottwitzGroupoid (H := H)).FullyFaithful where
  preimage {P Q} a := homOfPoint (equiv E H (Breve E) (conjugator a)) <|
    equiv_symm_eq_iff.mp <| by
      rw [MulEquiv.symm_apply_apply]
      simpa using conjugator_mul_mul_inv a
  map_preimage a := by
    ext1
    rw [conjugator_toKottwitzGroupoid_map, homOfPoint_point, MulEquiv.symm_apply_apply]
  preimage_map a := by
    ext1
    rw [homOfPoint_point, conjugator_toKottwitzGroupoid_map, MulEquiv.apply_symm_apply]

/-- Two extended pure inner twists are isomorphic exactly when their classes in `B(G)` are equal. -/
theorem nonempty_iso_iff : Nonempty (P ≅ Q) ↔ P.kottwitzClass = Q.kottwitzClass := by
  rw [(Groupoid.isoEquivHom P Q).nonempty_congr,
    (fullyFaithfulToKottwitzGroupoid (H := H)).homEquiv.nonempty_congr]
  exact nonempty_hom_iff

/-- An extended pure inner twist is trivial exactly when its class is the class of `1`. -/
theorem nonempty_iso_trivial_iff : Nonempty (P ≅ trivial) ↔ P.kottwitzClass = .mk _ 1 := by
  rw [nonempty_iso_iff, kottwitzClass_trivial]

/-- The basic element of `B(G)` attached to an isomorphism class of extended pure inner twists. -/
noncomputable def isoClassToKottwitzSet :
    Quotient (isIsomorphicSetoid (ExtendedPureInnerTwist H)) →
      {x : KottwitzSet E H // x.IsBasic} :=
  Quotient.lift (fun P ↦ ⟨P.kottwitzClass, P.isBasic_kottwitzClass⟩) fun _ _ h ↦
    Subtype.ext (nonempty_iso_iff.mp h)

/-- The basic element attached to the isomorphism class of an extended pure inner twist is its
class. -/
@[simp]
theorem coe_isoClassToKottwitzSet_mk (P : ExtendedPureInnerTwist H) :
    (isoClassToKottwitzSet (H := H) (Quotient.mk _ P) : KottwitzSet E H) = P.kottwitzClass :=
  (rfl)

/-- **Isomorphism classes of extended pure inner twists of `G` embed in the set of basic elements of
`B(G)`.** -/
theorem isoClassToKottwitzSet_injective :
    Function.Injective (isoClassToKottwitzSet (H := H)) := by
  rintro ⟨P⟩ ⟨Q⟩ h
  exact Quotient.sound (nonempty_iso_iff.mpr (congrArg Subtype.val h))

section Commutative

variable [Coalgebra.IsCocomm E H]

/-- An extended pure inner twist `(G', ψ, b)` of a commutative group `G` is isomorphic to
`(G, id, b)`. -/
theorem nonempty_iso_ofIsCocomm (P : ExtendedPureInnerTwist H) :
    Nonempty (P ≅ ofIsCocomm P.point) := by
  rw [nonempty_iso_iff, kottwitzClass_ofIsCocomm, kottwitzClass_def, brevePoint_def]

/-- The group underlying an extended pure inner twist of a commutative group `G` is isomorphic
to `G`. -/
theorem nonempty_form_iso_of_isCocomm (P : ExtendedPureInnerTwist H) : Nonempty (P.form ≅ H) :=
  P.nonempty_iso_ofIsCocomm.map fun e ↦ (Hom.iso e.hom).symm

end Commutative

end TauCeti.ExtendedPureInnerTwist
