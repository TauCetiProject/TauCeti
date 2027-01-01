/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ExtendedPureInnerTwist.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.TwistedCentralizer

import TauCeti.Algebra.AlgebraicGroup.ExtendedPureInnerTwist.KottwitzSet
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# Automorphisms of extended pure inner twists

Let `(G', ψ, b)` be an extended pure inner twist of an affine group `G` over a nonarchimedean local
field `E`. The isomorphism `ψ : G(Breve E) ≃ G'(Breve E)` carries `g ↦ b σ(g) b⁻¹` to the Frobenius
`σ` of `G'(Breve E)`. So it identifies the `σ`-centralizer

`J_b(E) = {g ∈ G(Breve E) | g b = b σ(g)}`

with `G'(E)`. The automorphisms of `(G', ψ, b)` are the pairs `(f, g)` with `g ∈ J_b(E)`, where `f`
is the conjugation by `ψ(g) ∈ G'(E)`. In particular every automorphism of `(G', ψ, b)` acts on `G'`
by an inner automorphism of a rational point, and fixes the isomorphism class of every
representation of `G'(E)`.

The statements on automorphisms are adapted from the formalization for pure inner twists in
`TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Automorphism`.

## Main definitions

* `TauCeti.ExtendedPureInnerTwist.rationalPointsEquiv`: the isomorphism `G'(E) ≃* J_b(E)`.
* `TauCeti.ExtendedPureInnerTwist.autTwistedCentralizerEquiv`: the isomorphism
  `Aut (G', ψ, b) ≃* J_b(E)`, which sends `(f, g)` to `g`.
* `TauCeti.ExtendedPureInnerTwist.autEquiv`: the isomorphism `Aut (G', ψ, b) ≃* G'(E)`.

## Main results

* `TauCeti.ExtendedPureInnerTwist.aut_iso_hom_eq_innerConjugationIso_hom`: automorphisms act by
  conjugation.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints MaxUnramifiedCompletion

namespace ExtendedPureInnerTwist

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : _root_.CommHopfAlgCat.{u} E} (P : ExtendedPureInnerTwist H)

/-- **The rational points of `G'` are the `σ`-centralizer of `b`.** For an extended pure inner twist
`(G', ψ, b)` of `G`, the isomorphism `ψ⁻¹` identifies `G'(E)` with the group
`J_b(E) = {g ∈ G(Breve E) | g b = b σ(g)}`. -/
noncomputable def rationalPointsEquiv : WithConv (P.form →ₐ[E] E) ≃*
    AlgHom.twistedCentralizer (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)
      ((equiv E H (Breve E)).symm P.brevePoint) :=
  rationalPointsInnerTwistEquiv (fixedPoints_frobenius E) P.scalarConj_breveIso

/-- The element of `J_b(E)` corresponding to a rational point `x` of `G'` is `ψ⁻¹(x)`. -/
@[simp]
theorem coe_rationalPointsEquiv_apply (x : WithConv (P.form →ₐ[E] E)) :
    (P.rationalPointsEquiv x : WithConv (H →ₐ[E] Breve E)) =
      (equiv E H (Breve E)).symm (mapOver P.breveIso.inv (ofRational E P.form (Breve E) x)) :=
  coe_rationalPointsInnerTwistEquiv_apply _ _ x

/-- The rational point of `G'` corresponding to an element `g` of `J_b(E)` is `ψ(g)`. -/
@[simp]
theorem ofRational_rationalPointsEquiv_symm
    (g : AlgHom.twistedCentralizer (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)
      ((equiv E H (Breve E)).symm P.brevePoint)) :
    ofRational E P.form (Breve E) (P.rationalPointsEquiv.symm g) =
      mapOver P.breveIso.hom (equiv E H (Breve E) g) :=
  ofRational_rationalPointsInnerTwistEquiv_symm _ _ g

/-- **The automorphisms of an extended pure inner twist** `(G', ψ, b)` are the pairs `(f, g)` with
`g` in the `σ`-centralizer `J_b(E)`: every such `g` occurs for exactly one automorphism. -/
noncomputable def autTwistedCentralizerEquiv : Aut P ≃*
    AlgHom.twistedCentralizer (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)
      ((equiv E H (Breve E)).symm P.brevePoint) :=
  ((fullyFaithfulToKottwitzGroupoid (H := H)).autMulEquivOfFullyFaithful P).trans <|
    (MonoidHom.TwistedConjGroupoid.fixedSubgroupMulEquivAut _ _).symm.trans <|
      MulEquiv.subgroupCongr (AlgHom.twistedCentralizer_eq_fixedSubgroup _ _).symm

/-- The element of `J_b(E)` corresponding to an automorphism `(f, g)` is `g`. -/
@[simp]
theorem coe_autTwistedCentralizerEquiv_apply (e : Aut P) :
    (P.autTwistedCentralizerEquiv e : WithConv (H →ₐ[E] Breve E)) =
      (equiv E H (Breve E)).symm (Hom.point e.asIso.hom) := by
  have h := congrArg MonoidHom.TwistedConjGroupoid.conjugator
    ((fullyFaithfulToKottwitzGroupoid (H := H)).autMulEquivOfFullyFaithful_apply_asIso_hom P e)
  rw [conjugator_toKottwitzGroupoid_map] at h
  rw [autTwistedCentralizerEquiv]
  -- The image of `P` is the object of `b` only by definition (`toKottwitzGroupoid_obj`), so the
  -- values of the composite are computed with `trans`; `rw` does not see through this equality.
  have heq := (AlgHom.twistedCentralizer_eq_fixedSubgroup
    (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)
    ((equiv E H (Breve E)).symm P.brevePoint)).symm
  exact (MulEquiv.subgroupCongr_apply heq _).trans <|
    (MonoidHom.TwistedConjGroupoid.coe_fixedSubgroupMulEquivAut_symm_apply _ _).trans h

/-- The automorphism corresponding to an element `g` of `J_b(E)` has the point `g`. -/
@[simp]
theorem point_autTwistedCentralizerEquiv_symm
    (g : AlgHom.twistedCentralizer (MaxUnramifiedCompletion.frobenius E : Breve E →ₐ[E] Breve E)
      ((equiv E H (Breve E)).symm P.brevePoint)) :
    Hom.point (P.autTwistedCentralizerEquiv.symm g).asIso.hom = equiv E H (Breve E) g := by
  obtain ⟨e, rfl⟩ := P.autTwistedCentralizerEquiv.surjective g
  rw [MulEquiv.symm_apply_apply, coe_autTwistedCentralizerEquiv_apply, MulEquiv.apply_symm_apply]

/-- The automorphism group of an extended pure inner twist `(G', ψ, b)` is the group `G'(E)`: the
automorphism `(f, g)` corresponds to `ψ(g)`. -/
noncomputable def autEquiv : Aut P ≃* WithConv (P.form →ₐ[E] E) :=
  P.autTwistedCentralizerEquiv.trans P.rationalPointsEquiv.symm

/-- The rational point of `G'` corresponding to an automorphism `(f, g)` of `(G', ψ, b)` is
`ψ(g)`. -/
@[simp]
theorem ofRational_autEquiv (e : Aut P) :
    ofRational E P.form (Breve E) (P.autEquiv e) =
      mapOver P.breveIso.hom (Hom.point e.asIso.hom) := by
  rw [autEquiv, MulEquiv.trans_apply, ofRational_rationalPointsEquiv_symm,
    coe_autTwistedCentralizerEquiv_apply, MulEquiv.apply_symm_apply]

/-- The automorphism `(f, g)` of `(G', ψ, b)` corresponding to a rational point `x` of `G'` has
`g = ψ⁻¹(x)`. -/
@[simp]
theorem point_autEquiv_symm (x : WithConv (P.form →ₐ[E] E)) :
    Hom.point (P.autEquiv.symm x).asIso.hom =
      mapOver P.breveIso.inv (ofRational E P.form (Breve E) x) := by
  obtain ⟨e, rfl⟩ := P.autEquiv.surjective x
  rw [MulEquiv.symm_apply_apply, ofRational_autEquiv, mapOver_inv_mapOver_hom]

/-- **Automorphisms act by conjugation.** An automorphism `(f, g)` of an extended pure inner twist
`(G', ψ, b)` acts on `G'` as conjugation by the corresponding element `ψ(g)` of `G'(E)`. -/
theorem aut_iso_hom_eq_innerConjugationIso_hom (e : Aut P) :
    (Hom.iso e.asIso.hom).hom = (P.form.innerConjugationIso (P.autEquiv e)).hom := by
  apply baseChangeMap_injective_hom (K := Breve E) (algebraMap E (Breve E)).injective
  rw [← conjIso_ofRational, ofRational_autEquiv, ← cancel_mono P.breveIso.hom,
    conjIso_mapOver_hom_comp]
  exact Hom.baseChangeMap_comp e.asIso.hom

end ExtendedPureInnerTwist

end TauCeti
