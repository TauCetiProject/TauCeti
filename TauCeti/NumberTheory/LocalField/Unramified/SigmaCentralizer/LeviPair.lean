/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.LeviPair
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.InnerForm
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Normalizer

/-!
# Levi subgroups of the inner form attached to a basic element

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius, and `G` a smooth geometrically connected affine group over `E`. Let
`b ∈ G(Breve E)` be basic, so that the `σ`-centralizer `J_b` is an inner form of `G` and
`(J_b)_{Breve E}` is identified with `G_{Breve E}`.

Let `λ` be a cocharacter of `G` over `E` such that the dynamic subgroup `P = P(λ)` is parabolic, and
let `M = Z(λ)` be its Levi subgroup. This file compares the pairs `(P', M')` of closed subgroups of
`J_b` over `E` that become conjugate to `(P, M)` over `Breve E` with Kottwitz's sets `B(M)` and
`B(G)`. If `P' = h P h⁻¹` and `M' = h M h⁻¹` over `Breve E`, then

* `b_M = h⁻¹ b σ(h)` lies in `M(Breve E)`, it is basic in `M`, and its class maps to the class of
  `b` under `B(M) → B(G)`;
* the `σ`-centralizer of `b_M` in `M` is isomorphic to `M'` over `E`; the isomorphism
  `TauCeti.CommHopfAlgCat.twistedCentralizerIsoQuotient`, constructed for any closed subgroup, is
  conjugation by `h` on points;
* the class of `b_M` in `B(M)` determines `(P', M')` up to conjugation by `J_b(E)`, and every class
  in `B(M)` that maps to the class of `b` arises in this way.

The pairs are defined by their images over `Breve E`. If `G` is reductive and quasi-split, every
parabolic subgroup of `J_b` with a Levi subgroup is expected to be of this form for some `λ`; this
is not proved here. It fails in general, for instance if `G` is the group of units of a quaternion
division algebra and `J_b` is isomorphic to `GL_2`.

## Main definitions

* `WithConv.sigmaCentralizerLeviPairs`: the pairs of closed subgroups of
  `J_b` of type `(P(λ), Z(λ))`.
* `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerLeviPairsEquiv`: for basic `b`, the bijection
  between the `J_b(E)`-conjugacy classes of these pairs and the fibre of `B(M) → B(G)` over the
  class of `b`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.exists_isBasic_and_nonempty_sigmaCentralizer_iso_quotient`: the
  element `b_M` is basic, and its `σ`-centralizer in `M` is isomorphic to `M'`.
* `TauCeti.MaxUnramifiedCompletion.exists_sigmaCentralizerLeviPairs_of_eq`: for `t ∈ M(Breve E)`
  with `t = h⁻¹ b σ(h)` there is a pair that is `(h P h⁻¹, h M h⁻¹)` over `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.coe_sigmaCentralizerLeviPairsEquiv_mk`,
  `TauCeti.MaxUnramifiedCompletion.sigmaCentralizerLeviPairsEquiv_symm_mk`: the values of the
  bijection and of its inverse.
* `TauCeti.MaxUnramifiedCompletion.nonempty_sigmaCentralizerLeviPairs_iff`: `J_b` has a pair of type
  `(P(λ), Z(λ))` if and only if the class of `b` comes from `B(M)`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
-/

public section

open CategoryTheory ValuativeRel WithConv
open TauCeti.CommHopfAlgCat TauCeti.Cocharacter
open _root_.AlgHom (mapValue)
open _root_.CommHopfAlgCat (quotient mkQuotient mkQuotient_surjective)
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] {b : WithConv (H →ₐ[E] Breve E)}

variable (b) in
/-- **The pairs of closed subgroups of `J_b` of type `(P(λ), Z(λ))`** for a cocharacter `λ` of `G`
over `E`: the pairs `(P', M')` such that `P' = h P(λ) h⁻¹` and `M' = h Z(λ) h⁻¹` over `Breve E`, for
some `h ∈ G(Breve E)`. The group `J_b(E)` acts on them by conjugation. -/
noncomputable abbrev _root_.WithConv.sigmaCentralizerLeviPairs (l : H →ₐc[E] LaurentPolynomial E) :
    SubMulAction (WithConv (sigmaCentralizer b →ₐ[E] E))
      (HopfIdeal E (sigmaCentralizer b) × HopfIdeal E (sigmaCentralizer b)) :=
  twistedCentralizerPairs (σ := (frobenius E : Breve E →ₐ[E] Breve E))
    (fun _ ↦ frobenius_eq_self_iff.1) b (parabolicDefiningHopfIdeal l) (leviDefiningHopfIdeal l)

/-- **Existence of a pair with a given conjugator.** Let `b` be basic and let `t ∈ Z(λ)(Breve E)`
and `h ∈ G(Breve E)` satisfy `t = h⁻¹ b σ(h)`. Then `J_b` has a pair of closed subgroups that is
`(h P(λ) h⁻¹, h Z(λ) h⁻¹)` over `Breve E`. -/
theorem exists_sigmaCentralizerLeviPairs_of_eq
    (hb : KottwitzSet.IsBasic (.mk _ b : KottwitzSet E H)) {l : H →ₐc[E] LaurentPolynomial E}
    {h : WithConv (H →ₐ[E] Breve E)}
    {t : WithConv (quotient (.of E H) (leviDefiningHopfIdeal l) →ₐ[E] Breve E)}
    (ht : BialgHom.mapDomain (mkQuotient (.of E H) (leviDefiningHopfIdeal l)).hom t =
      h⁻¹ * b * mapValue (frobenius E : Breve E →ₐ[E] Breve E) h) :
    ∃ p : b.sigmaCentralizerLeviPairs l,
      twistedCentralizerImage (σ := (frobenius E : Breve E →ₐ[E] Breve E))
          (fun _ ↦ frobenius_eq_self_iff.1) b p.val.1 =
        h • baseChangeHopfIdeal (K := Breve E) (H := .of E H) (parabolicDefiningHopfIdeal l) ∧
      twistedCentralizerImage (σ := (frobenius E : Breve E →ₐ[E] Breve E))
          (fun _ ↦ frobenius_eq_self_iff.1) b p.val.2 =
        h • baseChangeHopfIdeal (K := Breve E) (H := .of E H) (leviDefiningHopfIdeal l) :=
  exists_twistedCentralizerPairs_of_eq (σ := frobenius E) _ b
    hb.toBaseChangeTwistedCentralizer_injective
    (quotientPointsSubgroup_le_stabilizer_prod
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)) ht

section

variable [Algebra.Smooth E H] (hH : geometricallyConnectedCommHopfAlgProperty E (.of E H))
  {l : H →ₐc[E] LaurentPolynomial E}
  (hl : HopfIdeal.IsParabolicOver E (.of E H) (parabolicDefiningHopfIdeal l))

include hH hl in
/-- **Levi subgroups of `J_b` for basic `b`.** Let `(I, J)` be a pair of closed subgroups of `J_b`
with `I = h P(λ) h⁻¹` and `J = h M h⁻¹` over `Breve E`, where `M = Z(λ)`. Then `t = h⁻¹ b σ(h)` lies
in `M(Breve E)`, it is basic in `M`, and the `σ`-centralizer of `t` in `M` is isomorphic to `J`.

The theorem states only that an isomorphism exists. For such a `t`,
`TauCeti.CommHopfAlgCat.twistedCentralizerIsoQuotient` is an explicit one. Its effect on points is
conjugation by `h`, by
`TauCeti.CommHopfAlgCat.twistedCentralizerPointsMulEquiv_twistedCentralizerIsoQuotient_inv`
and `TauCeti.CommHopfAlgCat.twistedCentralizerPointsMulEquiv_twistedCentralizerIsoQuotient_hom`. -/
theorem exists_isBasic_and_nonempty_sigmaCentralizer_iso_quotient
    (hb : KottwitzSet.IsBasic (.mk _ b : KottwitzSet E H))
    {I J : HopfIdeal E (sigmaCentralizer b)} {h : WithConv (H →ₐ[E] Breve E)}
    (hI : twistedCentralizerImage (σ := (frobenius E : Breve E →ₐ[E] Breve E))
      (fun _ ↦ frobenius_eq_self_iff.1) b I =
        h • baseChangeHopfIdeal (K := Breve E) (H := .of E H) (parabolicDefiningHopfIdeal l))
    (hJ : twistedCentralizerImage (σ := (frobenius E : Breve E →ₐ[E] Breve E))
      (fun _ ↦ frobenius_eq_self_iff.1) b J =
        h • baseChangeHopfIdeal (K := Breve E) (H := .of E H) (leviDefiningHopfIdeal l)) :
    ∃ t : WithConv (quotient (.of E H) (leviDefiningHopfIdeal l) →ₐ[E] Breve E),
      BialgHom.mapDomain (mkQuotient (.of E H) (leviDefiningHopfIdeal l)).hom t =
          h⁻¹ * b * mapValue (frobenius E : Breve E →ₐ[E] Breve E) h ∧
        KottwitzSet.IsBasic (.mk _ t : KottwitzSet E _) ∧
        Nonempty (sigmaCentralizer t ≅ quotient (sigmaCentralizer b) J) := by
  obtain ⟨t, ht⟩ := exists_mapDomain_mkQuotient_eq_of_twistedCentralizerImage_eq_smul
    (σ := frobenius E) _ b
    (hl.quotientPointsSubgroup_leviDefiningHopfIdeal_eq_stabilizer hH).ge hI hJ
  refine ⟨t, ht, .of_mapDomain_of_surjective (mkQuotient_surjective (.of E H) _) ?_,
    ⟨twistedCentralizerIsoQuotient _ b hJ ht⟩⟩
  rwa [AlgHom.TwistedConjClasses.mapDomain_mk, ht, MonoidHom.TwistedConjClasses.mk_inv_mul_mul]

variable (hb : KottwitzSet.IsBasic (.mk _ b : KottwitzSet E H))

/-- **Levi subgroups of `J_b` and the fibre of `B(M) → B(G)`.** Let `G` be smooth and geometrically
connected, let `P(λ)` be parabolic with Levi subgroup `M = Z(λ)`, and let `b` be basic. The
`J_b(E)`-conjugacy classes of pairs of closed subgroups of `J_b` of type `(P(λ), M)` correspond to
the classes in `B(M)` that map to the class of `b`. If a pair is `(h P(λ) h⁻¹, h M h⁻¹)` over
`Breve E`, its class corresponds to the class of `h⁻¹ b σ(h)`
(`coe_sigmaCentralizerLeviPairsEquiv_mk`). -/
noncomputable def sigmaCentralizerLeviPairsEquiv :
    MulAction.orbitRel.Quotient (WithConv (sigmaCentralizer b →ₐ[E] E))
        (b.sigmaCentralizerLeviPairs l) ≃
      {c : KottwitzSet E (quotient (.of E H) (leviDefiningHopfIdeal l)) //
        AlgHom.TwistedConjClasses.mapDomain _
          (mkQuotient (.of E H) (leviDefiningHopfIdeal l)).hom c = .mk _ b} :=
  twistedCentralizerPairsEquiv (σ := frobenius E) (fun _ ↦ frobenius_eq_self_iff.1) b
    hb.toBaseChangeTwistedCentralizer_injective
    (hl.quotientPointsSubgroup_leviDefiningHopfIdeal_eq_stabilizer hH)

/-- The bijection `sigmaCentralizerLeviPairsEquiv` sends the class of a pair that is
`(h P(λ) h⁻¹, h Z(λ) h⁻¹)` over `Breve E` to the class of `h⁻¹ b σ(h)`, for every such `h`. -/
theorem coe_sigmaCentralizerLeviPairsEquiv_mk {p : b.sigmaCentralizerLeviPairs l}
    {h : WithConv (H →ₐ[E] Breve E)}
    (hP : twistedCentralizerImage (σ := (frobenius E : Breve E →ₐ[E] Breve E))
      (fun _ ↦ frobenius_eq_self_iff.1) b p.val.1 =
        h • baseChangeHopfIdeal (K := Breve E) (H := .of E H) (parabolicDefiningHopfIdeal l))
    (hM : twistedCentralizerImage (σ := (frobenius E : Breve E →ₐ[E] Breve E))
      (fun _ ↦ frobenius_eq_self_iff.1) b p.val.2 =
        h • baseChangeHopfIdeal (K := Breve E) (H := .of E H) (leviDefiningHopfIdeal l))
    {t : WithConv (quotient (.of E H) (leviDefiningHopfIdeal l) →ₐ[E] Breve E)}
    (ht : BialgHom.mapDomain (mkQuotient (.of E H) (leviDefiningHopfIdeal l)).hom t =
      h⁻¹ * b * mapValue (frobenius E : Breve E →ₐ[E] Breve E) h) :
    (sigmaCentralizerLeviPairsEquiv hH hl hb (Quotient.mk _ p)).val = .mk _ t :=
  coe_twistedCentralizerPairsEquiv_mk (σ := frobenius E) _ b _ _ hP hM ht

/-- The inverse of `sigmaCentralizerLeviPairsEquiv` sends the class of `t` to the class of the pairs
that are `(h P(λ) h⁻¹, h Z(λ) h⁻¹)` over `Breve E`, for every `h` with `t = h⁻¹ b σ(h)`. Such a
pair exists by `exists_sigmaCentralizerLeviPairs_of_eq`. -/
theorem sigmaCentralizerLeviPairsEquiv_symm_mk {p : b.sigmaCentralizerLeviPairs l}
    {h : WithConv (H →ₐ[E] Breve E)}
    (hP : twistedCentralizerImage (σ := (frobenius E : Breve E →ₐ[E] Breve E))
      (fun _ ↦ frobenius_eq_self_iff.1) b p.val.1 =
        h • baseChangeHopfIdeal (K := Breve E) (H := .of E H) (parabolicDefiningHopfIdeal l))
    (hM : twistedCentralizerImage (σ := (frobenius E : Breve E →ₐ[E] Breve E))
      (fun _ ↦ frobenius_eq_self_iff.1) b p.val.2 =
        h • baseChangeHopfIdeal (K := Breve E) (H := .of E H) (leviDefiningHopfIdeal l))
    {t : WithConv (quotient (.of E H) (leviDefiningHopfIdeal l) →ₐ[E] Breve E)}
    (ht : BialgHom.mapDomain (mkQuotient (.of E H) (leviDefiningHopfIdeal l)).hom t =
      h⁻¹ * b * mapValue (frobenius E : Breve E →ₐ[E] Breve E) h) :
    (sigmaCentralizerLeviPairsEquiv hH hl hb).symm ⟨.mk _ t, by rw [
      AlgHom.TwistedConjClasses.mapDomain_mk, ht, MonoidHom.TwistedConjClasses.mk_inv_mul_mul]⟩ =
        Quotient.mk _ p :=
  twistedCentralizerPairsEquiv_symm_mk (σ := frobenius E) _ b _ _ hP hM ht

include hH hl hb in
/-- **Which Levi subgroups occur in `J_b`.** For basic `b` there is a pair of closed subgroups of
`J_b` of type `(P(λ), Z(λ))` if and only if the class of `b` is in the image of
`B(Z(λ)) → B(G)`. -/
theorem nonempty_sigmaCentralizerLeviPairs_iff :
    Nonempty (b.sigmaCentralizerLeviPairs l) ↔
      (.mk _ b : KottwitzSet E H) ∈ Set.range (AlgHom.TwistedConjClasses.mapDomain _
        (mkQuotient (.of E H) (leviDefiningHopfIdeal l)).hom) :=
  nonempty_twistedCentralizerPairs_iff (σ := frobenius E) (fun _ ↦ frobenius_eq_self_iff.1) b
    hb.toBaseChangeTwistedCentralizer_injective
    (hl.quotientPointsSubgroup_leviDefiningHopfIdeal_eq_stabilizer hH)

end

end TauCeti.MaxUnramifiedCompletion
