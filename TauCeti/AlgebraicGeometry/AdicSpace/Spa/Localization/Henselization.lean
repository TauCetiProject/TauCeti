/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Pair
public import TauCeti.RingTheory.Huber.Pair.Henselization
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral

/-!
# The henselization of a Huber pair along a rational subset

Let `(A, A⁺)` be a Huber pair and `U = R(T/s) ⊆ Spa(A, A⁺)` a rational subset, presented by a pair
of definition `P` of `A`, a finite set `T` and a denominator `s` satisfying the standing hypothesis
`HasDenominatorPower`. Huber's *henselization of `A` along `U`* is

  `G_A(U) = (A(T/s), A(T/s)⁺)ʰ`,

the henselization (`TauCeti.Huber.Pair.henselization`) of the uncompleted rational localisation
`(A(T/s), A(T/s)⁺)` (`TauCeti.Huber.PairOfDefinition.locPair`), with the canonical morphism
`h : (A, A⁺) → G_A(U)`. It plays the role of the completed rational localisation
`(A⟨T/s⟩, A_U⁺)` when completeness is replaced by henselianity: `G_A(U)` is a henselian Huber pair,
and it has the same universal property among henselian targets as `(A⟨T/s⟩, A_U⁺)` has among
complete ones (Wedhorn's Lemma 8.1). Namely, a morphism `f : (A, A⁺) → (B, B⁺)` to a henselian Huber
pair factors uniquely through `h` as soon as `Spa(f)` lands in `U`. Consequently `G_A(U)` depends,
up to unique isomorphism, only on the set `U`, not on its presentation or on `P`, and inclusions
of rational subsets induce restriction morphisms, compatible with identities and composition.

## Main definitions

All in the `TauCeti.Huber.PairOfDefinition` namespace.

* `rationalHenselization P U T s S hden`: the henselization `G_A(R(T/s))` of `(A, A⁺)` along
  `R(T/s)`.
* `toRationalHenselizationHom`: the canonical morphism `h : (A, A⁺) → G_A(R(T/s))`.
* `rationalHenselizationLift f hf`: the factorisation of `f` through `h`.
* `rationalHenselizationRestrict`: for `R(T/s) ⊆ R(T'/s')`, the restriction
  `G_A(R(T'/s')) → G_A(R(T/s))`.

## Main results

* `spaComap_toRationalHenselizationHom_mem_rationalSubset`: `Spa(h)` lands in `R(T/s)`.
* `existsUnique_pairHom_rationalHenselization`: **the universal property of `G_A(U)`.** A morphism
  `f : (A, A⁺) → (B, B⁺)` to a henselian Huber pair with `Spa(f)` landing in `R(T/s)` factors
  uniquely through `h`. Existence is `rationalHenselizationLift_comp_toRationalHenselizationHom`,
  uniqueness `rationalHenselization_hom_ext`.
* `rationalHenselizationRestrict_self` and
  `rationalHenselizationRestrict_comp_rationalHenselizationRestrict`: restriction is functorial.
  In particular, if `R(T/s) = R(T'/s')`, the two restrictions are mutually inverse, so `G_A(U)`
  does not depend on the presentation of `U`, nor on the pair of definition.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217 (1994),
  §1, Proposition 1.3.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §3.1, 3.1.5, and §3.5, proof of 3.5.13.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Lemma 8.1 and Proposition 7.52.
-/

public section

namespace TauCeti.Huber

open ValuationSpectrum TauCeti.Localization

/-! ### Morphisms whose adic spectrum lands in a rational subset -/

namespace Pair.Hom

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [IsHenselian B] {U : Pair A} {V : Pair B} {f : Hom U V} {T : Finset A} {s : A}

/-- **The denominator becomes a unit.** If `Spa(f)` lands in `R(T/s)` and the target is a henselian
Huber pair, then `f s` is a unit (Wedhorn, Proposition 7.52(2)). -/
theorem isUnit_of_forall_spaComap_mem_rationalSubset
    (hf : ∀ w : spa V.plus, f.spaComap w ∈ Subtype.val ⁻¹' rationalSubset U.plus T s) :
    IsUnit (f.toRingHom s) :=
  isUnit_of_forall_comap_mem_rationalSubset T V.isRingOfIntegralElements fun w hw ↦ by
    simpa only [Set.mem_preimage, spaComap_val] using hf ⟨w, hw⟩

/-- **The fractions become integral.** If `Spa(f)` lands in `R(T/s)` and the target is a henselian
Huber pair, then each `f t / f s`, `t ∈ T`, lies in `B⁺` (Wedhorn, Proposition 7.52). -/
theorem mul_inv_mem_plus_of_forall_spaComap_mem_rationalSubset
    (hf : ∀ w : spa V.plus, f.spaComap w ∈ Subtype.val ⁻¹' rationalSubset U.plus T s) {t : A}
    (ht : t ∈ T) :
    f.toRingHom t * ↑(isUnit_of_forall_spaComap_mem_rationalSubset hf).unit⁻¹ ∈ V.plus :=
  V.isRingOfIntegralElements.mem_of_forall_vle_one fun w hw ↦
    vle_one_of_comap_mem_rationalSubset _
      (by simpa only [Set.mem_preimage, spaComap_val] using hf ⟨w, hw⟩) ht

end Pair.Hom

namespace PairOfDefinition

/-- The localisation topology on `Aₛ`, with its topological ring and Huber ring structures. -/
local macro "withLoc " P:term:max T:term:max s:term:max S:term:max hden:term:max
    " in " t:term : term =>
  `(letI := locTopology $P $T $s $S $hden
    letI := isTopologicalRing_locTopology $P $T $s $S $hden
    letI := isHuberRing_locTopology $P $T $s $S $hden
    $t)

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (P : PairOfDefinition A) (U : Pair A) (T : Finset A) (s : A) (S : Type*) [CommRing S]
  [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)

/-! ### The construction -/

/-- **The henselization `G_A(R(T/s))` of a Huber pair `(A, A⁺)` along the rational subset
`R(T/s)`**: the henselization of the uncompleted rational localisation `(A(T/s), A(T/s)⁺)`, taken
along the pair of definition of `A(T/s)` induced by `P`.

This is an abbreviation, so that the API of `TauCeti.Huber.Pair.henselization` applies to it. -/
noncomputable abbrev rationalHenselization :
    withLoc P T s S hden in Pair (P.localization T s S hden).Henselization :=
  withLoc P T s S hden in (locPair P U T s S hden).henselization (P.localization T s S hden)

/-- **The canonical morphism `h : (A, A⁺) → G_A(R(T/s))`**: the structure morphism to the rational
localisation followed by the canonical morphism to its henselization. -/
noncomputable def toRationalHenselizationHom :
    withLoc P T s S hden in Pair.Hom U (rationalHenselization P U T s S hden) :=
  withLoc P T s S hden in
  ((locPair P U T s S hden).henselizationHom (P.localization T s S hden)).comp
    (toLocHom P U T s S hden)

/-- The underlying ring homomorphism of `h` is the composite `A → Aₛ → (Aₛ)ʰ`. -/
@[simp]
theorem toRingHom_toRationalHenselizationHom :
    withLoc P T s S hden in
    (toRationalHenselizationHom P U T s S hden).toRingHom =
      (algebraMap S (P.localization T s S hden).Henselization).comp (algebraMap A S) :=
  withLoc P T s S hden in by
  rw [toRationalHenselizationHom, Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_henselizationHom,
    toRingHom_toLocHom]

/-- **`Spa(h)` lands in `R(T/s)`**: `h` inverts `s` and sends each `t/s` into the plus ring. -/
theorem spaComap_toRationalHenselizationHom_mem_rationalSubset :
    withLoc P T s S hden in
    ∀ w : spa (rationalHenselization P U T s S hden).plus,
      (toRationalHenselizationHom P U T s S hden).spaComap w ∈
        Subtype.val ⁻¹' rationalSubset U.plus T s :=
  withLoc P T s S hden in fun w ↦ by
  let ι := algebraMap S (P.localization T s S hden).Henselization
  have hι (x : S) (hx : x ∈ (locPair P U T s S hden).plus) :
      ι x ∈ (rationalHenselization P U T s S hden).plus := by
    simpa only [Pair.Hom.toRingHom_henselizationHom] using
      ((locPair P U T s S hden).henselizationHom (P.localization T s S hden)).map_mem_plus x hx
  rw [Set.mem_preimage, Pair.Hom.spaComap_val]
  refine comap_mem_rationalSubset (toRationalHenselizationHom P U T s S hden).continuous_toRingHom
    (toRationalHenselizationHom P U T s S hden).map_mem_plus T s
    (c := ι (IsLocalization.Away.invSelf s)) ?_ (fun t ht ↦ ?_) w.property
  · rw [toRingHom_toRationalHenselizationHom, RingHom.comp_apply, ← map_mul,
      IsLocalization.Away.mul_invSelf, map_one]
  · rw [toRingHom_toRationalHenselizationHom, RingHom.comp_apply, ← map_mul,
      algebraMap_mul_invSelf]
    exact hι _ (divBy_mem_locPair_plus P U T s S hden ht)

/-! ### The universal property -/

section Lift

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [IsHenselian B] {V : Pair B} (f : Pair.Hom U V)
  (hf : ∀ w : spa V.plus, f.spaComap w ∈ Subtype.val ⁻¹' rationalSubset U.plus T s)

include hf in
/-- **The universal property of `G_A(R(T/s))`.** A morphism `f : (A, A⁺) → (B, B⁺)` to a henselian
Huber pair whose `Spa(f)` lands in `R(T/s)` extends to a morphism `G_A(R(T/s)) → (B, B⁺)`: first
along the rational localisation, which applies since `f s` is a unit and each `f t / f s` lies in
`B⁺`, and then along the henselization. It is the unique extension
(`rationalHenselization_hom_ext`). -/
noncomputable def rationalHenselizationLift :
    withLoc P T s S hden in Pair.Hom (rationalHenselization P U T s S hden) V :=
  withLoc P T s S hden in
  (locPairLift P U T s S hden f (Pair.Hom.isUnit_of_forall_spaComap_mem_rationalSubset hf)
    fun _ ↦ Pair.Hom.mul_inv_mem_plus_of_forall_spaComap_mem_rationalSubset hf).henselizationLift
      (P.localization T s S hden)

/-- `rationalHenselizationLift` extends `f` along `h`. -/
@[simp]
theorem rationalHenselizationLift_comp_toRationalHenselizationHom :
    withLoc P T s S hden in
    (rationalHenselizationLift P U T s S hden f hf).comp
      (toRationalHenselizationHom P U T s S hden) = f :=
  withLoc P T s S hden in by
  rw [rationalHenselizationLift, toRationalHenselizationHom, ← Pair.Hom.comp_assoc,
    Pair.Hom.henselizationLift_comp_henselizationHom, locPairLift_comp_toLocHom]

/-- **Uniqueness in the universal property of `G_A(R(T/s))`.** Two morphisms from `G_A(R(T/s))` to
a henselian Huber pair that agree after `h` are equal. -/
theorem rationalHenselization_hom_ext :
    withLoc P T s S hden in
    ∀ {g g' : Pair.Hom (rationalHenselization P U T s S hden) V},
      g.comp (toRationalHenselizationHom P U T s S hden) =
        g'.comp (toRationalHenselizationHom P U T s S hden) → g = g' :=
  withLoc P T s S hden in fun h ↦
  Pair.Hom.ext_henselization <| locPair_hom_ext P U T s S hden <| by
    simpa only [toRationalHenselizationHom, Pair.Hom.comp_assoc] using h

include hf in
/-- **The universal property of the henselization along a rational subset** (Huber 1994,
Proposition 1.3; Huber 1996, 3.1.5): a morphism `f : (A, A⁺) → (B, B⁺)` to a henselian Huber pair
whose `Spa(f)` lands in `R(T/s)` factors uniquely through `h : (A, A⁺) → G_A(R(T/s))`. -/
theorem existsUnique_pairHom_rationalHenselization :
    withLoc P T s S hden in
    ∃! g : Pair.Hom (rationalHenselization P U T s S hden) V,
      g.comp (toRationalHenselizationHom P U T s S hden) = f :=
  withLoc P T s S hden in
  ⟨rationalHenselizationLift P U T s S hden f hf,
    rationalHenselizationLift_comp_toRationalHenselizationHom P U T s S hden f hf,
    fun _ hg ↦ rationalHenselization_hom_ext P U T s S hden <| by
      rw [hg, rationalHenselizationLift_comp_toRationalHenselizationHom]⟩

end Lift

/-- The extension of `h` itself is the identity of `G_A(R(T/s))`. -/
@[simp]
theorem rationalHenselizationLift_toRationalHenselizationHom :
    withLoc P T s S hden in
    rationalHenselizationLift P U T s S hden (toRationalHenselizationHom P U T s S hden)
        (spaComap_toRationalHenselizationHom_mem_rationalSubset P U T s S hden) =
      Pair.Hom.id _ :=
  withLoc P T s S hden in
  rationalHenselization_hom_ext P U T s S hden <| by
    rw [rationalHenselizationLift_comp_toRationalHenselizationHom, Pair.Hom.id_comp]

/-! ### Restriction to smaller rational subsets -/

section Restrict

variable (P' : PairOfDefinition A) (T' : Finset A) (s' : A) (S' : Type*)
  [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S'] (hden' : HasDenominatorPower P' T' s' S')

/-- **Restriction `G_A(R(T'/s')) → G_A(R(T/s))`** for rational subsets `R(T/s) ⊆ R(T'/s')`: the
factorisation of `h : (A, A⁺) → G_A(R(T/s))` through `G_A(R(T'/s'))`, which exists since
`Spa(h)` lands in `R(T/s) ⊆ R(T'/s')`. The two presentations may use different pairs of
definition. -/
noncomputable def rationalHenselizationRestrict
    (hsub : rationalSubset U.plus T s ⊆ rationalSubset U.plus T' s') :
    withLoc P T s S hden in withLoc P' T' s' S' hden' in
    Pair.Hom (rationalHenselization P' U T' s' S' hden') (rationalHenselization P U T s S hden) :=
  withLoc P T s S hden in withLoc P' T' s' S' hden' in
  rationalHenselizationLift P' U T' s' S' hden' (toRationalHenselizationHom P U T s S hden)
    fun w ↦ hsub (spaComap_toRationalHenselizationHom_mem_rationalSubset P U T s S hden w)

/-- Restriction is compatible with the canonical morphisms from `(A, A⁺)`. -/
@[simp]
theorem rationalHenselizationRestrict_comp_toRationalHenselizationHom
    (hsub : rationalSubset U.plus T s ⊆ rationalSubset U.plus T' s') :
    withLoc P T s S hden in withLoc P' T' s' S' hden' in
    (rationalHenselizationRestrict P U T s S hden P' T' s' S' hden' hsub).comp
        (toRationalHenselizationHom P' U T' s' S' hden') =
      toRationalHenselizationHom P U T s S hden :=
  withLoc P T s S hden in withLoc P' T' s' S' hden' in
  rationalHenselizationLift_comp_toRationalHenselizationHom P' U T' s' S' hden' _ _

/-- Restriction from a rational subset to itself, in the same presentation, is the identity. -/
@[simp]
theorem rationalHenselizationRestrict_self
    (hsub : rationalSubset U.plus T s ⊆ rationalSubset U.plus T s) :
    withLoc P T s S hden in
    rationalHenselizationRestrict P U T s S hden P T s S hden hsub = Pair.Hom.id _ :=
  rationalHenselizationLift_toRationalHenselizationHom P U T s S hden

/-- **Restriction is transitive**: for `R(T/s) ⊆ R(T'/s') ⊆ R(T''/s'')`, restricting from
`G_A(R(T''/s''))` to `G_A(R(T'/s'))` and then to `G_A(R(T/s))` is restricting directly. In
particular, if `R(T/s) = R(T'/s')`, the two restrictions are mutually inverse isomorphisms. -/
theorem rationalHenselizationRestrict_comp_rationalHenselizationRestrict
    (P'' : PairOfDefinition A) (T'' : Finset A) (s'' : A) (S'' : Type*) [CommRing S'']
    [Algebra A S''] [IsLocalization.Away s'' S''] (hden'' : HasDenominatorPower P'' T'' s'' S'')
    (hsub : rationalSubset U.plus T s ⊆ rationalSubset U.plus T' s')
    (hsub' : rationalSubset U.plus T' s' ⊆ rationalSubset U.plus T'' s'') :
    withLoc P T s S hden in withLoc P' T' s' S' hden' in withLoc P'' T'' s'' S'' hden'' in
    (rationalHenselizationRestrict P U T s S hden P' T' s' S' hden' hsub).comp
        (rationalHenselizationRestrict P' U T' s' S' hden' P'' T'' s'' S'' hden'' hsub') =
      rationalHenselizationRestrict P U T s S hden P'' T'' s'' S'' hden''
        (hsub.trans hsub') :=
  withLoc P T s S hden in withLoc P' T' s' S' hden' in withLoc P'' T'' s'' S'' hden'' in
  rationalHenselization_hom_ext P'' U T'' s'' S'' hden'' <| by
    rw [Pair.Hom.comp_assoc, rationalHenselizationRestrict_comp_toRationalHenselizationHom,
      rationalHenselizationRestrict_comp_toRationalHenselizationHom,
      rationalHenselizationRestrict_comp_toRationalHenselizationHom]

end Restrict

end PairOfDefinition

end TauCeti.Huber
