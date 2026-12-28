/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Pair
public import TauCeti.RingTheory.Huber.Pair.Category
public import TauCeti.RingTheory.Huber.Pair.Henselization
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Surjective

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
* `rationalHenselizationIso`: for `R(T/s) = R(T'/s')`, the isomorphism
  `G_A(R(T/s)) ≅ G_A(R(T'/s'))` in `TauCeti.HuberPairCat`.

## Main results

* `spaComap_toRationalHenselizationHom_mem_rationalSubset`: `Spa(h)` lands in `R(T/s)`.
* `existsUnique_pairHom_rationalHenselization`: **the universal property of `G_A(U)`.** A morphism
  `f : (A, A⁺) → (B, B⁺)` to a henselian Huber pair with `Spa(f)` landing in `R(T/s)` factors
  uniquely through `h`. Existence is `rationalHenselizationLift_comp_toRationalHenselizationHom`,
  uniqueness `rationalHenselization_hom_ext`.
* `rationalHenselizationRestrict_self` and
  `rationalHenselizationRestrict_comp_rationalHenselizationRestrict`: restriction is functorial.
* `rationalHenselizationRestrict_comp_rationalHenselizationRestrict_eq_id`: if
  `R(T/s) = R(T'/s')`, the two restrictions are mutually inverse, so `G_A(U)` does not depend on
  the presentation of `U`, nor on the pair of definition. The resulting isomorphism is the only one
  compatible with the canonical morphisms (`eq_rationalHenselizationIso`).

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217 (1994),
  §1, Proposition 1.3.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §3.1, 3.1.5, and §3.5, proof of 3.5.13.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Lemma 8.1 and Proposition 7.52.
-/

public section

namespace TauCeti.Huber

open CategoryTheory ValuationSpectrum TauCeti.Localization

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
  rw [toRationalHenselizationHom, Pair.Hom.spaComap_comp, Function.comp_apply, Set.mem_preimage,
    Pair.Hom.spaComap_val, toRingHom_toLocHom]
  refine image_comap_algebraMap_spa_subset_rationalSubset P U.plus T s S hden ⟨_, ?_, rfl⟩
  rw [← locPair_plus P U T s S hden]
  exact Subtype.property _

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
    fun _ ↦ Pair.Hom.mul_inv_mem_plus_of_forall_spaComap_mem_rationalSubset _ hf).henselizationLift
      (P.localization T s S hden)

/-- The underlying ring homomorphism of `rationalHenselizationLift` is the continuous extension to
the henselization of the extension of `f` to the rational localisation. -/
@[simp]
theorem toRingHom_rationalHenselizationLift :
    withLoc P T s S hden in
    (rationalHenselizationLift P U T s S hden f hf).toRingHom =
      Henselization.lift (P.localization T s S hden)
        (locPairLift P U T s S hden f (Pair.Hom.isUnit_of_forall_spaComap_mem_rationalSubset hf)
          fun _ ↦ Pair.Hom.mul_inv_mem_plus_of_forall_spaComap_mem_rationalSubset _ hf).toRingHom
        (Pair.Hom.continuous_toRingHom _) :=
  withLoc P T s S hden in Pair.Hom.toRingHom_henselizationLift _ _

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

/-- The underlying ring homomorphism of the restriction `G_A(R(T'/s')) → G_A(R(T/s))` is that of the
extension of `h : (A, A⁺) → G_A(R(T/s))` to `G_A(R(T'/s'))`. -/
@[simp]
theorem toRingHom_rationalHenselizationRestrict
    (hsub : rationalSubset U.plus T s ⊆ rationalSubset U.plus T' s') :
    withLoc P T s S hden in withLoc P' T' s' S' hden' in
    (rationalHenselizationRestrict P U T s S hden P' T' s' S' hden' hsub).toRingHom =
      (rationalHenselizationLift P' U T' s' S' hden' (toRationalHenselizationHom P U T s S hden)
        fun w ↦ hsub
          (spaComap_toRationalHenselizationHom_mem_rationalSubset P U T s S hden w)).toRingHom :=
  (rfl)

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
`G_A(R(T''/s''))` to `G_A(R(T'/s'))` and then to `G_A(R(T/s))` is restricting directly. -/
@[simp]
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

/-- **Two presentations of the same rational subset have mutually inverse restrictions**: if
`R(T/s) = R(T'/s')`, then restricting from `G_A(R(T/s))` to `G_A(R(T'/s'))` and back is the
identity. Exchanging the two presentations gives the other composite. -/
theorem rationalHenselizationRestrict_comp_rationalHenselizationRestrict_eq_id
    (hsub : rationalSubset U.plus T s ⊆ rationalSubset U.plus T' s')
    (hsub' : rationalSubset U.plus T' s' ⊆ rationalSubset U.plus T s) :
    withLoc P T s S hden in withLoc P' T' s' S' hden' in
    (rationalHenselizationRestrict P U T s S hden P' T' s' S' hden' hsub).comp
        (rationalHenselizationRestrict P' U T' s' S' hden' P T s S hden hsub') =
      Pair.Hom.id _ :=
  (rationalHenselizationRestrict_comp_rationalHenselizationRestrict P U T s S hden P' T' s' S' hden'
    P T s S hden hsub hsub').trans (rationalHenselizationRestrict_self P U T s S hden _)

end Restrict

/-! ### Independence of the presentation -/

section Iso

universe v

variable (S : Type v) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
  (hden : HasDenominatorPower P T s S) (P' : PairOfDefinition A) (T' : Finset A) (s' : A)
  (S' : Type v) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
  (hden' : HasDenominatorPower P' T' s' S')
  (heq : rationalSubset U.plus T s = rationalSubset U.plus T' s')

/-- **`G_A(U)` depends only on `U`**: if `R(T/s) = R(T'/s')`, the restrictions are an isomorphism
of Huber pairs `G_A(R(T/s)) ≅ G_A(R(T'/s'))`. It is the only one compatible with the canonical
morphisms from `(A, A⁺)` (`eq_rationalHenselizationIso`). -/
noncomputable def rationalHenselizationIso :
    withLoc P T s S hden in withLoc P' T' s' S' hden' in
    HuberPairCat.of (rationalHenselization P U T s S hden) ≅
      HuberPairCat.of (rationalHenselization P' U T' s' S' hden') :=
  withLoc P T s S hden in withLoc P' T' s' S' hden' in
  { hom := HuberPairCat.ofHom
      (rationalHenselizationRestrict P' U T' s' S' hden' P T s S hden heq.ge)
    inv := HuberPairCat.ofHom
      (rationalHenselizationRestrict P U T s S hden P' T' s' S' hden' heq.le)
    hom_inv_id := by
      rw [← HuberPairCat.ofHom_comp,
        rationalHenselizationRestrict_comp_rationalHenselizationRestrict_eq_id,
        HuberPairCat.ofHom_id]
    inv_hom_id := by
      rw [← HuberPairCat.ofHom_comp,
        rationalHenselizationRestrict_comp_rationalHenselizationRestrict_eq_id,
        HuberPairCat.ofHom_id] }

/-- The forward map of `rationalHenselizationIso` is the restriction
`G_A(R(T/s)) → G_A(R(T'/s'))`. -/
@[simp]
theorem rationalHenselizationIso_hom :
    withLoc P T s S hden in withLoc P' T' s' S' hden' in
    (rationalHenselizationIso P U T s S hden P' T' s' S' hden' heq).hom =
      HuberPairCat.ofHom
        (rationalHenselizationRestrict P' U T' s' S' hden' P T s S hden heq.ge) :=
  (rfl)

/-- The inverse map of `rationalHenselizationIso` is the restriction
`G_A(R(T'/s')) → G_A(R(T/s))`. -/
@[simp]
theorem rationalHenselizationIso_inv :
    withLoc P T s S hden in withLoc P' T' s' S' hden' in
    (rationalHenselizationIso P U T s S hden P' T' s' S' hden' heq).inv =
      HuberPairCat.ofHom
        (rationalHenselizationRestrict P U T s S hden P' T' s' S' hden' heq.le) :=
  (rfl)

/-- **Uniqueness of the comparison isomorphism**: an isomorphism `G_A(R(T/s)) ≅ G_A(R(T'/s'))`
compatible with the canonical morphisms from `(A, A⁺)` is `rationalHenselizationIso`. -/
theorem eq_rationalHenselizationIso :
    withLoc P T s S hden in withLoc P' T' s' S' hden' in
    ∀ e : HuberPairCat.of (rationalHenselization P U T s S hden) ≅
        HuberPairCat.of (rationalHenselization P' U T' s' S' hden'),
      Pair.Hom.comp e.hom.hom (toRationalHenselizationHom P U T s S hden) =
        toRationalHenselizationHom P' U T' s' S' hden' →
      e = rationalHenselizationIso P U T s S hden P' T' s' S' hden' heq :=
  withLoc P T s S hden in withLoc P' T' s' S' hden' in fun e he ↦ by
  refine Iso.ext (HuberPairCat.hom_ext (congrArg Pair.Hom.toRingHom ?_))
  refine rationalHenselization_hom_ext P U T s S hden (he.trans ?_)
  rw [rationalHenselizationIso_hom, HuberPairCat.hom_ofHom,
    rationalHenselizationRestrict_comp_toRationalHenselizationHom]

end Iso

end PairOfDefinition

end TauCeti.Huber
