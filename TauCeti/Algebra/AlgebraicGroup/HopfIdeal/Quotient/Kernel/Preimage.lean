/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Composite
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact

/-!
# Inverse images of closed subgroups under quotient homomorphisms

Let `p : G → Q` be a faithfully flat homomorphism of affine groups over a commutative ring,
represented by a coordinate morphism `O(Q) ⟶ O(G)`, and let `M ⊆ Q` be a closed subgroup cut out by
a Hopf ideal `J`. The inverse image `p⁻¹(M)` is cut out by the extended ideal `J.map p`, and it is
an extension of `M` by `ker p`: the homomorphism `p⁻¹(M) → M` is the base change of `p` to `M`, so
it is faithfully flat.

Closed subgroups of `Q` are compared by their inverse images, as `O(Q) → O(G)` is faithfully flat
(`TauCeti.HopfIdeal.map_le_map_iff_of_faithfullyFlat`).
In particular a closed subgroup of `Q` whose inverse image lies in `ker p` is trivial. The extension
shows that any property of affine groups that is invariant under isomorphism and closed under
faithfully flat extensions holds for `p⁻¹(M)` as soon as it holds for `M` and for `ker p`.

## Main declarations

In the `TauCeti.CommHopfAlgCat` namespace:

* `eq_augmentation_of_kernelHopfIdeal_le_map`: a closed subgroup whose inverse image lies in the
  kernel of a faithfully flat homomorphism is trivial.
* `augmentation_eq_bot_of_kernelHopfIdeal_eq_bot`: a faithfully flat quotient whose kernel is
  the whole source has trivial target.
* `isShortExact_quotientMap`, `isShortExact_quotientMap_of_map_eq`: the inverse image of `M` is an
  extension of `M` by `ker p`.
* `prop_quotient_map_of_kernel`: a property closed under faithfully flat extensions passes to
  inverse images of closed subgroups.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c and Chapter 19.
-/

public section

open CategoryTheory
open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

/-- Along a faithfully flat coordinate morphism `p : H ⟶ K`, a Hopf ideal `J` of `H` whose
extension contains the kernel Hopf ideal is the augmentation ideal. Geometrically, a closed
subgroup of the quotient group `Spec H` whose inverse image in `Spec K` lies in the kernel of the
quotient homomorphism is the identity subgroup. -/
theorem eq_augmentation_of_kernelHopfIdeal_le_map (p : H ⟶ K)
    (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat) {J : HopfIdeal R H}
    (hJ : kernelHopfIdeal p ≤ J.map p.hom) :
    J = HopfIdeal.augmentation R H := by
  rw [kernelHopfIdeal_def, HopfIdeal.map_le_map_iff_of_faithfullyFlat p.hom hp] at hJ
  exact le_antisymm (HopfIdeal.le_augmentation R H J) hJ

/-- A faithfully flat homomorphism whose scheme-theoretic kernel is the whole source group
has trivial target. -/
theorem augmentation_eq_bot_of_kernelHopfIdeal_eq_bot (p : H ⟶ K)
    (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat) (h : kernelHopfIdeal p = ⊥) :
    HopfIdeal.augmentation R H = ⊥ :=
  (eq_augmentation_of_kernelHopfIdeal_le_map p hp (J := ⊥) (h ▸ bot_le)).symm

/-- **The inverse image of a closed subgroup is an extension by the kernel.** Let `Spec G → Spec Q`
be a faithfully flat homomorphism of affine groups with kernel `N`, in coordinates `π : Q ⟶ G`, and
let the Hopf ideal `J` of `Q` cut out a closed subgroup `M` of `Spec Q`. Its inverse image `E`, cut
out by the extension of `J`, is an extension `1 → N → E → M → 1`. -/
theorem isShortExact_quotientMap {Q G : _root_.CommHopfAlgCat.{v} R} (π : Q ⟶ G)
    (hπ : π.hom.toAlgHom.toRingHom.FaithfullyFlat) (J : HopfIdeal R Q) :
    IsShortExact (quotientMap J (J.map π.hom) π le_rfl)
      (liftQuotient (J.map π.hom) (mkQuotient G (kernelHopfIdeal π)) (by
        rw [mkQuotient_ker, kernelHopfIdeal_def]
        exact HopfIdeal.map_mono _ (HopfIdeal.le_augmentation _ _ _))) := by
  refine ⟨?_, liftQuotient_surjective_of_surjective _ _ _ (mkQuotient_surjective _ _), ?_⟩
  · exact quotientMap_property_of_eq_map RingHom.FaithfullyFlat.isStableUnderBaseChange
      J (J.map π.hom) π rfl hπ
  · rw [← kernelHopfIdeal_comp_of_surjective _ (mkQuotient_surjective Q J),
      mkQuotient_comp_quotientMap, kernelHopfIdeal_comp]
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨y, rfl⟩ := mkQuotient_surjective G _ x
      exact HopfIdeal.mem_map_of_mem _ ((mkQuotient_eq_zero_iff G _ _).mp
        ((liftQuotient_mk (J.map π.hom) (mkQuotient G (kernelHopfIdeal π)) _ y).symm.trans hx))
    · rw [HopfIdeal.map_toIdeal, Ideal.map_le_iff_le_comap]
      exact fun y hy ↦ (liftQuotient_mk (J.map π.hom) (mkQuotient G (kernelHopfIdeal π)) _ y).trans
        ((mkQuotient_eq_zero_iff G _ _).mpr hy)

/-- The inverse image of a closed subgroup contains the kernel. Here `I` is the extension along
`π : Q ⟶ G` of the Hopf ideal `J` of a closed subgroup of `Spec Q`. -/
theorem le_ker_mkQuotient_kernelHopfIdeal_of_map_eq {Q G : _root_.CommHopfAlgCat.{v} R} {π : Q ⟶ G}
    {J : HopfIdeal R Q} {I : HopfIdeal R G} (h : J.map π.hom = I) :
    I.toIdeal ≤ RingHom.ker (mkQuotient G (kernelHopfIdeal π)).hom.toAlgHom.toRingHom := by
  rw [mkQuotient_ker, kernelHopfIdeal_def, ← h]
  exact HopfIdeal.map_mono _ (HopfIdeal.le_augmentation _ _ _)

/-- The extension `TauCeti.CommHopfAlgCat.isShortExact_quotientMap` of a closed subgroup of `Spec Q`
by the kernel, for a Hopf ideal `I` which is known to cut out the inverse image. -/
theorem isShortExact_quotientMap_of_map_eq {Q G : _root_.CommHopfAlgCat.{v} R} {π : Q ⟶ G}
    (hπ : π.hom.toAlgHom.toRingHom.FaithfullyFlat) {J : HopfIdeal R Q} {I : HopfIdeal R G}
    (h : J.map π.hom = I) :
    IsShortExact (quotientMap J I π h.le) (liftQuotient I (mkQuotient G (kernelHopfIdeal π))
      (le_ker_mkQuotient_kernelHopfIdeal_of_map_eq h)) := by
  subst h
  exact isShortExact_quotientMap π hπ J

/-- **Properties of inverse images.** Let `p : H ⟶ K` represent a faithfully flat homomorphism
`Spec K → Spec H` and let `J` cut out a closed subgroup of `Spec H`. A property of affine groups
that is invariant under isomorphism and closed under faithfully flat extensions holds for the
inverse image, cut out by `J.map p`, whenever it holds for the subgroup cut out by `J` and for the
kernel of `p`.

The extension hypothesis `hP` is stated for an arbitrary faithfully flat coordinate morphism
`r : A ⟶ B`: the property passes from the target `Spec A` and the kernel to the source `Spec B`. -/
theorem prop_quotient_map_of_kernel [Algebra.FiniteType R K]
    (P : ObjectProperty (_root_.CommHopfAlgCat.{v} R)) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ {A B : _root_.CommHopfAlgCat.{v} R} [Algebra.FiniteType R B] (r : A ⟶ B),
      r.hom.toAlgHom.toRingHom.FaithfullyFlat → P A →
        P (CommHopfAlgCat.quotient B (kernelHopfIdeal r)) → P B)
    {J : HopfIdeal R H} (p : H ⟶ K) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hHJ : P (CommHopfAlgCat.quotient H J))
    (hker : P (CommHopfAlgCat.quotient K (kernelHopfIdeal p))) :
    P (CommHopfAlgCat.quotient K (J.map p.hom)) :=
  have h := isShortExact_quotientMap p hp J
  hP _ h.faithfullyFlat hHJ (P.prop_of_iso h.kernelIso.symm hker)

end TauCeti.CommHopfAlgCat
