/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Inverse images of closed subgroups under quotient homomorphisms

Let `p : G → Q` be a faithfully flat homomorphism of affine groups over a commutative ring,
represented by a coordinate morphism `O(Q) ⟶ O(G)`, and let `M ⊆ Q` be a closed subgroup cut out by
a Hopf ideal `J`. The inverse image `p⁻¹(M)` is cut out by the extended ideal `J.map p`, and it is
an extension of `M` by `ker p`: the homomorphism `p⁻¹(M) → M` is the base change of `p` to `M`, so
it is faithfully flat.

Closed subgroups of `Q` are compared by their inverse images, as `O(Q) → O(G)` is faithfully flat.
In particular a closed subgroup of `Q` whose inverse image lies in `ker p` is trivial. The extension
shows that any property of affine groups that is invariant under isomorphism and closed under
faithfully flat extensions holds for `p⁻¹(M)` as soon as it holds for `M` and for `ker p`.

## Main declarations

In the `TauCeti.CommHopfAlgCat` namespace:

* `mem_map_iff_of_faithfullyFlat`, `map_le_map_iff_of_faithfullyFlat`,
  `map_injective_of_faithfullyFlat`: a closed subgroup of `Q` is determined by its inverse image.
* `eq_augmentation_of_kernelHopfIdeal_le_map`: a closed subgroup whose inverse image lies in the
  kernel of a faithfully flat homomorphism is trivial.
* `isShortExact_quotientMap`: the inverse image of `M` is an extension of `M` by `ker p`.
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

/-- Along a faithfully flat coordinate morphism `p : H ⟶ K`, an element of `H` belongs to a Hopf
ideal `J` exactly when its image belongs to the extension of `J`. Geometrically, a function on the
quotient group `Spec H` vanishes on a closed subgroup exactly when its pullback vanishes on the
inverse image of that subgroup. -/
theorem mem_map_iff_of_faithfullyFlat (p : H ⟶ K)
    (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat) {J : HopfIdeal R H} {x : H} :
    p.hom x ∈ J.map p.hom ↔ x ∈ J := by
  refine ⟨fun hx ↦ ?_, HopfIdeal.mem_map_of_mem p.hom⟩
  let := p.hom.toAlgHom.toAlgebra
  let _ : Module.FaithfullyFlat H K := hp
  rw [← HopfIdeal.mem_toIdeal, HopfIdeal.map_toIdeal] at hx
  have hx' : x ∈ (J.toIdeal.map (algebraMap H K)).comap (algebraMap H K) := by
    rwa [Ideal.mem_comap, RingHom.algebraMap_toAlgebra]
  rwa [Ideal.comap_map_eq_self_of_faithfullyFlat J.toIdeal] at hx'

/-- Extension of Hopf ideals along a faithfully flat coordinate morphism `p : H ⟶ K` preserves and
reflects containment. Geometrically, closed subgroups of a quotient group are compared by their
inverse images. -/
theorem map_le_map_iff_of_faithfullyFlat (p : H ⟶ K)
    (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat) {I J : HopfIdeal R H} :
    I.map p.hom ≤ J.map p.hom ↔ I ≤ J :=
  ⟨fun hIJ _ hx ↦ (mem_map_iff_of_faithfullyFlat p hp).mp
    (hIJ (HopfIdeal.mem_map_of_mem p.hom hx)), HopfIdeal.map_mono p.hom⟩

/-- Extension of Hopf ideals along a faithfully flat coordinate morphism is injective: a closed
subgroup of a quotient group is determined by its inverse image. -/
theorem map_injective_of_faithfullyFlat (p : H ⟶ K)
    (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    Function.Injective fun J : HopfIdeal R H ↦ J.map p.hom :=
  fun _ _ h ↦ le_antisymm ((map_le_map_iff_of_faithfullyFlat p hp).mp h.le)
    ((map_le_map_iff_of_faithfullyFlat p hp).mp h.ge)

/-- Along a faithfully flat coordinate morphism `p : H ⟶ K`, a Hopf ideal `J` of `H` whose
extension contains the kernel Hopf ideal is the augmentation ideal. Geometrically, a closed
subgroup of the quotient group `Spec H` whose inverse image in `Spec K` lies in the kernel of the
quotient homomorphism is the identity subgroup. -/
theorem eq_augmentation_of_kernelHopfIdeal_le_map (p : H ⟶ K)
    (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat) {J : HopfIdeal R H}
    (hJ : kernelHopfIdeal p ≤ J.map p.hom) :
    J = HopfIdeal.augmentation R H := by
  rw [kernelHopfIdeal_def, map_le_map_iff_of_faithfullyFlat p hp] at hJ
  exact le_antisymm (HopfIdeal.le_augmentation R H J) hJ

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
  · have hJ : J.toIdeal.map π.hom.toAlgHom.toRingHom = (J.map π.hom).toIdeal :=
      (HopfIdeal.map_toIdeal _ _).symm
    have h := RingHom.FaithfullyFlat.respectsIso.1 _ (Ideal.quotEquivOfEq hJ)
      (RingHom.FaithfullyFlat.isStableUnderBaseChange.quotientMap _ J.toIdeal hπ)
    convert h using 1
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
    exact quotientMap_mk J (J.map π.hom) π le_rfl x
  · rw [← kernelHopfIdeal_comp_of_surjective _ (mkQuotient_surjective Q J),
      mkQuotient_comp_quotientMap, kernelHopfIdeal_comp]
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨y, rfl⟩ := mkQuotient_surjective G _ x
      exact HopfIdeal.mem_map_of_mem _ ((mkQuotient_eq_zero_iff G _ _).mp
        ((liftQuotient_mk (J.map π.hom) (mkQuotient G (kernelHopfIdeal π)) _ y).symm.trans hx))
    · rw [HopfIdeal.map_toIdeal, Ideal.map_le_iff_le_comap]
      exact fun y hy ↦ (liftQuotient_mk (J.map π.hom) (mkQuotient G (kernelHopfIdeal π)) _ y).trans
        ((mkQuotient_eq_zero_iff G _ _).mpr hy)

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
