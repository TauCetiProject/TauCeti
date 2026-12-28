/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.RingTheory.ReesAlgebra.Extended.Map
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Base change of the special fibre in affine deformations

The quotient of the extended Rees algebra by its parameter `t⁻¹` is the coordinate ring of
the special fibre. A coefficient map preserving the ideals pulls the target zero locus back
to the source zero locus, scheme-theoretically. Thus the special-fibre comparison in a closed
pair is the restriction of the comparison of deformations. Under the symbol isomorphisms it
induces the associated graded map on coordinate rings.

Adapted from the quotient-deformation comparison in Paul-Lez/GromovWitten (Apache-2.0),
[DeformationSpecialization.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Cones/DeformationSpecialization.lean).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Ideal.extendedReesAlgebra

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

/-- The scheme map between affine special fibres induced by a coefficient map. -/
noncomputable def specialFiberSpecMap (f : R →+* S) (h : I ≤ J.comap f) :
    Spec (.of (specialFiberRing J)) ⟶ Spec (.of (specialFiberRing I)) :=
  Spec.map (CommRingCat.ofHom (specialFiberMap f h))

/-- The comparison is induced by the map on the quotient coordinate rings. -/
theorem specialFiberSpecMap_def (f : R →+* S) (h : I ≤ J.comap f) :
    specialFiberSpecMap f h = Spec.map (CommRingCat.ofHom (specialFiberMap f h)) := (rfl)

@[simp]
theorem specialFiberSpecMap_id (h : I ≤ I.comap (RingHom.id R)) :
    specialFiberSpecMap (RingHom.id R) h = 𝟙 _ := by
  rw [specialFiberSpecMap_def, specialFiberMap_id, CommRingCat.ofHom_id, Spec.map_id]

/-- Special-fibre morphisms compose contravariantly in the coefficient rings. -/
@[reassoc]
theorem specialFiberSpecMap_comp {U : Type u} [CommRing U] {K : Ideal U}
    (g : S →+* U) (f : R →+* S) (hJK : J ≤ K.comap g) (hIJ : I ≤ J.comap f) :
    specialFiberSpecMap g hJK ≫ specialFiberSpecMap f hIJ =
      specialFiberSpecMap (g.comp f) (by
        rw [← Ideal.comap_comap]
        exact hIJ.trans (Ideal.comap_mono hJK)) := by
  simp only [specialFiberSpecMap_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    specialFiberMap_comp]

private theorem isPushout_quotient {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (P : Ideal A) (Q : Ideal B) (hQ : P.map (algebraMap A B) = Q)
    (q : A ⧸ P →+* B ⧸ Q) (hq : ∀ a, q (Ideal.Quotient.mk P a) =
      Ideal.Quotient.mk Q (algebraMap A B a)) :
    IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (Ideal.Quotient.mk P))
      (CommRingCat.ofHom (Ideal.Quotient.mk Q)) (CommRingCat.ofHom q) := by
  subst Q
  have eq : q = algebraMap (A ⧸ P) (B ⧸ P.map (algebraMap A B)) :=
    Ideal.Quotient.ringHom_ext (RingHom.ext hq)
  rw [eq]
  exact CommRingCat.isPushout_iff_isPushout.mpr (TauCeti.quotient_map_isPushout B P)

/-- Restriction of a coefficient comparison to the zero parameter is cartesian. In particular
the closed fibre on a quotient chart is the scheme-theoretic inverse image of the ambient one. -/
theorem isPullback_specialFiberSpecMap (f : R →+* S) (h : I ≤ J.comap f) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {tInv J}))))
      (specialFiberSpecMap f h) (Spec.map (CommRingCat.ofHom (map f h)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {tInv I})))) := by
  rw [specialFiberSpecMap_def]
  apply isPullback_SpecMap_of_isPushout
  let := (map f h).toAlgebra
  refine isPushout_quotient _ _ ?_ _ (specialFiberMap_mk f h)
  rw [Ideal.map_span, Set.image_singleton, RingHom.algebraMap_toAlgebra, map_tInv]

/-- A surjective coefficient map whose target ideal is the image of the source ideal induces a
closed immersion on the affine special fibres. -/
theorem isClosedImmersion_specialFiberSpecMap (f : R →+* S) (h : I ≤ J.comap f)
    (hf : Function.Surjective f) (hJ : J ≤ I.map f) :
    IsClosedImmersion (specialFiberSpecMap f h) := by
  rw [specialFiberSpecMap_def]
  apply IsClosedImmersion.spec_of_surjective
  exact specialFiberMap_surjective f h hf hJ

end Ideal.extendedReesAlgebra
