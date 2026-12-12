/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic

import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.RingTheory.Localization.Pullback

/-!
# Open immersions from cartesian squares of rings

For a cartesian square `A → B`, `A → C`, `B → D`, `C → D`, suppose an open
`W ⊆ Spec C` is covered by principal opens whose defining functions lift to `A`.
If `Spec D → Spec B` is an isomorphism over the corresponding principal opens of
`Spec B`, then `W → Spec A` is an open immersion. No finiteness or surjectivity
assumption on the ring maps is needed.

This is the gluing input that allows an affine chart to be attached to an
approximation of its complement: localization preserves the cartesian ring square,
so the isomorphisms on principal opens pass to the other side of the square.

## References

* The Stacks Project, Lemma 32.5.2 (Tag 01Z9).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

variable {A B C D : CommRingCat.{u}} {i : A ⟶ B} {j : A ⟶ C}
  {f : B ⟶ D} {g : C ⟶ D}

/-- In a cartesian square of rings, an isomorphism on the principal open of `Spec B`
defined by the image of `a : A` induces an isomorphism on `D(a) ⊆ Spec A`. -/
theorem isIso_SpecMap_morphismRestrict_basicOpen (h : IsPullback i j f g) (a : A)
    (hf : IsIso (Spec.map f ∣_ PrimeSpectrum.basicOpen (i a))) :
    IsIso (Spec.map j ∣_ PrimeSpectrum.basicOpen a) := by
  let A' := CommRingCat.of (Localization.Away a)
  let B' := CommRingCat.of (Localization.Away (i a))
  let C' := CommRingCat.of (Localization.Away (j a))
  let D' := CommRingCat.of (Localization.Away (f (i a)))
  have hw : f (i a) = g (j a) := congrArg (fun k : A ⟶ D ↦ k a) h.w
  have : IsLocalization.Away (g (j a)) D' := by
    rw [← hw]
    infer_instance
  let i' : A' ⟶ B' := CommRingCat.ofHom (Localization.awayMap i.hom a)
  let j' : A' ⟶ C' := CommRingCat.ofHom (Localization.awayMap j.hom a)
  let f' : B' ⟶ D' := CommRingCat.ofHom (Localization.awayMap f.hom (i a))
  let g' : C' ⟶ D' := CommRingCat.ofHom (IsLocalization.Away.map C' D' g.hom (j a))
  have h' : IsPullback i' j' f' g' := h.localizationAway a
    (by intro x; simp [i', B', Localization.awayMap, IsLocalization.Away.map])
    (by intro x; simp [j', C', Localization.awayMap, IsLocalization.Away.map])
    (by intro x; simp [f', D', Localization.awayMap, IsLocalization.Away.map])
    (by intro x; simp [g', IsLocalization.Away.map])
  have : IsIso f' := (ConcreteCategory.isIso_iff_bijective f').mpr
    ((isIso_SpecMap_morphismRestrict_basicOpen_iff f (i a)).mp hf)
  have := h'.isIso_snd_of_isIso
  exact (isIso_SpecMap_morphismRestrict_basicOpen_iff j a).mpr
    ((ConcreteCategory.isIso_iff_bijective j').mp inferInstance)

/-- Let `A = B ×_D C`. Suppose `W ⊆ Spec C` is covered by principal opens `D(cₖ)`
and the images of the `cₖ` in `D` lift to elements `bₖ` of `B`. If `Spec D → Spec B`
is an isomorphism over every `D(bₖ)`, then `W → Spec A` is an open immersion.
The covering family may be infinite. This is Stacks, Lemma 32.5.2 (01Z9). -/
@[stacks 01Z9]
theorem isOpenImmersion_ι_comp_SpecMap (h : IsPullback i j f g)
    {ι : Type*} (b : ι → B) (c : ι → C) (hbc : ∀ k, f (b k) = g (c k))
    (W : (Spec C).Opens) (hW : W ≤ ⨆ k, PrimeSpectrum.basicOpen (c k))
    (hf : ∀ k, IsIso (Spec.map f ∣_ PrimeSpectrum.basicOpen (b k))) :
    IsOpenImmersion (W.ι ≫ Spec.map j) := by
  choose a haB haC using fun k ↦
    Types.exists_of_isPullback (h.map (forget CommRingCat)) (b k) (c k) (hbc k)
  apply IsZariskiLocalAtTarget.of_range_subset_iSup
    (P := @IsOpenImmersion) (fun k ↦ PrimeSpectrum.basicOpen (a k))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hW x.property)
    rw [← haC k] at hk
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩
  · intro k
    let U : (Spec A).Opens := PrimeSpectrum.basicOpen (a k)
    have hfk : IsIso (Spec.map f ∣_
        (PrimeSpectrum.basicOpen (i (a k)) : (Spec B).Opens)) :=
      (congrArg (fun r : B ↦ IsIso (Spec.map f ∣_
        (PrimeSpectrum.basicOpen r : (Spec B).Opens))) (haB k)).mpr (hf k)
    have := h.isIso_SpecMap_morphismRestrict_basicOpen (a k) hfk
    have : IsOpenImmersion ((W.ι ∣_ (Spec.map j ⁻¹ᵁ U)) ≫ (Spec.map j ∣_ U)) :=
      inferInstance
    exact (morphismRestrict_comp W.ι (Spec.map j) U) ▸ this

end CategoryTheory.IsPullback
