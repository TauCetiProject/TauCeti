/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal

/-!
# Descent of the domain of definition of a rational map

Let `q : N ⟶ X` be a smooth surjective morphism to a normal scheme, and `u` an `S`-partial map
from `X` to a separated `S`-scheme `Y`. If the composite of `q` with `u` extends to a morphism on
all of `N`, then `u` extends to a morphism on all of `X`
(`AlgebraicGeometry.Scheme.PartialMap.exists_hom_of_smooth_of_surjective`): the extension to `N`
descends along `q`, because the two pullbacks to `N ×_X N`, which is reduced, agree over the domain
of `u`.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y S N : Scheme.{u}}

/-- **Domains of definition descend along smooth surjections.** Let `q : N ⟶ X` be smooth and
surjective, with `X` normal, and let `u` be a partial map from the `S`-scheme `X` to a separated
`S`-scheme. If `u ∘ q` extends to an `S`-morphism `w` on `N`, then `u` extends to an `S`-morphism
on `X`, through which `w` factors. -/
theorem PartialMap.exists_hom_of_smooth_of_surjective [IsNormalScheme X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] (u : X.PartialMap Y) (q : N ⟶ X) [Smooth q] [Surjective q]
    (w : N ⟶ Y) (hw : w ≫ sY = q ≫ sX)
    (h : (q ⁻¹ᵁ u.domain).ι ≫ w = q ∣_ u.domain ≫ u.hom) :
    ∃ g : X ⟶ Y, g ≫ sY = sX ∧ u.domain.ι ≫ g = u.hom ∧ q ≫ g = w := by
  have hq : pullback.fst q q ≫ w = pullback.snd q q ≫ w := by
    have : Smooth (pullback.fst q q ≫ q) := inferInstance
    have : IsNormalScheme (pullback q q) := .of_smooth (pullback.fst q q ≫ q)
    let V := (pullback.fst q q ≫ q) ⁻¹ᵁ u.domain
    have : IsDominant V.ι := Opens.isDominant_ι
      (u.dense_domain.preimage (pullback.fst q q ≫ q).isOpenMap)
    have hV (t : pullback q q ⟶ N) (ht : t ≫ q = pullback.fst q q ≫ q) :
        V.ι ≫ t ≫ w = (pullback.fst q q ≫ q) ∣_ u.domain ≫ u.hom := by
      have hle : V ≤ t ⁻¹ᵁ q ⁻¹ᵁ u.domain := by rw [← Scheme.Hom.comp_preimage, ht]
      rw [← Scheme.Hom.resLE_comp_ι_assoc t hle, h, ← Category.assoc]
      congr 1
      simp only [← cancel_mono u.domain.ι, Category.assoc, morphismRestrict_ι,
        Scheme.Hom.resLE_comp_ι_assoc, ht]
      rfl
    refine ext_of_isDominant_of_isSeparated sY ?_ V.ι ?_
    · rw [Category.assoc, Category.assoc, hw, pullback.condition_assoc]
    · rw [hV _ rfl, hV _ pullback.condition.symm]
  let g : X ⟶ Y := EffectiveEpi.desc q w fun g₁ g₂ hg ↦ by
    simpa using congr(pullback.lift g₁ g₂ hg ≫ $hq)
  have hg : q ≫ g = w := EffectiveEpi.fac q w _
  refine ⟨g, ?_, ?_, hg⟩
  · rw [← cancel_epi q, reassoc_of% hg, hw]
  · have : Smooth (q ∣_ u.domain) := by rw [← Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
    have : Surjective (q ∣_ u.domain) := IsZariskiLocalAtTarget.restrict ‹_› _
    rw [← cancel_epi (q ∣_ u.domain), ← h, morphismRestrict_ι_assoc, hg]

end AlgebraicGeometry.Scheme
