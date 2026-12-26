/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Algebra.CharP.Reduced
import TauCeti.RingTheory.RootsOfUnity.PPower
import TauCeti.GroupTheory.PGroup.Basic

/-!
# Sylow subgroups of the affine group in defining characteristic

In characteristic `p`, the translations are exactly the elements of `p`-power order
in the affine group of a reduced commutative ring. Thus in any faithful affine action on a line, the
translation subgroup pulls back to the unique Sylow `p`-subgroup. This applies in particular
to projective groups with a fixed point, by taking that point as infinity.
-/

public section

open SemidirectProduct TauCeti

namespace TauCeti

variable {K : Type*} [CommRing K] [IsReduced K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- An affine transformation of a reduced commutative ring of characteristic `p` is
a translation exactly when it has `p`-power order. -/
theorem mem_affineTranslationSubgroup_iff_exists_pow_pow_eq_one (g : AffineGroup K) :
    g ∈ affineTranslationSubgroup K ↔ ∃ n : ℕ, g ^ p ^ n = 1 := by
  constructor
  · rw [affineTranslationSubgroup_eq_ker_rightHom, ← range_inl_eq_ker_rightHom,
      MonoidHom.mem_range]
    rintro ⟨v, rfl⟩
    have hv : v ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    exact ⟨1, by rw [pow_one, ← map_pow, hv, map_one]⟩
  · rintro ⟨n, hn⟩
    rw [mem_affineTranslationSubgroup_iff, ← rightHom_eq_right]
    rw [← Subgroup.mem_bot, ← pPowerRootsOfUnity_eq_bot p K, mem_pPowerRootsOfUnity_iff]
    exact ⟨n, by rw [← map_pow, hn, map_one]⟩

end TauCeti

/-- In a faithful affine action on a line in characteristic `p`, the Sylow `p`-subgroup
consists precisely of the elements acting by translations. -/
theorem MonoidHom.sylow_eq_comap_affineTranslationSubgroup {K G : Type*}
    [CommRing K] [IsReduced K] [Group G]
    {p : ℕ} [Fact p.Prime] [CharP K p] (f : G →* AffineGroup K) (hf : Function.Injective f)
    (P : Sylow p G) :
    P.toSubgroup = (affineTranslationSubgroup K).comap f := by
  refine (P.maximal_isPGroup.eq_of_ge ?_ ?_).symm
  · apply IsPGroup.comap_of_injective _ f hf
    intro g
    obtain ⟨n, hn⟩ := (mem_affineTranslationSubgroup_iff_exists_pow_pow_eq_one (p := p) g.val).mp
      g.property
    exact ⟨n, Subtype.ext hn⟩
  · intro g hg
    exact (mem_affineTranslationSubgroup_iff_exists_pow_pow_eq_one (p := p) (f g)).mpr
      (P.isPGroup.exists_pow_pow_eq_one_map (f.comp P.toSubgroup.subtype) ⟨g, hg⟩)
