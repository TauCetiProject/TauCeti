/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Local equations from sections of invertible ideals

A section generating an invertible ideal sheaf at a point gives an equation for the corresponding
Cartier divisor in the local ring. The generator is the germ of the regular function obtained by
the inclusion into the structure sheaf.
-/

public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Where a section of a Cartier ideal generates, its image in the local ring generates the
stalk ideal. -/
theorem stalkIdeal_eq_span_sheafι_of_mem_nonvanishingLocus (E : X.IdealSheafData)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E.sheaf]
    {U : X.Opens} {t : Γ(E.sheaf, U)} {x : X}
    (hx : x ∈ E.sheaf.nonvanishingLocus t) :
    E.stalkIdeal x = Ideal.span
      {X.presheaf.germ U x (nonvanishingLocus_le t hx) (E.sheafι.app U t)} := by
  obtain ⟨W, hW, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset hx
  let i : W ⟶ U := homOfLE (hWle.trans (nonvanishingLocus_le t))
  let v := E.sheaf.presheaf.map i.op t
  have hgen : W ≤ E.sheaf.nonvanishingLocus v := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl hWle
  let a : Γ(X, W) := E.sheafι.app W v
  have hspan : E.ideal ⟨W, hW⟩ = Ideal.span {a} := by
    apply le_antisymm
    · intro b hb
      have hb' : b ∈ E.sections W := (E.sections_eq_ideal ⟨W, hW⟩).symm ▸ hb
      obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus hgen (E.sectionMk b hb')
      rw [Ideal.mem_span_singleton]
      refine ⟨r, ?_⟩
      have h : E.sheafι.app W (r • v) = b :=
        (congrArg (E.sheafι.app W) hr).trans (E.sheafι_app_sectionMk b hb')
      exact h.symm.trans (by
        have hmul := Hom.app_smul (E.sheafι : E.sheaf ⟶ 𝟙_ X.Modules) (U := W) r v
        exact hmul.trans (mul_comm r a))
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        ((E.sections_eq_ideal ⟨W, hW⟩) ▸ E.sheafι_app_mem W v)
  rw [E.stalkIdeal_eq_map ⟨W, hW⟩ x hxW, hspan, Ideal.map_span, Set.image_singleton]
  congr 2
  -- The germ of the local equation is unchanged by restriction to the affine neighbourhood.
  have ha : a = X.presheaf.map i.op (E.sheafι.app U t) := E.sheafι_app_map i t
  rw [ha]
  exact ConcreteCategory.congr_hom (X.presheaf.germ_res i x hxW) (E.sheafι.app U t)

end AlgebraicGeometry.Scheme.IdealSheafData
