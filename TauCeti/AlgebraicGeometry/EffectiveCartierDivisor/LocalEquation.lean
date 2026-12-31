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
Over opens where the ideal contains `1`, `1` generates it (`nonvanishingLocus_sectionMk_one`).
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
      rw [← h, Hom.app_smul (E.sheafι : E.sheaf ⟶ 𝟙_ X.Modules)]
      exact mul_comm r a
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        ((E.sections_eq_ideal ⟨W, hW⟩) ▸ E.sheafι_app_mem W v)
  rw [E.stalkIdeal_eq_map ⟨W, hW⟩ x hxW, hspan, Ideal.map_span, Set.image_singleton]
  congr 2
  -- The germ of the local equation is unchanged by restriction to the affine neighbourhood.
  have ha : a = X.presheaf.map i.op (E.sheafι.app U t) := E.sheafι_app_map i t
  rw [ha]
  exact ConcreteCategory.congr_hom (X.presheaf.germ_res i x hxW) (E.sheafι.app U t)

/-- If the function `1` on `U` lies in the ideal `I`, then as a section of the sheaf `I`, assumed
invertible, it vanishes at no point of `U`. -/
@[simp]
theorem nonvanishingLocus_sectionMk_one (I : X.IdealSheafData)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.sheaf] {U : X.Opens}
    (h : (1 : Γ(X, U)) ∈ I.sections U) :
    I.sheaf.nonvanishingLocus (I.sectionMk 1 h) = U := by
  refine le_antisymm (nonvanishingLocus_le _) ((le_nonvanishingLocus_iff _ (𝟙 U)).mpr fun W j ↦ ?_)
  -- Followed by the injection of `I` into `𝒪_X`, multiplication by `1` is the identity.
  refine Function.Bijective.of_comp_left ?_ (I.sheafι_app_injective W)
  refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mpr Function.bijective_id
  refine (Scheme.Modules.Hom.app_smul I.sheafι r _).trans ?_
  rw [sheafι_app_map, sheafι_app_sectionMk]
  exact (Scheme.Modules.unit_smul_eq_mul X W r _).trans (by rw [map_one, mul_one, id_eq])

end AlgebraicGeometry.Scheme.IdealSheafData
