/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Twisting-sheaf comparisons over an isomorphism locus

A coordinate power on projective space defines a comparison from a module to the
pushforward of its twisted pullback. A coordinate whose standard open meets the
isomorphism locus gives a nonempty open where the comparisons in all nonnegative
degrees are isomorphisms.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

universe u

variable {X Y : Scheme.{u}}

variable {R W : Type u} [CommRing R] [AddCommMonoid W] [Module R W]

open TauCeti.SymmetricAlgebra

local notation "𝒜" => homogeneousSubmodule R W

/-- The section of the pulled-back twisting sheaf obtained from the `d`th power of `x`. -/
def pullbackCoordinatePower (i : X ⟶ Proj 𝒜) (x : W) (d : ℕ) :
    Γ((pullback i).obj (Proj.twistingSheaf 𝒜 (d : ℤ)), ⊤) :=
  i.pullbackSectionsLE _ ⊤ ⊤ i.preimage_top.ge
    (Proj.toTwistingSheaf 𝒜 rfl ⊤
      ⟨(_root_.SymmetricAlgebra.ι R W x) ^ d, by
        simpa using SetLike.pow_mem_graded d (ι_mem_homogeneousSubmodule R W x)⟩)

/-- The coordinate-power section is the pullback of the homogeneous section of `𝒪(d)`
defined by the `d`th power of the coordinate. -/
theorem pullbackCoordinatePower_def (i : X ⟶ Proj 𝒜) (x : W) (d : ℕ) :
    pullbackCoordinatePower i x d = i.pullbackSectionsLE _ ⊤ ⊤ i.preimage_top.ge
      (Proj.toTwistingSheaf 𝒜 rfl ⊤
        ⟨(_root_.SymmetricAlgebra.ι R W x) ^ d, by
          simpa using SetLike.pow_mem_graded d (ι_mem_homogeneousSubmodule R W x)⟩) :=
  (rfl)

/-- The adjoint of multiplication by a projective coordinate power on the pullback
module. -/
def twistedComparison (π : X ⟶ Y) (i : X ⟶ Proj 𝒜) (M : Y.Modules) (x : W) (d : ℕ) :
    M ⟶ (pushforward π).obj ((pullback π).obj M ⊗
      (pullback i).obj (Proj.twistingSheaf 𝒜 (d : ℤ))) :=
  (pullbackPushforwardAdjunction π).unit.app M ≫
    (pushforward π).map (tensorWithSection ((pullback π).obj M) (pullbackCoordinatePower i x d))

/-- The twisted comparison is the adjunction unit followed by pushforward of tensoring
with the pulled-back coordinate power. -/
theorem twistedComparison_def (π : X ⟶ Y) (i : X ⟶ Proj 𝒜) (M : Y.Modules) (x : W) (d : ℕ) :
    twistedComparison π i M x d = (pullbackPushforwardAdjunction π).unit.app M ≫
      (pushforward π).map
        (tensorWithSection ((pullback π).obj M) (pullbackCoordinatePower i x d)) :=
  (rfl)

/-- On sections, the comparison tensors the section pulled back by the unit with the
restriction of the pulled-back coordinate power. -/
@[simp]
theorem twistedComparison_app_apply (π : X ⟶ Y) (i : X ⟶ Proj 𝒜) (M : Y.Modules)
    (x : W) (d : ℕ) (U : Y.Opens) (t : Γ(M, U)) :
    dsimp% only [pushforward_obj_obj] ((twistedComparison π i M x d).app U t) =
      tmulRight ((pullback π).obj M)
        (((pullback i).obj (Proj.twistingSheaf 𝒜 (d : ℤ))).presheaf.map
          (π ⁻¹ᵁ U).leTop.op (pullbackCoordinatePower i x d))
        (((pullbackPushforwardAdjunction π).unit.app M).app U t) := by
  -- Use the pushforward section type for composition while keeping the simp statement normalized.
  change (twistedComparison π i M x d).app U t = _
  rw [twistedComparison_def, Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact tensorWithSection_app_apply ((pullback π).obj M) (pullbackCoordinatePower i x d)
    (π ⁻¹ᵁ U) (((pullbackPushforwardAdjunction π).unit.app M).app U t)

/-- The coordinate-power section is nonvanishing precisely over the standard open of the
power. At degree zero this open is the entire source. -/
theorem nonvanishingLocus_pullbackCoordinatePower (i : X ⟶ Proj 𝒜) (x : W) (d : ℕ) :
    ((pullback i).obj (Proj.twistingSheaf 𝒜 (d : ℤ))).nonvanishingLocus
        (pullbackCoordinatePower i x d) =
      i ⁻¹ᵁ Proj.basicOpen 𝒜 ((_root_.SymmetricAlgebra.ι R W x) ^ d) := by
  rw [pullbackCoordinatePower_def, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq,
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι R W)
      (ι_mem_homogeneousSubmodule R W) (iSup_basicOpen_ι_eq_top R W id (by simp))]

/-- A positive coordinate power is nonvanishing precisely over the coordinate's standard
open. -/
theorem nonvanishingLocus_pullbackCoordinatePower_of_pos (i : X ⟶ Proj 𝒜) (x : W) {d : ℕ}
    (hd : 0 < d) :
    ((pullback i).obj (Proj.twistingSheaf 𝒜 (d : ℤ))).nonvanishingLocus
        (pullbackCoordinatePower i x d) =
      i ⁻¹ᵁ Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R W x) := by
  rw [nonvanishingLocus_pullbackCoordinatePower, Proj.basicOpen_pow 𝒜 _ d hd]

/-- The inverse image of the coordinate's standard open is contained in the nonvanishing
locus of every nonnegative coordinate power. -/
theorem preimage_basicOpen_le_nonvanishingLocus_pullbackCoordinatePower
    (i : X ⟶ Proj 𝒜) (x : W) (d : ℕ) :
    i ⁻¹ᵁ Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R W x) ≤
      ((pullback i).obj (Proj.twistingSheaf 𝒜 (d : ℤ))).nonvanishingLocus
        (pullbackCoordinatePower i x d) := by
  rw [nonvanishingLocus_pullbackCoordinatePower]
  exact i.preimage_mono (Proj.le_basicOpen_pow 𝒜 _ d)

/-- A single coordinate gives invertible twisted comparisons in all nonnegative degrees
on some nonempty open contained in the isomorphism locus. -/
theorem exists_nonempty_open_isIso_twistedComparison (π : X ⟶ Y) (i : X ⟶ Proj 𝒜)
    (M : Y.Modules) (U : Y.Opens) (hU : (U : Set Y).Nonempty) [IsIso (π ∣_ U)] :
    ∃ (x : W) (V : Y.Opens), (V : Set Y).Nonempty ∧ V ≤ U ∧
      ∀ d : ℕ, IsIso ((Modules.restrictFunctor V.ι).map (twistedComparison π i M x d)) := by
  obtain ⟨y, hy⟩ := hU
  obtain ⟨z, hz, -⟩ := π.existsUnique_apply_eq_of_isIso_morphismRestrict U hy
  have hcover := iSup_basicOpen_ι_eq_top R W id (by simp)
  obtain ⟨x, hx⟩ : ∃ x : W, i z ∈ Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R W x) :=
    Opens.mem_iSup.mp (hcover.symm ▸ trivial)
  -- Shrink the isomorphism locus so its preimage lies in the chosen coordinate open.
  let D := i ⁻¹ᵁ Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R W x)
  obtain ⟨V, hVU, hV⟩ := π.exists_le_and_preimage_eq_inf_of_isIso_morphismRestrict U D
  have hVD : π ⁻¹ᵁ V ≤ D := hV.le.trans inf_le_right
  have hzV : z ∈ π ⁻¹ᵁ V := by
    rw [hV]
    exact ⟨(Scheme.Hom.mem_preimage π).mpr (hz.symm ▸ hy), (Scheme.Hom.mem_preimage i).mpr hx⟩
  have hyV : y ∈ (V : Set Y) := hz ▸ (Scheme.Hom.mem_preimage π).mp hzV
  refine ⟨x, V, ⟨y, hyV⟩, hVU, fun d ↦ ?_⟩
  refine isIso_restrictFunctor_map_of_isIso_app _ V fun T hT ↦ ?_
  have := isIso_unit_app_app_of_isIso_morphismRestrict π M (hT.trans hVU)
  rw [twistedComparison_def, Modules.Hom.comp_app, pushforward_map_app,
    ConcreteCategory.isIso_iff_bijective]
  exact (bijective_tensorWithSection_app _ _
    ((π.preimage_mono hT).trans
      (hVD.trans (preimage_basicOpen_le_nonvanishingLocus_pullbackCoordinatePower i x d)))).comp
      (ConcreteCategory.bijective_of_isIso (((pullbackPushforwardAdjunction π).unit.app M).app T))

end AlgebraicGeometry.Scheme.Hom
