/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Subquotients of a vector bundle on a normal curve

Let `E` be a vector bundle on a normal curve `X`, or on any locally Noetherian normal integral
scheme of dimension at most one. For subspaces `A ≤ B` of the generic fiber of `E`, the quotient
`E_B / E_A` of the saturated subbundles with generic fibers `A` and `B` is again a vector bundle, of
rank `dim B - dim A` (`FiniteLocallyFreeSheaf.subquotient`), in an exact sequence
`0 ⟶ E_A ⟶ E_B ⟶ E_B / E_A ⟶ 0`.

When `A ⊓ B ≤ A'` and `B ≤ B'` there is an induced map `E_B / E_A ⟶ E_{B'} / E_{A'}`, a monomorphism
when moreover `A' ⊓ B ≤ A`. In particular `E_A / E_{A ⊓ B} ⟶ E_{A ⊔ B} / E_B` is a monomorphism of
vector bundles of the same rank; it need not be an isomorphism, since `E_A + E_B` need not be
saturated.

The saturated subbundles of `E_B / E_A` are the subquotients `E_C / E_A` with `A ≤ C ≤ B`: the
subspace `W` of the generic fiber of `E_B / E_A` corresponds to its inverse image `C` in `B`
(`FiniteLocallyFreeSheaf.subquotientComap`,
`FiniteLocallyFreeSheaf.subquotientSaturatedIso`). Taking inverse images preserves and reflects
inclusions (`FiniteLocallyFreeSheaf.subquotientComap_le_subquotientComap_iff`), and reaches every
subspace between `A` and `B` (`FiniteLocallyFreeSheaf.exists_subquotientComap_eq`).

## Main declarations

* `FiniteLocallyFreeSheaf.subquotient`: the vector bundle `E_B / E_A`.
* `FiniteLocallyFreeSheaf.shortExact_subquotient`: its defining exact sequence.
* `FiniteLocallyFreeSheaf.subquotientMap` and `FiniteLocallyFreeSheaf.mono_subquotientMap`: the
  induced maps of subquotients.
* `FiniteLocallyFreeSheaf.subquotientSaturatedIso`: saturated subbundles of a subquotient are
  subquotients.

## References

* D. Huybrechts and M. Lehn, *The Geometry of Moduli Spaces of Sheaves*, second edition, Cambridge
  University Press, 2010, §1.1.
-/

public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
  (E : FiniteLocallyFreeSheaf X) (hX : topologicalKrullDim X ≤ 1)
  {A B A' B' : Submodule X.functionField ((genericFiber X).obj E).obj}

include hX in
/-- On a normal curve the quotient of a saturated subbundle by its intersection with another one is
a vector bundle, since that intersection is again saturated. -/
theorem isFiniteLocallyFree_subquotient
    (A B : Submodule X.functionField ((genericFiber X).obj E).obj) :
    Scheme.Modules.isFiniteLocallyFree X
      ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).quotient := by
  -- The intersection is a saturated subsheaf of `E_B`, hence a subbundle of it.
  obtain ⟨W, hW⟩ := (exists_saturatedSubsheaf_eq_iff (E := E.saturatedSubbundle B hX)
    (D := (E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B))).mpr fun U ↦ by
      have := E.isTorsionFree_quotient_saturatedSubsheaf A U
      rw [Scheme.Modules.AffineSubmoduleData.submodule_submoduleOf]
      exact Submodule.isTorsionFree_quotient_comap _ _
  exact (Scheme.Modules.AffineSubmoduleData.isLocallySplit_iff_isFiniteLocallyFree_quotient
    (E.saturatedSubbundle B hX).property).mp
      (hW ▸ (E.saturatedSubbundle B hX).isLocallySplit_saturatedSubsheaf W hX)

/-- The subquotient `E_B / E_A` of a vector bundle `E` on a normal curve, for the saturated
subbundles with generic fibers `A` and `B`; without the assumption `A ≤ B` it is
`E_B / (E_A ∩ E_B)`. It is again a vector bundle, since it embeds in the torsion-free sheaf
`E / E_A`. -/
-- Exposed because the statements of `subquotientπ_hom` and `subquotientMap_hom`, which relate
-- morphisms of bundles to morphisms of quotient sheaves, identify the underlying modules.
@[expose]
def subquotient (A B : Submodule X.functionField ((genericFiber X).obj E).obj) :
    FiniteLocallyFreeSheaf X :=
  ⟨((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).quotient,
    E.isFiniteLocallyFree_subquotient hX A B⟩

/-- The module underlying a subquotient is the quotient of the saturated subsheaves. -/
@[simp]
theorem subquotient_obj (A B : Submodule X.functionField ((genericFiber X).obj E).obj) :
    (E.subquotient hX A B).obj =
      ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).quotient :=
  (rfl)

/-- The projection of a saturated subbundle onto its subquotient by another one. -/
def subquotientπ (A B : Submodule X.functionField ((genericFiber X).obj E).obj) :
    E.saturatedSubbundle B hX ⟶ E.subquotient hX A B :=
  ObjectProperty.homMk ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).π

/-- The morphism of modules underlying `subquotientπ` is the quotient map. -/
@[simp]
theorem subquotientπ_hom (A B : Submodule X.functionField ((genericFiber X).obj E).obj) :
    (E.subquotientπ hX A B).hom =
      ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).π :=
  (rfl)

instance (A B : Submodule X.functionField ((genericFiber X).obj E).obj) :
    Epi (E.subquotientπ hX A B).hom := by
  rw [subquotientπ_hom]
  exact inferInstanceAs (Epi ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).π)

/-- The inclusion of nested saturated subbundles. -/
def saturatedSubbundleInclusion (h : A ≤ B) :
    E.saturatedSubbundle A hX ⟶ E.saturatedSubbundle B hX :=
  ObjectProperty.homMk ((E.saturatedSubsheaf A).inclusion (E.saturatedSubsheaf B)
    (submodule_saturatedSubsheaf_le_iff.mpr h))

/-- The morphism of modules underlying `saturatedSubbundleInclusion` is the inclusion of the
saturated subsheaves. -/
@[simp]
theorem saturatedSubbundleInclusion_hom (h : A ≤ B) : (E.saturatedSubbundleInclusion hX h).hom =
    (E.saturatedSubsheaf A).inclusion (E.saturatedSubsheaf B)
      (submodule_saturatedSubsheaf_le_iff.mpr h) :=
  (rfl)

/-- Including a saturated subbundle in a larger one and then in `E` is including it in `E`. -/
@[reassoc (attr := simp)]
theorem saturatedSubbundleInclusion_comp_ι (h : A ≤ B) :
    E.saturatedSubbundleInclusion hX h ≫ E.saturatedSubbundleι B hX = E.saturatedSubbundleι A hX :=
  ObjectProperty.hom_ext _ (by
    rw [ObjectProperty.FullSubcategory.comp_hom, saturatedSubbundleInclusion_hom,
      saturatedSubbundleι_hom, saturatedSubbundleι_hom]
    exact Scheme.Modules.AffineSubmoduleData.inclusion_ι _ _ _)

instance (h : A ≤ B) : Mono (E.saturatedSubbundleInclusion hX h).hom := by
  rw [saturatedSubbundleInclusion_hom]
  exact inferInstanceAs (Mono ((E.saturatedSubsheaf A).inclusion (E.saturatedSubsheaf B) _))

/-- A saturated subbundle maps to zero in its subquotients. -/
@[reassoc]
theorem saturatedSubbundleInclusion_comp_π (h : A ≤ B) :
    (E.saturatedSubbundleInclusion hX h).hom ≫ (E.subquotientπ hX A B).hom = 0 := by
  rw [saturatedSubbundleInclusion_hom, subquotientπ_hom]
  exact Scheme.Modules.AffineSubmoduleData.inclusion_π _ _ _

/-- The defining exact sequence `0 ⟶ E_A ⟶ E_B ⟶ E_B / E_A ⟶ 0` of a subquotient. -/
theorem shortExact_subquotient (h : A ≤ B) :
    (ShortComplex.mk _ _ (E.saturatedSubbundleInclusion_comp_π hX h)).ShortExact := by
  simp only [saturatedSubbundleInclusion_hom, subquotientπ_hom]
  exact Scheme.Modules.AffineSubmoduleData.shortExact_subquotient _ _ _

/-- The ranks of `E_A` and of `E_B / E_A` add up to the rank of `E_B`. -/
theorem finrank_add_rank_subquotient (h : A ≤ B) (x : X) :
    Module.finrank X.functionField A + (E.subquotient hX A B).rank x =
      Module.finrank X.functionField B := by
  rw [← E.rank_saturatedSubbundle A hX x, ← E.rank_saturatedSubbundle B hX x]
  exact (rank_apply_of_shortExact (E.shortExact_subquotient hX h) x).symm

/-- The rank of `E_B / E_A` is the difference of the ranks of `E_B` and `E_A`. -/
@[simp]
theorem rank_subquotient (h : A ≤ B) (x : X) : (E.subquotient hX A B).rank x =
    Module.finrank X.functionField B - Module.finrank X.functionField A := by
  have := E.finrank_add_rank_subquotient hX h x
  omega

/-- When `A ⊓ B ≤ A'` and `B ≤ B'`, the morphism `E_B / E_A ⟶ E_{B'} / E_{A'}` of subquotients
induced by the inclusion of `E_B` in `E_{B'}`. -/
def subquotientMap (hA : A ⊓ B ≤ A') (hB : B ≤ B') :
    E.subquotient hX A B ⟶ E.subquotient hX A' B' :=
  ObjectProperty.homMk (Scheme.Modules.AffineSubmoduleData.subquotientMap _ _ _ _
    (submodule_saturatedSubsheaf_inf_le_iff.mpr hA) (submodule_saturatedSubsheaf_le_iff.mpr hB))

/-- The morphism of modules underlying `subquotientMap` is the morphism of quotients induced by the
inclusion of the saturated subsheaves. -/
@[simp]
theorem subquotientMap_hom (hA : A ⊓ B ≤ A') (hB : B ≤ B') :
    (E.subquotientMap hX hA hB).hom =
      Scheme.Modules.AffineSubmoduleData.subquotientMap _ _ _ _
        (submodule_saturatedSubsheaf_inf_le_iff.mpr hA)
        (submodule_saturatedSubsheaf_le_iff.mpr hB) :=
  (rfl)

/-- The induced morphism of subquotients is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem subquotientπ_comp_subquotientMap (hA : A ⊓ B ≤ A') (hB : B ≤ B') :
    E.subquotientπ hX A B ≫ E.subquotientMap hX hA hB =
      E.saturatedSubbundleInclusion hX hB ≫ E.subquotientπ hX A' B' :=
  ObjectProperty.hom_ext _ (by
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      subquotientπ_hom, subquotientMap_hom, saturatedSubbundleInclusion_hom, subquotientπ_hom]
    exact Scheme.Modules.AffineSubmoduleData.π_subquotientMap _ _)

/-- The induced morphism `E_B / E_A ⟶ E_{B'} / E_{A'}` is a monomorphism when `A' ⊓ B ≤ A`. -/
theorem mono_subquotientMap (hA : A ⊓ B ≤ A') (hB : B ≤ B') (hinf : A' ⊓ B ≤ A) :
    Mono (E.subquotientMap hX hA hB).hom := by
  rw [subquotientMap_hom]
  exact Scheme.Modules.AffineSubmoduleData.mono_subquotientMap _ _
    (submodule_saturatedSubsheaf_inf_le_iff.mpr hinf)

/-- For `B ≤ B'`, the induced morphism `E_B / E_A ⟶ E_{B'} / E_A` is a monomorphism. -/
instance (hB : B ≤ B') : Mono (E.subquotientMap hX (inf_le_left : A ⊓ B ≤ A) hB).hom :=
  E.mono_subquotientMap hX _ _ inf_le_left

/-- The subspace of the generic fiber of `E` corresponding to a subspace `W` of the generic fiber of
the subquotient `E_B / E_A`: the inverse image of `W` in `B`. -/
def subquotientComap
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
    Submodule X.functionField ((genericFiber X).obj E).obj :=
  (W.comap ((genericFiber X).map (E.subquotientπ hX A B)).hom.hom).map
    ((genericFiber X).map (E.saturatedSubbundleι B hX)).hom.hom

/-- The defining formula of `subquotientComap`: take the inverse image of `W` in the generic fiber
of `E_B`, then its image in the generic fiber of `E`. -/
theorem subquotientComap_def
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
    E.subquotientComap hX W =
      (W.comap ((genericFiber X).map (E.subquotientπ hX A B)).hom.hom).map
        ((genericFiber X).map (E.saturatedSubbundleι B hX)).hom.hom :=
  (rfl)

variable {E} {hX} in
/-- A section of `E_B` has generic value in `subquotientComap W` exactly when its class in
`E_B / E_A` has generic value in `W`. -/
theorem sectionsToGenericFiber_mem_subquotientComap_iff
    {W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj}
    {U : X.Opens} [Nonempty U] {s : Γ((E.saturatedSubbundle B hX).obj, U)} :
    sectionsToGenericFiber E U ((E.saturatedSubbundleι B hX).hom.app U s) ∈
        E.subquotientComap hX W ↔
      sectionsToGenericFiber (E.subquotient hX A B) U ((E.subquotientπ hX A B).hom.app U s) ∈
        W := by
  rw [sectionsToGenericFiber_naturality, sectionsToGenericFiber_naturality, subquotientComap_def]
  exact (genericFiber_map_injective (E.saturatedSubbundleι B hX)).mem_set_image

variable {E} {hX} in
/-- Forming inverse images in `B` preserves and reflects inclusions of subspaces of the generic
fiber of `E_B / E_A`. -/
@[simp]
theorem subquotientComap_le_subquotientComap_iff
    {W W' : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj} :
    E.subquotientComap hX W ≤ E.subquotientComap hX W' ↔ W ≤ W' := by
  rw [subquotientComap_def, subquotientComap_def, Submodule.map_le_map_iff_of_injective
    (genericFiber_map_injective (E.saturatedSubbundleι B hX)),
    Submodule.comap_le_comap_iff_of_surjective
      (genericFiber_map_surjective (E.subquotientπ hX A B))]

/-- A subspace of the generic fiber of `E_B / E_A` is determined by its inverse image in `B`. -/
theorem subquotientComap_injective :
    Function.Injective (E.subquotientComap hX (A := A) (B := B)) := fun _ _ h ↦
  le_antisymm (subquotientComap_le_subquotientComap_iff.mp h.le)
    (subquotientComap_le_subquotientComap_iff.mp h.ge)

/-- The inverse image in `B` of the whole generic fiber of `E_B / E_A` is `B`. -/
@[simp]
theorem subquotientComap_top :
    E.subquotientComap hX (A := A) (B := B) ⊤ = B := by
  rw [subquotientComap_def, Submodule.comap_top, Submodule.map_top,
    range_genericFiber_map_saturatedSubbundleι]

/-- The subspace `subquotientComap W` lies in `B`. -/
theorem subquotientComap_le
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
    E.subquotientComap hX W ≤ B := by
  rw [subquotientComap_def]
  exact LinearMap.map_le_range.trans_eq (E.range_genericFiber_map_saturatedSubbundleι B hX)

/-- The image of the generic fiber of `E_A` in that of `E_B` is the kernel of the projection onto
the generic fiber of `E_B / E_A`. -/
theorem ker_genericFiber_map_subquotientπ (h : A ≤ B) :
    LinearMap.ker ((genericFiber X).map (E.subquotientπ hX A B)).hom.hom =
      A.comap ((genericFiber X).map (E.saturatedSubbundleι B hX)).hom.hom := by
  have hinj := genericFiber_map_injective (E.saturatedSubbundleι B hX)
  rw [← range_genericFiber_map_eq_ker _ _ (E.shortExact_subquotient hX h).exact]
  apply Submodule.map_injective_of_injective hinj
  rw [Submodule.map_comap_eq, range_genericFiber_map_saturatedSubbundleι, inf_eq_right.mpr h,
    ← LinearMap.range_comp]
  conv_rhs => rw [← E.range_genericFiber_map_saturatedSubbundleι A hX,
    ← E.saturatedSubbundleInclusion_comp_ι hX h, Functor.map_comp,
    ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp]

/-- For `A ≤ B`, the inverse image in `B` of the zero subspace of the generic fiber of `E_B / E_A`
is `A`. -/
@[simp]
theorem subquotientComap_bot (h : A ≤ B) :
    E.subquotientComap hX (A := A) (B := B) ⊥ = A := by
  rw [subquotientComap_def, Submodule.comap_bot, ker_genericFiber_map_subquotientπ _ _ h,
    Submodule.map_comap_eq, range_genericFiber_map_saturatedSubbundleι, inf_eq_right.mpr h]

/-- For `A ≤ B`, the subspace `subquotientComap W` contains `A`. -/
theorem le_subquotientComap (h : A ≤ B)
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
    A ≤ E.subquotientComap hX W :=
  (E.subquotientComap_bot hX h).ge.trans (subquotientComap_le_subquotientComap_iff.mpr bot_le)

/-- Every subspace between `A` and `B` comes from a subspace of the generic fiber of
`E_B / E_A`. -/
theorem exists_subquotientComap_eq (h : A ≤ B)
    {C : Submodule X.functionField ((genericFiber X).obj E).obj} (hAC : A ≤ C) (hCB : C ≤ B) :
    ∃ W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj,
      E.subquotientComap hX W = C := by
  refine ⟨(C.comap ((genericFiber X).map (E.saturatedSubbundleι B hX)).hom.hom).map
    ((genericFiber X).map (E.subquotientπ hX A B)).hom.hom, ?_⟩
  rw [subquotientComap_def, Submodule.comap_map_eq, ker_genericFiber_map_subquotientπ _ _ h,
    sup_eq_left.mpr (Submodule.comap_mono hAC), Submodule.map_comap_eq,
    range_genericFiber_map_saturatedSubbundleι, inf_eq_right.mpr hCB]

/-- For a subspace `W` of the generic fiber of `E_B / E_A` with inverse image `C` in `B`, the image
of `E_C / E_A` in `E_B / E_A` is the saturated subsheaf with generic fiber `W`. -/
theorem affineRange_subquotientMap
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
    (E.subquotientMap hX inf_le_left (E.subquotientComap_le hX W)).hom.affineRange =
      (E.subquotient hX A B).saturatedSubsheaf W := by
  set C := E.subquotientComap hX W
  have hCB : C ≤ B := E.subquotientComap_le hX W
  -- On sections, the map sends the class of a section of `E_C` to its class in `E_B / E_A`.
  have hmap (U : X.Opens) (t : Γ((E.saturatedSubbundle C hX).obj, U)) :
      (E.subquotientMap hX inf_le_left hCB).hom.app U ((E.subquotientπ hX A C).hom.app U t) =
        (E.subquotientπ hX A B).hom.app U ((E.saturatedSubbundleInclusion hX hCB).hom.app U t) := by
    have := congrArg (·.hom.app U t)
      (E.subquotientπ_comp_subquotientMap hX (inf_le_left : A ⊓ C ≤ A) hCB)
    simpa only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply] using this
  have hι (U : X.Opens) (t : Γ((E.saturatedSubbundle C hX).obj, U)) :
      (E.saturatedSubbundleι B hX).hom.app U
        ((E.saturatedSubbundleInclusion hX hCB).hom.app U t) =
          (E.saturatedSubbundleι C hX).hom.app U t := by
    have := congrArg (·.hom.app U t) (E.saturatedSubbundleInclusion_comp_ι hX hCB)
    simpa only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply] using this
  refine Scheme.Modules.AffineSubmoduleData.ext (funext fun U ↦ ?_)
  rcases isEmpty_or_nonempty (U : X.Opens) with hE | hE
  · exact Subsingleton.elim _ _
  ext q
  rw [Scheme.Modules.Hom.mem_affineRange_submodule_iff, mem_submodule_saturatedSubsheaf_iff]
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨t, rfl⟩ := (E.subquotientπ hX A C).hom.app_surjective_of_epi_of_isAffineOpen _
      U.property p
    rw [hmap, ← sectionsToGenericFiber_mem_subquotientComap_iff, hι]
    exact (E.exists_saturatedSubbundleι_app_eq_iff C hX).mp ⟨t, rfl⟩
  · obtain ⟨b, rfl⟩ := (E.subquotientπ hX A B).hom.app_surjective_of_epi_of_isAffineOpen _
      U.property q
    intro hb
    rw [← sectionsToGenericFiber_mem_subquotientComap_iff] at hb
    -- The representative `b` is a section of `E_C`.
    obtain ⟨t, ht⟩ := (E.exists_saturatedSubbundleι_app_eq_iff C hX).mpr hb
    refine ⟨(E.subquotientπ hX A C).hom.app U t, (hmap U t).trans (congrArg _ ?_)⟩
    exact (E.saturatedSubbundleι B hX).hom.app_injective_of_mono U ((hι U t).trans ht)

/-- **Saturated subbundles of a subquotient are subquotients.** For a subspace `W` of the generic
fiber of `E_B / E_A` with inverse image `C` in `B`, the saturated subbundle of `E_B / E_A` with
generic fiber `W` is `E_C / E_A`. -/
def subquotientSaturatedIso
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
    (E.subquotient hX A (E.subquotientComap hX W)).obj ≅
      ((E.subquotient hX A B).saturatedSubbundle W hX).obj :=
  isoSaturatedSubbundle hX (E.subquotientMap hX inf_le_left (E.subquotientComap_le hX W))
    (E.affineRange_subquotientMap hX W)

/-- The identification of `E_C / E_A` with a saturated subbundle of `E_B / E_A` is compatible with
the morphisms to `E_B / E_A`. -/
@[reassoc]
theorem subquotientSaturatedIso_hom_comp_ι
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
    (E.subquotientSaturatedIso hX W).hom ≫
        ((E.subquotient hX A B).saturatedSubbundleι W hX).hom =
      (E.subquotientMap hX inf_le_left (E.subquotientComap_le hX W)).hom :=
  isoSaturatedSubbundle_hom_comp_ι hX _ (E.affineRange_subquotientMap hX W)

/-- For `A ≤ B`, the inverse image in `B` of a subspace `W` of the generic fiber of `E_B / E_A` has
dimension `dim A + dim W`. -/
@[simp]
theorem finrank_subquotientComap (h : A ≤ B)
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
    Module.finrank X.functionField (E.subquotientComap hX W) =
      Module.finrank X.functionField A + Module.finrank X.functionField W := by
  rw [← E.finrank_add_rank_subquotient hX (E.le_subquotientComap hX h W) (genericPoint X),
    rank_eq_of_iso (E.subquotientSaturatedIso hX W), rank_saturatedSubbundle]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
