/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.DimensionOne
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Subquotients of a vector bundle on a normal curve

Let `E` be a vector bundle on a normal curve `X`, or on any locally Noetherian normal integral
scheme of dimension at most one. For subspaces `A ≤ B` of the generic fiber of `E`, the quotient
`E_B / E_A` of the saturated subbundles with generic fibers `A` and `B` is again a vector bundle, of
rank `dim B - dim A` (`FiniteLocallyFreeSheaf.subquotient`), in an exact sequence
`0 ⟶ E_A ⟶ E_B ⟶ E_B / E_A ⟶ 0`.

For `A ≤ A'` and `B ≤ B'` there is an induced map `E_B / E_A ⟶ E_{B'} / E_{A'}`, a monomorphism when
`A = A' ⊓ B`. In particular `E_A / E_{A ⊓ B} ⟶ E_{A ⊔ B} / E_B` is a monomorphism of vector bundles
of the same rank; it need not be an isomorphism, since `E_A + E_B` need not be saturated.

The saturated subbundles of `E_B / E_A` are the subquotients `E_C / E_A` with `A ≤ C ≤ B`: the
subspace `W` of the generic fiber of `E_B / E_A` corresponds to its inverse image `C` in `B`
(`FiniteLocallyFreeSheaf.subquotientComap`,
`FiniteLocallyFreeSheaf.subquotientSaturatedIso`).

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
a vector bundle, since it embeds in a torsion-free sheaf. -/
theorem isFiniteLocallyFree_subquotient
    (A B : Submodule X.functionField ((genericFiber X).obj E).obj) :
    Scheme.Modules.isFiniteLocallyFree X
      ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).quotient := by
  refine Scheme.Modules.isFiniteLocallyFree_of_isTorsionFree hX _ (fun U ↦ ?_) fun U ↦ ?_
  · have : Module.Finite Γ(X, U) Γ((E.saturatedSubsheaf B).sheaf, U) :=
      ((Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen _).mp
        (E.saturatedSubbundle B hX).property U U.property).1
    exact Module.Finite.equiv
      (((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).sectionsQuotientEquiv U).symm
  · have := E.isTorsionFree_quotient_saturatedSubsheaf A U
    have : Module.IsTorsionFree Γ(X, U) (Γ((E.saturatedSubsheaf B).sheaf, U) ⧸
        ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).submodule U) := by
      rw [Scheme.Modules.AffineSubmoduleData.submodule_submoduleOf]
      exact Submodule.isTorsionFree_quotient_comap _ _
    exact (((E.saturatedSubsheaf A).submoduleOf
      (E.saturatedSubsheaf B)).sectionsQuotientEquiv U).injective.moduleIsTorsionFree _
        (map_smul _)

/-- The subquotient `E_B / E_A` of a vector bundle `E` on a normal curve, for the saturated
subbundles with generic fibers `A ≤ B`. It is again a vector bundle, since it embeds in the
torsion-free sheaf `E / E_A`. -/
@[expose]
def subquotient (_h : A ≤ B) : FiniteLocallyFreeSheaf X :=
  ⟨((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).quotient,
    E.isFiniteLocallyFree_subquotient hX A B⟩

/-- The projection of a saturated subbundle onto its subquotient by a smaller one. -/
def subquotientπ (h : A ≤ B) : E.saturatedSubbundle B hX ⟶ E.subquotient hX h :=
  ObjectProperty.homMk ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).π

/-- The morphism of modules underlying `subquotientπ` is the quotient map. -/
theorem subquotientπ_hom (h : A ≤ B) : (E.subquotientπ hX h).hom =
    ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).π :=
  (rfl)

instance (h : A ≤ B) : Epi (E.subquotientπ hX h).hom :=
  inferInstanceAs (Epi ((E.saturatedSubsheaf A).submoduleOf (E.saturatedSubsheaf B)).π)

/-- The inclusion of nested saturated subbundles. -/
def saturatedSubbundleInclusion (h : A ≤ B) :
    E.saturatedSubbundle A hX ⟶ E.saturatedSubbundle B hX :=
  ObjectProperty.homMk ((E.saturatedSubsheaf A).inclusion (E.saturatedSubsheaf B)
    (submodule_saturatedSubsheaf_le_iff.mpr h))

/-- The morphism of modules underlying `saturatedSubbundleInclusion` is the inclusion of the
saturated subsheaves. -/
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

instance (h : A ≤ B) : Mono (E.saturatedSubbundleInclusion hX h).hom :=
  inferInstanceAs (Mono ((E.saturatedSubsheaf A).inclusion (E.saturatedSubsheaf B) _))

/-- A saturated subbundle maps to zero in its subquotients. -/
@[reassoc (attr := simp)]
theorem saturatedSubbundleInclusion_comp_π (h : A ≤ B) :
    (E.saturatedSubbundleInclusion hX h).hom ≫ (E.subquotientπ hX h).hom = 0 :=
  Scheme.Modules.AffineSubmoduleData.inclusion_π _ _ _

/-- The defining exact sequence `0 ⟶ E_A ⟶ E_B ⟶ E_B / E_A ⟶ 0` of a subquotient. -/
theorem shortExact_subquotient (h : A ≤ B) :
    (ShortComplex.mk _ _ (E.saturatedSubbundleInclusion_comp_π hX h)).ShortExact :=
  Scheme.Modules.AffineSubmoduleData.shortExact_subquotient _ _ _

/-- The ranks of `E_A` and of `E_B / E_A` add up to the rank of `E_B`. -/
theorem finrank_add_rank_subquotient (h : A ≤ B) (x : X) :
    Module.finrank X.functionField A + (E.subquotient hX h).rank x =
      Module.finrank X.functionField B := by
  rw [← E.rank_saturatedSubbundle A hX x, ← E.rank_saturatedSubbundle B hX x]
  exact (rank_apply_of_shortExact (E.shortExact_subquotient hX h) x).symm

/-- The rank of `E_B / E_A` is the difference of the ranks of `E_B` and `E_A`. -/
@[simp]
theorem rank_subquotient (h : A ≤ B) (x : X) : (E.subquotient hX h).rank x =
    Module.finrank X.functionField B - Module.finrank X.functionField A := by
  have := E.finrank_add_rank_subquotient hX h x
  omega

/-- For `A ≤ A'` and `B ≤ B'`, the morphism `E_B / E_A ⟶ E_{B'} / E_{A'}` of subquotients
induced by the inclusion of `E_B` in `E_{B'}`. -/
def subquotientMap (h : A ≤ B) (h' : A' ≤ B') (hA : A ≤ A') (hB : B ≤ B') :
    E.subquotient hX h ⟶ E.subquotient hX h' :=
  ObjectProperty.homMk (Scheme.Modules.AffineSubmoduleData.subquotientMap _ _ _ _
    (fun W ↦ inf_le_left.trans (submodule_saturatedSubsheaf_le_iff.mpr hA W))
    (submodule_saturatedSubsheaf_le_iff.mpr hB))

/-- The induced morphism of subquotients is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem subquotientπ_comp_subquotientMap (h : A ≤ B) (h' : A' ≤ B') (hA : A ≤ A') (hB : B ≤ B') :
    E.subquotientπ hX h ≫ E.subquotientMap hX h h' hA hB =
      E.saturatedSubbundleInclusion hX hB ≫ E.subquotientπ hX h' :=
  ObjectProperty.hom_ext _ (Scheme.Modules.AffineSubmoduleData.π_subquotientMap _ _)

/-- The induced morphism `E_B / E_A ⟶ E_{B'} / E_{A'}` is a monomorphism when `A' ⊓ B ≤ A`. -/
theorem mono_subquotientMap (h : A ≤ B) (h' : A' ≤ B') (hA : A ≤ A') (hB : B ≤ B')
    (hinf : A' ⊓ B ≤ A) : Mono (E.subquotientMap hX h h' hA hB).hom :=
  Scheme.Modules.AffineSubmoduleData.mono_subquotientMap _ _ fun W ↦ by
    rw [← Scheme.Modules.AffineSubmoduleData.submodule_inf, ← saturatedSubsheaf_inf]
    exact submodule_saturatedSubsheaf_le_iff.mpr hinf W

/-- The subspace of the generic fiber of `E` corresponding to a subspace `W` of the generic fiber of
the subquotient `E_B / E_A`: the inverse image of `W` in `B`. -/
def subquotientComap (h : A ≤ B)
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX h)).obj) :
    Submodule X.functionField ((genericFiber X).obj E).obj :=
  (W.comap ((genericFiber X).map (E.subquotientπ hX h)).hom.hom).map
    ((genericFiber X).map (E.saturatedSubbundleι B hX)).hom.hom

variable {E} {hX} in
/-- A section of `E_B` has generic value in `subquotientComap W` exactly when its class in
`E_B / E_A` has generic value in `W`. -/
theorem sectionsToGenericFiber_mem_subquotientComap_iff {h : A ≤ B}
    {W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX h)).obj}
    {U : X.Opens} [Nonempty U] {s : Γ((E.saturatedSubbundle B hX).obj, U)} :
    sectionsToGenericFiber E U ((E.saturatedSubbundleι B hX).hom.app U s) ∈
        E.subquotientComap hX h W ↔
      sectionsToGenericFiber (E.subquotient hX h) U ((E.subquotientπ hX h).hom.app U s) ∈ W := by
  rw [sectionsToGenericFiber_naturality, sectionsToGenericFiber_naturality]
  refine ⟨?_, fun hs ↦ ⟨_, hs, rfl⟩⟩
  rintro ⟨v, hv, hvs⟩
  rwa [← genericFiber_map_injective (E.saturatedSubbundleι B hX) hvs]

/-- The subspace `subquotientComap W` lies in `B`. -/
theorem subquotientComap_le (h : A ≤ B)
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX h)).obj) :
    E.subquotientComap hX h W ≤ B :=
  LinearMap.map_le_range.trans_eq (E.range_genericFiber_map_saturatedSubbundleι B hX)

/-- The image of the generic fiber of `E_A` in that of `E_B` is the kernel of the projection onto
the generic fiber of `E_B / E_A`. -/
theorem ker_genericFiber_map_subquotientπ (h : A ≤ B) :
    LinearMap.ker ((genericFiber X).map (E.subquotientπ hX h)).hom.hom =
      A.comap ((genericFiber X).map (E.saturatedSubbundleι B hX)).hom.hom := by
  have hinj := genericFiber_map_injective (E.saturatedSubbundleι B hX)
  rw [← range_genericFiber_map_eq_ker _ _ (E.shortExact_subquotient hX h).exact]
  apply Submodule.map_injective_of_injective hinj
  rw [Submodule.map_comap_eq, range_genericFiber_map_saturatedSubbundleι, inf_eq_right.mpr h,
    ← LinearMap.range_comp]
  conv_rhs => rw [← E.range_genericFiber_map_saturatedSubbundleι A hX,
    ← E.saturatedSubbundleInclusion_comp_ι hX h, Functor.map_comp,
    ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp]

/-- The subspace `subquotientComap W` contains `A`. -/
theorem le_subquotientComap (h : A ≤ B)
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX h)).obj) :
    A ≤ E.subquotientComap hX h W := by
  intro v hv
  obtain ⟨u, rfl⟩ := (E.range_genericFiber_map_saturatedSubbundleι B hX).ge (h hv)
  refine ⟨u, ?_, rfl⟩
  have hu : u ∈ LinearMap.ker ((genericFiber X).map (E.subquotientπ hX h)).hom.hom := by
    rwa [ker_genericFiber_map_subquotientπ]
  exact LinearMap.ker_le_comap _ hu

/-- Every subspace between `A` and `B` comes from a subspace of the generic fiber of
`E_B / E_A`. -/
theorem exists_subquotientComap_eq (h : A ≤ B)
    {C : Submodule X.functionField ((genericFiber X).obj E).obj} (hAC : A ≤ C) (hCB : C ≤ B) :
    ∃ W, E.subquotientComap hX h W = C := by
  refine ⟨(C.comap ((genericFiber X).map (E.saturatedSubbundleι B hX)).hom.hom).map
    ((genericFiber X).map (E.subquotientπ hX h)).hom.hom, ?_⟩
  rw [subquotientComap, Submodule.comap_map_eq, ker_genericFiber_map_subquotientπ,
    sup_eq_left.mpr (Submodule.comap_mono hAC), Submodule.map_comap_eq,
    range_genericFiber_map_saturatedSubbundleι, inf_eq_right.mpr hCB]

/-- For a subspace `W` of the generic fiber of `E_B / E_A` with inverse image `C` in `B`, the image
of `E_C / E_A` in `E_B / E_A` is the saturated subsheaf with generic fiber `W`. -/
theorem affineRange_subquotientMap (h : A ≤ B)
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX h)).obj) :
    (E.subquotientMap hX (E.le_subquotientComap hX h W) h le_rfl
      (E.subquotientComap_le hX h W)).hom.affineRange =
        (E.subquotient hX h).saturatedSubsheaf W := by
  set C := E.subquotientComap hX h W
  have hAC : A ≤ C := E.le_subquotientComap hX h W
  have hCB : C ≤ B := E.subquotientComap_le hX h W
  -- On sections, the map sends the class of a section of `E_C` to its class in `E_B / E_A`.
  have hmap (U : X.Opens) (t : Γ((E.saturatedSubbundle C hX).obj, U)) :
      (E.subquotientMap hX hAC h le_rfl hCB).hom.app U ((E.subquotientπ hX hAC).hom.app U t) =
        (E.subquotientπ hX h).hom.app U ((E.saturatedSubbundleInclusion hX hCB).hom.app U t) := by
    have := congrArg (·.hom.app U t) (E.subquotientπ_comp_subquotientMap hX hAC h le_rfl hCB)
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
  · have : Subsingleton Γ((E.subquotient hX h).obj, U) :=
      ⟨fun s t ↦ Scheme.Modules.section_ext_of_isEmpty s t⟩
    exact Subsingleton.elim _ _
  ext q
  rw [Scheme.Modules.Hom.mem_affineRange_submodule_iff, mem_submodule_saturatedSubsheaf_iff]
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨t, rfl⟩ := (E.subquotientπ hX hAC).hom.app_surjective_of_epi_of_isAffineOpen _
      U.property p
    rw [hmap, ← sectionsToGenericFiber_mem_subquotientComap_iff, hι]
    exact (E.exists_saturatedSubbundleι_app_eq_iff C hX).mp ⟨t, rfl⟩
  · obtain ⟨b, rfl⟩ := (E.subquotientπ hX h).hom.app_surjective_of_epi_of_isAffineOpen _
      U.property q
    intro hb
    rw [← sectionsToGenericFiber_mem_subquotientComap_iff] at hb
    -- The representative `b` is a section of `E_C`.
    obtain ⟨t, ht⟩ := (E.exists_saturatedSubbundleι_app_eq_iff C hX).mpr hb
    refine ⟨(E.subquotientπ hX hAC).hom.app U t, (hmap U t).trans (congrArg _ ?_)⟩
    exact E.saturatedSubbundleι_app_injective B hX U ((hι U t).trans ht)

/-- **Saturated subbundles of a subquotient are subquotients.** For a subspace `W` of the generic
fiber of `E_B / E_A` with inverse image `C` in `B`, the saturated subbundle of `E_B / E_A` with
generic fiber `W` is `E_C / E_A`. -/
def subquotientSaturatedIso (h : A ≤ B)
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX h)).obj) :
    (E.subquotient hX (E.le_subquotientComap hX h W)).obj ≅
      ((E.subquotient hX h).saturatedSubbundle W hX).obj :=
  have := E.mono_subquotientMap hX (E.le_subquotientComap hX h W) h le_rfl
    (E.subquotientComap_le hX h W) inf_le_left
  asIso (E.subquotientMap hX (E.le_subquotientComap hX h W) h le_rfl
    (E.subquotientComap_le hX h W)).hom.toAffineRange ≪≫
      eqToIso (congrArg (·.sheaf) (E.affineRange_subquotientMap hX h W))

/-- The inverse image in `B` of a subspace `W` of the generic fiber of `E_B / E_A` has dimension
`dim A + dim W`. -/
theorem finrank_subquotientComap (h : A ≤ B)
    (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX h)).obj) :
    Module.finrank X.functionField (E.subquotientComap hX h W) =
      Module.finrank X.functionField A + Module.finrank X.functionField W := by
  rw [← E.finrank_add_rank_subquotient hX (E.le_subquotientComap hX h W) (genericPoint X),
    rank_eq_of_iso (E.subquotientSaturatedIso hX h W), rank_saturatedSubbundle]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
