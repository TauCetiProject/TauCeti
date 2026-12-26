/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# The canonical section of a Cartier ideal

The inclusion of an ideal sheaf into the structure sheaf gives a global section of its dual.
For an effective Cartier ideal, the section generates the dual at precisely the points outside
the support of the ideal. This identifies an affine complement with the nonvanishing locus of
a section of the associated line bundle, or of any line bundle in its class
(`IsEffectiveCartier.exists_nonvanishingLocus_eq_support_compl`).

Twisting by the canonical section removes the divisor from nonvanishing loci. If `E` is the
effective Cartier divisor cut out by an ideal `I`, a section `t` of a line bundle `L` gives, for
`n > 0`, a section of the twist `L(nE)` vanishing along `E`, whose nonvanishing locus is `X_t ∖ E`
(`IsEffectiveCartier.exists_nonvanishingLocus_eq_inf_support_compl`); when `X_t` is affine, so is
`X_t ∖ E` (`IdealSheafData.isAffineOpen_inf_support_compl_of_locallyPrincipal`, applied to
`IsEffectiveCartier.locallyPrincipal`). In the contraction of an exceptional curve `E` of the first
kind, the twists of the sections defining an initial projective embedding, together with a section
of `L(nE)` generating it along `E`, define a morphism to projective space; the first map in its
Stein factorization is the contraction.

## References

* The Stacks Project, Section 31.14, *Effective Cartier divisors and invertible sheaves*.
* The Stacks Project, [Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M), whose proof uses
  sections of `L(nE)` that vanish along an exceptional curve `E` and whose nonvanishing loci away
  from `E` are those of the original sections, `X_t ∖ E`.
* The twisting of sections away from `E` follows `exists_twisted_sections` in
  [QPainleve's global generation from an ample Cartier restriction](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/GlobalGeneration.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalClosed Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The section of the dual of an ideal sheaf corresponding to its inclusion in the structure
sheaf. -/
noncomputable def dualSheafSection (I : X.IdealSheafData) : Γ(I.sheaf.dual, ⊤) :=
  (I.sheaf.ihomObjEquiv (SheafOfModules.unit X.ringCatSheaf) ⊤).symm (I.sheafι.over ⊤)

/-- Under the internal Hom equivalence, the canonical section is the ideal inclusion. -/
@[simp]
theorem ihomObjEquiv_dualSheafSection (I : X.IdealSheafData) :
    I.sheaf.ihomObjEquiv (SheafOfModules.unit X.ringCatSheaf) ⊤ I.dualSheafSection =
      I.sheafι.over ⊤ :=
  Equiv.apply_symm_apply _ _

/-- The canonical section evaluated at a germ is the germ of its image under the inclusion. -/
theorem ihomStalkEquiv_germ_dualSheafSection (I : X.IdealSheafData) (x : X)
    [I.sheaf.IsFinitePresentation] {U : X.Opens} (hxU : x ∈ U) (t : Γ(I.sheaf, U)) :
    I.sheaf.ihomStalkEquiv (SheafOfModules.unit X.ringCatSheaf) x
        ((Scheme.Modules.presheaf (I.sheaf.dual : X.Modules)).germ
          ⊤ x (Opens.mem_top x) I.dualSheafSection)
        (I.sheaf.presheaf.germ U x hxU t) =
      Scheme.Modules.unitStalkLinearEquiv x (X.presheaf.germ U x hxU (I.sheafι.app U t)) := by
  let M : SheafOfModules X.ringCatSheaf := I.sheaf
  let N := SheafOfModules.unit X.ringCatSheaf
  -- The sheaf dual is the internal Hom into the unit module.
  let D := (ihom M).obj N
  -- Scheme.Modules.presheaf takes the underlying module presheaf M.val.presheaf.
  -- Thus these are the two scheme-module germs in the stated equation.
  let d := TopCat.Presheaf.germ D.val.presheaf ⊤ x (Opens.mem_top x) I.dualSheafSection
  let m := TopCat.Presheaf.germ M.val.presheaf U x hxU t
  refine (congrArg (fun f ↦ f m) (M.ihomStalkEquiv_apply N x d)).trans ?_
  refine (M.ihomStalkComparison_germ_apply N x ⊤ (Opens.mem_top x)
    I.dualSheafSection U (homOfLE le_top) hxU t).trans ?_
  rw [ihomObjEquiv_dualSheafSection]
  exact (Scheme.Modules.unitStalkLinearEquiv_germ x U hxU (I.sheafι.app U t)).symm

private theorem surjective_iff_stalkIdeal_eq_top {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (x : X)
    (φ : I.sheaf.presheaf.stalk x →ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (hφ : ∀ (U : X.Opens) (hxU : x ∈ U) (t : Γ(I.sheaf, U)),
      φ (I.sheaf.presheaf.germ U x hxU t) = X.presheaf.germ U x hxU (I.sheafι.app U t)) :
    Function.Surjective φ ↔ I.stalkIdeal x = ⊤ := by
  constructor
  · intro hs
    obtain ⟨m, hm⟩ := hs 1
    obtain ⟨U, hxU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq I.sheaf.presheaf m
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hVU) x hxV, hφ] at hm
    apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
    rw [← hm, I.stalkIdeal_eq_map ⟨V, hV⟩ x hxV]
    apply Ideal.mem_map_of_mem
    rw [← I.sections_eq_ideal ⟨V, hV⟩]
    exact I.sheafι_app_mem _ _
  · intro ht
    obtain ⟨U, hxU, a, -, ha⟩ := (isEffectiveCartier_iff I).mp hI x
    have hu : IsUnit (X.presheaf.germ U.val x hxU a) := by
      rw [I.stalkIdeal_eq_map U x hxU, ha, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_eq_top] at ht
      exact ht
    have ha' : a ∈ I.sections U.val :=
      (I.sections_eq_ideal U).trans ha ▸ Ideal.subset_span (Set.mem_singleton a)
    let t := I.sectionMk a ha'
    have ht' := hφ U.val hxU t
    rw [I.sheafι_app_sectionMk] at ht'
    exact LinearMap.range_eq_top.mp
      (Ideal.eq_top_of_isUnit_mem (LinearMap.range φ) ⟨_, ht'⟩ hu)

/-- The dual of the ideal sheaf of an effective Cartier divisor is invertible. -/
theorem IsEffectiveCartier.isInvertible_dual_sheaf {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) :
    SheafOfModules.isInvertible X (I.sheaf.dual : X.Modules) := by
  let := hI.isInvertible_sheaf
  exact SheafOfModules.IsInvertible.dual I.sheaf

/-- The canonical section of the dual of an effective Cartier ideal is nonvanishing exactly
on the complement of the ideal's support. -/
theorem IsEffectiveCartier.nonvanishingLocus_dualSheafSection {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) :
    @Scheme.Modules.nonvanishingLocus X I.sheaf.dual hI.isInvertible_dual_sheaf ⊤
      I.dualSheafSection = I.support.compl := by
  let := hI.isInvertible_sheaf
  have : I.sheaf.IsFinitePresentation := Scheme.Modules.isFinitePresentation_of_isInvertible _
  let D : X.Modules := I.sheaf.dual
  let F : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let _ : SheafOfModules.isInvertible X D := hI.isInvertible_dual_sheaf
  ext x
  let R := X.presheaf.stalk x
  let W := I.sheaf.presheaf.stalk x
  let e₀ : D.presheaf.stalk x ≃ₗ[R] (W →ₗ[R] F.presheaf.stalk x) :=
    I.sheaf.ihomStalkEquiv F x
  let e₁ : (W →ₗ[R] F.presheaf.stalk x) ≃ₗ[R] (W →ₗ[R] R) :=
    (LinearEquiv.refl R W).arrowCongr (Scheme.Modules.unitStalkLinearEquiv x).symm
  let e := e₀.trans e₁
  let φ := e (D.presheaf.germ ⊤ x (Opens.mem_top x) I.dualSheafSection)
  let b := (I.sheaf.nonempty_linearEquiv_stalk_of_isInvertible x).some
  -- Membership in the complement open is nonmembership in the closed support.
  change x ∈ D.nonvanishingLocus I.dualSheafSection ↔ x ∉ I.support
  refine (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (M := D)
    (s := I.dualSheafSection) (Opens.mem_top x)).trans ?_
  rw [← Submodule.map_eq_top_iff (e := e), ← Submodule.span_image_linearEquiv, Set.image_singleton]
  -- Name the image germ by its transported linear functional.
  change Submodule.span (X.presheaf.stalk x) {φ} = ⊤ ↔ x ∉ I.support
  rw [b.span_singleton_eq_top_iff_surjective, I.mem_support_iff_stalkIdeal_ne_top, not_ne_iff]
  have hφ (U : X.Opens) (hxU : x ∈ U) (t : Γ(I.sheaf, U)) :
      φ (I.sheaf.presheaf.germ U x hxU t) = X.presheaf.germ U x hxU (I.sheafι.app U t) := by
    simp only [φ, e, e₁, e₀, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
      LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    refine (congrArg (Scheme.Modules.unitStalkLinearEquiv x).symm
      (I.ihomStalkEquiv_germ_dualSheafSection x hxU t)).trans ?_
    exact (congrArg (Scheme.Modules.unitStalkLinearEquiv x).symm
      (Scheme.Modules.unitStalkLinearEquiv_germ x U hxU (I.sheafι.app U t))).trans
      (Scheme.Modules.unitStalkLinearEquiv_symm_germ x U hxU (I.sheafι.app U t))
  exact surjective_iff_stalkIdeal_eq_top hI x φ hφ

/-- A line bundle of the class of the dual Cartier ideal has a section whose
nonvanishing locus is the complement of the support of the ideal. -/
theorem IsEffectiveCartier.exists_nonvanishingLocus_eq_support_compl {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (L : InvertibleSheaf X)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf.dual = LineBundleClass.mk L) :
    ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = I.support.compl := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL
  have hobj : I.sheaf.dual = hI.toInvertibleSheaf.dual.obj := by
    rw [InvertibleSheaf.dual_obj, IsEffectiveCartier.toInvertibleSheaf_obj]
  let e' : (I.sheaf.dual : X.Modules) ≅ L.obj := eqToIso hobj ≪≫ e
  have := hI.isInvertible_dual_sheaf
  exact ⟨Scheme.Modules.Hom.app e'.hom ⊤ I.dualSheafSection,
    (Scheme.Modules.nonvanishingLocus_hom_app e' I.dualSheafSection).trans
      hI.nonvanishingLocus_dualSheafSection⟩

/-- **Twisting sections away from an effective Cartier divisor.** Let `E` be the effective Cartier
divisor cut out by `I`, so that `𝒪_X(E)` has the class `[I]⁻¹`. Let `t` be a section over `U` of a
line bundle `L` and `n > 0`. Every line bundle `M` in the class of the twist
`L(nE) = L ⊗ 𝒪_X(E)^{⊗ n}` has a section over `U` whose nonvanishing locus is exactly `X_t ∖ E`:
the product of `t` with the canonical section of `𝒪_X(nE)`, transported to `M` along a chosen
isomorphism `L(nE) ≅ M`. -/
theorem IsEffectiveCartier.exists_nonvanishingLocus_eq_inf_support_compl {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {L M : InvertibleSheaf X} {n : ℕ} (hn : 0 < n)
    (hM : LineBundleClass.mk M =
      LineBundleClass.mk L * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ n)
    {U : X.Opens} (t : Γ(L.obj, U)) :
    ∃ s : Γ(M.obj, U), M.obj.nonvanishingLocus s = L.obj.nonvanishingLocus t ⊓ I.support.compl := by
  have hJ := TauCeti.isEffectiveCartier_pow hI n
  -- The line bundle `𝒪_X(nE)`, with a section whose nonvanishing locus is the complement of `E`.
  let O : InvertibleSheaf X := hJ.toInvertibleSheaf.dual
  have hO : LineBundleClass.mk O = (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ n := by
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_toInvertibleSheaf_pow, inv_pow]
  obtain ⟨σ, hσ⟩ := hJ.exists_nonvanishingLocus_eq_support_compl O rfl
  obtain ⟨φ⟩ : Nonempty ((L.tensorProduct O).obj ≅ M.obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, LineBundleClass.mk_tensorProduct, hO, hM]
  refine ⟨φ.hom.app U ((L.tensorProductObjIso O).symm.hom.app U (Scheme.Modules.tmulRight L.obj
    (O.obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op σ) t)), ?_⟩
  simp only [Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tmulRight,
    Scheme.Modules.nonvanishingLocus_map, hσ]
  rw [support_pow _ n hn.ne', ← inf_assoc, inf_eq_left.mpr (Scheme.Modules.nonvanishingLocus_le t)]

end AlgebraicGeometry.Scheme.IdealSheafData
