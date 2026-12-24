/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Triviality
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.LinearEquation

/-!
# Pencils through an effective Cartier divisor

If `H¹(X, 𝒪_X) = 0`, a section cutting out an effective Cartier divisor `D` extends
to a base-point-free pair precisely when the normal bundle on `D` is trivial.
The two sections then define a morphism to the projective line. The hyperplane cut out
by the first coordinate pulls back to `D` as a closed subscheme.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry.Scheme.Modules _root_.TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

/-- Two sections generate together if and only if the second generates on the
support of the zero scheme of the first. -/
theorem sup_nonvanishingLocus_eq_top_iff (s z : Γ(L.obj, ⊤)) :
    L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus z = ⊤ ↔
      ((L.zeroIdealSheaf s).support : Set X) ⊆ L.obj.nonvanishingLocus z := by
  have he : (L.obj.nonvanishingLocus s : Set X)ᶜ = (L.zeroIdealSheaf s).support := by
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, ← L.notMem_support_zeroIdealSheaf_iff, not_not]
  rw [← he, Set.compl_subset_iff_union, ← SetLike.coe_set_eq]
  rfl

/-- A section can be completed to a base-point-free pair precisely when the bundle
restricts trivially to its zero scheme, assuming vanishing of the lifting obstruction. -/
theorem mk_pullback_zeroIdealSheaf_eq_one_iff (s : Γ(L.obj, ⊤))
    (hvan : Subsingleton (Cohomology (L.obj ⊗ (L.zeroIdealSheaf s).sheaf) 1)) :
    LineBundleClass.mk ((pullback (L.zeroIdealSheaf s).subschemeι).obj L) = 1 ↔
      ∃ z : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus z = ⊤ := by
  simp only [sup_nonvanishingLocus_eq_top_iff]
  refine ⟨L.exists_support_subset_nonvanishingLocus_of_mk_pullback_eq_one _ hvan, ?_⟩
  rintro ⟨z, hz⟩
  apply L.mk_pullback_eq_one_of_range_subset_nonvanishingLocus _ z
  rwa [Scheme.IdealSheafData.range_subschemeι]

variable {I : X.IdealSheafData}

/-- For an effective Cartier divisor `D` on a scheme with `H¹(X, 𝒪_X) = 0`,
the normal bundle is trivial exactly when a base-point-free pair cuts out `D`
as the zero scheme of its first member. -/
theorem mk_pullback_eq_one_iff_exists_zeroIdealSheaf_eq_and_sup_eq_top
    (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1)) :
    LineBundleClass.mk ((pullback I.subschemeι).obj L) = 1 ↔
      ∃ s z : Γ(L.obj, ⊤), L.zeroIdealSheaf s = I ∧
        L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus z = ⊤ := by
  obtain ⟨s, hs⟩ := L.exists_zeroIdealSheaf_eq hI hL
  obtain ⟨t⟩ := nonempty_tensor_sheaf_iso_unit I L hI hL
  have ht := (subsingleton_cohomology_congr t 1).mpr hvan
  have pair (u : Γ(L.obj, ⊤)) (hu : L.zeroIdealSheaf u = I) :
      LineBundleClass.mk ((pullback I.subschemeι).obj L) = 1 ↔
        ∃ z : Γ(L.obj, ⊤), L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus z = ⊤ := by
    rw [← hu]
    exact L.mk_pullback_zeroIdealSheaf_eq_one_iff u (by rwa [hu])
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (pair s hs).mp h
    exact ⟨s, z, hs, hz⟩
  · rintro ⟨u, z, hu, hz⟩
    exact (pair u hu).mpr ⟨z, hz⟩

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A base-point-free pair gives a map to the projective line with the zero scheme
of its first member as the fibre above a section of the base. -/
theorem exists_projectiveMap_of_sup_eq_top (u z : Γ(L.obj, ⊤)) (hu : L.zeroIdealSheaf u = I)
    (hz : L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus z = ⊤)
    {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R)) :
    ∃ (s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤))
      (hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤),
      L.zeroIdealSheaf (s ⟨0⟩) = I ∧
      L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = f ∧
      ∃ σ : Spec (.of R) ⟶ Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R),
        σ ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = 𝟙 _ ∧
          σ.ker = zeroIdealSheaf ⟨Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) 1, inferInstance⟩
            (Proj.polynomialCoordinateSection ⊤ ⟨0⟩) ∧
          σ.ker.comap (L.projectiveMap s
            ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc) = I := by
  let s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤) := fun j ↦ if j.down = 0 then u else z
  have hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤ := by
    refine top_unique (hz.ge.trans (sup_le ?_ ?_))
    · exact le_iSup (fun j ↦ L.obj.nonvanishingLocus (s j)) (ULift.up 0)
    · exact le_iSup (fun j ↦ L.obj.nonvanishingLocus (s j)) (ULift.up 1)
  refine ⟨s, hc, hu, L.projectiveMap_appTop_toSpecCoeff s hc f, ?_⟩
  obtain ⟨σ, hσ, hk⟩ := Proj.exists_section_toSpecCoeff_ker_eq_iSup
    (R := R) (ULift.up 1 : ULift.{u} (Fin 2))
  let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R
  have he : σ.ker = zeroIdealSheaf ⟨Proj.twistingSheaf A 1, inferInstance⟩
      (Proj.polynomialCoordinateSection ⊤ ⟨0⟩) := by
    rw [hk]
    apply le_antisymm
    · refine iSup_le fun ⟨⟨j⟩, hj⟩ ↦ ?_
      fin_cases j
      · exact le_rfl
      · exact (hj rfl).elim
    · exact le_iSup_of_le ⟨⟨0⟩, by decide⟩ le_rfl
  refine ⟨σ, hσ, he, ?_⟩
  rw [he]
  rw [Proj.polynomialCoordinateSection_def]
  have hs0 : s ⟨0⟩ = u := ite_eq_left rfl
  simpa only [evalProjectiveLinearForm_X, hs0, hu] using
    L.comap_zeroIdealSheaf_projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc
      ⟨MvPolynomial.X ⟨0⟩, MvPolynomial.X_mem_homogeneousSubmodule _⟩

/-- A trivial normal bundle and vanishing first structure-sheaf cohomology yield
a morphism to the relative projective line pulling the first coordinate hyperplane
back to the prescribed divisor scheme-theoretically. -/
theorem exists_projectiveMap_of_mk_pullback_eq_one
    (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1))
    (h : LineBundleClass.mk ((pullback I.subschemeι).obj L) = 1)
    {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R)) :
    ∃ (s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤))
      (hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤),
      L.zeroIdealSheaf (s ⟨0⟩) = I ∧
      L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = f ∧
      ∃ σ : Spec (.of R) ⟶ Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R),
        σ ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = 𝟙 _ ∧
          σ.ker = zeroIdealSheaf ⟨Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) 1, inferInstance⟩
            (Proj.polynomialCoordinateSection ⊤ ⟨0⟩) ∧
          σ.ker.comap (L.projectiveMap s
            ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc) = I := by
  obtain ⟨u, z, hu, hz⟩ :=
    (L.mk_pullback_eq_one_iff_exists_zeroIdealSheaf_eq_and_sup_eq_top hI hL hvan).mp h
  exact L.exists_projectiveMap_of_sup_eq_top u z hu hz f

end TauCeti.AlgebraicGeometry.InvertibleSheaf
