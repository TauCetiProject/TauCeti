/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
import Mathlib.Algebra.Field.ZMod

/-!
# Reduction modulo two of an integral fundamental class

A surjective coefficient map preserves local generators in the manifold dimension.
For reduction modulo two there is a second step. We compare the image in relative
homology for coefficients ℤ/2 over ℤ with the image for coefficients over the field
𝔽₂, using exactness of the pair and naturality of the absolute comparison.

Consequently `TopCat.singularHomologyReductionModTwo` carries any integral fundamental
class to a mod-two fundamental class. On a compact Hausdorff manifold, possibly
disconnected, uniqueness identifies the latter with any chosen mod-two fundamental
class, also after pushforward by a continuous map.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module Set

namespace TauCeti

universe u w

variable {M E : Type w} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

/-- Outside the manifold dimension the local homology groups vanish, so
the local spanning condition holds for every class. -/
theorem isFundamentalClass_of_ne {R : Type u} [Ring R]
    {N : ModuleCat.{w} R} (hne : finrank ℝ E ≠ n)
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} R)) :
    IsFundamentalClass μ := by
  have := ChartedSpace.t1Space E M
  refine (isFundamentalClass_iff μ).2 fun x ↦ ?_
  have h := isZero_singularHomology_complSingleton_of_ne N (chartAt E x)
    (mem_chart_source E x) rfl hne.symm
  have := ModuleCat.isZero_iff_subsingleton.mp h
  exact Subsingleton.elim _ _

include E in
/-- A surjection on coefficients takes fundamental classes to
fundamental classes. The coefficient module need not be free. -/
theorem IsFundamentalClass.map_of_surjective {R : Type u} [Ring R]
    {N N' : ModuleCat.{w} R} (φ : N ⟶ N')
    (hφ : Function.Surjective φ)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} R)}
    (hμ : IsFundamentalClass μ) :
    IsFundamentalClass (((singularHomologyFunctor (ModuleCat.{w} R) n).map φ).app
      (TopCat.of M) μ) := by
  by_cases hn : finrank ℝ E = n
  case neg => exact isFundamentalClass_of_ne hn _
  have := ChartedSpace.t1Space E M
  refine (isFundamentalClass_iff _).2 fun x ↦ ?_
  let e (L : ModuleCat.{w} R) := localHomologyIsoOfChart L hn x
  apply (ModuleCat.span_singleton_apply_eq_top_iff (e N').hom).1
  have hm := (ModuleCat.span_singleton_apply_eq_top_iff (e N).hom).2
    ((isFundamentalClass_iff μ).1 hμ x)
  have he := ConcreteCategory.congr_hom
    (localHomologyIsoOfChart_hom_coefficient_naturality φ hn x)
    (singularHomologyToLocalHomology N x n μ)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at he
  erw [singularHomologyToLocalHomology_singularHomologyFunctor_map N φ x μ, he]
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨y, rfl⟩ := hφ z
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (by rw [hm]; exact Submodule.mem_top :
    y ∈ Submodule.span R {(e N).hom (singularHomologyToLocalHomology N x n μ)})
  exact Submodule.mem_span_singleton.mpr ⟨r, (map_smul φ.hom _ _).symm⟩

section ModTwo

local notation "L₂" => ModuleCat.of (ZMod 2) (ULift (ZMod 2))
local notation "A₂" => ModuleCat.of ℤ (ULift (ZMod 2))

/-- The comparison of integral homology with coefficients in ℤ/2 and mod-two
homology reflects vanishing on passage to relative homology. -/
theorem _root_.TopPair.singularHomologyπ_singularHomologyModTwoIso_eq_zero_iff
    (P : TopPair.{w}) (n : ℕ)
    (z : ((singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj A₂).obj P.fst) :
    P.singularHomologyπ L₂ n ((P.fst.singularHomologyModTwoIso n).hom z) = 0 ↔
      P.singularHomologyπ A₂ n z = 0 := by
  have h {R : Type} [Ring R] (N : ModuleCat.{w} R)
      (x : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).obj P.fst) :
      P.singularHomologyπ N n x = 0 ↔
        ∃ y, ((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).map P.map y = x := by
    rw [singularHomologyFunctor_obj_map]
    change x ∈ LinearMap.ker (P.singularHomologyπ N n).hom ↔ _
    exact (Set.ext_iff.mp (congrArg SetLike.coe
      (P.singularHomology_exact_space N n).moduleCat_range_eq_ker) x).symm
  erw [h L₂, h A₂]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (P.snd.singularHomologyModTwoIso n).hom).2 y
    refine ⟨a, (ConcreteCategory.bijective_of_isIso (P.fst.singularHomologyModTwoIso n).hom).1 ?_⟩
    exact (TopCat.singularHomologyModTwoIso_hom_naturality_apply P.map n a).trans hy
  · rintro ⟨y, rfl⟩
    exact ⟨_, (TopCat.singularHomologyModTwoIso_hom_naturality_apply P.map n y).symm⟩

include E in
/-- An integral fundamental class remains fundamental after reduction to ℤ/2
coefficients and comparison with homology over the field of two elements. -/
theorem IsFundamentalClass.modTwoIso_reductionMod
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift ℤ)) n :
      ModuleCat.{w} ℤ)} (hμ : IsFundamentalClass μ) :
    IsFundamentalClass (M := M) (N := L₂) (((TopCat.of M).singularHomologyModTwoIso n).hom
      ((TopCat.of M).singularHomologyReductionMod 2 n μ)) := by
  by_cases hn : finrank ℝ E = n
  case neg => exact isFundamentalClass_of_ne hn _
  have := ChartedSpace.t1Space E M
  have hν := hμ.map_of_surjective (E := E) (zmodCoefficientSequence 2).g
    ((ModuleCat.epi_iff_surjective _).1 (zmodCoefficientSequence_shortExact 2).epi_g)
  let e (x : M) := localHomologySingletonLinearEquiv L₂ hn
    (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)) x
  refine (isFundamentalClass_iff_isUnit_of_linearEquiv e _).2 fun x ↦ ?_
  apply isUnit_iff_ne_zero.2
  apply (e x).map_ne_zero_iff.mpr
  erw [singularHomologyToLocalHomology_eq_singularHomologyπ]
  have hx := hν.singularHomologyToLocalHomology_ne_zero hn x
  erw [singularHomologyToLocalHomology_eq_singularHomologyπ] at hx
  exact mt (TopPair.singularHomologyπ_singularHomologyModTwoIso_eq_zero_iff
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))) n _).mp hx

end ModTwo

section Small

variable {X Y : Type} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [ChartedSpace Y X]

include Y in
/-- Reducing an integral fundamental class gives a mod-two fundamental class. -/
theorem IsFundamentalClass.singularHomologyReductionModTwo
    {μ : ((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) n :
      ModuleCat.{0} ℤ)} (hμ : IsFundamentalClass μ) :
    IsFundamentalClass (M := X) (N := ModuleCat.of (ZMod 2) (ZMod 2))
      ((TopCat.of X).singularHomologyReductionModTwo n μ) := by
  erw [TopCat.singularHomologyReductionModTwo_apply, ModuleCat.restrictScalars.map_apply]
  have hu := (isFundamentalClass_singularHomologyFunctor_map_app_iff uliftIntIso.symm μ).2 hμ
  exact (isFundamentalClass_singularHomologyFunctor_map_app_iff
    (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso _).2
    (hu.modTwoIso_reductionMod (E := Y))

variable [CompactSpace X] [T2Space X]

/-- On a compact Hausdorff manifold, the reduction of the integral class
of any orientation is the unique mod-two fundamental class. -/
theorem HomologicalOrientation.singularHomologyReductionModTwo_intFundamentalClass
    (o : HomologicalOrientation X Y n) (hn : finrank ℝ Y = n)
    {ν : ((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))} (hν : IsFundamentalClass ν) :
    (TopCat.of X).singularHomologyReductionModTwo n (o.intFundamentalClass hn) = ν := by
  have h := (o.isFundamentalClass_intFundamentalClass hn).singularHomologyReductionModTwo (Y := Y)
  exact h.eq_of_subsingleton_units hn hν

variable {Z : Type} [TopologicalSpace Z]

/-- The mod-two class realized by an oriented manifold mapping to a space is
the reduction of the integral class realized by the same map. -/
theorem HomologicalOrientation.singularHomologyReductionModTwo_mapFundamentalClass
    (o : HomologicalOrientation X Y n) (hn : finrank ℝ Y = n)
    {ν : ((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))} (hν : IsFundamentalClass ν) (f : C(X, Z)) :
    (TopCat.of Z).singularHomologyReductionModTwo n
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map uliftIntIso.hom).app (TopCat.of Z)
        (o.mapFundamentalClass hn f)) =
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))).map
      (TopCat.ofHom f) ν := by
  erw [map_uliftIntIso_mapFundamentalClass, TopCat.singularHomologyReductionModTwo_naturality]
  exact congrArg _ (o.singularHomologyReductionModTwo_intFundamentalClass hn hν)

end Small

end TauCeti
end
