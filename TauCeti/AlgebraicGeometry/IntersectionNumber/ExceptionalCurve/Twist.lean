/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree

/-!
# Twisting a line bundle by an exceptional curve

Let `E ⊆ X` be an exceptional curve of the first kind, with ideal sheaf `I = 𝒪_X(-E)` and an
isomorphism `e : ℙ¹_κ ≅ E` with the projective line over a field `κ`. Let `L` be a line bundle on
`X` with `H¹(X, L) = 0` whose restriction to `E` has degree `n` over `κ`. Since the normal bundle
`𝒪_X(E)|_E` has degree `-1`, the twist `L(iE) = L ⊗ 𝒪_X(E)^{⊗ i}` restricts to `E` with degree
`n - i`. The exact sequence

`0 ⟶ L(iE) ⊗ I ⟶ L(iE) ⟶ L(iE)|_E ⟶ 0`, with `L(iE) ⊗ I ≅ L((i - 1)E)`,

and the vanishing of `H¹(ℙ¹_κ, 𝒪(d))` for `d ≥ -1` give, by induction on `i`:

* `H¹(X, L(iE)) = 0` for `0 ≤ i ≤ n + 1`
  (`IdealSheafData.IsExceptionalCurveOfFirstKind.subsingleton_cohomology_one_of_mk_eq`);
* for `1 ≤ i`, every global section of `L(iE)|_E` extends to a global section of `L(iE)`
  (`IdealSheafData.IsExceptionalCurveOfFirstKind.surjective_pullbackSectionsLE_of_mk_eq`);
* for `1 ≤ i ≤ n`, the restriction `L(iE)|_E` has nonnegative degree, hence is globally generated,
  so every point of `E` lies in the nonvanishing locus of a global section of `L(iE)`
  (`IdealSheafData.IsExceptionalCurveOfFirstKind.exists_mem_nonvanishingLocus_of_mk_eq`);
* for `i = n ≥ 1`, the restriction `L(nE)|_E` is trivial, and a single global section of `L(nE)`
  vanishes nowhere on `E`
  (`IdealSheafData.IsExceptionalCurveOfFirstKind.exists_support_subset_nonvanishingLocus_of_mk_eq`).

The twist `L(iE)` enters only through its class `[L] · [𝒪_X(-E)]^{-i}` in the Picard group, so the
statements apply to every line bundle `M` in that class. In the contraction argument, the lifted
section generates `L(nE)` along `E`, as used in the proof of Stacks Lemma 54.16.8.

## References

* [The Stacks Project, Lemma 54.16.7(1)](https://stacks.math.columbia.edu/tag/0C2J), the vanishing
  of `H¹(X, L(iE))`, and the lifting of sections along `E` in the proof of
  [Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.3.2, Castelnuovo's criterion.
* The induction and the section-generation arguments are adapted from
  [QPainleve's projective morphisms collapsing exceptional curves](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Contraction.lean)
  (Apache-2.0). The projective-line inputs are credited in
  `LineBundle.ProjectiveLine.Cohomology` and `LineBundle.ProjectiveLine.GlobalGeneration`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData} {κ : Type u} [Field κ]
  (e : projectiveLine κ ≅ I.subscheme)

namespace IsExceptionalCurveOfFirstKind

/-- If the class of `M` is the class of `L` times `[D]⁻¹ ^ (i + 1)`, tensoring
with `D` cancels one inverse factor. -/
private lemma mk_tensorProduct_of_mk_eq {D L M : InvertibleSheaf X} {i : ℕ}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk D)⁻¹ ^ (i + 1)) :
    LineBundleClass.mk (M.tensorProduct D) =
      LineBundleClass.mk L * (LineBundleClass.mk D)⁻¹ ^ i := by
  rw [LineBundleClass.mk_tensorProduct, hM]
  group

open LineBundleClass (intersectionNumber intersectionNumber_mk
  intersectionNumber_pullback pullback_mk)

variable (hE : I.IsExceptionalCurveOfFirstKind)
include hE

/-- The restriction of the twist `L(iE)` to `E` has degree `n - i` over `κ`, where `n` is the
degree of the restriction of `L`. -/
private lemma intersectionNumber_of_mk_eq {L M : InvertibleSheaf X} {i : ℕ}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk
      hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ i) :
    intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk M) =
      intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk L) - i := by
  rw [hM, LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_pow_of_isIntegral,
    LineBundleClass.intersectionNumber_inv_of_isIntegral,
    hE.intersectionNumber_comp_mk_toInvertibleSheaf e]
  ring

/-- The pullback of the twist `L(iE)` to `ℙ¹_κ` through `e` has degree `n - i` over `κ`, where `n`
is the degree of the restriction of `L`. -/
private lemma eulerDegree_pullback_of_mk_eq {L M : InvertibleSheaf X} {i : ℕ}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk
      hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ i) :
    ((InvertibleSheaf.pullback e.hom).obj
        ((InvertibleSheaf.pullback I.subschemeι).obj M)).eulerDegree κ =
      intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk L) - i := by
  rw [← intersectionNumber_mk, ← pullback_mk, intersectionNumber_pullback,
    hE.intersectionNumber_of_mk_eq e hM]

/-- **Twists by an exceptional curve keep `H¹ = 0`.** Let `E` be an exceptional curve of the first
kind, `e : ℙ¹_κ ≅ E`, and `L` a line bundle with `H¹(X, L) = 0` whose restriction to `E` has degree
`n` over `κ`. For `0 ≤ i ≤ n + 1`, every line bundle `M` in the class of the twist
`L(iE) = L ⊗ 𝒪_X(E)^{⊗ i}` has `H¹(X, M) = 0`. -/
theorem subsingleton_cohomology_one_of_mk_eq {L : InvertibleSheaf X}
    (hL : Subsingleton (Cohomology L.obj 1)) {i : ℕ}
    (hi : (i : ℤ) ≤ intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk L) + 1)
    {M : InvertibleSheaf X}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk
      hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ i) :
    Subsingleton (Cohomology M.obj 1) := by
  induction i generalizing M with
  | zero =>
    rw [pow_zero, mul_one, LineBundleClass.mk_eq_mk_iff] at hM
    exact (Scheme.Modules.subsingleton_cohomology_congr hM.some 1).mpr hL
  | succ i ih =>
    -- In `0 ⟶ M ⊗ I ⟶ M ⟶ M ⊗ ι_* 𝒪_E ⟶ 0`, the kernel is `L(iE)` and the quotient is the
    -- restriction of `M` to `E`, of degree `n - i - 1 ≥ -1`.
    have h₁ : Subsingleton (Cohomology (M.obj ⊗ I.sheaf) 1) :=
      (hE.isEffectiveCartier.subsingleton_cohomology_tensor_sheaf_iff M 1).mp
        (ih (by omega) (mk_tensorProduct_of_mk_eq hM))
    have h₃ : Subsingleton (Cohomology (M.obj ⊗ I.pushforwardSubscheme) 1) := by
      have h := projectiveLine.subsingleton_cohomology_one_of_iso e
        ((InvertibleSheaf.pullback I.subschemeι).obj M) (by
          rw [hE.eulerDegree_pullback_of_mk_eq e hM]
          push_cast
          omega)
      rwa [← InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj,
        ← I.subsingleton_cohomology_tensor_pushforwardSubscheme_iff] at h
    have h₂ := subsingleton_cohomology_X₂ (I.shortExact_tensor_toPushforwardSubscheme M.obj) 1
      h₁ h₃
    exact (Scheme.Modules.subsingleton_cohomology_congr (ρ_ M.obj) 1).mp h₂

/-- **Sections of twists by an exceptional curve extend from the curve.** With `E` and `L` as in
`subsingleton_cohomology_one_of_mk_eq`, let `M` be a line bundle in the class of
`L((i + 1)E)`. Then every global section of the restriction `M|_E` is the restriction of a global
section of `M`. Above the cohomology bound, the restriction has negative degree and its
only global section is zero. -/
theorem surjective_pullbackSectionsLE_of_mk_eq {L : InvertibleSheaf X}
    (hL : Subsingleton (Cohomology L.obj 1)) {i : ℕ}
    {M : InvertibleSheaf X}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk
      hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ (i + 1)) :
    Function.Surjective
      (I.subschemeι.pullbackSectionsLE M.obj ⊤ ⊤ I.subschemeι.preimage_top.ge) := by
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  by_cases hi : (i : ℤ) ≤ intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk L) + 1
  · exact I.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
      ((InvertibleSheaf.toFiniteLocallyFree X).obj M)
      ((hE.isEffectiveCartier.subsingleton_cohomology_tensor_sheaf_iff M 1).mp
        (hE.subsingleton_cohomology_one_of_mk_eq e hL hi
          (mk_tensorProduct_of_mk_eq hM)))
  · intro s
    let N := (InvertibleSheaf.pullback I.subschemeι).obj M
    let P := (InvertibleSheaf.pullback e.hom).obj N
    have hdeg : P.eulerDegree κ < 0 := by
      dsimp only [P, N]
      rw [hE.eulerDegree_pullback_of_mk_eq e hM]
      push_cast
      omega
    let a := e.hom.pullbackSectionsLE N.obj ⊤ ⊤ e.hom.preimage_top.ge
    have htop : IsIso (homOfLE e.hom.preimage_top.ge) :=
      homOfLE_isIso_of_eq _ e.hom.preimage_top.symm
    have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app N.obj).app ⊤) :=
      Scheme.Modules.isIso_unit_app_app_of_le_opensRange e.hom N.obj
        (fun y _ ↦ Scheme.Hom.mem_opensRange.mpr (e.hom.homeomorph.surjective y))
    have hinj : Function.Injective (e.hom.pullbackSections N.obj ⊤) := by
      rw [funext (e.hom.pullbackSections_apply N.obj ⊤)]
      exact (ConcreteCategory.bijective_of_isIso _).injective
    have ha : Function.Injective a :=
      e.hom.pullbackSectionsLE_injective_of_isIso _ _ _ _ hinj
    have hs : a s = 0 := by
      by_contra hn
      exact (not_le_of_gt hdeg) (P.eulerDegree_nonneg_of_ne_zero κ (a s) hn)
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact ha ((map_zero a).trans hs.symm)

/-- **Twists by an exceptional curve are generated along the curve.** With `E`, `e` and `L` as in
`subsingleton_cohomology_one_of_mk_eq`, and `n` the degree of `L` on `E`, let `M` be a line bundle
in the class of `L((i + 1)E)` with `i + 1 ≤ n`. Then every point of `E` lies in the nonvanishing
locus of a global section of `M`. -/
theorem exists_mem_nonvanishingLocus_of_mk_eq {L : InvertibleSheaf X}
    (hL : Subsingleton (Cohomology L.obj 1)) {i : ℕ}
    (hi : (i : ℤ) + 1 ≤ intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk L))
    {M : InvertibleSheaf X}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk
      hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ (i + 1))
    {x : X} (hx : x ∈ I.support) :
    ∃ s : Γ(M.obj, ⊤), x ∈ M.obj.nonvanishingLocus s := by
  obtain ⟨y, rfl⟩ := I.range_subschemeι.ge hx
  have hgen := projectiveLine.isGloballyGenerated_of_iso e
    ((InvertibleSheaf.pullback I.subschemeι).obj M) (by
      rw [hE.eulerDegree_pullback_of_mk_eq e hM]
      push_cast
      omega)
  obtain ⟨t, ht⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen y
  obtain ⟨s, hs⟩ := I.subschemeι.exists_mapsTo_nonvanishingLocus_of_surjective_pullbackSectionsLE
    M (hE.surjective_pullbackSectionsLE_of_mk_eq hL hM) t
  exact ⟨s, hs y ht⟩

/-- The twist `L(iE)` is trivial on `E` when `i` is the degree of `L|_E`. -/
theorem mk_pullback_subschemeι_eq_one_of_mk_eq {L : InvertibleSheaf X} {i : ℕ}
    (hi : (i : ℤ) = intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk L))
    {M : InvertibleSheaf X}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk
      hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ i) :
    LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj M) = 1 := by
  apply (LineBundleClass.pullbackEquiv e).injective
  rw [map_one, LineBundleClass.pullbackEquiv_apply]
  apply (LineBundleClass.eulerDegree_eq_zero_iff_of_genus_eq_zero
    (Scheme.IsCurveOver.coheight_le_one (k := κ))
    (projectiveLine.bijective_baseRingToGlobalSections κ).surjective
    (projectiveLine.genus_eq_zero κ) _).mp
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk,
    hE.eulerDegree_pullback_of_mk_eq e hM, hi, sub_self]

/-- **A section of the degree-zero twist vanishing nowhere on the exceptional curve.** With `E`,
`e` and `L` as in `subsingleton_cohomology_one_of_mk_eq`, suppose that `L` has degree `i + 1 ≥ 1`
on `E`, and let `M` be a line bundle in the class of `L((i + 1)E)`, which is trivial on `E`. Then
some global section of `M` vanishes nowhere on `E`. -/
theorem exists_support_subset_nonvanishingLocus_of_mk_eq {L : InvertibleSheaf X}
    (hL : Subsingleton (Cohomology L.obj 1)) {i : ℕ}
    (hi : (i : ℤ) + 1 = intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk L))
    {M : InvertibleSheaf X}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk
      hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ (i + 1)) :
    ∃ s : Γ(M.obj, ⊤), (I.support : Set X) ⊆ M.obj.nonvanishingLocus s := by
  let N := (InvertibleSheaf.pullback I.subschemeι).obj M
  have hN : LineBundleClass.mk N = 1 :=
    hE.mk_pullback_subschemeι_eq_one_of_mk_eq e (by exact_mod_cast hi) hM
  -- Hence some global section of `N` vanishes nowhere on `E`.
  obtain ⟨u, hu⟩ : I.subscheme.basicOpen (1 : Γ(I.subscheme, ⊤)) ∈
      Set.range (N.obj.nonvanishingLocus (U := ⊤)) := by
    rw [InvertibleSheaf.range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one hN ⊤]
    exact ⟨1, rfl⟩
  rw [Scheme.basicOpen_one] at hu
  obtain ⟨s, hs⟩ := I.subschemeι.exists_mapsTo_nonvanishingLocus_of_surjective_pullbackSectionsLE
    M (hE.surjective_pullbackSectionsLE_of_mk_eq hL hM) u
  refine ⟨s, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := I.range_subschemeι.ge hx
  exact hs y (by rw [hu]; exact TopologicalSpace.Opens.mem_top y)

end IsExceptionalCurveOfFirstKind

end AlgebraicGeometry.Scheme.IdealSheafData
