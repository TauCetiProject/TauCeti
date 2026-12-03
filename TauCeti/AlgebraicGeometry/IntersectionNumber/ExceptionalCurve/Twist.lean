/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.ProjectionFormula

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
* for `1 ≤ i ≤ n + 2`, every global section of `L(iE)|_E` extends to a global section of `L(iE)`
  (`IdealSheafData.IsExceptionalCurveOfFirstKind.surjective_pullbackSectionsLE_of_mk_eq`);
* for `1 ≤ i ≤ n`, the restriction `L(iE)|_E` has nonnegative degree, hence is globally generated,
  so every point of `E` lies in the nonvanishing locus of a global section of `L(iE)`
  (`IdealSheafData.IsExceptionalCurveOfFirstKind.exists_mem_nonvanishingLocus_of_mk_eq`);
* for `i = n ≥ 1`, the restriction `L(nE)|_E` is trivial, and a single global section of `L(nE)`
  vanishes nowhere on `E`
  (`IdealSheafData.IsExceptionalCurveOfFirstKind.exists_support_subset_nonvanishingLocus_of_mk_eq`).

The twist `L(iE)` enters only through its class `[L] · [𝒪_X(-E)]^{-i}` in the Picard group, so the
statements apply to every line bundle `M` in that class. These are the cohomological inputs of
Castelnuovo's contraction theorem: for `L` ample with `H¹(X, L) = 0`, the sections of `L(nE)` are
constant along `E` and define the morphism contracting `E` to a point.

The two facts about the projective-line subscheme `E` used along the way hold for any closed
subscheme isomorphic to `ℙ¹_κ`: a line bundle on `X` whose restriction to `E` has degree at least
`-1` has `H¹(E, L|_E) = 0`
(`IdealSheafData.subsingleton_cohomology_one_pullback_subschemeι_of_projectiveLine`), and one of
nonnegative degree restricts to a globally generated line bundle on `E`
(`IdealSheafData.isGloballyGenerated_pullback_subschemeι_of_projectiveLine`).

## References

* [The Stacks Project, Lemma 54.16.7(1)](https://stacks.math.columbia.edu/tag/0C2J), the vanishing
  of `H¹(X, L(iE))`, and the lifting of sections along `E` in the proof of
  [Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.3.2, Castelnuovo's criterion.
* The induction on the twists is adapted from
  [QPainleve's projective morphisms collapsing exceptional curves](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Contraction.lean)
  (Apache-2.0).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData} {κ : Type u} [Field κ]
  (e : projectiveLine κ ≅ I.subscheme)

/-- The degree over `κ` of the restriction of a line bundle `M` to `E`, read on `ℙ¹_κ` through
`e`, is the intersection number of `M` with `ℙ¹_κ ⟶ E ⟶ X`. -/
private lemma eulerDegree_pullback_pullback_subschemeι (M : InvertibleSheaf X) :
    ((InvertibleSheaf.pullback e.hom).obj
        ((InvertibleSheaf.pullback I.subschemeι).obj M)).eulerDegree κ =
      LineBundleClass.intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk M) := by
  rw [LineBundleClass.intersectionNumber_def, ← LineBundleClass.pullback_comp,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]

/-- **No first cohomology in degree at least `-1` on a projective-line subscheme.** If the closed
subscheme `E` cut out by `I` is isomorphic to `ℙ¹_κ` through `e`, and the line bundle `M` on `X`
has degree at least `-1` on it, then `H¹(E, M|_E) = 0`. -/
theorem subsingleton_cohomology_one_pullback_subschemeι_of_projectiveLine (M : InvertibleSheaf X)
    (hM : -1 ≤ LineBundleClass.intersectionNumber κ (e.hom ≫ I.subschemeι)
      (LineBundleClass.mk M)) :
    Subsingleton (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj M).obj 1) := by
  let N := (InvertibleSheaf.pullback I.subschemeι).obj M
  have h := projectiveLine.subsingleton_cohomology_one_of_neg_one_le_eulerDegree κ
    ((InvertibleSheaf.pullback e.hom).obj N)
    ((eulerDegree_pullback_pullback_subschemeι e M).symm ▸ hM)
  rw [InvertibleSheaf.pullback_obj_obj] at h
  -- Regard `E` as a scheme over `κ` through `e`, so that `e` is an isomorphism over `κ`.
  let : I.subscheme.Over (Spec (.of κ)) := ⟨e.inv ≫ (projectiveLine κ ↘ Spec (.of κ))⟩
  have : e.hom.IsOver (Spec (.of κ)) := ⟨e.hom_inv_id_assoc _⟩
  exact (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso κ N.obj 1).toEquiv.subsingleton_congr.mp h

/-- **Generation in nonnegative degree on a projective-line subscheme.** If the closed subscheme
`E` cut out by `I` is isomorphic to `ℙ¹_κ` through `e`, and the line bundle `M` on `X` has
nonnegative degree on it, then the restriction `M|_E` is globally generated. -/
theorem isGloballyGenerated_pullback_subschemeι_of_projectiveLine (M : InvertibleSheaf X)
    (hM : 0 ≤ LineBundleClass.intersectionNumber κ (e.hom ≫ I.subschemeι)
      (LineBundleClass.mk M)) :
    ((InvertibleSheaf.pullback I.subschemeι).obj M).IsGloballyGenerated := by
  let N := (InvertibleSheaf.pullback I.subschemeι).obj M
  let P := (InvertibleSheaf.pullback e.hom).obj N
  have hP := (projectiveLine.isGloballyGenerated_of_nonneg_eulerDegree κ P
    ((eulerDegree_pullback_pullback_subschemeι e M).symm ▸ hM)).pullback e.inv
  -- Pulling `P = e^* N` back along `e⁻¹` recovers `N` up to isomorphism.
  have hN : LineBundleClass.mk ((InvertibleSheaf.pullback e.inv).obj P) = LineBundleClass.mk N := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, e.inv_hom_id, LineBundleClass.pullback_id]
  exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso
    (LineBundleClass.mk_eq_mk_iff.mp hN).some).mp hP

/-- If global sections of `M` restrict surjectively to `E`, a global section `t` of the restriction
`M|_E` extends to a global section of `M` not vanishing at the image of any point at which `t` does
not vanish. -/
private lemma exists_nonvanishingLocus_of_surjective {M : InvertibleSheaf X}
    (hsurj : Function.Surjective
      (I.subschemeι.pullbackSectionsLE M.obj ⊤ ⊤ I.subschemeι.preimage_top.ge))
    (t : Γ(((InvertibleSheaf.pullback I.subschemeι).obj M).obj, ⊤)) :
    ∃ s : Γ(M.obj, ⊤), ∀ y : I.subscheme,
      y ∈ ((InvertibleSheaf.pullback I.subschemeι).obj M).obj.nonvanishingLocus t →
        I.subschemeι y ∈ M.obj.nonvanishingLocus s := by
  let c := eqToIso (InvertibleSheaf.pullback_obj_obj I.subschemeι M)
  obtain ⟨s, hs⟩ := hsurj (c.hom.app ⊤ t)
  refine ⟨s, fun y hy ↦ ?_⟩
  rw [← Scheme.Modules.nonvanishingLocus_hom_app c, ← hs,
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq] at hy
  exact hy

namespace IsExceptionalCurveOfFirstKind

open LineBundleClass (intersectionNumber)

variable (hE : I.IsExceptionalCurveOfFirstKind)
include hE

/-- Twisting by the ideal sheaf of `E`: the cohomology of `M ⊗ I` is that of the line bundle
`M ⊗ 𝒪_X(-E)`. -/
private lemma subsingleton_cohomology_one_tensor_sheaf {M : InvertibleSheaf X}
    (h : Subsingleton
      (Cohomology (M.tensorProduct hE.isEffectiveCartier.toInvertibleSheaf).obj 1)) :
    Subsingleton (Cohomology (M.obj ⊗ I.sheaf) 1) := by
  have := ((cohomologyFunctor _ 1).mapIso (M.tensorProductObjIso
    hE.isEffectiveCartier.toInvertibleSheaf)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr
      |>.mp h
  rwa [IsEffectiveCartier.toInvertibleSheaf_obj] at this

omit hE in
/-- Twisting `L((i + 1)E)` by `𝒪_X(-E)` gives `L(iE)` in the Picard group. -/
private lemma mk_tensorProduct_of_mk_eq {D L M : InvertibleSheaf X} {i : ℕ}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk D)⁻¹ ^ (i + 1)) :
    LineBundleClass.mk (M.tensorProduct D) =
      LineBundleClass.mk L * (LineBundleClass.mk D)⁻¹ ^ i := by
  rw [LineBundleClass.mk_tensorProduct, hM]
  group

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
    exact ((cohomologyFunctor _ 1).mapIso
      hM.some).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hL
  | succ i ih =>
    -- In `0 ⟶ M ⊗ I ⟶ M ⟶ M ⊗ ι_* 𝒪_E ⟶ 0`, the kernel is `L(iE)` and the quotient is the
    -- restriction of `M` to `E`, of degree `n - i - 1 ≥ -1`.
    have h₁ : Subsingleton (Cohomology (M.obj ⊗ I.sheaf) 1) :=
      hE.subsingleton_cohomology_one_tensor_sheaf (ih (by omega) (mk_tensorProduct_of_mk_eq hM))
    have h₃ : Subsingleton (Cohomology (M.obj ⊗ I.pushforwardSubscheme) 1) := by
      have h := subsingleton_cohomology_one_pullback_subschemeι_of_projectiveLine e M
        (by rw [hE.intersectionNumber_of_mk_eq e hM]; push_cast; omega)
      rwa [← InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj,
        ← I.subsingleton_cohomology_tensor_pushforwardSubscheme_iff] at h
    have h₂ := subsingleton_cohomology_X₂ (I.shortExact_tensor_toPushforwardSubscheme M.obj) 1
      h₁ h₃
    exact ((cohomologyFunctor _ 1).mapIso
      (ρ_ M.obj)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h₂

/-- **Sections of twists by an exceptional curve extend from the curve.** With `E`, `e` and `L` as
in `subsingleton_cohomology_one_of_mk_eq`, and `n` the degree of `L` on `E`, let `M` be a line
bundle in the class of `L((i + 1)E)` with `0 ≤ i ≤ n + 1`. Then every global section of the
restriction `M|_E` is the restriction of a global section of `M`. -/
theorem surjective_pullbackSectionsLE_of_mk_eq {L : InvertibleSheaf X}
    (hL : Subsingleton (Cohomology L.obj 1)) {i : ℕ}
    (hi : (i : ℤ) ≤ intersectionNumber κ (e.hom ≫ I.subschemeι) (LineBundleClass.mk L) + 1)
    {M : InvertibleSheaf X}
    (hM : LineBundleClass.mk M = LineBundleClass.mk L * (LineBundleClass.mk
      hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ (i + 1)) :
    Function.Surjective
      (I.subschemeι.pullbackSectionsLE M.obj ⊤ ⊤ I.subschemeι.preimage_top.ge) :=
  I.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one M
    (hE.subsingleton_cohomology_one_tensor_sheaf
      (hE.subsingleton_cohomology_one_of_mk_eq e hL hi (mk_tensorProduct_of_mk_eq hM)))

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
  have hgen := isGloballyGenerated_pullback_subschemeι_of_projectiveLine e M
    (by rw [hE.intersectionNumber_of_mk_eq e hM]; push_cast; omega)
  obtain ⟨t, ht⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen y
  obtain ⟨s, hs⟩ := exists_nonvanishingLocus_of_surjective
    (hE.surjective_pullbackSectionsLE_of_mk_eq e hL (by omega) hM) t
  exact ⟨s, hs y ht⟩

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
  -- The restriction `N` of `M` to `E ≅ ℙ¹_κ` has degree zero, hence is trivial.
  have hN : LineBundleClass.mk N = 1 := by
    have hdeg : LineBundleClass.eulerDegree κ
        (LineBundleClass.pullback e.hom (LineBundleClass.mk N)) = 0 := by
      rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk,
        eulerDegree_pullback_pullback_subschemeι, hE.intersectionNumber_of_mk_eq e hM]
      push_cast
      omega
    have h1 : LineBundleClass.pullback e.hom (LineBundleClass.mk N) = 1 :=
      Additive.ofMul.injective <| (projectiveLine.picardDegreeEquiv κ).injective <| by
        rw [projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, ofMul_one, map_zero, hdeg]
    rw [← LineBundleClass.pullback_id (LineBundleClass.mk N), ← e.inv_hom_id,
      ← LineBundleClass.pullback_comp, h1, LineBundleClass.pullback_one]
  -- Hence some global section of `N` vanishes nowhere on `E`.
  obtain ⟨u, hu⟩ : I.subscheme.basicOpen (1 : Γ(I.subscheme, ⊤)) ∈
      Set.range (N.obj.nonvanishingLocus (U := ⊤)) := by
    rw [InvertibleSheaf.range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one hN ⊤]
    exact ⟨1, rfl⟩
  rw [Scheme.basicOpen_one] at hu
  obtain ⟨s, hs⟩ := exists_nonvanishingLocus_of_surjective
    (hE.surjective_pullbackSectionsLE_of_mk_eq e hL (by omega) hM) u
  refine ⟨s, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := I.range_subschemeι.ge hx
  exact hs y (by rw [hu]; exact TopologicalSpace.Opens.mem_top y)

end IsExceptionalCurveOfFirstKind

end AlgebraicGeometry.Scheme.IdealSheafData
