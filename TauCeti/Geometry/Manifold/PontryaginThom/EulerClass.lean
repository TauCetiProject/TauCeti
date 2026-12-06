/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.Geometry.Manifold.PontryaginThom.FundamentalClass
public import TauCeti.Geometry.Manifold.PontryaginThom.ZeroClass
public import TauCeti.Topology.VectorBundle.Orientation.ZeroMultiplicity
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# The Euler class of a plane bundle is the sum of the Thom classes of the zero components

Let `E → B` be an oriented real plane bundle with model fibre `ℂ`, over a Hausdorff space `B`,
and let `s` be a continuous section whose zeros lie in the union of finitely many pairwise disjoint
compact cores `f i (S i)` of framed tubes `τ i : S i × ℂ → B`. Suppose that near each core, in a
trivialization reading the orientation as the complex one, the fibre coordinate of `s` is
`u i * g i ^ m i`, with `u i` vanishing nowhere and `g i` vanishing exactly on the core and close
to the normal coordinate of the tube. Then the Euler class of `E` is the sum, with multiplicities,
of the classes pulled back by the Pontryagin–Thom collapses `c i : B → ℂ⁺` of the tubes:

`e(E) = ∑ i, m i • c i^* θ`

(`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`), where `θ` is
a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the
complex orientation. The relative Euler class `s^* U ∈ H²(B, B ∖ Z; ℤ)`, with `Z` the union of
the cores, is the same sum of the relative collapse classes
(`TauCeti.VectorBundleOrientation.`
`singularCohomologyMap_thomClass_eq_sum_nsmul_pontryaginThomCollapsePairMap`).

The class `c i^* θ` is the Thom class of the tube `τ i`. Capping a class of `B` with a class pulled
back along the collapse is computed along the core: with cohomology coefficients in the monoidal
unit, the pull-back of a class taking the value `1` on the local orientation of the fibre caps a
fundamental class of `B` to the image of a fundamental class of the core
(`TauCeti.IsFramedTube.exists_isFundamentalClass_singularCap_pontryaginThomCollapse`). So the
formula says that the Euler class is carried by the zero cycle `∑ i, m i • f i (S i)` of the
section, each component weighted by its order of vanishing. For a complex line bundle, whose first
Chern class is the Euler class of its complex orientation (`TauCeti.lineFirstChernClass`), it
writes `c₁` through the Thom classes of the components of the zero cycle.

**The cap form.** Capping a fundamental class `[B] ∈ H_n(B; ℤ)` with the Euler class gives the
image of the zero cycle: there are fundamental classes `[S i]` of the cores with

`[B] ⌢ e(E) = ∑ i, m i • (f i)_*[S i]`

(`TauCeti.VectorBundleOrientation.exists_isFundamentalClass_singularCap_eulerClass_eq_sum_nsmul`),
in the integral coefficients `ULift ℤ` of Euler classes and fundamental classes. The cap formula
above is stated with the unit `ℤ` of `ModuleCat ℤ` as coefficients and with the `ℤ`-linear
structure `ModuleCat.instLinear`. The proof reads a unit-coefficient class `t` taking the value `1`
on the local orientation of `ℂ` in the coefficients `ULift ℤ`, through the isomorphism
`TauCeti.integralCoeffIso`; the result `θ` restricts to the generator selected by the complex
orientation. Changing the coefficients commutes with the restriction, the map to absolute
cohomology and the pull-backs along the collapses
(`TopPair.singularCohomologyChainCoefficientMap_naturality`,
`TopPair.singularCohomologyπ_comp_singularCohomologyChainCoefficientMap` and their analogues for
the cochain values), and with the cap product (`TopCat.singularCap_coefficient_naturality`). This
part is proved for every presentation of the `ℤ`-linear structure of `ModuleCat ℤ`, by substituting
`ModuleCat.instLinear` for it, so that it applies to Euler classes, which carry the synthesized
structure.

The proof combines two results.
`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul` writes the Euler class as
`∑ i, m i • c i` for any classes `c i ∈ H²(B, B ∖ f i (S i); ℤ)` restricting, on a neighbourhood
`W i` of the core, to the zero class of the local defining function `g i : W i → ℂ`. The collapse
class of the tube is such a class
(`TauCeti.IsFramedTube.`
`zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap`): on the part of the
tube near the core that lies in `W i`, the straight-line homotopy from `g i` to the normal
coordinate of the tube avoids `0` off the core, and the normal coordinate is the collapse there.
The closeness of `g i` to the normal coordinate holds when the derivative of `g i` along the fibres
of the tube is the identity at the core
(`TauCeti.IsFramedTube.`
`zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap_of_hasFDerivAt`).

## Main results

* `TauCeti.VectorBundleOrientation.`
  `singularCohomologyMap_thomClass_eq_sum_nsmul_pontryaginThomCollapsePairMap`: the relative Euler
  class of a section is the sum, with the orders of vanishing, of the relative collapse classes of
  framed tubes around the components of its zero set.
* `TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`: the Euler class
  of a plane bundle is the sum, with the orders of vanishing of a section, of the classes pulled
  back by the collapses of framed tubes around the components of its zero set.
* `TauCeti.VectorBundleOrientation.exists_isFundamentalClass_singularCap_eulerClass_eq_sum_nsmul`:
  a fundamental class of `B` caps the Euler class to the zero cycle `∑ i, m i • (f i)_*[S i]`, for
  fundamental classes `[S i]` of the cores.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 (the Thom class of a tubular neighbourhood and the Poincaré dual of a closed
  submanifold) and §12 (the Euler class of a sphere bundle and the zeros of a section).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open Bundle Function Set Topology CategoryTheory Limits MonoidalCategory AlgebraicTopology

namespace TauCeti

namespace VectorBundleOrientation

variable {B : Type} [TopologicalSpace B] [T2Space B] {E : B → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
  (o : VectorBundleOrientation ℂ E (Fin 2)) {s : ∀ b, E b}
  (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
  {ι : Type*} [Fintype ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
  {f : ∀ i, S i → B} {τ : ∀ i, S i × ℂ → B}

include hs in
/-- **The relative Euler class of a section is the sum of the collapse classes of its zero
components.** Let `s` be a continuous section of the oriented plane bundle `E`, nonzero off the
union of the cores of framed tubes `τ i : S i × ℂ → B` around `f i`, with compact `S i`, Hausdorff
`B` and pairwise disjoint cores. Suppose that each core has an open neighbourhood `W i` meeting the
union of the cores only in it, with a linear trivialization `e i` over `W i` reading the orientation
as the complex one, in which the fibre coordinate of `s` is `u i * g i ^ m i`, for `u i` vanishing
nowhere and `g i` vanishing only on the core and close to the normal coordinate of `τ i`:
`‖g i (τ i (x, v)) - v‖ < ‖v‖` for `v ≠ 0` near the zero section, wherever `τ i (x, v) ∈ W i`. Let
`θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by
the complex orientation. Then the relative Euler class `s^* U ∈ H²(B, B ∖ ⋃ i, f i (S i); ℤ)` is
`∑ i, m i • c i^* θ`, each pull-back along the collapse `c i : (B, B ∖ f i (S i)) → (ℂ⁺, ℂ⁺ ∖ 0)`
restricted to `H²(B, B ∖ ⋃ i, f i (S i); ℤ)`. -/
theorem singularCohomologyMap_thomClass_eq_sum_nsmul_pontryaginThomCollapsePairMap
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hZd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (hZ : ∀ b ∉ ⋃ i, range (f i), s b ≠ 0) {W : ι → Set B} (hW : ∀ i, IsOpen (W i))
    (hZW : ∀ i, range (f i) ⊆ W i) (hWZ : ∀ i, W i ∩ (range (f i))ᶜ ⊆ (⋃ j, range (f j))ᶜ)
    (e : ι → Trivialization ℂ (π ℂ E)) [∀ i, (e i).IsLinear ℝ] (hWe : ∀ i, W i ⊆ (e i).baseSet)
    (ho : ∀ i b (hb : b ∈ W i),
      (e i).mapOrientation (Fin 2) (hWe i hb) (o b) = Complex.orientation)
    (u g : ∀ i, C(W i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' range (f i) : Set (W i)), g i x ≠ 0) (m : ι → ℕ)
    (hsug : ∀ i (x : W i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (hgτ : ∀ i, ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0},
      ∀ hq : τ i q ∈ W i, q.2 ≠ 0 → ‖g i ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖)
    (θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
        (o.thomClass Complex.finrank_real_complex) =
      ∑ i, m i • TopCat.singularCohomologyComplRestrict _ ℤ _
        (Set.subset_iUnion (fun i ↦ range (f i)) i) 2
        (TopPair.singularCohomologyMap (h i).pontryaginThomCollapsePairMap 2 θ) :=
  o.singularCohomologyMap_thomClass_eq_sum_nsmul hs
    (fun i ↦ (isCompact_range (h i).continuous).isClosed) hZd hZ hW hZW hWZ e hWe ho u g hu hg m
    hsug _ fun i ↦
      ((h i).zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap (hW i)
        (hZW i) (g i) (hg i) (hgτ i) θ hθ).symm

include hs in
/-- **The Euler class of a plane bundle is the sum of the collapse classes of the zero components
of a section.** Under the hypotheses of
`TauCeti.VectorBundleOrientation.`
`singularCohomologyMap_thomClass_eq_sum_nsmul_pontryaginThomCollapsePairMap`,
the Euler class of `E` is `∑ i, m i • c i^* θ`, where `c i : B → ℂ⁺` is the Pontryagin–Thom
collapse of the framed tube `τ i` and `θ` is read in absolute cohomology: the Euler class is the
sum of the Thom classes of the components of the zero set of `s`, each weighted by the order of
vanishing of `s` along it. -/
theorem eulerClass_eq_sum_nsmul_pontryaginThomCollapse
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hZd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (hZ : ∀ b ∉ ⋃ i, range (f i), s b ≠ 0) {W : ι → Set B} (hW : ∀ i, IsOpen (W i))
    (hZW : ∀ i, range (f i) ⊆ W i) (hWZ : ∀ i, W i ∩ (range (f i))ᶜ ⊆ (⋃ j, range (f j))ᶜ)
    (e : ι → Trivialization ℂ (π ℂ E)) [∀ i, (e i).IsLinear ℝ] (hWe : ∀ i, W i ⊆ (e i).baseSet)
    (ho : ∀ i b (hb : b ∈ W i),
      (e i).mapOrientation (Fin 2) (hWe i hb) (o b) = Complex.orientation)
    (u g : ∀ i, C(W i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' range (f i) : Set (W i)), g i x ≠ 0) (m : ι → ℕ)
    (hsug : ∀ i (x : W i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (hgτ : ∀ i, ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0},
      ∀ hq : τ i q ∈ W i, q.2 ≠ 0 → ‖g i ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖)
    (θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    o.eulerClass Complex.finrank_real_complex =
      ∑ i, m i • TopCat.singularCohomologyMap
        (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
        ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  rw [o.eulerClass_eq_sum_nsmul hs (fun i ↦ (isCompact_range (h i).continuous).isClosed) hZd hZ
    hW hZW hWZ e hWe ho u g hu hg m hsug _ fun i ↦
      ((h i).zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap (hW i)
        (hZW i) (g i) (hg i) (hgτ i) θ hθ).symm]
  -- The sum of `eulerClass_eq_sum_nsmul` is taken in degree `1 + 1`.
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (m i • ·)
    ((h i).singularCohomologyπ_singularCohomologyMap_pontryaginThomCollapsePairMap θ)

/-! ### The cap product with a fundamental class -/

section Cap

/-- The local orientation of `ℂ` read with chain coefficients the unit `ℤ` of `ModuleCat ℤ`, the
coefficients of the cap formula `TauCeti.IsFramedTube.singularCap_pontryaginThomCollapse`. -/
private noncomputable def unitLocalOrientation :
    (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularHomology
      (C := ModuleCat.{0} ℤ) (𝟙_ _) 2 :=
  HomologicalComplex.homologyMap (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map
    integralCoeffIso.hom).app
      (TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ))) 2
    (Complex.orientation.localOrientation Complex.finrank_real_complex).val

private theorem span_unitLocalOrientation : Submodule.span ℤ {unitLocalOrientation} = ⊤ :=
  (ModuleCat.span_singleton_apply_eq_top_iff _).2 ((isLocalOrientation_iff_span_eq_top _ _ _).1
    (Complex.orientation.localOrientation Complex.finrank_real_complex).prop)

attribute [local instance 1100] ModuleCat.instLinear in
/-- A unit-coefficient class `t` taking the value `1` on the local orientation of `ℂ` becomes, read
with the integral coefficients `ULift ℤ`, a class taking the value `1` on it. -/
private theorem singularKronecker_coefficientChange_eq_one
    (t : (onePointThomPair ℂ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2)
    (ht : (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularKronecker ℤ 2
      (TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 t) unitLocalOrientation = 1) :
    (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2
          (HomologicalComplex.homologyMap (((onePointThomPair ℂ).singularChainComplex
            (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ integralCoeffIso.inv) 2
            ((onePointThomPair ℂ).singularCohomologyChainCoefficientMap ℤ _
              integralCoeffIso.hom 2 t)))
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val = 1 := by
  rw [← ConcreteCategory.comp_apply,
    ← TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap,
    ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (TopPair.singularCohomologyChainCoefficientMap _ _ _ _ _),
    ← TopPair.singularCohomologyChainCoefficientMap_naturality, ConcreteCategory.comp_apply,
    TopPair.singularKronecker_coefficient_naturality,
    TopPair.singularKronecker_singularCohomologyChainCoefficientMap,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  -- The rewrites leave the image of the local orientation under the change of chain coefficients,
  -- which is `unitLocalOrientation` by definition.
  change integralCoeffIso.inv (((TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularKronecker
    ℤ 2 (TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 t)) unitLocalOrientation) = 1
  rw [ht, integralCoeffIso_inv_apply]
  rfl

attribute [local instance 1100] ModuleCat.instLinear in
/-- Reading a class of `(ℂ⁺, ℂ⁺ ∖ 0)` in the integral coefficients `ULift ℤ` commutes with the
weighted sum of its pull-backs along the collapses of framed tubes. -/
private theorem sum_nsmul_singularCohomologyMap_coefficientChange
    (h : ∀ i, IsFramedTube (f i) (τ i)) (m : ι → ℕ)
    (t : (onePointThomPair ℂ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    ∑ i, m i • TopCat.singularCohomologyMap
      (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
        ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2
          (HomologicalComplex.homologyMap (((onePointThomPair ℂ).singularChainComplex
            (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ integralCoeffIso.inv) 2
            ((onePointThomPair ℂ).singularCohomologyChainCoefficientMap ℤ _
              integralCoeffIso.hom 2 t))) =
      HomologicalComplex.homologyMap (((TopCat.toSSet.obj (TopCat.of B)).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ integralCoeffIso.inv) 2
        ((TopCat.of B).singularCohomologyChainCoefficientMap ℤ _ integralCoeffIso.hom 2
          (∑ i, m i • TopCat.singularCohomologyMap
            (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
            ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 t))) := by
  simp only [map_sum, map_nsmul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (m i • ·) ?_
  set c := TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)
  -- Changing the cochain values commutes with the pull-back along the collapse `c`.
  have hv : HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj (onePointThomPair ℂ).fst).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ integralCoeffIso.inv) 2 ≫
        TopCat.singularCohomologyMap c 2 =
      TopCat.singularCohomologyMap c 2 ≫ HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj (TopCat.of B)).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ integralCoeffIso.inv) 2 :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      ((congrArg (HomologicalComplex.homologyMap · 2)
        (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map ℤ
          (SSet.chainComplexMap (TopCat.toSSet.map c) _) _)).trans
        (HomologicalComplex.homologyMap_comp _ _ _))
  -- Move the change of cochain values, then the change of chain coefficients, past the map to
  -- absolute cohomology and the pull-back along `c`.
  have hmor : (onePointThomPair ℂ).singularCohomologyChainCoefficientMap ℤ _
        integralCoeffIso.hom 2 ≫ HomologicalComplex.homologyMap
          (((onePointThomPair ℂ).singularChainComplex
            (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ integralCoeffIso.inv) 2 ≫
        (onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 ≫ TopCat.singularCohomologyMap c 2 =
      (onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 ≫ TopCat.singularCohomologyMap c 2 ≫
        (TopCat.of B).singularCohomologyChainCoefficientMap ℤ _ integralCoeffIso.hom 2 ≫
        HomologicalComplex.homologyMap (((TopCat.toSSet.obj (TopCat.of B)).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ integralCoeffIso.inv) 2 := by
    refine (congrArg (_ ≫ ·) (TopPair.singularCohomologyπ_comp_homologyMap_linearYonedaObjMap_assoc
      _ ℤ _ integralCoeffIso.inv 2 _).symm).trans ?_
    refine (congrArg (fun φ ↦ _ ≫ _ ≫ φ) hv).trans ?_
    refine (TopPair.singularCohomologyπ_comp_singularCohomologyChainCoefficientMap_assoc
      _ ℤ _ integralCoeffIso.hom 2 _).symm.trans ?_
    exact congrArg (_ ≫ ·) (TopCat.singularCohomologyChainCoefficientMap_naturality_assoc c ℤ _
      integralCoeffIso.hom 2 _).symm
  exact ConcreteCategory.congr_hom hmor t

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The cap formula for the Thom classes of framed tubes, with integral coefficients.** There is
a class `θ ∈ H²(ℂ⁺, ℂ⁺ ∖ 0; ℤ)` taking the value `1` on the local orientation of `ℂ` such that, for
framed tubes `τ i` around compact cores `f i` with collapses `c i`, every fundamental class
`[B]` caps `∑ i, m i • c i^* θ` to `∑ i, m i • (f i)_*[S i]` for fundamental classes `[S i]`.

It is stated for every presentation `L` of the `ℤ`-linear structure of `ModuleCat ℤ`: the cap
formula `TauCeti.IsFramedTube.exists_isFundamentalClass_singularCap_pontryaginThomCollapse` is
stated with `ModuleCat.instLinear`, Euler classes with the synthesized structure. -/
private theorem exists_singularKronecker_eq_one_and_singularCap_sum_nsmul
    (L : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)]
    (h : ∀ i, IsFramedTube (f i) (τ i)) (m : ι → ℕ) {d n : ℕ} (hn : 2 + d = n)
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B)} (hz : IsFundamentalClass z) :
    ∃ θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularKronecker ℤ 2
          (TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ)
          (Complex.orientation.localOrientation Complex.finrank_real_complex).val = 1 ∧
      ∃ x : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)),
        (∀ i, IsFundamentalClass (x i)) ∧
          ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
              (∑ i, m i • TopCat.singularCohomologyMap
                (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
                ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ))) z =
            ∑ i, m i • (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
                (x i) := by
  obtain rfl : L = ModuleCat.instLinear := Subsingleton.elim _ _
  obtain rfl : n = 1 + d + 1 := by omega
  obtain ⟨t, ht⟩ := exists_singularKronecker_onePointThomPairIncl_eq_one (V := ℂ) (k := ℤ)
    Complex.finrank_real_complex span_unitLocalOrientation
  -- The class `θ` is `t` read with the integral coefficients `ULift ℤ` of Euler classes.
  let θ := HomologicalComplex.homologyMap (((onePointThomPair ℂ).singularChainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ integralCoeffIso.inv) 2
    ((onePointThomPair ℂ).singularCohomologyChainCoefficientMap ℤ _ integralCoeffIso.hom 2 t)
  refine ⟨θ, singularKronecker_coefficientChange_eq_one t ht, ?_⟩
  -- The cap formula with unit coefficients, for `[B]` read with coefficients `ℤ ⊗ ULift ℤ`.
  choose x hx using fun i ↦ (h i).exists_isFundamentalClass_singularCap_pontryaginThomCollapse
    (ModuleCat.of ℤ (ULift.{0} ℤ)) Complex.finrank_real_complex span_unitLocalOrientation t
    ((isFundamentalClass_singularHomologyFunctor_map_app_iff
      (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).symm z).2 hz)
  refine ⟨x, fun i ↦ (hx i).1, ?_⟩
  -- Changing the coefficients of a class, then capping `[B]`, is capping its image in
  -- `ℤ ⊗ ULift ℤ` with the class.
  have hc := TopCat.singularCap_coefficient_naturality (TopCat.of B) ℤ
    (𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ))) (ρ_ _).inv
    (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (ρ_ _).hom integralCoeffIso.hom integralCoeffIso.inv
    (λ_ _).inv integralCoeffIso.inv (𝟙 _) (by
      rw [Category.comp_id, tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality,
        Category.assoc, ← unitors_inv_equal, ← leftUnitor_inv_naturality, Iso.hom_inv_id_assoc])
    (by rw [Category.comp_id, rightUnitor_naturality, leftUnitor_naturality, unitors_equal])
    2 d (1 + d + 1) hn (∑ i, m i • TopCat.singularCohomologyMap
      (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
      ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 t))
  rw [sum_nsmul_singularCohomologyMap_coefficientChange h m t, hc,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id, ConcreteCategory.comp_apply]
  -- Capping the fixed class is additive in the cohomology class.
  have hadd := fun α ↦ (TopCat.singularCapAddHom_apply ℤ
    (𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)))
    (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (TopCat.of B) hn
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 + d + 1)).map
      (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) α).symm
  rw [hadd, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_nsmul, TopCat.singularCapAddHom_apply]
  refine congrArg (m i • ·) ((hx i).2.trans ?_)
  have ht' : (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularKronecker ℤ (1 + 1)
      (TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) (1 + 1) t) unitLocalOrientation = 1 :=
    ht
  rw [ht', one_smul]

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
include hs in
/-- **The Euler class is Poincaré dual to the zero cycle of a section.** Under the hypotheses of
`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`, capping a
fundamental class `[B] ∈ H_n(B; ℤ)` with the Euler class of `E` gives the image of the zero cycle
of the section, each core weighted by its order of vanishing: there are fundamental classes
`[S i] ∈ H_d(S i; ℤ)` of the cores, `2 + d = n`, with

`[B] ⌢ e(E) = ∑ i, m i • (f i)_*[S i]`.

All homology and cohomology is taken with the integral coefficients `ULift ℤ` of Euler classes and
fundamental classes, and the cap product is the one along the right unitors of `ULift ℤ`, as in
`TopPair.singularCapWith`. For a complex line bundle `E`, whose first Chern class is the Euler class
of its complex orientation (`TauCeti.lineFirstChernClass`), this is
`PD(c₁(E)) = ∑ i, m i • [C i]` for fundamental classes `[C i]` of the components `C i` of the zero
set of a section; the statement does not say which orientations of the components they are. -/
theorem exists_isFundamentalClass_singularCap_eulerClass_eq_sum_nsmul
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hZd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (hZ : ∀ b ∉ ⋃ i, range (f i), s b ≠ 0) {W : ι → Set B} (hW : ∀ i, IsOpen (W i))
    (hZW : ∀ i, range (f i) ⊆ W i) (hWZ : ∀ i, W i ∩ (range (f i))ᶜ ⊆ (⋃ j, range (f j))ᶜ)
    (e : ι → Trivialization ℂ (π ℂ E)) [∀ i, (e i).IsLinear ℝ] (hWe : ∀ i, W i ⊆ (e i).baseSet)
    (ho : ∀ i b (hb : b ∈ W i),
      (e i).mapOrientation (Fin 2) (hWe i hb) (o b) = Complex.orientation)
    (u g : ∀ i, C(W i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' range (f i) : Set (W i)), g i x ≠ 0) (m : ι → ℕ)
    (hsug : ∀ i (x : W i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (hgτ : ∀ i, ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0},
      ∀ hq : τ i q ∈ W i, q.2 ≠ 0 → ‖g i ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖)
    {d n : ℕ} (hn : 2 + d = n)
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B)} (hz : IsFundamentalClass z) :
    ∃ x : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)),
      (∀ i, IsFundamentalClass (x i)) ∧
        ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (o.eulerClass Complex.finrank_real_complex)) z =
          ∑ i, m i • (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
              (x i) := by
  obtain ⟨θ, hθ, x, hx, hcap⟩ :=
    exists_singularKronecker_eq_one_and_singularCap_sum_nsmul Linear.preadditiveIntLinear h m hn hz
  refine ⟨x, hx, ?_⟩
  rw [o.eulerClass_eq_sum_nsmul_pontryaginThomCollapse hs h hZd hZ hW hZW hWZ e hWe ho u g hu
    hg m hsug hgτ θ ((Orientation.eq_localCohomologyClass_iff _ _ _).2 hθ), hcap]

end Cap

end VectorBundleOrientation

end TauCeti
