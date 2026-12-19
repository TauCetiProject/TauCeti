/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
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
in the integral coefficients `ULift ℤ` of Euler classes and fundamental classes. The underlying
statement about the Thom classes of the tubes holds for any integer weights `w i`:
`[B] ⌢ ∑ i, w i • c i^* θ = ∑ i, w i • (f i)_*[S i]`
(`TauCeti.exists_isFundamentalClass_singularCap_sum_zsmul_pontryaginThomCollapse`).

**The orientations of the zero cycle.** The fundamental classes `[S i]` are those that `[B]`
induces by the convention "core followed by fibre", the fibre `ℂ` of each tube carrying its complex
orientation: at every point `x` of `S i`, the local class of `[B]` at `f i x` is the image under
the tube of the local class of `[S i]` at `x` times the complex local orientation of `ℂ`
(`TauCeti.complexUnitLocalOrientation`, through `TauCeti.IsFramedTube.localCross`). When the cores
are compact manifolds, this condition determines the classes of the cores
(`TauCeti.IsFramedTube.eq_of_singularHomologyToLocalHomology_eq`), and, for any classes `y i` of
the cores related to any class `z` of `B` by it,

`z ⌢ e(E) = ∑ i, m i • (f i)_* y i`

(`TauCeti.VectorBundleOrientation.`
`singularCap_eulerClass_eq_sum_nsmul_of_singularHomologyToLocalHomology_eq`). The general cap
formula of a framed tube in this convention (`TauCeti.IsFramedTube.`
`singularCap_pontryaginThomCollapse_of_singularHomologyToLocalHomology_eq`) carries the sign
`(-1) ^ (r q)` of exchanging a fibre of dimension `r` and a core of dimension `q`; for a plane
bundle `r = 2`, so no sign appears, and the convention "fibre followed by core" gives the same
orientations. So for a fundamental class `[B]` of an oriented manifold, the zero cycle carries the
orientations of the cores for which the orientation of each core followed by that of the fibre is
the orientation of `B`. Identifying these with given orientations of the cores, such as the
complex orientations of pseudoholomorphic curves, is a local statement at the points of the cores,
which `TauCeti.VectorBundleOrientation.`
`singularCap_eulerClass_eq_sum_nsmul_of_singularHomologyToLocalHomology_eq` takes as its hypothesis.

The cap formulas of framed tubes are stated with the unit coefficients `ℤ` of `ModuleCat ℤ` rather
than `ULift ℤ`; the two are compared through `TauCeti.integralCoeffIso` and the
change-of-coefficients lemmas of `TopPair` (`TopPair.singularCohomologyChainCoefficientMap` and its
naturality) and of the cap product (`TopCat.singularCap_coefficient_naturality`).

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

## Main definitions

* `TauCeti.complexUnitLocalOrientation`: the local orientation of `ℂ` selected by its complex
  orientation, with the unit coefficients `ℤ` of the fibres of framed tubes.

## Main results

* `TauCeti.VectorBundleOrientation.`
  `singularCohomologyMap_thomClass_eq_sum_nsmul_pontryaginThomCollapsePairMap`: the relative Euler
  class of a section is the sum, with the orders of vanishing, of the relative collapse classes of
  framed tubes around the components of its zero set.
* `TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`: the Euler class
  of a plane bundle is the sum, with the orders of vanishing of a section, of the classes pulled
  back by the collapses of framed tubes around the components of its zero set.
* `TauCeti.exists_isFundamentalClass_singularCap_sum_zsmul_pontryaginThomCollapse`: a fundamental
  class of `B` caps a sum of the Thom classes of framed tubes, with integer weights, to the cycle of
  their cores with the same weights.
* `TauCeti.VectorBundleOrientation.exists_isFundamentalClass_singularCap_eulerClass_eq_sum_nsmul`:
  a fundamental class of `B` caps the Euler class to the zero cycle `∑ i, m i • (f i)_*[S i]`, for
  the fundamental classes `[S i]` of the cores that it induces by the convention "core followed by
  fibre".
* `TauCeti.VectorBundleOrientation.`
  `singularCap_eulerClass_eq_sum_nsmul_of_singularHomologyToLocalHomology_eq`: every class `z` of
  `B` caps the Euler class to `∑ i, m i • (f i)_* y i`, for classes `y i` of compact manifold cores
  related to `z` by the convention "core followed by fibre".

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

/-! ### The complex local orientation with unit coefficients -/

/-- The local orientation of `ℂ` selected by its complex orientation, read with chain coefficients
the unit `ℤ` of `ModuleCat ℤ`. These are the coefficients of the fibre in the Pontryagin–Thom cap
formula `TauCeti.IsFramedTube.singularCap_pontryaginThomCollapse` and in the local cross product
`TauCeti.IsFramedTube.localCross` of a framed tube with fibre `ℂ`, through which the zero cycle of a
section of an oriented plane bundle is oriented. -/
noncomputable def complexUnitLocalOrientation :
    (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularHomology
      (C := ModuleCat.{0} ℤ) (𝟙_ _) 2 :=
  (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularHomologyCoefficientMap
    integralCoeffIso.hom 2 (Complex.orientation.localOrientation Complex.finrank_real_complex).val

theorem complexUnitLocalOrientation_def :
    complexUnitLocalOrientation =
      (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularHomologyCoefficientMap
        integralCoeffIso.hom 2
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val :=
  (rfl)

/-- The complex local orientation with unit coefficients generates `H₂(ℂ, ℂ ∖ 0; ℤ)`. -/
theorem span_complexUnitLocalOrientation :
    Submodule.span ℤ {complexUnitLocalOrientation} = ⊤ :=
  have : IsIso ((TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularHomologyCoefficientMap
      integralCoeffIso.hom 2) := by
    rw [TopPair.singularHomologyCoefficientMap_def]; infer_instance
  complexUnitLocalOrientation_def ▸
    (ModuleCat.span_singleton_apply_eq_top_iff _).2 ((isLocalOrientation_iff_span_eq_top _ _ _).1
      (Complex.orientation.localOrientation Complex.finrank_real_complex).prop)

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

attribute [local instance 1100] ModuleCat.instLinear in
/-- A unit-coefficient class `t` taking the value `1` on the local orientation of `ℂ` becomes, read
with the integral coefficients `ULift ℤ`, a class taking the value `1` on it. -/
private theorem singularKronecker_coefficientChange_eq_one
    (t : (onePointThomPair ℂ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2)
    (ht : (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularKronecker ℤ 2
      (TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 t)
        complexUnitLocalOrientation = 1) :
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
  -- which is `TauCeti.complexUnitLocalOrientation`.
  rw [← complexUnitLocalOrientation_def, ht, integralCoeffIso_inv_apply]
  exact ULift.ext (ULift.one_down : (1 : ULift.{0} ℤ).down = 1).symm

attribute [local instance 1100] ModuleCat.instLinear in
/-- Reading a class of `(ℂ⁺, ℂ⁺ ∖ 0)` in the integral coefficients `ULift ℤ` commutes with the
weighted sum of its pull-backs along the collapses of framed tubes. -/
private theorem sum_zsmul_singularCohomologyMap_coefficientChange
    (h : ∀ i, IsFramedTube (f i) (τ i)) (m : ι → ℤ)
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
  simp only [map_sum, map_zsmul]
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
/-- **Summing the cap formulas of the tubes, with integral coefficients.** Let `t` be a class of
`(ℂ⁺, ℂ⁺ ∖ 0)` with the unit coefficients `ℤ`, and `θ` the same class read with the integral
coefficients `ULift ℤ`. If capping a class `z ∈ H_n(B; ℤ)` with the pull-back `c i^* t` along the
collapse of each tube gives `(f i)_* x i`, then capping `z` with `∑ i, m i • c i^* θ` gives
`∑ i, m i • (f i)_* x i`. -/
private theorem singularCap_sum_zsmul_eq_of_singularCap_eq
    (h : ∀ i, IsFramedTube (f i) (τ i)) (m : ι → ℤ) {d : ℕ}
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 + d + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B))
    (t : (onePointThomPair ℂ).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2)
    (x : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)))
    (hx : ∀ i, (TopCat.of B).singularCap ℤ
        (𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)))
        (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (1 + 1) d (1 + d + 1) (by omega)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) (1 + 1)
          ((onePointThomPair ℂ).singularCohomologyπ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ _) (1 + 1) t))
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 + d + 1)).map
          (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩) (x i)) :
    ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d (1 + d + 1) (by omega)
        (∑ i, m i • TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2
            (HomologicalComplex.homologyMap (((onePointThomPair ℂ).singularChainComplex
              (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ integralCoeffIso.inv) 2
              ((onePointThomPair ℂ).singularCohomologyChainCoefficientMap ℤ _
                integralCoeffIso.hom 2 t))))) z =
      ∑ i, m i • ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩) (x i) := by
  -- Changing the coefficients of a class, then capping `z`, is capping its image in
  -- `ℤ ⊗ ULift ℤ` with the class.
  have hc := TopCat.singularCap_coefficient_naturality (TopCat.of B) ℤ
    (𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ))) (ρ_ _).inv
    (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (ρ_ _).hom integralCoeffIso.hom integralCoeffIso.inv
    (λ_ _).inv integralCoeffIso.inv (𝟙 _) (by
      rw [Category.comp_id, tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality,
        Category.assoc, ← unitors_inv_equal, ← leftUnitor_inv_naturality, Iso.hom_inv_id_assoc])
    (by rw [Category.comp_id, rightUnitor_naturality, leftUnitor_naturality, unitors_equal])
    2 d (1 + d + 1) (by omega) (∑ i, m i • TopCat.singularCohomologyMap
      (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
      ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 t))
  rw [sum_zsmul_singularCohomologyMap_coefficientChange h m t, hc,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id, ConcreteCategory.comp_apply]
  -- Capping the fixed class is additive in the cohomology class.
  have hadd := fun α ↦ (TopCat.singularCapAddHom_apply ℤ
    (𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)))
    (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (TopCat.of B) (by omega : 2 + d = 1 + d + 1)
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 + d + 1)).map
      (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) α).symm
  rw [hadd, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, TopCat.singularCapAddHom_apply]
  exact congrArg (m i • ·) (hx i)

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The cap formula for the Thom classes of framed tubes, with integral coefficients.** There is
a class `θ ∈ H²(ℂ⁺, ℂ⁺ ∖ 0; ℤ)` taking the value `1` on the local orientation of `ℂ` such that, for
framed tubes `τ i` around compact cores `f i` with collapses `c i`, every fundamental class
`[B]` caps `∑ i, m i • c i^* θ` to `∑ i, m i • (f i)_*[S i]` for fundamental classes `[S i]`,
oriented by the convention "core followed by fibre": at every point `x` of `S i`, the local class
of `[B]` at `f i x` is the image under the tube of the local class of `[S i]` times the complex
local orientation of the fibre.

It is stated for every presentation `L` of the `ℤ`-linear structure of `ModuleCat ℤ`: the cap
formula
`TauCeti.IsFramedTube.exists_isFundamentalClass_singularHomologyToLocalHomology_eq_and_singularCap`
is stated with `ModuleCat.instLinear`, Euler classes with the synthesized structure. -/
private theorem exists_singularKronecker_eq_one_and_singularCap_sum_zsmul
    (L : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)]
    (h : ∀ i, IsFramedTube (f i) (τ i)) (m : ι → ℤ) {d n : ℕ} (hn : 2 + d = n)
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
        (∀ i (s : S i), singularHomologyToLocalHomology
            (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i s) n
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
              (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) =
          ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) s d 2 n (by omega)).hom
            (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s d (x i) ⊗ₜ
              complexUnitLocalOrientation)) ∧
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
    Complex.finrank_real_complex span_complexUnitLocalOrientation
  -- The cap formula with unit coefficients, for `[B]` read with coefficients `ℤ ⊗ ULift ℤ`, with
  -- the classes of the cores of the convention "core followed by fibre".
  choose x hx using fun i ↦
    (h i).exists_isFundamentalClass_singularHomologyToLocalHomology_eq_and_singularCap
      (ModuleCat.of ℤ (ULift.{0} ℤ)) Complex.finrank_real_complex
      span_complexUnitLocalOrientation t
      ((isFundamentalClass_singularHomologyFunctor_map_app_iff
        (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).symm z).2 hz)
  simp only [Iso.symm_hom] at hx
  -- The cap formula is stated in degree `p + 1`, here `1 + 1`, which is the numeral `2` by
  -- definition, so `ht` restates at degree `1 + 1` by `rfl`.
  have ht' : (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularKronecker ℤ (1 + 1)
      (TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) (1 + 1) t)
        complexUnitLocalOrientation = 1 :=
    ht
  refine ⟨_, singularKronecker_coefficientChange_eq_one t ht, x, fun i ↦ (hx i).1,
    fun i ↦ (hx i).2.1, singularCap_sum_zsmul_eq_of_singularCap_eq h m z t x fun i ↦ ?_⟩
  -- The sign `(-1) ^ (2 d)` of the convention "core followed by fibre" is `1`.
  rw [(hx i).2.2, ht', mul_one, Even.neg_one_pow (n := (1 + 1) * d) ⟨d, by ring⟩, one_smul]

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- **A fundamental class caps a weighted sum of Thom classes of framed tubes to the weighted sum
of the cores.** Let `τ i` be framed tubes around compact cores `f i` with Pontryagin–Thom collapses
`c i`, let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)`
selected by the complex orientation, and let `w i` be integers. There are fundamental classes
`[S i] ∈ H_d(S i; ℤ)`, `2 + d = n`, such that capping a fundamental class `[B] ∈ H_n(B; ℤ)` with
`∑ i, w i • c i^* θ` gives

`[B] ⌢ ∑ i, w i • c i^* θ = ∑ i, w i • (f i)_*[S i]`.

The fundamental classes of the cores are those that `[B]` induces by the convention "core followed
by fibre", the fibre `ℂ` of each tube carrying its complex orientation: at every point `x` of
`S i`, the local class of `[B]` at `f i x` is the image under the tube of the local class of
`[S i]` at `x` times the complex local orientation `TauCeti.complexUnitLocalOrientation`. The
coefficients and the cap product are those of
`TauCeti.VectorBundleOrientation.exists_isFundamentalClass_singularCap_eulerClass_eq_sum_nsmul`. -/
theorem _root_.TauCeti.exists_isFundamentalClass_singularCap_sum_zsmul_pontryaginThomCollapse
    (h : ∀ i, IsFramedTube (f i) (τ i)) (w : ι → ℤ)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
    {d n : ℕ} (hn : 2 + d = n)
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B)} (hz : IsFundamentalClass z) :
    ∃ x : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)),
      (∀ i, IsFundamentalClass (x i)) ∧
      (∀ i (s : S i), singularHomologyToLocalHomology
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i s) n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) =
        ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) s d 2 n (by omega)).hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s d (x i) ⊗ₜ
            complexUnitLocalOrientation)) ∧
        ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (∑ i, w i • TopCat.singularCohomologyMap
              (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
              ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ))) z =
          ∑ i, w i • (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
              (x i) := by
  obtain ⟨θ', hθ', hcap⟩ :=
    exists_singularKronecker_eq_one_and_singularCap_sum_zsmul Linear.preadditiveIntLinear h w hn hz
  -- The class `θ` is determined by its restriction to `(ℂ, ℂ ∖ {0})`, by excision onto the finite
  -- part of `ℂ⁺`.
  have := isIso_singularCohomologyMap_onePointThomPairIncl
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ 2
  obtain rfl : θ' = θ := (ConcreteCategory.bijective_of_isIso
    (TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (onePointThomPairIncl ℂ) 2)).1
    (((Orientation.eq_localCohomologyClass_iff _ _ _).2 hθ').trans hθ.symm)
  exact hcap

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The cap formula for the Thom classes of framed tubes, for oriented cores.** There is a class
`θ ∈ H²(ℂ⁺, ℂ⁺ ∖ 0; ℤ)` taking the value `1` on the local orientation of `ℂ` with the following
property. Let `τ i` be framed tubes around compact `d`-manifolds `f i` with collapses `c i`, and let
`y i ∈ H_d(S i; ℤ)` be related to `z ∈ H_n(B; ℤ)` by the convention "core followed by fibre": at
every point `x` of `S i`, the local class of `z` at `f i x` is the image under the tube of the local
class of `y i` times the complex local orientation of the fibre. Then `z` caps
`∑ i, m i • c i^* θ` to `∑ i, m i • (f i)_* y i`.

It is stated for every presentation `L` of the `ℤ`-linear structure of `ModuleCat ℤ`, as
`exists_singularKronecker_eq_one_and_singularCap_sum_zsmul` is. -/
private theorem
    exists_singularKronecker_eq_one_and_singularCap_sum_zsmul_of_singularHomologyToLocalHomology_eq
    (L : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)]
    (h : ∀ i, IsFramedTube (f i) (τ i)) (m : ι → ℤ) {F : ι → Type}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    [∀ i, ChartedSpace (F i) (S i)] {d n : ℕ} (hF : ∀ i, Module.finrank ℝ (F i) = d)
    (hn : 2 + d = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B))
    (y : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)))
    (hy : ∀ i (s : S i), singularHomologyToLocalHomology
        (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i s) n
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) =
      ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) s d 2 n (by omega)).hom
        (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s d (y i) ⊗ₜ
          complexUnitLocalOrientation)) :
    ∃ θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularKronecker ℤ 2
          (TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ)
          (Complex.orientation.localOrientation Complex.finrank_real_complex).val = 1 ∧
        ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (∑ i, m i • TopCat.singularCohomologyMap
              (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
              ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ))) z =
          ∑ i, m i • (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
              (y i) := by
  obtain rfl : L = ModuleCat.instLinear := Subsingleton.elim _ _
  obtain rfl : n = 1 + d + 1 := by omega
  obtain ⟨t, ht⟩ := exists_singularKronecker_onePointThomPairIncl_eq_one (V := ℂ) (k := ℤ)
    Complex.finrank_real_complex span_complexUnitLocalOrientation
  -- As in `exists_singularKronecker_eq_one_and_singularCap_sum_zsmul`, `ht` restates at degree
  -- `1 + 1` by `rfl`.
  have ht' : (TopPair.ofSubset (X := TopCat.of ℂ) {(0 : ℂ)}ᶜ).singularKronecker ℤ (1 + 1)
      (TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) (1 + 1) t)
        complexUnitLocalOrientation = 1 :=
    ht
  refine ⟨_, singularKronecker_coefficientChange_eq_one t ht,
    singularCap_sum_zsmul_eq_of_singularCap_eq h m z t y fun i ↦ ?_⟩
  -- The cap formula in the convention "core followed by fibre", whose sign `(-1) ^ (2 d)` is `1`.
  rw [(h i).singularCap_pontryaginThomCollapse_of_singularHomologyToLocalHomology_eq
      (ModuleCat.of ℤ (ULift.{0} ℤ)) Complex.finrank_real_complex (hF i)
      span_complexUnitLocalOrientation t (hy i),
    ht', mul_one, Even.neg_one_pow (n := (1 + 1) * d) ⟨d, by ring⟩, one_smul]

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
include hs in
/-- **The Euler class is Poincaré dual to the zero cycle of a section.** Under the hypotheses of
`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`, capping a
fundamental class `[B] ∈ H_n(B; ℤ)` with the Euler class of `E` gives the image of the zero cycle
of the section, each core weighted by its order of vanishing: there are fundamental classes
`[S i] ∈ H_d(S i; ℤ)` of the cores, `2 + d = n`, with

`[B] ⌢ e(E) = ∑ i, m i • (f i)_*[S i]`.

The fundamental classes of the cores are those that `[B]` induces by the convention "core followed
by fibre", the fibre `ℂ` of each tube carrying its complex orientation: at every point `x` of `S i`,
the local class of `[B]` at `f i x` is the image under the tube of the local class of `[S i]` at `x`
times the complex local orientation `TauCeti.complexUnitLocalOrientation`. Since the fibre has even
dimension, this is also the convention "fibre followed by core". When the cores are compact
`d`-manifolds, the formula holds in this convention for every class of `B`, not only for
fundamental classes (`TauCeti.VectorBundleOrientation.`
`singularCap_eulerClass_eq_sum_nsmul_of_singularHomologyToLocalHomology_eq`).

All homology and cohomology is taken with the integral coefficients `ULift ℤ` of Euler classes and
fundamental classes, and the cap product is the one along the right unitors of `ULift ℤ`, as in
`TopPair.singularCapWith`; the local classes of `[B]` are read with the coefficients
`ℤ ⊗ ULift ℤ` of the local cross product (`TauCeti.IsFramedTube.localCross`). For a complex line
bundle `E`, whose first Chern class is the Euler class of its complex orientation
(`TauCeti.lineFirstChernClass`), this is `PD(c₁(E)) = ∑ i, m i • [C i]` for the fundamental classes
`[C i]` of the components `C i` of the zero set of a section oriented by this convention. -/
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
      (∀ i (s : S i), singularHomologyToLocalHomology
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i s) n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) =
        ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) s d 2 n (by omega)).hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s d (x i) ⊗ₜ
            complexUnitLocalOrientation)) ∧
        ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (o.eulerClass Complex.finrank_real_complex)) z =
          ∑ i, m i • (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
              (x i) := by
  obtain ⟨θ, hθ, x, hx, hloc, hcap⟩ := exists_singularKronecker_eq_one_and_singularCap_sum_zsmul
    Linear.preadditiveIntLinear h (fun i ↦ (m i : ℤ)) hn hz
  simp only [natCast_zsmul] at hcap
  refine ⟨x, hx, hloc, ?_⟩
  rw [o.eulerClass_eq_sum_nsmul_pontryaginThomCollapse hs h hZd hZ hW hZW hWZ e hWe ho u g hu
    hg m hsug hgτ θ ((Orientation.eq_localCohomologyClass_iff _ _ _).2 hθ), hcap]

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
include hs in
/-- **The Euler class caps a class to the zero cycle with prescribed orientations.** Under the
hypotheses of `TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`,
let the cores `S i` be compact `d`-manifolds, let `z ∈ H_n(B; ℤ)`, `2 + d = n`, and let
`y i ∈ H_d(S i; ℤ)` be related to `z` by the convention "core followed by fibre", the fibre `ℂ` of
each tube carrying its complex orientation: at every point `x` of `S i`, the local class of `z` at
`f i x` is the image under the tube of the local class of `y i` at `x` times the complex local
orientation `TauCeti.complexUnitLocalOrientation`. Then

`z ⌢ e(E) = ∑ i, m i • (f i)_* y i`.

No sign appears: the sign `(-1) ^ (2 d)` relating the two orders of core and fibre is `1`. For a
fundamental class `z = [B]` and fundamental classes `y i = [S i]` of oriented cores, the hypothesis
says that the orientation of `B` along each core is that of the core followed by that of the
fibre, and the conclusion is `[B] ⌢ e(E) = ∑ i, m i • (f i)_*[S i]` for these orientations. The
classes, coefficients and cap product are those of
`TauCeti.VectorBundleOrientation.exists_isFundamentalClass_singularCap_eulerClass_eq_sum_nsmul`. -/
theorem singularCap_eulerClass_eq_sum_nsmul_of_singularHomologyToLocalHomology_eq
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
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, ChartedSpace (F i) (S i)] {d n : ℕ}
    (hF : ∀ i, Module.finrank ℝ (F i) = d) (hn : 2 + d = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B))
    (y : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)))
    (hy : ∀ i (x : S i), singularHomologyToLocalHomology
        (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i x) n
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
          (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) =
      ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) x d 2 n (by omega)).hom
        (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x d (y i) ⊗ₜ
          complexUnitLocalOrientation)) :
    ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
        (o.eulerClass Complex.finrank_real_complex)) z =
      ∑ i, m i • (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩)) (y i) := by
  obtain ⟨θ, hθ, hcap⟩ :=
    exists_singularKronecker_eq_one_and_singularCap_sum_zsmul_of_singularHomologyToLocalHomology_eq
      Linear.preadditiveIntLinear h (fun i ↦ (m i : ℤ)) hF hn z y hy
  simp only [natCast_zsmul] at hcap
  rw [o.eulerClass_eq_sum_nsmul_pontryaginThomCollapse hs h hZd hZ hW hZW hWZ e hWe ho u g hu
    hg m hsug hgτ θ ((Orientation.eq_localCohomologyClass_iff _ _ _).2 hθ), hcap]

end Cap

end VectorBundleOrientation

end TauCeti
