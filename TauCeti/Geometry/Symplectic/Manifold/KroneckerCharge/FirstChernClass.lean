/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FramedTube
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.Tube
public import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing

/-!
# The first Chern class of a line from the winding numbers of a section around the cores of tubes

This file treats two kinds of tubes: framed tubes first, and then tubes on oriented plane bundles,
whose normal bundles need not be trivial (see **Tubes on oriented plane bundles** below).

In the framed setting, let `E → Y` be a complex line bundle over a Hausdorff space, and let `s` be a
continuous section of `E` vanishing nowhere off the union `Z = ⋃ i, f i (S i)` of the cores of
finitely many framed tubes `τ i : S i × ℂ → Y` (`TauCeti.IsFramedTube`), around compact
path-connected cores, the image of each tube missing the cores of the others. The **winding number**
of `s` around the core `f i (S i)` is the zero charge of `s` on a normal disc `z ↦ τ i (x, z)` of
the tube (`ContinuousMap.sectionZeroCharge`, `TauCeti.IsFramedTube.normalDisc`): the local degree of
`s` at the centre of the disc, its only zero there, read in a frame of `E` along the disc. It does
not depend on the point `x` of the core (`TauCeti.sectionZeroCharge_normalDisc_eq`). This file shows
that these winding numbers determine `c₁(E)`:

`c₁(E) = ∑ i, wᵢ • c_(τ i)^* θ`,   `wᵢ` the winding number of `s` around `f i (S i)`

(`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`), where
`c_(τ i)^* θ` is the Thom class of the tube, the pull-back along its Pontryagin–Thom collapse
`c_(τ i) : Y → ℂ⁺` of a class `θ` of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. The same holds relatively: the relative
Euler class `s^* U ∈ H²(Y, Y ∖ Z; ℤ)` of the section is the sum of the relative Thom classes
weighted by the winding numbers
(`TauCeti.singularCohomologyMap_thomClass_eq_sum_sectionZeroCharge_smul`). Capping a fundamental
class `[Y]` turns the formula into the Poincaré duality statement

`[Y] ⌢ c₁(E) = ∑ i, wᵢ • (f i)_*[S i]`

(`TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_smul`),
for the fundamental classes `[S i]` of the cores that `[Y]` induces by the convention "core
followed by fibre".

No assumption is made on the form of `s` near its zeros: `s` need only be continuous. The relative
Euler class of `s` has the winding numbers as its charges on the normal discs
(`ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero`), and a relative class on the cores
of framed tubes is the sum of their Thom classes weighted by its charges
(`TauCeti.eq_sum_relativeCharge_normalDisc_smul`). The formula
`TauCeti.lineFirstChernClass_eq_sum_nsmul_pontryaginThomCollapse` assumes instead that `s` reads
`u gᵐ` near each core in a trivialization, with `u` vanishing nowhere and `g` close to the normal
coordinate of the tube, and has the exponents `mᵢ` in place of the winding numbers.

When every winding number is a natural number `mᵢ` and the tubes are pairwise disjoint, `E` has the
first Chern class of the divisor line `𝒪(Σ mᵢ Cᵢ)` of the cores (`TauCeti.tubeDivisorCore`),
torsion included
(`TauCeti.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_sectionZeroCharge_eq`).
These are the integral comparisons `PD(c₁(E)) = Σ mᵢ [Cᵢ]` and `c₁(E) = c₁(𝒪(Σ mᵢ Cᵢ))` that
Taubes's analysis of Seiberg–Witten limits asks of the line `E` and the limit curve, for a section
whose zeros lie on the framed cores.

**Sections vanishing near the cores.** The same formulas hold when the tubes have pairwise disjoint
images and `s` vanishes nowhere off the closed tubes `τ i (S i × closedBall 0 r)` of a radius
`r < 1`, rather than off the cores
(`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse_of_closedBall`,
`TauCeti.`
`exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_of_closedBall`,
`TauCeti.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_closedBall`); the divisor
line formula for a section vanishing nowhere off the cores is the case `r = 0` of the last one. The
relative Euler class of `s` then lies in `H²(Y, Y ∖ N; ℤ)` for the union `N` of the closed tubes,
and it still has the winding numbers of `s` as its charges on the normal discs. Since every compact
subset of the open unit disc of `ℂ` lies in a closed disc of radius less than `1`, this covers
every section vanishing nowhere off the subtubes `τ i (S i × K)` of a compact `K ⊆ B(0, 1)`. These
are the sections met in practice: the framing sections of Seiberg–Witten solutions at large
parameter vanish near the limit curve, not on it.

**Tubes on oriented plane bundles.** The cores need not have trivial normal bundles. Let `Φ i` be
finitely many tubes (`TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.Tube`) with closed
path-connected cores on oriented plane bundles `N i`, the image of each tube missing the cores of
the others, and let `s` vanish nowhere off the cores. The relative Euler class of `s` has the zero
charges of `s` as its charges, so

`c₁(E) = ∑ i, wᵢ • i_!(U_(N i))`,   `wᵢ` the winding number of `s` around the core of `Φ i`

(`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_tubeExtension`), where `i_!(U_(N i))`
is the tubular extension of the Thom class of `N i` (`TauCeti.tubeExtension`), every torsion class
included.

When `Y` is a closed oriented `m`-manifold, this is the comparison of `c₁(E)` with the cycle
`∑ i, wᵢ [Cᵢ]` of the cores in integral Poincaré duality. Read `c₁(E)` in unit coefficients
(`TopCat.uliftIntegralCohomologyEquiv`). The tubular extension of the Thom class of `N i` is then
the tubular extension of its integral Thom class
(`TauCeti.VectorBundleOrientation.uliftIntegralCohomologyEquiv_tubeExtension_thomClass`), whose
Poincaré dual is `(f i)_* i^![Y]_ℤ` (`TauCeti.poincareDualEquiv_tubeExtension`), for the shriek
map `i^!` of the tube `Φ i`. So

`PD(c₁(E)) = [Y]_ℤ ⌢ c₁(E) = ∑ i, wᵢ • (f i)_* i^![Y]_ℤ`

(`TauCeti.poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass`), with no hypothesis
on the cores beyond those above. When the cores are closed connected oriented `p`-manifolds,
`2 + p = m`, the class `i^![Y]_ℤ` is `[S i]_ℤ` or `-[S i]_ℤ`
(`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`), for a sign depending on the
orientations, so `PD(c₁(E)) = ∑ i, εᵢ wᵢ • (f i)_*[S i]_ℤ` for signs `εᵢ = ±1`
(`TauCeti.exists_poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass_eq_sum`). This
is the integral comparison `PD(c₁(E)) = Σ wᵢ [Cᵢ]` up to signs `εᵢ = ±1`, fixed by the orientations
of `Y`, `N i` and `S i` but not determined here, for cores whose normal bundles need not be
trivial, such as exceptional spheres. For embedded pseudoholomorphic curves in a four-manifold with
the complex orientations the signs are `+1`, see
`TauCeti.EmbeddedPseudoholomorphicCurve.secondPoincareDualEquiv_thomClass`.

The formula for `c₁(E)` above also holds when `s` vanishes nowhere off closed disc bundles about
the cores rather than off the cores: for fibre gauges `ρ i` on the `N i` (`TauCeti.IsFiberGauge`),
such as the fibre norms of continuous Riemannian metrics, whose closed disc bundles
`Φ i {ρ i ≤ 1}` are closed, the image of each tube missing the closed disc bundles of the others,
with the winding numbers read on normal discs in frames carrying `{ρ i ≤ 1}` into the open unit disc
(`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_tubeExtension_of_gaugeDiscBundle`).

## Main results

* `TauCeti.exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq`: the zero charges of a section
  are the charges of a lift of `c₁(E)` to a relative class along any set containing its zeros.
* `TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`:
  `c₁(E) = ∑ i, wᵢ • c_(τ i)^* θ`.
* `TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_smul`:
  `[Y] ⌢ c₁(E) = ∑ i, wᵢ • (f i)_*[S i]`.
* `TauCeti.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_sectionZeroCharge_eq`:
  `c₁(E) = c₁(𝒪(Σ mᵢ Cᵢ))` when the winding numbers are the natural numbers `mᵢ`.
* `TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse_of_closedBall`,
  `TauCeti.`
  `exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_of_closedBall`,
  `TauCeti.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_closedBall`: the same for
  a section vanishing nowhere off closed tubes about the cores.
* `TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_tubeExtension`:
  `c₁(E) = ∑ i, wᵢ • i_!(U_(N i))` for tubes on oriented plane bundles.
* `TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_tubeExtension_of_gaugeDiscBundle`:
  the same for a section vanishing nowhere off closed disc bundles about the cores.
* `TauCeti.poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass`,
  `TauCeti.exists_poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass_eq_sum`:
  `PD(c₁(E)) = ∑ i, wᵢ • (f i)_* i^![Y]_ℤ` for tubes on oriented plane bundles in a closed oriented
  manifold, and `i^![Y]_ℤ = ±[S i]_ℤ` for closed connected oriented cores.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5 (the comparison of `c₁(E)` with the limit
  curve).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 and §12 (Thom classes of tubular neighbourhoods, and the Euler class through
  the zeros of a section).
-/

public section

noncomputable section

open Bundle Function Set Topology CategoryTheory MonoidalCategory AlgebraicTopology Module
open scoped Complex.UnitDisc

namespace TauCeti

variable {Y : Type} [TopologicalSpace Y]
  {E : Y → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℂ (E y)]
  [∀ y, Module ℝ (E y)] [∀ y, IsScalarTower ℝ ℂ (E y)]
  {s : ∀ y, E y} (hs : Continuous fun y ↦ TotalSpace.mk' ℂ y (s y))
  {ι : Type*} {S : ι → Type} [∀ i, TopologicalSpace (S i)] [∀ i, PathConnectedSpace (S i)]

local instance instVectorBundleRealComplexFirstChernClass : VectorBundle ℝ ℂ E :=
  VectorBundle.restrictScalars ℝ ℂ ℂ E

omit [∀ i, TopologicalSpace (S i)] [∀ i, PathConnectedSpace (S i)] in
/-- **The zero charges of a section are the charges of a lift of `c₁(E)`.** Let the section `s`
vanish nowhere off a set `Z`. There is a class of `H²(Y, Y ∖ Z; ℤ)` with image `c₁(E)` in
`H²(Y; ℤ)` whose charge on every disc `σ` with compact `σ⁻¹(Z)` is the zero charge of `σ` for `s`:
the relative Euler class of `s`. -/
theorem exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq {Z : Set Y}
    (hs₀ : ∀ y ∉ Z, s y ≠ 0) :
    ∃ c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 c =
        lineFirstChernClass ℂ E (finrank_self ℂ) ∧
      ∀ (σ : C(𝔻, Y)) (hσ : IsCompact (σ ⁻¹' Z)),
        (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge σ = relativeCharge c σ hσ := by
  refine ⟨_, ?_, fun σ hσ ↦ ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero
    ⟨_, hs⟩ hs₀ hσ⟩
  rw [lineFirstChernClass_def, complexEulerClass_def]
  exact (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero _ _ hs
    hs₀).symm

/-! ### Framed tubes -/

section FramedTube

variable [T2Space Y] [∀ i, CompactSpace (S i)] {f : ∀ i, S i → Y} {τ : ∀ i, S i × ℂ → Y}

/-- **The winding number of a section around a core does not depend on the normal disc.** Let `s`
vanish nowhere off the union of the cores of framed tubes `τ i` around compact path-connected cores
in a Hausdorff space, the image of each tube missing the cores of the others. Then `s` has the same
zero charge on all normal discs of each tube. -/
theorem sectionZeroCharge_normalDisc_eq [Finite ι] (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0) (i : ι) (x x' : S i) :
    (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc x) =
      (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc x') := by
  rw [ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀
      (isCompact_preimage_normalDisc_iUnion_range h hd i x),
    ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀
      (isCompact_preimage_normalDisc_iUnion_range h hd i x')]
  exact relativeCharge_normalDisc_iUnion_eq h hd _ i x x'

variable [Fintype ι]

/-- **The relative Euler class of a section is the sum of the Thom classes of the tubes weighted by
its winding numbers.** Let `s` vanish nowhere off the union `Z` of the cores of framed tubes `τ i`
around compact path-connected cores in a Hausdorff space, the image of each tube missing the cores
of the others, and let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. The relative Euler class
`s^* U ∈ H²(Y, Y ∖ Z; ℤ)`, the pull-back of the Thom class `U` of `E` along `s`, is the sum over `i`
of the zero charge of `s` on a normal disc of `τ i`, at any point `x i`, times the pull-back of `θ`
along the Pontryagin–Thom collapse of `τ i`, restricted to `H²(Y, Y ∖ Z; ℤ)`. -/
theorem singularCohomologyMap_thomClass_eq_sum_sectionZeroCharge_smul
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : ∀ i, S i) :
    TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hs₀) 2
        ((VectorBundleOrientation.reindex (finCongr (by simp))
          (VectorBundleOrientation.complex ℂ E)).thomClass Complex.finrank_real_complex) =
      ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) •
        TopCat.singularCohomologyComplRestrict _ ℤ _ (subset_iUnion (fun i ↦ range (f i)) i) 2
          (TopPair.singularCohomologyMap (h i).pontryaginThomCollapsePairMap 2 θ) := by
  refine (eq_sum_relativeCharge_normalDisc_smul h hd hθ _ x).trans
    (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_)
  exact (ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀ _).symm

/-- **The first Chern class of a line is the sum of the Thom classes of framed tubes weighted by the
winding numbers of a section.** Let `s` vanish nowhere off the union of the cores of framed tubes
`τ i` around compact path-connected cores in a Hausdorff space, the image of each tube missing the
cores of the others, and let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. Then `c₁(E) = ∑ i, wᵢ • c_(τ i)^* θ`, where
`wᵢ` is the zero charge of `s` on a normal disc of `τ i`, at any point `x i`, and `c_(τ i)` is the
Pontryagin–Thom collapse `Y → ℂ⁺` of `τ i`. -/
theorem lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : ∀ i, S i) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) •
        TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  rw [lineFirstChernClass_def, complexEulerClass_def]
  refine (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero _ _ hs
    hs₀).trans ((singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul h hd hθ _ x).trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_))
  exact (ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀ _).symm

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- **The first Chern class of a line is Poincaré dual to the cores weighted by the winding numbers
of a section.** Under the hypotheses of
`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`, capping a
fundamental class `[Y] ∈ H_n(Y; ℤ)` with `c₁(E)` gives the cycle of the cores, each weighted by the
winding number `wᵢ` of `s` around it: there are fundamental classes `[S i] ∈ H_d(S i; ℤ)`,
`2 + d = n`, with

`[Y] ⌢ c₁(E) = ∑ i, wᵢ • (f i)_*[S i]`.

The fundamental classes of the cores are those that `[Y]` induces by the convention "core followed
by fibre", the fibre `ℂ` of each tube carrying its complex orientation: at every point `x` of
`S i`, the local class of `[Y]` at `f i x` is the image under the tube of the local class of
`[S i]` at `x` times the complex local orientation `TauCeti.complexUnitLocalOrientation`. The
coefficients and the cap product are those of
`TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_nsmul`. -/
theorem exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_smul
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0) (x : ∀ i, S i) {d n : ℕ} (hn : 2 + d = n)
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} (hz : IsFundamentalClass z) :
    ∃ y : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)),
      (∀ i, IsFundamentalClass (y i)) ∧
      (∀ i (p : S i), singularHomologyToLocalHomology
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i p) n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of Y) z) =
        ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) p d 2 n (by omega)).hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) p d (y i) ⊗ₜ
            complexUnitLocalOrientation)) ∧
        ((TopCat.of Y).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (lineFirstChernClass ℂ E (finrank_self ℂ))) z =
          ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) •
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
                (y i) := by
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
  rw [lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse hs h hd hs₀ hθ x]
  exact exists_isFundamentalClass_singularCap_sum_zsmul_pontryaginThomCollapse h _ hθ hn hz

/-- **The first Chern class of a line from the winding numbers of a section vanishing near framed
cores.** Let `τ i` be finitely many framed tubes around compact path-connected cores in a Hausdorff
space, with pairwise disjoint images, and let `s` vanish nowhere off the closed tubes
`τ i (S i × closedBall 0 r)` of a radius `0 ≤ r < 1`. Let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)`
restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. Then
`c₁(E) = ∑ i, wᵢ • c_(τ i)^* θ`, where `wᵢ` is the zero charge of `s` on a normal disc of `τ i`, at
any point `x i`, and `c_(τ i)` is the Pontryagin–Thom collapse `Y → ℂ⁺` of `τ i`. -/
theorem lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse_of_closedBall
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hs₀ : ∀ y ∉ ⋃ i, τ i '' (Prod.snd ⁻¹' Metric.closedBall 0 r), s y ≠ 0)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : ∀ i, S i) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) •
        TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  rw [lineFirstChernClass_def, complexEulerClass_def]
  refine (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero _ _ hs
    hs₀).trans ((singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul_of_closedBall h hd hr
      hr₁ hθ _ x).trans (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_))
  exact (ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀ _).symm

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- **The first Chern class of a line is Poincaré dual to the cores weighted by the winding numbers
of a section vanishing near them.** Under the hypotheses of
`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse_of_closedBall`,
capping a fundamental class `[Y] ∈ H_n(Y; ℤ)` with `c₁(E)` gives the cycle of the cores, each
weighted by the winding number `wᵢ` of `s` around it: there are fundamental classes
`[S i] ∈ H_d(S i; ℤ)`, `2 + d = n`, with

`[Y] ⌢ c₁(E) = ∑ i, wᵢ • (f i)_*[S i]`.

The fundamental classes of the cores are those that `[Y]` induces by the convention "core followed
by fibre", as in
`TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_smul`.
-/
theorem
    exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_of_closedBall
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hs₀ : ∀ y ∉ ⋃ i, τ i '' (Prod.snd ⁻¹' Metric.closedBall 0 r), s y ≠ 0) (x : ∀ i, S i)
    {d n : ℕ} (hn : 2 + d = n)
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} (hz : IsFundamentalClass z) :
    ∃ y : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)),
      (∀ i, IsFundamentalClass (y i)) ∧
      (∀ i (p : S i), singularHomologyToLocalHomology
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i p) n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of Y) z) =
        ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) p d 2 n (by omega)).hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) p d (y i) ⊗ₜ
            complexUnitLocalOrientation)) ∧
        ((TopCat.of Y).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (lineFirstChernClass ℂ E (finrank_self ℂ))) z =
          ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) •
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
                (y i) := by
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
  rw [lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse_of_closedBall hs h hd
    hr hr₁ hs₀ hθ x]
  exact exists_isFundamentalClass_singularCap_sum_zsmul_pontryaginThomCollapse h _ hθ hn hz

omit [Fintype ι] in
/-- **A complex line whose section winds `mᵢ` times around framed cores, vanishing only near them,
has the first Chern class of `𝒪(Σ mᵢ Cᵢ)`.** Let `τ i` be finitely many framed tubes around
compact path-connected cores in a Hausdorff space, with pairwise disjoint images, and let `s`
vanish nowhere off the closed tubes `τ i (S i × closedBall 0 r)` of a radius `0 ≤ r < 1`. If the
zero charge of `s` on a normal disc of each `τ i` is the natural number `m i`, then
`c₁(E) = c₁(𝒪(Σ mᵢ Cᵢ))` in `H²(Y; ℤ)`, torsion included, for the divisor line `𝒪(Σ mᵢ Cᵢ)` of
the cores (`TauCeti.tubeDivisorCore`). -/
theorem lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_closedBall [Finite ι]
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hs₀ : ∀ y ∉ ⋃ i, τ i '' (Prod.snd ⁻¹' Metric.closedBall 0 r), s y ≠ 0) (m : ι → ℕ)
    (x : ∀ i, S i)
    (hm : ∀ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) = m i) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      lineFirstChernClass ℂ
        (tubeDivisorCore h hd (isClosed_iUnion_range_of_isFramedTube h) m).Fiber
        (finrank_self ℂ) := by
  have := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
  rw [lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse_of_closedBall hs h hd
      hr hr₁ hs₀ hθ x, lineFirstChernClass_tubeDivisorCore h hd _ m θ hθ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i, natCast_zsmul]

omit [Fintype ι] in
/-- **A complex line whose section winds `mᵢ` times around the cores has the first Chern class of
`𝒪(Σ mᵢ Cᵢ)`.** Let `s` vanish nowhere off the union of the cores of framed tubes `τ i` around
compact path-connected cores in a Hausdorff space, with pairwise disjoint images. If the zero charge
of `s` on a normal disc of each `τ i` is the natural number `m i`, then `c₁(E) = c₁(𝒪(Σ mᵢ Cᵢ))` in
`H²(Y; ℤ)`, torsion included, for the divisor line `𝒪(Σ mᵢ Cᵢ)` of the cores
(`TauCeti.tubeDivisorCore`). -/
theorem lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_sectionZeroCharge_eq
    [Finite ι] (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0) (m : ι → ℕ) (x : ∀ i, S i)
    (hm : ∀ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((h i).normalDisc (x i)) = m i) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      lineFirstChernClass ℂ
        (tubeDivisorCore h hd (isClosed_iUnion_range_of_isFramedTube h) m).Fiber
        (finrank_self ℂ) :=
  -- The cores lie in the closed tubes of radius `0`.
  lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_closedBall hs h hd le_rfl
    one_pos (fun y hy ↦ hs₀ y fun hy' ↦ hy (iUnion_mono (fun i ↦
      (h i).range_subset_image_preimage_snd (Metric.mem_closedBall_self le_rfl)) hy')) m x hm

end FramedTube

/-! ### Tubes on oriented plane bundles -/

section Tube

variable {N : ∀ i, S i → Type} [∀ i x, AddCommGroup (N i x)] [∀ i x, Module ℝ (N i x)]
  [∀ i x, TopologicalSpace (N i x)] [∀ i, TopologicalSpace (TotalSpace ℂ (N i))]
  [∀ i, FiberBundle ℂ (N i)] [∀ i, VectorBundle ℝ ℂ (N i)] [∀ i x, IsTopologicalAddGroup (N i x)]
  [∀ i x, ContinuousSMul ℝ (N i x)] [Fintype ι] {f : ∀ i, C(S i, Y)}
  {Φ : ∀ i, C(TotalSpace ℂ (N i), Y)} (oN : ∀ i, VectorBundleOrientation ℂ (N i) (Fin 2))

/-- **The first Chern class of a line is the sum of the Thom classes of tubes weighted by the
winding numbers of a section.** Let `Φ i` be finitely many tubes with closed path-connected cores
`f i (S i)` on oriented plane bundles `N i`, the image of each tube missing the cores of the
others, and let `s` be a section of a complex line bundle `E → Y` vanishing nowhere off the union of
the cores. Then

`c₁(E) = ∑ i, wᵢ • i_!(U_(N i))`,

where `wᵢ` is the zero charge of `s` on a positively oriented normal disc of `Φ i`, the winding
number of `s` around the core, and `i_!(U_(N i))` is the tubular extension of the Thom class of
`N i`. -/
theorem lineFirstChernClass_eq_sum_sectionZeroCharge_smul_tubeExtension
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hf : ∀ i, IsClosed (range (f i)))
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0) (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i)) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((Φ i).tubeNormalDisc (x i) (φ i)) •
        tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ (N i)
          (hΦ i) (hΦf i) (hf i) 2 ((oN i).thomClass Complex.finrank_real_complex) := by
  rw [lineFirstChernClass_def, complexEulerClass_def]
  refine (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero _ _ hs
    hs₀).trans ((singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul oN hΦ hΦf hf hd _ x
      φ hφ).trans (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_))
  exact (ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀ _).symm

/-- **The first Chern class of a line from the winding numbers of a section vanishing near the cores
of tubes.** Let `Φ i` be finitely many tubes with path-connected cores `f i (S i)` on oriented
plane bundles `N i`, and `ρ i` fibre gauges on the `N i` whose closed disc bundles
`Φ i (D_(ρ i)(N i))` are closed, the image of each tube missing the closed disc bundles of the
others. Let `s` be a section of a complex line bundle `E → Y` vanishing nowhere off the union of the
closed disc bundles. Then

`c₁(E) = ∑ i, wᵢ • i_!(U_(N i))`,

where `wᵢ` is the zero charge of `s` on a positively oriented normal disc of `Φ i`, in a frame
carrying the disc bundle into the open unit disc, and `i_!(U_(N i))` is the tubular extension of
the Thom class of `N i`. -/
theorem lineFirstChernClass_eq_sum_sectionZeroCharge_smul_tubeExtension_of_gaugeDiscBundle
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    {ρ : ∀ i, TotalSpace ℂ (N i) → ℝ} (hρ : ∀ i, IsFiberGauge (ρ i))
    (hD : ∀ i, IsClosed (Φ i '' gaugeDiscBundle (ρ i)))
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (Φ j '' gaugeDiscBundle (ρ j)))
    (hs₀ : ∀ y ∉ ⋃ i, Φ i '' gaugeDiscBundle (ρ i), s y ≠ 0) (x : ∀ i, S i)
    (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i))
    (hφρ : ∀ i z, ρ i (TotalSpace.mk' ℂ (x i) (φ i z)) ≤ 1 → ‖z‖ < 1) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((Φ i).tubeNormalDisc (x i) (φ i)) •
        tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ (N i)
          (hΦ i) (hΦf i)
          (isClosed_range_of_isClosed_image_gaugeDiscBundle (hΦ i) (hΦf i) (hρ i) (hD i)) 2
          ((oN i).thomClass Complex.finrank_real_complex) := by
  rw [lineFirstChernClass_def, complexEulerClass_def]
  refine (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero _ _ hs
    hs₀).trans ((singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul_of_gaugeDiscBundle
      oN hΦ hΦf hρ hD hd _ x φ hφ hφρ).trans
        (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_))
  exact (ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero _ hs₀ _).symm

section PoincareDual

variable [T2Space Y] [CompactSpace Y] {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [FiniteDimensional ℝ EY] [ChartedSpace EY Y] {p m : ℕ} (oY : HomologicalOrientation Y EY m)
  (hm : finrank ℝ EY = m)

/-- **The Poincaré dual of the first Chern class of a line is the cycle of the cores of tubes
weighted by the winding numbers of a section.** Let `Y` be a closed oriented `m`-manifold, let
`Φ i` be finitely many tubes with closed path-connected cores `f i (S i)` on oriented plane bundles
`N i`, the image of each tube missing the cores of the others, and let `s` be a section of a
complex line bundle `E → Y` vanishing nowhere off the union of the cores. Then, with `c₁(E)` read
in unit coefficients,

`PD(c₁(E)) = [Y]_ℤ ⌢ c₁(E) = ∑ i, wᵢ • (f i)_* i^![Y]_ℤ`,

where `wᵢ` is the winding number of `s` around the core of `Φ i`, its zero charge on a positively
oriented normal disc, and `i^![Y]_ℤ ∈ H_p(S i; ℤ)`, `2 + p = m`, is the image of the integral
fundamental class of `Y` under the shriek map of `Φ i` for the integral Thom class of `N i`. -/
theorem poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass (h : 2 + p = m)
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hf : ∀ i, IsClosed (range (f i)))
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0) (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i)) :
    oY.poincareDualEquiv hm h
        (TopCat.uliftIntegralCohomologyEquiv (TopCat.of Y) 2
          (lineFirstChernClass ℂ E (finrank_self ℂ))) =
      ∑ i, (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge ((Φ i).tubeNormalDisc (x i) (φ i)) •
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom (f i))
          (tubeShriek ℂ (N i) (𝟙_ (ModuleCat.{0} ℤ)) (hΦ i) (hΦf i) (hf i) 2 p m h
            ((oN i).intThomClass Complex.finrank_real_complex) (oY.intFundamentalClass hm)) := by
  rw [lineFirstChernClass_eq_sum_sectionZeroCharge_smul_tubeExtension hs oN hΦ hΦf hf hd hs₀ x φ
    hφ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, map_zsmul,
    VectorBundleOrientation.uliftIntegralCohomologyEquiv_tubeExtension_thomClass]
  exact congrArg (_ • ·) (poincareDualEquiv_tubeExtension oY hm (hΦ i) (hΦf i) (hf i) h _)

/-- **The Poincaré dual of the first Chern class of a line is a signed cycle of closed cores.**
In the setting of
`TauCeti.poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass`, let the cores
`S i` be closed connected oriented `p`-manifolds, `2 + p = m`. Then there are signs `εᵢ = ±1`
such that, with `c₁(E)` read in unit coefficients,

`PD(c₁(E)) = ∑ i, εᵢ wᵢ • (f i)_*[S i]_ℤ`,

where `wᵢ` is the winding number of `s` around the core of `Φ i`. -/
theorem exists_poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass_eq_sum
    {G : ι → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    [∀ i, FiniteDimensional ℝ (G i)] [∀ i, ChartedSpace (G i) (S i)] [∀ i, T2Space (S i)]
    [∀ i, CompactSpace (S i)] (oS : ∀ i, HomologicalOrientation (S i) (G i) p)
    (hG : ∀ i, finrank ℝ (G i) = p) (h : 2 + p = m)
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hf : ∀ i, IsClosed (range (f i)))
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (range (f j)))
    (hs₀ : ∀ y ∉ ⋃ i, range (f i), s y ≠ 0) (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i)) :
    ∃ ε : ι → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      oY.poincareDualEquiv hm h
          (TopCat.uliftIntegralCohomologyEquiv (TopCat.of Y) 2
            (lineFirstChernClass ℂ E (finrank_self ℂ))) =
        ∑ i, (ε i * (⟨_, hs⟩ : C(Y, TotalSpace ℂ E)).sectionZeroCharge
          ((Φ i).tubeNormalDisc (x i) (φ i))) •
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom (f i)) ((oS i).intFundamentalClass (hG i)) := by
  -- The shriek image of `[Y]_ℤ` is `εᵢ • [S i]_ℤ` for a sign `εᵢ`.
  have hsh (i : ι) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      tubeShriek ℂ (N i) (𝟙_ (ModuleCat.{0} ℤ)) (hΦ i) (hΦf i) (hf i) 2 p m h
        ((oN i).intThomClass Complex.finrank_real_complex) (oY.intFundamentalClass hm) =
        ε • (oS i).intFundamentalClass (hG i) :=
    (tubeShriek_intFundamentalClass_eq_or_eq_neg oY hm (hΦ i) (hΦf i) (hf i)
      Complex.finrank_real_complex (oS i) (hG i) h
      ((oN i).isThomClass_intThomClass Complex.finrank_real_complex)).elim
        (fun h' ↦ ⟨1, Or.inl rfl, by simp [h']⟩) (fun h' ↦ ⟨-1, Or.inr rfl, by simp [h']⟩)
  choose ε hε using hsh
  refine ⟨ε, fun i ↦ (hε i).1, ?_⟩
  rw [poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass hs oN oY hm h hΦ hΦf hf
    hd hs₀ x φ hφ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hε i).2, map_zsmul, smul_smul, mul_comm]

end PoincareDual

end Tube


end TauCeti
