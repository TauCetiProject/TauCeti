/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.ZeroClass
public import TauCeti.Topology.VectorBundle.Orientation.ZeroMultiplicity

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
writes `c₁` through the Thom classes of the components of the zero cycle. The comparison of the
integral coefficients `ULift ℤ` of Euler classes with the coefficients of that cap product formula
is not made here.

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

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 (the Thom class of a tubular neighbourhood and the Poincaré dual of a closed
  submanifold) and §12 (the Euler class of a sphere bundle and the zeros of a section).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open Bundle Function Set Topology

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

end VectorBundleOrientation

end TauCeti
