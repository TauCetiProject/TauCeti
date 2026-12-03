/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.Geometry.Manifold.PontryaginThom.Cap
import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# The zero class of the normal coordinate of a framed tube

Let `τ : S × V → M` be a framed tube around `f : S → M` (`TauCeti.IsFramedTube`), with `S`
compact and `M` Hausdorff, and let `c : M → V⁺` be its Pontryagin–Thom collapse. Let `g : M → V`
be a continuous map that vanishes only on the core `f(S)` and is the normal coordinate of the tube
near the core: `g (τ (x, v)) = v` for `(x, v)` near the zero section. Then `g` is a map of pairs
`(M, M ∖ f(S)) → (V, V ∖ 0)`, and this file shows that it pulls classes back as the collapse does:

`g^* (ι^* u) = c^* u`  in `Hⁿ(M, M ∖ f(S))`

for every class `u ∈ Hⁿ(V⁺, V⁺ ∖ 0)`, where `ι : (V, V ∖ 0) → (V⁺, V⁺ ∖ 0)` is the inclusion
(`TauCeti.IsFramedTube.singularCohomologyMap_ofSubsetMap_onePointThomPairIncl`). The two maps of
pairs `ι ∘ g` and `c` agree on an open neighbourhood of the core, the image under the tube of a
neighbourhood of the zero section on which `g ∘ τ` is the projection to the fibre. By excision,
maps of pairs out of `(M, M ∖ f(S))` that agree near the core induce the same map on relative
cohomology (`TopPair.singularCohomologyMap_eq_of_eqOn`), so the two pull-backs agree. Outside
the neighbourhood `g` and `c` have nothing to do with each other: `c` sends the complement of the
tube to `∞`, while `g` is only asked to be nonzero there.

Since `ι` induces isomorphisms on relative cohomology
(`TauCeti.isIso_singularCohomologyMap_onePointThomPairIncl`), every class `γ` of `(V, V ∖ 0)` is
`ι^* u` for some `u`. The cap product formula for the collapse
(`TauCeti.IsFramedTube.singularCap_pontryaginThomCollapse`) then computes capping with the
pull-back `g^* γ` of `γ`, read in absolute cohomology: if the image of `z ∈ Hₚ₊q₊₁(M)` in
`Hₚ₊q₊₁(M, M ∖ f(S))` is the image under the tube of a relative cross product `o × x`, then

`z ⌢ g^* γ = ⟨γ, o⟩ • f_* x`

(`TauCeti.IsFramedTube.singularCap_singularCohomologyπ_singularCohomologyMap_ofSubsetMap`). For
closed oriented manifolds `M` and `S`, with `z = [M]`, `x = [S]` and `γ` dual to the local
orientation `o` of the fibre, and when `[M]` restricts along the core to `o × [S]` (the
convention *the fibre followed by the core*, taken as a hypothesis as in
`TauCeti.IsFramedTube.singularCap_pontryaginThomCollapse`), this reads `[M] ⌢ g^* γ = f_*[S]`:
the class pulled back by `g` is Poincaré dual to its zero set.

For `V = ℂ` and `γ` the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, the
pull-back `g^* γ` is the zero class of `g` (`ContinuousMap.zeroClass`), the relative Euler class of
`g` read as a section of the trivial complex line. So the zero class of the normal coordinate of a
framed tube is the class pulled back by the collapse
(`TauCeti.IsFramedTube.zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap`). This
identifies the zero class of a defining function of a component of the zero set of a section with
the class dual to that component, once the defining function is the normal coordinate of a tube
around the component. Together with the sum over components of
`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul`, which writes the Euler class of a line
with a section as `Σ mₐ cₐ` for the zero classes `cₐ` of local defining functions, this compares
the first Chern class of a line with the weighted zero divisor `Σ mₐ Cₐ` of a section, as for the
line `E ≃ O(Σ mₐ Cₐ)` of a limit of Seiberg–Witten solutions in Taubes's analysis.

## Main results

* `TauCeti.IsFramedTube.exists_isOpen_forall_pontryaginThomCollapse_eq`: near the core, the
  collapse is the normal coordinate followed by the inclusion `V → V⁺`.
* `TauCeti.IsFramedTube.singularCohomologyMap_ofSubsetMap_onePointThomPairIncl`:
  `g^* (ι^* u) = c^* u` for the normal coordinate `g` of a framed tube.
* `TauCeti.IsFramedTube.singularCap_singularCohomologyπ_singularCohomologyMap_ofSubsetMap`:
  `z ⌢ g^* γ = ⟨γ, o⟩ • f_* x`.
* `TauCeti.IsFramedTube.zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap`: the
  zero class of the complex normal coordinate of a framed tube is the class pulled back by its
  collapse.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 (the Thom class of a tubular neighbourhood and the Poincaré dual of a closed
  submanifold) and §12 (the Euler class of a sphere bundle and the zeros of a section).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Set Topology

universe w

namespace TauCeti

namespace IsFramedTube

section Pullback

variable {V S M : Type w} [TopologicalSpace V] [Zero V] [TopologicalSpace S] [TopologicalSpace M]
  {f : S → M} {τ : S × V → M}

/-- **Near the core, the collapse is the normal coordinate.** If `g ∘ τ` is the projection to the
fibre near the zero section, then on an open neighbourhood of the core the Pontryagin–Thom
collapse of `τ` is `g` followed by the inclusion `V → V⁺`. -/
theorem exists_isOpen_forall_pontryaginThomCollapse_eq (h : IsFramedTube f τ) {g : M → V}
    (hg : ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, g (τ q) = q.2) :
    ∃ U : Set M, IsOpen U ∧ range f ⊆ U ∧
      ∀ m ∈ U, pontryaginThomCollapse τ m = (g m : OnePoint V) := by
  obtain ⟨t, ht, hzt, hgt⟩ := eventually_nhdsSet_iff_exists.1 hg
  refine ⟨τ '' t, h.isOpenEmbedding.isOpenMap t ht, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(x, 0), hzt rfl, h.apply_zero x⟩
  · rintro _ ⟨⟨x, v⟩, hq, rfl⟩
    rw [hgt _ hq, pontryaginThomCollapse_apply h.isOpenEmbedding.injective]

variable [CompactSpace S] [T2Space M]
  {C : Type*} [Category C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k]
  [Linear k C] {N : C}

/-- **The normal coordinate pulls classes back as the collapse does.** Let `τ` be a framed tube
around `f`, with compact `S` and Hausdorff `M`, and let `g : M → V` vanish only on the core
`f(S)` and satisfy `g ∘ τ = pr₂` near the zero section. For every class `u` of `(V⁺, V⁺ ∖ 0)`,
pulling its restriction to `(V, V ∖ 0)` back along `g : (M, M ∖ f(S)) → (V, V ∖ 0)` gives the
pull-back of `u` along the Pontryagin–Thom collapse `(M, M ∖ f(S)) → (V⁺, V⁺ ∖ 0)`. -/
theorem singularCohomologyMap_ofSubsetMap_onePointThomPairIncl (h : IsFramedTube f τ)
    (g : C(M, V)) (hg₀ : MapsTo g (range f)ᶜ {(0 : V)}ᶜ)
    (hg : ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, g (τ q) = q.2) (n : ℕ)
    (u : (onePointThomPair V).singularCohomology R k N n) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg₀) n
        (TopPair.singularCohomologyMap (onePointThomPairIncl V) n u) =
      TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap n u := by
  obtain ⟨U, hU, hfU, hUg⟩ := h.exists_isOpen_forall_pontryaginThomCollapse_eq hg
  rw [← TopPair.singularCohomologyMap_comp_apply]
  refine ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_eq_of_eqOn hU
    (isCompact_range h.continuous).isClosed hfU (fun m hm ↦ ?_) n) u
  -- The ambient spaces of the pairs are `M` and `V⁺` only up to unfolding `TopPair.ofSubset`, so
  -- the evaluation lemmas of the three maps of pairs are chained by unification, not by `rw`.
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  refine ((congrArg _ (TopPair.ofSubsetMap_fst_apply _ _ _)).trans
    (TopPair.ofSubsetMap_fst_apply _ _ _)).trans (Eq.symm (?_ : _ = ((g m : V) : OnePoint V)))
  exact (ConcreteCategory.congr_hom h.pontryaginThomCollapsePairMap_fst m).trans
    ((congrFun (coe_pontryaginThomCollapseMap h.isOpenEmbedding) m).trans (hUg m hm))

end Pullback

section Cap

variable {V : Type w} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
  [ContinuousAdd V] [T1Space V] {S M : Type w} [TopologicalSpace S] [TopologicalSpace M]
  [CompactSpace S] [T2Space M] {f : S → M} {τ : S × V → M} {k : Type w} [CommRing k]
  {R L : ModuleCat.{w} k} {p q : ℕ}

/-- **Capping with the class pulled back by the normal coordinate.** Let `τ` be a framed tube
around `f`, with compact `S` and Hausdorff `M`, and let `g : M → V` vanish only on the core and
satisfy `g ∘ τ = pr₂` near the zero section. If the image in `Hₚ₊q₊₁(M, M ∖ f(S))` of a class
`z ∈ Hₚ₊q₊₁(M)` is the image under the tube of the relative cross product `o × x` of
`o ∈ Hₚ₊₁(V, V ∖ 0)` and `x ∈ H_q(S)`, then capping `z` with the pull-back `g^* γ` of a class
`γ ∈ Hᵖ⁺¹(V, V ∖ 0)`, read in absolute cohomology, gives `⟨γ, o⟩ • f_* x`. For the fundamental
classes of closed oriented manifolds and `⟨γ, o⟩ = 1`, this says `[M] ⌢ g^* γ = f_*[S]`. -/
theorem singularCap_singularCohomologyπ_singularCohomologyMap_ofSubsetMap (h : IsFramedTube f τ)
    (g : C(M, V)) (hg₀ : MapsTo g (range f)ᶜ {(0 : V)}ᶜ)
    (hg : ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, g (τ q) = q.2)
    (γ : (TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularCohomology R k
      (𝟙_ (ModuleCat.{w} k)) (p + 1))
    (o : ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularHomology R (p + 1) :
      ModuleCat.{w} k))
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).obj (TopCat.of S))
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + q + 1)).obj (R ⊗ L)).obj (TopCat.of M))
    (hz : (TopPair.ofSubset (X := TopCat.of M) (range f)ᶜ).singularHomologyπ (R ⊗ L) (p + q + 1) z =
      TopPair.singularHomologyMap h.tubePairMap (R ⊗ L) (p + q + 1)
        (TopCat.singularHomologyCrossRel (TopCat.of V) (TopCat.of S) {(0 : V)}ᶜ R L (p + 1) q
          (p + q + 1) (by omega) (o ⊗ₜ x))) :
    (TopCat.of M).singularCap k (𝟙 (R ⊗ L)) (λ_ L).hom (p + 1) q (p + q + 1) (by omega)
        ((TopPair.ofSubset (X := TopCat.of M) (range f)ᶜ).singularCohomologyπ R k (𝟙_ _) (p + 1)
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg₀) (p + 1) γ)) z =
      ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularKronecker k (p + 1) γ o : k) •
        ((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).map
          (TopCat.ofHom ⟨f, h.continuous⟩) x := by
  have := isIso_singularCohomologyMap_onePointThomPairIncl (R := R) (k := k)
    (N := 𝟙_ (ModuleCat.{w} k)) V (p + 1)
  obtain ⟨u, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (TopPair.singularCohomologyMap (R := R) (k := k) (M := 𝟙_ (ModuleCat.{w} k))
      (onePointThomPairIncl V) (p + 1))).2 γ
  rw [h.singularCohomologyMap_ofSubsetMap_onePointThomPairIncl g hg₀ hg,
    ← h.singularCap_pontryaginThomCollapse u o x z hz]
  have hπ := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality (R := R) (k := k)
    (M := 𝟙_ (ModuleCat.{w} k)) h.pontryaginThomCollapsePairMap (p + 1)) u
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    h.pontryaginThomCollapsePairMap_fst] at hπ
  -- After the rewrite the two sides agree only up to unfolding, so `rw` cannot close the goal.
  rw [← hπ]
  rfl

end Cap

section ZeroClass

variable {S M : Type} [TopologicalSpace S] [TopologicalSpace M] [CompactSpace S] [T2Space M]
  {f : S → M} {τ : S × ℂ → M}

/-- **The zero class of the normal coordinate of a framed tube.** Let `τ : S × ℂ → M` be a framed
tube around `f`, with compact `S` and Hausdorff `M`, and let `g : M → ℂ` vanish only on the core
and satisfy `g ∘ τ = pr₂` near the zero section. If a class `u` of `(ℂ⁺, ℂ⁺ ∖ 0)` restricts to the
generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, the zero class of `g` is the
pull-back of `u` along the Pontryagin–Thom collapse of `τ`. -/
theorem zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap (h : IsFramedTube f τ)
    (g : C(M, ℂ)) (hg₀ : ∀ m ∉ range f, g m ≠ 0)
    (hg : ∀ᶠ q in 𝓝ˢ {q : S × ℂ | q.2 = 0}, g (τ q) = q.2)
    (u : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hu : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 u =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    g.zeroClass hg₀ = TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap 2 u := by
  rw [ContinuousMap.zeroClass_def, ← hu]
  exact h.singularCohomologyMap_ofSubsetMap_onePointThomPairIncl g
    (g.mapsTo_compl_compl_zero hg₀) hg 2 u

end ZeroClass

end IsFramedTube

end TauCeti
