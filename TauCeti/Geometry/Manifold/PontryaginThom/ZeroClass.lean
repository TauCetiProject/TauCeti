/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.Geometry.Manifold.PontryaginThom.Cap
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.Analysis.Calculus.MeanValue.ZeroSection
import TauCeti.Topology.Homotopy.Affine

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

**Functions close to the normal coordinate.** A function defined near a submanifold, such as a
local defining function of a component of the zero set of a section, is in general not the
normal coordinate of any given tube. It suffices that it be close to it: for a normed fibre `V`, if
`‖g (τ (x, v)) - v‖ < ‖v‖` for `v ≠ 0` near the zero section, then again `g^* (ι^* u) = c^* u`
(`TauCeti.IsFramedTube.singularCohomologyMap_ofSubsetMap_onePointThomPairIncl_of_norm_sub_lt`).
Only the values of `g` near the core matter, so `g` need only be defined on an open neighbourhood
`W` of the core, and the statement is then about the restriction of `c^* u` to
`(W, W ∖ f(S))`
(`TauCeti.IsFramedTube.`
`singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap_of_norm_sub_lt`).
On the open neighbourhood `U ⊆ W` of the core, the part of `τ(t)` in `W` for a neighbourhood `t`
of the zero section on which the estimate holds, the straight-line homotopy from `g` to the normal
coordinate `τ(x, v) ↦ v` avoids `0` off the core, and it ends at the collapse; by excision, maps of
pairs `(W, W ∖ f(S)) → P` homotopic on `U` induce the same map on relative cohomology
(`TopPair.singularCohomologyMap_ofSubsetMap_eq_of_homotopy`). For `g` defined on all of `M`, the
restriction to `W = M` is injective, again by excision, which gives the global statement.

For `V = ℂ` and `γ` the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, the
pull-back `g^* γ` is the zero class of `g` (`ContinuousMap.zeroClass`), the relative Euler class of
`g` read as a section of the trivial complex line. So the zero class of a function close to the
normal coordinate of a framed tube is the class pulled back by the collapse
(`TauCeti.IsFramedTube.zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap`). This
holds in particular for a function `g` vanishing on the core whose derivative along the fibres of
the tube exists near the zero section, is continuous at the zero section and is the identity there
(`TauCeti.IsFramedTube.`
`zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap_of_hasFDerivAt`):
by the first-order estimate along the zero section
(`TauCeti.eventually_nhdsSet_norm_sub_sub_le_of_hasFDerivAt`),
`‖g (τ (x, v)) - v‖ ≤ ‖v‖ / 2` near it
(`TauCeti.IsFramedTube.eventually_norm_sub_lt_of_hasFDerivAt`). This is the case of a transverse
defining function of a component of the core and a tube whose fibre directions are framed by its
derivative.
`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul` writes the Euler class of a complex
line bundle with a section as a sum `Σ mₐ cₐ` over the components of the zero set, where `cₐ`
restricts, on a neighbourhood of its component, to the zero class of a local defining function
`gₐ`, defined only on that neighbourhood. Given a framed tube around its component, this file
identifies that zero class with the restriction of the class pulled back by the collapse of the
tube (`TauCeti.IsFramedTube.`
`zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap`), in particular as
soon as the derivative of `gₐ` along the fibres of the tube exists near its core, is continuous at
the core and is the identity there (`TauCeti.IsFramedTube.`
`zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap_of_hasFDerivAt`).
The resulting formula for the Euler class is
`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`.

## Main results

* `TauCeti.exists_singularCohomologyMap_onePointThomPairIncl_eq_localCohomologyClass`: a class
  `θ` of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the
  complex orientation, the class taken as a hypothesis by the zero class lemmas below.
* `TauCeti.IsFramedTube.exists_isOpen_forall_pontryaginThomCollapse_eq`: near the core, the
  collapse is the normal coordinate followed by the inclusion `V → V⁺`.
* `TauCeti.IsFramedTube.singularCohomologyMap_ofSubsetMap_onePointThomPairIncl`:
  `g^* (ι^* u) = c^* u` for the normal coordinate `g` of a framed tube.
* `TauCeti.IsFramedTube.singularCohomologyMap_ofSubsetMap_onePointThomPairIncl_of_norm_sub_lt`:
  the same for `g` close to the normal coordinate, `‖g (τ (x, v)) - v‖ < ‖v‖`.
* `TauCeti.IsFramedTube.`
  `singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap_of_norm_sub_lt`: the same
  for `g` defined only on an open neighbourhood `W` of the core, restricting `c^* u` to `W`.
* `TauCeti.IsFramedTube.singularCap_singularCohomologyπ_singularCohomologyMap_ofSubsetMap`:
  `z ⌢ g^* γ = ⟨γ, o⟩ • f_* x`.
* `TauCeti.IsFramedTube.zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap`: the
  zero class of a complex function close to the normal coordinate of a framed tube is the class
  pulled back by its collapse.
* `TauCeti.IsFramedTube.`
  `zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap_of_hasFDerivAt`: the same
  for a function vanishing on the core whose derivative along the fibres exists near the core, is
  continuous at the core and is the identity there.
* `TauCeti.IsFramedTube.`
  `zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap`,
  `TauCeti.IsFramedTube.`
  `zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap_of_hasFDerivAt`:
  the same two statements for a function defined only on an open neighbourhood of the core.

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

/-- **A Thom class of `ℂ⁺`.** There is a class `θ` of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator
of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, by excision onto the finite part of
`ℂ⁺` (`TauCeti.isIso_singularCohomologyMap_onePointThomPairIncl`). -/
theorem exists_singularCohomologyMap_onePointThomPairIncl_eq_localCohomologyClass :
    ∃ θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
        Complex.orientation.localCohomologyClass Complex.finrank_real_complex := by
  have := isIso_singularCohomologyMap_onePointThomPairIncl
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ 2
  exact (ConcreteCategory.bijective_of_isIso _).2 _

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

section Normed

variable {V S M : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace S]
  [TopologicalSpace M] [CompactSpace S] [T2Space M] {f : S → M} {τ : S × V → M}
  {C : Type*} [Category C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k]
  [Linear k C] {N : C}

/-- **A map defined near the core and close to the normal coordinate pulls classes back as the
collapse does.** Let `τ` be a framed tube around `f`, with compact `S` and Hausdorff `M`, and let
`W` be an open neighbourhood of the core `f(S)`. Let `g : W → V` vanish only on the core and satisfy
`‖g (τ (x, v)) - v‖ < ‖v‖` for `v ≠ 0` near the zero section, wherever `τ (x, v) ∈ W`. For every
class `u` of `(V⁺, V⁺ ∖ 0)`, the pull-back along `g : (W, W ∖ f(S)) → (V, V ∖ 0)` of the restriction
of `u` to `(V, V ∖ 0)` is the restriction to `(W, W ∖ f(S))` of the pull-back of `u` along the
Pontryagin–Thom collapse `(M, M ∖ f(S)) → (V⁺, V⁺ ∖ 0)`. -/
theorem singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap_of_norm_sub_lt
    (h : IsFramedTube f τ) {W : Set M} (hW : IsOpen W) (hfW : range f ⊆ W) (g : C(W, V))
    (hg₀ : MapsTo g (Subtype.val ⁻¹' range f)ᶜ {(0 : V)}ᶜ)
    (hg : ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0},
      ∀ hq : τ q ∈ W, q.2 ≠ 0 → ‖g ⟨τ q, hq⟩ - q.2‖ < ‖q.2‖) (n : ℕ)
    (u : (onePointThomPair V).singularCohomology R k N n) :
    TopPair.singularCohomologyMap (TopPair.excisionMap (X := TopCat.of M) W (range f)ᶜ) n
        (TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap n u) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg₀) n
        (TopPair.singularCohomologyMap (onePointThomPairIncl V) n u) := by
  have hτ := h.isOpenEmbedding
  -- Near the zero section the tube lands in `W`, where `g` is close to the normal coordinate.
  obtain ⟨t, ht, hzt, hgt⟩ := eventually_nhdsSet_iff_exists.1 ((h.eventually_mem hW hfW).and hg)
  -- In `W`, the core `K` is closed, with the open neighbourhood `U`, the part of `τ t` in `W`.
  set K : Set W := Subtype.val ⁻¹' range f
  set U : Set W := Subtype.val ⁻¹' (τ '' t)
  have hK : IsClosed K := (isCompact_range h.continuous).isClosed.preimage continuous_subtypeVal
  have hU : IsOpen U := (hτ.isOpenMap t ht).preimage continuous_subtypeVal
  have hKU : K ⊆ U := fun _ ⟨s, hs⟩ ↦ ⟨(s, 0), hzt rfl, (h.apply_zero s).trans hs⟩
  -- On `U`, the inverse `e⁻¹` of the tube gives the normal coordinate `ν = pr₂ ∘ e⁻¹`.
  let e := hτ.isEmbedding.homeomorphImage t
  let ι : C(U, τ '' t) := ⟨fun x ↦ ⟨x.val.val, x.property⟩, by fun_prop⟩
  have hq (x : U) : τ (e.symm (ι x)) = x.val.val := congrArg Subtype.val (e.apply_symm_apply (ι x))
  let ν : C(U, V) := ⟨fun x ↦ (e.symm (ι x) : S × V).2, by fun_prop⟩
  let coe : C(V, OnePoint V) := ⟨(↑), OnePoint.continuous_coe⟩
  let val : C(W, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hc : coe.comp ν = ((pontryaginThomCollapseMap hτ).comp val).comp
      ⟨Subtype.val, continuous_subtypeVal⟩ := by
    ext x
    simp only [ContinuousMap.comp_apply, coe_pontryaginThomCollapseMap, ContinuousMap.coe_mk, val]
    rw [← hq x, ← Prod.mk.eta (p := (e.symm (ι x) : S × V)),
      pontryaginThomCollapse_apply hτ.injective]
    simp [ν, coe]
  -- The straight-line homotopy on `U` from `g` to `ν`, followed by `V → V⁺`, ends at the collapse.
  let F := ((ContinuousMap.Homotopy.refl coe).comp (.affine (g.comp
    ⟨Subtype.val, continuous_subtypeVal⟩) ν)).cast rfl hc
  have hg₁ : MapsTo (coe.comp g) Kᶜ {((0 : V) : OnePoint V)}ᶜ :=
    fun x hx hc ↦ hg₀ hx (OnePoint.coe_injective hc)
  have hc' : MapsTo (pontryaginThomCollapseMap hτ) (range f)ᶜ {((0 : V) : OnePoint V)}ᶜ :=
    fun x hx hc ↦ hx (h.pontryaginThomCollapse_eq_zero_iff.1 (by simpa using hc))
  have e₁ : TopPair.ofSubsetMap (TopCat.ofHom g) hg₀ ≫ onePointThomPairIncl V =
      TopPair.ofSubsetMap (TopCat.ofHom (coe.comp g)) hg₁ :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  -- The collapse as a map of pairs is the map of pairs of the collapse.
  have e₂ := TopPair.hom_ext_of_fst h.pontryaginThomCollapsePairMap
    (h.pontryaginThomCollapsePairMap_fst.trans
      (TopPair.ofSubsetMap_fst (TopCat.ofHom (pontryaginThomCollapseMap hτ)) hc').symm)
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply, e₁,
    e₂, TopPair.excisionMap_comp_ofSubsetMap]
  refine (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_ofSubsetMap_eq_of_homotopy
    (X := TopCat.of W) (Y := TopCat.of (OnePoint V)) hU hK hKU hg₁ (fun _ hx ↦ hc' hx) F
    (fun s x hx ↦ ?_) n) u).symm
  -- Off the core the normal coordinate is nonzero, and `g` is closer to it than it is to `0`.
  have hν : ν x ≠ 0 := fun h0 ↦ hx ⟨(e.symm (ι x) : S × V).1, by
    rw [← h.apply_zero, ← hq x]
    exact congrArg τ (Prod.ext rfl h0.symm)⟩
  obtain ⟨hW', hlt⟩ := hgt _ (e.symm (ι x)).property
  have hlt := hlt hW' hν
  rw [show (⟨τ (e.symm (ι x)), hW'⟩ : W) = x.val from Subtype.ext (hq x)] at hlt
  exact fun h0 ↦ ContinuousMap.Homotopy.affine_apply_ne_zero_of_norm_sub_lt hlt
    (OnePoint.coe_injective h0)

/-- **A function close to the normal coordinate pulls classes back as the collapse does.** Let
`τ` be a framed tube around `f`, with compact `S` and Hausdorff `M`, and let `g : M → V` vanish
only on the core `f(S)` and satisfy `‖g (τ (x, v)) - v‖ < ‖v‖` for `v ≠ 0` near the zero section.
For every class `u` of `(V⁺, V⁺ ∖ 0)`, pulling its restriction to `(V, V ∖ 0)` back along
`g : (M, M ∖ f(S)) → (V, V ∖ 0)` gives the pull-back of `u` along the Pontryagin–Thom collapse
`(M, M ∖ f(S)) → (V⁺, V⁺ ∖ 0)`. -/
theorem singularCohomologyMap_ofSubsetMap_onePointThomPairIncl_of_norm_sub_lt
    (h : IsFramedTube f τ) (g : C(M, V)) (hg₀ : MapsTo g (range f)ᶜ {(0 : V)}ᶜ)
    (hg : ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, q.2 ≠ 0 → ‖g (τ q) - q.2‖ < ‖q.2‖) (n : ℕ)
    (u : (onePointThomPair V).singularCohomology R k N n) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg₀) n
        (TopPair.singularCohomologyMap (onePointThomPairIncl V) n u) =
      TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap n u := by
  -- Restriction to `(M, M ∖ f(S))` along the excision map of `univ` is injective, and there both
  -- sides are the pull-back along `g` restricted to `univ`.
  refine TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset isOpen_univ
    (isCompact_range h.continuous).isClosed (subset_univ _) n ?_
  have hg₁ : MapsTo (g.comp ⟨Subtype.val, continuous_subtypeVal⟩)
      (Subtype.val ⁻¹' range f : Set (univ : Set M))ᶜ {(0 : V)}ᶜ := fun x hx ↦ hg₀ hx
  have e : TopPair.excisionMap (X := TopCat.of M) univ (range f)ᶜ ≫
      TopPair.ofSubsetMap (TopCat.ofHom g) hg₀ =
      TopPair.ofSubsetMap (TopCat.ofHom (g.comp ⟨Subtype.val, continuous_subtypeVal⟩)) hg₁ :=
    TopPair.excisionMap_comp_ofSubsetMap _ _
  rw [h.singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap_of_norm_sub_lt isOpen_univ
    (subset_univ _) _ hg₁ (hg.mono fun q hq _ ↦ hq) n u, ← TopPair.singularCohomologyMap_comp_apply,
    e]

end Normed

section Estimate

variable {V S M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace S]
  [TopologicalSpace M] {f : S → M} {τ : S × V → M}

/-- **A transverse defining function of the core is close to the normal coordinate.** Let `τ` be a
framed tube around `f` and let `G : M → V` vanish on the core. Suppose that near the zero section
`v ↦ G (τ (x, v))` has real derivative `D (x, v)` at `v`, with `D` continuous at the points of the
zero section and equal to the identity there. Then `‖G (τ (x, v)) - v‖ < ‖v‖` for `v ≠ 0` near the
zero section. -/
theorem eventually_norm_sub_lt_of_hasFDerivAt (h : IsFramedTube f τ) {G : M → V}
    (hGf : ∀ x, G (f x) = 0) {D : S × V → V →L[ℝ] V}
    (hGD : ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, HasFDerivAt (fun v ↦ G (τ (q.1, v))) (D q) q.2)
    (hD : ∀ x, ContinuousAt D (x, 0)) (hD₀ : ∀ x, D (x, 0) = ContinuousLinearMap.id ℝ V) :
    ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, q.2 ≠ 0 → ‖G (τ q) - q.2‖ < ‖q.2‖ := by
  filter_upwards [eventually_nhdsSet_norm_sub_sub_le_of_hasFDerivAt (G := fun q ↦ G (τ q)) hGD hD
    (half_pos one_pos)] with q hq hq₀
  rw [h.apply_zero, hGf, sub_zero, hD₀, ContinuousLinearMap.id_apply] at hq
  linarith [norm_pos_iff.2 hq₀]

end Estimate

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
    h.singularCohomologyπ_singularCohomologyMap_pontryaginThomCollapsePairMap]
  exact h.singularCap_pontryaginThomCollapse u o x z hz

end Cap

section ZeroClass

variable {S M : Type} [TopologicalSpace S] [TopologicalSpace M] [CompactSpace S] [T2Space M]
  {f : S → M} {τ : S × ℂ → M}

/-- **The zero class of a function close to the normal coordinate of a framed tube.** Let
`τ : S × ℂ → M` be a framed tube around `f`, with compact `S` and Hausdorff `M`, and let
`g : M → ℂ` vanish only on the core and satisfy `‖g (τ (x, v)) - v‖ < ‖v‖` for `v ≠ 0` near the
zero section, for instance `g ∘ τ = pr₂` there. If a class `u` of `(ℂ⁺, ℂ⁺ ∖ 0)` restricts to the
generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, the zero class of `g` is the
pull-back of `u` along the Pontryagin–Thom collapse of `τ`. -/
theorem zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap (h : IsFramedTube f τ)
    (g : C(M, ℂ)) (hg₀ : ∀ m ∉ range f, g m ≠ 0)
    (hg : ∀ᶠ q in 𝓝ˢ {q : S × ℂ | q.2 = 0}, q.2 ≠ 0 → ‖g (τ q) - q.2‖ < ‖q.2‖)
    (u : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hu : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 u =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    g.zeroClass hg₀ = TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap 2 u := by
  rw [ContinuousMap.zeroClass_def, ← hu]
  exact h.singularCohomologyMap_ofSubsetMap_onePointThomPairIncl_of_norm_sub_lt g
    (g.mapsTo_compl_compl_zero hg₀) hg 2 u

/-- **The zero class of a transverse defining function of the core.** Let `τ : S × ℂ → M` be a
framed tube around `f`, with compact `S` and Hausdorff `M`, and let `g : M → ℂ` vanish exactly on
the core. Suppose that near the zero section `v ↦ g (τ (x, v))` has real derivative `D (x, v)` at
`v`, with `D` continuous at the points of the zero section and equal to the identity there: the
fibres of the tube are framed by the derivative of `g`. If a class `u` of `(ℂ⁺, ℂ⁺ ∖ 0)` restricts
to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, the zero class of `g`
is the pull-back of `u` along the Pontryagin–Thom collapse of `τ`. -/
theorem zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap_of_hasFDerivAt
    (h : IsFramedTube f τ) (g : C(M, ℂ)) (hg₀ : ∀ m ∉ range f, g m ≠ 0) (hgf : ∀ x, g (f x) = 0)
    {D : S × ℂ → ℂ →L[ℝ] ℂ}
    (hgD : ∀ᶠ q in 𝓝ˢ {q : S × ℂ | q.2 = 0}, HasFDerivAt (fun v ↦ g (τ (q.1, v))) (D q) q.2)
    (hD : ∀ x, ContinuousAt D (x, 0)) (hD₀ : ∀ x, D (x, 0) = ContinuousLinearMap.id ℝ ℂ)
    (u : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hu : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 u =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    g.zeroClass hg₀ = TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap 2 u :=
  h.zeroClass_eq_singularCohomologyMap_pontryaginThomCollapsePairMap g hg₀
    (h.eventually_norm_sub_lt_of_hasFDerivAt hgf hgD hD hD₀) u hu

/-- **The zero class of a function defined near the core is the restricted collapse class.** Let
`τ : S × ℂ → M` be a framed tube around `f`, with compact `S` and Hausdorff `M`, let `W` be an open
neighbourhood of the core, and let `g : W → ℂ` vanish only on the core and satisfy
`‖g (τ (x, v)) - v‖ < ‖v‖` for `v ≠ 0` near the zero section, wherever `τ (x, v) ∈ W`. If a class
`θ` of `(ℂ⁺, ℂ⁺ ∖ 0)` restricts to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex
orientation, the zero class of `g` in `H²(W, W ∖ f(S); ℤ)` is the restriction of the pull-back of
`θ` along the Pontryagin–Thom collapse of `τ`. -/
theorem zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap
    (h : IsFramedTube f τ) {W : Set M} (hW : IsOpen W) (hfW : range f ⊆ W) (g : C(W, ℂ))
    (hg₀ : ∀ x ∉ (Subtype.val ⁻¹' range f : Set W), g x ≠ 0)
    (hg : ∀ᶠ q in 𝓝ˢ {q : S × ℂ | q.2 = 0},
      ∀ hq : τ q ∈ W, q.2 ≠ 0 → ‖g ⟨τ q, hq⟩ - q.2‖ < ‖q.2‖)
    (θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    g.zeroClass hg₀ =
      TopPair.singularCohomologyMap (TopPair.excisionMap (X := TopCat.of M) W (range f)ᶜ) 2
        (TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap 2 θ) := by
  rw [ContinuousMap.zeroClass_def, ← hθ]
  exact (h.singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap_of_norm_sub_lt hW hfW g
    (g.mapsTo_compl_compl_zero hg₀) hg 2 θ).symm

/-- **The zero class of a transverse defining function of the core, defined near the core.** Let
`τ : S × ℂ → M` be a framed tube around `f`, with compact `S` and Hausdorff `M`, let `W` be an open
neighbourhood of the core, and let `g : W → ℂ` be the restriction of a function `G : M → ℂ`, with
`g` vanishing only on the core and `G` vanishing on it. Suppose that near the zero section
`v ↦ G (τ (x, v))` has real derivative `D (x, v)` at `v`, with `D` continuous at the points of the
zero section and equal to the identity there. If a class `θ` of `(ℂ⁺, ℂ⁺ ∖ 0)` restricts to the
generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, the zero class of `g` in
`H²(W, W ∖ f(S); ℤ)` is the restriction of the pull-back of `θ` along the Pontryagin–Thom collapse
of `τ`. -/
theorem zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap_of_hasFDerivAt
    (h : IsFramedTube f τ) {W : Set M} (hW : IsOpen W) (hfW : range f ⊆ W) (G : M → ℂ)
    (g : C(W, ℂ)) (hgG : ∀ x, g x = G x)
    (hg₀ : ∀ x ∉ (Subtype.val ⁻¹' range f : Set W), g x ≠ 0) (hGf : ∀ x, G (f x) = 0)
    {D : S × ℂ → ℂ →L[ℝ] ℂ}
    (hGD : ∀ᶠ q in 𝓝ˢ {q : S × ℂ | q.2 = 0}, HasFDerivAt (fun v ↦ G (τ (q.1, v))) (D q) q.2)
    (hD : ∀ x, ContinuousAt D (x, 0)) (hD₀ : ∀ x, D (x, 0) = ContinuousLinearMap.id ℝ ℂ)
    (θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    g.zeroClass hg₀ =
      TopPair.singularCohomologyMap (TopPair.excisionMap (X := TopCat.of M) W (range f)ᶜ) 2
        (TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap 2 θ) :=
  h.zeroClass_eq_singularCohomologyMap_excisionMap_pontryaginThomCollapsePairMap hW hfW g hg₀
    ((h.eventually_norm_sub_lt_of_hasFDerivAt hGf hGD hD hD₀).mono fun q hq hqW hq₀ ↦
      hgG ⟨τ q, hqW⟩ ▸ hq hq₀) θ hθ

end ZeroClass

end IsFramedTube

end TauCeti
