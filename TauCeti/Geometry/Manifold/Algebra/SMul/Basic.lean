/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Smooth translations and diffeomorphisms from group actions

This file packages the action of an element of a group with a `ContMDiffConstSMul` instance as a
self-diffeomorphism. Unlike `Diffeomorph.smul`, this construction does not require a manifold
structure on the acting group or joint smoothness of the action. Smooth multiplication supplies
the required smoothness of individual left and right translations via self-action instances, as does
smooth addition for additive translations, and a jointly `C^n` right action `(x, g) ↦ op g • x`
likewise induces `ContMDiffConstSMul I' n Gᵐᵒᵖ M`.

It also records that pointwise smoothness of the action of an element of finite order passes to
the finite cyclic group it generates, since every element of that group acts by an iterate.

Finally, an action by `C^n` maps stays one after a continuous linear change of the model vector
space, and after restricting the scalars of a boundaryless model. Both operations keep the
charted space, so the quotient atlas of a free, properly discontinuous action
(`MulAction.instChartedSpaceQuotient`) is literally the same atlas for the new model. The quotient
manifold theorem `MulAction.instIsManifoldQuotient` and the local diffeomorphism
`TauCeti.isLocalDiffeomorph_quotientMk` therefore apply to the new model on the same orbit space.
For a linear change of model, Mathlib's `ContinuousLinearEquiv.toTransContinuousLinearEquiv`
is the identity comparison diffeomorphism there. In particular, the quotient of a complex
manifold by an action by biholomorphisms has as underlying real manifold the quotient of the
underlying real manifold.

## Main declarations

* `ContMDiffMul.contMDiffConstSMul`, `ContMDiffMul.contMDiffConstSMul_op`: smooth multiplication
  gives smooth left and right translations.
* `ContMDiff.contMDiffConstSMul_op`: a jointly `C^n` right action `(x, g) ↦ op g • x` gives
  pointwise `C^n` right translations (`ContMDiffConstSMul`).
* `SetLike.contMDiffConstSMul`: a subobject, such as a submonoid, a subgroup or a submodule, of
  a type acting by `C^n` maps also acts by `C^n` maps.
* `Submodule.contMDiffVAdd`: a submodule of a normed space acts on it by `C^n` translations.
* `ContMDiffSMul.contMDiffConstSMul`: a `C^n` action is by `C^n` maps.
* `ContMDiffSMul.contMDiff_smul_const`: the orbit maps `g ↦ g • x` of a `C^n` action are `C^n`.
* `SetLike.contMDiff_subtypeVal_of_contMDiffSMul`: a subobject, such as a submonoid or a subgroup,
  whose left multiplication on the ambient type is a `C^n` action has a `C^n` inclusion.
* `ContMDiffSMul.mdifferentiableAt_smul_const`: the orbit maps of a `C^n` action, with `n ≠ 0`,
  are differentiable.
* `MDifferentiableAt.smul_const_of_const_smul`: the orbit map is differentiable at `g` if it is
  differentiable at the identity and translation by `g` is differentiable at the point.
  The additive version is `MDifferentiableAt.vadd_const_of_const_vadd`.
* `ContMDiffConstSMul.mdifferentiable_const_smul`, `ContMDiffSMul.mdifferentiable_const_smul`: the
  translations `y ↦ g • y` of an action by `C^n` maps, with `n ≠ 0`, are differentiable.
* `MDifferentiableAt.smul_point_of_apply_smul`: differentiability of a map with
  `f (g • y) = r • f y` at `x` gives its differentiability at the moved point `g • x`.
* `MDifferentiableAt.smul_point_of_apply_smul_eq`,
  `MDifferentiableAt.smul_point_of_apply_smul_eq_self`: the same for a map with
  `f (g • y) = φ (f y)`, where `φ` is differentiable at `f x`, and for a map invariant under `g`.
* `ContMDiffConstSMul.mfderiv_const_smul_comp`, `ContMDiffConstSMul.mfderiv_inv_smul_mfderiv_smul`,
  `ContMDiffConstSMul.mfderiv_smul_mfderiv_inv_smul`,
  `ContMDiffConstSMul.injective_mfderiv_const_smul`: the differentials of these translations
  satisfy the chain rule `d(g •) ∘ d(h •) = d((g * h) •)`, the differentials of the translations
  by `g` and `g⁻¹` are inverse to each other, and each of them is injective.
* `ContMDiffSMul.prod_of_smul_eq`: an action on `M × N` through `C^n` maps to types acting by
  `C^n` actions on `M` and on `N`, such as the factorwise action of a product group, is `C^n`.
* `Prod.contMDiffSMul_modelWithCornersSelf`: a factorwise smooth action on a product of normed
  spaces is smooth for the model of the product normed space.
* `ContMDiffSMul.contMDiffOn_comp_smul_symm`: in the coordinates `(w, g) ↦ e (g • e.symm w)` of
  a `C^n` partial homeomorphism `e` with `C^n` inverse, a `C^n` action is jointly `C^n`.
* `ContinuousLinearEquiv.contMDiffConstSMul_transContinuousLinearEquiv_iff`: a linear change of
  the model vector space does not change whether an action is by `C^n` maps.
* `ContMDiffConstSMul.restrictScalars`: an action by maps that are `C^n` for a boundaryless model
  over `𝕜'` is by maps that are `C^n` for its scalar restriction to a smaller field `𝕜`; for
  instance, biholomorphisms are diffeomorphisms.
* `Diffeomorph.constSmul`: the diffeomorphism given by a fixed element of a pointwise-smooth
  group action. It sends the identity element to the identity diffeomorphism and products to
  composites (`Diffeomorph.constSmul_one`, `Diffeomorph.constSmul_mul`).
* `Diffeomorph.constSmul_injective`, `Diffeomorph.infinite_of_faithfulSMul`: for a faithful
  action these diffeomorphisms are distinct, so an infinite group acting faithfully gives
  infinitely many diffeomorphisms.
* `TauCeti.contMDiff_inv_smul`: for a `C^n` action of a Lie group, `(g, x) ↦ g⁻¹ • x` is `C^n`.
* `TauCeti.contMDiff_smul_of_mem_zpowers`: if an element of finite order acts by a `C^n` map, so
  does every element of the cyclic group it generates.
-/

public section

open scoped ContDiff Manifold

/-- Smooth multiplication makes each left translation smooth. -/
@[to_additive /-- Smooth addition makes each left translation smooth. -/]
instance ContMDiffMul.contMDiffConstSMul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [Mul G] [TopologicalSpace G] [ChartedSpace H G]
    {n : ℕ∞ω} [ContMDiffMul I n G] : ContMDiffConstSMul I n G G where
  contMDiff_const_smul _ := contMDiff_mul_left

/-- Smooth multiplication makes each right translation smooth. -/
@[to_additive /-- Smooth addition makes each right translation smooth. -/]
instance ContMDiffMul.contMDiffConstSMul_op {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [Mul G] [TopologicalSpace G] [ChartedSpace H G]
    {n : ℕ∞ω} [ContMDiffMul I n G] : ContMDiffConstSMul I n Gᵐᵒᵖ G where
  contMDiff_const_smul _ := contMDiff_mul_right

/-- A jointly `C^n` right action `(x, g) ↦ MulOpposite.op g • x` acts by `C^n` maps
(`ContMDiffConstSMul`), without requiring a manifold structure on `Gᵐᵒᵖ`. -/
@[to_additive /-- A jointly `C^n` right additive action `(x, g) ↦ AddOpposite.op g +ᵥ x` acts by
`C^n` maps (`ContMDiffConstVAdd`), without requiring a manifold structure on `Gᵃᵒᵖ`. -/]
theorem ContMDiff.contMDiffConstSMul_op {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [SMul Gᵐᵒᵖ M] {n : ℕ∞ω}
    (hsmul : ContMDiff (I'.prod I) I' n fun q : M × G ↦ MulOpposite.op q.2 • q.1) :
    ContMDiffConstSMul I' n Gᵐᵒᵖ M :=
  ⟨fun γ ↦ (hsmul.comp (contMDiff_id.prodMk (contMDiff_const (c := MulOpposite.unop γ)))).congr
    fun _ ↦ by simp⟩

/-- A subobject `s` of a type `G` acting on `M` by `C^n` maps, such as a submonoid, a subgroup or a
submodule of `G`, also acts on `M` by `C^n` maps. -/
@[to_additive /-- A subobject `s` of a type `G` acting additively on `M` by `C^n` maps, such as an
additive submonoid, an additive subgroup or a submodule of `G`, also acts on `M` by `C^n` maps. -/]
instance SetLike.contMDiffConstSMul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G S : Type*} [SetLike S G] [SMul G M]
    [ContMDiffConstSMul I n G M] (s : S) : ContMDiffConstSMul I n s M where
  contMDiff_const_smul g := contMDiff_const_smul (g : G)

/-- A submodule `W` of a normed space `V` acts on `V` by `C^n` translations, for the model `W` of
`W` itself. -/
instance Submodule.contMDiffVAdd {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (W : Submodule 𝕜 V) {n : ℕ∞ω} :
    ContMDiffVAdd 𝓘(𝕜, W) 𝓘(𝕜, V) n W V where
  contMDiff_vadd := (W.subtypeL.contMDiff.comp contMDiff_fst).add contMDiff_snd

/-- A `C^n` action is by `C^n` maps. This has to be a theorem instead of an instance because
`ContMDiffSMul` depends on the model `I` of the acting type, which `ContMDiffConstSMul` doesn't. -/
@[to_additive /-- A `C^n` additive action is by `C^n` maps. This has to be a theorem instead of an
instance because `ContMDiffVAdd` depends on the model `I` of the acting type, which
`ContMDiffConstVAdd` doesn't. -/]
theorem ContMDiffSMul.contMDiffConstSMul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [SMul G M] {n : ℕ∞ω}
    [ContMDiffSMul I I' n G M] : ContMDiffConstSMul I' n G M :=
  ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩

/-- The orbit map `g ↦ g • x` of a `C^n` action is `C^n`. -/
@[to_additive /-- The orbit map `g ↦ g +ᵥ x` of a `C^n` additive action is `C^n`. -/]
theorem ContMDiffSMul.contMDiff_smul_const {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [SMul G M] {n : ℕ∞ω}
    [ContMDiffSMul I I' n G M] (x : M) : ContMDiff I I' n fun g : G ↦ g • x :=
  contMDiff_id.smul contMDiff_const

/-- The inclusion of a subobject `K` of a type `G` with a unit, such as a submonoid or a subgroup,
acting smoothly on `G` by left multiplication is smooth, since it is the action on `1`. -/
@[to_additive /-- The inclusion of a subobject `K` of a type `G` with a zero, such as an additive
submonoid or an additive subgroup, acting smoothly on `G` by left addition is smooth, since it is
the action on `0`. -/]
theorem SetLike.contMDiff_subtypeVal_of_contMDiffSMul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G : Type*} [MulOneClass G] [TopologicalSpace G] [ChartedSpace H G] {n : ℕ∞ω}
    {S : Type*} [SetLike S G] (K : S) [ChartedSpace H' K] [ContMDiffSMul I' I n K G] :
    ContMDiff I' I n (fun h : K ↦ (h : G)) :=
  -- A subobject acts through its coercion, so `h • 1` is `(h : G) * 1` by definition.
  (ContMDiffSMul.contMDiff_smul_const (I := I') (I' := I) (n := n) (G := K) (1 : G)).congr
    fun h ↦ (mul_one (h : G)).symm

/-- The orbit map `g ↦ g • x` of a `C^n` action, with `n ≠ 0`, is differentiable. -/
@[to_additive /-- The orbit map `g ↦ g +ᵥ x` of a `C^n` additive action, with `n ≠ 0`, is
differentiable. -/]
theorem ContMDiffSMul.mdifferentiableAt_smul_const {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [SMul G M] {n : ℕ∞ω}
    [ContMDiffSMul I I' n G M] (hn : n ≠ 0) (x : M) (g : G) :
    MDifferentiableAt I I' (fun h : G ↦ h • x) g :=
  (contMDiff_smul_const (n := n) x).mdifferentiableAt hn

/-- For a group with `C¹` multiplication, the orbit map of `x` is differentiable at `g` if it is
differentiable at the identity and translation by `g` is differentiable at `x`. -/
@[to_additive /-- For an additive group with `C¹` addition, the orbit map of `x` is differentiable
at `g` if it is differentiable at zero and translation by `g` is differentiable at `x`. -/]
theorem MDifferentiableAt.smul_const_of_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [ContMDiffMul I 1 G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {g : G} {x : M} (horbit : MDifferentiableAt I I' (fun k : G ↦ k • x) 1)
    (hsmul : MDifferentiableAt I' I' (fun y : M ↦ g • y) x) :
    MDifferentiableAt I I' (fun k : G ↦ k • x) g := by
  have ho : MDifferentiableAt I I' (fun k : G ↦ k • x) (g⁻¹ * g) := by simpa using horbit
  have ht : MDifferentiableAt I' I' (fun y : M ↦ g • y) ((g⁻¹ * g) • x) := by simpa using hsmul
  simpa only [Function.comp_def, ← mul_smul, mul_inv_cancel_left] using
    ht.comp g (ho.comp g mdifferentiableAt_mul_left)

/-- Each translation `y ↦ g • y` of an action by `C^n` maps, with `n ≠ 0`, is differentiable. -/
@[to_additive /-- Each translation `y ↦ g +ᵥ y` of an additive action by `C^n` maps, with
`n ≠ 0`, is differentiable. -/]
theorem ContMDiffConstSMul.mdifferentiable_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SMul G M] {n : ℕ∞ω}
    [ContMDiffConstSMul I n G M] (hn : n ≠ 0) (g : G) : MDifferentiable I I fun y : M ↦ g • y :=
  (contMDiff_const_smul (I := I) (n := n) g).mdifferentiable hn

/-- Each translation `y ↦ g • y` of a `C^n` action, with `n ≠ 0`, is differentiable. -/
@[to_additive /-- Each translation `y ↦ g +ᵥ y` of a `C^n` additive action, with `n ≠ 0`, is
differentiable. -/]
theorem ContMDiffSMul.mdifferentiable_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [SMul G M] {n : ℕ∞ω}
    [ContMDiffSMul I I' n G M] (hn : n ≠ 0) (g : G) : MDifferentiable I' I' fun y : M ↦ g • y :=
  (ContMDiffSMul.contMDiff_const_smul (I := I) (n := n) g).mdifferentiable hn

/-- **Differentiability transports along a semiconjugacy.** If `f (g • y) = φ (f y)` for every `y`,
where `g` acts by a `C^n` map with `n ≠ 0`, `f` is differentiable at `x`, and `φ` is differentiable
at `f x`, then `f` is differentiable at `g • x`, since `f = φ ∘ f ∘ (g⁻¹ • ·)`. -/
@[to_additive /-- **Differentiability transports along an additive semiconjugacy.** If
`f (g +ᵥ y) = φ (f y)` for every `y`, where `g` acts by a `C^n` map with `n ≠ 0`, `f` is
differentiable at `x`, and `φ` is differentiable at `f x`, then `f` is differentiable at
`g +ᵥ x`. -/]
theorem MDifferentiableAt.smul_point_of_apply_smul_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {Γ : Type*} [Group Γ] [MulAction Γ M] {n : ℕ∞ω} [ContMDiffConstSMul I n Γ M]
    {f : M → N} {φ : N → N} {x : M} (hφ : MDifferentiableAt J J φ (f x))
    (hfx : MDifferentiableAt I J f x) (hn : n ≠ 0) {g : Γ} (hf : ∀ y, f (g • y) = φ (f y)) :
    MDifferentiableAt I J f (g • x) := by
  have hcomp : f = (φ ∘ f) ∘ fun y : M ↦ g⁻¹ • y := funext fun y ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← hf, smul_inv_smul]
  rw [hcomp]
  exact MDifferentiableAt.comp_of_eq (hg := hφ.comp x hfx)
    (hf := (contMDiff_const_smul (I := I) (n := n) g⁻¹).mdifferentiableAt hn)
    (hy := inv_smul_smul g x)

/-- **Differentiability of an invariant map transports along orbits.** If `f (g • y) = f y` for
every `y`, where `g` acts by a `C^n` map with `n ≠ 0`, and `f` is differentiable at `x`, then `f` is
differentiable at `g • x`. This applies to the pullback of a map on the orbit space. -/
@[to_additive /-- **Differentiability of an invariant map transports along additive orbits.** If
`f (g +ᵥ y) = f y` for every `y`, where `g` acts by a `C^n` map with `n ≠ 0`, and `f` is
differentiable at `x`, then `f` is differentiable at `g +ᵥ x`. This applies to the pullback of a map
on the orbit space. -/]
theorem MDifferentiableAt.smul_point_of_apply_smul_eq_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {Γ : Type*} [Group Γ] [MulAction Γ M] {n : ℕ∞ω} [ContMDiffConstSMul I n Γ M]
    {f : M → N} {x : M} (hfx : MDifferentiableAt I J f x) (hn : n ≠ 0) {g : Γ}
    (hf : ∀ y, f (g • y) = f y) : MDifferentiableAt I J f (g • x) :=
  mdifferentiableAt_id.smul_point_of_apply_smul_eq hfx hn hf

/-- **Differentiability transports along equivariance.** If `f (g • y) = r • f y` for every `y`,
where `g` and `r` act by `C^n` maps with `n ≠ 0`, and `f` is differentiable at `x`, then `f` is
differentiable at `g • x`, since `f = (r • ·) ∘ f ∘ (g⁻¹ • ·)`. -/
@[to_additive /-- **Differentiability transports along additive equivariance.** If
`f (g +ᵥ y) = r +ᵥ f y` for every `y`, where `g` and `r` act by `C^n` maps with `n ≠ 0`, and `f`
is differentiable at `x`, then `f` is differentiable at `g +ᵥ x`. -/]
theorem MDifferentiableAt.smul_point_of_apply_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {Γ R : Type*} [Group Γ] [MulAction Γ M] [SMul R N] {n : ℕ∞ω} [ContMDiffConstSMul I n Γ M]
    [ContMDiffConstSMul J n R N] {f : M → N} {x : M} (hfx : MDifferentiableAt I J f x)
    (hn : n ≠ 0) {g : Γ} {r : R} (hf : ∀ y, f (g • y) = r • f y) :
    MDifferentiableAt I J f (g • x) :=
  ((contMDiff_const_smul (I := J) (n := n) r).mdifferentiableAt hn).smul_point_of_apply_smul_eq
    hfx hn hf

/-- **Chain rule for translations.** For an action by `C^n` maps, with `n ≠ 0`, the differential
of the translation by `h` at `x`, followed by that of the translation by `g` at `y = h • x`, is the
differential of the translation by `c = g * h` at `x`. -/
@[to_additive /-- **Chain rule for additive translations.** For an additive action by `C^n` maps,
with `n ≠ 0`, the differential of the translation by `h` at `x`, followed by that of the
translation by `g` at `y = h +ᵥ x`, is the differential of the translation by `c = g + h` at
`x`. -/]
theorem ContMDiffConstSMul.mfderiv_const_smul_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [Monoid G] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    {n : ℕ∞ω} [ContMDiffConstSMul I n G M] (hn : n ≠ 0) (g h : G) (x : M) {y : M}
    (hy : h • x = y) {c : G} (hc : g * h = c) (v : TangentSpace I x) :
    mfderiv I I (fun z : M ↦ g • z) y (mfderiv I I (fun z : M ↦ h • z) x v) =
      mfderiv I I (fun z : M ↦ c • z) x v := by
  subst hc
  have hd := ContMDiffConstSMul.mdifferentiable_const_smul (I := I) (G := G) (M := M) hn
  have hfun : (fun z : M ↦ (g * h) • z) = (fun z ↦ g • z) ∘ fun z ↦ h • z :=
    funext fun z ↦ mul_smul g h z
  rw [hfun]
  exact (mfderiv_comp_apply_of_eq x (hd g y) (hd h x) hy v).symm

/-- For an action of a group by `C^n` maps, with `n ≠ 0`, the differential of the translation by
`g⁻¹` at `y = g • x` inverts the differential of the translation by `g` at `x`. -/
@[to_additive /-- For an additive action of an additive group by `C^n` maps, with `n ≠ 0`, the
differential of the translation by `-g` at `y = g +ᵥ x` inverts the differential of the
translation by `g` at `x`. -/]
theorem ContMDiffConstSMul.mfderiv_inv_smul_mfderiv_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [Group G] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    {n : ℕ∞ω} [ContMDiffConstSMul I n G M] (hn : n ≠ 0) (g : G) (x : M) {y : M}
    (hy : g • x = y) (v : TangentSpace I x) :
    mfderiv I I (fun z : M ↦ g⁻¹ • z) y (mfderiv I I (fun z : M ↦ g • z) x v) = v := by
  rw [mfderiv_const_smul_comp hn g⁻¹ g x hy (inv_mul_cancel g) v]
  have hid : (fun z : M ↦ (1 : G) • z) = id := funext (one_smul G)
  rw [hid, mfderiv_id]
  -- `ContinuousLinearMap.id` is stated in the fibre at `x` but applied in the fibre at `1 • x`;
  -- the two fibres coincide only up to defeq, so `id_apply` closes the goal by `exact`, not `rw`.
  exact ContinuousLinearMap.id_apply v

/-- For an action of a group by `C^n` maps, with `n ≠ 0`, the differential of the translation by
`g` at `x` inverts the differential of the translation by `g⁻¹` at `y = g • x`. -/
@[to_additive /-- For an additive action of an additive group by `C^n` maps, with `n ≠ 0`, the
differential of the translation by `g` at `x` inverts the differential of the translation by `-g`
at `y = g +ᵥ x`. -/]
theorem ContMDiffConstSMul.mfderiv_smul_mfderiv_inv_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [Group G] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    {n : ℕ∞ω} [ContMDiffConstSMul I n G M] (hn : n ≠ 0) (g : G) (x : M) {y : M}
    (hy : g • x = y) (w : TangentSpace I y) :
    mfderiv I I (fun z : M ↦ g • z) x (mfderiv I I (fun z : M ↦ g⁻¹ • z) y w) = w := by
  subst hy
  rw [mfderiv_const_smul_comp hn g g⁻¹ (g • x) (inv_smul_smul g x) (mul_inv_cancel g) w]
  have hid : (fun z : M ↦ (1 : G) • z) = id := funext (one_smul G)
  rw [hid, mfderiv_id]
  -- `ContinuousLinearMap.id` is stated in the fibre at `g • x` but applied in the fibre at
  -- `1 • g • x`; these fibres coincide only up to defeq, so `id_apply` closes it by `exact`.
  exact ContinuousLinearMap.id_apply w

/-- For an action of a group by `C^n` maps, with `n ≠ 0`, the differential of each translation is
injective. -/
@[to_additive /-- For an additive action of an additive group by `C^n` maps, with `n ≠ 0`, the
differential of each translation is injective. -/]
theorem ContMDiffConstSMul.injective_mfderiv_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [Group G] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    {n : ℕ∞ω} [ContMDiffConstSMul I n G M] (hn : n ≠ 0) (g : G) (x : M) :
    Function.Injective (mfderiv I I (fun y : M ↦ g • y) x) :=
  Function.LeftInverse.injective (mfderiv_inv_smul_mfderiv_smul hn g x rfl)

/-- **Factorwise actions on products.** Let `K` act on `M × N` through `C^n` maps `φ : K → G` and
`ψ : K → G'` into types acting by `C^n` actions on `M` and on `N`,
`k • (x, y) = (φ k • x, ψ k • y)`. Then the action of `K` is `C^n`. For instance, `G × G'` acting
factorwise on `M × N`, with `φ` and `ψ` the two projections. -/
@[to_additive prod_of_vadd_eq
/-- **Factorwise additive actions on products.** Let `K` act additively on `M × N` through `C^n`
maps `φ : K → G` and `ψ : K → G'` into types acting additively by `C^n` actions on `M` and on `N`,
`k +ᵥ (x, y) = (φ k +ᵥ x, ψ k +ᵥ y)`. Then the additive action of `K` is `C^n`. -/]
theorem ContMDiffSMul.prod_of_smul_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners 𝕜 F HF}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {HF' : Type*} [TopologicalSpace HF'] {IF' : ModelWithCorners 𝕜 F' HF'}
    {EK : Type*} [NormedAddCommGroup EK] [NormedSpace 𝕜 EK]
    {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners 𝕜 EK HK}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace HF G']
    {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace HF' N]
    [SMul G M] [SMul G' N] [SMul K (M × N)] {n : ℕ∞ω}
    [ContMDiffSMul I I' n G M] [ContMDiffSMul IF IF' n G' N] {φ : K → G} {ψ : K → G'}
    (hφ : ContMDiff IK I n φ) (hψ : ContMDiff IK IF n ψ)
    (hsmul : ∀ (k : K) (p : M × N), k • p = (φ k • p.1, ψ k • p.2)) :
    ContMDiffSMul IK (I'.prod IF') n K (M × N) where
  contMDiff_smul := by
    simp only [hsmul]
    exact ((hφ.comp contMDiff_fst).smul (contMDiff_fst.comp contMDiff_snd)).prodMk
      ((hψ.comp contMDiff_fst).smul (contMDiff_snd.comp contMDiff_snd))

/-- A type acting smoothly on two normed spaces acts smoothly, factorwise, on their product, for
the model `𝓘(𝕜, A × B)` of the product normed space rather than the product model
`𝓘(𝕜, A).prod 𝓘(𝕜, B)` of `ContMDiffSMul.prod_of_smul_eq`. Constructions taking a normed space
with a smooth linear action, such as associated bundles, then apply to products. -/
instance Prod.contMDiffSMul_modelWithCornersSelf {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {HK : Type*} [TopologicalSpace HK] {J : ModelWithCorners 𝕜 F HK}
    {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B] [SMul K A] [SMul K B] {n : ℕ∞ω}
    [ContMDiffSMul J 𝓘(𝕜, A) n K A] [ContMDiffSMul J 𝓘(𝕜, B) n K B] :
    ContMDiffSMul J 𝓘(𝕜, A × B) n K (A × B) where
  contMDiff_smul :=
    ((ContMDiffSMul.contMDiff_smul (I := J) (I' := 𝓘(𝕜, A))).comp
      (contMDiff_fst.prodMk (contDiff_fst.contMDiff.comp contMDiff_snd))).prodMk_space
    ((ContMDiffSMul.contMDiff_smul (I := J) (I' := 𝓘(𝕜, B))).comp
      (contMDiff_fst.prodMk (contDiff_snd.contMDiff.comp contMDiff_snd)))

/-- In the coordinates of a `C^n` partial homeomorphism `e` with `C^n` inverse, a `C^n` action is
the jointly `C^n` map `(w, g) ↦ e (g • e.symm w)` on the set of pairs for which it is defined.
That set is open (`OpenPartialHomeomorph.isOpen_setOf_mem_target_smul_symm_mem_source`). -/
@[to_additive /-- In the coordinates of a `C^n` partial homeomorphism `e` with `C^n` inverse, a
`C^n` additive action is the jointly `C^n` map `(w, g) ↦ e (g +ᵥ e.symm w)` on the set of pairs
for which it is defined. -/]
theorem ContMDiffSMul.contMDiffOn_comp_smul_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [SMul G M] {n : ℕ∞ω}
    [ContMDiffSMul I I' n G M] {e : OpenPartialHomeomorph M F}
    (he : ContMDiffOn I' 𝓘(𝕜, F) n e e.source) (hes : ContMDiffOn 𝓘(𝕜, F) I' n e.symm e.target) :
    ContMDiffOn (𝓘(𝕜, F).prod I) 𝓘(𝕜, F) n (fun p : F × G ↦ e (p.2 • e.symm p.1))
      {p : F × G | p.1 ∈ e.target ∧ p.2 • e.symm p.1 ∈ e.source} := by
  have hj : ContMDiffOn (𝓘(𝕜, F).prod I) (I.prod I') n (fun p : F × G ↦ (p.2, e.symm p.1))
      {p : F × G | p.1 ∈ e.target ∧ p.2 • e.symm p.1 ∈ e.source} :=
    contMDiffOn_snd.prodMk (hes.comp contMDiffOn_fst fun p hp ↦ hp.1)
  exact he.comp ((contMDiff_smul (I := I) (I' := I') (n := n)).comp_contMDiffOn hj)
    fun p hp ↦ hp.2

/-! ### Changes of model -/

namespace ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SMul G M] {n : ℕ∞ω}

/-- Changing the vector-space coordinates of the model by a continuous linear equivalence does not
change whether a type acts by `C^n` maps. The charted space is unchanged. -/
@[to_additive (attr := simp) /-- Changing the vector-space coordinates of the model by a
continuous linear equivalence does not change whether a type acts additively by `C^n` maps. The
charted space is unchanged. -/]
theorem contMDiffConstSMul_transContinuousLinearEquiv_iff (e : E ≃L[𝕜] F) :
    ContMDiffConstSMul (I.transContinuousLinearEquiv e) n G M ↔ ContMDiffConstSMul I n G M :=
  ⟨fun h ↦ ⟨fun g ↦ by simpa using h.contMDiff_const_smul g⟩,
    fun h ↦ ⟨fun g ↦ by simpa using h.contMDiff_const_smul g⟩⟩

/-- An action by `C^n` maps remains an action by `C^n` maps after a linear change of the model
vector space, so that quotients by it inherit the transported model. -/
@[to_additive /-- An additive action by `C^n` maps remains an additive action by `C^n` maps after
a linear change of the model vector space. -/]
instance instContMDiffConstSMulTransContinuousLinearEquiv [ContMDiffConstSMul I n G M]
    (e : E ≃L[𝕜] F) : ContMDiffConstSMul (I.transContinuousLinearEquiv e) n G M :=
  (contMDiffConstSMul_transContinuousLinearEquiv_iff e).2 ‹_›

end ContinuousLinearEquiv

namespace ContMDiffConstSMul

variable (𝕜 : Type*) {𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜' E H}
  [I.Boundaryless] {G M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SMul G M] {n : ℕ∞ω}

/-- An action by maps which are `C^n` for a boundaryless model `I` over `𝕜'` is an action by maps
which are `C^n` for its scalar restriction `I.restrictScalars 𝕜` to the smaller field `𝕜`, for the
same charts. For instance, an action by biholomorphisms of a complex manifold is an action by
diffeomorphisms of the underlying real manifold; for the self-model `𝓘(𝕜', E)`, the restricted
model is `𝓘(𝕜, E)` (`modelWithCornersSelf_restrictScalars`). -/
@[to_additive (dont_translate := 𝕜 𝕜') /-- An additive action by maps which are `C^n` for a
boundaryless model `I` over `𝕜'` is an additive action by maps which are `C^n` for its scalar
restriction `I.restrictScalars 𝕜` to the smaller field `𝕜`, for the same charts. -/]
theorem restrictScalars (h : ContMDiffConstSMul I n G M) :
    ContMDiffConstSMul (I.restrictScalars 𝕜) n G M :=
  ⟨fun g ↦ (h.contMDiff_const_smul g).restrictScalars 𝕜⟩

end ContMDiffConstSMul

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Group G] [MulAction G M] {n : ℕ∞ω} [ContMDiffConstSMul I n G M] (g : G)

variable (I n) in
/-- The diffeomorphism given by a fixed element of a pointwise `Cⁿ` group action. Its inverse is
scalar multiplication by the inverse group element. -/
-- The body is exposed: fibre maps `E (g⁻¹ • x) → E x` of a group action on a bundle are only maps
-- from the fibre at the inverse of this diffeomorphism when its value at `x` reduces to `g⁻¹ • x`.
@[expose, to_additive
/-- The diffeomorphism given by a fixed element of a pointwise `Cⁿ` additive group action. Its
inverse is addition by the negated group element. -/]
def constSmul : M ≃ₘ^n⟮I, I⟯ M where
  toEquiv := MulAction.toPerm g
  contMDiff_toFun := contMDiff_const_smul g
  contMDiff_invFun := contMDiff_const_smul g⁻¹

/-- Evaluating the diffeomorphism associated to a fixed group element agrees with its action. -/
@[to_additive (attr := simp)
  /-- Evaluating the diffeomorphism associated to a fixed additive-group element agrees with its
  action. -/]
lemma constSmul_apply (x : M) : constSmul I n g x = g • x := (rfl)

/-- The inverse of the diffeomorphism associated to a fixed group element acts by its inverse. -/
@[to_additive (attr := simp)
  /-- The inverse of the diffeomorphism associated to a fixed additive-group element acts by its
  negation. -/]
lemma constSmul_symm_apply (x : M) : (constSmul I n g).symm x = g⁻¹ • x := (rfl)

/-- The diffeomorphism associated to a fixed group element is the function `x ↦ g • x`. -/
@[to_additive
  /-- The diffeomorphism associated to a fixed additive-group element is the function
  `x ↦ g +ᵥ x`. -/]
lemma coe_constSmul : ⇑(constSmul I n g : M ≃ₘ^n⟮I, I⟯ M) = fun x ↦ g • x := (rfl)

/-- The inverse of the diffeomorphism associated to a fixed group element is the function
`x ↦ g⁻¹ • x`. -/
@[to_additive
  /-- The inverse of the diffeomorphism associated to a fixed additive-group element is the
  function `x ↦ -g +ᵥ x`. -/]
lemma coe_constSmul_symm :
    ⇑(constSmul I n g : M ≃ₘ^n⟮I, I⟯ M).symm = fun x ↦ g⁻¹ • x := (rfl)

/-- Taking the inverse of a fixed-action diffeomorphism inverts the acting group element. -/
@[to_additive
  /-- Taking the inverse of a fixed-action diffeomorphism negates the acting additive-group
  element. -/]
lemma constSmul_symm :
    (constSmul I n g : M ≃ₘ^n⟮I, I⟯ M).symm = constSmul I n g⁻¹ :=
  Diffeomorph.ext fun x ↦ by
    rw [constSmul_symm_apply, constSmul_apply]

/-- The identity element acts by the identity diffeomorphism. -/
@[to_additive (attr := simp)
  /-- The zero element acts by the identity diffeomorphism. -/]
lemma constSmul_one : constSmul I n (1 : G) = Diffeomorph.refl I M n :=
  Diffeomorph.ext fun x ↦ one_smul G x

/-- The diffeomorphism of a product of group elements is the composite of their diffeomorphisms,
the right-hand factor acting first. -/
@[to_additive
  /-- The diffeomorphism of a sum of additive-group elements is the composite of their
  diffeomorphisms, the right-hand summand acting first. -/]
lemma constSmul_mul (h : G) :
    constSmul I n (g * h) = (constSmul I n h).trans (constSmul I n g : M ≃ₘ^n⟮I, I⟯ M) :=
  Diffeomorph.ext fun x ↦ mul_smul g h x

/-- Distinct elements of a group acting faithfully give distinct diffeomorphisms. -/
@[to_additive
  /-- Distinct elements of an additive group acting faithfully give distinct diffeomorphisms. -/]
theorem constSmul_injective [FaithfulSMul G M] :
    Function.Injective (constSmul I n : G → M ≃ₘ^n⟮I, I⟯ M) :=
  fun _ _ h ↦ eq_of_smul_eq_smul fun x ↦ DFunLike.congr_fun h x

/-- An infinite group acting faithfully by `C^n` maps gives infinitely many `C^n`
self-diffeomorphisms. -/
@[to_additive /-- An infinite additive group acting faithfully by `C^n` maps gives infinitely many
`C^n` self-diffeomorphisms; for instance the translations of an infinite additive Lie group. -/]
theorem infinite_of_faithfulSMul [Infinite G] [FaithfulSMul G M] : Infinite (M ≃ₘ^n⟮I, I⟯ M) :=
  Infinite.of_injective _ (constSmul_injective (I := I) (n := n) (G := G))

end Diffeomorph

namespace TauCeti

/-- For a `C^n` action of a Lie group, `(g, x) ↦ g⁻¹ • x` is `C^n`. -/
theorem contMDiff_inv_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [TopologicalSpace HG]
    (IG : ModelWithCorners 𝕜 EG HG) {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) {G M : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace HG G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M] [LieGroup IG n G] [ContMDiffSMul IG I n G M] :
    ContMDiff (IG.prod I) I n fun p : G × M ↦ p.1⁻¹ • p.2 :=
  ((contMDiff_inv IG n).comp contMDiff_fst).smul contMDiff_snd

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [Group G] [MulAction G M]

/-- If `g` has finite order and acts by a `C^n` map, so does every element of the cyclic group
generated by `g`: it acts by an iterate of the action of `g`. -/
theorem contMDiff_smul_of_mem_zpowers {n : ℕ∞ω} {g : G} (hg : IsOfFinOrder g)
    (hsmooth : ContMDiff I I n fun x : M ↦ g • x) {k : G} (hk : k ∈ Subgroup.zpowers g) :
    ContMDiff I I n fun x : M ↦ k • x := by
  obtain ⟨m, rfl⟩ := hg.mem_powers_iff_mem_zpowers.mpr hk
  simpa [smul_iterate] using hsmooth.iterate m

end TauCeti
