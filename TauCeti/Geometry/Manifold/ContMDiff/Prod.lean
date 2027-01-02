/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth maps from products

Mathlib equips a product of model vector spaces both with the product of their self-models and
with the self-model of the product. This file provides the `C^n` bridge between those
definitionally distinct presentations.

These bridges are useful when transporting `C^n` and `C^n`-on-a-set statements between product
chart coordinates and the self-model of the product model space.

The file also records a tube lemma: a map from a product which is `C^n` at every point of a
compact slice `{x} × K` is `C^n` on a product of open neighbourhoods of `x` and of `K`. For a family
`f : N → M → M` of self-maps, read as the map `(p, x) ↦ f p x` from `N × M`, joint smoothness along
a slice `{p₀} × M` passes to the iterates `p ↦ (f p)^[k]`, since the orbits of `f p₀` stay in that
slice.

## Main results

* `contMDiff_prod_modelWithCornersSelf_iff`: a map from a product of model vector spaces is `C^n`
  for the product of the self-models if and only if it is `C^n` for the self-model of the product.
* `contMDiffOn_prod_modelWithCornersSelf_iff`, `contMDiffAt_prod_modelWithCornersSelf_iff`: the
  same bridge for `C^n` maps on a set and at a point.
* `ContMDiffAt.contMDiffAt_prod_fst_slice`, `ContMDiffAt.contMDiffAt_prod_snd_slice`: fixing
  one of the last two factors of a three-factor product preserves joint regularity.
* `ContMDiffAt.differentiableAt_slice_fst`: a jointly differentiable family is differentiable
  in its scalar variable at a fixed manifold parameter.
* `ContMDiffAt.hasDerivAt_deriv_slice_snd`: a function on `M × 𝕜` which is jointly
  differentiable at a point is differentiable in its scalar variable there.
* `ContMDiffAt.mdifferentiableAt_slice_right`, `ContMDiffAt.mdifferentiableAt_slice_left`: a
  jointly `C^n` family of maps, `n ≠ 0`, has differentiable slices in each variable.
* `ContMDiffAt.contMDiffAt_prod_prod_slice_right`: fixing the first factor of a product
  `(N × N') × M` of manifolds preserves joint regularity in the other two.
* `TauCeti.contMDiff_prod_prod_modelWithCornersSelf_iff`,
  `TauCeti.contMDiffOn_prod_prod_modelWithCornersSelf_iff`,
  `TauCeti.contMDiffAt_prod_prod_modelWithCornersSelf_iff`: the same bridge on the left factor of
  a product `(E₁ × E₂) × N₃` with an arbitrary manifold `N₃`.
* `TauCeti.exists_isOpen_prod_contMDiffOn`: the tube lemma for maps from a product which are
  `C^n` along a compact slice.
* `TauCeti.contMDiffAt_uncurry_iterate`: the iterates of a family of self-maps which is jointly
  `C^n` along a slice `{p₀} × M` are jointly `C^n` along it.
* `TauCeti.contMDiffAt_uncurry_of_eventually_const_off`: joint regularity along a slice extends
  off a closed set where nearby members of the family are constant.
* `TauCeti.eventually_mdifferentiableAt_slice`: a jointly `C¹` family along a compact slice
  has differentiable slices uniformly on that compact set for all nearby parameters.
* `TauCeti.eventually_mdifferentiableAt_family`: a family `Φ : P → M → N` which is jointly `C^n`,
  `n ≠ 0`, at `(p₀, x)` has `Φ p` differentiable at `x` for all `p` near `p₀`.
* `TauCeti.eventually_mdifferentiableAt_mem_extChartAt_source`: a family `F : E₁ → E₂ → M` which
  is jointly `C^n`, `n ≠ 0`, at `z₀`, with `F z₀.1 z₀.2` in an extended chart source, has
  differentiable slices `F z.1` at `z.2` with values in that source for all `z` near `z₀`.
* `TauCeti.eventually_eventually_mdifferentiableAt_mem_extChartAt_source`: the curried form of
  the previous statement, for `x` near `z₀.1` and then `y` near `z₀.2`.
* `TauCeti.contMDiff_prodMap_id_prodMap_equivRealProdCLM_symm`: reading the complex factor of
  `P × ℂ × V` in real coordinates is `C^n` from the self-model of `P × (ℝ × ℝ) × V`.
* `TauCeti.contMDiff_prodMk_equivRealProdCLM_symm`: the same on `(P × (ℝ × ℝ)) × M` for a
  manifold `M`, with the factors regrouped as `P × (ℂ × M)`.
* `TauCeti.contMDiff_uncurry_const_mul_comp_const_mul`: `(t, x) ↦ ε * H (ε * t) x` is `C^n`
  when `H` is.

-/

public section

open Set Filter
open scoped ContDiff Manifold Topology

variable {𝕜 E₁ E₂ E' H' M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H' M]
  {n : WithTop ℕ∞} {f : E₁ × E₂ → M} {s : Set (E₁ × E₂)}

/-- A map from a product of model vector spaces is `C^n` for the product of the self-models if and
only if it is `C^n` for the self-model of the product. -/
theorem contMDiff_prod_modelWithCornersSelf_iff :
    ContMDiff (𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)) I' n f ↔
      ContMDiff 𝓘(𝕜, E₁ × E₂) I' n f := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- A map from a product of model vector spaces is `C^n` on a set for the product of the
self-models if and only if it is `C^n` on that set for the self-model of the product. -/
theorem contMDiffOn_prod_modelWithCornersSelf_iff :
    ContMDiffOn (𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)) I' n f s ↔
      ContMDiffOn 𝓘(𝕜, E₁ × E₂) I' n f s := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- A map from a product of model vector spaces is `C^n` at a point for the product of the
self-models if and only if it is `C^n` at that point for the self-model of the product. -/
theorem contMDiffAt_prod_modelWithCornersSelf_iff {x : E₁ × E₂} :
    ContMDiffAt (𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)) I' n f x ↔
      ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n f x := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

section Slices

variable {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]

/-- Fixing the last factor of a three-factor family preserves joint regularity in
its first two factors. -/
theorem ContMDiffAt.contMDiffAt_prod_fst_slice {f : E₁ → E₂ × E₃ → M}
    {q : E₁} {z : E₂ × E₃}
    (hf : ContMDiffAt 𝓘(𝕜, E₁ × (E₂ × E₃)) I' n (Function.uncurry f) (q, z)) :
    ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun p : E₁ × E₂ ↦ f p.1 (p.2, z.2)) (q, z.1) :=
  hf.comp (q, z.1) (contMDiff_iff_contDiff.mpr (by fun_prop :
    ContDiff 𝕜 n (fun p : E₁ × E₂ ↦ (p.1, (p.2, z.2))))).contMDiffAt

/-- Fixing the middle factor of a three-factor family preserves joint regularity in
its first and last factors. -/
theorem ContMDiffAt.contMDiffAt_prod_snd_slice {f : E₁ → E₂ × E₃ → M}
    {q : E₁} {z : E₂ × E₃}
    (hf : ContMDiffAt 𝓘(𝕜, E₁ × (E₂ × E₃)) I' n (Function.uncurry f) (q, z)) :
    ContMDiffAt 𝓘(𝕜, E₁ × E₃) I' n (fun p : E₁ × E₃ ↦ f p.1 (z.1, p.2)) (q, z.2) :=
  hf.comp (q, z.2) (contMDiff_iff_contDiff.mpr (by fun_prop :
    ContDiff 𝕜 n (fun p : E₁ × E₃ ↦ (p.1, (z.1, p.2))))).contMDiffAt

end Slices

/-- A jointly differentiable family is differentiable in the scalar variable at a fixed
manifold parameter. -/
theorem ContMDiffAt.differentiableAt_slice_fst
    {u : 𝕜 → M → E₂} {t : 𝕜} {x : M} {k : ℕ∞ω}
    (hu : ContMDiffAt (𝓘(𝕜).prod I') 𝓘(𝕜, E₂) k (Function.uncurry u) (t, x))
    (hk : k ≠ 0) :
    DifferentiableAt 𝕜 (fun s ↦ u s x) t :=
  (hu.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt hk

/-- The slice `t ↦ F (x, t)` of a function on `M × 𝕜` which is `C^k`, `k ≠ 0`, at `(x, t)` is
differentiable at `t`. -/
theorem ContMDiffAt.hasDerivAt_deriv_slice_snd {F : M × 𝕜 → E₂} {k : ℕ∞ω} {x : M} {t : 𝕜}
    (hF : ContMDiffAt (I'.prod 𝓘(𝕜)) 𝓘(𝕜, E₂) k F (x, t)) (hk : k ≠ 0) :
    HasDerivAt (fun s ↦ F (x, s)) (deriv (fun s ↦ F (x, s)) t) t :=
  ((hF.comp t (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.differentiableAt
    hk).hasDerivAt

/-- A family `F` of maps which is jointly `C^n`, `n ≠ 0`, at `(x, y)` has its slice `F x`
differentiable at `y`. -/
theorem ContMDiffAt.mdifferentiableAt_slice_right {F : E₁ → E₂ → M} {x : E₁} {y : E₂}
    (hF : ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun z : E₁ × E₂ ↦ F z.1 z.2) (x, y)) (hn : n ≠ 0) :
    MDifferentiableAt 𝓘(𝕜, E₂) I' (F x) y :=
  (hF.comp y (contDiff_prodMk_right x).contMDiff.contMDiffAt).mdifferentiableAt hn

/-- A family `F` of maps which is jointly `C^n`, `n ≠ 0`, at `(x, y)` has its slice
`fun u ↦ F u y` differentiable at `x`. -/
theorem ContMDiffAt.mdifferentiableAt_slice_left {F : E₁ → E₂ → M} {x : E₁} {y : E₂}
    (hF : ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun z : E₁ × E₂ ↦ F z.1 z.2) (x, y)) (hn : n ≠ 0) :
    MDifferentiableAt 𝓘(𝕜, E₁) I' (fun u ↦ F u y) x :=
  (hF.comp x (contDiff_prodMk_left y).contMDiff.contMDiffAt).mdifferentiableAt hn

/-- If a map `f` from a product `(N × N') × M` of manifolds is `C^n` at `((p, z), x)`, then its
slice `(z, x) ↦ f ((p, z), x)` at the fixed first factor `p` is `C^n` at `(z, x)`. -/
theorem ContMDiffAt.contMDiffAt_prod_prod_slice_right
    {E₃ H₃ N : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] [TopologicalSpace H₃]
    {I₃ : ModelWithCorners 𝕜 E₃ H₃} [TopologicalSpace N] [ChartedSpace H₃ N]
    {E₄ H₄ N' : Type*} [NormedAddCommGroup E₄] [NormedSpace 𝕜 E₄] [TopologicalSpace H₄]
    {I₄ : ModelWithCorners 𝕜 E₄ H₄} [TopologicalSpace N'] [ChartedSpace H₄ N']
    {E₅ H₅ X : Type*} [NormedAddCommGroup E₅] [NormedSpace 𝕜 E₅] [TopologicalSpace H₅]
    {I₅ : ModelWithCorners 𝕜 E₅ H₅} [TopologicalSpace X] [ChartedSpace H₅ X]
    {f : (N × N') × M → X} {p : N} {z : N'} {x : M}
    (hf : ContMDiffAt ((I₃.prod I₄).prod I') I₅ n f ((p, z), x)) :
    ContMDiffAt (I₄.prod I') I₅ n (fun r : N' × M ↦ f ((p, r.1), r.2)) (z, x) :=
  hf.comp (z, x) ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd).contMDiffAt

namespace TauCeti

/-- Joint regularity along a parameter slice extends off a closed set when the
family is constant there for all nearby parameters. -/
theorem contMDiffAt_uncurry_of_eventually_const_off
    {E₀ H₀ P : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners 𝕜 E₀ H₀}
    [TopologicalSpace P] [ChartedSpace H₀ P]
    {F : P → M → E₂} {p₀ : P} {K : Set M} {c : E₂}
    (hK : IsClosed K) (hconst : ∀ᶠ p in 𝓝 p₀, ∀ x ∉ K, F p x = c)
    (hF : ∀ x ∈ K, ContMDiffAt (I₀.prod I') 𝓘(𝕜, E₂) n (Function.uncurry F) (p₀, x))
    (x : M) : ContMDiffAt (I₀.prod I') 𝓘(𝕜, E₂) n (Function.uncurry F) (p₀, x) := by
  by_cases hx : x ∈ K
  · exact hF x hx
  · refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    rw [nhds_prod_eq]
    exact (hconst.prod_mk (hK.isOpen_compl.mem_nhds hx)).mono fun p hp ↦ hp.1 _ hp.2

section NestedProd

variable {E₃ H₃ N₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] [TopologicalSpace H₃]
  {J₃ : ModelWithCorners 𝕜 E₃ H₃} [TopologicalSpace N₃] [ChartedSpace H₃ N₃]
  {g : (E₁ × E₂) × N₃ → M} {t : Set ((E₁ × E₂) × N₃)}

/-- A map from a product `(E₁ × E₂) × N₃`, whose left factor is a product of model vector spaces,
is `C^n` for the product of the self-models on the left factor if and only if it is `C^n` for the
self-model of `E₁ × E₂` on the left factor. -/
theorem contMDiff_prod_prod_modelWithCornersSelf_iff :
    ContMDiff ((𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)).prod J₃) I' n g ↔
      ContMDiff (𝓘(𝕜, E₁ × E₂).prod J₃) I' n g := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- The bridge `contMDiff_prod_prod_modelWithCornersSelf_iff` for `C^n` maps on a set. -/
theorem contMDiffOn_prod_prod_modelWithCornersSelf_iff :
    ContMDiffOn ((𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)).prod J₃) I' n g t ↔
      ContMDiffOn (𝓘(𝕜, E₁ × E₂).prod J₃) I' n g t := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- The bridge `contMDiff_prod_prod_modelWithCornersSelf_iff` for `C^n` maps at a point. -/
theorem contMDiffAt_prod_prod_modelWithCornersSelf_iff {x : (E₁ × E₂) × N₃} :
    ContMDiffAt ((𝓘(𝕜, E₁).prod 𝓘(𝕜, E₂)).prod J₃) I' n g x ↔
      ContMDiffAt (𝓘(𝕜, E₁ × E₂).prod J₃) I' n g x := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

end NestedProd

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H' (X × Y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- **The tube lemma for `C^n` maps from a product.** If `f : X × Y → N` is `C^n` at every point
of `{x} × K` with `K` compact and `n ≠ ∞`, then `f` is `C^n` on `U ×ˢ V` for some open
neighbourhoods `U` of `x` and `V` of `K`. -/
theorem exists_isOpen_prod_contMDiffOn [IsManifold I' n (X × Y)] [IsManifold J n N]
    {f : X × Y → N} {x : X} {K : Set Y} (hK : IsCompact K) (hn : n ≠ ∞)
    (hf : ∀ y ∈ K, ContMDiffAt I' J n f (x, y)) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ K ⊆ V ∧ ContMDiffOn I' J n f (U ×ˢ V) := by
  have hsub : {x} ×ˢ K ⊆ {z | ContMDiffAt I' J n f z} := by
    rintro ⟨x', y⟩ ⟨hx', hy⟩
    rw [mem_singleton_iff] at hx'
    subst hx'
    exact hf y hy
  obtain ⟨U, V, hUo, hVo, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK (isOpen_setOfPred_contMDiffAt hn) hsub
  exact ⟨U, V, hUo, hVo, hU (mem_singleton x), hV, fun z hz ↦ (hUV hz).contMDiffWithinAt⟩

/-- A jointly `C^n` family along a compact slice has `C^n` nearby slices at every point of
the compact set when `n ≠ ∞`. -/
theorem eventually_contMDiffAt_slice [IsManifold I' n M]
    {F : E₁ → E₂ → M} {x : E₁} {K : Set E₂} (hK : IsCompact K)
    (hn : n ≠ ∞)
    (hF : ∀ y ∈ K,
      ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun z : E₁ × E₂ ↦ F z.1 z.2) (x, y)) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ K, ContMDiffAt 𝓘(𝕜, E₂) I' n (F u) y := by
  obtain ⟨U, O, hUo, hOo, hxU, hO, hFUO⟩ :=
    exists_isOpen_prod_contMDiffOn hK hn hF
  filter_upwards [hUo.mem_nhds hxU] with u hu y hy
  have hpt : ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n
      (fun z : E₁ × E₂ ↦ F z.1 z.2) (u, y) :=
    hFUO.contMDiffAt ((hUo.prod hOo).mem_nhds ⟨hu, hO hy⟩)
  exact hpt.comp y (contDiff_prodMk_right u).contMDiff.contMDiffAt

/-- A jointly `C¹` family along a compact slice has differentiable nearby slices,
uniformly at every point of the compact set. -/
theorem eventually_mdifferentiableAt_slice [IsManifold I' 1 M]
    {F : E₁ → E₂ → M} {x : E₁} {K : Set E₂} (hK : IsCompact K)
    (hF : ∀ y ∈ K,
      ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' 1 (fun z : E₁ × E₂ ↦ F z.1 z.2) (x, y)) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ K, MDifferentiableAt 𝓘(𝕜, E₂) I' (F u) y := by
  filter_upwards [eventually_contMDiffAt_slice hK (by simp) hF] with u hu y hy
  exact (hu y hy).mdifferentiableAt one_ne_zero

/-- If a family `Φ : P → M → N` is jointly `C^n` at `(p₀, x)` with `n ≠ 0`, then for every `p`
near `p₀` the map `Φ p` is differentiable at `x`. -/
theorem eventually_mdifferentiableAt_family {EP HP P : Type*} [NormedAddCommGroup EP]
    [NormedSpace 𝕜 EP] [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P]
    [ChartedSpace HP P] [IsManifold IP 1 P] [IsManifold I' 1 M] [IsManifold J 1 N]
    {Φ : P → M → N} {p₀ : P} {x : M}
    (hΦ : ContMDiffAt (IP.prod I') J n (Function.uncurry Φ) (p₀, x)) (hn : n ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, MDifferentiableAt I' J (Φ p) x := by
  have hcont : ContinuousAt (fun p : P ↦ (p, x)) p₀ := by fun_prop
  filter_upwards [hcont.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
    (hΦ.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)))] with p hp
  exact hp.curry_right.mdifferentiableAt one_ne_zero

/-- If a family `F : E₁ → E₂ → M` is jointly `C^n` at `z₀` with `n ≠ 0`, and `F z₀.1 z₀.2` lies in
the source of an extended chart, then for every `z` near `z₀` the slice `F z.1` is differentiable
at `z.2` and `F z.1 z.2` lies in that source. -/
theorem eventually_mdifferentiableAt_mem_extChartAt_source [IsManifold I' 1 M]
    {F : E₁ → E₂ → M} {z₀ : E₁ × E₂} {x₀ : M}
    (hF : ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun z : E₁ × E₂ ↦ F z.1 z.2) z₀) (hn : n ≠ 0)
    (hsrc : F z₀.1 z₀.2 ∈ (extChartAt I' x₀).source) :
    ∀ᶠ z in 𝓝 z₀,
      MDifferentiableAt 𝓘(𝕜, E₂) I' (F z.1) z.2 ∧ F z.1 z.2 ∈ (extChartAt I' x₀).source := by
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
      (hF.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)),
    hF.continuousAt.eventually (extChartAt_source_mem_nhds' hsrc)] with z hz hz'
  exact ⟨hz.mdifferentiableAt_slice_right one_ne_zero, hz'⟩

/-- The curried form of `TauCeti.eventually_mdifferentiableAt_mem_extChartAt_source`: if a family
`F : E₁ → E₂ → M` is jointly `C^n` at `z₀` with `n ≠ 0`, and `F z₀.1 z₀.2` lies in the source of an
extended chart, then for `x` near `z₀.1` and then `y` near `z₀.2`, the slice `F x` is
differentiable at `y` and `F x y` lies in that source. -/
theorem eventually_eventually_mdifferentiableAt_mem_extChartAt_source [IsManifold I' 1 M]
    {F : E₁ → E₂ → M} {z₀ : E₁ × E₂} {x₀ : M}
    (hF : ContMDiffAt 𝓘(𝕜, E₁ × E₂) I' n (fun z : E₁ × E₂ ↦ F z.1 z.2) z₀) (hn : n ≠ 0)
    (hsrc : F z₀.1 z₀.2 ∈ (extChartAt I' x₀).source) :
    ∀ᶠ x in 𝓝 z₀.1, ∀ᶠ y in 𝓝 z₀.2,
      MDifferentiableAt 𝓘(𝕜, E₂) I' (F x) y ∧ F x y ∈ (extChartAt I' x₀).source := by
  have h := eventually_mdifferentiableAt_mem_extChartAt_source hF hn hsrc
  rw [nhds_prod_eq] at h
  exact h.curry

/-- A jointly `C^n` family in the model space, fixing the base point of an extended chart at time
zero, gives a family on the manifold, jointly `C^n` at the base point and time zero, by
conjugating with the extended chart. The base point is an interior point, as every point of a
boundaryless manifold is (`BoundarylessManifold.isInteriorPoint`). -/
theorem contMDiffAt_extChartAt_symm_comp_extChartAt_prod (a : M) (ha : I'.IsInteriorPoint a)
    {φ : E' → 𝕜 → E'} (hφ : ContDiffAt 𝕜 n (fun p : E' × 𝕜 ↦ φ p.1 p.2) (extChartAt I' a a, 0))
    (hφ0 : φ (extChartAt I' a a) 0 = extChartAt I' a a) :
    ContMDiffAt (I'.prod 𝓘(𝕜, 𝕜)) I' n
      (fun p : M × 𝕜 ↦ (extChartAt I' a).symm (φ (extChartAt I' a p.1) p.2)) (a, 0) := by
  have hchart : ContMDiffAt (I'.prod 𝓘(𝕜, 𝕜)) 𝓘(𝕜, E') n
      (fun p : M × 𝕜 ↦ extChartAt I' a p.1) (a, 0) :=
    contMDiffAt_extChartAt.comp (a, 0) contMDiffAt_fst
  have hcoord : ContMDiffAt (I'.prod 𝓘(𝕜, 𝕜)) (𝓘(𝕜, E').prod 𝓘(𝕜, 𝕜)) n
      (fun p : M × 𝕜 ↦ (extChartAt I' a p.1, p.2)) (a, 0) :=
    hchart.prodMk contMDiffAt_snd
  have hφM := hφ.contMDiffAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hφM
  have hinner : ContMDiffAt (I'.prod 𝓘(𝕜, 𝕜)) 𝓘(𝕜, E') n
      (fun p : M × 𝕜 ↦ φ (extChartAt I' a p.1) p.2) (a, 0) := by
    have h := hφM.comp (a, 0) hcoord
    simpa only [Function.comp_def] using h
  -- At an interior point the range of the model is a neighbourhood of the chart point.
  have hinv : ContMDiffAt 𝓘(𝕜, E') I' n (extChartAt I' a).symm (extChartAt I' a a) :=
    (contMDiffWithinAt_extChartAt_symm_range_self a).contMDiffAt
      (Filter.mem_of_superset (isOpen_interior.mem_nhds (I'.isInteriorPoint_iff.mp ha))
        (interior_subset.trans (extChartAt_target_subset_range a)))
  have hcomp := hinv.comp_of_eq hinner hφ0
  simpa only [Function.comp_def] using hcomp

/-- **Iterates of a jointly `C^n` family.** If a family `f : N → M → M` of self-maps is jointly
`C^n` at every point of the slice `{p₀} × M`, then so is the family of its `k`-th iterates
`p ↦ (f p)^[k]`. -/
theorem contMDiffAt_uncurry_iterate {f : N → M → M} {p₀ : N}
    (hf : ∀ x, ContMDiffAt (J.prod I') I' n (Function.uncurry f) (p₀, x)) (k : ℕ) (x : M) :
    ContMDiffAt (J.prod I') I' n (Function.uncurry fun p ↦ (f p)^[k]) (p₀, x) := by
  induction k generalizing x with
  | zero => exact contMDiffAt_snd
  | succ k ih =>
    have hk : (Function.uncurry fun p ↦ (f p)^[k + 1]) =
        Function.uncurry f ∘ fun q ↦ (q.1, (f q.1)^[k] q.2) := by
      funext ⟨p, y⟩
      exact Function.iterate_succ_apply' (f p) k y
    rw [hk]
    exact (hf _).comp_of_eq (contMDiffAt_fst.prodMk (ih x)) rfl

section RealCoords

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For real normed spaces `P` and `V`, the change of coordinates
`(p, (a, b), x) ↦ (p, a + b i, x)` is smooth from the self-model of `P × (ℝ × ℝ) × V` to the
product of the self-models of `P`, `ℂ` and `V`. -/
theorem contMDiff_prodMap_id_prodMap_equivRealProdCLM_symm {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] :
    ContMDiff 𝓘(ℝ, P × ((ℝ × ℝ) × V)) (𝓘(ℝ, P).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V))) n
      (Prod.map id (Prod.map Complex.equivRealProdCLM.symm id) :
        P × ((ℝ × ℝ) × V) → P × (ℂ × V)) :=
  contDiff_fst.contMDiff.prodMk
    ((Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_fst.comp contDiff_snd)).contMDiff.prodMk
      (contDiff_snd.comp contDiff_snd).contMDiff)

/-- Reading the domain point in real coordinates is smooth on a product with a manifold: the map
`((c, z), x) ↦ (c, (z, x))` from `(P × (ℝ × ℝ)) × M` to `P × (ℂ × M)` is `C^n`. Composing with it
turns the smoothness of a family on `P × (ℂ × M)` into smoothness in real coordinates. -/
theorem contMDiff_prodMk_equivRealProdCLM_symm {P E H₀ X : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace X] [ChartedSpace H₀ X] :
    ContMDiff (𝓘(ℝ, P × (ℝ × ℝ)).prod I) (𝓘(ℝ, P).prod (𝓘(ℝ, ℂ).prod I)) n
      (fun p : (P × (ℝ × ℝ)) × X ↦ (p.1.1, (Complex.equivRealProdCLM.symm p.1.2, p.2))) :=
  (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
    (((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_snd).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)

/-- Reflecting and rescaling a time-dependent function by a real constant preserves smoothness:
if `(t, x) ↦ H t x` is `C^n` on `ℝ × M`, then so is `(t, x) ↦ ε * H (ε * t) x`. With `ε = ±1`,
this is the Hamiltonian of a cylindrical end read in its positive end coordinate. -/
theorem contMDiff_uncurry_const_mul_comp_const_mul {E H₀ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H₀ X] {Ham : ℝ → X → ℝ} (ε : ℝ)
    (hHam : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (Function.uncurry Ham)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (Function.uncurry fun t x ↦ ε * Ham (ε * t) x) :=
  (contDiff_const.mul contDiff_id).contMDiff.comp (hHam.comp
    (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

end RealCoords

end TauCeti
