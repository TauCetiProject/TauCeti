/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
import TauCeti.LinearAlgebra.TensorProduct.ZSMul
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.Constructions.SumProd

/-!
# Local degrees and local indices of products of maps

Let `f : M → M'` and `g : N → N'` be continuous maps of oriented manifolds, `M` and `M'` of
dimension `m` and `N` and `N'` of dimension `n`, and orient `M × N` and `M' × N'` by the product
orientations (`TauCeti.HomologicalOrientation.prod`), whose local orientation at a point is the
local cross product of the local orientations of the factors. This file shows that the degree
theory of `f × g` is the product of those of `f` and `g`:

* the local degree of `f × g` at `(y₁, y₂)` is the local degree of `f` at `y₁` times that of `g` at
  `y₂` (`TauCeti.HomologicalOrientation.localDegree_prodMap`);
* the degree of a product of proper maps onto preconnected manifolds is the product of the
  degrees (`TauCeti.HomologicalOrientation.degree_prodMap`);
* the local index of `f × g` at `(x₁, x₂)` is the local index of `f` at `x₁` times that of `g` at
  `x₂` (`TauCeti.HomologicalOrientation.localIndex_prodMap`).

The fibre of `f × g` over `(y₁, y₂)` is the product `A × B` of the fibres. When both are compact,
the fundamental class of `M × N` along `A × B` is the local cross product of the fundamental
classes along `A` and along `B` (`TauCeti.HomologicalOrientation.fundamentalClassOn_prod`), and
the local cross product is natural (`TauCeti.localHomologyCross_comp_localHomologyMap`), so `f × g`
carries it to the cross product of the images under `f` and `g`. These are the local degrees times
the local orientations, and their cross product is the product of the local degrees times the
product local orientation at `(y₁, y₂)`. When a fibre is empty, `(y₁, y₂)` is not a value of
`f × g`; when both are nonempty and one is not compact, neither is `A × B`; in both cases both
sides vanish. The local index at an isolated point of a fibre is the local degree of the
restriction to an isolating open neighbourhood, and the pullback of a product orientation along a
product of open embeddings is the product of the pullbacks
(`TauCeti.HomologicalOrientation.comap_prodMap_prod`), so the product rule for local indices
follows from the one for local degrees.

A map assembled from maps on independent factors, such as a finite-dimensional model of a system
of equations decoupling into blocks, thus has as its local degree at a zero the product of the
local degrees of the blocks.

## Main results

* `TauCeti.HomologicalOrientation.localDegree_prodMap`: local degrees multiply under products.
* `TauCeti.HomologicalOrientation.degree_prodMap`: degrees of proper maps multiply under
  products.
* `TauCeti.HomologicalOrientation.localIndex_prodMap`: local indices multiply under products.
* `TauCeti.HomologicalOrientation.localIndex_sub_prodMk`: shearing the first factor of a product
  map does not change its local index.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local orientations and fundamental classes) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory Filter MonoidalCategory Module Set Topology TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

variable {M N M' N' E F E' F' : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N]
  [T2Space N] [TopologicalSpace M'] [T2Space M'] [TopologicalSpace N'] [T2Space N']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [ChartedSpace F' N']
  [ChartedSpace (E × F) (M × N)] [ChartedSpace (E' × F') (M' × N')]
  {m n : ℕ} (o₁ : HomologicalOrientation M E m) (o₁' : HomologicalOrientation M' E' m)
  (o₂ : HomologicalOrientation N F n) (o₂' : HomologicalOrientation N' F' n)
  (hE : finrank ℝ E = m) (hF : finrank ℝ F = n) (hE' : finrank ℝ E' = m)
  (hF' : finrank ℝ F' = n)

include hE' hF' in
/-- **The local degree of a product of maps** is the product of the local degrees: for maps
`f : M → M'` and `g : N → N'` of oriented manifolds of the same dimensions, the local degree of
`f × g` at `(y₁, y₂)`, for the product orientations, is the local degree of `f` at `y₁` times
that of `g` at `y₂`. -/
theorem localDegree_prodMap (f : C(M, M')) (g : C(N, N')) (y : M' × N') :
    (o₁.prod hE o₂).localDegree (o₁'.prod hE' o₂') (by rw [finrank_prod, hE, hF]) (f.prodMap g) y =
      o₁.localDegree o₁' hE f y.1 * o₂.localDegree o₂' hF g y.2 := by
  have hEF : finrank ℝ (E × F) = m + n := by rw [finrank_prod, hE, hF]
  have hEF' : finrank ℝ (E' × F') = m + n := by rw [finrank_prod, hE', hF']
  -- The fibre of `f × g` over `y` is the product `A × B` of the fibres of `f` and `g`.
  set A := f ⁻¹' {y.1}
  set B := g ⁻¹' {y.2}
  have hy : ({y.1} ×ˢ {y.2} : Set (M' × N')) = {y} := singleton_prod_singleton
  have hpre₀ : f.prodMap g ⁻¹' ({y.1} ×ˢ {y.2}) = A ×ˢ B := by
    ext
    simp [A, B, Prod.ext_iff]
  have hpre : f.prodMap g ⁻¹' {y} = A ×ˢ B := hy ▸ hpre₀
  -- If a fibre is empty, `y` is not a value of `f × g`, and both sides vanish.
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · have h₁ : y.1 ∉ range f := fun ⟨x, hx⟩ ↦ hAe.subset (mem_preimage.2 hx)
    rw [localDegree_eq_zero_of_notMem_range _ _ _ hEF' _ fun ⟨p, hp⟩ ↦ h₁ ⟨p.1, by simp [← hp]⟩,
      localDegree_eq_zero_of_notMem_range _ _ _ hE' _ h₁, zero_mul]
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · have h₂ : y.2 ∉ range g := fun ⟨x, hx⟩ ↦ hBe.subset (mem_preimage.2 hx)
    rw [localDegree_eq_zero_of_notMem_range _ _ _ hEF' _ fun ⟨p, hp⟩ ↦ h₂ ⟨p.2, by simp [← hp]⟩,
      localDegree_eq_zero_of_notMem_range _ _ _ hF' _ h₂, mul_zero]
  -- Otherwise `A × B` is compact exactly when `A` and `B` are, and both sides vanish if not.
  have hcompact : IsCompact (f.prodMap g ⁻¹' {y}) ↔ IsCompact A ∧ IsCompact B := by
    rw [hpre, TauCeti.isCompact_prod_iff_of_nonempty (hAne.prod hBne)]
  by_cases hA : IsCompact A
  swap
  · have hP : ¬IsCompact (f.prodMap g ⁻¹' {y}) := fun hp ↦ hA (hcompact.mp hp).1
    rw [localDegree_of_not_isCompact _ _ _ _ hP, localDegree_of_not_isCompact _ _ _ _ hA, zero_mul]
  by_cases hB : IsCompact B
  swap
  · have hP : ¬IsCompact (f.prodMap g ⁻¹' {y}) := fun hp ↦ hB (hcompact.mp hp).2
    rw [localDegree_of_not_isCompact _ _ _ _ hP, localDegree_of_not_isCompact _ _ _ _ hB, mul_zero]
  -- The fundamental class along `A × B` is the cross product of those along `A` and `B`
  -- (`fundamentalClassOn_prod`), and the cross product is natural, so `f × g` carries it to the
  -- cross product of `deg f • o₁' y.1` and `deg g • o₂' y.2`, which restricts to the product
  -- local orientation at `y` times `deg f * deg g`.
  have hP : IsCompact (f.prodMap g ⁻¹' {y}) := hcompact.mpr ⟨hA, hB⟩
  rw [localDegree_eq_iff _ _ hEF hEF' _ hP,
    ← (o₁.prod hE o₂).localHomologyRestriction_fundamentalClassOn_of_subset hEF (hA.prod hB) hP
      hpre.subset, fundamentalClassOn_prod hE hF o₁ o₂ hA hB, ← ModuleCat.comp_apply,
    localHomologyRestriction_comp_localHomologyMap,
    ← localHomologyMap_comp_localHomologyRestriction _ _ hy.ge hpre₀.subset,
    ModuleCat.comp_apply, ← ConcreteCategory.comp_apply (localHomologyCross _ _ m n),
    localHomologyCross_comp_localHomologyMap f g subset_rfl subset_rfl m n,
    ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    localHomologyMap_fundamentalClassOn_preimage_singleton o₁ o₁' hE f hA,
    localHomologyMap_fundamentalClassOn_preimage_singleton o₂ o₂' hF g hB, coe_prod_apply,
    TensorProduct.zsmul_tmul, TensorProduct.tmul_zsmul, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, mul_zsmul]

include hE' hF' in
/-- **The degree of a product of proper maps** onto preconnected manifolds is the product of the
degrees, for the product orientations. -/
theorem degree_prodMap [PreconnectedSpace M'] [PreconnectedSpace N'] {f : C(M, M')}
    {g : C(N, N')} (hf : IsProperMap f) (hg : IsProperMap g) :
    (o₁.prod hE o₂).degree (o₁'.prod hE' o₂') (by rw [finrank_prod, hE, hF]) (f.prodMap g) =
      o₁.degree o₁' hE f * o₂.degree o₂' hF g := by
  rcases isEmpty_or_nonempty M' with hM' | ⟨⟨y₁⟩⟩
  · simp
  rcases isEmpty_or_nonempty N' with hN' | ⟨⟨y₂⟩⟩
  · simp
  rw [← localDegree_eq_degree _ _ _ (by rw [finrank_prod, hE', hF']) (hf.prodMap hg) (y₁, y₂),
    localDegree_prodMap o₁ o₁' o₂ o₂' hE hF hE' hF', localDegree_eq_degree _ _ _ hE' hf,
    localDegree_eq_degree _ _ _ hF' hg]

include hF hE' hF' in
/-- **The local index of a product of maps** is the product of the local indices: for maps
`f : M → M'` and `g : N → N'` of oriented manifolds of the same dimensions, the local index of
`f × g` at `(x₁, x₂)`, for the product orientations, is the local index of `f` at `x₁` times
that of `g` at `x₂`. -/
theorem localIndex_prodMap (f : C(M, M')) (g : C(N, N')) (x : M × N) :
    (o₁.prod hE o₂).localIndex (o₁'.prod hE' o₂') (f.prodMap g) x =
      o₁.localIndex o₁' f x.1 * o₂.localIndex o₂' g x.2 := by
  have hEF : finrank ℝ (E × F) = m + n := by rw [finrank_prod, hE, hF]
  have hEF' : finrank ℝ (E' × F') = m + n := by rw [finrank_prod, hE', hF']
  -- If `x.1` is not isolated in its fibre under `f`, then neither is `x` under `f × g`, along the
  -- points `(z, x.2)`; both sides vanish. The same holds for `x.2`.
  by_cases h₁ : ∀ᶠ z in 𝓝[≠] x.1, f z ≠ f x.1
  swap
  · have h₁' : ∃ᶠ z in 𝓝[≠] x.1, f z = f x.1 := by simpa [Filter.not_eventually] using h₁
    have ht : Tendsto (fun z ↦ (z, x.2)) (𝓝[≠] x.1) (𝓝[≠] x) :=
      (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
        fun z hz h ↦ hz (congrArg Prod.fst h)
    rw [localIndex_of_frequently_eq _ _ _
        (ht.frequently (h₁'.mono fun z hz ↦ by simp [hz, Prod.map])),
      localIndex_of_frequently_eq _ _ _ h₁', zero_mul]
  by_cases h₂ : ∀ᶠ z in 𝓝[≠] x.2, g z ≠ g x.2
  swap
  · have h₂' : ∃ᶠ z in 𝓝[≠] x.2, g z = g x.2 := by simpa [Filter.not_eventually] using h₂
    have ht : Tendsto (fun z ↦ (x.1, z)) (𝓝[≠] x.2) (𝓝[≠] x) :=
      (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
        fun z hz h ↦ hz (congrArg Prod.snd h)
    rw [localIndex_of_frequently_eq _ _ _
        (ht.frequently (h₂'.mono fun z hz ↦ by simp [hz, Prod.map])),
      localIndex_of_frequently_eq _ _ _ h₂', mul_zero]
  -- Otherwise restrict `f` and `g` to open neighbourhoods `U₁` and `U₂` meeting their fibres only
  -- in `x.1` and `x.2`. Each local index is the local degree of the restriction, and so is the
  -- local index of `f × g` at `x`, in `U₁ × U₂` with the product of the pulled back orientations.
  obtain ⟨U₁, hU₁o, hxU₁, hU₁⟩ := eventually_nhdsNE_ne_iff_exists_isOpen.1 h₁
  obtain ⟨U₂, hU₂o, hxU₂, hU₂⟩ := eventually_nhdsNE_ne_iff_exists_isOpen.1 h₂
  let W₁ : Opens M := ⟨U₁, hU₁o⟩
  let W₂ : Opens N := ⟨U₂, hU₂o⟩
  let x₁ : W₁ := ⟨x.1, hxU₁⟩
  let x₂ : W₂ := ⟨x.2, hxU₂⟩
  have hW₁ (z : W₁) (hz : f z = f x₁) : z = x₁ := Subtype.ext (hU₁ z z.property hz)
  have hW₂ (z : W₂) (hz : g z = g x₂) : z = x₂ := Subtype.ext (hU₂ z z.property hz)
  let : ChartedSpace (E × F) (W₁ × W₂) := prodChartedSpace E W₁ F W₂
  have hW := W₁.isOpenEmbedding'.prodMap W₂.isOpenEmbedding'
  -- `x` is `(x₁, x₂)` included in `M × N`, and `f × g` restricted to `W₁ × W₂` is the product of
  -- the restrictions; both hold by definition, of `x₁` and `x₂` and of `ContinuousMap.prodMap`.
  conv_lhs => rw [show x = Prod.map Subtype.val Subtype.val (x₁, x₂) from rfl]
  rw [localIndex_eq_localDegree_comp _ _ hEF hEF' hW _
      fun z hz ↦ Prod.ext (hW₁ z.1 (congrArg Prod.fst hz)) (hW₂ z.2 (congrArg Prod.snd hz)),
    comap_prodMap_prod W₁.isOpenEmbedding' W₂.isOpenEmbedding',
    show (f.prodMap g).comp ⟨_, hW.continuous⟩ =
      (f.comp ⟨Subtype.val, continuous_subtypeVal⟩).prodMap
        (g.comp ⟨Subtype.val, continuous_subtypeVal⟩) from rfl,
    localDegree_prodMap _ _ _ _ hE hF hE' hF',
    localIndex_eq_localDegree_comp _ _ hE hE' W₁.isOpenEmbedding' f hW₁,
    localIndex_eq_localDegree_comp _ _ hF hF' W₂.isOpenEmbedding' g hW₂]
  -- The two sides evaluate the same local degrees at `((f × g) (x₁, x₂)).1 = f x₁` and
  -- `((f × g) (x₁, x₂)).2 = g x₂`.
  rfl

end HomologicalOrientation

/-! ### Sheared products -/

namespace HomologicalOrientation

/-- **The local index of a sheared product.** For maps `a : N → E` and `c : N → F` from an oriented
manifold `N`, the map `(z, w) ↦ (z - a w, c w)` has at `(a w₀, w₀)` the local index of `c` at
`w₀`. -/
theorem localIndex_sub_prodMk {E N EN F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace N] [T2Space N] [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [ChartedSpace EN N] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m n : ℕ} [ChartedSpace (E × EN) (E × N)]
    (oE : HomologicalOrientation E E m) (oN : HomologicalOrientation N EN n)
    (oF : HomologicalOrientation F F n) (hE : finrank ℝ E = m) (hN : finrank ℝ EN = n)
    (hF : finrank ℝ F = n) (a : C(N, E)) (c : C(N, F)) (w₀ : N) {δ : C(E × N, E × F)}
    (hδ : ∀ q, δ q = (q.1 - a q.2, c q.2)) :
    (oE.prod hE oN).localIndex (oE.prod hE oF) δ (a w₀, w₀) = oN.localIndex oF c w₀ := by
  have hEF : finrank ℝ (E × F) = m + n := by rw [finrank_prod, hE, hF]
  -- The translate of the first factor by `-a w₀`, times `c`.
  let δ₀ : C(E × N, E × F) := (ContinuousMap.addRight (-a w₀)).prodMap c
  have h₀ : (oE.prod hE oN).localIndex (oE.prod hE oF) δ₀ (a w₀, w₀) = oN.localIndex oF c w₀ := by
    rw [localIndex_prodMap oE oE oN oF hE hN hE hF, localIndex_addRight oE hE, one_mul]
  rw [← h₀]
  by_cases hc : ∀ᶠ w in 𝓝[≠] w₀, c w ≠ c w₀
  swap
  · have hc' : ∃ᶠ w in 𝓝[≠] w₀, c w = c w₀ := by simpa using not_eventually.1 hc
    rw [h₀, localIndex_of_frequently_eq _ _ c hc']
    refine localIndex_of_frequently_eq _ _ _ ?_
    have ht : Tendsto (fun w ↦ (a w, w)) (𝓝[≠] w₀) (𝓝[≠] (a w₀, w₀)) :=
      (a.continuous.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
        fun w hw h ↦ hw (congrArg Prod.snd h)
    exact ht.frequently (hc'.mono fun w hw ↦ by simp [hδ, hw])
  -- Restrict to a neighbourhood of `w₀` on which `c` takes the value `c w₀` only at `w₀`, and
  -- scale the shear to zero.
  obtain ⟨U, hUo, hwU, hU⟩ := eventually_nhdsNE_ne_iff_exists_isOpen.1 hc
  let W : Opens (E × N) := ⟨Prod.snd ⁻¹' U, hUo.preimage continuous_snd⟩
  let i : C(W, E × N) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hW (d : C(E × N, E × F)) := (oE.prod hE oN).localIndex_comap (oE.prod hE oF) hEF
    W.isOpenEmbedding' .id (f := d.comp i) (g := d) (x := ⟨(a w₀, w₀), hwU⟩)
    (.of_forall fun _ ↦ rfl)
  simp only [comap_id] at hW
  rw [← hW, ← hW]
  let H : (δ.comp i).Homotopy (δ₀.comp i) :=
    { toFun z := (z.2.val.1 - ((1 - (z.1 : ℝ)) • a z.2.val.2 + (z.1 : ℝ) • a w₀), c z.2.val.2)
      continuous_toFun := by fun_prop
      map_zero_left q := by simp [i, hδ]
      map_one_left q := by simp [i, δ₀, sub_eq_add_neg, Prod.map] }
  refine localIndex_eq_of_homotopy _ _ hEF H (y := (0, c w₀)) (by simp [i, hδ]) (by simp [i, δ₀])
    fun t q hq h ↦ hq ?_
  have h₂ : q.val.2 = w₀ := hU _ q.property (congrArg Prod.snd h)
  have h₁ : q.val.1 - ((1 - (t : ℝ)) • a q.val.2 + (t : ℝ) • a w₀) = 0 := congrArg Prod.fst h
  rw [h₂, ← add_smul, sub_add_cancel, one_smul, sub_eq_zero] at h₁
  exact Subtype.ext (Prod.ext h₁ h₂)

end HomologicalOrientation

end TauCeti
