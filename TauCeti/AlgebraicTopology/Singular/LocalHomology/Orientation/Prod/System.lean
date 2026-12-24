/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration

/-!
# The cross product with a fixed local class along a slice of a product

Let `M` and `N` be manifolds modelled on finite-dimensional real normed spaces `E` and `F`, let
`x ∈ M`, and let `o ∈ Hₘ(M, M ∖ {x}; ℤ)` be a local homology class of `M` at `x`. For every point
`y ∈ N` the local cross product with `o` (`TauCeti.localHomologyCross`) is a map

`Hₖ(N, N ∖ {y}; ℤ) ⟶ Hₘ₊ₖ(M × N, M × N ∖ {(x, y)}; ℤ)`, `a ↦ o × a`,

from the local homology of `N` at `y` to the local homology of `M × N` at the point `(x, y)` of the
slice `{x} × N` (`TauCeti.localHomologyCrossLeft`). It is natural in both factors
(`TauCeti.localHomologyCrossLeft_comp_localHomologyMap`), and bijective when `o` is a local
orientation and `y` has a chart (`TauCeti.bijective_localHomologyCrossLeft`).

This file shows that these maps commute with the transport of local homology along paths: they form
a natural transformation
(`TauCeti.localHomologySystemSliceCross`) from the local homology system of `N`
(`TauCeti.localHomologySystem`) to the pullback of the local homology system of `M × N` along the
slice inclusion `y ↦ (x, y)`. When `o` is a local orientation of `M`, of degree `m = dim E`, it is
a natural isomorphism (`TauCeti.localHomologySystemSliceCrossIso`), in every degree `k`. In degree
`k = dim F` this identifies the orientation local system of `N` with the restriction of the
orientation local system of `M × N` to the slice.

This is the local model of the comparison of orientation local systems along a hypersurface: for
`M = ℝ` and `o` the class of the normal interval at a point, it compares the orientation local
system of a manifold `N` with the orientation local system of the product `ℝ × N` along `{x} × N`,
with the normal direction first. Unlike the product orientation of two orientations
(`TauCeti.HomologicalOrientation.prod`) it needs no orientation of `N`, so it applies to
non-orientable `N`.

## Proof

Transport in the local homology system is determined by compact convex sets in charts
(`TauCeti.localHomologyRestriction_comp_localHomologyTransport`). For a path `γ` of `N` inside the
image `φ⁻¹(K)` of a compact convex set `K` in a chart `φ` of `N`, the path `t ↦ (x, γ t)` lies in
the image of the compact convex set `{ψ x} × K` under the product chart `ψ × φ`, where `ψ` is the
chart of `M` at `x`. The local cross product commutes with restriction of local homology
(`TauCeti.localHomologyCross_comp_localHomologyRestriction`), so along `γ` both sides of the
naturality square are restrictions of the local cross product of `o` with a class along
`φ⁻¹(K)`. The classes of paths inside such sets generate the fundamental groupoid
(`TauCeti.FundamentalGroupoid.hom_induction`).

For the isomorphism, in degree `k = dim F` the cross product carries local orientations to local
orientations (`TauCeti.IsLocalOrientation.localHomologyCross`), which generate the local homology
groups, both copies of `ℤ`, so it is bijective (`TauCeti.IsLocalOrientation.bijective_of_map`); in
the other degrees both local homology groups vanish.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations and the orientation double cover) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Metric Module Set Topology

namespace TauCeti

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N] {m : ℕ} (x : M)

/-- **The local cross product with a fixed class.** The local cross product with `o` on the left at
a point `y` of `N`, read at the point `(x, y)` of the slice `{x} × N`: the map
`Hₖ(N, N ∖ {y}; ℤ) ⟶ Hₘ₊ₖ(M × N, M × N ∖ {(x, y)}; ℤ)`, `a ↦ o × a`. -/
def localHomologyCrossLeft
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : N) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) k ⟶
      localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({(x, y)} : Set (M × N)) (m + k) :=
  (λ_ _).inv ≫ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ o) ▷ _) ≫
    localHomologyCross {x} {y} m k ≫
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (m + k)

/-- The map `localHomologyCrossLeft` sends `a` to the local cross product `o × a`, read at the point
`(x, y)`. -/
lemma localHomologyCrossLeft_apply
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : N)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) k) :
    localHomologyCrossLeft x o k y a =
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (m + k)
        (localHomologyCross {x} {y} m k (o ⊗ₜ a)) := by
  simp only [localHomologyCrossLeft, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]

/-- The local cross product is linear in the class `o`: a multiple of `o` multiplies it. -/
@[simp]
lemma localHomologyCrossLeft_zsmul (c : ℤ)
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : N) :
    localHomologyCrossLeft x (c • o) k y = c • localHomologyCrossLeft x o k y := by
  let f : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m →+
      (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) k ⟶
        localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
          ({(x, y)} : Set (M × N)) (m + k)) :=
    AddMonoidHom.mk' (fun o ↦ localHomologyCrossLeft x o k y) fun o o' ↦ by
      ext a
      simp only [ModuleCat.hom_add, LinearMap.add_apply, localHomologyCrossLeft_apply,
        TensorProduct.add_tmul, map_add]
  exact map_zsmul f c o

/-- Reversing the class `o` reverses the local cross product with it. -/
@[simp]
lemma localHomologyCrossLeft_neg
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : N) :
    localHomologyCrossLeft x (-o) k y = -localHomologyCrossLeft x o k y := by
  ext a
  rw [ModuleCat.hom_neg, LinearMap.neg_apply, localHomologyCrossLeft_apply,
    localHomologyCrossLeft_apply,
    TensorProduct.neg_tmul, map_neg, map_neg]

/-- Restricting the local cross product of `o` with a class along `S ⊆ N` to a point `(x, y)` with
`y ∈ S` is the cross product of `o` with the restriction of the class to `y`. -/
lemma localHomologyCrossLeft_localHomologyRestriction
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) {S : Set N} {y : N} (hy : y ∈ S)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S k) :
    localHomologyCrossLeft x o k y
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hy) k a) =
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mk_mem_prod (mem_singleton x) hy)) (m + k)
        (localHomologyCross {x} S m k (o ⊗ₜ a)) := by
  have h := congrArg (fun f ↦ f (o ⊗ₜ a))
    (localHomologyCross_comp_localHomologyRestriction (subset_refl ({x} : Set M))
      (singleton_subset_iff.2 hy) m k)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    localHomologyRestriction_refl, ConcreteCategory.id_apply] at h
  rw [localHomologyCrossLeft_apply, ← h, ← ConcreteCategory.comp_apply,
    localHomologyRestriction_comp]

/-- **Naturality of the local cross product with a fixed class.** For `f : M → M'` with
`f⁻¹(x') ⊆ {x}` and `g : N → N'` with `g⁻¹(y') ⊆ {y}`, the cross product with `o` followed by the
map of local homology induced by `f × g` is the map induced by `g` followed by the cross product
with `f_* o`. -/
@[reassoc]
theorem localHomologyCrossLeft_comp_localHomologyMap {M' N' : Type} [TopologicalSpace M']
    [TopologicalSpace N'] (f : C(M, M')) (g : C(N, N')) {x' : M'} {y : N} {y' : N'}
    (hf : f ⁻¹' {x'} ⊆ {x}) (hg : g ⁻¹' {y'} ⊆ {y})
    (hfg : f.prodMap g ⁻¹' {(x', y')} ⊆ {(x, y)})
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) :
    localHomologyCrossLeft x o k y ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMap g) hfg (m + k) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg k ≫
        localHomologyCrossLeft x' (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf m o) k
          y' := by
  ext a
  simp only [ConcreteCategory.comp_apply, localHomologyCrossLeft_apply]
  exact (localHomologyRestriction_localHomologyCross_localHomologyMap_tmul f g hf hg
    singleton_prod_singleton.ge hfg o a).symm

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The cross product with a local orientation is bijective.** Let `M` be an `m`-manifold with a
local orientation `o` at `x`, and let `y` be a point of `N` with a chart. In degree `dim F` the
cross product with `o` carries a generator of a copy of `ℤ` to a generator of a copy of `ℤ`, and in
the other degrees both local homology groups vanish. -/
theorem bijective_localHomologyCrossLeft [T1Space M] [ChartedSpace E M] [T1Space N]
    (hm : finrank ℝ E = m)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m}
    (ho : IsLocalOrientation x m o) (φ : OpenPartialHomeomorph N F) {y : N} (hy : y ∈ φ.source)
    (k : ℕ) : Function.Bijective (localHomologyCrossLeft x o k y) := by
  let Φ := (chartAt E x).prod φ
  have hΦ : (x, y) ∈ Φ.source := ⟨mem_chart_source E x, hy⟩
  have hmn : finrank ℝ (E × F) = m + finrank ℝ F := by rw [Module.finrank_prod, hm]
  by_cases hk : k = finrank ℝ F
  · subst hk
    let e := singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hy
    let e' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({(x, y)} : Set (M × N)) (m + finrank ℝ F) ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
      hmn ▸ singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ)) Φ hΦ
    have hg := isLocalOrientation_inv_one e
    have hfg : IsLocalOrientation (x, y) (m + finrank ℝ F)
        (localHomologyCrossLeft x o _ y (e.inv 1)) := by
      rw [localHomologyCrossLeft_apply]
      exact ho.localHomologyCross hm hg
    exact hg.bijective_of_map e' (localHomologyCrossLeft x o _ y).hom hfg
  · have h₁ := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hy rfl hk)
    have h₂ := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{0} ℤ)) Φ hΦ hmn (k := m + k) (by omega))
    exact ⟨fun a b _ ↦ h₁.elim a b, fun b ↦ ⟨0, h₂.elim _ b⟩⟩

variable [T2Space M] [ChartedSpace E M] [T2Space N]
  [ChartedSpace F N] [ChartedSpace (E × F) (M × N)]

/-- **The slice cross product commutes with transport along paths in a chart.** For a path `γ`
of `N` inside the image `φ⁻¹(K)` of a compact convex set `K` in a chart `φ`, transport along `γ`
followed by the cross product with `o` at its end is the cross product with `o` at its start
followed by transport along `t ↦ (x, γ t)`. -/
private lemma localHomologyTransport_comp_localHomologyCrossLeft_of_chart
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (φ : OpenPartialHomeomorph N F) {K : Set F} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) {a b : N} (γ : Path a b) (hγ : ∀ t, γ t ∈ φ.symm '' K) :
    localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) N F k
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) ≫
        localHomologyCrossLeft x o k b =
      localHomologyCrossLeft x o k a ≫
        localHomologyTransport (ModuleCat.of ℤ (ULift.{0} ℤ)) (M × N) (E × F) (m + k)
          (Path.Homotopic.Quotient.mk ((Path.refl x).prod γ) :
          FundamentalGroupoid.mk (x, a) ⟶ FundamentalGroupoid.mk (x, b)) := by
  let ψ := chartAt E x
  have hx : x ∈ ψ.source := mem_chart_source E x
  have ha : a ∈ (φ.symm '' K) := γ.source ▸ hγ 0
  have hb : b ∈ (φ.symm '' K) := γ.target ▸ hγ 1
  -- The path `t ↦ (x, γ t)` lies in the image of `{ψ x} × K` under the product chart.
  let L := (ψ.prod φ).symm '' ({ψ x} ×ˢ K)
  have hL : L ⊆ {x} ×ˢ (φ.symm '' K) := by
    rintro _ ⟨⟨c, c'⟩, ⟨hc, hc'⟩, rfl⟩
    rw [mem_singleton_iff] at hc
    subst hc
    exact ⟨ψ.left_inv hx, mem_image_of_mem _ hc'⟩
  have hγL : ∀ t, (Path.refl x).prod γ t ∈ L := by
    intro t
    obtain ⟨c, hc, hcγ⟩ := hγ t
    refine ⟨(ψ x, c), ⟨mem_singleton _, hc⟩, ?_⟩
    simp only [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_apply,
      ψ.left_inv hx, hcγ, Path.prod_coe, Path.refl_apply]
  have htr := localHomologyRestriction_comp_localHomologyTransport
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (ψ.prod φ) ((convex_singleton (ψ x)).prod hK)
    (isCompact_singleton.prod hKc)
    (by
      rw [OpenPartialHomeomorph.prod_target]
      exact prod_mono (singleton_subset_iff.2 (ψ.map_source hx)) hKφ)
    ((Path.refl x).prod γ) hγL (m + k)
  have htrN := localHomologyRestriction_comp_localHomologyTransport
    (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hK hKc hKφ γ hγ k
  -- Precompose with the restriction from `φ.symm '' K` to `a`, an isomorphism.
  obtain ⟨c, hc, hca⟩ := γ.source ▸ hγ 0
  have : IsIso (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (singleton_subset_iff.2 ha) k) := by
    subst hca
    exact isIso_localHomologyRestriction_symm_image _ φ
      (hK.starConvex ((φ.right_inv (hKφ hc)).symm ▸ hc)) hKc hKφ (φ.map_target (hKφ hc))
      ((φ.right_inv (hKφ hc)).symm ▸ hc) k
  rw [← cancel_epi (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
    (singleton_subset_iff.2 ha) k), reassoc_of% htrN]
  ext z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    localHomologyCrossLeft_localHomologyRestriction x o k hb,
    localHomologyCrossLeft_localHomologyRestriction x o k ha]
  -- Both sides are restrictions of the cross product of `o` with `z` along `{x} × φ.symm '' K`.
  have h := ConcreteCategory.congr_hom htr (localHomologyRestriction
    (ModuleCat.of ℤ (ULift.{0} ℤ)) hL (m + k) (localHomologyCross {x} (φ.symm '' K) m k (o ⊗ₜ z)))
  simp only [ConcreteCategory.comp_apply, localHomologyRestriction_comp_apply] at h
  exact h.symm

/-- The component at `y` of the slice cross product, typed as a map from the local homology system
of `N` to the pulled-back local homology system of `M × N`. -/
private def sliceCrossApp
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : FundamentalGroupoid N) :
    (localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) N F k).obj y ⟶
      (FundamentalGroupoid.map ((ContinuousMap.const N x).prodMk (ContinuousMap.id N)) ⋙
        localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) (M × N) (E × F) (m + k)).obj y :=
  localHomologyCrossLeft x o k y.as

/-- **The slice cross product.** For a local homology class `o ∈ Hₘ(M, M ∖ {x}; ℤ)`, the local
cross products `a ↦ o × a` from `Hₖ(N, N ∖ {y}; ℤ)` to `Hₘ₊ₖ(M × N, M × N ∖ {(x, y)}; ℤ)`, for
`y ∈ N`, form a natural transformation from the local homology system of `N` in degree `k` to the
pullback of the local homology system of `M × N` in degree `m + k` along the slice inclusion
`y ↦ (x, y)`: they commute with the transport of local homology along paths. -/
def localHomologySystemSliceCross
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) :
    localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) N F k ⟶
      FundamentalGroupoid.map ((ContinuousMap.const N x).prodMk (ContinuousMap.id N)) ⋙
        localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) (M × N) (E × F) (m + k) where
  app := sliceCrossApp x o k
  naturality {y₀ y₁} f := by
    -- Every point is the centre of a closed ball of its chart whose image is a neighbourhood.
    choose r _ hrt _ hrn using fun i : N ↦ (chartAt F i).exists_symm_image_closedBall_subset
      (mem_chart_source F i) (Filter.univ_mem : univ ∈ 𝓝 i)
    -- The path classes along which the square commutes form a subgroupoid, which contains the
    -- classes of paths inside these images of balls.
    refine FundamentalGroupoid.hom_induction
      (U := fun i : N ↦ (chartAt F i).symm '' closedBall (chartAt F i i) (r i))
      (motive := fun c d g ↦ (localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) N F k).map g ≫
        sliceCrossApp x o k d = sliceCrossApp x o k c ≫
          (FundamentalGroupoid.map ((ContinuousMap.const N x).prodMk (ContinuousMap.id N)) ⋙
            localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) (M × N) (E × F) (m + k)).map g)
      (fun y ↦ ⟨y, hrn y⟩) (fun c d g hg ↦ ?_) (fun c d e g g' hg hg' ↦ ?_)
      (fun i a b γ hγ ↦ ?_) f
    · simp only [Groupoid.inv_eq_inv, Functor.map_inv, IsIso.inv_comp_eq, reassoc_of% hg,
        Functor.comp_map, IsIso.hom_inv_id, Category.comp_id]
    · simp only [Functor.map_comp, Category.assoc, hg', reassoc_of% hg, Functor.comp_map]
    · rw [Functor.comp_map, FundamentalGroupoid.map_const_prodMk_id_map_mk]
      exact localHomologyTransport_comp_localHomologyCrossLeft_of_chart x o k (chartAt F i)
        (convex_closedBall _ _) (isCompact_closedBall _ _) (hrt i) γ hγ

/-- The slice cross product sends a class `a` at `y` to the local cross product `o × a`, read at
the point `(x, y)`. -/
@[simp]
theorem localHomologySystemSliceCross_app_apply
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) (y : FundamentalGroupoid N)
    (a : (localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) N F k).obj y) :
    (ModuleCat.Hom.hom (B := (localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) (M × N) (E × F)
        (m + k)).obj ((FundamentalGroupoid.map
          ((ContinuousMap.const N x).prodMk (ContinuousMap.id N))).obj y))
        ((localHomologySystemSliceCross (E := E) (F := F) x o k).app y)) a =
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge
        (m + k)).hom ((localHomologyCross {x} {y.as} m k).hom (o ⊗ₜ a)) :=
  localHomologyCrossLeft_apply x o k y.as a

/-- **Reversing the class reverses the slice cross product.** -/
@[simp]
theorem localHomologySystemSliceCross_neg
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m)
    (k : ℕ) :
    localHomologySystemSliceCross (N := N) (E := E) (F := F) x (-o) k =
      -localHomologySystemSliceCross x o k := by
  refine NatTrans.ext (funext fun y ↦ ?_)
  rw [NatTrans.app_neg]
  exact localHomologyCrossLeft_neg x o k y.as

/-- **The slice cross product with a local orientation is an isomorphism.** If `o` is a local
orientation of `M` at `x`, of degree `m = dim E`, the cross product with `o` is an isomorphism from
the local homology system of `N` in every degree `k` to the pullback of the local homology system
of `M × N` in degree `m + k` along the slice inclusion `y ↦ (x, y)`. -/
theorem isIso_localHomologySystemSliceCross (hm : finrank ℝ E = m)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m}
    (ho : IsLocalOrientation x m o) (k : ℕ) :
    IsIso (localHomologySystemSliceCross (N := N) (E := E) (F := F) x o k) := by
  have (y : FundamentalGroupoid N) :
      IsIso ((localHomologySystemSliceCross (E := E) (F := F) x o k).app y) :=
    (ConcreteCategory.isIso_iff_bijective _).2 
      (bijective_localHomologyCrossLeft x hm ho (chartAt F y.as) (mem_chart_source F y.as) k)
  exact NatIso.isIso_of_isIso_app _

/-- **The slice cross product isomorphism.** For a local orientation `o` of `M` at `x`, of degree
`m = dim E`, the cross product with `o` identifies the local homology system of `N` in degree `k`
with the pullback of the local homology system of `M × N` in degree `m + k` along the slice
inclusion `y ↦ (x, y)`. In degree `k = dim F` this identifies the orientation local system of `N`
with the restriction of the orientation local system of `M × N` to the slice `{x} × N`. -/
def localHomologySystemSliceCrossIso (hm : finrank ℝ E = m)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m}
    (ho : IsLocalOrientation x m o) (k : ℕ) :
    localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) N F k ≅
      FundamentalGroupoid.map ((ContinuousMap.const N x).prodMk (ContinuousMap.id N)) ⋙
        localHomologySystem (ModuleCat.of ℤ (ULift.{0} ℤ)) (M × N) (E × F) (m + k) :=
  @asIso _ _ _ _ (localHomologySystemSliceCross x o k)
    (isIso_localHomologySystemSliceCross x hm ho k)

@[simp]
theorem localHomologySystemSliceCrossIso_hom (hm : finrank ℝ E = m)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) m}
    (ho : IsLocalOrientation x m o) (k : ℕ) :
    (localHomologySystemSliceCrossIso (N := N) (F := F) x hm ho k).hom =
      localHomologySystemSliceCross x o k :=
  (rfl)

end TauCeti
