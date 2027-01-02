/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Data.Set.Image
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.Immersion.Basic

/-!
# Bundled smooth embeddings

Mathlib provides the predicate `Manifold.IsSmoothEmbedding I J n f`, saying that a map between
manifolds is a `C^n` immersion and a topological embedding, but it does not bundle maps satisfying
that predicate. This file adds that small bundled type, in which geometric knot and link
presentations are phrased: a smooth presentation is a smooth embedding of the circle into an
ambient manifold, and it is handled as data rather than as a bare function plus detached
hypotheses.

The file deliberately stays at the general manifold level. Smooth knot presentations, embeddings
of the circle, are special cases of this type, while the same bundled smooth embeddings are also
the inputs of the tubular-neighbourhood and surgery constructions.

## Main definitions

* `TauCeti.SmoothEmbedding I J n M N`: bundled `C^n` smooth embeddings `M → N`.
* `TauCeti.SmoothEmbedding.toContinuousMap`: the underlying continuous map, implemented through
  Mathlib's generic `ContinuousMapClass` coercion.
* `TauCeti.SmoothEmbedding.ofIsSmoothEmbedding`: bundle a map satisfying Mathlib's
  `Manifold.IsSmoothEmbedding` predicate.
* `TauCeti.SmoothEmbedding.id`: the identity smooth embedding.
* `TauCeti.SmoothEmbedding.ofOpens`: the inclusion of an open subset as a smooth embedding.
* `TauCeti.SmoothEmbedding.prodMap`: the product of two bundled smooth embeddings.
* `TauCeti.SmoothEmbedding.sumInl` / `sumInr`: the coproduct inclusions as smooth embeddings.

## Main results

* `Manifold.IsSmoothEmbedding.contMDiffWithinAt_iff_comp`,
  `Manifold.IsSmoothEmbedding.contMDiffAt_iff_comp`,
  `Manifold.IsSmoothEmbedding.contMDiffOn_iff_comp`,
  `Manifold.IsSmoothEmbedding.contMDiff_iff_comp`: smoothness (within a set, at a point, on a set,
  or globally) can be tested after composition with a smooth embedding, without a separate
  continuity hypothesis.
* `Manifold.IsSmoothEmbedding.mdifferentiable_iff_comp`: differentiability can be tested after
  composition with a positive-order smooth embedding.
* `Manifold.IsSmoothEmbedding.existsUnique_contMDiff_comp_eq` and
  `Manifold.IsSmoothEmbedding.existsUnique_mdifferentiable_comp_eq`: smooth and differentiable
  maps with image in an embedding factor uniquely through its source.
* `Manifold.IsSmoothEmbedding.contMDiffAt_invFun_comp`: a smooth map into the image of a smooth
  embedding lifts smoothly through it.
* `TauCeti.isSmoothEmbedding_prodMkLeft_of_extChartAt_eq_zero`: the slice `x ↦ (x, c)` of a product
  `M × M'` is a smooth embedding when the preferred chart of `M'` at `c` sends `c` to `0`.
* `Manifold.IsImmersion.isSmoothEmbedding_of_isProperMap`: an injective proper immersion is a
  smooth embedding.
* `Manifold.IsSmoothEmbedding.of_le`: lowering the regularity order preserves smooth embeddings.
* `Topology.IsEmbedding.isSmoothEmbedding_of_writtenInExtChartAt_eqOn`: a complemented linear
  normal form in preferred charts makes an embedding a smooth embedding, including corners.
* `ContinuousLinearMap.HasLeftInverse.isSmoothEmbedding`,
  `ContinuousLinearMap.isSmoothEmbedding_of_injective`: a continuous linear map with a continuous
  linear left inverse, for instance an injective one into a finite-dimensional space over a
  complete field, is a `C^n` embedding.
* `TauCeti.SmoothEmbedding.toContMDiffMap_injective`,
  `TauCeti.SmoothEmbedding.mem_range_toContMDiffMap_iff`: the forgetful map to bundled smooth maps
  is injective, and its range is given by Mathlib's smooth-embedding predicate.
* `Manifold.IsSmoothEmbedding.tangentMap_injective`,
  `TauCeti.SmoothEmbedding.tangentMap_injective`: injectivity of `tangentMap` for positive-order
  smooth embeddings.

The construction is a thin wrapper around Mathlib's
`Manifold.IsSmoothEmbedding` API, especially `IsSmoothEmbedding.id`, `of_opens`, `prodMap`,
`sumInl`, and `sumInr`.
-/

public section

open scoped Manifold ContDiff
open Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {G : Type*} [TopologicalSpace G] {G' : Type*} [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {I' : ModelWithCorners 𝕜 F G} {J' : ModelWithCorners 𝕜 F' G'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace G M']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
  {n : ℕ∞ω}

namespace Manifold.IsSmoothEmbedding

/-- A map into a smoothly embedded manifold is `C^n` within a set at a point if and only if its
composite with the embedding is. No separate continuity assumption is needed. -/
theorem contMDiffWithinAt_iff_comp {f : M → N} {φ : N → N'} {s : Set M} {x : M}
    (hφ : Manifold.IsSmoothEmbedding J J' n φ) :
    ContMDiffWithinAt I J n f s x ↔ ContMDiffWithinAt I J' n (φ ∘ f) s x := by
  rw [ContMDiffWithinAt.iff_comp_isImmersionAt (hφ.isImmersion.isImmersionAt (f x))]
  exact ⟨And.right, fun h ↦ ⟨hφ.isEmbedding.continuousWithinAt_iff.2 h.continuousWithinAt, h⟩⟩

/-- A map into a smoothly embedded manifold is `C^n` at a point if and only if its composite with
the embedding is. No separate continuity assumption is needed. -/
theorem contMDiffAt_iff_comp {f : M → N} {φ : N → N'} {x : M}
    (hφ : Manifold.IsSmoothEmbedding J J' n φ) :
    ContMDiffAt I J n f x ↔ ContMDiffAt I J' n (φ ∘ f) x := by
  rw [ContMDiffAt.iff_comp_isImmersionAt (hφ.isImmersion.isImmersionAt (f x))]
  exact ⟨And.right, fun h ↦ ⟨hφ.isEmbedding.continuousAt_iff.2 h.continuousAt, h⟩⟩

/-- A map into a smoothly embedded manifold is `C^n` on a set if and only if its composite with
the embedding is. No separate continuity assumption is needed. -/
theorem contMDiffOn_iff_comp {f : M → N} {φ : N → N'} {s : Set M}
    (hφ : Manifold.IsSmoothEmbedding J J' n φ) :
    ContMDiffOn I J n f s ↔ ContMDiffOn I J' n (φ ∘ f) s := by
  rw [ContMDiffOn.iff_comp_isImmersion hφ.isImmersion]
  exact ⟨And.right, fun h ↦ ⟨hφ.isEmbedding.continuousOn_iff.2 h.continuousOn, h⟩⟩

/-- A map into a smoothly embedded manifold is smooth if and only if its composite with
the embedding is smooth. No separate continuity assumption is needed. -/
theorem contMDiff_iff_comp {f : M → N} {φ : N → N'}
    (hφ : Manifold.IsSmoothEmbedding J J' n φ) :
    ContMDiff I J n f ↔ ContMDiff I J' n (φ ∘ f) := by
  rw [ContMDiff.iff_comp_isImmersion hφ.isImmersion]
  exact ⟨And.right, fun h ↦ ⟨hφ.isEmbedding.continuous_iff.2 h.continuous, h⟩⟩

/-- A map `f` into the image of a smooth embedding `φ` near `x`, `C^n` at `x`, lifts through `φ`:
the lift `invFun φ ∘ f` is `C^n` at `x`. -/
theorem contMDiffAt_invFun_comp [Nonempty N] {f : M → N'} {φ : N → N'} {x : M}
    (hφ : Manifold.IsSmoothEmbedding J J' n φ) (hf : ContMDiffAt I J' n f x)
    (hfφ : ∀ᶠ y in 𝓝 x, f y ∈ Set.range φ) :
    ContMDiffAt I J n (Function.invFun φ ∘ f) x :=
  hφ.contMDiffAt_iff_comp.2 (hf.congr_of_eventuallyEq (hfφ.mono fun _ hy ↦ Function.invFun_eq hy))

/-- Differentiability at a point can be tested after composing with a smooth embedding of
positive order. -/
theorem mdifferentiableAt_iff_comp {f : M → N} {φ : N → N'} {x : M}
    (hφ : Manifold.IsSmoothEmbedding J J' n φ) (hn : n ≠ 0) :
    MDifferentiableAt I J f x ↔ MDifferentiableAt I J' (φ ∘ f) x := by
  rw [(hφ.isImmersion.isDiffImmersionAt hn (f x)).mdifferentiableAt_iff_comp]
  exact ⟨And.right, fun h ↦ ⟨hφ.isEmbedding.continuousAt_iff.2 h.continuousAt, h⟩⟩

/-- Differentiability into a positive-order smooth embedding can be tested after composition. -/
theorem mdifferentiable_iff_comp {f : M → N} {φ : N → N'}
    (hφ : Manifold.IsSmoothEmbedding J J' n φ) (hn : n ≠ 0) :
    MDifferentiable I J f ↔ MDifferentiable I J' (φ ∘ f) :=
  forall_congr' fun _ ↦ hφ.mdifferentiableAt_iff_comp hn

/-- A smooth map with image in a smoothly embedded manifold factors uniquely through it. -/
theorem existsUnique_contMDiff_comp_eq {φ : N → N'} {h : M → N'}
    (hφ : Manifold.IsSmoothEmbedding J J' n φ) (hh : ContMDiff I J' n h)
    (hrange : Set.range h ⊆ Set.range φ) :
    ∃! f : M → N, ContMDiff I J n f ∧ φ ∘ f = h := by
  obtain ⟨f, hφf, huniq⟩ := hφ.isEmbedding.injective.existsUnique_comp_eq_of_range_subset hrange
  refine ⟨f, ⟨?_, hφf⟩, fun g hg ↦ huniq g hg.2⟩
  rwa [hφ.contMDiff_iff_comp, hφf]

/-- A differentiable map with image in a positive-order smooth embedding factors uniquely
through a differentiable map into its source. -/
theorem existsUnique_mdifferentiable_comp_eq {φ : N → N'} {h : M → N'}
    (hφ : Manifold.IsSmoothEmbedding J J' n φ) (hn : n ≠ 0) (hh : MDifferentiable I J' h)
    (hrange : Set.range h ⊆ Set.range φ) :
    ∃! f : M → N, MDifferentiable I J f ∧ φ ∘ f = h := by
  obtain ⟨f, hφf, huniq⟩ := hφ.isEmbedding.injective.existsUnique_comp_eq_of_range_subset hrange
  refine ⟨f, ⟨?_, hφf⟩, fun g hg ↦ huniq g hg.2⟩
  rwa [hφ.mdifferentiable_iff_comp hn, hφf]

/-- A `C^n` smooth embedding (`n ≠ 0`) has injective `tangentMap`. -/
theorem tangentMap_injective {f : M → N}
    (hf : Manifold.IsSmoothEmbedding I J n f) (hn : n ≠ 0) :
    Function.Injective (tangentMap I J f) :=
  (hf.isImmersion.tangentMap_injective_iff hn).2 hf.isEmbedding.injective

end Manifold.IsSmoothEmbedding

namespace TauCeti

/-- A bundled `C^n` smooth embedding between manifolds.

This is a bundled `ContMDiffMap` whose underlying function satisfies Mathlib's
`Manifold.IsSmoothEmbedding`: it is both a `C^n` immersion and a topological embedding. -/
structure SmoothEmbedding (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E' H')
    (n : ℕ∞ω) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (N : Type*) [TopologicalSpace N] [ChartedSpace H' N] where
  /-- The underlying bundled smooth map. -/
  toContMDiffMap : C^n⟮I, M; J, N⟯
  /-- The underlying map is a smooth embedding in Mathlib's predicate sense. -/
  isSmoothEmbedding_toFun : Manifold.IsSmoothEmbedding I J n (toContMDiffMap : M → N)

namespace SmoothEmbedding

variable {f g : SmoothEmbedding I J n M N}

instance instFunLike : FunLike (SmoothEmbedding I J n M N) M N where
  coe f := f.toContMDiffMap
  coe_injective f g h := by
    cases f
    cases g
    have hfg := ContMDiffMap.coe_injective h
    cases hfg
    rfl

instance instContinuousMapClass : ContinuousMapClass (SmoothEmbedding I J n M N) M N where
  map_continuous f := f.toContMDiffMap.contMDiff.continuous

/-- The bundled `C^n` map underlying a smooth embedding. -/
@[simp]
theorem coe_toContMDiffMap (f : SmoothEmbedding I J n M N) :
    ⇑f.toContMDiffMap = f := rfl

/-- The continuous map underlying a bundled smooth embedding. -/
abbrev toContinuousMap (f : SmoothEmbedding I J n M N) : C(M, N) :=
  ContinuousMap.ofClass f

@[simp]
theorem toContinuousMap_apply (f : SmoothEmbedding I J n M N) (x : M) :
    f.toContinuousMap x = f x :=
  rfl

@[simp]
theorem coe_toContinuousMap (f : SmoothEmbedding I J n M N) :
    ⇑f.toContinuousMap = f :=
  rfl

/-- The underlying continuous map determines a bundled smooth embedding. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : SmoothEmbedding I J n M N → C(M, N)) :=
  ContinuousMap.injective_ofClass

theorem toContinuousMap_inj {f g : SmoothEmbedding I J n M N} :
    (toContinuousMap f : C(M, N)) = toContinuousMap g ↔ f = g :=
  toContinuousMap_injective.eq_iff

/-- A bundled smooth embedding is a `C^n` map. -/
theorem contMDiff (f : SmoothEmbedding I J n M N) : ContMDiff I J n f :=
  f.toContMDiffMap.contMDiff

/-- A bundled smooth embedding satisfies Mathlib's smooth-embedding predicate. -/
theorem isSmoothEmbedding (f : SmoothEmbedding I J n M N) :
    Manifold.IsSmoothEmbedding I J n f :=
  f.isSmoothEmbedding_toFun

/-- A smooth embedding is determined by its underlying bundled smooth map. -/
theorem toContMDiffMap_injective :
    Function.Injective (toContMDiffMap : SmoothEmbedding I J n M N → C^n⟮I, M; J, N⟯) :=
  fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun h x

/-- Two smooth embeddings are equal exactly when their underlying bundled smooth maps are equal. -/
@[simp]
theorem toContMDiffMap_inj {f g : SmoothEmbedding I J n M N} :
    f.toContMDiffMap = g.toContMDiffMap ↔ f = g :=
  toContMDiffMap_injective.eq_iff

/-- A bundled smooth map comes from a smooth embedding exactly when it satisfies Mathlib's
smooth-embedding predicate. -/
theorem mem_range_toContMDiffMap_iff {f : C^n⟮I, M; J, N⟯} :
    f ∈ Set.range (toContMDiffMap : SmoothEmbedding I J n M N → C^n⟮I, M; J, N⟯) ↔
      Manifold.IsSmoothEmbedding I J n f := by
  constructor
  · rintro ⟨e, rfl⟩
    exact e.isSmoothEmbedding
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩

/-- A bundled smooth embedding is an immersion. -/
theorem isImmersion (f : SmoothEmbedding I J n M N) : Manifold.IsImmersion I J n f :=
  f.isSmoothEmbedding.isImmersion

/-- A bundled smooth embedding is a topological embedding. -/
theorem isEmbedding (f : SmoothEmbedding I J n M N) : IsEmbedding f :=
  f.isSmoothEmbedding.isEmbedding

/-- A bundled `C^n` smooth embedding (`n ≠ 0`) has injective `tangentMap`. -/
theorem tangentMap_injective (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) :
    Function.Injective (tangentMap I J (f : M → N)) :=
  f.isSmoothEmbedding.tangentMap_injective hn

/-- Bundle a map satisfying Mathlib's smooth-embedding predicate as a smooth embedding. -/
def ofIsSmoothEmbedding (f : M → N) (hf : Manifold.IsSmoothEmbedding I J n f) :
    SmoothEmbedding I J n M N where
  toContMDiffMap := ⟨f, hf.contMDiff⟩
  isSmoothEmbedding_toFun := hf

@[simp]
theorem coe_ofIsSmoothEmbedding (f : M → N) (hf : Manifold.IsSmoothEmbedding I J n f) :
    ⇑(ofIsSmoothEmbedding (I := I) (J := J) (n := n) f hf) = f := by
  rw [ofIsSmoothEmbedding.eq_def]
  rfl

@[simp]
theorem ofIsSmoothEmbedding_apply (f : M → N) (hf : Manifold.IsSmoothEmbedding I J n f) (x : M) :
    ofIsSmoothEmbedding (I := I) (J := J) (n := n) f hf x = f x := by
  rw [ofIsSmoothEmbedding.eq_def]
  rfl

/-- Two smooth embeddings are equal when their underlying functions are pointwise equal. -/
@[ext]
theorem ext (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The identity map as a bundled smooth embedding. -/
def id [IsManifold I n M] : SmoothEmbedding I I n M M where
  toContMDiffMap := ContMDiffMap.id (I := I) (M := M) (n := n)
  isSmoothEmbedding_toFun := Manifold.IsSmoothEmbedding.id

@[simp]
theorem id_apply [IsManifold I n M] (x : M) : (id (I := I) (n := n) (M := M)) x = x := by
  rfl

@[simp]
theorem coe_id [IsManifold I n M] :
    ⇑(id (I := I) (n := n) (M := M)) = _root_.id := by
  funext x
  exact id_apply (I := I) (n := n) x

/-- The underlying bundled smooth map of the identity embedding is the identity smooth map. -/
@[simp]
theorem toContMDiffMap_id [IsManifold I n M] :
    (SmoothEmbedding.id (I := I) (n := n) (M := M)).toContMDiffMap = ContMDiffMap.id := by
  apply ContMDiffMap.ext
  intro x
  simpa only [coe_toContMDiffMap, ContMDiffMap.id_apply] using
    SmoothEmbedding.id_apply (I := I) (n := n) x

/-- The inclusion of an open subset of a manifold as a bundled smooth embedding. -/
def ofOpens [IsManifold I n M] (s : TopologicalSpace.Opens M) :
    SmoothEmbedding I I n s M where
  toContMDiffMap :=
    ⟨Subtype.val, (Manifold.IsSmoothEmbedding.of_opens (I := I) (n := n) s).contMDiff⟩
  isSmoothEmbedding_toFun := Manifold.IsSmoothEmbedding.of_opens (I := I) (n := n) s

@[simp]
theorem ofOpens_apply [IsManifold I n M] (s : TopologicalSpace.Opens M) (x : s) :
    ofOpens (I := I) (n := n) s x = x := by
  rfl

@[simp]
theorem coe_ofOpens [IsManifold I n M] (s : TopologicalSpace.Opens M) :
    ⇑(ofOpens (I := I) (n := n) s) = Subtype.val := by
  funext x
  exact ofOpens_apply (I := I) (n := n) s x

/-- The product of two bundled smooth embeddings. -/
def prodMap [IsManifold I n M] [IsManifold J n N] [IsManifold I' n M'] [IsManifold J' n N']
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' n M' N') :
    SmoothEmbedding (I.prod I') (J.prod J') n (M × M') (N × N') where
  toContMDiffMap :=
    (f.toContMDiffMap.comp ContMDiffMap.fst).prodMk (g.toContMDiffMap.comp ContMDiffMap.snd)
  isSmoothEmbedding_toFun := f.isSmoothEmbedding.prodMap g.isSmoothEmbedding

@[simp]
theorem prodMap_apply [IsManifold I n M] [IsManifold J n N]
    [IsManifold I' n M'] [IsManifold J' n N']
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' n M' N') (x : M × M') :
    f.prodMap g x = (f x.1, g x.2) := by
  rfl

@[simp]
theorem coe_prodMap [IsManifold I n M] [IsManifold J n N] [IsManifold I' n M'] [IsManifold J' n N']
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' n M' N') :
    ⇑(f.prodMap g) = fun x => (f x.1, g x.2) := by
  funext x
  exact prodMap_apply f g x

/-- The underlying continuous map of a product of smooth embeddings is the product of the
underlying continuous maps. -/
@[simp]
theorem toContinuousMap_prodMap [IsManifold I n M] [IsManifold J n N]
    [IsManifold I' n M'] [IsManifold J' n N']
    (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I' J' n M' N') :
    (f.prodMap g).toContinuousMap = f.toContinuousMap.prodMap g.toContinuousMap := by
  ext x <;> simp [toContinuousMap_apply, prodMap_apply]

/-- The left coproduct inclusion as a bundled smooth embedding. -/
def sumInl {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    [IsManifold I n M] [IsManifold I n M₂] :
    SmoothEmbedding I I n M (M ⊕ M₂) where
  toContMDiffMap :=
    ⟨Sum.inl, (Manifold.IsSmoothEmbedding.sumInl (I := I) (n := n) (M := M) (M' := M₂)).contMDiff⟩
  isSmoothEmbedding_toFun := Manifold.IsSmoothEmbedding.sumInl (I := I) (n := n) (M := M) (M' := M₂)

@[simp]
theorem sumInl_apply {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    [IsManifold I n M] [IsManifold I n M₂] (x : M) :
    (sumInl (I := I) (n := n) (M := M) (M₂ := M₂)) x = Sum.inl x := by
  rfl

@[simp]
theorem coe_sumInl {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    [IsManifold I n M] [IsManifold I n M₂] :
    ⇑(sumInl (I := I) (n := n) (M := M) (M₂ := M₂)) = Sum.inl := by
  funext x
  exact sumInl_apply (I := I) (n := n) (M₂ := M₂) x

/-- The right coproduct inclusion as a bundled smooth embedding. -/
def sumInr {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    [IsManifold I n M] [IsManifold I n M₂] :
    SmoothEmbedding I I n M₂ (M ⊕ M₂) where
  toContMDiffMap :=
    ⟨Sum.inr, (Manifold.IsSmoothEmbedding.sumInr (I := I) (n := n) (M := M) (M' := M₂)).contMDiff⟩
  isSmoothEmbedding_toFun := Manifold.IsSmoothEmbedding.sumInr (I := I) (n := n) (M := M) (M' := M₂)

@[simp]
theorem sumInr_apply {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    [IsManifold I n M] [IsManifold I n M₂] (x : M₂) :
    (sumInr (I := I) (n := n) (M := M) (M₂ := M₂)) x = Sum.inr x := by
  rfl

@[simp]
theorem coe_sumInr {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    [IsManifold I n M] [IsManifold I n M₂] :
    ⇑(sumInr (I := I) (n := n) (M := M) (M₂ := M₂)) = Sum.inr := by
  funext x
  exact sumInr_apply (I := I) (n := n) (M := M) x

end SmoothEmbedding

open Manifold in
/-- **Slices of a product.** If the preferred chart of `M'` at `c` sends `c` to `0`, then the slice
`x ↦ (x, c)` of the product `M × M'` is a smooth embedding: in product charts it is `u ↦ (u, 0)`. -/
theorem isSmoothEmbedding_prodMkLeft_of_extChartAt_eq_zero [IsManifold I n M] [IsManifold I' n M']
    {c : M'} (hc : extChartAt I' c c = 0) :
    IsSmoothEmbedding I (I.prod I') n (fun x : M ↦ (x, c)) := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := F) fun x ↦ ?_, isEmbedding_prodMkLeft c⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt (by fun_prop)
    (ContinuousLinearEquiv.refl 𝕜 _) fun v hv ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearEquiv.refl_apply]
  rw [extChartAt_prod, PartialEquiv.prod_coe]
  simp only [hc, (extChartAt I x).right_inv hv]

/-- **Proper injective immersions are smooth embeddings.** A proper map is closed, so an injective
proper immersion is a closed topological embedding. -/
theorem _root_.Manifold.IsImmersion.isSmoothEmbedding_of_isProperMap {f : M → N}
    (hf : Manifold.IsImmersion I J n f) (hinj : Function.Injective f) (hp : IsProperMap f) :
    Manifold.IsSmoothEmbedding I J n f :=
  ⟨hf, (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hp.continuous hinj
    hp.isClosedMap).isEmbedding⟩

/-- Lowering the regularity order preserves smooth embeddings. -/
theorem _root_.Manifold.IsSmoothEmbedding.of_le {m : ℕ∞ω} {f : M → N}
    (h : Manifold.IsSmoothEmbedding I J m f) (hnm : n ≤ m) :
    Manifold.IsSmoothEmbedding I J n f :=
  ⟨h.isImmersion.of_le hnm, h.isEmbedding⟩

/-- An embedding with a complemented linear normal form in the preferred charts is a
smooth embedding. Source and target may have corners; the complement is explicit. -/
theorem _root_.Topology.IsEmbedding.isSmoothEmbedding_of_writtenInExtChartAt_eqOn
    [IsManifold I n M] [IsManifold J n N] {f : M → N} (hf : IsEmbedding f)
    (L : (E × F) ≃L[𝕜] E')
    (hL : ∀ x, Set.EqOn (writtenInExtChartAt I J x f) (L ∘ fun v ↦ (v, 0))
      (extChartAt I x).target) : Manifold.IsSmoothEmbedding I J n f := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := F) fun x ↦ ?_, hf⟩
  exact Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
    hf.continuous.continuousAt L (hL x)

/-- A continuous linear map with a continuous linear left inverse is a `C^n` embedding. -/
theorem _root_.ContinuousLinearMap.HasLeftInverse.isSmoothEmbedding {f : E →L[𝕜] E'}
    (hf : f.HasLeftInverse) : Manifold.IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, E') n f :=
  ⟨hf.isImmersion, hf.leftInverse_leftInverse.isEmbedding hf.leftInverse.continuous f.continuous⟩

/-- An injective continuous linear map into a finite-dimensional space over a complete field is a
`C^n` embedding. -/
theorem _root_.ContinuousLinearMap.isSmoothEmbedding_of_injective [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E'] {f : E →L[𝕜] E'} (hf : Function.Injective f) :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, E') n f :=
  (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hf).isSmoothEmbedding

end TauCeti
