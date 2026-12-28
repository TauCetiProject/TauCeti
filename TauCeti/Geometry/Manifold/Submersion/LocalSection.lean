/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Prod
public import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Smooth local sections

A `C^n` **local section** of a map `f : M → N` of manifolds (`TauCeti.LocalSection I J n f`) is a
`C^n` map `σ : U → M` on an open subset `U` of `N` with `f (σ u) = u`. Bundling the section with its
domain, an open submanifold of `N`, allows the family of all local sections of `f` to index an
atlas. If the model of `M` has no boundary, then a map which is a submersion at `x` has a local
section through `x` (`Manifold.IsSubmersionAt.exists_localSection_apply_eq`), and a submersion has
one through every point of `M` (`Manifold.IsSubmersion.exists_localSection_apply_eq`). For maps
`p : M → C` and `q : Y → C` of sets, a point `(x, y)` of the fibre product `M ×_C Y` then lies in
the image of `{(u, y) | p (σ u) = q y}` for a local section `σ`
(`Manifold.IsSubmersionAt.exists_mapPullback_localSection_eq`).

## Main definitions

* `TauCeti.LocalSection I J n f`: the `C^n` local sections of `f`.

## Main results

* `Manifold.IsSubmersionAt.exists_localSection_apply_eq`,
  `Manifold.IsSubmersion.exists_localSection_apply_eq`: a submersion whose source has a boundaryless
  model has a local section through every point.
* `Manifold.IsSubmersionAt.exists_mapPullback_localSection_eq`: the pullbacks along local sections
  cover a fibre product.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer (2013), Theorem 4.26 (the local
  section theorem).
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F G) (n : ℕ∞ω)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

namespace TauCeti

/-- A `C^n` **local section** of `f : M → N`: a `C^n` map `σ` from an open subset of `N` to `M`
with `f (σ u) = u`. -/
structure LocalSection (f : M → N) where
  /-- The open subset of `N` on which the section is defined. -/
  domain : TopologicalSpace.Opens N
  /-- The underlying map of a local section. -/
  toFun : domain → M
  /-- A local section is `C^n`. -/
  contMDiff_toFun : ContMDiff J I n toFun
  /-- A local section is a right inverse of `f` on its domain. -/
  map_toFun (u : domain) : f (toFun u) = u

namespace LocalSection

variable {I J n} {f : M → N}

instance : CoeFun (LocalSection I J n f) fun σ ↦ σ.domain → M := ⟨toFun⟩

/-- A local section is `C^n`. -/
protected theorem contMDiff (σ : LocalSection I J n f) : ContMDiff J I n σ :=
  σ.contMDiff_toFun

/-- A local section is a right inverse of `f` on its domain. -/
theorem map_apply (σ : LocalSection I J n f) (u : σ.domain) : f (σ u) = u :=
  σ.map_toFun u

/-- The composite of `f` with a local section is the inclusion of the domain of the section. -/
@[simp]
theorem comp_coe (σ : LocalSection I J n f) : f ∘ σ = Subtype.val :=
  funext σ.map_apply

end LocalSection

end TauCeti

/-- **Local sections of a submersion.** A map from a manifold with boundaryless model which is a
`C^n` submersion at `x` has a `C^n` local section through `x`. -/
theorem Manifold.IsSubmersionAt.exists_localSection_apply_eq {I : ModelWithCorners 𝕜 E H}
    [I.Boundaryless] {J : ModelWithCorners 𝕜 F G} {n : ℕ∞ω} {f : M → N} {x : M}
    (hf : Manifold.IsSubmersionAt I J n f x) :
    ∃ (σ : TauCeti.LocalSection I J n f) (u : σ.domain), σ u = x := by
  obtain ⟨U, hU, hxU, s, hsx, hs, hfs⟩ := hf.exists_contMDiffOn_section
  exact ⟨⟨⟨U, hU⟩, fun u ↦ s u, hs.comp_contMDiff contMDiff_subtypeVal fun u ↦ u.property,
    fun u ↦ hfs u u.property⟩, ⟨f x, hxU⟩, hsx⟩

/-- **Pullbacks along local sections cover a fibre product.** Let `f` be a map from a manifold `M`
with boundaryless model, and let `z = (x, y)` be a point of a fibre product `M ×_C Y`. If `f` is a
`C^n` submersion at `x`, then `z` is the image of a point of `{(u, y) | p (σ u) = q y}` under
`(u, y) ↦ (σ u, y)` for some `C^n` local section `σ` of `f`. -/
theorem Manifold.IsSubmersionAt.exists_mapPullback_localSection_eq {I : ModelWithCorners 𝕜 E H}
    [I.Boundaryless] {J : ModelWithCorners 𝕜 F G} {n : ℕ∞ω} {f : M → N} {C Y : Type*}
    {p : M → C} {q : Y → C} (z : {z : M × Y // p z.1 = q z.2})
    (hf : Manifold.IsSubmersionAt I J n f z.val.1) :
    ∃ (σ : TauCeti.LocalSection I J n f) (w : {w : σ.domain × Y // p (σ w.1) = q w.2}),
      Function.mapPullback (f₁ := fun u ↦ p (σ u)) (g₁ := q) σ id id rfl rfl w = z := by
  obtain ⟨σ, u, hu⟩ := hf.exists_localSection_apply_eq
  exact ⟨σ, ⟨(u, z.val.2), (congrArg p hu).trans z.property⟩, Subtype.ext (Prod.ext hu rfl)⟩

/-- A `C^n` submersion from a manifold with boundaryless model has a `C^n` local section through
every point of its source. -/
theorem Manifold.IsSubmersion.exists_localSection_apply_eq {I : ModelWithCorners 𝕜 E H}
    [I.Boundaryless] {J : ModelWithCorners 𝕜 F G} {n : ℕ∞ω} {f : M → N}
    (hf : Manifold.IsSubmersion I J n f) (x : M) :
    ∃ (σ : TauCeti.LocalSection I J n f) (u : σ.domain), σ u = x :=
  (hf.isSubmersionAt x).exists_localSection_apply_eq
