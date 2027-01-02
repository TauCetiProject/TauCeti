/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Composing bundled smooth embeddings with local diffeomorphisms

`TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph` shows that the predicate
`Manifold.IsSmoothEmbedding` survives precomposition with a local diffeomorphism which is a
topological embedding, and postcomposition with a map which is a local diffeomorphism along a set
containing the image and a topological embedding on that set. This file packages these as
operations on the bundled type `TauCeti.SmoothEmbedding`, in the way
`TauCeti.SmoothEmbedding.compDiffeomorph` and `TauCeti.SmoothEmbedding.transDiffeomorph` package
composition with diffeomorphisms.

The basic example of the second operation is a chart: a smooth embedding whose image lies in the
source of a chart of the maximal atlas, read in that chart, is a smooth embedding into the model
space.

## Main definitions

* `TauCeti.SmoothEmbedding.compLocalDiffeomorph`: precompose with a local diffeomorphism which is a
  topological embedding.
* `TauCeti.SmoothEmbedding.transLocalDiffeomorph`: postcompose with a map which is a local
  diffeomorphism along a set containing the image, and a topological embedding on that set.
* `TauCeti.SmoothEmbedding.transChart`: read a smooth embedding in a chart of the maximal atlas
  whose source contains its image.
* `TauCeti.SmoothEmbedding.codRestrict`: a smooth embedding whose image lies in an open subset,
  as a smooth embedding into that open submanifold.
* `TauCeti.SmoothEmbedding.restrictOpens`: a smooth embedding restricted to an open subset of its
  source, with the same differential (`TauCeti.SmoothEmbedding.mfderiv_restrictOpens_apply`).

## Main results

* `TauCeti.SmoothEmbedding.isLocalDiffeomorph`: a smooth embedding of a boundaryless manifold
  into a manifold modelled on a space of the same finite dimension is a local diffeomorphism.
* `TauCeti.SmoothEmbedding.isOpenEmbedding`: under the same hypotheses, it is an open embedding.
-/

public section

noncomputable section

namespace TauCeti.SmoothEmbedding

open _root_.Manifold Set Topology TopologicalSpace
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {n : ℕ∞ω}

/-- Precompose a smooth embedding with a local diffeomorphism which is a topological embedding. -/
def compLocalDiffeomorph [IsManifold I n M'] (f : SmoothEmbedding I J n M N) (g : M' → M)
    (hg : IsLocalDiffeomorph I I n g) (hge : IsEmbedding g) : SmoothEmbedding I J n M' N :=
  ofIsSmoothEmbedding (f ∘ g) (isSmoothEmbedding_comp_isLocalDiffeomorph hg hge f.isSmoothEmbedding)

@[simp]
theorem coe_compLocalDiffeomorph [IsManifold I n M'] (f : SmoothEmbedding I J n M N) (g : M' → M)
    (hg : IsLocalDiffeomorph I I n g) (hge : IsEmbedding g) :
    ⇑(f.compLocalDiffeomorph g hg hge) = f ∘ g := by
  rw [compLocalDiffeomorph, coe_ofIsSmoothEmbedding]

@[simp]
theorem compLocalDiffeomorph_apply [IsManifold I n M'] (f : SmoothEmbedding I J n M N)
    (g : M' → M) (hg : IsLocalDiffeomorph I I n g) (hge : IsEmbedding g) (x : M') :
    f.compLocalDiffeomorph g hg hge x = f (g x) := by
  rw [coe_compLocalDiffeomorph, Function.comp_apply]

/-- Postcompose a smooth embedding with a map which is a local diffeomorphism at every point of a
set containing the image, and a topological embedding on that set. -/
def transLocalDiffeomorph [IsManifold J n P] (f : SmoothEmbedding I J n M N) (k : N → P)
    {s : Set N} (hk : ∀ y ∈ s, IsLocalDiffeomorphAt J J n k y)
    (hks : IsEmbedding (s.domRestrict k)) (hfs : range f ⊆ s) : SmoothEmbedding I J n M P :=
  ofIsSmoothEmbedding (k ∘ f)
    (isSmoothEmbedding_isLocalDiffeomorphAt_comp (fun x => hk _ (hfs (mem_range_self x))) hfs hks
      f.isSmoothEmbedding)

@[simp]
theorem coe_transLocalDiffeomorph [IsManifold J n P] (f : SmoothEmbedding I J n M N) (k : N → P)
    {s : Set N} (hk : ∀ y ∈ s, IsLocalDiffeomorphAt J J n k y)
    (hks : IsEmbedding (s.domRestrict k)) (hfs : range f ⊆ s) :
    ⇑(f.transLocalDiffeomorph k hk hks hfs) = k ∘ f := by
  rw [transLocalDiffeomorph, coe_ofIsSmoothEmbedding]

@[simp]
theorem transLocalDiffeomorph_apply [IsManifold J n P] (f : SmoothEmbedding I J n M N)
    (k : N → P) {s : Set N} (hk : ∀ y ∈ s, IsLocalDiffeomorphAt J J n k y)
    (hks : IsEmbedding (s.domRestrict k)) (hfs : range f ⊆ s) (x : M) :
    f.transLocalDiffeomorph k hk hks hfs x = k (f x) := by
  rw [coe_transLocalDiffeomorph, Function.comp_apply]

/-- A smooth embedding whose image lies in the source of a chart of the maximal atlas, read in
that chart: a smooth embedding into the model space. -/
def transChart [IsManifold J n G] (f : SmoothEmbedding I J n M N) {φ : OpenPartialHomeomorph N G}
    (hφ : φ ∈ IsManifold.maximalAtlas J n N) (hf : range f ⊆ φ.source) :
    SmoothEmbedding I J n M G :=
  f.transLocalDiffeomorph φ (fun _ hy => φ.isLocalDiffeomorphAt_of_mem_maximalAtlas hφ hy)
    φ.isOpenEmbedding_restrict.isEmbedding hf

@[simp]
theorem coe_transChart [IsManifold J n G] (f : SmoothEmbedding I J n M N)
    {φ : OpenPartialHomeomorph N G} (hφ : φ ∈ IsManifold.maximalAtlas J n N)
    (hf : range f ⊆ φ.source) : ⇑(f.transChart hφ hf) = φ ∘ f := by
  rw [transChart, coe_transLocalDiffeomorph]

@[simp]
theorem transChart_apply [IsManifold J n G] (f : SmoothEmbedding I J n M N)
    {φ : OpenPartialHomeomorph N G} (hφ : φ ∈ IsManifold.maximalAtlas J n N)
    (hf : range f ⊆ φ.source) (x : M) : f.transChart hφ hf x = φ (f x) := by
  rw [coe_transChart, Function.comp_apply]

/-- A smooth embedding with image in an open subset `U` stays a smooth embedding into the open
submanifold `U`. -/
theorem _root_.Manifold.IsSmoothEmbedding.codRestrict [IsManifold J n N] {f : M → N}
    (hf : Manifold.IsSmoothEmbedding I J n f) (U : Opens N) (h : ∀ x, f x ∈ U) :
    Manifold.IsSmoothEmbedding I J n fun x ↦ (⟨f x, h x⟩ : U) :=
  ⟨hf.isImmersion.codRestrict U h, hf.isEmbedding.codRestrict U h⟩

/-- A smooth embedding whose image lies in the open subset `U`, as a smooth embedding into the
open submanifold `U`. -/
def codRestrict [IsManifold J n N] (f : SmoothEmbedding I J n M N) (U : Opens N)
    (h : ∀ x, f x ∈ U) : SmoothEmbedding I J n M U :=
  ofIsSmoothEmbedding (fun x ↦ ⟨f x, h x⟩) (f.isSmoothEmbedding.codRestrict U h)

@[simp]
theorem val_codRestrict_apply [IsManifold J n N] (f : SmoothEmbedding I J n M N) (U : Opens N)
    (h : ∀ x, f x ∈ U) (x : M) : (f.codRestrict U h x : N) = f x := by
  rw [codRestrict, ofIsSmoothEmbedding_apply]

@[simp]
theorem val_comp_codRestrict [IsManifold J n N] (f : SmoothEmbedding I J n M N)
    (U : Opens N) (h : ∀ x, f x ∈ U) : Subtype.val ∘ f.codRestrict U h = f :=
  funext (f.val_codRestrict_apply U h)

/-- Corestricting a smooth embedding to an open subset does not change its differential. -/
@[simp]
theorem mfderiv_codRestrict_apply [IsManifold J n N] (f : SmoothEmbedding I J n M N)
    (U : Opens N) (h : ∀ x, f x ∈ U) (x : M) (v : TangentSpace I x) :
    mfderiv I J (f.codRestrict U h) x v = mfderiv I J f x v := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply, val_comp_codRestrict]

/-- The points of the open subset `U` lying on the image of `f` form the image of the
corestriction of `f` to `U`; the bundled form of `Set.range_codRestrict`. -/
theorem preimage_val_range_eq_range_codRestrict [IsManifold J n N]
    (f : SmoothEmbedding I J n M N) (U : Opens N) (h : ∀ x, f x ∈ U) :
    Subtype.val ⁻¹' range f = range (f.codRestrict U h) := by
  rw [codRestrict, coe_ofIsSmoothEmbedding]
  exact (range_codRestrict h).symm

/-- A smooth embedding restricted to an open subset `U` of its source. -/
def restrictOpens [IsManifold I n M] (f : SmoothEmbedding I J n M N) (U : Opens M) :
    SmoothEmbedding I J n U N :=
  ofIsSmoothEmbedding (f ∘ Subtype.val) (f.isSmoothEmbedding.comp_subtypeVal U)

@[simp]
theorem coe_restrictOpens [IsManifold I n M] (f : SmoothEmbedding I J n M N) (U : Opens M) :
    ⇑(f.restrictOpens U) = f ∘ Subtype.val := by
  rw [restrictOpens, coe_ofIsSmoothEmbedding]

@[simp]
theorem restrictOpens_apply [IsManifold I n M] (f : SmoothEmbedding I J n M N) (U : Opens M)
    (x : U) : f.restrictOpens U x = f x := by
  rw [coe_restrictOpens, Function.comp_apply]

/-- Restricting `f` to an open subset of its source does not change its differential. -/
theorem mfderiv_restrictOpens_apply [IsManifold I n M] (f : SmoothEmbedding I J n M N)
    (U : Opens M) (x : U) (v : TangentSpace I x) :
    mfderiv I J (f.restrictOpens U) x v = mfderiv I J f x v := by
  rw [coe_restrictOpens]
  exact Manifold.mfderiv_comp_subtype_val_apply v

/-- A function `Φ` of a point `y` of `N` and a linear map into `T_y N` takes the same value at the
point `f.restrictOpens U x` and differential of `f.restrictOpens U` as at `f x` and the
differential of `f`. These points are equal only propositionally, so this transports between them
in one step. -/
theorem apply_restrictOpens_mfderiv [IsManifold I n M] (f : SmoothEmbedding I J n M N)
    (U : Opens M) (x : U) {β : Sort*}
    (Φ : ∀ y : N, (TangentSpace I x →L[𝕜] TangentSpace J y) → β) :
    Φ (f.restrictOpens U x) (mfderiv I J (f.restrictOpens U) x) = Φ (f x) (mfderiv I J f x) := by
  rw [coe_restrictOpens]
  exact congrArg (Φ (f x)) (ContinuousLinearMap.ext Manifold.mfderiv_comp_subtype_val_apply)

section InverseFunctionTheorem

variable {𝕂 : Type*} [RCLike 𝕂] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {K : ModelWithCorners 𝕂 F H}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕂 F'] [FiniteDimensional 𝕂 F']
  {K' : ModelWithCorners 𝕂 F' G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]
  [IsManifold K n X] [IsManifold K' n Y] [BoundarylessManifold K X]

/-- A smooth embedding of a boundaryless manifold into a manifold modelled on a space of the same
finite dimension is a local diffeomorphism. -/
theorem isLocalDiffeomorph (f : SmoothEmbedding K K' n X Y)
    (hd : Module.finrank 𝕂 F = Module.finrank 𝕂 F') (hn : 1 ≤ n) :
    IsLocalDiffeomorph K K' n f :=
  f.isImmersion.isLocalDiffeomorph hd hn

/-- A smooth embedding of a boundaryless manifold into a manifold modelled on a space of the same
finite dimension is an open embedding. -/
theorem isOpenEmbedding (f : SmoothEmbedding K K' n X Y)
    (hd : Module.finrank 𝕂 F = Module.finrank 𝕂 F') (hn : 1 ≤ n) : IsOpenEmbedding f := by
  rw [isOpenEmbedding_iff_isEmbedding_isOpenMap]
  exact ⟨f.isEmbedding, (f.isLocalDiffeomorph hd hn).isOpenMap⟩

end InverseFunctionTheorem

end TauCeti.SmoothEmbedding
