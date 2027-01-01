/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Logarithmic.Generators
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Smooth forms with logarithmic singularities

Let `X` be an open subset of a complex manifold `M`, typically the complement of a divisor with
normal crossings. A smooth form on `X` has logarithmic singularities along the boundary `M ∖ X` if,
near every point of `M`, it is a polynomial in the forms `log |f|²`, `df / f` and its conjugate,
with coefficients that are smooth across the boundary; here `f` runs through the holomorphic
functions whose zeros lie in the boundary. This file defines these forms, as a subalgebra of the
smooth forms on `X`, and proves that they are local on `M` and functorial for holomorphic maps of
pairs.

The usual definition allows for `f` only the coordinate functions `z₁, …, zᵣ` of a chart in which
the boundary is `z₁ ⋯ zᵣ = 0`. Allowing every holomorphic function without zeros in `X` makes the
definition independent of charts, and makes pullback immediate: a local equation of the boundary
pulls back to a function without zeros in the preimage of `X`. Forms which are logarithmic in terms
of coordinates are logarithmic here (`TauCeti.isLogarithmicAt_of_mem_logAdjoin`). The definition
makes sense for every open subset `X`, without any condition on its complement.

A form is a direct sum of forms of all degrees, and algebras are subalgebras of
`⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k`, so equality of logarithmic forms is equality of forms on `X`.

## Main definitions

* `TauCeti.pairPullback`: pullback of forms on `X` along a holomorphic map of pairs
  `(N, Y) → (M, X)`, that is, a holomorphic map `g : N → M` with `g(Y) ⊆ X`.
* `TauCeti.IsLogarithmicAt`: being logarithmic at a point of `M`.
* `TauCeti.logForms`: the algebra of the forms on `X` which are logarithmic at every point of `M`.

## Main results

* `TauCeti.mem_logForms_iff_restrictForms`: being logarithmic can be checked on an open cover.
* `TauCeti.pairPullback_mem_logForms`: pullback along maps of pairs preserves logarithmic forms.
* `TauCeti.logForms_top`: if the boundary is empty, every smooth form is logarithmic.

## References

* J. I. Burgos, *A C^∞ logarithmic Dolbeault complex*, Compositio Mathematica 92 (1994), 61–86, §2.
* J. I. Burgos Gil, J. Kramer and U. Kühn, *Cohomological arithmetic Chow rings*, Journal of the
  Institute of Mathematics of Jussieu 6 (2007), 1–172, §5.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Manifold DirectSum TauCeti.ComplexManifold

namespace TauCeti

open Hodge SmoothForm SmoothAlmostComplexStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℂ, F) ∞ P]
  {X : Opens M} {Y : Opens N} {g : N → M}

/-! ### Pullback along maps of pairs -/

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem mdifferentiable_subtypeVal (U : Opens M) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → M) :=
  (contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero

/-- The restriction of a map `g : N → M` with `g(Y) ⊆ X` to the open subsets `Y` and `X`. -/
abbrev pairMap (g : N → M) (h : MapsTo g Y X) (y : Y) : X := ⟨g y, h y.property⟩

/-- The restriction of a holomorphic map of pairs to the open subsets is holomorphic. -/
theorem mdifferentiable_pairMap (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g)
    (h : MapsTo g Y X) : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) (pairMap g h) := by
  have : IsManifold 𝓘(ℂ, E) 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E') 1 N := .of_le (n := ∞) (by simp)
  exact (hg.contMDiff.restrict_of_val_eq (n := 1) fun _ ↦ rfl).mdifferentiable one_ne_zero

/-- Pullback of the smooth forms on `X` along a holomorphic map `g : N → M` with `g(Y) ⊆ X`, giving
smooth forms on `Y`. -/
def pairPullback (g : N → M) (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X) :
    (⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) →ₐ[ℂ] ⨁ k, SmoothForm 𝓘(ℝ, E') Y ℂ k :=
  mpullbackAlgHom ℂ ℂ (pairMap g h) (mdifferentiable_pairMap hg h).contMDiff_real

/-- Pullback along a map of pairs is the pullback of forms along its restriction `Y → X`. -/
theorem pairPullback_eq_mpullbackAlgHom (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g)
    (h : MapsTo g Y X) : pairPullback g hg h =
      mpullbackAlgHom ℂ ℂ (pairMap g h) (mdifferentiable_pairMap hg h).contMDiff_real :=
  (rfl)

/-- Pullback along the identity is the identity. -/
@[simp]
theorem pairPullback_id (h : MapsTo id (X : Set M) X) :
    pairPullback id mdifferentiable_id h = AlgHom.id ℂ (⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) :=
  mpullbackAlgHom_id

/-- Pullback along a composition of maps of pairs is the composition of the pullbacks. -/
theorem pairPullback_comp {Z : Opens P} {f : M → P} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f)
    (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (hXZ : MapsTo f X Z) (hYX : MapsTo g Y X) :
    pairPullback (f ∘ g) (hf.comp hg) (hXZ.comp hYX) =
      (pairPullback g hg hYX).comp (pairPullback f hf hXZ) :=
  mpullbackAlgHom_comp (pairMap g hYX) (pairMap f hXZ) _ _

/-- The part `X ∩ U` of `X` in an open subset `U`, as an open subset of the manifold `U`. -/
abbrev traceOpens (X U : Opens M) : Opens U := Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ X

/-- The inclusion of `U` maps `X ∩ U` to `X`. -/
theorem mapsTo_subtypeVal_traceOpens (X U : Opens M) :
    MapsTo (Subtype.val : U → M) (traceOpens X U) X :=
  fun _ h ↦ h

/-- The restriction to `X ∩ U` of the forms on `X`, where `X ∩ U` is regarded as an open subset
of the complex manifold `U`. -/
abbrev restrictForms (X U : Opens M) :
    (⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) →ₐ[ℂ] ⨁ k, SmoothForm 𝓘(ℝ, E) (traceOpens X U) ℂ k :=
  pairPullback (Subtype.val : U → M) ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero)
    (mapsTo_subtypeVal_traceOpens X U)

/-! ### Logarithmic forms -/

/-- A smooth form `η` on an open subset `X` of a complex manifold `M` is *logarithmic at* `x : M`
if `x` has an open neighbourhood `U` such that the restriction of `η` to `X ∩ U` lies in the algebra
generated by the smooth forms on `U` and by the forms `log |f|²`, `dlog f` and `conj (dlog f)` of
the holomorphic functions `f` on `U` without zeros in `X ∩ U`. -/
def IsLogarithmicAt (X : Opens M) (η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) (x : M) : Prop :=
  ∃ U : Opens M, x ∈ U ∧ restrictForms X U η ∈
    logAdjoin (M := U) univ (Subtype.val : traceOpens X U → U)
      ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero)

/-- The definition of forms logarithmic at a point. -/
theorem isLogarithmicAt_iff {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M} :
    IsLogarithmicAt X η x ↔ ∃ U : Opens M, x ∈ U ∧ restrictForms X U η ∈
      logAdjoin (M := U) univ (Subtype.val : traceOpens X U → U)
        ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero) :=
  Iff.rfl

/-- A form is logarithmic at `x` if, on a neighbourhood `U` of `x`, it lies in the algebra generated
by the smooth forms on `U` and the logarithmic forms of some given holomorphic functions, for
example of the coordinates `z₁, …, zᵣ` if the boundary is given by `z₁ ⋯ zᵣ = 0` in `U`. -/
theorem isLogarithmicAt_of_mem_logAdjoin {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    {U : Opens M} (hxU : x ∈ U) {𝓕 : Set (U → ℂ)}
    (hη : restrictForms X U η ∈ logAdjoin 𝓕 (Subtype.val : traceOpens X U → U)
      ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero)) : IsLogarithmicAt X η x :=
  ⟨U, hxU, logAdjoin_mono (subset_univ 𝓕) hη⟩

/-- Membership in the algebra of logarithmic forms is inherited along maps over `M`. -/
private theorem pairPullback_mem_logAdjoin_of_comp {W : Opens P} {a : N → M} {a' : P → M}
    {s : N → P} (ha' : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) a')
    (hs : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, F) s) (hW : MapsTo a' W X) (hYW : MapsTo s Y W)
    (ha : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) a) (hY : MapsTo a Y X) (hcomp : a' ∘ s = a)
    {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k}
    (hη : pairPullback a' ha' hW η ∈
      logAdjoin univ (Subtype.val : W → P) (mdifferentiable_subtypeVal W)) :
    pairPullback a ha hY η ∈
      logAdjoin univ (Subtype.val : Y → N) (mdifferentiable_subtypeVal Y) := by
  subst hcomp
  rw [pairPullback_comp ha' hs hW hYW, AlgHom.comp_apply]
  exact mpullbackAlgHom_mem_logAdjoin_of_comp_eq (mdifferentiable_pairMap hs hYW) hs rfl
    (fun _ _ ↦ mem_univ _) hη

/-- Two forms logarithmic at `x` lie in the algebra of logarithmic forms on a common
neighbourhood. -/
private theorem exists_restrictForms_mem_logAdjoin {η θ : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : M}
    (hη : IsLogarithmicAt X η x) (hθ : IsLogarithmicAt X θ x) : ∃ U : Opens M, x ∈ U ∧
      restrictForms X U η ∈ logAdjoin (M := U) univ (Subtype.val : traceOpens X U → U)
        (mdifferentiable_subtypeVal _) ∧
      restrictForms X U θ ∈ logAdjoin (M := U) univ (Subtype.val : traceOpens X U → U)
        (mdifferentiable_subtypeVal _) := by
  obtain ⟨U, hxU, hU⟩ := hη
  obtain ⟨V, hxV, hV⟩ := hθ
  have hle {W W' : Opens M} (h : W ≤ W') {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k}
      (hη : restrictForms X W' η ∈ logAdjoin (M := W') univ (Subtype.val : traceOpens X W' → W')
        (mdifferentiable_subtypeVal _)) :
      restrictForms X W η ∈ logAdjoin (M := W) univ (Subtype.val : traceOpens X W → W)
        (mdifferentiable_subtypeVal _) :=
    pairPullback_mem_logAdjoin_of_comp _ ((contMDiff_inclusion h (n := 1)).mdifferentiable
      one_ne_zero) _ (fun _ h ↦ h) (mdifferentiable_subtypeVal W)
      (mapsTo_subtypeVal_traceOpens X W) rfl hη
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, hle inf_le_left hU, hle inf_le_right hV⟩

/-- **Pullback of logarithmic forms.** If `η` is logarithmic at `g x`, then its pullback along `g`
is logarithmic at `x`. -/
theorem IsLogarithmicAt.pairPullback {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {x : N}
    (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    (hη : IsLogarithmicAt X η (g x)) : IsLogarithmicAt Y (TauCeti.pairPullback g hg h η) x := by
  obtain ⟨U, hxU, hU⟩ := hη
  let V : Opens N := Opens.comap ⟨g, hg.continuous⟩ U
  have hV := mdifferentiable_subtypeVal (E := E') V
  refine ⟨V, hxU, ?_⟩
  rw [restrictForms, ← AlgHom.comp_apply,
    ← pairPullback_comp hg hV h (mapsTo_subtypeVal_traceOpens Y V)]
  exact pairPullback_mem_logAdjoin_of_comp (mdifferentiable_subtypeVal U)
    (s := pairMap (Y := V) (X := U) g fun _ h ↦ h) (mdifferentiable_pairMap hg fun _ h ↦ h)
    (fun _ h ↦ h) (fun y hy ↦ h hy) (hg.comp hV) _ rfl hU

/-- **Being logarithmic is a local condition**: it can be checked on an open neighbourhood. -/
theorem isLogarithmicAt_restrictForms_iff {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} {U : Opens M}
    (x : U) : IsLogarithmicAt (traceOpens X U) (restrictForms X U η) x ↔ IsLogarithmicAt X η x := by
  constructor
  swap
  · exact fun h ↦ h.pairPullback (x := x) (mdifferentiable_subtypeVal U)
      (mapsTo_subtypeVal_traceOpens X U)
  intro h
  obtain ⟨V, hxV, hV⟩ := isLogarithmicAt_iff.1 h
  let W : Opens M := ⟨Subtype.val '' (V : Set U), U.isOpen.isOpenMap_subtypeVal _ V.isOpen⟩
  have hWU (y : W) : (y : M) ∈ U := by
    obtain ⟨z, -, hz⟩ := y.property
    exact hz ▸ z.property
  have hWV (y : W) : (⟨y, hWU y⟩ : U) ∈ V := by
    obtain ⟨z, hzV, hz⟩ := y.property
    exact (Subtype.ext hz : z = ⟨y, hWU y⟩) ▸ hzV
  refine ⟨W, ⟨x, hxV, rfl⟩, ?_⟩
  rw [restrictForms, restrictForms, ← AlgHom.comp_apply, ← pairPullback_comp
    (mdifferentiable_subtypeVal U) (mdifferentiable_subtypeVal V)
    (mapsTo_subtypeVal_traceOpens X U) (mapsTo_subtypeVal_traceOpens (traceOpens X U) V)] at hV
  have hWV' : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) fun y : W ↦ (⟨⟨y, hWU y⟩, hWV y⟩ : V) := by
    have h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 fun y : W ↦ (⟨⟨y, hWU y⟩, hWV y⟩ : V) :=
      (ContMDiff.subtypeVal_comp_iff V _).1 <|
        (ContMDiff.subtypeVal_comp_iff U _).1 contMDiff_subtypeVal
    exact h.mdifferentiable one_ne_zero
  exact pairPullback_mem_logAdjoin_of_comp _ hWV' _ (fun _ h ↦ h) (mdifferentiable_subtypeVal W)
    (mapsTo_subtypeVal_traceOpens X W) rfl hV

/-- The smooth forms on `X` which are logarithmic at every point of `M`, as a subalgebra of all
smooth forms on `X`. If `X` is the complement of a divisor with normal crossings, these are the
smooth forms with logarithmic singularities along the divisor. -/
def logForms (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (X : Opens M) : Subalgebra ℂ (⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k) where
  carrier := {η | ∀ x, IsLogarithmicAt X η x}
  algebraMap_mem' r x := ⟨⊤, trivial, by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
  add_mem' hη hθ x := by
    obtain ⟨U, hxU, hU, hU'⟩ := exists_restrictForms_mem_logAdjoin (hη x) (hθ x)
    exact ⟨U, hxU, by rw [map_add]; exact add_mem hU hU'⟩
  mul_mem' hη hθ x := by
    obtain ⟨U, hxU, hU, hU'⟩ := exists_restrictForms_mem_logAdjoin (hη x) (hθ x)
    exact ⟨U, hxU, by rw [map_mul]; exact mul_mem hU hU'⟩

/-- A form belongs to `logForms E X` if it is logarithmic at every point. -/
theorem mem_logForms {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} :
    η ∈ logForms E X ↔ ∀ x, IsLogarithmicAt X η x :=
  Iff.rfl

/-- **Locality of logarithmic forms.** A form on `X` is logarithmic exactly when its restrictions to
the members of an open cover of `M` are. Since smooth forms on `X` glue, so do logarithmic forms. -/
theorem mem_logForms_iff_restrictForms {κ : Sort*} {U : κ → Opens M} (hU : ∀ x, ∃ i, x ∈ U i)
    {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} :
    η ∈ logForms E X ↔ ∀ i, restrictForms X (U i) η ∈ logForms E (traceOpens X (U i)) := by
  refine ⟨fun h i x ↦ (isLogarithmicAt_restrictForms_iff x).2 (h x), fun h x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hU x
  exact (isLogarithmicAt_restrictForms_iff ⟨x, hi⟩).1 (h i ⟨x, hi⟩)

/-- **Pullback of logarithmic forms.** Pullback along a holomorphic map `g : N → M` with
`g(Y) ⊆ X` carries logarithmic forms to logarithmic forms. -/
theorem pairPullback_mem_logForms (hg : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) g) (h : MapsTo g Y X)
    {η : ⨁ k, SmoothForm 𝓘(ℝ, E) X ℂ k} (hη : η ∈ logForms E X) :
    pairPullback g hg h η ∈ logForms E' Y :=
  fun x ↦ (hη (g x)).pairPullback hg h

/-- The algebra generated by the smooth forms on `M` and by the logarithmic forms of the holomorphic
functions on `M` without zeros in `X` consists of logarithmic forms. -/
theorem logAdjoin_le_logForms :
    logAdjoin univ (Subtype.val : X → M) ((contMDiff_subtypeVal (n := 1)).mdifferentiable
      one_ne_zero) ≤ logForms E X := fun η hη x ↦
  ⟨⊤, trivial, pairPullback_mem_logAdjoin_of_comp (W := X) (a' := id) mdifferentiable_id
    (mdifferentiable_subtypeVal ⊤) (mapsTo_id _) (fun _ h ↦ h) _ _ rfl
    (by rwa [pairPullback_id, AlgHom.id_apply])⟩

/-- Smooth forms on `M` restrict to logarithmic forms on `X`. -/
theorem mpullbackAlgHom_subtypeVal_mem_logForms (φ : ⨁ k, SmoothForm 𝓘(ℝ, E) M ℂ k) :
    mpullbackAlgHom ℂ ℂ (Subtype.val : X → M) contMDiff_subtypeVal φ ∈ logForms E X :=
  logAdjoin_le_logForms (mpullbackAlgHom_mem_logAdjoin φ)

/-- The forms `log |f|²`, `dlog f` and `conj (dlog f)` are logarithmic, for a holomorphic function
`f` on `M` without zeros in `X`. -/
theorem logFormsOf_subset_logForms {f : M → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f)
    (h₀ : ∀ y, (f ∘ (Subtype.val : X → M)) y ≠ 0) :
    logFormsOf (f ∘ (Subtype.val : X → M)) (hf.comp ((contMDiff_subtypeVal (n := 1)).mdifferentiable
      one_ne_zero)) h₀ ⊆ logForms E X :=
  (logFormsOf_subset_logAdjoin (mem_univ f) hf h₀).trans logAdjoin_le_logForms

/-- If the boundary is empty, every smooth form is logarithmic. -/
@[simp]
theorem logForms_top : logForms E (⊤ : Opens M) = ⊤ := by
  refine eq_top_iff.2 fun η _ ↦ ?_
  have hs : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) fun x : M ↦ (⟨x, trivial⟩ : (⊤ : Opens M)) :=
    ((ContMDiff.subtypeVal_comp_iff ⊤ _).1 (contMDiff_id (n := 1))).mdifferentiable one_ne_zero
  have h := mpullbackAlgHom_subtypeVal_mem_logForms (X := (⊤ : Opens M))
    (mpullbackAlgHom ℂ ℂ _ hs.contMDiff_real η)
  rw [← AlgHom.comp_apply, ← mpullbackAlgHom_comp] at h
  have hid : mpullbackAlgHom ℂ ℂ (id : (⊤ : Opens M) → (⊤ : Opens M)) contMDiff_id η = η := by
    rw [mpullbackAlgHom_id, AlgHom.id_apply]
  exact hid ▸ h

end TauCeti
