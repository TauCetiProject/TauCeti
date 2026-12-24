/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap

/-!
# Sections into a vector bundle supported in a fixed set

Let `M` be a manifold modelled on `I` and `V` a vector bundle over `M` with model fiber `F`. A
`C^n` map `S : M → TotalSpace F V` is the graph of a section when it lies over the identity of
`M`, and it has support in a set `K ⊆ M` when it agrees with the zero section outside `K`. The
support-stage charts of the diagonal on compactly supported symplectic maps read such supported
sections, and `Set.SupportedSection F V K` bundles them as a subtype of the `C^n` maps. The zero
section itself is `Set.zeroSupportedSection F V K`.

## Main definitions

* `Set.supportedSections`: the `C^n` maps `M → TotalSpace F V` that lie over the identity of `M`
  and equal the zero section outside `K`.
* `Set.SupportedSection`: the subtype of supported sections represented by their graphs.
* `Set.zeroSupportedSection`: the zero section as a supported section.

## Main results

* `Set.mem_supportedSections`: membership is the pointwise vanishing condition off `K` together
  with the section condition.
* `Set.supportedSections_mono`: supported sections increase with the supporting set.
* `Set.supportedSection_proj`: a supported section lies over the identity of `M`.
* `ContMDiffSection.toContMDiffMap_mem_supportedSections_iff`: the graph of a section is a
  supported section exactly when the section vanishes off `K`.
* `Set.zeroSupportedSection_val`: the underlying map of the zero supported section is the zero
  section.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11 (the zero section of a vector bundle, and its use for the cotangent
  bundle).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V]

section Zero

variable [∀ x, Zero (V x)]

/-- **Supported sections into a vector bundle.** The `C^n` maps `M → TotalSpace F V` that lie
over the identity of `M` and equal the zero section of the bundle `V` outside a set `K`. For a
compact `K` these are the graphs of the sections with support in `K`. -/
def supportedSections (K : Set M) :
    Set C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ :=
  {S | (∀ x ∉ K, S x = zeroSection F V x) ∧ ∀ x, (S x).proj = x}

/-- Membership in `supportedSections` is the pointwise vanishing condition off `K` together with
the condition of lying over the identity of `M`. -/
@[simp]
theorem mem_supportedSections {K : Set M}
    {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯} :
    S ∈ supportedSections (I := I) (n := n) (F := F) (V := V) K ↔
      (∀ x ∉ K, S x = zeroSection F V x) ∧ ∀ x, (S x).proj = x :=
  Iff.rfl

/-- Supported sections increase with the supporting set. -/
theorem supportedSections_mono {K K' : Set M} (h : K ⊆ K') :
    supportedSections (I := I) (n := n) (F := F) (V := V) K ⊆
      supportedSections (I := I) (n := n) (F := F) (V := V) K' :=
  fun _ hS ↦ ⟨fun x hx ↦ hS.1 x fun hxK ↦ hx (h hxK), hS.2⟩

/-- Supported sections of a vector bundle in a set `K`, bundled as a subtype of their graphs in
the `C^n` maps `M → TotalSpace F V`; a supported section lies over the identity of `M` and agrees
with the zero section outside `K` (`Set.supportedSections`). -/
abbrev SupportedSection (K : Set M) :=
  {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ //
    S ∈ supportedSections (I := I) (n := n) (F := F) (V := V) K}

/-- A supported section lies over the identity of `M`. -/
@[simp]
theorem supportedSection_proj {K : Set M}
    (S : SupportedSection (I := I) (n := n) (F := F) (V := V) K) (x : M) :
    (S.val x).proj = x :=
  (mem_supportedSections.1 S.property).2 x

/-- The graph of a section is a supported section exactly when the section vanishes off `K`. -/
@[simp 1100]
theorem _root_.ContMDiffSection.toContMDiffMap_mem_supportedSections_iff
    {K : Set M} {s : Cₛ^n⟮I; F, V⟯} :
    s.toContMDiffMap ∈ supportedSections (I := I) (n := n) (F := F) (V := V) K ↔
      ∀ x ∉ K, s x = 0 := by
  constructor
  · intro h x hx
    have hx' := (mem_supportedSections.1 h).1 x hx
    rw [ContMDiffSection.toContMDiffMap_apply] at hx'
    have hx'' : (⟨x, s x⟩ : TotalSpace F V) = ⟨x, (0 : V x)⟩ := by
      simpa [zeroSection] using hx'
    exact Bundle.TotalSpace.mk_inj.1 hx''
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
    · rw [ContMDiffSection.toContMDiffMap_apply, h x hx]
      rfl
    · rw [ContMDiffSection.toContMDiffMap_apply]

end Zero

section Bundle

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- The zero section of a vector bundle, as a supported section. -/
def zeroSupportedSection (K : Set M) :
    SupportedSection (I := I) (n := n) (F := F) (V := V) K :=
  ⟨(0 : ContMDiffSection I F n V).toContMDiffMap,
    mem_supportedSections.mpr ⟨fun x _ ↦
      ContMDiffSection.toContMDiffMap_zero_apply (I := I) (F := F) (V := V) x,
      fun x ↦ by
        rw [ContMDiffSection.toContMDiffMap_zero_apply]
        rfl⟩⟩

/-- The underlying map of the zero supported section is the zero section. -/
@[simp]
theorem zeroSupportedSection_val (K : Set M) :
    (zeroSupportedSection (I := I) (n := n) (F := F) (V := V) K).val =
      (0 : ContMDiffSection I F n V).toContMDiffMap := by
  rw [zeroSupportedSection.eq_1]

end Bundle

end Set
