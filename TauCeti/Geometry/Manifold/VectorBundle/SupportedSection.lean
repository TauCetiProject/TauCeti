/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

/-!
# Sections into a vector bundle supported in a fixed set

Let `M` be a manifold modelled on `I` and `V` a vector bundle over `M` with model fiber `F`. A
`C^n` map `S : M → TotalSpace F V` is the graph of a section when it lies over the identity of
`M`, and it has support in a set `K ⊆ M` when it agrees with the zero section outside `K`. The
support-stage charts of the diagonal on compactly supported symplectic maps read such supported
sections, and `Set.SupportedSection I F n V K` bundles them as a subtype of the `C^n` maps. The
zero section itself is `Set.zeroSupportedSection I F n V K`.

## Main definitions

* `Set.supportedSections`: the `C^n` maps `M → TotalSpace F V` that lie over the identity of `M`
  and equal the zero section outside `K`.
* `Set.SupportedSection`: the subtype of supported sections represented by their graphs.
* `Set.zeroSupportedSection`: the zero section as a supported section.

## Main results

* `Set.mem_supportedSections`: membership is the pointwise vanishing condition off `K` together
  with the section condition.
* `Set.mem_supportedSections_iff_exists_section`: a `C^n` map into the total space is a supported
  section exactly when it is the graph of a section vanishing off `K`.
* `Set.supportedSections_mono`: supported sections increase with the supporting set.
* `Set.supportedSection_proj`: a supported section lies over the identity of `M`.
* `Set.supportedSection_apply_eq_zeroSection`: a supported section equals the zero section off `K`.
* `ContMDiffSection.toContMDiffMap_mem_supportedSections_iff`: the graph of a section is a
  supported section exactly when the section vanishes off `K`.
* `Set.zeroSupportedSection_val`: the underlying map of the zero supported section is the zero
  section.
* `Set.eventually_nhds_supportedSections_of_eventually`: an eventual property on the maps
  vanishing off `K` near the zero section transfers to the subtype of supported sections.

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
def supportedSections (I : ModelWithCorners 𝕜 E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ∞ω) (V : M → Type*)
    [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
    [FiberBundle F V] [∀ x, Zero (V x)] (K : Set M) :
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
abbrev SupportedSection (I : ModelWithCorners 𝕜 E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ∞ω) (V : M → Type*)
    [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
    [FiberBundle F V] [∀ x, Zero (V x)] (K : Set M) :=
  {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ //
    S ∈ supportedSections I F n V K}

/-- A supported section lies over the identity of `M`. -/
@[simp]
theorem supportedSection_proj {K : Set M}
    (S : SupportedSection (I := I) (n := n) (F := F) (V := V) K) (x : M) :
    (S.val x).proj = x :=
  (mem_supportedSections.1 S.property).2 x

/-- A supported section equals the zero section outside `K`. -/
@[simp]
theorem supportedSection_apply_eq_zeroSection {K : Set M}
    (S : SupportedSection (I := I) (n := n) (F := F) (V := V) K) {x : M} (hx : x ∉ K) :
    S.val x = zeroSection F V x :=
  (mem_supportedSections.1 S.property).1 x hx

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

/-- A `C^n` map into the total space is a supported section exactly when it is the graph of a
`C^n` section vanishing off `K`. -/
theorem mem_supportedSections_iff_exists_section {K : Set M}
    {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯} :
    S ∈ supportedSections (I := I) (n := n) (F := F) (V := V) K ↔
      ∃ s : Cₛ^n⟮I; F, V⟯, (∀ x ∉ K, s x = 0) ∧ s.toContMDiffMap = S := by
  constructor
  · rintro ⟨hzero, hproj⟩
    have hcast (x : M) :
        TotalSpace.mk' F x (cast (congrArg V (hproj x)) (S x).snd) = S x :=
      (TotalSpace.mk_cast (F := F) (E := V) (hproj x) (S x).snd).trans
        (TotalSpace.eta (S x))
    let s : Cₛ^n⟮I; F, V⟯ :=
      { toFun := fun x ↦ cast (congrArg V (hproj x)) (S x).snd
        contMDiff_toFun := by
          have hSeq : (fun x ↦
              TotalSpace.mk' F x (cast (congrArg V (hproj x)) (S x).snd)) = S := by
            funext x
            exact hcast x
          rw [hSeq]
          exact S.contMDiff }
    have hseq : s.toContMDiffMap = S := by
      apply ContMDiffMap.ext
      intro x
      rw [ContMDiffSection.toContMDiffMap_apply]
      exact hcast x
    refine ⟨s, ?_, hseq⟩
    · intro x hx
      have h3 : cast (congrArg V (hproj x)) (S x).snd = 0 := by
        have h1 : TotalSpace.mk' F x (cast (congrArg V (hproj x)) (S x).snd) = S x := hcast x
        have h2 : S x = TotalSpace.mk' F x (0 : V x) := by
          rw [hzero x hx]
          rfl
        exact TotalSpace.mk_inj.1 (h1.trans h2)
      simpa only [s, ContMDiffSection.coeFn_mk] using h3
  · rintro ⟨s, hzero, rfl⟩
    exact (ContMDiffSection.toContMDiffMap_mem_supportedSections_iff
      (I := I) (n := n) (F := F) (V := V)).2 hzero

end Zero

section Bundle

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- The zero section of a vector bundle, as a supported section. -/
def zeroSupportedSection (I : ModelWithCorners 𝕜 E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ∞ω) (V : M → Type*)
    [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
    [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [VectorBundle 𝕜 F V] (K : Set M) :
    SupportedSection I F n V K :=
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

section Topology

variable [IsManifold I n M] [IsManifold (I.prod 𝓘(𝕜, F)) n (TotalSpace F V)]

open scoped TauCeti.ManifoldWeakWhitney

/-- An eventual property on the `C^n` maps into `TotalSpace F V` that vanish off a set `K` near
the zero section transfers to the subtype of supported sections near the zero supported
section. -/
theorem eventually_nhds_supportedSections_of_eventually {K : Set M}
    {P : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ → Prop}
    (h : ∀ᶠ S in 𝓝[{S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ |
        ∀ x ∉ K, S x = zeroSection F V x}]
      (0 : ContMDiffSection I F n V).toContMDiffMap, P S) :
    ∀ᶠ S : SupportedSection (I := I) (n := n) (F := F) (V := V) K in
      𝓝 (zeroSupportedSection (I := I) (n := n) (F := F) (V := V) K), P S.val := by
  have h' : ∀ᶠ S in 𝓝[supportedSections (I := I) (n := n) (F := F) (V := V) K]
      (zeroSupportedSection (I := I) (n := n) (F := F) (V := V) K).val, P S := by
    rw [zeroSupportedSection_val]
    exact h.filter_mono (nhdsWithin_mono _ fun S hS ↦ (mem_supportedSections.1 hS).1)
  exact (eventually_nhds_subtype_iff (supportedSections (I := I) (n := n) (F := F) (V := V) K)
    (zeroSupportedSection (I := I) (n := n) (F := F) (V := V) K) (fun S ↦ P S)).2 h'

end Topology

end Bundle

end Set
