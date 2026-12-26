/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine
public import TauCeti.Topology.VectorBundle.Associated.Circle.UniversalLine.Divisor

import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Sections with the divisor `Σ mᵢ Cᵢ` and the twisted universal line

Let `τ i : S i × ℂ → B` be framed tubes with pairwise disjoint images around cores `Cᵢ`, whose union
is closed, let `m i` be multiplicities, and let `𝒪(Σ mᵢ Cᵢ)` be the line bundle of the weighted
cycle with its canonical section `1_D` (`TauCeti.tubeDivisorCore`, `TauCeti.tubeDivisorSection`).
The zeros of `1_D` have empty interior (`TauCeti.dense_setOf_tubeDivisorSection_ne_zero`). A section
`s` of any line bundle has the same divisor as `1_D` when it is continuous and nonzero off the
cores and has the local equation `v ^ mᵢ` near `Cᵢ`, for the normal coordinate `v` of the tube `τ i`
(`TauCeti.sameDivisor_tubeDivisorSection`).

For tubes in a product `X × B` this applies to the zeros of an equivariant family of maps
`α x : P b → E x`, where `P → B` is a principal `G`-bundle and `E` a line bundle over `X`: the
points `(x, b)` where `α x` vanishes on `P b`, with their multiplicities, form a cycle in `X × B`,
the *universal zero divisor* of `α`. Its line bundle is `pr_X^* E ⊗ U`, for the universal line `U`
of charge one (`TauCeti.exists_continuousLinearEquiv_tubeDivisorCore_twistedSection`), and `1_D`
corresponds to the section given by `α`. Hence

`c₁(𝒪(Σ mᵢ Cᵢ)) = pr_X^* c₁(E) + c₁(U)`

(`TauCeti.firstChernClass_tubeDivisorCore_eq_add_universalLine`). The number of tubes may be
infinite, and nothing is assumed about the topology of `X`, `B` and the cores.

## Main results

* `TauCeti.sameDivisor_tubeDivisorSection`: the criterion for a section to have the divisor
  `Σ mᵢ Cᵢ`.
* `TauCeti.exists_continuousLinearEquiv_tubeDivisorCore_twistedSection`: the line of the universal
  zero divisor is `pr_X^* E ⊗ U`.
* `TauCeti.firstChernClass_tubeDivisorCore_eq_add_universalLine`: its first Chern class.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 1 (the line bundle of a divisor and its canonical section).
-/

public section

noncomputable section

open Bundle Filter Function Module MulOpposite Set Topology
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti

section Tube

variable {B : Type*} [TopologicalSpace B] {ι : Type*} {S : ι → Type*}
  [∀ i, TopologicalSpace (S i)] {f : ∀ i, S i → B} {τ : ∀ i, S i × ℂ → B}
  (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
  (hZ : IsClosed (⋃ i, range (f i))) (m : ι → ℕ)

/-- The canonical section of `𝒪(Σ mᵢ Cᵢ)` is nonzero on a dense set: every point of a core is a
limit of points of its tube off the core. -/
theorem dense_setOf_tubeDivisorSection_ne_zero :
    Dense {b | tubeDivisorSection h hd hZ m b ≠ 0} := by
  intro b
  by_cases hb : b ∈ ⋃ i, range (f i)
  swap
  · exact subset_closure (tubeDivisorSection_ne_zero h hd hZ m hb)
  obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hb
  have hlim : Tendsto (fun v : ℂ ↦ τ i (x, v)) (𝓝[≠] 0) (𝓝 (f i x)) := by
    rw [← (h i).apply_zero x]
    exact ((h i).isOpenEmbedding.continuous.comp (.prodMk_right x)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun v hv ↦ ?_)
  refine tubeDivisorSection_ne_zero h hd hZ m
    (range_inter_compl_subset_compl_iUnion_of_isFramedTube h hd i
      ⟨mem_range_self _, fun hf ↦ hv ?_⟩)
  rwa [← (h i).tubeCoord_eq_zero_iff (mem_range_self _),
    tubeCoord_apply (h i).isOpenEmbedding.injective] at hf

/-- In the frame `σ` of `𝒪(Σ mᵢ Cᵢ)` with coordinate `1` in the chart of the tube `τ i`, the
canonical section is `v ^ mᵢ • σ`, for the normal coordinate `v` of the tube. -/
theorem exists_frame_tubeDivisorSection_eq_smul (i : ι) :
    ∃ σ : ∀ b, (tubeDivisorCore h hd hZ m).Fiber b, ∀ b ∈ range (τ i),
      ContinuousAt (fun b ↦ TotalSpace.mk' ℂ b (σ b)) b ∧ σ b ≠ 0 ∧
        tubeDivisorSection h hd hZ m b = tubeCoord (τ i) b ^ m i • σ b := by
  set e := (tubeDivisorCore h hd hZ m).localTriv (some i)
  refine ⟨fun b ↦ e.symm b 1, fun b hbτ ↦ ?_⟩
  have hb : b ∈ e.baseSet := (tubeDivisorCore_localTriv_baseSet_some h hd hZ m i).symm ▸ hbτ
  refine ⟨?_, (e.symm_apply_ne_zero_iff ℂ hb).2 one_ne_zero, ?_⟩
  · exact ContinuousAt.comp (f := fun b ↦ (b, (1 : ℂ))) (x := b) (e.continuousAt_mk_symm hb 1)
      (continuousAt_id.prodMk continuousAt_const)
  · rw [← e.symm_apply_smul hb, smul_eq_mul, mul_one, ← tubeDivisorSectionCoord_some (τ := τ) m i b,
      ← localTriv_tubeDivisorSection h hd hZ m hb]
    exact (e.symm_apply_apply_mk hb _).symm

variable {F : Type*} {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- **A section with local equation `v ^ mᵢ` along `Cᵢ` has the divisor `Σ mᵢ Cᵢ`.** Let `s` be a
section of a bundle, continuous and nonzero off the cores of the framed tubes `τ i`. Suppose that
near every point of the core `Cᵢ` there is a local frame `σ` with `s = v ^ mᵢ • σ`, for the normal
coordinate `v` of `τ i`. Then `s` has the same divisor as the canonical section of
`𝒪(Σ mᵢ Cᵢ)`. -/
theorem sameDivisor_tubeDivisorSection {s : ∀ b, E b}
    (hs : ∀ b ∉ ⋃ i, range (f i), ContinuousAt (fun b ↦ TotalSpace.mk' F b (s b)) b ∧ s b ≠ 0)
    (hsτ : ∀ i x, ∃ σ : ∀ b, E b, ∀ᶠ b in 𝓝 (f i x),
      ContinuousAt (fun b ↦ TotalSpace.mk' F b (σ b)) b ∧ σ b ≠ 0 ∧
        s b = tubeCoord (τ i) b ^ m i • σ b) :
    VectorBundle.SameDivisor ℂ ℂ F (tubeDivisorSection h hd hZ m) s := by
  refine VectorBundle.sameDivisor_iff.2 fun b₀ ↦ ?_
  by_cases hb₀ : b₀ ∈ ⋃ i, range (f i)
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hb₀
    obtain ⟨σ, hσ⟩ := hsτ i x
    obtain ⟨σ₁, hσ₁⟩ := exists_frame_tubeDivisorSection_eq_smul h hd hZ m i
    refine ⟨σ₁, σ, fun b ↦ tubeCoord (τ i) b ^ m i, ?_⟩
    filter_upwards [hσ, (h i).isOpenEmbedding.isOpen_range.mem_nhds
      ((h i).range_subset_range (mem_range_self x))] with b hb hbτ
    exact ⟨hσ₁ b hbτ, hb⟩
  · -- Off the cores both sections are frames.
    refine ⟨tubeDivisorSection h hd hZ m, s, 1, ?_⟩
    filter_upwards [hZ.isOpen_compl.mem_nhds hb₀] with b hb
    exact ⟨⟨(continuous_tubeDivisorSection h hd hZ m).continuousAt,
      tubeDivisorSection_ne_zero h hd hZ m hb, (one_smul ℂ _).symm⟩,
      (hs b hb).1, (hs b hb).2, (one_smul ℂ _).symm⟩

end Tube

section UniversalLine

variable {G X B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  (ρ : X → G →ₜ* Circle) (hρ : Continuous fun q : X × G ↦ ρ q.1 q.2)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)] {f : ∀ i, S i → X × B}
  {τ : ∀ i, S i × ℂ → X × B} (h : ∀ i, IsFramedTube (f i) (τ i))
  (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hZ : IsClosed (⋃ i, range (f i)))
  (m : ι → ℕ) {α : ∀ x {b}, P b → E x}

/-- **The universal zero divisor of an equivariant family.** Let `α x : P b → E x` be an equivariant
and jointly continuous family of maps. Suppose that `α x` is nonzero on `P b` for `(x, b)` off the
cores of the framed tubes `τ i` in `X × B`, and that near every point of the core `Cᵢ` there are a
local section `p` of `P` and a local frame `e` of `pr_X^* E` with `α x (p b) = v ^ mᵢ • e (x, b)`,
for the normal coordinate `v` of `τ i`. Then the section of `pr_X^* E ⊗ U` given by `α` has the same
divisor as the canonical section of `𝒪(Σ mᵢ Cᵢ)`. -/
theorem sameDivisor_tubeDivisorSection_twistedSection
    (hα : ∀ x {b} (p : P b) (g : G), α x (op g • p) = (ρ x g)⁻¹ • α x p)
    (hαc : Continuous fun y : X × TotalSpace G P ↦ TotalSpace.mk' F y.1 (α y.1 y.2.snd))
    (hα₀ : ∀ x {b} (p : P b), (x, b) ∉ ⋃ i, range (f i) → α x p ≠ 0)
    (hατ : ∀ i y, ∃ (p : ∀ b, P b) (e : ∀ q : X × B, E q.1), ∀ᶠ q in 𝓝 (f i y),
      ContinuousAt (fun b ↦ TotalSpace.mk' G b (p b)) q.2 ∧
      ContinuousAt (fun q : X × B ↦ TotalSpace.mk' F q.1 (e q)) q ∧ e q ≠ 0 ∧
        α q.1 (p q.2) = tubeCoord (τ i) q ^ m i • e q) :
    VectorBundle.SameDivisor ℂ ℂ (ProjectiveTensor ℂ F ℂ) (tubeDivisorSection h hd hZ m)
      (PrincipalBundle.UniversalLine.twistedSection ρ hρ α) :=
  sameDivisor_tubeDivisorSection h hd hZ m
    (fun q hq ↦ ⟨(PrincipalBundle.UniversalLine.continuous_twistedSection ρ hρ hα
        hαc).continuousAt,
      (PrincipalBundle.UniversalLine.twistedSection_eq_zero_iff ρ hρ hα q.1
        ((FiberBundle.homeomorphAt G P q.2).symm 1)).not.2 (hα₀ q.1 _ hq)⟩)
    fun i y ↦
      let ⟨_, _, hpe⟩ := hατ i y
      ⟨_, hpe.mono fun _ ⟨hp, he, he₀, hαe⟩ ↦
        PrincipalBundle.UniversalLine.continuousAt_tmul_mk_and_ne_zero_and_twistedSection_eq_smul
          ρ hρ hα hp he he₀ hαe⟩

/-- **The line of the universal zero divisor is `pr_X^* E ⊗ U`.** If the section of `pr_X^* E ⊗ U`
given by `α` has the divisor `Σ mᵢ Cᵢ`, for instance under the hypotheses of
`TauCeti.sameDivisor_tubeDivisorSection_twistedSection`, there are complex-linear isomorphisms
`𝒪(Σ mᵢ Cᵢ) ≃ pr_X^* E ⊗ U`, continuous on total spaces in both directions, carrying the canonical
section `1_D` to the section given by `α`. -/
theorem exists_continuousLinearEquiv_tubeDivisorCore_twistedSection (hF : finrank ℂ F = 1)
    (hD : VectorBundle.SameDivisor ℂ ℂ (ProjectiveTensor ℂ F ℂ) (tubeDivisorSection h hd hZ m)
      (PrincipalBundle.UniversalLine.twistedSection ρ hρ α)) :
    ∃ φ : ∀ q, (tubeDivisorCore h hd hZ m).Fiber q ≃L[ℂ]
        (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ] PrincipalBundle.UniversalLine P ρ hρ q,
      (Continuous fun v : TotalSpace ℂ (tubeDivisorCore h hd hZ m).Fiber ↦
        TotalSpace.mk' (ProjectiveTensor ℂ F ℂ)
          (E := fun q ↦ (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ]
            PrincipalBundle.UniversalLine P ρ hρ q) v.proj (φ v.proj v.snd)) ∧
      (Continuous fun v : TotalSpace (ProjectiveTensor ℂ F ℂ)
          (fun q ↦ (⇑(ContinuousMap.fst : C(X × B, X)) *ᵖ E) q ⊗[ℂ]
            PrincipalBundle.UniversalLine P ρ hρ q) ↦
        TotalSpace.mk' ℂ v.proj ((φ v.proj).symm v.snd)) ∧
      ∀ q, φ q (tubeDivisorSection h hd hZ m q) =
        PrincipalBundle.UniversalLine.twistedSection ρ hρ α q :=
  PrincipalBundle.UniversalLine.exists_continuousLinearEquiv_of_sameDivisor ρ hρ (finrank_self ℂ) hF
    hD (dense_setOf_tubeDivisorSection_ne_zero h hd hZ m)

end UniversalLine

section FirstChernClass

variable {G X B : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace B]
  {P : B → Type} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {ρ : X → G →ₜ* Circle} {hρ : Continuous fun q : X × G ↦ ρ q.1 q.2}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)] {f : ∀ i, S i → X × B}
  {τ : ∀ i, S i × ℂ → X × B} (h : ∀ i, IsFramedTube (f i) (τ i))
  (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hZ : IsClosed (⋃ i, range (f i)))
  (m : ι → ℕ) {α : ∀ x {b}, P b → E x}

/-- **The first Chern class of the universal zero divisor.** If the section of `pr_X^* E ⊗ U` given
by `α` has the divisor `Σ mᵢ Cᵢ`, then `c₁(𝒪(Σ mᵢ Cᵢ)) = pr_X^* c₁(E) + c₁(U)`. -/
theorem firstChernClass_tubeDivisorCore_eq_add_universalLine (hF : finrank ℂ F = 1)
    (hD : VectorBundle.SameDivisor ℂ ℂ (ProjectiveTensor ℂ F ℂ) (tubeDivisorSection h hd hZ m)
      (PrincipalBundle.UniversalLine.twistedSection ρ hρ α)) :
    firstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(X × B, X))) 2
        (firstChernClass F E) + firstChernClass ℂ (PrincipalBundle.UniversalLine P ρ hρ) :=
  PrincipalBundle.firstChernClass_eq_of_sameDivisor_twistedSection (finrank_self ℂ) hF hD
    (dense_setOf_tubeDivisorSection_ne_zero h hd hZ m)

end FirstChernClass

end TauCeti
