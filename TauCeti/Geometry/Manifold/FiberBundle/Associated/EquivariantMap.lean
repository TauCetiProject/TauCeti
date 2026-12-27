/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.Associated.Basic

/-!
# Smooth maps of associated bundles over a map of principal bundles

Let `P` be a principal `G`-bundle and `Q` a principal `H`-bundle over `B`, let `φ : P → Q` be a
smooth map of fibres over the identity of `B`, and let `f : V → W` be a smooth map from a
representation of `G` to one of `H`. When `φ` and `f` are equivariant along a homomorphism `G → H`,
the formula `[p, v] ↦ [φ p, f v]` defines fibrewise maps `Ψ : P ×_G V → Q ×_H W`. This file proves
that a family of fibrewise maps given by this formula carries `C^n` families to `C^n` families, in
particular `C^n` sections to `C^n` sections.

For `Q = P` and `φ = id` this is `ContMDiff.associatedBundleMap`. The case of a map `φ` which is not
the identity includes charge conjugation of spinors, where `φ` is the canonical map from the
principal bundle of a `Spinᶜ` structure to that of its charge conjugate.

## Main results

* `ContMDiffWithinAt.associatedBundle_of_apply_mk_eq_mk`, and its variants at a point, on a set and
  globally: `Ψ` preserves `C^n` families.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§10.7 and 10.9.
-/

public section

open Bundle Filter Set TauCeti TauCeti.AssociatedBundle TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped Manifold Topology ContDiff

variable {n : ℕ∞ω} {𝕜 B G H V W M : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] {HH : Type*} [TopologicalSpace HH]
  {IH : ModelWithCorners 𝕜 EH HH} [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [DistribMulAction G V]
  [ContinuousSMul G V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [MulAction H W] [ContinuousSMul H W]
  [ContMDiffSMul IH 𝓘(𝕜, W) n H W]
  {φ : ∀ b, P b → Q b} {f : V → W} {Ψ : ∀ b, AssociatedBundle G P V b → AssociatedBundle H Q W b}
  {b : M → B} {v : ∀ x, AssociatedBundle G P V (b x)} {s : Set M} {x₀ : M}

/-- **Maps of associated bundles over a map of principal bundles preserve smooth families**, within
a set at a point. Let `φ : P → Q` be a `C^n` map of fibres, `f : V → W` a `C^n` map of model fibres,
and `Ψ` a family of fibrewise maps with `Ψ [p, v] = [φ p, f v]`. Then `Ψ` carries `C^n` families of
elements of `P ×_G V` to `C^n` families of elements of `Q ×_H W`. -/
theorem ContMDiffWithinAt.associatedBundle_of_apply_mk_eq_mk
    (hφ : ContMDiff (IB.prod IG) (IB.prod IH) n (fiberwiseMap (F := G) (F' := H) φ))
    (hf : ContDiff 𝕜 n f) (hΨ : ∀ b (p : P b) (v : V), Ψ b (mk G p v) = mk H (φ b p) (f v))
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, V)) n (fun x ↦ TotalSpace.mk' V (b x) (v x)) s x₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, W)) n
      (fun x ↦ TotalSpace.mk' W (b x) (Ψ (b x) (v x))) s x₀ := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  rw [contMDiffWithinAt_totalSpace_iff] at hv
  obtain ⟨hb, hw⟩ := hv
  have hx₀ := mem_baseSet_trivializationAt G P (b x₀)
  -- Near `x₀`, `v x = [σ (b x), w x]` for the preferred section `σ` of `P` at `b x₀`.
  set σ : ∀ y, P y := fun y ↦ (trivializationAt G P (b x₀)).symm y 1
  set w : M → V := fun x ↦
    (trivializationAt V (AssociatedBundle G P V) (b x₀) (TotalSpace.mk' V (b x) (v x))).2
  have hσ : ContMDiffAt IB (IB.prod IG) n (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, σ y⟩)
      (b x₀) :=
    ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm (b x₀) (1 : G)
  -- Hence `Ψ (v x) = [φ (σ (b x)), f (w x)]` near `x₀`, a class of `C^n` families.
  have hφσ : ContMDiffWithinAt IM (IB.prod IH) n
      (fun x ↦ ManifoldTotalSpace.homeomorph H Q ⟨b x, φ _ (σ (b x))⟩) s x₀ :=
    ((hφ _).comp_contMDiffWithinAt x₀ (hσ.comp_contMDiffWithinAt x₀ hb)).congr
      (fun x _ ↦ (ManifoldTotalSpace.fiberwiseMap_homeomorph φ ⟨b x, σ (b x)⟩).symm)
      (ManifoldTotalSpace.fiberwiseMap_homeomorph φ ⟨b x₀, σ (b x₀)⟩).symm
  have h := hφσ.totalSpaceMk_associatedBundleMk
    (hf.contMDiff.contMDiffAt.comp_contMDiffWithinAt x₀ hw)
  rw [ManifoldTotalSpace.contMDiffWithinAt_iff, ← contMDiffWithinAt_totalSpace_iff] at h
  have hv (x : M) (hx : b x ∈ (trivializationAt G P (b x₀)).baseSet) :
      v x = mk G (σ (b x)) (w x) :=
    (mk_symm_one_trivializationAt_snd hx (v x)).symm
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hb.continuousWithinAt
      ((trivializationAt G P (b x₀)).open_baseSet.mem_nhds hx₀)] with x hx
    simp only [hv x hx, hΨ, Function.comp_apply]
  · simp only [hv x₀ hx₀, hΨ, Function.comp_apply]

/-- **Maps of associated bundles over a map of principal bundles preserve smooth families**, at a
point: if `Ψ [p, v] = [φ p, f v]` for a `C^n` map of fibres `φ : P → Q` and a `C^n` map of model
fibres `f`, then `Ψ` carries families `C^n` at a point to families `C^n` at that point. -/
theorem ContMDiffAt.associatedBundle_of_apply_mk_eq_mk
    (hφ : ContMDiff (IB.prod IG) (IB.prod IH) n (fiberwiseMap (F := G) (F' := H) φ))
    (hf : ContDiff 𝕜 n f) (hΨ : ∀ b (p : P b) (v : V), Ψ b (mk G p v) = mk H (φ b p) (f v))
    (hv : ContMDiffAt IM (IB.prod 𝓘(𝕜, V)) n (fun x ↦ TotalSpace.mk' V (b x) (v x)) x₀) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, W)) n (fun x ↦ TotalSpace.mk' W (b x) (Ψ (b x) (v x))) x₀ :=
  ContMDiffWithinAt.associatedBundle_of_apply_mk_eq_mk hφ hf hΨ hv

/-- **Maps of associated bundles over a map of principal bundles preserve smooth families**, on a
set: if `Ψ [p, v] = [φ p, f v]` for a `C^n` map of fibres `φ : P → Q` and a `C^n` map of model
fibres `f`, then `Ψ` carries families `C^n` on a set to families `C^n` on that set. -/
theorem ContMDiffOn.associatedBundle_of_apply_mk_eq_mk
    (hφ : ContMDiff (IB.prod IG) (IB.prod IH) n (fiberwiseMap (F := G) (F' := H) φ))
    (hf : ContDiff 𝕜 n f) (hΨ : ∀ b (p : P b) (v : V), Ψ b (mk G p v) = mk H (φ b p) (f v))
    (hv : ContMDiffOn IM (IB.prod 𝓘(𝕜, V)) n (fun x ↦ TotalSpace.mk' V (b x) (v x)) s) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, W)) n (fun x ↦ TotalSpace.mk' W (b x) (Ψ (b x) (v x))) s :=
  fun x hx ↦ (hv x hx).associatedBundle_of_apply_mk_eq_mk hφ hf hΨ

/-- **Maps of associated bundles over a map of principal bundles preserve smooth families**: if
`Ψ [p, v] = [φ p, f v]` for a `C^n` map of fibres `φ : P → Q` and a `C^n` map of model fibres `f`,
then `Ψ` carries `C^n` families, in particular `C^n` sections, to `C^n` families. -/
theorem ContMDiff.associatedBundle_of_apply_mk_eq_mk
    (hφ : ContMDiff (IB.prod IG) (IB.prod IH) n (fiberwiseMap (F := G) (F' := H) φ))
    (hf : ContDiff 𝕜 n f) (hΨ : ∀ b (p : P b) (v : V), Ψ b (mk G p v) = mk H (φ b p) (f v))
    (hv : ContMDiff IM (IB.prod 𝓘(𝕜, V)) n (fun x ↦ TotalSpace.mk' V (b x) (v x))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, W)) n (fun x ↦ TotalSpace.mk' W (b x) (Ψ (b x) (v x))) :=
  fun x ↦ (hv x).associatedBundle_of_apply_mk_eq_mk hφ hf hΨ
