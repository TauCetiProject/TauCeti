/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.FiberBundle.Principal
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Smoothness of equivariant maps of principal bundles

Let `Q` be a principal `H`-bundle and `R` a principal `K`-bundle over `B`, and let `g : Q → R` be a
map of fibres equivariant along a smooth map `ψ : H → K`. The values of `g` on one smooth local
section determine it, so `g` is smooth when it carries a smooth local section near every point to a
smooth one (`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_of_forall_exists_section`). In
particular `g` is smooth as soon as its composite with one smooth map of fibres
`f : P → Q`, from any fibre bundle `P` with nonempty model fibre, is smooth
(`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_of_comp`).

The case of interest is the canonical map `f : p ↦ [p, 1]` to an extension `Q = P ×_χ H` of the
structure group: a map of fibres from `P ×_χ H` to a principal bundle, equivariant along a smooth
map of the structure groups, is smooth when its restriction to `P` is.

When `ψ` is a smooth embedding and `g` is smooth, smoothness of maps into `Q` can be tested after
composition with `g` (`TauCeti.PrincipalBundle.contMDiffWithinAt_totalSpace_iff_of_equivariant`).
The case of interest is the inclusion `g` of a reduction `Q` of the structure group of `R` to an
embedded Lie subgroup.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §10.
-/

public section

open Bundle Manifold MulOpposite
open TauCeti.ManifoldTotalSpace (fiberwiseMap homeomorph fiberwiseMap_homeomorph)
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {n : ℕ∞ω} {𝕜 B F H K : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners 𝕜 EF HF}
  [TopologicalSpace F] [ChartedSpace HF F]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners 𝕜 EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH n H]
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace 𝕜 EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners 𝕜 EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [ContMDiffMul IK n K]
  {P Q R : B → Type*}
  [TopologicalSpace (TotalSpace F P)] [∀ b, TopologicalSpace (P b)] [FiberBundle F P]
  [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]
  [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)] [FiberBundle K R]
  [∀ b, MulAction Kᵐᵒᵖ (R b)] [PrincipalBundle K R]

/-- **Smoothness of an equivariant map from local sections.** Let `g : Q → R` be a map of fibres
between principal bundles, equivariant along a `C^n` map `ψ` of the structure groups. If near every
point of the base there is a `C^n` local section `σ` of `Q` such that the local section `g ∘ σ` of
`R` is `C^n`, then `g` is `C^n`. -/
theorem contMDiff_fiberwiseMap_of_forall_exists_section {g : ∀ b, Q b → R b} {ψ : H → K}
    (hψ : ContMDiff IH IK n ψ) (hg : ∀ b (q : Q b) (h : H), g b (op h • q) = op (ψ h) • g b q)
    (hσ : ∀ b₀ : B, ∃ σ : ∀ b, Q b,
      ContMDiffAt IB (IB.prod IH) n (fun b ↦ homeomorph H Q ⟨b, σ b⟩) b₀ ∧
      ContMDiffAt IB (IB.prod IK) n (fun b ↦ homeomorph K R ⟨b, g b (σ b)⟩) b₀) :
    ContMDiff (IB.prod IH) (IB.prod IK) n (fiberwiseMap (F := H) (F' := K) g) := by
  intro q₀
  -- Near `q₀`, every point is `σ · h` for the local section `σ`.
  have hπ := ManifoldTotalSpace.contMDiff_proj n H Q IB IH q₀
  obtain ⟨σ, hσ, hgσ⟩ := hσ (ManifoldTotalSpace.proj H Q q₀)
  have hq : ContMDiffAt (IB.prod IH) (IB.prod IH) n
      (fun y : ManifoldTotalSpace H Q ↦ homeomorph H Q
        ⟨((homeomorph H Q).symm y).proj, ((homeomorph H Q).symm y).snd⟩) q₀ :=
    contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun y ↦ by
      simp only [TotalSpace.eta, Homeomorph.apply_symm_apply, id_eq])
  refine ((hgσ.comp q₀ hπ).totalSpaceMk_smul
    (hψ.contMDiffAt.comp q₀ ((hσ.comp q₀ hπ).division hq))).congr_of_eventuallyEq
    (.of_forall fun y ↦ (homeomorph K R).symm.injective ?_)
  simp only [Function.comp_apply, ManifoldTotalSpace.homeomorph_symm_fiberwiseMap,
    Homeomorph.symm_apply_apply, ← hg, smul_division]

/-- **Smoothness of an equivariant map from its composite with one smooth map.** Let `g : Q → R` be
a map of fibres between principal bundles, equivariant along a `C^n` map `ψ` of the structure
groups. If `f : P → Q` is a `C^n` map of fibres and `g ∘ f` is `C^n`, then `g` is `C^n`. -/
theorem contMDiff_fiberwiseMap_of_comp [Nonempty F] {f : ∀ b, P b → Q b}
    {g : ∀ b, Q b → R b} {ψ : H → K}
    (hψ : ContMDiff IH IK n ψ) (hg : ∀ b (q : Q b) (h : H), g b (op h • q) = op (ψ h) • g b q)
    (hf : ContMDiff (IB.prod IF) (IB.prod IH) n (fiberwiseMap (F := F) (F' := H) f))
    (hgf : ContMDiff (IB.prod IF) (IB.prod IK) n
      (fiberwiseMap (F := F) (F' := K) fun b ↦ g b ∘ f b)) :
    ContMDiff (IB.prod IH) (IB.prod IK) n (fiberwiseMap (F := H) (F' := K) g) := by
  have (b : B) := nonempty_fiber_of_nonempty F P b
  -- Apply `f` to the constant-coordinate local sections of `P`.
  let v : F := Classical.arbitrary F
  rw [ManifoldTotalSpace.fiberwiseMap_eq] at hf hgf
  exact contMDiff_fiberwiseMap_of_forall_exists_section hψ hg fun b₀ ↦ ⟨_,
    ManifoldTotalSpace.contMDiffAt_section_comp v hf.contMDiffAt contMDiffAt_id,
    ManifoldTotalSpace.contMDiffAt_section_comp (φ := fun b ↦ g b ∘ f b) v hgf.contMDiffAt
      contMDiffAt_id⟩

section Embedding

variable {G : Type*} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG n G]
  {S : B → Type*} [TopologicalSpace (TotalSpace G S)] [∀ b, TopologicalSpace (S b)]
  [FiberBundle G S] [∀ b, MulAction Gᵐᵒᵖ (S b)] [PrincipalBundle G S]
  [ContMDiffFiberBundle n H Q IB IH] {ψ : H → G} (hψ : IsSmoothEmbedding IH IG n ψ)
  {φ : ∀ b, Q b → S b} (hφ : ∀ b (q : Q b) (h : H), φ b (op h • q) = op (ψ h) • φ b q)
  (hφc : ContMDiff (IB.prod IH) (IB.prod IG) n (fiberwiseMap (F := H) (F' := G) φ))
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {f : M → B} {p : ∀ x, Q (f x)} {s : Set M} {x₀ : M}

include hψ hφ hφc

/-- **Smoothness of a map into a principal bundle, tested after an equivariant map.** Let
`φ : Q → S` be a `C^n` map of fibres between principal bundles, equivariant along a `C^n` embedding
`ψ` of the structure groups. A map into `Q` is `C^n` within a set at a point exactly when its
composite with `φ` is. -/
theorem contMDiffWithinAt_totalSpace_iff_of_equivariant :
    ContMDiffWithinAt IM (IB.prod IH) n (fun x ↦ homeomorph H Q ⟨f x, p x⟩) s x₀ ↔
      ContMDiffWithinAt IM (IB.prod IG) n (fun x ↦ homeomorph G S ⟨f x, φ _ (p x)⟩) s x₀ := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · simpa only [Function.comp_def, fiberwiseMap_homeomorph] using
      hφc.contMDiffAt.comp_contMDiffWithinAt x₀ hp
  have := fun b ↦ nonempty_fiber_of_nonempty H Q b
  have hf : ContMDiffWithinAt IM IB n f s x₀ := (ManifoldTotalSpace.contMDiffWithinAt_iff.1 hp).1
  -- Near `f x₀`, take a `C^n` local section `σ` of `Q`; its image under `φ` is `C^n`.
  let σ (b : B) : Q b := (trivializationAt H Q (f x₀)).symm b 1
  have hσ : ContMDiffAt IB (IB.prod IH) n (fun b ↦ homeomorph H Q ⟨b, σ b⟩) (f x₀) := by
    simpa only [preferredSection_def] using
      (contMDiffOn_preferredSection (n := n) (G := H) (P := Q) (IB := IB) (IG := IH)
        (f x₀)).contMDiffAt ((trivializationAt H Q (f x₀)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt H Q (f x₀)))
  have hφσ : ContMDiffAt IB (IB.prod IG) n (fun b ↦ homeomorph G S ⟨b, φ b (σ b)⟩) (f x₀) := by
    simpa only [Function.comp_def, fiberwiseMap_homeomorph] using
      hφc.contMDiffAt.comp (f x₀) hσ
  -- The quotient of the map by `σ` is `C^n` in `G`, so in `H`.
  have hdiv : ContMDiffWithinAt IM IH n (fun x ↦ division H (σ (f x)) (p x)) s x₀ :=
    hψ.contMDiffWithinAt_iff_comp.2 <|
      ((hφσ.comp_contMDiffWithinAt x₀ hf).division hp).congr
        (fun _ _ ↦ map_division (hφ _) _ _) (map_division (hφ _) _ _)
  simpa only [smul_division] using (hσ.comp_contMDiffWithinAt x₀ hf).totalSpaceMk_smul hdiv

/-- A map into `Q` is `C^n` at a point exactly when its composite with a `C^n` map of fibres
`φ : Q → S`, equivariant along a `C^n` embedding of the structure groups, is. -/
theorem contMDiffAt_totalSpace_iff_of_equivariant :
    ContMDiffAt IM (IB.prod IH) n (fun x ↦ homeomorph H Q ⟨f x, p x⟩) x₀ ↔
      ContMDiffAt IM (IB.prod IG) n (fun x ↦ homeomorph G S ⟨f x, φ _ (p x)⟩) x₀ :=
  contMDiffWithinAt_totalSpace_iff_of_equivariant hψ hφ hφc

/-- A map into `Q` is `C^n` on a set exactly when its composite with a `C^n` map of fibres
`φ : Q → S`, equivariant along a `C^n` embedding of the structure groups, is. -/
theorem contMDiffOn_totalSpace_iff_of_equivariant :
    ContMDiffOn IM (IB.prod IH) n (fun x ↦ homeomorph H Q ⟨f x, p x⟩) s ↔
      ContMDiffOn IM (IB.prod IG) n (fun x ↦ homeomorph G S ⟨f x, φ _ (p x)⟩) s :=
  forall₂_congr fun _ _ ↦ contMDiffWithinAt_totalSpace_iff_of_equivariant hψ hφ hφc

/-- A map into `Q` is `C^n` exactly when its composite with a `C^n` map of fibres `φ : Q → S`,
equivariant along a `C^n` embedding of the structure groups, is. -/
theorem contMDiff_totalSpace_iff_of_equivariant :
    ContMDiff IM (IB.prod IH) n (fun x ↦ homeomorph H Q ⟨f x, p x⟩) ↔
      ContMDiff IM (IB.prod IG) n (fun x ↦ homeomorph G S ⟨f x, φ _ (p x)⟩) :=
  forall_congr' fun _ ↦ contMDiffAt_totalSpace_iff_of_equivariant hψ hφ hφc

end Embedding

end TauCeti.PrincipalBundle
