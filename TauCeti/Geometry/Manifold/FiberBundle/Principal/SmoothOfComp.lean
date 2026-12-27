/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Smoothness of equivariant maps out of a principal bundle

Let `Q` be a principal `H`-bundle and `R` a principal `K`-bundle over `B`, and let `g : Q → R` be a
map of fibres equivariant along a smooth map `ψ : H → K`. The values of `g` on one smooth local
section determine it, so `g` is smooth as soon as its composite with one smooth map of fibres
`f : P → Q`, from any fibre bundle `P` with nonempty model fibre, is smooth
(`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_of_comp`).

The case of interest is the canonical map `f : p ↦ [p, 1]` to an extension `Q = P ×_χ H` of the
structure group: a map out of `P ×_χ H` is smooth when its restriction to `P` is.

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
  intro q₀
  -- Near `q₀`, every point is `f (σ b) · h` for a local section `σ` of `P`.
  let v : F := Classical.arbitrary F
  let b₀ := ((homeomorph H Q).symm q₀).proj
  let σ : ∀ b, P b := fun b ↦ (trivializationAt F P b₀).symm b v
  have hσ : ContMDiffAt IB (IB.prod IF) n (fun b ↦ homeomorph F P ⟨b, σ b⟩) b₀ :=
    ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm b₀ v
  have hs := hσ.comp q₀ (ManifoldTotalSpace.contMDiff_proj n H Q IB IH q₀)
  have hfs := hf.contMDiffAt.comp q₀ hs
  have hgfs := hgf.contMDiffAt.comp q₀ hs
  simp only [Function.comp_def, fiberwiseMap_homeomorph] at hfs hgfs
  have hq : ContMDiffAt (IB.prod IH) (IB.prod IH) n
      (fun y : ManifoldTotalSpace H Q ↦ homeomorph H Q
        ⟨((homeomorph H Q).symm y).proj, ((homeomorph H Q).symm y).snd⟩) q₀ :=
    contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun y ↦ by
      simp only [TotalSpace.eta, Homeomorph.apply_symm_apply, id_eq])
  refine (hgfs.totalSpaceMk_smul (hψ.contMDiffAt.comp q₀ (hfs.division hq))).congr_of_eventuallyEq
    (.of_forall fun y ↦ (homeomorph K R).symm.injective ?_)
  simp only [Function.comp_apply, ManifoldTotalSpace.homeomorph_symm_fiberwiseMap,
    Homeomorph.symm_apply_apply, ← hg, smul_division]

end TauCeti.PrincipalBundle
