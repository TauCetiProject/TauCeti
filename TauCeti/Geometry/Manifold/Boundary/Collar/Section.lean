/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.VectorBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Collar
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Global sections with prescribed collar values

A smooth section along a compact boundary is transported by the chosen
`SmoothCollar.BundleComparison` and extended globally. The extension agrees with this
transport at every depth below one positive number and preserves nonvanishing there.
For a prescribed section along a seam in a boundaryless manifold, see
`IsLocalDiffeomorph.exists_contMDiffSection_extension_from_seam`.
-/

public section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothCollar

open TauCeti.EuclideanHalfSpace

section BoundaryExtension

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCollarBoundaryExtension : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

/-- Extend a prescribed nonzero smooth boundary section using a chosen bundle comparison.
The global section equals the actual transported section at all depths below one positive
number. Separate extensions using matched transported data can use the minimum of their
two depths. -/
theorem BundleComparison.exists_contMDiffSection_extension
    {c : SmoothCollar n ∞ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε < 1}
    (B : BundleComparison c F V ε hε0 hε1)
    (σ : ∀ y : ↥((𝓡∂ (n + 1)).boundary M), V (y : M))
    (hσ : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) ∞
      (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ TotalSpace.mk' F (y : M) (σ y)))
    (hσ₀ : ∀ y, σ y ≠ 0) {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    let hdepth : normalIioOpens ε ≤ normalIioOpens 1 :=
      fun _ ht ↦ mem_normalIioOpens.mpr (lt_trans (mem_normalIioOpens.mp ht) hε1)
    let j : normalIioOpens ε → normalIioOpens 1 := Set.inclusion hdepth
    let f := fun p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens ε ↦ c (p.1, j p.2)
    ∃ s : Cₛ^∞⟮𝓡∂ (n + 1); F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∩ range f ∧
      (∀ y : ↥((𝓡∂ (n + 1)).boundary M), s y = σ y) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ y (t : normalIioOpens ε), t.val.val 0 < δ →
        s (f (y, t)) = B.equiv (y, t) (σ y) ∧ s (f (y, t)) ≠ 0 := by
  intro hdepth j f
  let N := ↥((𝓡∂ (n + 1)).boundary M)
  let IP := (𝓡 n).prod (𝓡∂ 1)
  have hj : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ j := isLocalDiffeomorph_opens_inclusion hdepth
  have hprod := (Diffeomorph.refl (𝓡 n) N ∞).isLocalDiffeomorph.prodMap hj
  have hf : IsLocalDiffeomorph IP (𝓡∂ (n + 1)) ∞ f := fun p ↦
    IsLocalDiffeomorphAt.comp (hf := hprod p)
      (hg := c.isLocalDiffeomorph (p.1, j p.2))
  let b : C(N × normalIioOpens ε, M) := ⟨f, hf.contMDiff.continuous⟩
  have hb : ContMDiff IP (𝓡∂ (n + 1)) ∞ b := hf.contMDiff
  have ha : ContMDiff IP ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) ∞
      (fun p ↦ TotalSpace.mk' F (f p) (B.equiv p (σ p.1))) := by
    have hσ' := B.contMDiffOn_transport (U := univ) σ hσ.contMDiffOn
    rw [preimage_univ, contMDiffOn_univ] at hσ'
    exact (Pullback.contMDiff_lift b hb).comp hσ'
  have hfinj : Injective f := c.injective.comp (injective_id.prodMap (inclusion_injective _))
  let t₀ := normalIioOpensZero hε0
  have hj₀ : j t₀ = normalIioOpensZero one_pos := by
    apply Subtype.ext
    exact (coe_normalIioOpensZero hε0).trans (coe_normalIioOpensZero one_pos).symm
  have hf₀ (y : N) : f (y, t₀) = y :=
    (congrArg (fun t ↦ c (y, t)) hj₀).trans (c.apply_zero y)
  have hf₀_fun : (fun y : N ↦ f (y, t₀)) = Subtype.val := funext hf₀
  have hK : range (fun y : N ↦ f (y, t₀)) = (𝓡∂ (n + 1)).boundary M := by
    rw [hf₀_fun, Subtype.range_coe]
  obtain ⟨s, hsc, hsU, W, hW, hW₀, heq⟩ :=
    hf.exists_contMDiffSection_extension_along_collar hfinj t₀ (fun p ↦ B.equiv p (σ p.1)) ha
    (fun y ↦ map_ne_zero_iff _ (B.equiv (y, t₀)).injective |>.2 (hσ₀ y)) (hK ▸ hU)
  have hseam (y : N) : s y = σ y := by
    apply TotalSpace.mk_injective (F := F) (y : M)
    exact (congrArg (fun z : M ↦ TotalSpace.mk' F z (s z)) (hf₀ y)).symm.trans
      ((congrArg (TotalSpace.mk' F (f (y, t₀))) (heq y t₀ hW₀).1).trans (B.zero_eq y (σ y)))
  obtain ⟨δ, hδ, hδε, hδW⟩ := exists_forall_mem_of_normalIioOpensZero_mem hε0 hW hW₀
  exact ⟨s, hsc, hsU, hseam, δ, hδ, hδε.le, fun y t ht ↦ heq y t (hδW t ht)⟩

end BoundaryExtension

end SmoothCollar

end TauCeti
