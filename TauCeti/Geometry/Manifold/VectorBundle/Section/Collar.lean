/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Section extensions along collar cylinders

A section of class `C^r` along an injective local diffeomorphism from a product extends near a
compact cross section. The extension has compact support in a prescribed neighbourhood of that
cross section within the product image. When the prescribed section is nowhere zero on the cross
section, the extension agrees with it and remains nonzero on a common smaller product.

For a complex bundle, a smooth section on the cross section alone can first be transported
to a neighbourhood by the pullback comparison and then extended globally.
-/

public section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

section CollarCylinder

variable {EN HN N ET HT T EM HM M F : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [CompactSpace N]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} [TopologicalSpace T] [ChartedSpace HT T]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {r : ℕ∞ω} [ENat.LEInfty r]

/-- A section of class `C^r` along a collar cylinder, nonzero on the compact cross section, has
a global compactly supported extension that agrees with it and is nonzero throughout a uniform
smaller cylinder. One can prescribe any neighbourhood of the seam for the support. -/
theorem _root_.IsLocalDiffeomorph.exists_section_extension_along_collar {f : N × T → M}
    (hf : IsLocalDiffeomorph (IN.prod IT) IM r f) (hfinj : Injective f) (t₀ : T)
    (a : ∀ p, V (f p))
    (ha : ContMDiff (IN.prod IT) (IM.prod 𝓘(ℝ, F)) r
      (fun p ↦ TotalSpace.mk' F (f p) (a p)))
    (ha₀ : ∀ y, a (y, t₀) ≠ 0) {U : Set M}
    (hU : U ∈ 𝓝ˢ (range fun y ↦ f (y, t₀))) :
    ∃ s : Cₛ^r⟮IM; F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∩ range f ∧
      ∃ W : Set T, IsOpen W ∧ t₀ ∈ W ∧
        ∀ y t, t ∈ W → s (f (y, t)) = a (y, t) ∧ s (f (y, t)) ≠ 0 := by
  classical
  let g (x : M) : V x := if hx : x ∈ range f then
    cast (congrArg V (Classical.choose_spec hx)) (a (Classical.choose hx)) else 0
  have hg (p : N × T) : g (f p) = a p := by
    have hp : f p ∈ range f := mem_range_self p
    have he : Classical.choose hp = p := hfinj (Classical.choose_spec hp)
    simp only [g, dite_eq_left hp]
    apply TotalSpace.mk_injective (F := F) (f p)
    exact (TotalSpace.mk_cast (Classical.choose_spec hp) (a (Classical.choose hp))).trans
      (congrArg (fun q ↦ TotalSpace.mk' F (f q) (a q)) he)
  have hgs : ContMDiffOn IM (IM.prod 𝓘(ℝ, F)) r (T% g) (range f) := by
    rintro _ ⟨p, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply ((hf p).contMDiffAt_comp_iff le_rfl).1
    exact (ha.congr fun q ↦ congrArg (TotalSpace.mk' F (f q)) (hg q)).contMDiffAt
  let K := range fun y ↦ f (y, t₀)
  have hK : IsCompact K := isCompact_range (hf.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const))
  have hR : range f ∈ 𝓝ˢ K := hf.isOpen_range.mem_nhdsSet.2 (by
    rintro _ ⟨y, rfl⟩
    exact mem_range_self (y, t₀))
  obtain ⟨s, hs, hsc, hsU⟩ :=
    ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset hK
      (inter_mem hU hR) (hgs.mono inter_subset_right)
  obtain ⟨O, hO, hKO, hOs⟩ := mem_nhdsSet_iff_exists.mp hs
  let D := f ⁻¹' O ∩ (fun p ↦ TotalSpace.mk' F (f p) (a p)) ⁻¹' zeroSectionCompl F V
  have hD : IsOpen D :=
    (hO.preimage hf.contMDiff.continuous).inter
      ((isOpen_zeroSectionCompl F V).preimage ha.continuous)
  have hD₀ (y : N) : (y, t₀) ∈ D := ⟨hKO (mem_range_self y), mem_zeroSectionCompl.2 (ha₀ y)⟩
  have hprod : D ∈ (𝓝ˢ (univ : Set N)) ×ˢ 𝓝 t₀ :=
    isCompact_univ.mem_nhdsSet_prod_of_forall fun y _ ↦ by
      rw [← nhds_prod_eq]
      exact hD.mem_nhds (hD₀ y)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.mem_prod_iff.mp hprod
  obtain ⟨W, hWQ, hW, hW₀⟩ := mem_nhds_iff.mp hQ
  refine ⟨s, hsc, hsU, W, hW, hW₀, fun y t ht ↦ ?_⟩
  have hy : y ∈ P := subset_of_mem_nhdsSet hP (mem_univ y)
  have hyt : (y, t) ∈ D := hPQ ⟨hy, hWQ ht⟩
  have heq : s (f (y, t)) = a (y, t) := (hOs hyt.1).trans (hg (y, t))
  exact ⟨heq, heq ▸ mem_zeroSectionCompl.1 hyt.2⟩

end CollarCylinder

section ComplexSection

variable {EN HN N EM HM M F : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  [CompactSpace N] [IsManifold IN ∞ N] {T : TopologicalSpace.Opens ℝ}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCollarSeamSection : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V IM]

/-- A prescribed smooth nonvanishing section of a complex vector bundle along a compact
collar seam extends to a compactly supported smooth section of the original bundle. It is
nonvanishing on a uniform open cylinder around the seam. The source can be a two-sided collar
in a boundaryless manifold, and the complex bundle need not admit a global frame. -/
theorem _root_.IsLocalDiffeomorph.exists_section_extension_from_seam {f : N × T → M}
    (hf : IsLocalDiffeomorph (IN.prod 𝓘(ℝ)) IM ∞ f) (hfinj : Injective f) (t₀ : T)
    (σ : ∀ y, V (f (y, t₀)))
    (hσ : ContMDiff IN (IM.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F (f (y, t₀)) (σ y)))
    (hσ₀ : ∀ y, σ y ≠ 0) {U : Set M} (hU : U ∈ 𝓝ˢ (range fun y ↦ f (y, t₀))) :
    ∃ s : Cₛ^∞⟮IM; F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∩ range f ∧
      (∀ y, s (f (y, t₀)) = σ y) ∧
      ∃ W : Set T, IsOpen W ∧ t₀ ∈ W ∧ ∀ y t, t ∈ W → s (f (y, t)) ≠ 0 := by
  let : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  let : ∀ x, IsTopologicalAddGroup (V x) := VectorBundle.isTopologicalAddGroup ℝ F V
  let : ∀ x, ContinuousSMul ℝ (V x) := VectorBundle.continuousSMul ℝ F V
  let : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  let : T2Space N := T2Space.of_injective_continuous
    (f := fun y ↦ f (y, t₀)) (fun _ _ h ↦ congrArg Prod.fst (hfinj h))
    (hf.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  let : LocallyCompactSpace T := T.isOpen.locallyCompactSpace
  let IP := IN.prod 𝓘(ℝ)
  let b₀ : C^∞⟮IP, N × T; IM, M⟯ :=
    ⟨fun p ↦ f (p.1, t₀), hf.contMDiff.comp (contMDiff_fst.prodMk contMDiff_const)⟩
  let b₁ : C^∞⟮IP, N × T; IM, M⟯ := ⟨f, hf.contMDiff⟩
  let D := {p : N × T | p.2 = t₀}
  have hD : IsClosed D := isClosed_eq continuous_snd continuous_const
  have hb (p) (hp : p ∈ D) : b₀ p = b₁ p := by
    simpa only [b₀, b₁, ContMDiffMap.coeFn_mk] using
      congrArg f (Prod.ext rfl hp.symm : (p.1, t₀) = p)
  obtain ⟨A, hA, -, hcast⟩ := Pullback.exists_contMDiff_hom_map_I_eq_cast
    (F := F) (V := V) b₀ b₁ D hD hb
  let a (p : N × T) : V (f p) := A p (σ p.1)
  have hs : ContMDiff IP (IP.prod 𝓘(ℝ, F)) ∞
      (fun p ↦ TotalSpace.mk' F (E := (b₀ : N × T → M) *ᵖ V) p (σ p.1)) :=
    (Pullback.contMDiff_iff b₀ b₀.contMDiff).2 ⟨contMDiff_id, hσ.comp contMDiff_fst⟩
  have ha : ContMDiff IP (IM.prod 𝓘(ℝ, F)) ∞
      (fun p ↦ TotalSpace.mk' F (f p) (a p)) :=
    (Pullback.contMDiff_lift b₁ b₁.contMDiff).comp (hA.clm_bundle_apply hs)
  have ha₀ (y : N) : a (y, t₀) = σ y := hcast (y, t₀) rfl rfl (σ y)
  obtain ⟨s, hsc, hsU, W, hW, ht₀, heq⟩ :=
    hf.exists_section_extension_along_collar hfinj t₀ a ha (fun y ↦ (ha₀ y).symm ▸ hσ₀ y) hU
  exact ⟨s, hsc, hsU, fun y ↦ (heq y t₀ ht₀).1.trans (ha₀ y),
    W, hW, ht₀, fun y t ht ↦ (heq y t ht).2⟩

end ComplexSection

end TauCeti
