/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.VectorBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Global sections with prescribed collar values

A smooth section along an injective local diffeomorphism from a collar cylinder extends where
the cross section is compact. The extension has compact support in any prescribed neighbourhood
of that cross section in the collar image. It agrees with the prescribed field throughout a
common smaller cylinder and preserves nonvanishing there. The ambient manifold and the collar
models can have corners.

For a smooth collar of a compact boundary, this applies to the exact transport of a given
boundary section under a chosen `SmoothCollar.BundleComparison`. The common comparison thus
prescribes the section data near a gluing seam, including for a complex determinant line.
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

/-- A smooth section along a collar cylinder which is nonzero on the compact cross section has
a global compactly supported extension that agrees with it and is nonzero throughout a uniform
smaller cylinder. One can prescribe any neighbourhood of the seam for the support. -/
theorem exists_section_extension_along_collar {f : N × T → M}
    (hf : IsLocalDiffeomorph (IN.prod IT) IM ∞ f) (hfinj : Injective f) (t₀ : T)
    (a : ∀ p, V (f p))
    (ha : ContMDiff (IN.prod IT) (IM.prod 𝓘(ℝ, F)) ∞
      (fun p ↦ TotalSpace.mk' F (f p) (a p)))
    (ha₀ : ∀ y, a (y, t₀) ≠ 0) {U : Set M}
    (hU : U ∈ 𝓝ˢ (range fun y ↦ f (y, t₀))) :
    ∃ s : Cₛ^∞⟮IM; F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∩ range f ∧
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
  have hgs : ContMDiffOn IM (IM.prod 𝓘(ℝ, F)) ∞ (T% g) (range f) := by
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
theorem exists_complexSection_extension_from_seam {f : N × T → M}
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
    change f (p.1, t₀) = f p
    exact congrArg f (Prod.ext rfl hp.symm)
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
  obtain ⟨s, hsc, hsU, W, hW, ht₀, heq⟩ := exists_section_extension_along_collar
    hf hfinj t₀ a ha (fun y ↦ (ha₀ y).symm ▸ hσ₀ y) hU
  exact ⟨s, hsc, hsU, fun y ↦ (heq y t₀ ht₀).1.trans (ha₀ y),
    W, hW, ht₀, fun y t ht ↦ (heq y t ht).2⟩

end ComplexSection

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
theorem BundleComparison.exists_global_section
    {c : SmoothCollar n ∞ M} {ε : ℝ} {hε0 : 0 < ε} {hε1 : ε < 1}
    (B : BundleComparison c F V ε hε0 hε1)
    (σ : ∀ y : ↥((𝓡∂ (n + 1)).boundary M), V (y : M))
    (hσ : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) ∞
      (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ TotalSpace.mk' F (y : M) (σ y)))
    (hσ₀ : ∀ y, σ y ≠ 0) {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    let j : normalIioOpens ε → normalIioOpens 1 := Set.inclusion (show
      normalIioOpens ε ≤ normalIioOpens 1 from
      fun _ ht ↦ mem_normalIioOpens.mpr (lt_trans (mem_normalIioOpens.mp ht) hε1))
    let f := fun p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens ε ↦ c (p.1, j p.2)
    ∃ s : Cₛ^∞⟮𝓡∂ (n + 1); F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∩ range f ∧
      (∀ y : ↥((𝓡∂ (n + 1)).boundary M), s y = σ y) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ y (t : normalIioOpens ε), t.val.val 0 < δ →
        s (f (y, t)) = B.equiv (y, t) (σ y) ∧ s (f (y, t)) ≠ 0 := by
  intro j f
  let N := ↥((𝓡∂ (n + 1)).boundary M)
  let IP := (𝓡 n).prod (𝓡∂ 1)
  have hj : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ j := fun t ↦
    (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 1) (n := ∞) (U := normalIioOpens ε) t
      ).of_comp_left (e := j)
        (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 1) (U := normalIioOpens 1) (j t))
        (continuous_inclusion _).continuousAt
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
  have hK : range (fun y : N ↦ f (y, t₀)) = (𝓡∂ (n + 1)).boundary M := by
    rw [show (fun y : N ↦ f (y, t₀)) = Subtype.val from funext hf₀, Subtype.range_coe_subtype]
    rfl
  obtain ⟨s, hsc, hsU, W, hW, hW₀, heq⟩ := exists_section_extension_along_collar hf hfinj t₀
    (fun p ↦ B.equiv p (σ p.1)) ha
    (fun y ↦ map_ne_zero_iff _ (B.equiv (y, t₀)).injective |>.2 (hσ₀ y)) (hK ▸ hU)
  have hseam (y : N) : s y = σ y := by
    apply TotalSpace.mk_injective (F := F) (y : M)
    exact (congrArg (fun z : M ↦ TotalSpace.mk' F z (s z)) (hf₀ y)).symm.trans
      ((congrArg (TotalSpace.mk' F (f (y, t₀))) (heq y t₀ hW₀).1).trans (B.zero_eq y (σ y)))
  have hWo : IsOpen (Subtype.val '' W : Set (EuclideanHalfSpace 1)) :=
    (normalIioOpens ε).isOpen.isOpenMap_subtypeVal _ hW
  obtain ⟨δ, hδ, hδW⟩ := exists_normalIio_subset hWo
    ⟨t₀, hW₀, coe_normalIioOpensZero hε0⟩
  refine ⟨s, hsc, hsU, hseam, min δ ε, lt_min hδ hε0, min_le_right _ _, fun y t ht ↦ ?_⟩
  obtain ⟨t', ht', htval⟩ := hδW ((mem_normalIio).2 (ht.trans_le (min_le_left _ _)))
  exact heq y t ((Subtype.ext htval : t' = t) ▸ ht')

end BoundaryExtension

end SmoothCollar

end TauCeti
