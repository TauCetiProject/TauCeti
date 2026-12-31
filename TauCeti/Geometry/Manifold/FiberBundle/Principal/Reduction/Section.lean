/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Section
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Reduction
public import TauCeti.Topology.FiberBundle.Principal.Reduction.Section
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Smooth reductions and sections of the homogeneous-space bundle

Let `P → B` be a `C^n` principal bundle, `n ≤ ∞`, whose structure group `G` is a finite-dimensional
real Lie group, and let `H` be a closed subgroup of `G`. The homogeneous space `G ⧸ H` is a smooth
`G`-manifold (`Subgroup.quotientChartedSpaceOfIsClosed`). The `C^n` reductions of the structure
group of `P` to `H` correspond to the `C^n` sections of the associated bundle `P ×_G (G ⧸ H)`
(`TauCeti.PrincipalBundle.contMDiffReductionEquivSection`). A reduction `S` corresponds to the
section `b ↦ [p, H]`, for any point `p` of `S` over `b`, and a section `s` to the set of the points
`p` with `s(b) = [p, H]`.

If `τ` is a `C^n` local section of `S`, then `b ↦ [τ(b), H]` is `C^n`. Conversely, near a point of
the base a `C^n` section `s` is `[σ(b), c(b) H]` for a `C^n` local section `σ` of `P` and a `C^n`
map `c` to `G`, because `G → G ⧸ H` is a submersion; then `σ(b) · c(b)` is a `C^n` local section of
the set of `s`.

## Main definitions

* `TauCeti.PrincipalBundle.contMDiffReductionEquivSection`: the bijection between `C^n` reductions
  to `H` and `C^n` sections of `P ×_G (G ⧸ H)`.

## Main results

* `TauCeti.PrincipalBundle.isContMDiffReduction_reductionOfSection_iff`: the set of a section `s` is
  a `C^n` reduction exactly when `s` is `C^n`.
* `TauCeti.PrincipalBundle.IsContMDiffReduction.isClosed`: a reduction to a closed subgroup is
  closed in the total space.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.13 (reductions of the structure group and sections of the associated bundle).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Subgroup TauCeti.AssociatedBundle
open TauCeti.ManifoldTotalSpace (homeomorph)
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

/-- **A reduction to a closed subgroup is closed** in the total space of `P`. -/
theorem IsContMDiffReduction.isClosed {𝕜 B G : Type*} [NontriviallyNormedField 𝕜]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
    {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
    {IG : ModelWithCorners 𝕜 EG HG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace HG G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [PrincipalBundle G P] {n : ℕ∞ω} {H : Subgroup G} {S : Set (TotalSpace G P)}
    (h : IsContMDiffReduction IB IG n H S) (hH : IsClosed (H : Set G)) : IsClosed S :=
  isClosed_of_forall_exists_section h.op_smul_mem_iff h.exists_continuousOn_section hH

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {n : ℕ∞ω} [ENat.LEInfty n] {H : Subgroup G}

/-- **The set of a section of `P ×_G (G ⧸ H)` is a `C^n` reduction exactly when the section is
`C^n`**, for a closed subgroup `H` and `n ≤ ∞`. -/
theorem isContMDiffReduction_reductionOfSection_iff [ContMDiffFiberBundle n G P IB IG]
    (hH : IsClosed (H : Set G)) {s : ∀ b, AssociatedBundle G P (G ⧸ H) b} :
    letI := quotientChartedSpaceOfIsClosed IG hH
    IsContMDiffReduction IB IG n H (reductionOfSection s) ↔
      ContMDiff IB (IB.prod 𝓘(ℝ, QuotientModelSpace IG H)) n
        (fun b ↦ homeomorph (G ⧸ H) (AssociatedBundle G P (G ⧸ H)) ⟨b, s b⟩) := by
  let _ := quotientChartedSpaceOfIsClosed IG hH
  have := contMDiffSMul_quotientOfIsClosed_of_le (I := IG) hH (n := n) ENat.LEInfty.out
  refine ⟨fun h b₀ ↦ ?_, fun hs ↦ ⟨fun _ hp ↦ op_smul_mem_reductionOfSection_iff hp, fun b₀ ↦ ?_⟩⟩
  · obtain ⟨U, hU, hb₀, τ, hτS, hτ⟩ := h.exists_contMDiffOn_section b₀
    refine ((hτ.totalSpaceMk_associatedBundleMk (contMDiffOn_const
      (c := ((1 : G) : G ⧸ H)))).congr fun b hb ↦ ?_).contMDiffAt
      (hU.mem_nhds hb₀)
    rw [← mk_mem_reductionOfSection.1 (hτS b hb)]
  · have := fun b ↦ nonempty_fiber_of_nonempty G P b
    let σ (b : B) : P b := (trivializationAt G P b₀).symm b 1
    have hσ : ContMDiffOn IB (IB.prod IG) n (fun b ↦ homeomorph G P ⟨b, σ b⟩)
        (trivializationAt G P b₀).baseSet := by
      simpa only [preferredSection_def] using
        contMDiffOn_preferredSection (n := n) (G := G) (P := P) (IB := IB) (IG := IG) b₀
    -- In the frame `σ`, the section `s` is the `C^n` map `u` to `G ⧸ H`.
    let u (b : B) : G ⧸ H := sectionFunction s ⟨b, σ b⟩
    have hu : ContMDiffOn IB 𝓘(ℝ, QuotientModelSpace IG H) n u (trivializationAt G P b₀).baseSet :=
      ((contMDiff_sectionFunction (IG := IG) s hs).comp_contMDiffOn hσ).congr fun b _ ↦ by
        rw [comp_apply, Homeomorph.symm_apply_apply]
    -- Lift `u` near `b₀` through the submersion `G → G ⧸ H`.
    obtain ⟨V, hV, hbV, c, hc, hcV⟩ :=
      (isSubmersion_quotientMk (I := IG) hH).exists_contMDiffOn_section_of_surjective
        QuotientGroup.mk_surjective (u b₀)
    refine ⟨(trivializationAt G P b₀).baseSet ∩ u ⁻¹' V,
      hu.continuousOn.isOpen_inter_preimage (trivializationAt G P b₀).open_baseSet hV,
      ⟨mem_baseSet_trivializationAt G P b₀, hbV⟩, fun b ↦ op (c (u b)) • σ b, fun b hb ↦ ?_, ?_⟩
    · rw [mk_mem_reductionOfSection, mk_op_smul_coe_one, hcV _ hb.2]
      exact mk_sectionFunction s (σ b)
    · exact (hσ.mono inter_subset_left).totalSpaceMk_smul
        ((hc.of_le ENat.LEInfty.out).comp (hu.mono inter_subset_left) fun _ hb ↦ hb.2)

variable (IB IG n P) in
/-- **Reductions to a closed subgroup are sections of the homogeneous-space bundle.** For a closed
subgroup `H` of the structure group `G` of a `C^n` principal bundle `P`, `n ≤ ∞`, the `C^n`
reductions of `P` to `H` correspond to the `C^n` sections of the associated bundle `P ×_G (G ⧸ H)`:
the reduction `S` corresponds to the section `b ↦ [p, H]`, for `p` a point of `S` over `b`. -/
def contMDiffReductionEquivSection [ContMDiffFiberBundle n G P IB IG]
    (hH : IsClosed (H : Set G)) :
    letI := quotientChartedSpaceOfIsClosed IG hH
    {S : Set (TotalSpace G P) // IsContMDiffReduction IB IG n H S} ≃
      {s : ∀ b, AssociatedBundle G P (G ⧸ H) b //
        ContMDiff IB (IB.prod 𝓘(ℝ, QuotientModelSpace IG H)) n
          (fun b ↦ homeomorph (G ⧸ H) (AssociatedBundle G P (G ⧸ H)) ⟨b, s b⟩)} :=
  letI := quotientChartedSpaceOfIsClosed IG hH
  { toFun S := ⟨sectionOfReduction H S.property.exists_mk_mem,
      (isContMDiffReduction_reductionOfSection_iff hH).1 <| by
        rw [reductionOfSection_sectionOfReduction S.property.op_smul_mem_iff]
        exact S.property⟩
    invFun s := ⟨reductionOfSection s.val,
      (isContMDiffReduction_reductionOfSection_iff hH).2 s.property⟩
    left_inv S := Subtype.ext <|
      reductionOfSection_sectionOfReduction S.property.op_smul_mem_iff S.property.exists_mk_mem
    right_inv s := Subtype.ext <| sectionOfReduction_reductionOfSection s.val }

@[simp]
theorem coe_contMDiffReductionEquivSection_apply [ContMDiffFiberBundle n G P IB IG]
    (hH : IsClosed (H : Set G))
    (S : {S : Set (TotalSpace G P) // IsContMDiffReduction IB IG n H S}) :
    (contMDiffReductionEquivSection IB IG P n hH S).val =
      sectionOfReduction H S.property.exists_mk_mem :=
  (rfl)

@[simp]
theorem coe_contMDiffReductionEquivSection_symm_apply [ContMDiffFiberBundle n G P IB IG]
    (hH : IsClosed (H : Set G)) :
    letI := quotientChartedSpaceOfIsClosed IG hH
    ∀ s : {s : ∀ b, AssociatedBundle G P (G ⧸ H) b //
        ContMDiff IB (IB.prod 𝓘(ℝ, QuotientModelSpace IG H)) n
          (fun b ↦ homeomorph (G ⧸ H) (AssociatedBundle G P (G ⧸ H)) ⟨b, s b⟩)},
      ((contMDiffReductionEquivSection IB IG P n hH).symm s).val = reductionOfSection s.val :=
  fun _ ↦ (rfl)

end TauCeti.PrincipalBundle
