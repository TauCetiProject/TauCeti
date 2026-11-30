/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient
public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Geometry.Manifold.Complex.Chart
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Local products over coincident branches

The product of a holomorphic coordinate over the points of a quotient fibre in a small
neighbourhood is the local holomorphic function used to construct charts on the coincident
branch quotient (McDuff–Salamon, *J-holomorphic Curves and Symplectic Topology*,
Proposition 2.5.1). The product is defined on the topological quotient, before any complex
structure has been put on that quotient.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.CoincidentBranchQuotient

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] {u : S → N}

/-- The product of `φ` over the points of the fibre of `q` lying in `V`. -/
noncomputable def branchProduct (V : Set S) (φ : S → ℂ)
    (q : CoincidentBranchQuotient I u) : ℂ :=
  ∏ᶠ y ∈ V ∩ mk I u ⁻¹' {q}, φ y

/-- The characteristic equation for the product on a quotient fibre. -/
theorem branchProduct_eq_finprod (V : Set S) (φ : S → ℂ)
    (q : CoincidentBranchQuotient I u) :
    branchProduct V φ q = ∏ᶠ y ∈ V ∩ mk I u ⁻¹' {q}, φ y :=
  (rfl)

/-- A finite fibre presents the local product as an ordinary finite product. -/
theorem branchProduct_eq_prod {V : Set S} {φ : S → ℂ}
    {q : CoincidentBranchQuotient I u} (h : (V ∩ mk I u ⁻¹' {q}).Finite) :
    branchProduct V φ q = ∏ y ∈ h.toFinset, φ y :=
  finprod_mem_eq_finite_toFinset_prod _ h

/-- A finite local product vanishes exactly when one of its factors vanishes. -/
theorem branchProduct_eq_zero_iff {V : Set S} {φ : S → ℂ}
    {q : CoincidentBranchQuotient I u} (h : (V ∩ mk I u ⁻¹' {q}).Finite) :
    branchProduct V φ q = 0 ↔ ∃ y ∈ V, mk I u y = q ∧ φ y = 0 := by
  classical
  rw [branchProduct_eq_prod h, Finset.prod_eq_zero_iff]
  simp only [h.mem_toFinset, mem_inter_iff, mem_preimage, mem_singleton_iff]
  aesop

/-- If all factors have norm at most one, the local product is bounded by each of its factors. -/
theorem norm_branchProduct_le {V : Set S} {φ : S → ℂ}
    {q : CoincidentBranchQuotient I u} (h : (V ∩ mk I u ⁻¹' {q}).Finite)
    (hb : ∀ y ∈ V, ‖φ y‖ ≤ 1) {w : S} (hw : w ∈ V) (hwq : mk I u w = q) :
    ‖branchProduct V φ q‖ ≤ ‖φ w‖ := by
  classical
  have hw' : w ∈ h.toFinset := h.mem_toFinset.2 ⟨hw, hwq⟩
  rw [branchProduct_eq_prod h, ← Finset.mul_prod_erase _ _ hw', norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun y hy ↦
    hb y (h.mem_toFinset.1 (Finset.mem_of_mem_erase hy)).1

variable [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ N] {J : SmoothAlmostComplexStructure I N}
  [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]

open SmoothAlmostComplexStructure RiemannSurface

private theorem eventually_forall_ne_mk_frontier
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {V : Set S} {z : S}
    (hfr : ∀ y ∈ frontier V, mk I u y ≠ mk I u z) :
    ∀ᶠ w in 𝓝 z, ∀ y ∈ frontier V, mk I u y ≠ mk I u w := by
  have hclosed := isClosedMap_mk hu hJu hne _ (isClosed_frontier (s := V))
  have hmem : mk I u z ∉ mk I u '' frontier V := by
    rintro ⟨y, hy, heq⟩
    exact hfr y hy heq
  filter_upwards [continuous_mk.continuousAt.preimage_mem_nhds
    (hclosed.isOpen_compl.mem_nhds hmem)] with w hw y hy heq
  exact hw ⟨y, hy, heq⟩

/-- Away from the critical values and fibres meeting the frontier of `V`, the pullback of the
local product is holomorphic. -/
theorem mdifferentiableAt_branchProduct_comp_mk_of_notMem
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    {V : Set S} (hV : IsOpen V) {φ : S → ℂ}
    (hφ : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    {w : S} (hw : w ∉ criticalValuePreimage I u)
    (hfr : ∀ y ∈ frontier V, mk I u y ≠ mk I u w) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (branchProduct V φ ∘ mk I u) w := by
  classical
  have hne := exists_apply_ne_of_notMem_criticalValuePreimage hw
  set C := {ζ | GermFactorsThrough u w u ζ}
  have hC : C.Finite := by
    simpa only [C, preimage_mk_singleton_mk_of_notMem hu hJu hne hw] using
      finite_preimage_mk (hu.of_le one_le_two) hJu hne (mk I u w)
  obtain ⟨ψ, hψ, hev⟩ :=
    exists_eventually_inter_setOf_germFactorsThrough_eq_image hu hJu hw hV
      fun y hy h ↦ hfr y hy ((mk_eq_mk_iff_of_notMem hu hJu hne hw).2 h).symm
  have hB : (criticalValuePreimage I u)ᶜ ∈ 𝓝 w :=
    (finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).isClosed.compl_mem_nhds hw
  have heq : branchProduct V φ ∘ mk I u =ᶠ[𝓝 w]
      fun w' ↦ ∏ ζ ∈ (hC.inter_of_left V).toFinset, φ (ψ ζ w') := by
    filter_upwards [hev, hB] with w' ⟨hw'eq, hinj⟩ hw'B
    simp only [Function.comp_apply, branchProduct_eq_finprod]
    rw [preimage_mk_singleton_mk_of_notMem hu hJu hne hw'B, hw'eq,
      finprod_mem_image hinj,
      finprod_mem_eq_finite_toFinset_prod _ (hC.inter_of_left V)]
  refine heq.mdifferentiableAt_iff.2 ?_
  have hd := MDifferentiableAt.prod (I := 𝓘(ℂ)) (𝕜 := ℂ) (z := w)
    (t := (hC.inter_of_left V).toFinset)
    (f := fun ζ w' ↦ φ (ψ ζ w')) (fun ζ hζ ↦ ?_)
  · simpa only [Finset.prod_fn] using hd
  · have hζ' : ζ ∈ C ∩ V := (hC.inter_of_left V).mem_toFinset.1 hζ
    exact ((hψ ζ hζ'.1).1 ▸ hφ ζ hζ'.2).comp w (hψ ζ hζ'.1).2

omit [T2Space S] in
/-- At a centred point, the local product tends to zero because one factor tends to zero and
all remaining factors have norm at most one. -/
private theorem continuousAt_branchProduct_comp_mk
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {V : Set S} {z : S} (hV : V ∈ 𝓝 z)
    {φ : S → ℂ} (hφ : ContinuousAt φ z) (hφz : φ z = 0)
    (hb : ∀ y ∈ V, ‖φ y‖ ≤ 1) :
    ContinuousAt (branchProduct V φ ∘ mk I u) z := by
  have hfin (q) := (finite_preimage_mk hu hJu hne q).inter_of_right V
  have hz : branchProduct V φ (mk I u z) = 0 :=
    (branchProduct_eq_zero_iff (hfin _)).2 ⟨z, mem_of_mem_nhds hV, rfl, hφz⟩
  rw [ContinuousAt, Function.comp_apply, hz]
  refine squeeze_zero_norm' (a := fun w ↦ ‖φ w‖) ?_ ?_
  · filter_upwards [hV] with w hw
    exact norm_branchProduct_le (hfin _) hb hw rfl
  · simpa only [hφz, norm_zero] using hφ.norm.tendsto

/-- The centred product is continuous on the topological quotient. -/
theorem continuousAt_branchProduct
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {V : Set S} {z : S} (hV : V ∈ 𝓝 z)
    {φ : S → ℂ} (hφ : ContinuousAt φ z) (hφz : φ z = 0)
    (hb : ∀ y ∈ V, ‖φ y‖ ≤ 1) :
    ContinuousAt (branchProduct V φ) (mk I u z) := by
  have hc := continuousAt_branchProduct_comp_mk (hu.of_le one_le_two) hJu hne hV hφ hφz hb
  rw [ContinuousAt,
    ← (isOpenMap_mk hu hJu hne).map_nhds_eq continuous_mk.continuousAt]
  exact tendsto_map'_iff.2 hc

/-- The critical point is removable for the local product. The frontier condition prevents a
factor from entering or leaving the product near the base fibre. -/
theorem mdifferentiableAt_branchProduct_comp_mk
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {V : Set S} (hV : IsOpen V) {z : S} (hz : z ∈ V)
    {φ : S → ℂ} (hφ : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hφz : φ z = 0) (hb : ∀ y ∈ V, ‖φ y‖ ≤ 1)
    (hfr : ∀ y ∈ frontier V, mk I u y ≠ mk I u z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (branchProduct V φ ∘ mk I u) z := by
  have hc := (continuousAt_branchProduct hu hJu hne
    (hV.mem_nhds hz) (hφ z hz).continuousAt hφz hb).comp continuous_mk.continuousAt
  have hfr' := eventually_forall_ne_mk_frontier hu hJu hne hfr
  have hB : ((criticalValuePreimage I u) \ {z})ᶜ ∈ 𝓝 z :=
    ((finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).sdiff).isClosed.compl_mem_nhds
      fun h ↦ h.2 rfl
  refine mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE hc ?_
  filter_upwards [self_mem_nhdsWithin, hfr'.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds hB] with w hw hfw hwB
  exact mdifferentiableAt_branchProduct_comp_mk_of_notMem hu hJu hV hφ
    (fun h ↦ hwB ⟨h, hw⟩) hfw

/-- A centred holomorphic coordinate with an isolated zero yields, in every prescribed
neighbourhood, a branch product holomorphic across the critical point. Its only zero on the
quotient is the class of the centre. -/
theorem exists_isOpen_branchProduct
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S} {φ : S → ℂ}
    (hφ : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) (hφz : φ z = 0)
    (hzero : ∀ᶠ y in 𝓝 z, φ y = 0 → y = z) {W : Set S} (hW : W ∈ 𝓝 z) :
    ∃ V ⊆ W, IsOpen V ∧ z ∈ V ∧
      (∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (branchProduct V φ ∘ mk I u) w) ∧
      ∀ q, branchProduct V φ q = 0 ↔ q = mk I u z := by
  have hb : ∀ᶠ y in 𝓝 z, ‖φ y‖ ≤ 1 := by
    have hnorm : ‖φ z‖ < 1 := by simp [hφz]
    exact ((hφ.self_of_nhds.continuousAt.norm).eventually (gt_mem_nhds hnorm)).mono
      fun _ h ↦ h.le
  obtain ⟨V, hVsub, hVo, hzV, hiso⟩ :=
    exists_isOpen_forall_mem_closure_apply_eq_imp_eq (hu.of_le one_le_two) hJu hne
      (inter_mem hW (inter_mem hφ (inter_mem hb hzero)))
  have hVW : V ⊆ W := hVsub.trans inter_subset_left
  have hVφ : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y := fun y hy ↦ (hVsub hy).2.1
  have hVb : ∀ y ∈ V, ‖φ y‖ ≤ 1 := fun y hy ↦ (hVsub hy).2.2.1
  have hfr : ∀ y ∈ frontier V, mk I u y ≠ mk I u z := by
    intro y hy heq
    have hyz := hiso y hy.1 (apply_eq_of_mk_eq hu.continuous heq)
    apply hy.2
    rw [hVo.interior_eq, hyz]
    exact hzV
  have hd := mdifferentiableAt_branchProduct_comp_mk hu hJu hne hVo hzV hVφ hφz hVb hfr
  have hfr' := eventually_forall_ne_mk_frontier hu hJu hne hfr
  have hB : ((criticalValuePreimage I u) \ {z})ᶜ ∈ 𝓝 z :=
    ((finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).sdiff).isClosed.compl_mem_nhds
      fun h ↦ h.2 rfl
  refine ⟨V, hVW, hVo, hzV, ?_, fun q ↦ ?_⟩
  · filter_upwards [hfr', hB] with w hfw hwB
    by_cases hwz : w = z
    · exact hwz ▸ hd
    · exact mdifferentiableAt_branchProduct_comp_mk_of_notMem hu hJu hVo hVφ
        (fun h ↦ hwB ⟨h, hwz⟩) hfw
  · have hfin := (finite_preimage_mk (hu.of_le one_le_two) hJu hne q).inter_of_right V
    rw [branchProduct_eq_zero_iff hfin]
    constructor
    · rintro ⟨y, hyV, hyq, hy0⟩
      exact hyq.symm.trans (congrArg (mk I u) ((hVsub hyV).2.2.2 hy0))
    · rintro rfl
      exact ⟨z, hzV, rfl, hφz⟩

end TauCeti.CoincidentBranchQuotient
