/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Support
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Lift
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Topology.PartitionOfUnity.Basic

/-!
# Finite smooth localization in oriented charts

A compactly supported C1 form has a finite decomposition by an actual smooth partition of
unity. Each patch stays in one chart and one fiber of its locally constant orientation sign.
Patches centered away from the boundary avoid the boundary entirely. These refinements allow
the chartwise Stokes theorem to be assembled without changing its orientation conventions.

A compactly supported smooth form is a finite sum of smooth forms supported in prescribed
neighbourhoods of the points of its support
(`TauCeti.SmoothForm.exists_finset_sum_eq_of_forall_mem_nhds`).

Partitions of unity also make linear maps on smooth forms local: a linear map which vanishes on the
forms supported near each point of a set vanishes on the compactly supported forms with support in
this set
(`TauCeti.SmoothForm.apply_eq_zero_of_forall_exists_mem_nhds`).
-/

public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace TauCeti.RoughForm

variable {E H M F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype ι] {k : ℕ}

/-- An actual smooth partition gives a finite decomposition into compact C1 chart-supported
forms with constant chart signs. An interior-centered patch is disjoint from the boundary. -/
theorem exists_finset_smooth_partition_in_charts (φ : RoughForm I M F k)
    (l : Manifold.OrientationLift I M ι) (hφ : IsSmoothForm I 1 φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ)) :
    ∃ s : Finset M, ∃ ρ : SmoothPartitionOfUnity M I M univ,
      φ = ∑ i ∈ s, (fun x ↦ ρ i x • φ x : RoughForm I M F k) ∧
        ∀ i ∈ s,
          IsSmoothForm I 1 (fun x ↦ ρ i x • φ x) ∧
          IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F)
            (fun x ↦ ρ i x • φ x : RoughForm I M F k)) ∧
          _root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F) (fun x ↦ ρ i x • φ x : RoughForm I M F k)
            ⊆ (chartAt H i).source ∧
          (∀ x ∈ _root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F)
            (fun x ↦ ρ i x • φ x : RoughForm I M F k),
            l.signAt i x = l.signAt i i) ∧
          (i ∉ I.boundary M →
            Disjoint (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] F)
              (fun x ↦ ρ i x • φ x : RoughForm I M F k)) (I.boundary M)) := by
  classical
  let V : M → Set M := fun i ↦
    (chartAt H i).source ∩ (l.signAt i) ⁻¹' {l.signAt i i}
  let U : M → Set M := fun i ↦ V i ∩ if i ∈ I.boundary M then univ else (I.boundary M)ᶜ
  have hV : ∀ i, IsOpen (V i) := fun i ↦
    (l.continuousOn_signAt i).isOpen_inter_preimage (chartAt H i).open_source (isOpen_discrete _)
  have hboundary : IsClosed (I.boundary M) := I.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    dsimp only [U]
    split_ifs
    · exact (hV i).inter isOpen_univ
    · exact (hV i).inter hboundary.isOpen_compl
  have hcover : univ ⊆ ⋃ i, U i := by
    intro x _
    refine mem_iUnion.mpr ⟨x, ⟨⟨mem_chart_source H x, rfl⟩, ?_⟩⟩
    split_ifs with hx
    · exact mem_univ x
    · exact hx
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU hcover
  obtain ⟨s, heq, _⟩ := ρ.toPartitionOfUnity.exists_finset_eq_sum_smul
    (show M → E [⋀^Fin k]→L[ℝ] F from φ) hc (subset_univ _)
  refine ⟨s, ρ, ?_, ?_⟩
  · funext x
    exact (congrFun heq x).trans (by simp; rfl)
  · intro i _
    -- Fix the model-fibre view of φ for the ordinary function support lemmas; the form's
    -- tangent-fibre type otherwise leaves an expensive dependent-type identification implicit.
    have hs : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F)
        (fun x ↦ ρ i x • φ x : RoughForm I M F k) ⊆ U i :=
      (_root_.tsupport_smul_subset_left (ρ i) (show M → E [⋀^Fin _]→L[ℝ] F from φ)).trans (hρ i)
    refine ⟨hφ.fun_smul ((ρ i).contMDiff.of_le (by simp)),
      hc.of_isClosed_subset (isClosed_tsupport _) (_root_.tsupport_smul_subset_right (ρ i)
        (show M → E [⋀^Fin _]→L[ℝ] F from φ)),
      fun x hx ↦ (hs hx).1.1, fun x hx ↦ (hs hx).1.2, ?_⟩
    intro hi
    apply disjoint_left.mpr
    intro x hx hxb
    have hh := (hs hx).2
    rw [ite_eq_right hi] at hh
    exact hh hxb

end TauCeti.RoughForm

namespace TauCeti.SmoothForm

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [AddCommGroup G] [Module ℝ G] {k : ℕ}

/-- **Localizing a compactly supported form.** Given a neighbourhood `U y` of each point `y` of a
compactly supported smooth form's support, the form is a finite sum of smooth forms, each supported
in one of these neighbourhoods and in the support of the form. -/
theorem exists_finset_sum_eq_of_forall_mem_nhds {θ : SmoothForm I M F k}
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) θ.val)) {U : M → Set M}
    (hU : ∀ y ∈ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) θ.val, U y ∈ 𝓝 y) :
    ∃ (t : Finset (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) θ.val))
      (η : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) θ.val → SmoothForm I M F k),
      θ = ∑ i ∈ t, η i ∧ ∀ i,
        _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (η i).val ⊆ U i ∧
        _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (η i).val ⊆
          _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) θ.val := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_tsupport _)
    (fun y : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) θ.val ↦ interior (U y))
    (fun _ ↦ isOpen_interior) fun y hy ↦
      mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hU y hy)⟩
  obtain ⟨t, heq, -⟩ := ρ.toPartitionOfUnity.exists_finset_eq_sum_smul
    (show M → E [⋀^Fin k]→L[ℝ] F from θ.val) hc subset_rfl
  refine ⟨t, fun i ↦ funSMulₗ (ρ i) θ, Subtype.ext <| funext fun x ↦ ?_, fun i ↦
    ⟨(tsupport_funSMulₗ_subset_left _ _).trans ((hρ i).trans interior_subset), ?_⟩⟩
  · refine (congrFun heq x).trans ?_
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [coe_funSMulₗ, SmoothPartitionOfUnity.toPartitionOfUnity_toFun_apply]
    -- the two sums agree up to the scalar actions on `E [⋀^Fin k]→L[ℝ] F`, where `heq` was taken,
    -- and on the fibres of the form bundle, which are definitionally the same space
    rfl
  · rw [coe_funSMulₗ]
    -- a form on `M` is read as a function to the forms on the model space
    exact _root_.tsupport_smul_subset_right (ρ i) (show M → E [⋀^Fin k]→L[ℝ] F from θ.val)

/-- **Linear maps on smooth forms are local.** Let `Λ` be a linear map on the smooth `k`-forms of
`M`. If every point of `s` has a neighbourhood `U` such that `Λ` vanishes on the forms supported in
`U`, then `Λ` vanishes on the compactly supported forms with support in `s`. -/
theorem apply_eq_zero_of_forall_exists_mem_nhds (Λ : SmoothForm I M F k →ₗ[ℝ] G) {s : Set M}
    (hs : ∀ y ∈ s, ∃ U ∈ 𝓝 y, ∀ θ : SmoothForm I M F k,
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) θ.val ⊆ U → Λ θ = 0) {θ : SmoothForm I M F k}
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) θ.val))
    (hθ : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) θ.val ⊆ s) : Λ θ = 0 := by
  choose! U hU hΛ using hs
  obtain ⟨t, η, hsum, hη⟩ := exists_finset_sum_eq_of_forall_mem_nhds hc fun y hy ↦ hU y (hθ hy)
  rw [hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hΛ i (hθ i.property) _ (hη i).1

end TauCeti.SmoothForm
