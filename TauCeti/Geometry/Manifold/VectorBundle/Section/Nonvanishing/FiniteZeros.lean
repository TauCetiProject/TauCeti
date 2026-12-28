/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Section.Basic
public import TauCeti.Topology.VectorBundle.Section.Homotopy
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Geometry.Manifold.SmoothApprox.NowhereZero
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing.Extension
import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Smul

/-!
# Sections with finitely many zeros

Let `E → B` be a continuous real vector bundle over a compact Hausdorff manifold `B`, possibly with
boundary or corners. Neither the bundle nor the base is assumed to be smooth. If the rank of `E` is
at least the dimension of `B`, a continuous section of `E` with no zeros on a closed set `D` can be
changed outside `D` to a continuous section with finitely many zeros
(`ModelWithCorners.exists_continuous_section_finite_zeros_eqOn`). This is the analogue, one
dimension lower, of `TauCeti.exists_continuous_section_forall_ne_zero_eqOn`, and is proved in the
same way: the cover-and-cutoff argument `TauCeti.exists_continuous_section_eventually_ne_zero_eqOn`
is applied to the cofinite filter. Locally this is an approximation statement for maps from a
compact subset of a chart domain to a normed space
(`PartialEquiv.exists_continuousOn_finite_zeros_dist_lt`).

If the rank of `E` is larger than the dimension of `B`, it follows that any two continuous sections
without zeros are homotopic through sections without zeros outside a finite subset of `B`
(`ModelWithCorners.exists_finite_nonvanishingHomotopicOn_compl`). Indeed the straight line between
them is a section over `B × [0, 1]` without zeros over the two ends, and the dimension of
`B × [0, 1]` is at most the rank of `E`, so this section can be changed away from the ends to have
finitely many zeros.
To avoid adding a boundary, the interval is replaced by a circle, on which the segment is run
through forwards and then backwards. In a bundle of real rank four over a closed
three-manifold, such as a spinor bundle, the finite set is where a homotopy is obstructed.

## Main results

* `ModelWithCorners.exists_continuous_section_finite_zeros_eqOn`: in a bundle of rank at least the
  dimension of its compact base, a section without zeros on a closed set can be changed outside this
  set to a section with finitely many zeros.
* `ModelWithCorners.exists_finite_nonvanishingHomotopicOn_compl`: in a bundle of rank larger than
  the dimension of its compact base, sections without zeros are homotopic through such sections
  outside a finite set.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapters 3 and 4.
-/

public section

open Bundle Filter Module Set TauCeti Topology
open scoped Manifold

namespace ModelWithCorners

variable {E' H B F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E' H) [TopologicalSpace B] [ChartedSpace H B] [T2Space B]
  [CompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

include I in
/-- **Sections with finitely many zeros.** Let `E` be a continuous real vector bundle over a compact
Hausdorff manifold `B`, possibly with boundary or corners, whose fibre `F` has at least the
dimension of `B`. A continuous section of `E` with no zeros on a closed set `D` can be changed
outside `D` to a continuous section with finitely many zeros. -/
theorem exists_continuous_section_finite_zeros_eqOn (hdim : finrank ℝ E' ≤ finrank ℝ F)
    {D : Set B} (hD : IsClosed D) {σ : ∀ x, E x}
    (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F E)) (hσD : ∀ x ∈ D, σ x ≠ 0) :
    ∃ σ' : ∀ x, E x, Continuous (fun x ↦ (⟨x, σ' x⟩ : TotalSpace F E)) ∧
      (∀ x ∈ D, σ' x = σ x) ∧ {x | σ' x = 0}.Finite := by
  rcases isEmpty_or_nonempty B with _ | _
  · exact ⟨σ, hσ, fun _ _ ↦ rfl, toFinite _⟩
  have : FiniteDimensional ℝ E' := .of_locallyCompact_manifold B I
  simpa [eventually_cofinite] using
    exists_continuous_section_eventually_ne_zero_eqOn (f := cofinite)
      (fun s hs ↦ isClosed_compl_iff.1 (mem_cofinite.1 hs).isClosed)
      (fun x₀ T g δ hT hTx₀ hg hδ ↦ by
        obtain ⟨h, hh, hh₀, hhg⟩ := (extChartAt I x₀).exists_continuousOn_finite_zeros_dist_lt
          (continuousOn_extChartAt x₀) (continuousOn_extChartAt_symm x₀) hdim hT
          (by rwa [extChartAt_source]) hg hδ
        exact ⟨h, by rwa [extChartAt_source] at hh, by simpa [eventually_cofinite] using hh₀,
          hhg⟩) hD hσ hσD

include I in
/-- **Sections without zeros are homotopic outside a finite set.** Let `E` be a continuous real
vector bundle over a compact Hausdorff manifold `B`, possibly with boundary or corners, whose fibre
`F` has larger dimension than `B`. Any two continuous sections of `E` without zeros are homotopic
through sections without zeros over the complement of a finite set. -/
theorem exists_finite_nonvanishingHomotopicOn_compl (hdim : finrank ℝ E' < finrank ℝ F)
    {V W : ∀ x, E x} (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) (hW₀ : ∀ x, W x ≠ 0) :
    ∃ P : Set B, P.Finite ∧ NonvanishingHomotopicOn F Pᶜ V W := by
  rcases isEmpty_or_nonempty B with _ | _
  · obtain rfl : V = W := funext fun x ↦ isEmptyElim x
    exact ⟨∅, finite_empty, .refl hV.continuousOn fun x _ ↦ hV₀ x⟩
  have : FiniteDimensional ℝ E' := .of_locallyCompact_manifold B I
  let p : C(B × Circle, B) := ContinuousMap.fst
  -- The height `w` on the circle is `0` at `1` and `1` at `-1`.
  let w (z : Circle) : ℝ := (1 - (z : ℂ).re) / 2
  have hw : Continuous w := by fun_prop
  let ρ (q : B × Circle) : (p *ᵖ E) q := (1 - w q.2) • V q.1 + w q.2 • W q.1
  -- These equalities hold in the fibre of `E`, which is by definition the fibre of the pullback.
  have hρ₀ (q : B × Circle) (hq : w q.2 = 0) : ρ q = V q.1 :=
    (by simp [hq] : (1 - w q.2) • V q.1 + w q.2 • W q.1 = V q.1)
  have hρ₁ (q : B × Circle) (hq : w q.2 = 1) : ρ q = W q.1 :=
    (by simp [hq] : (1 - w q.2) • V q.1 + w q.2 • W q.1 = W q.1)
  have hρ : Continuous fun q ↦ (⟨q, ρ q⟩ : TotalSpace F (p *ᵖ E)) := by
    refine (inducing_pullbackTotalSpaceEmbedding F E p).continuous_iff.2
      (continuous_id.prodMk ?_)
    exact Continuous.add_totalSpace ℝ
      (Continuous.smul_totalSpace (c := fun q : B × Circle ↦ 1 - w q.2) (by fun_prop)
        (hV.comp continuous_fst))
      (Continuous.smul_totalSpace (c := fun q : B × Circle ↦ w q.2) (by fun_prop)
        (hW.comp continuous_fst))
  have hD : IsClosed {q : B × Circle | w q.2 = 0 ∨ w q.2 = 1} :=
    (isClosed_eq (by fun_prop) continuous_const).union (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨ρ', hρ', hρρ', hfin⟩ := (I.prod
    𝓘(ℝ, EuclideanSpace ℝ (Fin 1))).exists_continuous_section_finite_zeros_eqOn
    (by simpa using hdim) hD hρ (by
      rintro q (hq | hq)
      · exact fun h ↦ hV₀ q.1 ((hρ₀ q hq).symm.trans h)
      · exact fun h ↦ hW₀ q.1 ((hρ₁ q hq).symm.trans h))
  -- Go from `1` to `-1` along the upper half of the circle.
  let γ (t : unitInterval) : Circle := Circle.exp (Real.pi * t)
  have hγ : Continuous γ := by fun_prop
  have hγ₀ : w (γ 0) = 0 := by simp [w, γ]
  have hγ₁ : w (γ 1) = 1 := by simp [w, γ]
  refine ⟨Prod.fst '' {q | ρ' q = 0}, hfin.image _, (nonvanishingHomotopicOn_iff ..).2
    ⟨fun x t ↦ ρ' (x, γ t), ?_, fun x hx t h ↦ hx ⟨(x, γ t), h, rfl⟩, fun x _ ↦ ?_, fun x _ ↦ ?_⟩⟩
  · exact ((Pullback.continuous_lift F E p).comp (hρ'.comp
      (continuous_fst.prodMk (hγ.comp continuous_snd)))).continuousOn
  · exact (hρρ' _ (.inl hγ₀)).trans (hρ₀ (x, γ 0) hγ₀)
  · exact (hρρ' _ (.inr hγ₁)).trans (hρ₁ (x, γ 1) hγ₁)

end ModelWithCorners
