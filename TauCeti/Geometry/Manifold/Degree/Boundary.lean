/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Integral
import Mathlib.Topology.LocalAtTarget
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset
import TauCeti.Geometry.Manifold.RegularValue.Fibre

/-!
# Local degree integrals away from the boundary

On a compact manifold with boundary, the local integral formula for a regular value holds
whenever the fibre avoids the boundary. Restricting to an open neighbourhood in the target
disjoint from the image of the boundary gives a proper map with boundaryless source. The
orientations and integration of forms supported over that neighbourhood agree with their
unrestricted counterparts.
-/

public noncomputable section

open Function Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

open Manifold.Orientation

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N] [CompactSpace M]
  {k : ℕ} {f : M → N} {y : N}

omit [T2Space M] [T2Space N] [CompactSpace M] in
private theorem regularValue_and_degree_restrictPreimage
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    (hf : ContMDiff I J ∞ f) (hy : IsRegularValue I J f y) {V : Opens N} (hyV : y ∈ V) :
    let U : Opens M := ⟨f ⁻¹' (V : Set N), V.isOpen.preimage hf.continuous⟩
    let F : U → V := (V : Set N).restrictPreimage f
    IsRegularValue I J F ⟨y, hyV⟩ ∧
      degreeAtRegularValue (o.restrict U) (o'.restrict V) F ⟨y, hyV⟩ =
        degreeAtRegularValue o o' f y := by
  let U : Opens M := ⟨f ⁻¹' (V : Set N), V.isOpen.preimage hf.continuous⟩
  let F : U → V := (V : Set N).restrictPreimage f
  let y' : V := ⟨y, hyV⟩
  have hF : ContMDiff I J ∞ F :=
    (ContMDiff.subtypeVal_comp_iff V F).1 (hf.comp contMDiff_subtypeVal)
  have hVmd : MDifferentiable J J (Subtype.val : V → N) :=
    (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp)
  have hcomp : (Subtype.val : V → N) ∘ F = f ∘ (Subtype.val : U → M) := rfl
  have hreg : IsRegularValue I J F y' := by
    rw [isRegularValue_iff]
    intro x hx
    have hx' : f x.val = y := congrArg Subtype.val hx
    have h := (hy.restrict U).isRegularPoint hx'
    change IsRegularPoint I J ((Subtype.val : V → N) ∘ F) x at h
    rw [isRegularPoint_iff, mfderiv_comp x (hVmd _) (hF.mdifferentiableAt (by simp))] at h
    apply isRegularPoint_iff.2
    intro v
    obtain ⟨w, hw⟩ := h (mfderiv J J (Subtype.val : V → N) (F x) v)
    exact ⟨w, (bijective_mfderiv_subtype_val (I := J) (F x)).injective hw⟩
  have hfib : (Subtype.val : U → M) '' (F ⁻¹' {y'}) = f ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact congrArg Subtype.val (show F z = y' from hz)
    · intro hx
      have hx' : f x = y := hx
      refine ⟨⟨x, show f x ∈ V from hx' ▸ y'.property⟩, ?_, rfl⟩
      exact Subtype.ext hx'
  have hdeg : degreeAtRegularValue (o.restrict U) (o'.restrict V) F y' =
      degreeAtRegularValue o o' f y := by
    rw [degreeAtRegularValue_def, degreeAtRegularValue_def, ← hfib,
      finsum_mem_image Subtype.val_injective.injOn]
    exact finsum_mem_congr rfl fun z _ ↦ orientationSign_restrict_of_comp_eq hcomp o o' z
  exact ⟨hreg, hdeg⟩

/-- For a regular value outside the image of the boundary of a compact smooth manifold, its
signed fibre count is finite and computes pullback integrals of top forms supported sufficiently
near that value. -/
theorem finite_preimage_and_exists_mem_nhds_integralTopForm_mpullback_eq_degreeAtRegularValue_mul
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    (hf : ContMDiff I J ∞ f) (hy : IsRegularValue I J f y) (hyB : y ∉ f '' I.boundary M) :
    (f ⁻¹' {y}).Finite ∧ ∃ V ∈ 𝓝 y, ∀ φ : RoughForm J N ℝ k, IntegrableTopForm φ →
      _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ) φ ⊆ V →
        integralTopForm o (mpullback I J f φ) =
          degreeAtRegularValue o o' f y * integralTopForm o' φ := by
  have hc : IsCompact (f '' I.boundary M) :=
    (I.isClosed_boundary (n := 1) one_ne_zero).isCompact.image hf.continuous
  let V : Opens N := ⟨(f '' I.boundary M)ᶜ, hc.isClosed.isOpen_compl⟩
  let U : Opens M := ⟨f ⁻¹' (V : Set N), V.isOpen.preimage hf.continuous⟩
  let F : U → V := (V : Set N).restrictPreimage f
  let y' : V := ⟨y, hyB⟩
  have hu : ∀ x : U, I.IsInteriorPoint x.val := by
    intro x
    rw [← show x.val ∈ I.interior M ↔ I.IsInteriorPoint x.val from Iff.rfl, ← I.compl_boundary]
    exact fun h ↦ x.property ⟨x.val, h, rfl⟩
  have : BoundarylessManifold I U :=
    ⟨fun x ↦ I.isInteriorPoint_iff_isInteriorPoint_val.2 (hu x)⟩
  have hF : ContMDiff I J ∞ F :=
    (ContMDiff.subtypeVal_comp_iff V F).1 (hf.comp contMDiff_subtypeVal)
  have hproper : IsProperMap F := hf.continuous.isProperMap.restrictPreimage V
  have hUmd : MDifferentiable I I (Subtype.val : U → M) :=
    (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp)
  have hVmd : MDifferentiable J J (Subtype.val : V → N) :=
    (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp)
  have hcomp : (Subtype.val : V → N) ∘ F = f ∘ (Subtype.val : U → M) := rfl
  obtain ⟨hreg, hdeg⟩ := regularValue_and_degree_restrictPreimage o o' hf hy y'.property
  refine ⟨IsRegularValue.finite_preimage (o.card_eq.symm.trans o'.card_eq) hf.continuous hy, ?_⟩
  obtain ⟨S, hS, hInt⟩ := exists_mem_nhds_integralTopForm_mpullback_eq_degreeAtRegularValue_mul
    (o.restrict U) (o'.restrict V) (hF.of_le (by simp)) hproper hreg
  obtain ⟨T, hTS, hT, hyT⟩ := mem_nhds_iff.1 hS
  refine ⟨Subtype.val '' T, (V.isOpenEmbedding'.isOpenMap _ hT).mem_nhds ⟨y', hyT, rfl⟩,
    fun φ hφ hφT ↦ ?_⟩
  have hφV : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ) φ ⊆ V := by
    intro z hz
    obtain ⟨w, -, rfl⟩ := hφT hz
    exact w.property
  have hrestrict : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] ℝ)
      (mpullback J J (Subtype.val : V → N) φ) ⊆ S := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hφT
      (RoughForm.tsupport_mpullback_subset_preimage continuous_subtypeVal φ hz)
    exact hTS (Subtype.val_injective hwz ▸ hw)
  have h := hInt _ ((V.integrableTopForm_mpullback_subtypeVal_iff hφV).2 hφ) hrestrict
  rw [← mpullback_comp (hF.mdifferentiable (by simp)) hVmd, hcomp,
    mpullback_comp hUmd (hf.mdifferentiable (by simp)),
    integralTopForm_mpullback_subtypeVal o U, hdeg,
    integralTopForm_mpullback_subtypeVal o' V hφV] at h
  · exact h
  · exact (RoughForm.tsupport_mpullback_subset_preimage hf.continuous φ).trans (preimage_mono hφV)

end TauCeti
