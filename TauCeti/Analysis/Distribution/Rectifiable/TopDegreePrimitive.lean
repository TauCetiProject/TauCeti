/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Flat.Simplex.Subdivision.AffineChain
public import TauCeti.Analysis.Distribution.Mass.Cone
public import TauCeti.Analysis.Distribution.Rectifiable.Integral
import TauCeti.Analysis.Distribution.Rectifiable.SimplexPushforward

/-!
# Compactly supported top-degree primitives

A positive-dimensional affine cycle in a simplex has an integral simplicial cone. After a
Lipschitz parametrization into a Euclidean space of one higher dimension, its cone has integer
multiplicity by the signed fibre-count formula for top-dimensional simplices. Such a
Lipschitz-parametrized affine cycle has a compactly supported integral primitive exactly when
it is integer rectifiable.

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.15, 4.1.30.
-/

public noncomputable section

open Convexity Distribution Filter MeasureTheory Module Set TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace TauCeti.AffineChain

variable {k m n : ℕ}

local notation "D[" p "]" => EuclideanSpace ℝ (Fin p)
local notation "B[" p "]" => StdSimplex ℝ (Fin (p + 1))
local notation "C[" p ", " q "]" => (Fin (p + 1) → B[q]) →₀ ℤ
local notation "Cur[" p ", " q "]" => 𝓓((⊤ : Opens D[q]), D[q] [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- A Lipschitz image of an integral affine chain of top target dimension is integer rectifiable.
The map only needs to be Lipschitz on the parameter simplex. -/
theorem isIntegerRectifiable_lipschitzPushforward_coordinateCurrent_top
    (c : C[n, m]) {g : D[m] → D[n]} {L : ℝ≥0} (hg : LipschitzOnWith L g (fullSimplex m)) :
    IsIntegerRectifiable (lipschitzPushforward (coordinateCurrent n m c) g : Cur[n, n]) := by
  obtain ⟨f, hf, heq⟩ := hg.extend_finite_dimension
  rw [lipschitzPushforward_congr (heq.mono (dsupport_coordinateCurrent_subset c))]
  induction c using Finsupp.induction_linear with
  | zero => simp [isIntegerRectifiable_zero]
  | add c d hc hd =>
    rw [map_add, lipschitzPushforward_add (isNormal_coordinateCurrent c)
      (isNormal_coordinateCurrent d)
      (isCompact_dsupport_coordinateCurrent c) (isCompact_dsupport_coordinateCurrent d)
      (subset_univ _) (subset_univ _) hf.lipschitzOnWith univ_mem univ_mem]
    exact hc.add hd
  | single v a =>
    rw [coordinateCurrent_single, ← Int.cast_smul_eq_zsmul ℝ a, lipschitzPushforward_smul,
      lipschitzPushforward_vertexCurrent v hf.lipschitzOnWith]
    obtain ⟨K, hK⟩ := exists_lipschitzWith_coordinateAffineMap v
    convert (isIntegerRectifiable_lipschitzPushforward_simplexCurrent_top
      (hf.comp hK).lipschitzOnWith).zsmul a using 1
    ext ω
    simp

/-- A positive-dimensional affine cycle mapped into a Euclidean space of one higher dimension
has a compactly supported, integer-rectifiable primitive supported in the parametrized simplex. -/
theorem exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent
    (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    {g : D[m] → D[k + 2]} {L : ℝ≥0} (hg : LipschitzOnWith L g (fullSimplex m)) :
    ∃ Q : Cur[k + 2, k + 2], IsIntegerRectifiable Q ∧ IsCompact (dsupport Q) ∧
      dsupport Q ⊆ g '' fullSimplex m ∧
      Q ∘L extDerivCLM = (lipschitzPushforward (coordinateCurrent (k + 1) m c) g :
        Cur[k + 1, k + 2]) := by
  obtain ⟨f, hf, heq⟩ := hg.extend_finite_dimension
  let b : B[m] := StdSimplex.single (0 : Fin (m + 1))
  let c' := AffineChain.cone b (k + 1) c
  let P := coordinateCurrent (k + 2) m c'
  have hsub : dsupport (lipschitzPushforward P f : Cur[k + 2, k + 2]) ⊆ f '' dsupport P :=
    dsupport_lipschitzPushforward_subset
      (isNormal_coordinateCurrent c') (isCompact_dsupport_coordinateCurrent c') (subset_univ _)
      hf.lipschitzOnWith univ_mem
  refine ⟨lipschitzPushforward P f,
    isIntegerRectifiable_lipschitzPushforward_coordinateCurrent_top c' hf.lipschitzOnWith,
    ((isCompact_dsupport_coordinateCurrent c').image hf.continuous).of_isClosed_subset
      isClosed_dsupport hsub, hsub.trans ?_, ?_⟩
  · rw [image_congr heq]
    exact image_mono (dsupport_coordinateCurrent_subset c')
  · rw [lipschitzPushforward_comp_extDerivCLM (isNormal_coordinateCurrent c')
      (isCompact_dsupport_coordinateCurrent c') (subset_univ _) hf.lipschitzOnWith univ_mem]
    have hP : P ∘L extDerivCLM = coordinateCurrent (k + 1) m c := by
      simp only [P, c', coordinateCurrent_comp_extDerivCLM, boundary_cone, hc, map_zero, sub_zero]
    rw [hP]
    exact (lipschitzPushforward_congr (heq.mono (dsupport_coordinateCurrent_subset c))).symm

/-- The cone of a codimension-one Lipschitz-parametrized affine cycle is supported in the
parametrized simplex, for every vertex. -/
theorem dsupport_cone_lipschitzPushforward_coordinateCurrent_subset_image
    (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    {g : D[m] → D[k + 2]} {L : ℝ≥0} (hg : LipschitzOnWith L g (fullSimplex m))
    {T : Cur[k + 1, k + 2]} (hT : T = lipschitzPushforward (coordinateCurrent (k + 1) m c) g)
    (p : D[k + 2]) :
    dsupport (Distribution.cone p T) ⊆ g '' fullSimplex m := by
  obtain ⟨Q, -, hQK, hQS, hQT⟩ :=
    exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent c hc hg
  rw [← hT] at hQT
  rw [← hQT, cone_comp_extDerivCLM_eq_self_of_isCompact_dsupport (by simp) p hQK (subset_univ _)]
  exact hQS

/-- The cone of a codimension-one Lipschitz-parametrized affine cycle has that cycle as its
boundary, for every vertex. -/
theorem cone_lipschitzPushforward_coordinateCurrent_comp_extDerivCLM
    (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    {g : D[m] → D[k + 2]} {L : ℝ≥0} (hg : LipschitzOnWith L g (fullSimplex m))
    {T : Cur[k + 1, k + 2]} (hT : T = lipschitzPushforward (coordinateCurrent (k + 1) m c) g)
    (p : D[k + 2]) :
    Distribution.cone p T ∘L extDerivCLM = T := by
  obtain ⟨Q, -, hQK, -, hQT⟩ :=
    exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent c hc hg
  rw [← hT] at hQT
  rw [← hQT, cone_comp_extDerivCLM_eq_self_of_isCompact_dsupport (by simp) p hQK (subset_univ _)]

/-- For an integer-rectifiable Lipschitz image of a positive-dimensional affine cycle of
codimension one, the ordinary current cone from every vertex is a compact integral primitive. -/
theorem isCompactlySupportedIntegralCurrent_cone_lipschitzPushforward_coordinateCurrent_iff
    (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    {g : D[m] → D[k + 2]} {L : ℝ≥0} (hg : LipschitzOnWith L g (fullSimplex m))
    {T : Cur[k + 1, k + 2]} (hT : T = lipschitzPushforward (coordinateCurrent (k + 1) m c) g)
    (p : D[k + 2]) :
    IsCompactlySupportedIntegralCurrent (Distribution.cone p T) ↔ IsIntegerRectifiable T := by
  obtain ⟨Q, hQR, hQK, -, hQT⟩ :=
    exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent c hc hg
  rw [← hT] at hQT
  have heq : Distribution.cone p T = Q :=
    hQT ▸ cone_comp_extDerivCLM_eq_self_of_isCompact_dsupport (by simp) p hQK (subset_univ _)
  rw [heq]
  refine ⟨fun hQ ↦ hQT ▸ hQ.isLocallyIntegral.comp_extDerivCLM.isIntegerRectifiable, ?_⟩
  intro hR
  exact (isLocallyIntegral_succ_iff.mpr ⟨hQR, hQT.symm ▸ hR⟩).isCompactlySupportedIntegralCurrent
    hQK (subset_univ _)

/-- If an integer-rectifiable current agrees on an open set with a Lipschitz-parametrized affine
cycle, it has a locally integral primitive there. Integer rectifiability is required only inside
the open set. -/
theorem exists_isLocallyIntegral_primitive_lipschitzPushforward_coordinateCurrent_comp_monoCLM_iff
    {Ω : Opens D[k + 2]} (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    {g : D[m] → D[k + 2]} {L : ℝ≥0} (hg : LipschitzOnWith L g (fullSimplex m))
    {T : 𝓓(Ω, D[k + 2] [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : T = (lipschitzPushforward (coordinateCurrent (k + 1) m c) g :
      Cur[k + 1, k + 2]) ∘L monoCLM ℝ) :
    (∃ Q : 𝓓(Ω, D[k + 2] [⋀^Fin (k + 2)]→L[ℝ] ℝ) →L[ℝ] ℝ,
      IsLocallyIntegral Q ∧ Q ∘L extDerivCLM = T) ↔ IsIntegerRectifiable T := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact hQ.comp_extDerivCLM.isIntegerRectifiable
  intro hR
  obtain ⟨Q, hQR, -, -, hQT⟩ :=
    exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent c hc hg
  have hd : (Q ∘L monoCLM ℝ) ∘L extDerivCLM = T := by
    rw [ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM, hQT, ← hT]
  exact ⟨Q ∘L monoCLM ℝ, isLocallyIntegral_succ_iff.mpr ⟨hQR.comp_monoCLM le_top, hd.symm ▸ hR⟩, hd⟩

end TauCeti.AffineChain
