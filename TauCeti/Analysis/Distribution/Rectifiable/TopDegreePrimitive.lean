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
import TauCeti.Analysis.Distribution.TestFunction.TopDegree

/-!
# Compactly supported top-degree primitives

The boundary determines a compactly supported top-dimensional current on any open set.
A positive-dimensional affine cycle in a simplex has an integral simplicial cone. After a
Lipschitz parametrization into a Euclidean space of one higher dimension, its cone has integer
multiplicity by the signed fibre-count formula for top-dimensional simplices. An
integer-rectifiable cycle thus has a compactly supported integral primitive.

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.15, 4.1.30.
-/

public noncomputable section

open Convexity Distribution Filter MeasureTheory Module Set TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens E} {k : ℕ}

local notation "𝒞[" p "]" => 𝓓(Ω, E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- Coning the boundary recovers a compactly supported top-dimensional current in any open set.
The vertex can be chosen arbitrarily. -/
theorem cone_boundary_eq_of_isCompact_dsupport
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (hdim : finrank ℝ E = k + 1) (p : E)
    {Q : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G} (hQ : IsCompact (dsupport Q))
    (hQΩ : dsupport Q ⊆ Ω) : cone p (Q ∘L extDerivCLM) = Q := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
  have hc : cone p Q = 0 := by
    ext ω : 1
    have hω := ω.eq_zero_of_finrank_lt (by simp [hdim])
    simp [hω]
  simpa [hc] using cone_comp_extDerivCLM_add_cone_comp_extDerivCLM (p := p) Q hQ hQΩ

/-- On any open set, the boundary determines a compactly supported top-dimensional current. -/
theorem eq_of_comp_extDerivCLM_eq_of_isCompact_dsupport
    (hdim : finrank ℝ E = k + 1) {Q S : 𝒞[k + 1]} (hQ : IsCompact (dsupport Q))
    (hQΩ : dsupport Q ⊆ Ω) (hS : IsCompact (dsupport S)) (hSΩ : dsupport S ⊆ Ω)
    (h : Q ∘L extDerivCLM = S ∘L extDerivCLM) : Q = S := by
  rw [← cone_boundary_eq_of_isCompact_dsupport hdim (0 : E) hQ hQΩ, h,
    cone_boundary_eq_of_isCompact_dsupport hdim 0 hS hSΩ]

/-- Every vertex gives the same cone on a compactly supported closed Euclidean codimension-one
current of positive dimension. -/
theorem cone_eq_cone_of_comp_extDerivCLM_eq_zero (hdim : finrank ℝ E = k + 2)
    (p q : E) {T : 𝓓((⊤ : Opens E), E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hd : T ∘L extDerivCLM = 0) : cone p T = cone q T := by
  by_cases hT : IsCompact (dsupport T)
  · exact eq_of_comp_extDerivCLM_eq_of_isCompact_dsupport hdim
      (isCompact_dsupport_cone p T) (subset_univ _) (isCompact_dsupport_cone q T) (subset_univ _)
      (by rw [cone_comp_extDerivCLM_of_comp_extDerivCLM_eq_zero T hT (subset_univ _) hd,
        cone_comp_extDerivCLM_of_comp_extDerivCLM_eq_zero T hT (subset_univ _) hd])
  · simp [cone_of_not_isCompact hT]

/-- The support of a compactly supported top-dimensional current lies in the convex hull of its
boundary support. -/
theorem dsupport_subset_convexHull_dsupport_comp_extDerivCLM (hdim : finrank ℝ E = k + 1)
    {Q : 𝓓((⊤ : Opens E), E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} (hQ : IsCompact (dsupport Q)) :
    dsupport Q ⊆ convexHull ℝ (dsupport (Q ∘L extDerivCLM)) := by
  rcases (dsupport (Q ∘L extDerivCLM)).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · have hd := eq_zero_of_dsupport_subset_empty h.le
    have hzero := (cone_boundary_eq_of_isCompact_dsupport hdim (0 : E) hQ (subset_univ _)).symm
    rw [hd, cone_zero] at hzero
    simp [hzero]
  · have hs : dsupport (cone p (Q ∘L extDerivCLM)) ⊆ convexHull ℝ (dsupport (Q ∘L extDerivCLM)) :=
      dsupport_cone_subset_of_segment_subset fun _ hx ↦
        (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hx)
    rwa [cone_boundary_eq_of_isCompact_dsupport hdim p hQ (subset_univ _)] at hs

/-- The mass of a compactly supported top-dimensional current is bounded by the mass of its
boundary times the radius of a ball containing that boundary, divided by the dimension. -/
theorem mass_le_of_dsupport_comp_extDerivCLM_subset_ball (hdim : finrank ℝ E = k + 1)
    {Q : 𝓓((⊤ : Opens E), E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ} (hQ : IsCompact (dsupport Q))
    {p : E} {r : ℝ} (hr : dsupport (Q ∘L extDerivCLM) ⊆ Metric.ball p r) :
    mass Q ≤ ENNReal.ofReal (r / (k + 1)) * mass (Q ∘L extDerivCLM) := by
  have h := mass_cone_le_of_subset_ball p hr
  rw [cone_boundary_eq_of_isCompact_dsupport hdim p hQ (subset_univ _)] at h
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h


end Distribution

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
  let Q : Cur[k + 2, k + 2] := lipschitzPushforward P f
  have hsub : dsupport Q ⊆ f '' dsupport P := dsupport_lipschitzPushforward_subset
    (isNormal_coordinateCurrent c') (isCompact_dsupport_coordinateCurrent c') (subset_univ _)
    hf.lipschitzOnWith univ_mem
  refine ⟨Q, isIntegerRectifiable_lipschitzPushforward_coordinateCurrent_top c' hf.lipschitzOnWith,
    ((isCompact_dsupport_coordinateCurrent c').image hf.continuous).of_isClosed_subset
      isClosed_dsupport hsub, hsub.trans ?_, ?_⟩
  · rw [image_congr heq]
    exact image_mono (dsupport_coordinateCurrent_subset c')
  · change lipschitzPushforward P f ∘L extDerivCLM = _
    rw [lipschitzPushforward_comp_extDerivCLM (isNormal_coordinateCurrent c')
      (isCompact_dsupport_coordinateCurrent c') (subset_univ _) hf.lipschitzOnWith univ_mem]
    have hP : P ∘L extDerivCLM = coordinateCurrent (k + 1) m c := by
      simp only [P, c', coordinateCurrent_comp_extDerivCLM, boundary_cone, hc, map_zero, sub_zero]
    rw [hP]
    exact (lipschitzPushforward_congr (heq.mono (dsupport_coordinateCurrent_subset c))).symm

/-- For an integer-rectifiable Lipschitz image of a positive-dimensional affine cycle of
codimension one, the ordinary current cone from every vertex is a compact integral primitive. -/
theorem isCompactlySupportedIntegralCurrent_cone_lipschitzPushforward_coordinateCurrent_iff
    (c : C[k + 1, m]) (hc : boundary B[m] k c = 0)
    {g : D[m] → D[k + 2]} {L : ℝ≥0} (hg : LipschitzOnWith L g (fullSimplex m))
    {T : Cur[k + 1, k + 2]} (hT : T = lipschitzPushforward (coordinateCurrent (k + 1) m c) g)
    (p : D[k + 2]) :
    (IsCompactlySupportedIntegralCurrent (Distribution.cone p T) ↔ IsIntegerRectifiable T) ∧
      dsupport (Distribution.cone p T) ⊆ g '' fullSimplex m ∧
      Distribution.cone p T ∘L extDerivCLM = T := by
  obtain ⟨Q, hQR, hQK, hQS, hQT⟩ :=
    exists_isIntegerRectifiable_primitive_lipschitzPushforward_coordinateCurrent c hc hg
  rw [← hT] at hQT
  have heq : Distribution.cone p T = Q :=
    hQT ▸ cone_boundary_eq_of_isCompact_dsupport (by simp) p hQK (subset_univ _)
  rw [heq]
  refine ⟨⟨fun hQ ↦ hQT ▸ hQ.isLocallyIntegral.comp_extDerivCLM.isIntegerRectifiable, ?_⟩, hQS, hQT⟩
  intro hR
  exact (isLocallyIntegral_succ_iff.mpr ⟨hQR, hQT.symm ▸ hR⟩).isCompactlySupportedIntegralCurrent
    hQK (subset_univ _)

/-- If an integer-rectifiable current agrees on an open set with a Lipschitz-parametrized affine
cycle, it has a locally integral primitive there. Integer rectifiability is required only inside
the open set. -/
theorem exists_isLocallyIntegral_primitive_restrict_lipschitzPushforward_coordinateCurrent_iff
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
