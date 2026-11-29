/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.LipschitzPushforward
public import TauCeti.Analysis.Distribution.TestFunction.SimplexCurrent
import TauCeti.Topology.MetricSpace.Lipschitz.Extension

/-!
# Boundary of the Lipschitz pushforward of a simplex

A Lipschitz simplex current has boundary given by the signed pushforwards along the ordered
faces of the coordinate simplex. The map need only be Lipschitz on the closed simplex.
This face formula is the
generator identity used to compare the singular boundary with the boundary of currents.
-/

public section

noncomputable section

open Set Filter TopologicalSpace TestFunction TauCeti
open scoped Distributions Topology NNReal

namespace Distribution

variable {p : ℕ}

local notation "D[" p "]" => EuclideanSpace ℝ (Fin p)
local notation "Cur[" E ", " k ", " Ω "]" => (𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)

private theorem lipschitzPushforward_simplexFace (i : Fin (p + 2)) :
    (lipschitzPushforward (simplexCurrent p ⊤) (simplexMapAmbient i.succAbove) :
      Cur[D[p + 1], p, ⊤]) =
        simplexCurrent p ⊤ ∘L pullbackCLM (simplexMapAmbient i.succAbove)
          (simplexMapAmbient _).contDiff.contDiffOn
          (fun _ hK _ ↦ isCompact_inter_preimage_simplexMapAmbient_succAbove i hK) := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := (⊤ : Opens D[p])) (n := ⊤) (isCompact_dsupport_simplexCurrent p) (by simp)
  rw [lipschitzPushforward_eq_comp_cutoffPullbackCLM (isNormal_simplexCurrent p ⊤) hχ
    (simplexMapAmbient i.succAbove).contDiff.contDiffOn]
  exact (simplexCurrent p ⊤).comp_cutoffPullbackCLM_eq_comp_pullbackCLM hχ
    (fun _ hK _ ↦ isCompact_inter_preimage_simplexMapAmbient_succAbove i hK)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens F} {f : D[p + 1] → F} {K : ℝ≥0}

private theorem lipschitzPushforward_simplexCurrent_comp_extDerivCLM_of_lipschitzWith
    (hf : LipschitzWith K f) :
    (lipschitzPushforward (simplexCurrent (p + 1) ⊤) f : Cur[F, p + 1, Ω]) ∘L extDerivCLM =
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ (i : ℕ) •
        lipschitzPushforward (simplexCurrent p ⊤) (f ∘ simplexMapAmbient i.succAbove) := by
  let T (i : Fin (p + 2)) : Cur[D[p + 1], p, ⊤] :=
    lipschitzPushforward (simplexCurrent p ⊤) (simplexMapAmbient i.succAbove)
  have hface (i : Fin (p + 2)) : ∃ L, LipschitzWith L (simplexMapAmbient i.succAbove) :=
    (simplexMapAmbient i.succAbove).toAffineMap.lipschitzWith_of_finiteDimensional
  have hT (i : Fin (p + 2)) : IsNormal (T i) :=
    isNormal_lipschitzPushforward (isNormal_simplexCurrent p ⊤)
      (isCompact_dsupport_simplexCurrent p) (by simp)
      (hface i).choose_spec.lipschitzOnWith univ_mem
  have hTc (i : Fin (p + 2)) : IsCompact (dsupport (T i)) :=
    ((isCompact_dsupport_simplexCurrent p).image
      (simplexMapAmbient i.succAbove).continuous).of_isClosed_subset isClosed_dsupport
      (dsupport_lipschitzPushforward_subset (isNormal_simplexCurrent p ⊤)
        (isCompact_dsupport_simplexCurrent p) (by simp)
        (hface i).choose_spec.lipschitzOnWith univ_mem)
  have hb : (simplexCurrent (p + 1) ⊤ : Cur[D[p + 1], p + 1, ⊤]) ∘L extDerivCLM =
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ (i : ℕ) • T i := by
    rw [simplexCurrent_comp_extDerivCLM]
    simp_rw [T, lipschitzPushforward_simplexFace]
  rw [lipschitzPushforward_comp_extDerivCLM (isNormal_simplexCurrent (p + 1) ⊤)
    (isCompact_dsupport_simplexCurrent (p + 1)) (by simp) hf.lipschitzOnWith univ_mem, hb,
    lipschitzPushforward_sum hf.lipschitzOnWith _ _
      (fun i _ ↦ (hT i).smul _) (fun i _ ↦ (hTc i).of_isClosed_subset
        isClosed_dsupport (by rw [FunLike.coe_smul]; exact dsupport_smul_subset _ _))
      (fun _ _ ↦ by simp) (fun _ _ ↦ univ_mem)]
  apply Finset.sum_congr rfl
  intro i _
  rw [lipschitzPushforward_smul]
  congr 1
  exact lipschitzPushforward_lipschitzPushforward (isNormal_simplexCurrent p ⊤)
    (isCompact_dsupport_simplexCurrent p) (by simp)
    (hface i).choose_spec.lipschitzOnWith univ_mem (by simp)
    hf.lipschitzOnWith univ_mem

/-- The boundary of a pushed-forward simplex current is the alternating sum of the currents
of its faces. The map need only be Lipschitz on the closed simplex. -/
theorem lipschitzPushforward_simplexCurrent_comp_extDerivCLM
    (hf : LipschitzOnWith K f (fullSimplex (p + 1))) :
    (lipschitzPushforward (simplexCurrent (p + 1) ⊤) f : Cur[F, p + 1, Ω]) ∘L extDerivCLM =
      ∑ i : Fin (p + 2), (-1 : ℝ) ^ (i : ℕ) •
        lipschitzPushforward (simplexCurrent p ⊤) (f ∘ simplexMapAmbient i.succAbove) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  rw [lipschitzPushforward_congr (hfg.mono (dsupport_simplexCurrent_subset _)),
    lipschitzPushforward_simplexCurrent_comp_extDerivCLM_of_lipschitzWith hg]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((_ : ℝ) • ·) ?_
  apply lipschitzPushforward_congr
  intro t ht
  exact (hfg ((mapsTo_simplexMapAmbient i.succAbove) (dsupport_simplexCurrent_subset _ ht))).symm

end Distribution
