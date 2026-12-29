/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Constancy.Current
public import TauCeti.Analysis.Distribution.Flat.Lipschitz.Pushforward

/-!
# Coverage from a nonzero top-degree pushforward

If the projected boundary of a compactly supported normal current avoids a connected
open set `U` in a target of dimension `k + 1`, and the pushforward to `U` is nonzero,
then every point of `U` is the image of a point in the support of the current.
This gives projection coverage for currents with nonzero degree, a step toward
graphical regularity and excess decay.
-/

public noncomputable section

open Filter MeasureTheory Module Set TestFunction TopologicalSpace
open scoped Distributions NNReal Topology

namespace Distribution

/-- If the pushforward to a preconnected top-degree domain is nonzero and the projected boundary
avoids the domain, every base point is the image of a point in the current's support. Nonvanishing
of the pushforward implies that the current is normal and has compact support contained in `Ω`. -/
theorem subset_image_dsupport_of_lipschitzPushforward_ne_zero
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} {Ω : Opens E} {U : Opens V}
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    {f : E → V} {L : ℝ≥0} {s : Set E} (hf : LipschitzOnWith L f s)
    (hs : s ∈ 𝓝ˢ (dsupport T)) (hV : finrank ℝ V = k + 1)
    (hU : IsPreconnected (U : Set V))
    (hboundary : Disjoint (U : Set V) (f '' dsupport (T ∘L extDerivCLM)))
    (hpush : (lipschitzPushforward T f : 𝓓(U, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ) ≠ 0) :
    (U : Set V) ⊆ f '' dsupport T := by
  have hT : IsNormal T := by
    by_contra h
    exact hpush (lipschitzPushforward_of_not_isNormal h)
  obtain ⟨hTc, hTΩ⟩ : IsCompact (dsupport T) ∧ dsupport T ⊆ Ω := by
    by_contra h
    exact hpush (lipschitzPushforward_of_not_isCompact_and_subset h)
  set P : 𝓓(U, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ := lipschitzPushforward T f with hP
  have hbsub := dsupport_comp_extDerivCLM_subset T
  have hbc : IsCompact (dsupport (T ∘L extDerivCLM)) :=
    hTc.of_isClosed_subset isClosed_dsupport hbsub
  have hbs : dsupport (lipschitzPushforward (T ∘L extDerivCLM) f :
      𝓓(U, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) ⊆ f '' dsupport (T ∘L extDerivCLM) :=
    dsupport_lipschitzPushforward_subset hT.comp_extDerivCLM hbc (hbsub.trans hTΩ)
      hf (nhdsSet_mono hbsub hs)
  have hPboundary : P ∘L extDerivCLM = 0 := by
    rw [hP, lipschitzPushforward_comp_extDerivCLM hT hTc hTΩ hf hs]
    ext ω
    exact map_eq_zero_of_disjoint_dsupport _
      ((hboundary.mono_right hbs).mono_left ω.tsupport_subset)
  exact (subset_dsupport_of_comp_extDerivCLM_eq_zero hV hU hPboundary hpush).trans
    (dsupport_lipschitzPushforward_subset hT hTc hTΩ hf hs)

end Distribution
