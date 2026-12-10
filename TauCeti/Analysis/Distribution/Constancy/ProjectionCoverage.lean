/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Constancy.Current
public import TauCeti.Analysis.Distribution.Flat.LipschitzPushforward
import TauCeti.Analysis.Distribution.TestFunction.TopDegree

/-!
# Coverage from a nonzero top-degree pushforward

A compactly supported normal current covers the base of its projection where the
projected boundary is absent and the top-degree pushforward is nonzero. The proof
uses boundary commutation, constancy on the connected base, and the support of
an oriented integration current.
-/

public noncomputable section

open Filter MeasureTheory Module Set TestFunction TopologicalSpace
open scoped Distributions NNReal Topology

namespace Orientation

/-- The oriented top-degree integration current is supported at every point of its open domain. -/
theorem subset_dsupport_integrationCurrent {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} (hV : finrank ℝ V = k + 1) (o : Orientation ℝ V (Fin (k + 1))) (Ω : Opens V) :
    (Ω : Set V) ⊆ Distribution.dsupport
      (o.integrationCurrent Ω : 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  let b₀ := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let b := b₀.adjustToOrientation o
  have hb : b.toBasis.orientation = o := b₀.orientation_adjustToOrientation o
  intro x hx
  refine (Distribution.mem_dsupport_iff_forall_exists_ne x).2 fun U hxU hU ↦ ?_
  obtain ⟨u, hus, huc, hud, hu01, hux⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    ((hU.inter Ω.isOpen).mem_nhds ⟨hxU, hx⟩)
  let φ : 𝓓(Ω, ℝ) := ⟨u, hud, huc, hus.trans inter_subset_right⟩
  let ω := b.toBasis.testTopFormEquiv.symm φ
  refine ⟨ω, ?_, ?_⟩
  · rw [show tsupport ω = tsupport φ from b.toBasis.tsupport_testTopFormEquiv_symm φ]
    exact hus.trans inter_subset_left
  · have hpos : 0 < ∫ y, u y := hud.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero huc
      (x := x) (fun y ↦ (hu01 (mem_range_self y)).1) (by simp [hux])
    rw [o.integrationCurrent_apply_eq_integral_volume (Ω := Ω) b hb]
    have he (y : V) : ω y b = u y := by
      rw [← b.coe_toBasis]
      exact Basis.testTopFormEquiv_symm_apply_self b.toBasis φ y
    rw [integral_congr_ae (ae_of_all _ he)]
    exact hpos.ne'

end Orientation

namespace Distribution

/-- If the pushforward of a compactly supported normal current to a connected top-degree domain
is nonzero and the projected boundary avoids the domain, every base point is the image of a
point in the support of the current. -/
theorem subset_image_dsupport_of_lipschitzPushforward_ne_zero
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {k : ℕ} {Ω : Opens E} {U : Opens V}
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsNormal T) (hTc : IsCompact (dsupport T)) (hTΩ : dsupport T ⊆ Ω)
    {f : E → V} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hV : finrank ℝ V = k + 1) (o : Orientation ℝ V (Fin (k + 1)))
    (hU : IsConnected (U : Set V))
    (hboundary : Disjoint (U : Set V) (f '' dsupport (T ∘L extDerivCLM)))
    (hpush : (lipschitzPushforward T f : 𝓓(U, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ) ≠ 0) :
    (U : Set V) ⊆ f '' dsupport T := by
  let P : 𝓓(U, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ := lipschitzPushforward T f
  have hbsub := dsupport_comp_extDerivCLM_subset T
  have hbc : IsCompact (dsupport (T ∘L extDerivCLM)) :=
    hTc.of_isClosed_subset isClosed_dsupport hbsub
  have hbs : dsupport (lipschitzPushforward (T ∘L extDerivCLM) f :
      𝓓(U, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) ⊆ f '' dsupport (T ∘L extDerivCLM) :=
    dsupport_lipschitzPushforward_subset hT.comp_extDerivCLM hbc (hbsub.trans hTΩ)
      (hf.lipschitzOnWith (s := univ)) univ_mem
  have hPboundary : P ∘L extDerivCLM = 0 := by
    change (lipschitzPushforward T f : 𝓓(U, V [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ) ∘L
      extDerivCLM = 0
    rw [lipschitzPushforward_comp_extDerivCLM hT hTc hTΩ
      (hf.lipschitzOnWith (s := univ)) univ_mem]
    ext ω
    exact map_eq_zero_of_disjoint_dsupport _
      ((hboundary.mono_right hbs).mono_left ω.tsupport_subset)
  obtain ⟨c, hc, -⟩ :=
    o.existsUnique_eq_smul_integrationCurrent_of_comp_extDerivCLM_eq_zero hV hU hPboundary
  have hc₀ : c ≠ 0 := fun hc₀ ↦ hpush (by simpa only [hc₀, zero_smul] using hc)
  refine (o.subset_dsupport_integrationCurrent hV U).trans ?_
  have hps : dsupport P ⊆ f '' dsupport T :=
    dsupport_lipschitzPushforward_subset hT hTc hTΩ (hf.lipschitzOnWith (s := univ)) univ_mem
  rw [hc, FunLike.coe_smul, dsupport_smul_of_ne_zero hc₀] at hps
  exact hps

end Distribution
