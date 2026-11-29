/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Bounds

/-!
# All-order Sobolev regularity under boundary flattening

On a relatively compact patch, a smooth inverse flattening gives changes of variables of
every Sobolev order. The patch can be fixed while the derivative bounds vary with the order.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace TauCeti.Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Pulling a representative back along a smooth change of variables on a relatively compact
patch preserves all its Sobolev orders on the same patch. -/
theorem exists_value_ae_eq_comp_allOrders_of_contDiffOn {U V : Opens E} {S : Set E}
    {Ψ : E → E} (hS : IsOpen S) (hΨ : ContDiffOn ℝ ∞ Ψ S) (hinj : InjOn Ψ U)
    (hdet : ∀ x ∈ closure (U : Set E), (fderiv ℝ Ψ x).det ≠ 0)
    (hUc : IsCompact (closure (U : Set E))) (hUS : closure (U : Set E) ⊆ S)
    (hUV : MapsTo Ψ U V) {f : E → ℝ}
    (hf : ∀ k : ℕ, ∃ w : Wkp mu V p k, value k w =ᵐ[mu.restrict V] f) :
    ∀ k : ℕ, ∃ w : Wkp mu U p k, value k w =ᵐ[mu.restrict U] f ∘ Ψ := by
  intro k
  obtain ⟨L, c, h⟩ := IsChangeOfVariables.exists_of_isCompact_closure
    (k := k) hS hΨ (by simp) (by simp) hinj hdet hUc hUS hUV
  obtain ⟨w, hw⟩ := hf k
  exact ⟨compL h w, (value_compL_ae h w).trans (h.ae_comp hw)⟩

/-- If a pulled-back first-order Sobolev function has every Sobolev order on one flat patch,
then the original function has every order on the corresponding curved patch. The inverse
only needs to be smooth on an open neighbourhood of the compact closure of the curved patch. -/
theorem exists_value_eq_value_restrictL_allOrders_of_w1pCompL
    {Ω D V Ω' V'' : Opens E} {S : Set E} {Φ Ψ : E → E} {L c : ℝ}
    (hp : p ≠ ⊤) (hD : D ≤ Ω) (hVD : Ω ⊓ V ≤ D)
    (hΦ : IsChangeOfVariables 1 Ω' D Φ L c)
    (hS : IsOpen S) (hΨ : ContDiffOn ℝ ∞ Ψ S) (hinj : InjOn Ψ (Ω ⊓ V : Opens E))
    (hdet : ∀ x ∈ closure ((Ω ⊓ V : Opens E) : Set E), (fderiv ℝ Ψ x).det ≠ 0)
    (hVc : IsCompact (closure ((Ω ⊓ V : Opens E) : Set E)))
    (hVS : closure ((Ω ⊓ V : Opens E) : Set E) ⊆ S)
    (hmap : MapsTo Ψ (Ω ⊓ V : Opens E) (Ω' ⊓ V'' : Opens E))
    (hΦΨ : RightInvOn Ψ Φ (Ω ⊓ V : Opens E)) {u : W1p mu Ω p}
    (hflat : ∀ k : ℕ, ∃ w : Wkp mu (Ω' ⊓ V'') p k, value k w =
      W1p.value (W1p.restrictL inf_le_left (hΦ.w1pCompL hp (W1p.restrictL hD u)))) :
    ∀ k : ℕ, ∃ w : Wkp mu (Ω ⊓ V) p k, value k w = W1p.value (W1p.restrictL inf_le_left u) := by
  intro k
  obtain ⟨L', c', hΨk⟩ := IsChangeOfVariables.exists_of_isCompact_closure
    (k := k) hS hΨ (by simp) (by simp) hinj hdet hVc hVS hmap
  obtain ⟨w, hw⟩ := hflat k
  exact exists_value_eq_value_restrictL_of_w1pCompL hp hD hVD hΦ hΨk hΦΨ hw

end TauCeti.Wkp
