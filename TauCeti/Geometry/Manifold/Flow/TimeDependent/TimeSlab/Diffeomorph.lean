/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.TimeSlab
public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation

/-!
# Diffeomorphisms from time-dependent flows on open time intervals

When the two-time flow domain is full, its partial time maps give global diffeomorphisms.
Their target-time derivative also determines the variation field after a local extension of time.
-/

public section

noncomputable section

open Bundle Function Manifold Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  {J : Opens ℝ} {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
  {X : J → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ).prod I) I.tangent n
    (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  (hdom : timeDependentFlowDomainOn X = univ)

omit [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M] in
include hdom in
private theorem timeDependentFlowDomainOn_mem (t s : J) (x : M) :
    (t, s, x) ∈ timeDependentFlowDomainOn X :=
  hdom.symm ▸ mem_univ _

/-- If the flow domain is full, the time map from `s` to `t` is a `C^n` diffeomorphism. -/
def timeDependentFlowOnDiffeomorph (t s : J) : M ≃ₘ^n⟮I, I⟯ M :=
  let e := timeDependentFlowOnPartialDiffeomorph hn hX t s
  have hs : e.source = univ := eq_univ_of_forall fun x ↦
    (mem_timeDependentFlowOnPartialDiffeomorph_source_iff hn hX).2
      (timeDependentFlowDomainOn_mem hdom t s x)
  have ht : e.target = univ := eq_univ_of_forall fun x ↦
    (mem_timeDependentFlowOnPartialDiffeomorph_target_iff hn hX).2
      (timeDependentFlowDomainOn_mem hdom s t x)
  { toEquiv := (e.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
      (by simpa only [PartialDiffeomorph.toOpenPartialHomeomorph_source] using hs)
      (by simpa only [PartialDiffeomorph.toOpenPartialHomeomorph_target] using ht)).toEquiv
    contMDiff_toFun := contMDiffOn_univ.mp (hs ▸ e.contMDiffOn_toFun)
    contMDiff_invFun := contMDiffOn_univ.mp (ht ▸ e.contMDiffOn_invFun) }

/-- The diffeomorphism evaluates to the flow from `s` to `t`. -/
theorem timeDependentFlowOnDiffeomorph_apply (t s : J) (x : M) :
    timeDependentFlowOnDiffeomorph hn hX hdom t s x = timeDependentFlowOn X t s x :=
  timeDependentFlowOnPartialDiffeomorph_apply hn hX t s x

/-- A time map with the same initial and target time is the identity. -/
@[simp]
theorem timeDependentFlowOnDiffeomorph_self (t : J) :
    timeDependentFlowOnDiffeomorph hn hX hdom t t = Diffeomorph.refl I M n := by
  ext x
  simpa only [timeDependentFlowOnDiffeomorph_apply, Diffeomorph.coe_refl, id_eq] using
    timeDependentFlowOn_self X t x

/-- The inverse diffeomorphism evolves from the target time back to the initial time. -/
@[simp]
theorem timeDependentFlowOnDiffeomorph_symm (t s : J) :
    (timeDependentFlowOnDiffeomorph hn hX hdom t s).symm =
      timeDependentFlowOnDiffeomorph hn hX hdom s t := by
  ext x
  rw [timeDependentFlowOnDiffeomorph_apply]
  exact timeDependentFlowOnPartialDiffeomorph_symm_apply hn hX t s x

/-- Composing time maps through an intermediate time gives the direct time map. -/
@[simp]
theorem timeDependentFlowOnDiffeomorph_trans (t s r : J) :
    (timeDependentFlowOnDiffeomorph hn hX hdom s r).trans
      (timeDependentFlowOnDiffeomorph hn hX hdom t s) =
        timeDependentFlowOnDiffeomorph hn hX hdom t r := by
  ext x
  simp only [Diffeomorph.coe_trans, Function.comp_apply, timeDependentFlowOnDiffeomorph_apply]
  exact (timeDependentFlowOn_trans_of_mem (hX.of_le (m := 1) (by exact_mod_cast hn))
    (timeDependentFlowDomainOn_mem hdom s r x) (timeDependentFlowDomainOn_mem hdom t s _)).2

/-- At each point, successive time maps agree with the direct time map. -/
@[simp, simp↓]
theorem timeDependentFlowOnDiffeomorph_trans_apply (t s r : J) (x : M) :
    timeDependentFlowOnDiffeomorph hn hX hdom t s
        (timeDependentFlowOnDiffeomorph hn hX hdom s r x) =
      timeDependentFlowOnDiffeomorph hn hX hdom t r x := by
  simpa only [Diffeomorph.coe_trans, Function.comp_apply] using
    congrArg (fun e : M ≃ₘ^n⟮I, I⟯ M ↦ e x) (timeDependentFlowOnDiffeomorph_trans hn hX hdom t s r)

/-- The time map is jointly `C^n` in both times and the spatial argument. -/
theorem contMDiff_timeDependentFlowOnDiffeomorph :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) I n
      (fun p : J × J × M ↦ timeDependentFlowOnDiffeomorph hn hX hdom p.1 p.2.1 p.2.2) := by
  simpa only [timeDependentFlowOnDiffeomorph_apply, hdom, contMDiffOn_univ] using
    contMDiffOn_timeDependentFlowOn hn hX

/-- The target-time derivative is the vector field evaluated at the endpoint. -/
theorem hasMFDerivAt_timeDependentFlowOnDiffeomorph (t s : J) (x : M) :
    HasMFDerivAt 𝓘(ℝ) I (fun u : J ↦ timeDependentFlowOnDiffeomorph hn hX hdom u s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (timeDependentFlowOnDiffeomorph hn hX hdom t s x))) := by
  have h := (hasMFDerivAt_timeDependentFlowOn (hX.of_le (m := 1) (by exact_mod_cast hn))
    (timeDependentFlowDomainOn_mem hdom t s x)).congr_of_eventuallyEq_abuse
      (Filter.Eventually.of_forall fun u ↦ timeDependentFlowOnDiffeomorph_apply hn hX hdom u s x)
  exact h.congr_mfderiv (congrArg (fun y : M ↦
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X t y) : ℝ →L[ℝ] E))
      (timeDependentFlowOnDiffeomorph_apply hn hX hdom t s x).symm)

/-- A reparameterization of the target time with real derivative `1` preserves the spatial
variation field at that time. -/
theorem familyVariationField_timeDependentFlowOnDiffeomorph_comp (s : J) {c : ℝ → J} (q : ℝ)
    (hid : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val ∘ c) q (ContinuousLinearMap.id ℝ ℝ))
    (x : M) :
    familyVariationField I (fun r ↦ ⇑(timeDependentFlowOnDiffeomorph hn hX hdom (c r) s)) q x =
      X (c q) (timeDependentFlowOnDiffeomorph hn hX hdom (c q) s x) := by
  have hc := mdifferentiableAt_subtype_val_comp_iff.mp hid.mdifferentiableAt
  have h := hasMFDerivAt_timeDependentFlowOnDiffeomorph hn hX hdom (c q) s x
  have hvel : curveVelocity 𝓘(ℝ) c q = (1 : ℝ) := by
    rw [curveVelocity_apply, ← mfderiv_subtype_val_comp_apply (f := c) (x := q) (1 : ℝ),
      hid.mfderiv]
    -- The model tangent space of the open time subtype is the real line.
    change ContinuousLinearMap.id ℝ ℝ (1 : ℝ) = 1
    rfl
  rw [familyVariationField_apply]
  -- Expose the composition to apply the curve velocity chain rule.
  change curveVelocity I ((fun u : J ↦ timeDependentFlowOnDiffeomorph hn hX hdom u s x) ∘ c) q = _
  rw [curveVelocity_map h.mdifferentiableAt hc, hvel, h.mfderiv]
  exact one_smul ℝ _

end TauCeti
