/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.SolutionGerm
public import TauCeti.Analysis.Complex.Conformal.GlobalBranch

/-!
# Continuation of solutions of complex linear differential equations

A local solution of a monic analytic linear equation continues along every continuous path in
an arbitrary open coefficient domain. The continuation remains a local solution at every point
of the path.

`LinearEquation.IsSolutionNear.exists_isAnalyticContinuationAlong` constructs the continuation.
`LinearEquation.IsSolutionNear.continuesInside` supplies the hypothesis of the monodromy theorem.
`IsAnalyticContinuationAlong.isSolutionNear` preserves the equation for a caller's continuation.

The disc initial-value theorem `LinearEquation.initialJetEquivOfEqEBall` and germ uniqueness
`LinearEquation.initialJetGermEquiv_symm_apply` supply
`LinearEquation.IsSolutionNear.exists_isSolutionNear_eball`, which extends a solution germ over a
disc inside the domain. `exists_isAnalyticContinuationAlong_of_forall_exists_nhds` glues these
extensions along the path.

On a simply connected domain, every local solution is the germ of a global solution
(`LinearEquation.IsSolutionNear.exists_isSolution`), by the monodromy theorem in the form
`TauCeti.exists_analyticOnNhd_of_forall_exists_nhds`, whose global branch keeps the property of
solving the equation. Hence every unscaled initial jet has a unique solution on the whole
domain (`LinearEquation.exists_isSolution_of_isSimplyConnected`), the initial jet at any point is a
linear isomorphism `LinearEquation.initialJetEquivOfIsSimplyConnected` from the solution space onto
`Fin n → ℂ`, and the solution space has dimension `n`
(`LinearEquation.finrank_solutionSpace_of_isSimplyConnected`).

## References

* Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, §4.3, Theorem 4.7 and
  its proof.
-/

public section

open Filter Set Topology TopologicalSpace
open scoped unitInterval

namespace TauCeti.LinearEquation

variable {U : Opens ℂ} {n : ℕ} {E : LinearEquation U n}

/-- Near every point of the coefficient domain, all solution germs extend to a common disc. -/
private theorem exists_nhds_forall_exists_isSolutionNear {z : ℂ} (hz : z ∈ U) :
    ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ f, E.IsSolutionNear w f →
      ∃ g, g =ᶠ[𝓝 w] f ∧ ∀ w' ∈ V, E.IsSolutionNear w' g := by
  obtain ⟨r, hr, hball⟩ := EMetric.mem_nhds_iff.mp (U.isOpen.mem_nhds hz)
  refine ⟨_, Metric.eball_mem_nhds z hr, fun w hw f hf ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := hf.exists_isSolutionNear_eball (SetLike.coe_subset_coe.mp hball) hw
  exact ⟨g, hgf, hg⟩

/-- A local solution of an analytic linear equation continues along every continuous path in its
coefficient domain, remaining a local solution throughout the path. -/
theorem IsSolutionNear.exists_isAnalyticContinuationAlong {γ : I → ℂ} {f : ℂ → ℂ}
    (hf : E.IsSolutionNear (γ 0) f) (hγ : Continuous γ) (hγU : ∀ t, γ t ∈ U) :
    ∃ F : I → ℂ → ℂ, IsAnalyticContinuationAlong F γ univ ∧
      F 0 =ᶠ[𝓝 (γ 0)] f ∧ ∀ t, E.IsSolutionNear (γ t) (F t) := by
  exact exists_isAnalyticContinuationAlong_of_forall_exists_nhds (P := E.IsSolutionNear) (U := U)
    (fun _ _ h ↦ h.analyticAt) (fun _ ↦ exists_nhds_forall_exists_isSolutionNear) hγ hγU hf

/-- A germ solving an analytic linear equation continues inside its coefficient domain. -/
theorem IsSolutionNear.continuesInside {a : ℂ} {f : ℂ → ℂ} (hf : E.IsSolutionNear a f) :
    ContinuesInside f U a := by
  apply ContinuesInside.of_forall
  intro γ hγ hγU hγ0
  obtain ⟨F, hF, hF0, -⟩ := (hγ0 ▸ hf).exists_isAnalyticContinuationAlong hγ hγU
  exact continuesAlong_iff_exists.mpr ⟨F, hF, hF0⟩

end TauCeti.LinearEquation

namespace TauCeti.IsAnalyticContinuationAlong

/-- A continuation inside the coefficient domain of an analytic linear equation over a
preconnected parameter set remains a local solution wherever its germ at one parameter solves the
equation. -/
theorem isSolutionNear {X : Type*} [TopologicalSpace X] {U : Opens ℂ} {n : ℕ}
    {E : LinearEquation U n} {F : X → ℂ → ℂ} {γ : X → ℂ} {s : Set X}
    (hF : IsAnalyticContinuationAlong F γ s) (hs : IsPreconnected s)
    (hγU : MapsTo γ s U) {a b : X} (ha : a ∈ s) (hb : b ∈ s)
    (hsol : E.IsSolutionNear (γ a) (F a)) : E.IsSolutionNear (γ b) (F b) := by
  rw [LinearEquation.isSolutionNear_iff] at hsol ⊢
  let R : X → ℂ → ℂ := fun t z ↦ iteratedDeriv n (F t) z +
    ∑ j, HolomorphicFunctions.extend (E.coeff j) z * iteratedDeriv j (F t) z
  have hderiv (t : X) (ht : t ∈ s) (k : ℕ) :
      AnalyticAt ℂ (iteratedDeriv k (F t)) (γ t) := by
    simpa only [iteratedDeriv_eq_iterate] using (hF.analyticAt t ht).iterated_deriv k
  have hR : IsAnalyticContinuationAlong R γ s := by
    refine ⟨hF.continuousOn, ?_, ?_⟩
    · intro t ht
      exact (hderiv t ht n).add (Finset.analyticAt_fun_sum _ fun j _ ↦
        (HolomorphicFunctions.analyticOnNhd_extend (s := U) Subset.rfl (E.coeff j)
          (γ t) (hγU ht)).mul (hderiv t ht j))
    · intro t ht
      filter_upwards [hF.locallyEq t ht] with u hu
      filter_upwards [hu.eventuallyEq_nhds] with z hz
      simp only [R, hz.iteratedDeriv_eq]
  have hzero : R b =ᶠ[𝓝 (γ b)] 0 :=
    hR.eventuallyEq (IsAnalyticContinuationAlong.const hF.continuousOn
      (fun _ _ ↦ analyticAt_const)) hs ha hb (hsol.mono fun _ hz ↦ hz.2.2)
  filter_upwards [U.isOpen.mem_nhds (hγU hb), (hF.analyticAt b hb).eventually_analyticAt,
    hzero] with z hzU hzF hz
  exact ⟨hzU, hzF, hz⟩

end TauCeti.IsAnalyticContinuationAlong

namespace TauCeti.LinearEquation

variable {U : Opens ℂ} {n : ℕ} {E : LinearEquation U n} {a : ℂ} {y : ℂ → ℂ}

/-! ### Global solutions on simply connected domains -/

/-- **Global solutions on a simply connected domain.** On a simply connected domain, every solution
of `E` near a point of the domain agrees near that point with a solution on the whole domain. -/
theorem IsSolutionNear.exists_isSolution (hU : IsSimplyConnected (U : Set ℂ))
    (hy : E.IsSolutionNear a y) : ∃ F : ℂ → ℂ, E.IsSolution F ∧ F =ᶠ[𝓝 a] y := by
  obtain ⟨F, hF, hFy, hFE⟩ := exists_analyticOnNhd_of_forall_exists_nhds (P := E.IsSolutionNear)
    U.isOpen hU (fun _ _ h ↦ h.analyticAt) (fun _ _ _ hfg hf ↦ hf.congr hfg)
    (fun _ ↦ exists_nhds_forall_exists_isSolutionNear) hy.mem hy
  exact ⟨F, (isSolution_iff _ _).mpr ⟨hF, fun z hz ↦
    (isSolutionNear_iff.mp (hFE z hz)).self_of_nhds.2.2⟩, hFy⟩

/-- On a simply connected domain, every unscaled initial jet at a point of the domain is the jet of
a solution on the whole domain. -/
theorem initialJet_surjective_of_isSimplyConnected (hU : IsSimplyConnected (U : Set ℂ))
    (ha : a ∈ U) : Function.Surjective (E.initialJet ha) := by
  intro v
  obtain ⟨φ, rfl⟩ := initialJetGerm_surjective (E := E) ha v
  obtain ⟨y, hy, hyφ⟩ := (mem_solutionGerms_iff ha).mp φ.property
  obtain ⟨F, hF, hFy⟩ := hy.exists_isSolution hU
  refine ⟨hF.toSolutionSpace, funext fun j ↦ ?_⟩
  rw [hF.initialJet_toSolutionSpace ha, initialJetGerm_apply ha φ hyφ.symm j]
  exact hFy.iteratedDeriv_eq j

variable (E) in
/-- **The initial-jet isomorphism on a simply connected domain.** On a simply connected domain, the
unscaled initial jet at any point of the domain is a complex linear isomorphism from the solution
space onto `Fin n → ℂ`: every jet has exactly one solution on the whole domain. -/
noncomputable def initialJetEquivOfIsSimplyConnected (hU : IsSimplyConnected (U : Set ℂ))
    (ha : a ∈ U) :
    E.solutionSpace ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective (E.initialJet ha)
    ⟨E.initialJet_injective_of_isPreconnected hU.isPathConnected.isConnected.isPreconnected ha,
      initialJet_surjective_of_isSimplyConnected hU ha⟩

/-- The forward map of `initialJetEquivOfIsSimplyConnected` is the unscaled initial jet. -/
@[simp]
theorem initialJetEquivOfIsSimplyConnected_apply (hU : IsSimplyConnected (U : Set ℂ))
    (ha : a ∈ U) (f : E.solutionSpace) :
    E.initialJetEquivOfIsSimplyConnected hU ha f = E.initialJet ha f := by
  unfold initialJetEquivOfIsSimplyConnected
  exact LinearEquiv.ofBijective_apply _ f

/-- **The global initial-value theorem.** On a simply connected domain, every unscaled initial jet
at a point `a` of the domain is the jet at `a` of a solution on the whole domain, unique on the
domain. -/
theorem exists_isSolution_of_isSimplyConnected (hU : IsSimplyConnected (U : Set ℂ)) (ha : a ∈ U)
    (v : Fin n → ℂ) :
    ∃ y : ℂ → ℂ, E.IsSolution y ∧ (∀ j : Fin n, iteratedDeriv j y a = v j) ∧
      ∀ w : ℂ → ℂ, E.IsSolution w → (∀ j : Fin n, iteratedDeriv j w a = v j) → EqOn w y U := by
  obtain ⟨f, hf⟩ := initialJet_surjective_of_isSimplyConnected (E := E) hU ha v
  have hjet (j : Fin n) : iteratedDeriv j (HolomorphicFunctions.extend f.val) a = v j := by
    rw [← initialJet_apply ha, hf]
  have hfE := (E.mem_solutionSpace _).mp f.property
  exact ⟨_, hfE, hjet, fun w hw hwv ↦
    hw.eqOn_of_isPreconnected_of_iteratedDeriv_eq hU.isPathConnected.isConnected.isPreconnected
      hfE ha fun j ↦ (hwv j).trans (hjet j).symm⟩

/-- The inverse of `initialJetEquivOfIsSimplyConnected` has the prescribed initial jet. -/
@[simp]
theorem initialJet_initialJetEquivOfIsSimplyConnected_symm (hU : IsSimplyConnected (U : Set ℂ))
    (ha : a ∈ U) (v : Fin n → ℂ) :
    E.initialJet ha ((E.initialJetEquivOfIsSimplyConnected hU ha).symm v) = v := by
  rw [← initialJetEquivOfIsSimplyConnected_apply hU ha, LinearEquiv.apply_symm_apply]

/-- The underlying linear map of `initialJetEquivOfIsSimplyConnected` is the unscaled initial
jet. -/
@[simp]
theorem initialJetEquivOfIsSimplyConnected_toLinearMap (hU : IsSimplyConnected (U : Set ℂ))
    (ha : a ∈ U) :
    (E.initialJetEquivOfIsSimplyConnected hU ha).toLinearMap = E.initialJet ha :=
  LinearMap.ext fun f ↦ by
    rw [LinearEquiv.coe_toLinearMap, initialJetEquivOfIsSimplyConnected_apply hU ha]

/-- The inverse of `initialJetEquivOfIsSimplyConnected` recovers a solution from its initial
jet. -/
@[simp]
theorem initialJetEquivOfIsSimplyConnected_symm_initialJet (hU : IsSimplyConnected (U : Set ℂ))
    (ha : a ∈ U) (f : E.solutionSpace) :
    (E.initialJetEquivOfIsSimplyConnected hU ha).symm (E.initialJet ha f) = f := by
  rw [← initialJetEquivOfIsSimplyConnected_apply hU ha, LinearEquiv.symm_apply_apply]

/-- The `j`-th derivative at `a` of the extended solution
`(E.initialJetEquivOfIsSimplyConnected hU ha).symm v` is `v j`. -/
@[simp]
theorem iteratedDeriv_extend_initialJetEquivOfIsSimplyConnected_symm
    (hU : IsSimplyConnected (U : Set ℂ)) (ha : a ∈ U) (v : Fin n → ℂ) (j : Fin n) :
    iteratedDeriv j
      (HolomorphicFunctions.extend ((E.initialJetEquivOfIsSimplyConnected hU ha).symm v).val) a =
      v j := by
  rw [← initialJet_apply ha, initialJet_initialJetEquivOfIsSimplyConnected_symm]

/-- On a simply connected domain the solution space of a monic equation of order `n` has complex
dimension `n`. -/
theorem finrank_solutionSpace_of_isSimplyConnected (hU : IsSimplyConnected (U : Set ℂ)) :
    Module.finrank ℂ E.solutionSpace = n := by
  obtain ⟨a, ha⟩ := hU.isPathConnected.nonempty
  simpa using (E.initialJetEquivOfIsSimplyConnected hU ha).finrank_eq

end TauCeti.LinearEquation
