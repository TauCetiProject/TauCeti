/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.SolutionGerm
public import TauCeti.Analysis.Complex.Conformal.GlobalBranch
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.ODE.Complex.LinearSystem
import TauCeti.Analysis.ODE.Complex.MeromorphicBasis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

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

The same holds for a first-order system `v' = A(z) v + b(z)` in a complex Banach space, with `A` and
`b` holomorphic: on a simply connected domain every initial value has a unique solution on the whole
domain (`exists_hasDerivAt_clm_apply_add_of_isSimplyConnected`).

For an equation that is not monic, or has singular coefficients, but whose coefficients do not all
vanish at any point near a point of a set `U`, suppose that near each point of `U` there is a full
basis of solutions that become analytic at that point after multiplication by a function `Q`. Then
for every local solution `g` such that `Q g` is analytic at the base point, `Q g` continues along
every path in `U` (`ContinuesInside.of_solutionBasis`).

## References

* Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, §4.3, Theorem 4.7 and
  its proof.
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), proof of Corollary 2.0.5, p. 636.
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

namespace TauCeti

/-- **Continuation through singular points.** Let `∑ i ≤ n, aᵢ y⁽ⁱ⁾ = 0` be a linear differential
equation whose coefficients do not all vanish at any point near a point of `U`. Suppose that near
each `α ∈ U` there are `n` linearly independent solutions `f₁, …, fₙ`, analytic on a punctured
neighbourhood of `α`, such that every product `Q fⱼ` extends to a function analytic at `α`. Let `g`
be a solution on a punctured neighbourhood of `z₀` such that `Q g` extends to a function `h`
analytic at `z₀`. Then `h` continues along every path in `U` that starts at `z₀`.

If the `fⱼ` are meromorphic at `α`, the condition on `Q fⱼ` says that `Q` clears the pole of
`fⱼ`. -/
theorem ContinuesInside.of_solutionBasis {n : ℕ} {a : Fin (n + 1) → ℂ → ℂ} {Q : ℂ → ℂ}
    {U : Set ℂ} (ha : ∀ α ∈ U, ∀ᶠ z in 𝓝[≠] α, ∃ i, a i z ≠ 0)
    (hU : ∀ α ∈ U, ∃ f : Fin n → ℂ → ℂ, (∀ j, ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ (f j) z) ∧
      (∀ c : Fin n → ℂ, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0) ∧
      (∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i (f j) z = 0) ∧
      ∀ j, ∃ h, AnalyticAt ℂ h α ∧ Q * f j =ᶠ[𝓝[≠] α] h) {z₀ : ℂ} {g h : ℂ → ℂ}
    (hg : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ g z)
    (hgsol : ∀ᶠ z in 𝓝[≠] z₀, ∑ i, a i z * iteratedDeriv i g z = 0)
    (hh : AnalyticAt ℂ h z₀) (hgh : Q * g =ᶠ[𝓝[≠] z₀] h) : ContinuesInside h U z₀ := by
  refine .of_forall_exists_nhds (P := fun z h ↦ AnalyticAt ℂ h z ∧ ∃ g : ℂ → ℂ,
    ∀ᶠ w in 𝓝[≠] z, AnalyticAt ℂ g w ∧ ∑ i, a i w * iteratedDeriv i g w = 0 ∧ Q w * g w = h w)
    (fun _ _ h ↦ h.1) (fun α hα ↦ ?_) ⟨hh, g, hg.and (hgsol.and hgh)⟩
  obtain ⟨f, hf, hli, hsol, hQ⟩ := hU α hα
  choose k hk hfk using hQ
  -- On a small disc about `α` the `f j` are analytic solutions away from `α`.
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 <|
    (eventually_all.2 fun j ↦ (hk j).eventually_analyticAt).and <| eventually_nhdsWithin_iff.1 <|
      (ha α hα).and <| eventually_all.2 fun j ↦ (hf j).and <| (hsol j).and (hfk j)
  choose hkB haB hfB using hB
  refine ⟨_, Metric.ball_mem_nhds α hr, fun w hw u ⟨hu, g, hg⟩ ↦ ?_⟩
  -- The `f j` stay independent near `w`, so the solution `g` is a combination of them near `w`.
  have hball {v : ℂ} (hv : v ∈ Metric.ball α r) : ∀ᶠ z in 𝓝[≠] v, z ∈ Metric.ball α r ∧ z ≠ α :=
    .and (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hv))
      (nhdsWithin_compl_singleton_le v α self_mem_nhdsWithin)
  have hB' := hball hw
  have hliw := AnalyticOnNhd.eq_zero_of_eventually_sum_smul_eq_zero_of_isPreconnected
    (S := Metric.ball α r \ {α}) (fun j z hz ↦ (hfB z hz.1 hz.2 j).1)
    (isConnected_ball_sdiff_singleton (by simp) α hr).isPreconnected
    (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds α hr) _)
    (by simpa only [smul_eq_mul] using hli)
    ((eq_or_ne w α).imp_right fun h ↦ ⟨hw, h⟩)
  obtain ⟨c, hc⟩ := exists_eventuallyEq_sum_of_eventually_analyticAt
    (hB'.mono fun z hz ↦ haB z hz.1 hz.2)
    (fun j ↦ hB'.mono fun z hz ↦ (hfB z hz.1 hz.2 j).1)
    (by simpa only [smul_eq_mul] using hliw)
    (fun j ↦ hB'.mono fun z hz ↦ (hfB z hz.1 hz.2 j).2.1)
    (hg.mono fun _ h ↦ h.1) (hg.mono fun _ h ↦ h.2.1)
  have hka : ∀ v ∈ Metric.ball α r, AnalyticAt ℂ (fun z ↦ ∑ j, c j * k j z) v := fun v hv ↦
    Finset.univ.analyticAt_fun_sum fun j _ ↦ analyticAt_const.mul (hkB v hv j)
  refine ⟨fun z ↦ ∑ j, c j * k j z, ?_, fun v hv ↦ ⟨hka v hv, fun z ↦ ∑ j, c j * f j z, ?_⟩⟩
  · refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hka w hw).continuousAt
      hu.continuousAt).1 ?_
    filter_upwards [hB', hc, hg] with z hz hcz hgz
    rw [← hgz.2.2, hcz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← (hfB z hz.1 hz.2 j).2.2, Pi.mul_apply, mul_left_comm]
  · filter_upwards [hball hv] with z hz
    have hfz := hfB z hz.1 hz.2
    have hs := sum_smul_iteratedDeriv_sum_eq_zero (a := (a · z))
      (fun j ↦ (hfz j).1.contDiffAt) (by simpa only [smul_eq_mul] using fun j ↦ (hfz j).2.1) c
    simp only [smul_eq_mul] at hs
    refine ⟨Finset.univ.analyticAt_fun_sum fun j _ ↦ analyticAt_const.mul (hfz j).1, hs, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← (hfz j).2.2, Pi.mul_apply, mul_left_comm]

/-! ### Linear systems on simply connected domains -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {A : ℂ → E →L[ℂ] E} {b : ℂ → E} {U : Set ℂ}

/-- Near every point of `U`, all local solutions of `v' = A(z) v + b(z)` extend to a common disc. -/
private theorem exists_nhds_forall_exists_hasDerivAt_clm_apply_add (hU : IsOpen U)
    (hA : DifferentiableOn ℂ A U) (hb : DifferentiableOn ℂ b U) {z : ℂ} (hz : z ∈ U) :
    ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ f : ℂ → E, (∀ᶠ ξ in 𝓝 w, HasDerivAt f (A ξ (f ξ) + b ξ) ξ) →
      ∃ g : ℂ → E, g =ᶠ[𝓝 w] f ∧ ∀ w' ∈ V, HasDerivAt g (A w' (g w') + b w') w' := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU z hz
  refine ⟨Metric.ball z (δ / 3), Metric.ball_mem_nhds z (by positivity), fun w hw f hf ↦ ?_⟩
  rw [Metric.mem_ball] at hw
  -- the disc of radius `2 δ / 3` about `w` lies in `U` and contains the disc about `z`
  have hwU : Metric.eball w (ENNReal.ofReal (2 * δ / 3)) ⊆ U := by
    rw [Metric.eball_ofReal]
    exact (Metric.ball_subset_ball' (by linarith)).trans hball
  have hr : 0 < ENNReal.ofReal (2 * δ / 3) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨g, -, hgw, hg, -⟩ :=
    exists_hasFPowerSeriesOnBall_hasDerivAt_clm_apply_add hr (hA.mono hwU) (hb.mono hwU) (f w)
  refine ⟨g, ?_, fun w' hw' ↦ hg w' ?_⟩
  · obtain ⟨ε, hε, hεw⟩ := Metric.eventually_nhds_iff_ball.1
      ((eventually_of_mem (Metric.eball_mem_nhds w hr) hg).and hf)
    exact (eqOn_of_hasDerivAt_clm_apply_add Metric.isOpen_ball (convex_ball w ε).isPreconnected
      (Metric.mem_ball_self hε) (hA.analyticOnNhd hU w (hwU (Metric.mem_eball_self hr)))
      (fun ξ hξ ↦ (hεw ξ hξ).1.differentiableAt.differentiableWithinAt)
      (fun ξ hξ ↦ (hεw ξ hξ).2.differentiableAt.differentiableWithinAt)
      (eventually_of_mem (Metric.eball_mem_nhds w hr) hg) hf hgw).eventuallyEq_of_mem
        (Metric.ball_mem_nhds w hε)
  · rw [Metric.eball_ofReal, Metric.mem_ball]
    rw [Metric.mem_ball] at hw'
    linarith [dist_triangle_right w' w z]

/-- **Global solutions of linear systems.** Let `A` and `b` be holomorphic on a simply connected
open set `U`, with values in the bounded operators on a complex Banach space `E` and in `E`. For
every `z₀ ∈ U` and `v₀ : E` the system `v'(z) = A(z) (v(z)) + b(z)` has a solution on `U` with
`v z₀ = v₀`, and any two such solutions agree on `U`. -/
theorem exists_hasDerivAt_clm_apply_add_of_isSimplyConnected (hU : IsOpen U)
    (hUc : IsSimplyConnected U) (hA : DifferentiableOn ℂ A U) (hb : DifferentiableOn ℂ b U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (v₀ : E) :
    ∃ v : ℂ → E, (∀ z ∈ U, HasDerivAt v (A z (v z) + b z) z) ∧ v z₀ = v₀ ∧
      ∀ w : ℂ → E, (∀ z ∈ U, HasDerivAt w (A z (w z) + b z) z) → w z₀ = v₀ → EqOn w v U := by
  let P : ℂ → (ℂ → E) → Prop := fun z f ↦ ∀ᶠ w in 𝓝 z, HasDerivAt f (A w (f w) + b w) w
  have hP (z : ℂ) (f : ℂ → E) (h : P z f) : AnalyticAt ℂ f z :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 (h.mono fun _ h ↦ h.differentiableAt)
  have hcongr (z : ℂ) (f g : ℂ → E) (hfg : f =ᶠ[𝓝 z] g) (hf : P z f) : P z g := by
    filter_upwards [hfg.eventuallyEq_nhds, hf] with w hw hw₁
    exact hw.eq_of_nhds ▸ hw₁.congr_of_eventuallyEq hw.symm
  have hext (z : ℂ) (hz : z ∈ U) : ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ f, P w f →
      ∃ g, g =ᶠ[𝓝 w] f ∧ ∀ w' ∈ V, P w' g := by
    obtain ⟨V, hV, h⟩ := exists_nhds_forall_exists_hasDerivAt_clm_apply_add hU hA hb hz
    refine ⟨interior V, interior_mem_nhds.2 hV, fun w hw f hf ↦ ?_⟩
    obtain ⟨g, hgf, hg⟩ := h w (interior_subset hw) f hf
    exact ⟨g, hgf, fun w' hw' ↦ eventually_of_mem (mem_interior_iff_mem_nhds.1 hw') hg⟩
  -- a solution near `z₀`, continued to all of `U`
  obtain ⟨r, hr, hball⟩ := EMetric.isOpen_iff.1 hU z₀ hz₀
  obtain ⟨g, -, hg₀, hg, -⟩ :=
    exists_hasFPowerSeriesOnBall_hasDerivAt_clm_apply_add hr (hA.mono hball) (hb.mono hball) v₀
  obtain ⟨v, -, hvg, hv⟩ := exists_analyticOnNhd_of_forall_exists_nhds (P := P) hU hUc hP hcongr
    hext hz₀ (eventually_of_mem (Metric.eball_mem_nhds z₀ hr) hg)
  have hvU (z : ℂ) (hz : z ∈ U) : HasDerivAt v (A z (v z) + b z) z := (hv z hz).self_of_nhds
  have hv₀ : v z₀ = v₀ := hvg.self_of_nhds.trans hg₀
  refine ⟨v, hvU, hv₀, fun w hw hw₀ ↦ ?_⟩
  exact eqOn_of_hasDerivAt_clm_apply_add hU hUc.isPathConnected.isConnected.isPreconnected hz₀
    (hA.analyticOnNhd hU z₀ hz₀)
    (fun z hz ↦ (hw z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hvU z hz).differentiableAt.differentiableWithinAt)
    (eventually_of_mem (hU.mem_nhds hz₀) hw) (hv z₀ hz₀) (hw₀.trans hv₀.symm)

end TauCeti
