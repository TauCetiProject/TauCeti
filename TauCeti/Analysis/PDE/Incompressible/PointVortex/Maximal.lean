/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Maximal
public import TauCeti.Analysis.PDE.Incompressible.PointVortex.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Topology.Constructions.Pi

/-!
# Maximal solutions of the point-vortex system

Through every configuration of point vortices with pairwise distinct positions, and at every time,
there passes exactly one maximal solution of the point-vortex system. Its interval of existence is
open. If an endpoint of that interval is finite, the configuration leaves every compact set of
collision-free configurations as the endpoint is approached: the motion ends by a collision or by an
escape. Every other solution on an interval through the same data is a restriction of the maximal
one.

Translations, rotations and the scaling `z ↦ λ z`, `t ↦ λ² t` with `λ ≠ 0` map maximal solutions to
maximal solutions with the same circulations, and so do time translations. Reversing time reverses
all circulations, and so does reflecting the plane in the real axis.

## Main declarations

* `TauCeti.PointVortex.IsMaximalSolution`: `z` is a maximal solution, with interval of existence
  `I`.
* `TauCeti.PointVortex.IsSolutionOn.eqOn`: uniqueness on any interval.
* `TauCeti.PointVortex.exists_isMaximalSolution`: existence of maximal solutions.
* `TauCeti.PointVortex.IsMaximalSolution.subset_and_eqOn`,
  `TauCeti.PointVortex.IsMaximalSolution.eq_and_eqOn`: the maximal solution extends every solution
  through the same data, and is unique.
* `TauCeti.PointVortex.IsMaximalSolution.eventually_notMem_nhdsLT` and
  `TauCeti.PointVortex.IsMaximalSolution.eventually_notMem_nhdsGT`: collision or escape at a finite
  endpoint.
* `TauCeti.PointVortex.isMaximalSolution_iff_isODEMaximalSolution`: the link to the general theory
  of maximal solutions, from which these results are obtained.
* `TauCeti.PointVortex.IsMaximalSolution.translate`,
  `TauCeti.PointVortex.IsMaximalSolution.rotate`, `TauCeti.PointVortex.IsMaximalSolution.scale`,
  `TauCeti.PointVortex.IsMaximalSolution.reverse`: the symmetries, cases of
  `TauCeti.PointVortex.IsMaximalSolution.affine`; and
  `TauCeti.PointVortex.IsMaximalSolution.comp_add_const`,
  `TauCeti.PointVortex.IsMaximalSolution.reflect`,
  `TauCeti.PointVortex.IsMaximalSolution.comp_equiv`.

## References

* P. K. Newton, *The N-Vortex Problem: Analytical Techniques*, Applied Mathematical Sciences 145,
  Springer (2001), Chapter 2.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), §2.6.
-/

public section

noncomputable section

namespace TauCeti.PointVortex

open Filter Function Set Topology
open scoped ComplexConjugate NNReal Pointwise

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {Γ : ι → ℝ} {z w : ℝ → ι → ℂ} {I J s : Set ℝ} {t₀ : ℝ}

/-! ### Uniqueness -/

/-- **Uniqueness.** Two solutions of the point-vortex system on an interval which agree at one time
agree throughout. -/
theorem IsSolutionOn.eqOn (hz : IsSolutionOn Γ z s) (hw : IsSolutionOn Γ w s)
    (hs : s.OrdConnected) (ht₀ : t₀ ∈ s) (h : z t₀ = w t₀) : EqOn z w s :=
  IsIntegralCurveOn.eqOn_of_contDiffAt (v := velocity Γ) hz.hasDerivWithinAt hw.hasDerivWithinAt
    hs.isPreconnected (fun t ht ↦ (analyticOnNhd_velocity Γ _ (hz.injective t ht)).contDiffAt)
    ht₀ h

/-! ### Maximal solutions -/

/-- `z` is a maximal solution of the point-vortex system with circulations `Γ`, and `I` is its
interval of existence: `z` is a solution on the nonempty interval `I`, and no solution on a larger
interval extends it. Values of `z` outside `I` play no role. -/
structure IsMaximalSolution (Γ : ι → ℝ) (z : ℝ → ι → ℂ) (I : Set ℝ) : Prop where
  /-- A maximal solution is a solution. -/
  isSolutionOn : IsSolutionOn Γ z I
  /-- The times of existence form an interval. -/
  ordConnected : I.OrdConnected
  /-- The interval of existence is nonempty. -/
  nonempty : I.Nonempty
  /-- No solution on a larger interval extends a maximal solution. -/
  eq_of_subset : ∀ (J : Set ℝ) (w : ℝ → ι → ℂ), J.OrdConnected → I ⊆ J → IsSolutionOn Γ w J →
    EqOn w z I → J = I

/-- A curve which agrees with a maximal solution on its interval of existence is a maximal solution
with the same interval. -/
theorem IsMaximalSolution.congr (h : IsMaximalSolution Γ z I) (hw : EqOn w z I) :
    IsMaximalSolution Γ w I where
  isSolutionOn := h.isSolutionOn.congr hw
  ordConnected := h.ordConnected
  nonempty := h.nonempty
  eq_of_subset J y hJ hIJ hy hyw := h.eq_of_subset J y hJ hIJ hy (hyw.trans hw)

/-- A solution for all times is maximal. -/
theorem IsSolutionOn.isMaximalSolution (h : IsSolutionOn Γ z univ) :
    IsMaximalSolution Γ z univ where
  isSolutionOn := h
  ordConnected := ordConnected_univ
  nonempty := univ_nonempty
  eq_of_subset _ _ _ hJ _ _ := univ_subset_iff.1 hJ

/-- The times and configurations on which the point-vortex system is posed. -/
private def domain (ι : Type*) : Set (ℝ × (ι → ℂ)) :=
  {p | Injective p.2}

/-- The point-vortex vector field, as a field on times and configurations. -/
private def field (Γ : ι → ℝ) (p : ℝ × (ι → ℂ)) : ι → ℂ :=
  velocity Γ p.2

omit [Fintype ι] in
private theorem isOpen_domain [Finite ι] : IsOpen (domain ι) :=
  isOpen_setOf_injective.preimage continuous_snd

private theorem continuousOn_domain (Γ : ι → ℝ) :
    ContinuousOn (field Γ) (domain ι) :=
  (analyticOnNhd_velocity Γ).continuousOn.comp continuousOn_snd fun _ hp ↦ hp

private theorem exists_lipschitzOnWith_domain (Γ : ι → ℝ) (p : ℝ × (ι → ℂ)) (hp : p ∈ domain ι) :
    ∃ (K : ℝ≥0) (s : Set (ℝ × (ι → ℂ))), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ field Γ (r, x)) {x | (r, x) ∈ s} := by
  obtain ⟨K, U, hU, hK⟩ :=
    (analyticOnNhd_velocity Γ _ hp).contDiffAt.exists_lipschitzOnWith
  exact ⟨K, Prod.snd ⁻¹' U, continuous_snd.continuousAt hU, fun _ ↦ hK⟩

private theorem isSolutionOn_iff_forall_mem_domain :
    IsSolutionOn Γ z s ↔ ∀ t ∈ s, HasDerivWithinAt z (field Γ (t, z t)) s t ∧ (t, z t) ∈ domain ι :=
  ⟨fun h t ht ↦ ⟨h.hasDerivWithinAt t ht, h.injective t ht⟩,
    fun h ↦ ⟨fun t ht ↦ (h t ht).2, fun t ht ↦ (h t ht).1⟩⟩

/-- Maximal solutions of the point-vortex system are the maximal solutions, in the sense of
`TauCeti.IsODEMaximalSolution`, of the equation `z' = velocity Γ z` in the set of times and
collision-free configurations. -/
theorem isMaximalSolution_iff_isODEMaximalSolution :
    IsMaximalSolution Γ z I ↔
      IsODEMaximalSolution (fun p ↦ velocity Γ p.2) {p : ℝ × (ι → ℂ) | Injective p.2} z I :=
  ⟨fun h ↦ ⟨isSolutionOn_iff_forall_mem_domain.1 h.isSolutionOn, h.ordConnected, h.nonempty,
      fun J w hJ hIJ hw ↦ h.eq_of_subset J w hJ hIJ (isSolutionOn_iff_forall_mem_domain.2 hw)⟩,
    fun h ↦ ⟨isSolutionOn_iff_forall_mem_domain.2 h.hasDerivWithinAt_and_mem, h.ordConnected,
      h.nonempty,
      fun J w hJ hIJ hw ↦ h.eq_of_subset J w hJ hIJ (isSolutionOn_iff_forall_mem_domain.1 hw)⟩⟩

/-- **Existence of maximal solutions.** Through every configuration without collisions, at every
time, passes a maximal solution of the point-vortex system. By
`TauCeti.PointVortex.IsMaximalSolution.eq_and_eqOn` it is unique. -/
theorem exists_isMaximalSolution (Γ : ι → ℝ) (t₀ : ℝ) {z₀ : ι → ℂ} (hz₀ : Injective z₀) :
    ∃ z I, IsMaximalSolution Γ z I ∧ t₀ ∈ I ∧ z t₀ = z₀ := by
  have h := isODEMaximalSolution_odeMaximalSolution (V := field Γ) (U := domain ι) (t₀ := t₀)
    (x₀ := z₀) (exists_lipschitzOnWith_domain Γ) isOpen_domain (continuousOn_domain Γ) hz₀
  exact ⟨_, _, isMaximalSolution_iff_isODEMaximalSolution.2 h,
    self_mem_odeMaximalInterval_of_nonempty h.nonempty, odeMaximalSolution_self⟩

namespace IsMaximalSolution

/-- The interval of existence of a maximal solution is open. -/
theorem isOpen (h : IsMaximalSolution Γ z I) : IsOpen I :=
  (isMaximalSolution_iff_isODEMaximalSolution.1 h).isOpen (exists_lipschitzOnWith_domain Γ)
    isOpen_domain (continuousOn_domain Γ)

/-- **The maximal solution extends every solution.** A solution on an interval `J` that meets a
maximal solution at some time lives within its interval of existence, and agrees with it. -/
theorem subset_and_eqOn (h : IsMaximalSolution Γ z I) (hw : IsSolutionOn Γ w J)
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ I) (ht₀' : t₀ ∈ J) (h₀ : w t₀ = z t₀) :
    J ⊆ I ∧ EqOn w z J :=
  (isMaximalSolution_iff_isODEMaximalSolution.1 h).subset_and_eqOn
    (exists_lipschitzOnWith_domain Γ) isOpen_domain (continuousOn_domain Γ)
    (isSolutionOn_iff_forall_mem_domain.1 hw) hJ ht₀ ht₀' h₀

/-- **Uniqueness of the maximal solution.** Two maximal solutions which agree at one time have the
same interval of existence and agree on it. -/
theorem eq_and_eqOn (h : IsMaximalSolution Γ z I) (hw : IsMaximalSolution Γ w J)
    (ht₀ : t₀ ∈ I) (ht₀' : t₀ ∈ J) (h₀ : w t₀ = z t₀) : J = I ∧ EqOn w z I :=
  (isMaximalSolution_iff_isODEMaximalSolution.1 h).eq_and_eqOn (exists_lipschitzOnWith_domain Γ)
    isOpen_domain (continuousOn_domain Γ) (isMaximalSolution_iff_isODEMaximalSolution.1 hw)
    ht₀ ht₀' h₀

/-! ### Collision or escape at a finite endpoint -/

omit [Fintype ι] in
private theorem isCompact_and_subset_domain {C : Set (ι → ℂ)} (hC : IsCompact C)
    (hinj : ∀ y ∈ C, Injective y) (b : ℝ) :
    IsCompact (Metric.closedBall b 1 ×ˢ C) ∧ Metric.closedBall b 1 ×ˢ C ⊆ domain ι :=
  ⟨(isCompact_closedBall b 1).prod hC, fun p hp ↦ hinj p.2 hp.2⟩

omit [Fintype ι] in
/-- Near the time `b`, a graph outside `closedBall b 1 ×ˢ C` is a configuration outside `C`. -/
private theorem eventually_notMem_of_prod {C : Set (ι → ℂ)} {b : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 b)
    (h : ∀ᶠ t in l, (t, z t) ∉ Metric.closedBall b 1 ×ˢ C) : ∀ᶠ t in l, z t ∉ C := by
  filter_upwards [h, hl (Metric.closedBall_mem_nhds b one_pos)] with t ht htb hzC
  exact ht ⟨htb, hzC⟩

/-- **Collision or escape at a finite final time.** If the interval of existence ends at the finite
time `b`, then as `t → b⁻` the configuration leaves every compact set of configurations without
collisions. -/
theorem eventually_notMem_nhdsLT (h : IsMaximalSolution Γ z I) {b : ℝ} (hb : IsLUB I b)
    {C : Set (ι → ℂ)} (hC : IsCompact C) (hinj : ∀ y ∈ C, Injective y) :
    ∀ᶠ t in 𝓝[<] b, z t ∉ C :=
  have hCb := isCompact_and_subset_domain hC hinj b
  eventually_notMem_of_prod nhdsWithin_le_nhds <|
    (isMaximalSolution_iff_isODEMaximalSolution.1 h).eventually_notMem_nhdsLT
      (exists_lipschitzOnWith_domain Γ) isOpen_domain (continuousOn_domain Γ) hb hCb.1 hCb.2

/-- **Collision or escape at a finite initial time.** If the interval of existence begins at the
finite time `a`, then as `t → a⁺` the configuration leaves every compact set of configurations
without collisions. -/
theorem eventually_notMem_nhdsGT (h : IsMaximalSolution Γ z I) {a : ℝ} (ha : IsGLB I a)
    {C : Set (ι → ℂ)} (hC : IsCompact C) (hinj : ∀ y ∈ C, Injective y) :
    ∀ᶠ t in 𝓝[>] a, z t ∉ C :=
  have hCa := isCompact_and_subset_domain hC hinj a
  eventually_notMem_of_prod nhdsWithin_le_nhds <|
    (isMaximalSolution_iff_isODEMaximalSolution.1 h).eventually_notMem_nhdsGT
      (exists_lipschitzOnWith_domain Γ) isOpen_domain (continuousOn_domain Γ) ha hCa.1 hCa.2

/-! ### Symmetries -/

/-- Let `e` act on configurations, with left inverse `e'`, and let `φ` be a homeomorphism of the
time axis. If `e` together with the change of time `φ`, and `e'` together with the inverse change,
map solutions to solutions, then `e` together with `φ` maps maximal solutions to maximal
solutions. -/
private theorem transfer {Γ' : κ → ℝ} (h : IsMaximalSolution Γ z I) (φ : ℝ ≃ₜ ℝ)
    {e : (ι → ℂ) → κ → ℂ} {e' : (κ → ℂ) → ι → ℂ} (hee' : LeftInverse e' e)
    (he : ∀ (w : ℝ → ι → ℂ) (s : Set ℝ), IsSolutionOn Γ w s →
      IsSolutionOn Γ' (fun t ↦ e (w (φ t))) (φ ⁻¹' s))
    (he' : ∀ (w : ℝ → κ → ℂ) (s : Set ℝ), IsSolutionOn Γ' w s →
      IsSolutionOn Γ (fun t ↦ e' (w (φ.symm t))) (φ.symm ⁻¹' s)) :
    IsMaximalSolution Γ' (fun t ↦ e (z (φ t))) (φ ⁻¹' I) := by
  have hord (ψ : ℝ ≃ₜ ℝ) {s : Set ℝ} (hs : s.OrdConnected) : (ψ ⁻¹' s).OrdConnected :=
    (ψ.isPreconnected_preimage.2 hs.isPreconnected).ordConnected
  refine ⟨he z I h.isSolutionOn, hord φ h.ordConnected, h.nonempty.preimage φ.surjective,
    fun J w hJ hIJ hw hwz ↦ ?_⟩
  -- Carry the larger solution back, and use the maximality of `z`.
  have hback := h.eq_of_subset _ _ (hord φ.symm hJ) (fun t ht ↦ hIJ (by simpa using ht))
    (he' w J hw) fun t ht ↦ by
      simp only [hwz (x := φ.symm t) (by simpa using ht), φ.apply_symm_apply, hee' _]
  rw [← hback, ← preimage_comp]
  simp

/-- **Similarities and changes of the time scale.** If `z` is a maximal solution with circulations
`Γ`, then for `a ≠ 0` and `c ≠ 0` the curve `t ↦ a z(c t) + b` is a maximal solution with
circulations `c |a|² Γ`. -/
theorem affine (h : IsMaximalSolution Γ z I) {a : ℂ} (ha : a ≠ 0) (b : ℂ) {c : ℝ} (hc : c ≠ 0) :
    IsMaximalSolution ((c * ‖a‖ ^ 2) • Γ) (fun t j ↦ a * z (c * t) j + b) ((c * ·) ⁻¹' I) := by
  have hΓ : (c⁻¹ * ‖a⁻¹‖ ^ 2) • (c * ‖a‖ ^ 2) • Γ = Γ := by
    have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    rw [smul_smul, norm_inv]
    field_simp
    simp
  refine h.transfer (Homeomorph.mulLeft₀ c hc) (e := fun x j ↦ a * x j + b)
    (e' := fun x j ↦ a⁻¹ * x j + -(a⁻¹ * b)) (fun x ↦ by ext j; simp [mul_add, ha])
    (fun w s hw ↦ hw.affine ha b c) fun w s hw ↦ ?_
  have hback := hw.affine (inv_ne_zero ha) (-(a⁻¹ * b)) c⁻¹
  rw [hΓ] at hback
  exact hback

/-- **Time translation.** If `z` is a maximal solution with interval of existence `I`, then
`t ↦ z (t + τ)` is a maximal solution, existing at the times `t` with `t + τ ∈ I`. -/
theorem comp_add_const (h : IsMaximalSolution Γ z I) (τ : ℝ) :
    IsMaximalSolution Γ (fun t ↦ z (t + τ)) ((· + τ) ⁻¹' I) :=
  h.transfer (Homeomorph.addRight τ) (e := id) (e' := id) (fun _ ↦ rfl)
    (fun _ _ hw ↦ hw.comp_add_const τ) fun _ _ hw ↦ hw.comp_add_const (-τ)

/-- **Translations** map maximal solutions to maximal solutions. -/
theorem translate (h : IsMaximalSolution Γ z I) (b : ℂ) :
    IsMaximalSolution Γ (fun t j ↦ z t j + b) I := by
  simpa using h.affine one_ne_zero b one_ne_zero

/-- **Rotations** `z ↦ e^{iα} z` map maximal solutions to maximal solutions. -/
theorem rotate (h : IsMaximalSolution Γ z I) (α : ℝ) :
    IsMaximalSolution Γ (fun t j ↦ Complex.exp (α * Complex.I) * z t j) I := by
  simpa [Complex.norm_exp_ofReal_mul_I] using
    h.affine (Complex.exp_ne_zero (α * Complex.I)) 0 one_ne_zero

/-- **Scaling.** For `r ≠ 0`, scaling the plane by `r` and time by `r²` maps maximal solutions to
maximal solutions. -/
theorem scale (h : IsMaximalSolution Γ z I) {r : ℝ} (hr : r ≠ 0) :
    IsMaximalSolution Γ (fun t j ↦ r * z (t / r ^ 2) j) ((· / r ^ 2) ⁻¹' I) := by
  have hr' : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  simpa [inv_mul_cancel₀ hr', div_eq_inv_mul] using
    h.affine (Complex.ofReal_ne_zero.2 hr) 0 (inv_ne_zero hr')

/-- **Time reversal.** Reversing time maps maximal solutions to maximal solutions with the opposite
circulations. -/
theorem reverse (h : IsMaximalSolution Γ z I) :
    IsMaximalSolution (-Γ) (fun t ↦ z (-t)) (-I) := by
  simpa using h.affine one_ne_zero 0 (neg_ne_zero.2 (one_ne_zero (α := ℝ)))

/-- **Reflection.** The mirror image of a maximal solution in the real axis is a maximal solution
with the opposite circulations. -/
theorem reflect (h : IsMaximalSolution Γ z I) :
    IsMaximalSolution (-Γ) (fun t j ↦ conj (z t j)) I := by
  simpa using h.transfer (Γ' := -Γ) (Homeomorph.refl ℝ) (e := fun x j ↦ conj (x j))
    (e' := fun x j ↦ conj (x j)) (fun x ↦ by simp)
    (fun w s hw ↦ by simpa using hw.reflect) (fun w s hw ↦ by simpa using hw.reflect)

/-- **Relabelling.** Relabelling the vortices of a maximal solution, together with their
circulations, gives a maximal solution. -/
theorem comp_equiv (h : IsMaximalSolution Γ z I) (σ : κ ≃ ι) :
    IsMaximalSolution (Γ ∘ σ) (fun t ↦ z t ∘ σ) I := by
  simpa using h.transfer (Γ' := Γ ∘ σ) (Homeomorph.refl ℝ) (e := (· ∘ σ)) (e' := (· ∘ σ.symm))
    (fun x ↦ by simp [Function.comp_def]) (fun w s hw ↦ by simpa using hw.comp_equiv σ)
    (fun w s hw ↦ by simpa [Function.comp_def] using hw.comp_equiv σ.symm)

end IsMaximalSolution

end TauCeti.PointVortex
