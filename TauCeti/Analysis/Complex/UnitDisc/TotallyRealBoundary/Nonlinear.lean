/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.TotallyRealBoundary.Holder
public import TauCeti.Analysis.Holder.OpenSet.Superposition
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Nonlinear perturbations of the Cauchy–Riemann equation on the disc

Let `E` be a finite-dimensional complex normed space, `Λ` a maximal totally real subspace of `E`
and `0 < α < 1`. Let `X_Λ` be the Banach space of the discs `v ∈ C^{1,α}(D, E)` with boundary
values in `Λ` (`TauCeti.totallyRealBoundarySubspace`). This file solves, near `v = 0`, a nonlinear
first-order equation

`N (p, z, v(z), Dv(z)) = 0`, `z ∈ D`, `v(∂D) ⊆ Λ`,

which depends on a parameter `p` in a finite-dimensional space `P`, is solved by `v = 0` at
`p = p₀`, and has linearization `v_s + i v_t` there. The operator `v ↦ (∂v/∂(conj z), v(1))` is an
isomorphism `X_Λ ≃ C^{0,α}(D, E) × Λ` (`TauCeti.IsMaximalTotallyReal.totallyRealBoundaryEvalEquiv`),
so the implicit function theorem applies to the pair formed by the equation and the value at the
boundary point `1`. The solutions near `(p₀, 0)` are therefore the graph of a map `v = S(p, v(1))`,
of class `C^n` when `N` is of class `C^(n+2)`
(`TauCeti.IsMaximalTotallyReal.exists_contDiffAt_forall_eq_zero`).

In coordinates which flatten a totally real submanifold `L` near a point `x`, this describes the
solutions near the constant disc `x` of the Cauchy–Riemann equation with a Hamiltonian term and
boundary on `L`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Appendices A.3 and C (the implicit function theorem and the linear
  theory with totally real boundary conditions).
-/

public section

noncomputable section

open Complex Filter Function Metric Module Set
open scoped NNReal Topology

namespace TauCeti

open CkHolderSpaceOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]
  {Λ : Submodule ℝ E} {α : ℝ≥0} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- The equation `N (p, z, v, Dv) = 0` for `v ∈ X_Λ` near `(p₀, 0)` is the equation `T (p, v) = 0`
for a `C^n` map `T` whose derivative at `(p₀, 0)` in the direction `v` is `v_s + i v_t`. -/
private theorem exists_contDiff_section (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : n ≠ 0)
    {N : P × ℂ × E × (ℂ →L[ℝ] E) → E} {p₀ : P}
    (hN : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ (n + 2 : ℕ) N (p₀, z, 0, 0))
    (hN0 : ∀ z ∈ ball (0 : ℂ) 1, N (p₀, z, 0, 0) = 0)
    (hDN : ∀ z ∈ ball (0 : ℂ) 1, ∀ y A,
      fderiv ℝ N (p₀, z, 0, 0) (0, 0, y, A) = A 1 + Complex.I • A Complex.I) :
    ∃ T : P × totallyRealBoundarySubspace Λ α → HolderSpace α (unitBallOpens ℂ) E,
      ContDiff ℝ n T ∧ T (p₀, 0) = 0 ∧
      (∀ v, fderiv ℝ T (p₀, 0) (0, v) = (2 : ℝ) • conjWirtingerDerivL α (unitBallOpens ℂ) E v) ∧
      ∀ᶠ r in 𝓝 (p₀, (0 : totallyRealBoundarySubspace Λ α)), T r = 0 ↔
        ∀ z : unitBallOpens ℂ, N (r.1, z, r.2.val z, fderiv ℝ r.2.val.extend z) = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hz (z : unitBallOpens ℂ) : (z : ℂ) ∈ ball (0 : ℂ) 1 :=
    mem_unitBallOpens_iff_mem_ball.1 z.property
  have hzero (z : unitBallOpens ℂ) :
      fderiv ℝ (0 : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E).extend z = 0 := by
    have h := firstJetL_apply (convex_unitBallOpens ℂ) hα1.le
      (0 : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E) z
    rw [map_zero, HolderSpace.zero_apply] at h
    exact (congrArg Prod.snd h).symm
  obtain ⟨T, hT, hTN, hDT⟩ := exists_contDiff_firstOrder (N := N) (p₀ := p₀)
    (u₀ := (0 : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E)) (n := n) (convex_unitBallOpens ℂ)
    (isBounded_unitBallOpens ℂ) hα0 hα1.le (by
      have hcl : IsClosed ((fun z : ℂ ↦ (p₀, z, (0 : E), (0 : ℂ →L[ℝ] E))) '' closedBall 0 1) :=
        ((isCompact_closedBall _ _).image (by fun_prop)).isClosed
      refine fun y hy ↦ ?_
      obtain ⟨z, hz1, rfl⟩ := closure_minimal (by
        rintro _ ⟨z, rfl⟩
        exact ⟨z, ball_subset_closedBall (hz z), by simp⟩) hcl hy
      exact hN z hz1)
  let j : P × totallyRealBoundarySubspace Λ α →L[ℝ] P × CkHolderSpaceOn 1 α (unitBallOpens ℂ) E :=
    (ContinuousLinearMap.id ℝ P).prodMap (totallyRealBoundarySubspace Λ α).subtypeL
  have hj0 : j (p₀, 0) = (p₀, 0) := rfl
  refine ⟨T ∘ j, hT.comp j.contDiff, ?_, fun v ↦ ?_, ?_⟩
  · ext z
    simpa [hj0, hzero, hN0 z (hz z)] using hTN.self_of_nhds z
  · have hTd := (hT.differentiable (by exact_mod_cast hn)).differentiableAt (x := j (p₀, 0))
    ext z
    have hv := hDT hn (0, v.val) z
    rw [hzero, CkHolderSpaceOn.coe_zero, Pi.zero_apply, hDN z (hz z),
      fderiv_apply_one_add_I_smul_fderiv_apply_I,
      ← conjWirtingerDerivL_apply_eq_conjWirtingerDeriv_extend] at hv
    rw [fderiv_comp _ hTd j.differentiableAt, j.fderiv]
    simpa [hj0, j, two_smul] using hv
  · filter_upwards [(j.continuous.tendsto' _ _ hj0).eventually hTN] with r hr
    rw [HolderSpace.ext_iff]
    exact forall_congr' fun z ↦ by rw [comp_apply, hr z]; rfl

/-- **Solutions of a perturbed Cauchy–Riemann equation near zero.** Let `Λ` be a maximal totally
real subspace of `E`, `0 < α < 1` and `n ≠ 0`. Let `N (p, z, y, A)` be `C^(n+2)` at the points
`(p₀, z, 0, 0)` with `|z| ≤ 1`, and suppose that for `|z| < 1` it vanishes there with derivative
`A 1 + i A(i)` in the variables `(y, A)`. Then there is a map `S : P × Λ → X_Λ`, of class `C^n` at
`(p₀, 0)` with `S (p₀, 0) = 0`, such that near `(p₀, 0)`:

* `S (p, y)` solves `N (p, z, v, Dv) = 0` and takes the value `y` at `1`;
* every solution `v ∈ X_Λ` is `S (p, v(1))`. -/
theorem IsMaximalTotallyReal.exists_contDiffAt_forall_eq_zero
    (hΛ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) Λ)
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : n ≠ 0) {N : P × ℂ × E × (ℂ →L[ℝ] E) → E} {p₀ : P}
    (hN : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ (n + 2 : ℕ) N (p₀, z, 0, 0))
    (hN0 : ∀ z ∈ ball (0 : ℂ) 1, N (p₀, z, 0, 0) = 0)
    (hDN : ∀ z ∈ ball (0 : ℂ) 1, ∀ y A,
      fderiv ℝ N (p₀, z, 0, 0) (0, 0, y, A) = A 1 + Complex.I • A Complex.I) :
    ∃ S : P × Λ → totallyRealBoundarySubspace Λ α, S (p₀, 0) = 0 ∧ ContDiffAt ℝ n S (p₀, 0) ∧
      (∀ᶠ q in 𝓝 (p₀, (0 : Λ)),
        (∀ z : unitBallOpens ℂ, N (q.1, z, (S q).val z, fderiv ℝ (S q).val.extend z) = 0) ∧
          (S q).val.closureExtend 1 = q.2) ∧
      ∀ᶠ r in 𝓝 (p₀, (0 : totallyRealBoundarySubspace Λ α)),
        (∀ z : unitBallOpens ℂ, N (r.1, z, r.2.val z, fderiv ℝ r.2.val.extend z) = 0) →
          ∀ y : Λ, r.2.val.closureExtend 1 = (y : E) → S (r.1, y) = r.2 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := FiniteDimensional.completeSpace ℝ P
  have := FiniteDimensional.completeSpace ℝ Λ
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  obtain ⟨T, hT, hT0, hDT, hTN⟩ := exists_contDiff_section (Λ := Λ) hα0 hα1 hn hN hN0 hDN
  let X := totallyRealBoundarySubspace Λ α
  let e : X ≃L[ℝ] _ := hΛ.totallyRealBoundaryEvalEquiv hα0 hα1
  let ev : X →L[ℝ] Λ := .snd ℝ _ _ ∘L e.toContinuousLinearMap
  have hev (v : X) : ((ev v : Λ) : E) = v.val.closureExtend 1 :=
    hΛ.coe_totallyRealBoundaryEvalEquiv_apply_snd hα0 hα1 v
  let π : (P × Λ) × X →L[ℝ] P × X := (ContinuousLinearMap.fst ℝ P Λ).prodMap (.id ℝ X)
  -- Combine the equation with the evaluation at the boundary point.
  let f : (P × Λ) × X → HolderSpace α (unitBallOpens ℂ) E × Λ :=
    fun x ↦ (T (π x), ev x.2 - x.1.2)
  have hf : ContDiffAt ℝ n f ((p₀, 0), 0) := ((hT.comp π.contDiff).prodMk
    ((ev.contDiff.comp contDiff_snd).sub (contDiff_snd.comp contDiff_fst))).contDiffAt
  have hπ0 : π ((p₀, 0), 0) = (p₀, 0) := rfl
  have hinv : (fderiv ℝ f ((p₀, 0), 0) ∘L .inr ℝ (P × Λ) X).IsInvertible := by
    refine ⟨e.trans ((ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)).prodCongr
      (.refl ℝ Λ)), ?_⟩
    have h : fderiv ℝ f ((p₀, 0), 0) = _ :=
      (((hT.differentiable hn').differentiableAt (x := π ((p₀, 0), 0))).hasFDerivAt.comp _
        π.hasFDerivAt).prodMk ((ev.hasFDerivAt.comp ((p₀, 0), 0) hasFDerivAt_snd).sub
          (hasFDerivAt_snd.comp ((p₀, (0 : Λ)), (0 : X)) hasFDerivAt_fst)) |>.fderiv
    rw [h]
    ext v z
    · have h₁ : (e v).1 = conjWirtingerDerivL α (unitBallOpens ℂ) E v.val :=
        hΛ.totallyRealBoundaryEvalEquiv_apply_fst hα0 hα1 v
      simpa [π, hπ0, h₁] using (congrArg (HolderSpace.evalCLM z) (hDT v)).symm
    · simp [ev]
  -- The zeros of `f` near the base point are the solutions `v`, paired with their value at `1`.
  have hsol : ∀ᶠ x in 𝓝 (((p₀, 0), 0) : (P × Λ) × X), f x = f ((p₀, 0), 0) ↔
      (∀ z : unitBallOpens ℂ, N (x.1.1, z, x.2.val z, fderiv ℝ x.2.val.extend z) = 0) ∧
        x.2.val.closureExtend 1 = x.1.2 := by
    filter_upwards [(π.continuous.tendsto' _ _ hπ0).eventually hTN] with x hx
    rw [show f ((p₀, 0), 0) = 0 by simp [f, hπ0, hT0], Prod.ext_iff]
    exact and_congr hx (by simp [f, sub_eq_zero, ← hev])
  refine ⟨hf.implicitFunction hn' hinv, hf.implicitFunction_apply_self hn' hinv,
    hf.contDiffAt_implicitFunction hn' hinv, ?_, ?_⟩
  · have hc := continuousAt_id.prodMk (hf.contDiffAt_implicitFunction hn' hinv).continuousAt
    simp only [ContinuousAt, id, hf.implicitFunction_apply_self hn' hinv] at hc
    filter_upwards [hf.eventually_apply_implicitFunction hn' hinv, hc.eventually hsol] with q hq hq'
    exact hq'.1 hq
  · have hc : Tendsto (fun r : P × X ↦ ((r.1, ev r.2), r.2)) (𝓝 (p₀, 0)) (𝓝 ((p₀, 0), 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hc.eventually (hf.eventually_apply_eq_iff_implicitFunction hn' hinv),
      hc.eventually hsol] with r hr hr' hsolr y hy
    obtain rfl : ev r.2 = y := Subtype.ext ((hev _).trans hy)
    exact hr.1 (hr'.2 ⟨hsolr, hy⟩)

end TauCeti
