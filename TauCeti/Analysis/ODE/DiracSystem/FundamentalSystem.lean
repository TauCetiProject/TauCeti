/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Normalized Neumann and Dirichlet solutions of the Dirac system

A `TauCeti.DiracFundamentalSystem` pairs the solutions with initial data `(1, 0)` and
`(0, 1)` for every spectral parameter. Their coordinates determine the two Hermite–Biehler
functions of the system.

For a potential integrable on each `[0, T]` with `T ≥ 0`, each column of
`TauCeti.diracFundamentalMatrix` solves the system
(`MeasureTheory.LocallyIntegrableOn.isDiracSolution_diracFundamentalMatrix_col`). The two columns
form the canonical pair `TauCeti.diracFundamentalSystem`. At every nonnegative time both
columns are entire in the spectral parameter and every fundamental system agrees with them
(`TauCeti.existsUnique_diracFundamentalSystem`).

For any fundamental system and `t ≥ 0`, integrability on `[0, t]` alone identifies both solutions
at `t` with the corresponding columns (`TauCeti.DiracFundamentalSystem.neumann_eq_col` and
`TauCeti.DiracFundamentalSystem.dirichlet_eq_col`). It also gives entire dependence on the
spectral parameter (`TauCeti.DiracFundamentalSystem.differentiable_neumann` and
`TauCeti.DiracFundamentalSystem.differentiable_dirichlet`).

The integral equation uses only nonnegative times, so the values at negative times are not
constrained and two fundamental systems need not be equal as functions on `ℝ`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*,
  Ann. of Math. (2) 199 (2024), 741–793, §2.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*,
  arXiv:2210.12286, §3.1, equations (5)–(6).
-/

public section

open MeasureTheory Set Matrix

namespace TauCeti

/-- A normalized pair of solutions of the Dirac system for `q`, indexed by the spectral
parameter `z`: the columns of the fundamental matrix. Only the values at `t ≥ 0` are
constrained. -/
structure DiracFundamentalSystem (q : ℝ → ℂ) where
  /-- The Neumann solution `Θ(t, z)`. -/
  neumann : ℝ → ℂ → Fin 2 → ℂ
  /-- The Dirichlet solution `Φ(t, z)`. -/
  dirichlet : ℝ → ℂ → Fin 2 → ℂ
  /-- The Neumann initial condition. -/
  neumann_zero : ∀ z, neumann 0 z = ![1, 0]
  /-- The Dirichlet initial condition. -/
  dirichlet_zero : ∀ z, dirichlet 0 z = ![0, 1]
  /-- At each `z` the Neumann solution satisfies the Dirac system on `[0, ∞)`. -/
  isDiracSolution_neumann : ∀ z, IsDiracSolution q z fun t ↦ neumann t z
  /-- At each `z` the Dirichlet solution satisfies the Dirac system on `[0, ∞)`. -/
  isDiracSolution_dirichlet : ∀ z, IsDiracSolution q z fun t ↦ dirichlet t z

variable {q : ℝ → ℂ}

namespace DiracFundamentalSystem

attribute [simp] neumann_zero dirichlet_zero

private theorem eq_col {X : ℝ → ℂ → Fin 2 → ℂ} {t : ℝ} {j : Fin 2}
    (hX : ∀ z, IsDiracSolution q z fun r ↦ X r z) (h₀ : ∀ z, X 0 z = Pi.single j 1)
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) :
    X t = fun z ↦ (diracFundamentalMatrix q t z).col j := by
  funext z
  rw [(hX z).eq_diracFundamentalMatrix_mulVec hq ht, h₀, mulVec_single_one]

/-- If `q` is integrable on `[0, t]` with `t ≥ 0`, the Neumann solution at `t` is the first
matrix column. -/
theorem neumann_eq_col (S : DiracFundamentalSystem q) {t : ℝ} (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) : S.neumann t = fun z ↦ (diracFundamentalMatrix q t z).col 0 :=
  eq_col S.isDiracSolution_neumann (by simp [funext_iff, Fin.forall_fin_two]) hq ht

/-- If `q` is integrable on `[0, t]` with `t ≥ 0`, the Dirichlet solution at `t` is the second
matrix column. -/
theorem dirichlet_eq_col (S : DiracFundamentalSystem q) {t : ℝ} (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) : S.dirichlet t = fun z ↦ (diracFundamentalMatrix q t z).col 1 :=
  eq_col S.isDiracSolution_dirichlet (by simp [funext_iff, Fin.forall_fin_two]) hq ht

/-- At `t ≥ 0`, the Neumann solution is entire in `z` if `q` is integrable on `[0, t]`. -/
theorem differentiable_neumann (S : DiracFundamentalSystem q) {t : ℝ}
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) : Differentiable ℂ (S.neumann t) :=
  differentiable_of_isDiracSolution S.isDiracSolution_neumann
    (by rw [funext S.neumann_zero]; exact differentiable_const _) hq ht

/-- At `t ≥ 0`, the Dirichlet solution is entire in `z` if `q` is integrable on `[0, t]`. -/
theorem differentiable_dirichlet (S : DiracFundamentalSystem q) {t : ℝ}
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) : Differentiable ℂ (S.dirichlet t) :=
  differentiable_of_isDiracSolution S.isDiracSolution_dirichlet
    (by rw [funext S.dirichlet_zero]; exact differentiable_const _) hq ht

end DiracFundamentalSystem

variable (q) in
/-- The two columns of the fundamental matrix as a normalized pair of solutions for a
potential locally integrable on `[0, ∞)`. -/
noncomputable def diracFundamentalSystem (hq : LocallyIntegrableOn q (Ici 0)) :
    DiracFundamentalSystem q where
  neumann t z := (diracFundamentalMatrix q t z).col 0
  dirichlet t z := (diracFundamentalMatrix q t z).col 1
  neumann_zero z := by simp [funext_iff, Fin.forall_fin_two]
  dirichlet_zero z := by simp [funext_iff, Fin.forall_fin_two]
  isDiracSolution_neumann z := hq.isDiracSolution_diracFundamentalMatrix_col z 0
  isDiracSolution_dirichlet z := hq.isDiracSolution_diracFundamentalMatrix_col z 1

/-- The canonical Neumann solution is the first column of the fundamental matrix. -/
@[simp]
theorem _root_.MeasureTheory.LocallyIntegrableOn.diracFundamentalSystem_neumann
    (hq : LocallyIntegrableOn q (Ici 0)) (t : ℝ) :
    (diracFundamentalSystem q hq).neumann t = fun z ↦ (diracFundamentalMatrix q t z).col 0 :=
  (rfl)

/-- The canonical Dirichlet solution is the second column of the fundamental matrix. -/
@[simp]
theorem _root_.MeasureTheory.LocallyIntegrableOn.diracFundamentalSystem_dirichlet
    (hq : LocallyIntegrableOn q (Ici 0)) (t : ℝ) :
    (diracFundamentalSystem q hq).dirichlet t = fun z ↦ (diracFundamentalMatrix q t z).col 1 :=
  (rfl)

/-- If `q` is integrable on every `[0, T]` with `T ≥ 0`, it admits a fundamental system whose
two solutions are entire in the spectral parameter at every `t ≥ 0`. Any two fundamental
systems agree at each such time, even without assuming either is entire. -/
theorem existsUnique_diracFundamentalSystem (q : ℝ → ℂ)
    (hq : ∀ T, 0 ≤ T → IntervalIntegrable q volume 0 T) :
    (∃ S : DiracFundamentalSystem q, ∀ t, 0 ≤ t →
      Differentiable ℂ (S.neumann t) ∧ Differentiable ℂ (S.dirichlet t)) ∧
    ∀ S S' : DiracFundamentalSystem q, ∀ t, 0 ≤ t →
      S.neumann t = S'.neumann t ∧ S.dirichlet t = S'.dirichlet t := by
  have hcc (T : ℝ) (hT : 0 ≤ T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hq T hT)
  have hloc := locallyIntegrableOn_Ici_of_integrableOn_Icc hcc
  let S := diracFundamentalSystem q hloc
  refine ⟨⟨S, fun t ht ↦ ?_⟩, fun U V t ht ↦ ?_⟩
  · have hqt := hcc t ht
    exact ⟨S.differentiable_neumann hqt ht, S.differentiable_dirichlet hqt ht⟩
  · have hqt := hcc t ht
    exact ⟨(U.neumann_eq_col hqt ht).trans (V.neumann_eq_col hqt ht).symm,
      (U.dirichlet_eq_col hqt ht).trans (V.dirichlet_eq_col hqt ht).symm⟩

end TauCeti
