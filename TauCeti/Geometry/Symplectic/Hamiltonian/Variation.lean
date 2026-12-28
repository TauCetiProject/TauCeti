/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Variations of Hamiltonian vector fields

For a constant symplectic form, taking the Hamiltonian vector field commutes with parameter
variation: `δX_H = X_(δH)`. Joint `C²` regularity of the Hamiltonians justifies exchanging the
parameter and target derivatives. We also record joint regularity of the vector fields, with
one derivative lost. These are the coefficient calculus needed to differentiate inhomogeneous
Cauchy–Riemann equations in local coordinates. For a jointly `C²`, `1`-periodic family the vector
fields `X_{H_t}` are Lipschitz on each bounded set with a constant independent of `t`
(`TauCeti.SymplecticForm.exists_forall_lipschitzOnWith_hamiltonianVectorField`), and for a family
`H_{p,t}` jointly `C²` in a parameter `p` as well, the vector fields `X_{H_{p,t}}` and their
derivatives converge as `p → lam`, uniformly over `(t, y)` in a compact set
(`TauCeti.SymplecticForm.eventually_forall_norm_hamiltonianVectorField_sub_le`). Along a continuous
path `x`, the linearized vector fields `dX_{H_t}(x(t))` are bounded over a compact set of times
(`TauCeti.SymplecticForm.exists_forall_norm_fderiv_hamiltonianVectorField_comp_le`).

The contraction convention is `ω(X_H, ·) = dH`. See McDuff–Salamon, *Introduction to Symplectic
Topology*, the discussion of Hamiltonian vector fields. Mixed derivatives use
`TauCeti.hasFDerivAt_spatialFDeriv`.
-/

public section

namespace TauCeti.SymplecticForm

open ContinuousLinearMap

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A jointly `C^(n+1)` Hamiltonian family has jointly `C^n` Hamiltonian vector fields. -/
theorem contDiffAt_hamiltonianVectorField_uncurry (ω : SymplecticForm V)
    {K : P → V → ℝ} {p : P} {x : V} {n : WithTop ℕ∞}
    (hK : ContDiffAt ℝ (n + 1) (Function.uncurry K) (p, x)) :
    ContDiffAt ℝ n (fun w : P × V ↦ ω.hamiltonianVectorField (K w.1) w.2) (p, x) := by
  have hK' : ContDiffAt ℝ (n + 1)
      (Function.uncurry fun w : P × V ↦ K w.1) ((p, x), x) :=
    hK.comp ((p, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  simpa only [hamiltonianVectorField_def, Function.comp_def] using
    ω.toBilinForm.toContinuousBilinearMap.inverse.contDiff.contDiffAt.comp (p, x)
      (hK'.fderiv contDiffAt_snd le_rfl)

/-- A jointly `C^(n+1)` Hamiltonian family has jointly `C^n` Hamiltonian vector fields. This is
the global form of `contDiffAt_hamiltonianVectorField_uncurry`. -/
theorem contDiff_hamiltonianVectorField_uncurry (ω : SymplecticForm V)
    {K : P → V → ℝ} {n : WithTop ℕ∞} (hK : ContDiff ℝ (n + 1) (Function.uncurry K)) :
    ContDiff ℝ n (fun w : P × V ↦ ω.hamiltonianVectorField (K w.1) w.2) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ ω.contDiffAt_hamiltonianVectorField_uncurry hK.contDiffAt

/-- For a Hamiltonian family which is jointly `C²` on `U × V`, for a set `U` of parameters, the
Hamiltonian vector field `X_{K p}` of every `p ∈ U` is differentiable everywhere. -/
theorem differentiableAt_hamiltonianVectorField_of_contDiffOn_uncurry (ω : SymplecticForm V)
    {K : P → V → ℝ} {U : Set P} (hK : ContDiffOn ℝ 2 (Function.uncurry K) (U ×ˢ Set.univ))
    (p : P) (hp : p ∈ U) (y : V) :
    DifferentiableAt ℝ (ω.hamiltonianVectorField (K p)) y :=
  (ω.contDiff_hamiltonianVectorField (n := 1) (H := K p) (contDiffOn_univ.1 (hK.comp
    (contDiffOn_const.prodMk contDiffOn_id) fun y _ ↦ ⟨hp, Set.mem_univ y⟩))).differentiable
      one_ne_zero y

/-- A Hamiltonian family that is jointly `C^(n+1)` on an open set `W` has Hamiltonian vector fields
that are jointly `C^n` on `W`. This is the form of `contDiffAt_hamiltonianVectorField_uncurry` on an
open set. -/
theorem contDiffOn_hamiltonianVectorField_uncurry (ω : SymplecticForm V) {K : P → V → ℝ}
    {n : WithTop ℕ∞} {W : Set (P × V)} (hW : IsOpen W)
    (hK : ContDiffOn ℝ (n + 1) (Function.uncurry K) W) :
    ContDiffOn ℝ n (fun w : P × V ↦ ω.hamiltonianVectorField (K w.1) w.2) W := fun _ hw ↦
  (ω.contDiffAt_hamiltonianVectorField_uncurry
    (hK.contDiffAt (hW.mem_nhds hw))).contDiffWithinAt

/-- **A uniform Lipschitz bound.** For a jointly `C²`, `1`-periodic Hamiltonian family `H`, the
vector fields `X_{H_t}` are Lipschitz on every bounded set `s`, with a constant independent of
`t`. -/
theorem exists_forall_lipschitzOnWith_hamiltonianVectorField (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) (hHper : Function.Periodic H 1)
    {s : Set V} (hs : Bornology.IsBounded s) :
    ∃ L, ∀ t, LipschitzOnWith L (ω.hamiltonianVectorField (H t)) s := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  obtain ⟨L, hL⟩ := (ω.contDiff_hamiltonianVectorField_uncurry (n := 1)
    hH).contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall (0 : V) R))
    (isCompact_Icc.prod (isCompact_closedBall (0 : V) R))
  refine ⟨L, fun t ↦ ?_⟩
  -- Reduce `t` to `fract t ∈ [0, 1]` and restrict to the slice `{fract t} × closedBall 0 R`.
  have hft : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h := (hL.comp (LipschitzWith.prodMk_left (Int.fract t)).lipschitzOnWith
    fun y hy ↦ Set.mk_mem_prod hft hy).mono hR
  rw [mul_one] at h
  simpa only [Function.comp_def, hHper.apply_fract t] using h

/-- Along a `C^n` path `x`, the linearized Hamiltonian vector fields `S_t = dX_{H_t}(x(t))` of a
jointly `C^(n + 2)` Hamiltonian are `C^n` in `t`. -/
theorem contDiff_fderiv_hamiltonianVectorField_comp (ω : SymplecticForm V) {n : WithTop ℕ∞}
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ (n + 2) (Function.uncurry H)) {x : ℝ → V}
    (hx : ContDiff ℝ n x) :
    ContDiff ℝ n fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) :=
  ContDiff.fderiv (f := fun t ↦ ω.hamiltonianVectorField (H t))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := n + 1)
      (by rwa [add_assoc, one_add_one_eq_two])) hx le_rfl

/-- Along a continuous path `x`, the linearized Hamiltonian vector fields
`S_t = dX_{H_t}(x(t))` of a jointly `C²` Hamiltonian depend continuously on `t`. -/
theorem continuous_fderiv_hamiltonianVectorField_comp (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V} (hx : Continuous x) :
    Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) :=
  (ω.contDiff_fderiv_hamiltonianVectorField_comp (n := 0) (by simpa using hH)
    (contDiff_zero.2 hx)).continuous

/-- Along a continuous path `x`, the linearized Hamiltonian vector fields
`S_t = dX_{H_t}(x(t))` of a jointly `C²` Hamiltonian have a nonnegative bound over a compact set of
times. -/
theorem exists_forall_norm_fderiv_hamiltonianVectorField_comp_le (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V} (hx : Continuous x)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ K, ‖fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (ω.continuous_fderiv_hamiltonianVectorField_comp hH hx).continuousOn
  exact ⟨|B|, abs_nonneg B, fun t ht ↦ (hB t ht).trans (le_abs_self B)⟩

/-- Along a `p`-periodic path `x`, the linearized Hamiltonian vector fields
`S_t = dX_{H_t}(x(t))` of a `p`-periodic time-dependent Hamiltonian `H` are `p`-periodic in `t`. -/
theorem periodic_fderiv_hamiltonianVectorField_comp (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {p : ℝ} (hHp : Function.Periodic H p) {x : ℝ → V} (hxp : Function.Periodic x p) :
    Function.Periodic (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) p :=
  fun t ↦ by simp only [hHp t, hxp t]

/-- An orbit `x' = X_{H_t}(x)` of a jointly `C^(n + 1)` time-dependent Hamiltonian `H` is
`C^(n + 1)`: its right-hand side `X_{H_t}(x)` is jointly `C^n`. -/
theorem contDiff_of_hasDerivAt_hamiltonianVectorField (ω : SymplecticForm V) {n : ℕ∞}
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ (n + 1) (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) : ContDiff ℝ (n + 1) x :=
  contDiff_succ_of_hasDerivAt (X := fun t ↦ ω.hamiltonianVectorField (H t))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := n) (mod_cast hH)) hx

/-- An orbit `x' = X_{H_t}(x)` of a jointly `C¹` time-dependent Hamiltonian `H` is `C¹`. -/
theorem contDiff_one_of_hasDerivAt_hamiltonianVectorField (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ 1 (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) : ContDiff ℝ 1 x := by
  simpa using ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0) (by simpa using hH) hx

/-- Differentiating a Hamiltonian vector field in a parameter direction gives the Hamiltonian
vector field of the actual parameter derivative of the Hamiltonian. -/
theorem fderiv_hamiltonianVectorField_parameter_apply (ω : SymplecticForm V)
    {K : P → V → ℝ} {p : P} {x : V}
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (p, x)) (h : P) :
    fderiv ℝ (fun q ↦ ω.hamiltonianVectorField (K q) x) p h =
      ω.hamiltonianVectorField (fun y ↦ fderiv ℝ (fun q ↦ K q y) p h) x := by
  have hA := hasFDerivAt_spatialFDeriv (𝕜 := ℝ) (F := Function.uncurry K)
    (by simpa using hK)
  have hδ := hasFDerivAt_parameterFDeriv_apply (F := fun w ↦ K w.1 w.2) hK h
  have hX := ω.toBilinForm.toContinuousBilinearMap.inverse.hasFDerivAt.comp p hA
  simp only [Function.comp_def, Function.uncurry_def] at hX
  simp only [hamiltonianVectorField_def]
  rw [hX.fderiv]
  simp only [comp_apply]
  rw [hδ.fderiv]

/-- Along a varying target point, the variation is the spatial linearization plus the
Hamiltonian vector field of the parameter variation. -/
theorem fderiv_hamiltonianVectorField_comp_apply (ω : SymplecticForm V)
    {K : P → V → ℝ} {u : P → V} {p : P}
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (p, u p))
    (hu : DifferentiableAt ℝ u p) (h : P) :
    fderiv ℝ (fun q ↦ ω.hamiltonianVectorField (K q) (u q)) p h =
      fderiv ℝ (ω.hamiltonianVectorField (K p)) (u p) (fderiv ℝ u p h) +
        ω.hamiltonianVectorField (fun y ↦ fderiv ℝ (fun q ↦ K q y) p h) (u p) := by
  have hX := (ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1) hK).differentiableAt
    one_ne_zero
  have hparam := congrArg (fun L : P →L[ℝ] V ↦ L h) (fderiv_slice_left hX)
  simp only [comp_apply, inl_apply] at hparam
  rw [fderiv_comp_graph_apply (f := fun w ↦ ω.hamiltonianVectorField (K w.1) w.2) hu hX,
    ← hparam, ω.fderiv_hamiltonianVectorField_parameter_apply hK, add_comm]

/-- **Uniform convergence of the vector fields of a family.** For Hamiltonians `H_{p,t}` jointly
`C²` in the parameter `p`, the time `t` and the point, the vector fields `X_{H_{p,t}}` and their
derivatives converge to those of `H_{lam,t}` as `p → lam`, uniformly over the pairs `(t, y)` of a
compact set `k`. -/
theorem eventually_forall_norm_hamiltonianVectorField_sub_le (ω : SymplecticForm V)
    {H : P → ℝ → V → ℝ} (hH : ContDiff ℝ 2 fun r : P × ℝ × V ↦ H r.1 r.2.1 r.2.2) (lam : P)
    {k : Set (ℝ × V)} (hk : IsCompact k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in nhds lam, ∀ ty ∈ k,
      ‖ω.hamiltonianVectorField (H p ty.1) ty.2 - ω.hamiltonianVectorField (H lam ty.1) ty.2‖ ≤
          η ∧
        ‖fderiv ℝ (ω.hamiltonianVectorField (H p ty.1)) ty.2 -
            fderiv ℝ (ω.hamiltonianVectorField (H lam ty.1)) ty.2‖ ≤ η := by
  -- The Hamiltonians, as a family over the parameter and the time.
  set G : P × ℝ → V → ℝ := fun r ↦ H r.1 r.2
  have hG : ContDiff ℝ 2 (Function.uncurry G) :=
    hH.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  have hX := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hG
  have hdX := continuous_fderiv_slice_right (f := fun r ↦ ω.hamiltonianVectorField (G r)) hX
  -- The distance `Φ p` to the vector fields of `lam` and their derivatives is jointly continuous,
  -- and vanishes at `lam`, so it converges to zero uniformly on the compact set `k`.
  set Φ : P → ℝ × V → ℝ := fun p ty ↦
    ‖ω.hamiltonianVectorField (G (p, ty.1)) ty.2 - ω.hamiltonianVectorField (G (lam, ty.1)) ty.2‖ +
      ‖fderiv ℝ (ω.hamiltonianVectorField (G (p, ty.1))) ty.2 -
        fderiv ℝ (ω.hamiltonianVectorField (G (lam, ty.1))) ty.2‖
  have hΦ : Continuous (Function.uncurry Φ) := by
    have hπ : Continuous fun r : P × ℝ × V ↦ ((r.1, r.2.1), r.2.2) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    have hπ' : Continuous fun r : P × ℝ × V ↦ ((lam, r.2.1), r.2.2) :=
      (continuous_const.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    exact ((hX.continuous.comp hπ).sub (hX.continuous.comp hπ')).norm.add
      ((hdX.comp hπ).sub (hdX.comp hπ')).norm
  have hunif := hk.tendstoUniformlyOn_of_continuousAt (Φ := Φ) (q := lam)
    fun _ _ ↦ hΦ.continuousAt
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif η hη] with p hp ty hty
  have h := hp ty hty
  simp only [Φ, G, sub_self, norm_zero, add_zero, Real.dist_eq, zero_sub, abs_neg] at h
  rw [abs_of_nonneg (by positivity)] at h
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h.le,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h.le⟩

end TauCeti.SymplecticForm
