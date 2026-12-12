/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.DerivativeDecay
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Prod
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.Topology.Compactness.Normed

/-!
# Exponential decay of all derivatives of families of linear screened solutions

Let `g : P × E → G` be a family of functions of `z ∈ E`, indexed by a parameter `p` in a
finite-dimensional real normed space `P`, solving the linear screened equation

`Δ_z g = V • g + Φ`

outside a ball in `z`, uniformly for `p` in a ball, where `Δ_z` is the Laplacian in `z` at fixed
`p`. Suppose that the potential satisfies `V ≥ a²`, that all joint derivatives of `V` in `(p, z)`
are bounded, that all joint derivatives of the forcing `Φ` and `g` itself are at most a constant
times `exp (-c ‖z‖)`, with `0 < c < a`. Then every joint derivative of `g` is at most a constant
times `exp (-c ‖z‖)`, uniformly over every smaller ball of parameters
(`TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_exp_of_laplacian_eq_smul_add`).

This is the linear counterpart of
`TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_exp_of_laplacian_eq_exp_sub_one`, and the proof
is the same induction on the order. Since `Δ_z` commutes with joint derivatives
(`ContDiff.laplacian_comp_prodMk_iteratedFDeriv`), the derivative `Dⁿ g` of order `n` solves

`Δ_z Dⁿ g = V • Dⁿ g + (Cₙ + Dⁿ Φ)`,

where the commutator `Cₙ = Dⁿ (V • g) - V • Dⁿ g` involves only derivatives of `g` of order below
`n`, multiplied by derivatives of `V`. So once the derivatives of `g` of order at most `n` decay,
the forcing of this equation has a decaying derivative, and the first-order estimate for families
(`TauCeti.exists_forall_norm_fderiv_le_mul_exp_of_laplacian_eq_smul_add`) makes `Dⁿ⁺¹ g` decay.
The rate is not lost along the induction.

In Taubes's plane-vortex theory this applies to the infinitesimal gauge transformations solving the
gauge Laplacian equation `d₀* d₀ u = -Δ u + (|α|² / 4) u = f`, whose potential `|α|² / 4` tends
to the vacuum value `1 / 4`.

## Main results

* `TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_exp_of_laplacian_eq_smul_add`: uniform
  exponential decay of all joint derivatives of a family of solutions of `Δ_z g = V • g + Φ`.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, Chapter 3 (comparison with barriers) and §7.11 (difference quotients).
-/

public section

noncomputable section

namespace TauCeti

open Asymptotics Filter Metric Set Topology InnerProductSpace Laplacian
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

section Commutator

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The commutator `Dᵏ (V • g) - V • Dᵏ g`. It involves only derivatives of `g` of order below `k`
(`isBigO_iteratedFDeriv_smulCommutator`). -/
private def smulCommutator (V : W → ℝ) (g : W → G) (k : ℕ) (x : W) : W [×k]→L[ℝ] G :=
  iteratedFDeriv ℝ k (fun y ↦ V y • g y) x - V x • iteratedFDeriv ℝ k g x

private theorem contDiff_smulCommutator {V : W → ℝ} {g : W → G} (hV : ContDiff ℝ ∞ V)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) : ContDiff ℝ ∞ (smulCommutator V g k) :=
  ((hV.smul hg).iteratedFDeriv_right (by simp)).sub (hV.smul (hg.iteratedFDeriv_right (by simp)))

private theorem smulCommutator_zero (V : W → ℝ) (g : W → G) : smulCommutator V g 0 = 0 := by
  funext x
  ext m
  simp [smulCommutator]

/-- The recursion `Cₖ₊₁ = D Cₖ + D V ⊗ Dᵏ g`, up to the currying isometry. -/
private theorem smulCommutator_succ {V : W → ℝ} {g : W → G} (hV : ContDiff ℝ ∞ V)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    smulCommutator V g (k + 1) = (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) ↦ W) G).symm ∘ fun y ↦ fderiv ℝ (smulCommutator V g k) y +
        (fderiv ℝ V y).smulRight (iteratedFDeriv ℝ k g y) := by
  funext y
  have hdC : DifferentiableAt ℝ (smulCommutator V g k) y :=
    (contDiff_smulCommutator hV hg k).differentiable (by simp) y
  have hdg : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) y :=
    (hg.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by simp) y
  have hdV : DifferentiableAt ℝ V y := hV.differentiable (by simp) y
  -- Differentiate `Dᵏ (V • g) = Cₖ + V • Dᵏ g`.
  have hD : fderiv ℝ (iteratedFDeriv ℝ k fun y ↦ V y • g y) y =
      fderiv ℝ (smulCommutator V g k) y + (V y • fderiv ℝ (iteratedFDeriv ℝ k g) y +
        (fderiv ℝ V y).smulRight (iteratedFDeriv ℝ k g y)) := by
    have hsplit : (iteratedFDeriv ℝ k fun y ↦ V y • g y) =
        fun x ↦ smulCommutator V g k x + V x • iteratedFDeriv ℝ k g x := by
      funext x
      simp [smulCommutator]
    rw [hsplit]
    exact (hdC.hasFDerivAt.add (hdV.hasFDerivAt.smul hdg.hasFDerivAt)).fderiv
  simp only [smulCommutator, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hD, map_add,
    map_smul]
  abel

/-- Along any filter, the commutators `Cₖ` are `O(ρ)` with their derivatives, as long as the
derivatives of `g` of order at most `n` are `O(ρ)` and those of `V` of order at most `n + 1` are
bounded, where `j + k ≤ n + 1`. -/
private theorem isBigO_iteratedFDeriv_smulCommutator {V : W → ℝ} {g : W → G} {l : Filter W}
    {ρ : W → ℝ} (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) {n : ℕ}
    (hgn : ∀ i ≤ n, iteratedFDeriv ℝ i g =O[l] ρ)
    (hVn : ∀ i ≤ n + 1, iteratedFDeriv ℝ i V =O[l] fun _ ↦ (1 : ℝ)) {k j : ℕ}
    (hjk : j + k ≤ n + 1) :
    iteratedFDeriv ℝ j (smulCommutator V g k) =O[l] ρ := by
  induction k generalizing j with
  | zero =>
    rw [smulCommutator_zero, iteratedFDeriv_zero]
    exact isBigO_zero _ _
  | succ k ih =>
    -- The term `D V ⊗ Dᵏ g`.
    have hT := (hV.fderiv_right (m := ∞) le_rfl).isBigO_iteratedFDeriv_smulRight
      (hg.iteratedFDeriv_right (m := ∞) (i := k) le_rfl) (n := j) (mod_cast le_top)
      (fun i hi ↦ (isBigO_of_le _ fun y ↦ norm_iteratedFDeriv_fderiv.le).trans
        (hVn (i + 1) (by omega)))
      (fun i hi ↦ (isBigO_of_le _ fun y ↦ (norm_iteratedFDeriv_iteratedFDeriv g i k y).le).trans
        (hgn (i + k) (by omega)))
    simp only [one_mul] at hT
    have hF : iteratedFDeriv ℝ j (fderiv ℝ (smulCommutator V g k)) =O[l] ρ :=
      (isBigO_of_le _ fun y ↦ norm_iteratedFDeriv_fderiv.le).trans (ih (j := j + 1) (by omega))
    have hsum : iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (smulCommutator V g k) y +
        (fderiv ℝ V y).smulRight (iteratedFDeriv ℝ k g y)) =O[l] ρ := by
      refine (isBigO_of_le _ fun y ↦ (le_of_eq ?_)).trans (hF.add hT)
      rw [fun_iteratedFDeriv_add_apply
        (((contDiff_smulCommutator hV hg k).fderiv_right (m := ∞) le_rfl).contDiffAt.of_le
          (by simp))
        (((hV.fderiv_right (m := ∞) le_rfl).smulRight
          (hg.iteratedFDeriv_right (m := ∞) (i := k) le_rfl)).contDiffAt.of_le (by simp))]
    -- The spaces are given explicitly: unifying them against the instances carried by the
    -- currying isometry otherwise fails.
    have hiso : ∀ (f : W → W →L[ℝ] W [×k]→L[ℝ] G) (y : W),
        ‖iteratedFDeriv ℝ j ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ W)
          G).symm ∘ f) y‖ = ‖iteratedFDeriv ℝ j f y‖ := fun f y ↦
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := W)
        (F := W →L[ℝ] W [×k]→L[ℝ] G) (G := W [×k + 1]→L[ℝ] G) _ f y j
    rw [smulCommutator_succ hV hg k]
    exact (isBigO_of_le _ fun y ↦ (hiso _ y).le).trans hsum

/-- The forcing `Cₙ + Dⁿ Φ` of the equation for `Dⁿ g` has a derivative that is `O(ρ)`, as long
as the derivatives of `g` of order at most `n` and that of `Φ` of order `n + 1` are `O(ρ)` and
those of `V` of order at most `n + 1` are bounded. -/
private theorem isBigO_iteratedFDeriv_one_smulCommutator_add {V : W → ℝ} {g Φ : W → G}
    {l : Filter W} {ρ : W → ℝ} (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (hΦ : ContDiff ℝ ∞ Φ) {n : ℕ} (hgn : ∀ i ≤ n, iteratedFDeriv ℝ i g =O[l] ρ)
    (hVn : ∀ i ≤ n + 1, iteratedFDeriv ℝ i V =O[l] fun _ ↦ (1 : ℝ))
    (hΦn : iteratedFDeriv ℝ (n + 1) Φ =O[l] ρ) :
    iteratedFDeriv ℝ 1 (fun w ↦ smulCommutator V g n w + iteratedFDeriv ℝ n Φ w) =O[l] ρ := by
  refine (isBigO_of_le _ fun y ↦ (le_of_eq ?_)).trans
    ((isBigO_iteratedFDeriv_smulCommutator hV hg hgn hVn (j := 1) (k := n) (by omega)).add
      ((isBigO_of_le _ fun y ↦ (norm_iteratedFDeriv_iteratedFDeriv Φ 1 n y).le).trans
        (by rwa [Nat.add_comm 1 n])))
  rw [fun_iteratedFDeriv_add_apply
    ((contDiff_smulCommutator hV hg n).contDiffAt.of_le (by simp))
    ((hΦ.iteratedFDeriv_right (m := ∞) (i := n) le_rfl).contDiffAt.of_le (by simp))]

end Commutator

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A step `0 < δ ≤ 1` with `s + δ < r`, for `s < r`. -/
private theorem exists_pos_le_one_add_lt {s r : ℝ} (hs : s < r) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ s + δ < r :=
  ⟨min 1 ((r - s) / 2), lt_min one_pos (by linarith), min_le_left _ _,
    by linarith [min_le_right 1 ((r - s) / 2)]⟩

omit [FiniteDimensional ℝ P] in
/-- **The equation for the derivatives of a family.** Where a smooth family solves
`Δ_z g = V • g + Φ` on an open region, its derivative of order `n` solves
`Δ_z Dⁿ g = V • Dⁿ g + (Cₙ + Dⁿ Φ)`, since `Δ_z` commutes with joint derivatives. -/
private theorem laplacian_iteratedFDeriv_eq_of_laplacian_eq_smul_add_prod {g Φ : P × E → G}
    {V : P × E → ℝ} {r₂ R₁ : ℝ} (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V)
    (hΦ : ContDiff ℝ ∞ Φ)
    (heq : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ →
      Δ (fun y ↦ g (w.1, y)) w.2 = V w • g w + Φ w)
    (n : ℕ) {w : P × E} (hw₁ : ‖w.1‖ < r₂) (hw₂ : R₁ < ‖w.2‖) :
    Δ (fun y ↦ iteratedFDeriv ℝ n g (w.1, y)) w.2 =
      V w • iteratedFDeriv ℝ n g w + (smulCommutator V g n w + iteratedFDeriv ℝ n Φ w) := by
  have hloc : (fun w : P × E ↦ Δ (fun y ↦ g (w.1, y)) w.2) =ᶠ[𝓝 w]
      fun w ↦ V w • g w + Φ w := by
    filter_upwards [(isOpen_setOf_norm_fst_lt_and_lt_norm_snd r₂ R₁).mem_nhds ⟨hw₁, hw₂⟩]
      with v hv
    exact heq v hv.1 hv.2
  rw [congrFun ((hg.of_le (by simp)).laplacian_comp_prodMk_iteratedFDeriv (n := n)) w,
    (hloc.iteratedFDeriv ℝ n).eq_of_nhds,
    fun_iteratedFDeriv_add_apply (f := fun w ↦ V w • g w) (g := Φ)
      ((hV.smul hg).contDiffAt.of_le (by simp)) (hΦ.contDiffAt.of_le (by simp))]
  simp only [smulCommutator]
  abel

/-- **The inductive step.** For a smooth family solving `Δ_z g = V • g + Φ` on the region
`‖p‖ < r₂`, `‖z‖ > R₁`, with `V ≥ a²` there, if the derivatives of `g` of order at most `n` are
`O(exp (-c ‖z‖))`, those of `V` of order at most `n + 1` bounded and that of `Φ` of order `n + 1`
is `O(exp (-c ‖z‖))`, uniformly for `‖p‖ ≤ s + δ`, then the derivative of `g` of order `n + 1` is
`O(exp (-c ‖z‖))` uniformly for `‖p‖ ≤ s`. -/
private theorem isBigO_iteratedFDeriv_succ_of_laplacian_eq_smul_add_prod {g Φ : P × E → G}
    {V : P × E → ℝ} {a c r₂ R₁ s δ : ℝ} (hc : 0 < c) (hca : c < a) (hg : ContDiff ℝ ∞ g)
    (hV : ContDiff ℝ ∞ V) (hΦ : ContDiff ℝ ∞ Φ)
    (heq : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ →
      Δ (fun y ↦ g (w.1, y)) w.2 = V w • g w + Φ w)
    (hVa : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → a ^ 2 ≤ V w)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hsδ : s + δ < r₂) {n : ℕ}
    (hgn : ∀ i ≤ n, iteratedFDeriv ℝ i g =O[𝓟 (closedBall (0 : P) (s + δ)) ×ˢ cocompact E]
      fun w ↦ Real.exp (-(c * ‖w.2‖)))
    (hVn : ∀ i ≤ n + 1, iteratedFDeriv ℝ i V
      =O[𝓟 (closedBall (0 : P) (s + δ)) ×ˢ cocompact E] fun _ ↦ (1 : ℝ))
    (hΦn : iteratedFDeriv ℝ (n + 1) Φ =O[𝓟 (closedBall (0 : P) (s + δ)) ×ˢ cocompact E]
      fun w ↦ Real.exp (-(c * ‖w.2‖))) :
    iteratedFDeriv ℝ (n + 1) g =O[𝓟 (closedBall (0 : P) s) ×ˢ cocompact E]
      fun w ↦ Real.exp (-(c * ‖w.2‖)) := by
  -- The forcing `Cₙ + Dⁿ Φ` of the equation for `Dⁿ g` has a decaying derivative.
  set F : P × E → P × E [×n]→L[ℝ] G := fun w ↦ smulCommutator V g n w + iteratedFDeriv ℝ n Φ w
  have hFc : ContDiff ℝ ∞ F :=
    (contDiff_smulCommutator hV hg n).add (hΦ.iteratedFDeriv_right (by simp))
  have hF1 : iteratedFDeriv ℝ 1 F =O[𝓟 (closedBall (0 : P) (s + δ)) ×ˢ cocompact E]
      fun w ↦ Real.exp (-(c * ‖w.2‖)) :=
    isBigO_iteratedFDeriv_one_smulCommutator_add hV hg hΦ hgn hVn hΦn
  -- Explicit bounds on the region `‖p‖ ≤ s + δ`, `‖z‖ ≥ R`.
  obtain ⟨Kg, hKg⟩ := (hgn n le_rfl).bound
  obtain ⟨L, hL⟩ := (hVn 1 (by omega)).bound
  obtain ⟨KΦ, hKΦ⟩ := hF1.bound
  obtain ⟨R₂, hR₂⟩ := eventually_principal_closedBall_prod_cocompact_iff.1
    (hKg.and (hL.and hKΦ))
  set R := max (max R₂ 1) (R₁ + 1)
  have hR : ∀ w : P × E, ‖w.1‖ ≤ s + δ → R ≤ ‖w.2‖ → _ := fun w hw₁ hw₂ ↦
    hR₂ w hw₁ ((le_max_left _ _).trans ((le_max_left _ _).trans hw₂))
  have hreg : ∀ w : P × E, ‖w.1‖ ≤ s + δ → R ≤ ‖w.2‖ → ‖w.1‖ < r₂ ∧ R₁ < ‖w.2‖ :=
    fun w hw₁ hw₂ ↦ ⟨by linarith, by linarith [le_max_right (max R₂ 1) (R₁ + 1)]⟩
  have hρ (w : P × E) : ‖Real.exp (-(c * ‖w.2‖))‖ = Real.exp (-(c * ‖w.2‖)) :=
    Real.norm_of_nonneg (Real.exp_pos _).le
  obtain ⟨K, -, hK⟩ := exists_forall_norm_fderiv_le_mul_exp_of_laplacian_eq_smul_add
    (g := iteratedFDeriv ℝ n g) (V := V) (Φ := F) (r := s) (L := max L 0) (Kg := max Kg 0)
    (KΦ := max KΦ 0) hc hca hδ hδ₁ ((le_max_right _ _).trans (le_max_left _ _))
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (fun w _ _ ↦ (hg.iteratedFDeriv_right (m := 2) (by simp)).contDiffAt)
    (fun w _ _ ↦ hV.differentiable (by simp) w)
    (fun w hw₁ hw₂ ↦ hVa w (hreg w hw₁ hw₂).1 (hreg w hw₁ hw₂).2)
    (fun w hw₁ hw₂ ↦ by
      have := (hR w hw₁ hw₂).2.1
      rw [norm_iteratedFDeriv_one, norm_one, mul_one] at this
      exact this.trans (le_max_left _ _))
    (fun w _ _ ↦ hFc.differentiable (by simp) w)
    (fun w hw₁ hw₂ ↦ by
      have := (hR w hw₁ hw₂).2.2
      rw [norm_iteratedFDeriv_one, hρ] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    (fun w hw₁ hw₂ ↦ laplacian_iteratedFDeriv_eq_of_laplacian_eq_smul_add_prod hg hV hΦ heq n
      (hreg w hw₁ hw₂).1 (hreg w hw₁ hw₂).2)
    (fun w hw₁ hw₂ ↦ by
      have := (hR w hw₁ hw₂).1
      rw [hρ] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  rw [isBigO_iff]
  refine ⟨K, eventually_principal_closedBall_prod_cocompact_iff.2 ⟨R + 1, fun w hw₁ hw₂ ↦ ?_⟩⟩
  rw [← norm_fderiv_iteratedFDeriv, hρ]
  exact hK w hw₁ hw₂

/-- **All derivatives of a smooth family.** For a smooth family solving `Δ_z g = V • g + Φ` on
the region `‖p‖ < r₂`, `‖z‖ > R₁`, with `V ≥ a²` there, if `g` and every derivative of `Φ` are
`O(exp (-c ‖z‖))` and every derivative of `V` is bounded, uniformly for `‖p‖ ≤ s`, every
`s < r₂`, then so are the derivatives of `g` of order at most `n`. -/
private theorem isBigO_iteratedFDeriv_of_laplacian_eq_smul_add_prod {g Φ : P × E → G}
    {V : P × E → ℝ} {a c r₂ R₁ : ℝ} (hc : 0 < c) (hca : c < a) (hg : ContDiff ℝ ∞ g)
    (hV : ContDiff ℝ ∞ V) (hΦ : ContDiff ℝ ∞ Φ)
    (heq : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ →
      Δ (fun y ↦ g (w.1, y)) w.2 = V w • g w + Φ w)
    (hVa : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → a ^ 2 ≤ V w)
    (hVb : ∀ s < r₂, ∀ i, iteratedFDeriv ℝ i V
      =O[𝓟 (closedBall (0 : P) s) ×ˢ cocompact E] fun _ ↦ (1 : ℝ))
    (hΦd : ∀ s < r₂, ∀ i, iteratedFDeriv ℝ i Φ
      =O[𝓟 (closedBall (0 : P) s) ×ˢ cocompact E] fun w ↦ Real.exp (-(c * ‖w.2‖)))
    (hgd : ∀ s < r₂, g =O[𝓟 (closedBall (0 : P) s) ×ˢ cocompact E]
      fun w ↦ Real.exp (-(c * ‖w.2‖))) (n : ℕ) :
    ∀ s < r₂, ∀ i ≤ n, iteratedFDeriv ℝ i g =O[𝓟 (closedBall (0 : P) s) ×ˢ cocompact E]
      fun w ↦ Real.exp (-(c * ‖w.2‖)) := by
  induction n with
  | zero =>
    intro s hs i hi
    obtain rfl : i = 0 := by omega
    exact (isBigO_of_le _ fun y ↦ norm_iteratedFDeriv_zero.le).trans (hgd s hs)
  | succ n ih =>
    intro s hs i hi
    obtain ⟨δ, hδ, hδ₁, hsδ⟩ := exists_pos_le_one_add_lt hs
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact ih s hs i (by omega)
    · exact isBigO_iteratedFDeriv_succ_of_laplacian_eq_smul_add_prod hc hca hg hV hΦ heq hVa hδ
        hδ₁ hsδ (ih (s + δ) hsδ) (fun i _ ↦ hVb (s + δ) hsδ i) (hΦd (s + δ) hsδ (n + 1))

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Families agreeing near `w` have the same Laplacian in `z` at `w`. -/
private theorem laplacian_comp_prodMk_congr {g g' : P × E → G} {w : P × E}
    (h : g' =ᶠ[𝓝 w] g) : Δ (fun y ↦ g' (w.1, y)) w.2 = Δ (fun y ↦ g (w.1, y)) w.2 := by
  have ht : Tendsto (fun y : E ↦ (w.1, y)) (𝓝 w.2) (𝓝 w) := by
    simpa using (continuous_const.prodMk continuous_id).tendsto w.2
  have hnear : (fun y ↦ g' (w.1, y)) =ᶠ[𝓝 w.2] fun y ↦ g (w.1, y) := ht.eventually h
  exact (laplacian_congr_nhds hnear).eq_of_nhds

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Bounds on a region for `φ` give the same bounds, as `O(ρ)` along
`𝓟 (closedBall 0 s) ×ˢ cocompact E`, for a function `φ'` agreeing with `φ` on a smaller region
`‖p‖ < r₂`, `‖z‖ > R₁`, for `s < r₂`. -/
private theorem isBigO_of_forall_eq_of_forall_norm_le {F' : Type*} [Norm F'] {φ φ' : P × E → F'}
    {ρ : P × E → ℝ} (hρ : ∀ w, 0 ≤ ρ w) {s r₂ R₁ K : ℝ} (hs : s < r₂)
    (heq : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → φ' w = φ w)
    (hK : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → ‖φ w‖ ≤ K * ρ w) :
    φ' =O[𝓟 (closedBall (0 : P) s) ×ˢ cocompact E] ρ := by
  refine IsBigO.of_bound K (eventually_principal_closedBall_prod_cocompact_iff.2
    ⟨R₁ + 1, fun w hw₁ hw₂ ↦ ?_⟩)
  have h₁ : ‖w.1‖ < r₂ := by linarith
  have h₂ : R₁ < ‖w.2‖ := by linarith
  rw [heq w h₁ h₂, Real.norm_of_nonneg (hρ w)]
  exact hK w h₁ h₂

omit [FiniteDimensional ℝ P] in
/-- **One constant for finitely many orders.** If the derivatives of `g'` of order at most `n`
are `O(exp (-c ‖z‖))` uniformly for `‖p‖ ≤ r`, and `g'` agrees with `g` near every point of the
region `‖p‖ < r₂`, `‖z‖ > R₁`, with `r < r₂`, then one constant bounds the derivatives of `g` of
order at most `n` for `‖p‖ ≤ r` and `‖z‖` large. -/
private theorem exists_forall_norm_iteratedFDeriv_le_of_isBigO {g g' : P × E → G}
    {c r r₂ R₁ : ℝ} {n : ℕ} (hr₂ : r < r₂)
    (hagree : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → g' =ᶠ[𝓝 w] g)
    (hO : ∀ i ≤ n, iteratedFDeriv ℝ i g' =O[𝓟 (closedBall (0 : P) r) ×ˢ cocompact E]
      fun w ↦ Real.exp (-(c * ‖w.2‖))) :
    ∃ C R, ∀ w : P × E, ‖w.1‖ ≤ r → R ≤ ‖w.2‖ → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j g w‖ ≤ C * Real.exp (-(c * ‖w.2‖)) := by
  obtain ⟨C, hC⟩ := (isBigO_pi (f := fun w (j : Fin (n + 1)) ↦ ‖iteratedFDeriv ℝ j g' w‖).2
    fun j ↦ (hO j (Nat.lt_succ_iff.1 j.isLt)).norm_left).bound
  obtain ⟨R, hR⟩ := eventually_principal_closedBall_prod_cocompact_iff.1 hC
  refine ⟨C, max R (R₁ + 1), fun w hw₁ hw₂ j hj ↦ ?_⟩
  have hw : ‖w.1‖ < r₂ ∧ R₁ < ‖w.2‖ :=
    ⟨by linarith, by linarith [le_max_right R (R₁ + 1)]⟩
  have h := (norm_le_pi_norm (fun j : Fin (n + 1) ↦ ‖iteratedFDeriv ℝ j g' w‖)
    ⟨j, Nat.lt_succ_of_le hj⟩).trans (hR w hw₁ ((le_max_left _ _).trans hw₂))
  rw [((hagree w hw.1 hw.2).iteratedFDeriv ℝ j).eq_of_nhds, norm_norm,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  exact h

/-- **Uniform exponential decay of all derivatives of a family of solutions of
`Δ_z g = V • g + Φ`.** Let `g, Φ : P × E → G` and `V : P × E → ℝ` be families of functions of
`z ∈ E` indexed by a parameter `p` in a finite-dimensional real normed space `P`. Suppose that on
the region `‖p‖ < r₁`, `‖z‖ > R₀` they are smooth and solve `Δ_z g = V • g + Φ`, where `Δ_z` is
the Laplacian in `z` at fixed `p`, with `V ≥ a²`. Suppose also that there every joint derivative of
`V` in `(p, z)` is bounded, every joint derivative of `Φ` and `g` itself are at most constants
times `exp (-c ‖z‖)`, with `0 < c < a`. Then for every `r < r₁` and every order `n` there are `C`
and `R` such that the joint derivatives of `g` of order at most `n` are at most `C exp (-c ‖z‖)`
for `‖p‖ ≤ r` and `‖z‖ ≥ R`. -/
theorem exists_forall_norm_iteratedFDeriv_le_mul_exp_of_laplacian_eq_smul_add
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {g Φ : P × E → G} {V : P × E → ℝ} {a c r r₁ R₀ : ℝ} (hc : 0 < c) (hca : c < a)
    (hr : r < r₁)
    (hg : ∀ w : P × E, ‖w.1‖ < r₁ → R₀ < ‖w.2‖ → ContDiffAt ℝ ∞ g w)
    (hV : ∀ w : P × E, ‖w.1‖ < r₁ → R₀ < ‖w.2‖ → ContDiffAt ℝ ∞ V w)
    (hΦ : ∀ w : P × E, ‖w.1‖ < r₁ → R₀ < ‖w.2‖ → ContDiffAt ℝ ∞ Φ w)
    (heq : ∀ w : P × E, ‖w.1‖ < r₁ → R₀ < ‖w.2‖ →
      Δ (fun y ↦ g (w.1, y)) w.2 = V w • g w + Φ w)
    (hVa : ∀ w : P × E, ‖w.1‖ < r₁ → R₀ < ‖w.2‖ → a ^ 2 ≤ V w)
    (hVb : ∀ i, ∃ B, ∀ w : P × E, ‖w.1‖ < r₁ → R₀ < ‖w.2‖ → ‖iteratedFDeriv ℝ i V w‖ ≤ B)
    (hΦd : ∀ i, ∃ K, ∀ w : P × E, ‖w.1‖ < r₁ → R₀ < ‖w.2‖ →
      ‖iteratedFDeriv ℝ i Φ w‖ ≤ K * Real.exp (-(c * ‖w.2‖)))
    (hgd : ∃ K, ∀ w : P × E, ‖w.1‖ < r₁ → R₀ < ‖w.2‖ → ‖g w‖ ≤ K * Real.exp (-(c * ‖w.2‖)))
    (n : ℕ) :
    ∃ C R, ∀ w : P × E, ‖w.1‖ ≤ r → R ≤ ‖w.2‖ → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j g w‖ ≤ C * Real.exp (-(c * ‖w.2‖)) := by
  -- For `r < 0` there is nothing to prove.
  rcases lt_or_ge r 0 with hr₀ | hr₀
  · exact ⟨0, 0, fun w hw₁ ↦ absurd ((norm_nonneg _).trans hw₁) (not_le.2 hr₀)⟩
  -- Smooth the triple `(g, V, Φ)` away from the edge of the region.
  obtain ⟨T, hT, r₂, R₁, hr₂, hr₂₁, hR₀₁, hagree⟩ :=
    exists_contDiff_forall_eventuallyEq_prod (f := fun w ↦ (g w, V w, Φ w)) hr₀ hr
      fun w hw₁ hw₂ ↦ (hg w hw₁ hw₂).prodMk ((hV w hw₁ hw₂).prodMk (hΦ w hw₁ hw₂))
  set g' : P × E → G := fun w ↦ (T w).1
  set V' : P × E → ℝ := fun w ↦ (T w).2.1
  set Φ' : P × E → G := fun w ↦ (T w).2.2
  have hR₀ : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → ‖w.1‖ < r₁ ∧ R₀ < ‖w.2‖ :=
    fun w hw₁ hw₂ ↦ ⟨by linarith, by linarith⟩
  have hg' : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → g' =ᶠ[𝓝 w] g := fun w hw₁ hw₂ ↦
    (hagree w hw₁ hw₂).mono fun v hv ↦ congrArg Prod.fst hv
  have hV' : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → V' =ᶠ[𝓝 w] V := fun w hw₁ hw₂ ↦
    (hagree w hw₁ hw₂).mono fun v hv ↦ congrArg (fun t ↦ t.2.1) hv
  have hΦ' : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → Φ' =ᶠ[𝓝 w] Φ := fun w hw₁ hw₂ ↦
    (hagree w hw₁ hw₂).mono fun v hv ↦ congrArg (fun t ↦ t.2.2) hv
  -- The smoothed triple solves the equation on the smaller region.
  have heq' : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ →
      Δ (fun y ↦ g' (w.1, y)) w.2 = V' w • g' w + Φ' w := fun w hw₁ hw₂ ↦ by
    rw [laplacian_comp_prodMk_congr (hg' w hw₁ hw₂), (hg' w hw₁ hw₂).eq_of_nhds,
      (hV' w hw₁ hw₂).eq_of_nhds, (hΦ' w hw₁ hw₂).eq_of_nhds]
    exact heq w (hR₀ w hw₁ hw₂).1 (hR₀ w hw₁ hw₂).2
  have hVa' : ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → a ^ 2 ≤ V' w := fun w hw₁ hw₂ ↦ by
    rw [(hV' w hw₁ hw₂).eq_of_nhds]
    exact hVa w (hR₀ w hw₁ hw₂).1 (hR₀ w hw₁ hw₂).2
  -- Bounds on the region, read on the smoothed triple near each of its points.
  have hVb' : ∀ s < r₂, ∀ i, iteratedFDeriv ℝ i V'
      =O[𝓟 (closedBall (0 : P) s) ×ˢ cocompact E] fun _ ↦ (1 : ℝ) := fun s hs i ↦ by
    obtain ⟨B, hB⟩ := hVb i
    exact isBigO_of_forall_eq_of_forall_norm_le (fun _ ↦ zero_le_one) (K := B) hs
      (fun w h₁ h₂ ↦ ((hV' w h₁ h₂).iteratedFDeriv ℝ i).eq_of_nhds)
      fun w h₁ h₂ ↦ by rw [mul_one]; exact hB w (hR₀ w h₁ h₂).1 (hR₀ w h₁ h₂).2
  have hΦd' : ∀ s < r₂, ∀ i, iteratedFDeriv ℝ i Φ'
      =O[𝓟 (closedBall (0 : P) s) ×ˢ cocompact E] fun w ↦ Real.exp (-(c * ‖w.2‖)) :=
    fun s hs i ↦ by
      obtain ⟨K, hK⟩ := hΦd i
      exact isBigO_of_forall_eq_of_forall_norm_le (fun _ ↦ (Real.exp_pos _).le) (K := K) hs
        (fun w h₁ h₂ ↦ ((hΦ' w h₁ h₂).iteratedFDeriv ℝ i).eq_of_nhds)
        fun w h₁ h₂ ↦ hK w (hR₀ w h₁ h₂).1 (hR₀ w h₁ h₂).2
  have hgd' : ∀ s < r₂, g' =O[𝓟 (closedBall (0 : P) s) ×ˢ cocompact E]
      fun w ↦ Real.exp (-(c * ‖w.2‖)) := fun s hs ↦ by
    obtain ⟨K, hK⟩ := hgd
    exact isBigO_of_forall_eq_of_forall_norm_le (fun _ ↦ (Real.exp_pos _).le) (K := K) hs
      (fun w h₁ h₂ ↦ (hg' w h₁ h₂).eq_of_nhds) fun w h₁ h₂ ↦ hK w (hR₀ w h₁ h₂).1 (hR₀ w h₁ h₂).2
  exact exists_forall_norm_iteratedFDeriv_le_of_isBigO hr₂ hg'
    (isBigO_iteratedFDeriv_of_laplacian_eq_smul_add_prod hc hca (hT.comp contDiff_id).fst
      ((hT.comp contDiff_id).snd.fst) ((hT.comp contDiff_id).snd.snd) heq' hVa' hVb' hΦd' hgd'
      n r hr₂)

end Family

end TauCeti
