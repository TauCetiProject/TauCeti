/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables.Bounds
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Regularity.FlatBoundary.HigherOrderEstimate
import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.Flattening
import TauCeti.Analysis.Sobolev.Wkp.Gluing

/-!
# The `H^{m+2}` estimate up to a curved boundary, uniformly in the coefficients

Let `m ≥ 0` and let `Ω` be open, and suppose that near a boundary point `x₀`, in rigid
coordinates, `Ω` is the region above the graph of a `C^{m+2}` function. Let `u ∈ H¹(Ω)` be a weak
solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`, with `F ∈ W^{m,2}(Ω)`, vanishing on `∂Ω` near `x₀`, where
`a` is uniformly elliptic with constants `λ ≤ Λ` near `x₀` and has entries of class `C^{m+1}`
there. Near `x₀`, `u` is `H^{m+2}`
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiff_graph`). This file
proves the estimate that goes with it, with a constant that depends on the coefficient only
through `λ`, `Λ` and a bound `A` on the derivatives of order at most `m + 1` of its entries
(`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph`): there are a
neighbourhood `V` of `x₀` and a constant `C` such that

`‖u‖_{W^{m+2,2}(Ω ∩ V)} ≤ C (‖F‖_{W^{m,2}(Ω)} + ‖u‖_{H¹(Ω)})`

for every such coefficient and solution. On a bounded open set with `C^{m+2}` boundary, these local
estimates and the interior ones glue to the global estimate of Evans, §6.3.2, Theorem 5, again
with one constant for all such coefficients
(`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`): the weak solution
`u ∈ H¹₀(Ω)` of the Dirichlet problem for `-∂ᵢ(aⁱʲ ∂ⱼu) = F` satisfies

`‖u‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`.

The case `m = 0`, for a `C^{1,1}` boundary and Lipschitz coefficients, is
`TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph`.

## The argument

The boundary is flattened by changes of variables `Φ` and `Ψ` of order `m + 2`, as in
`TauCeti.Analysis.PDE.Regularity.CurvedBoundary`. On a half-ball `Ω' = H ∩ B(y₀, r)` of the flat
side, `u ∘ Φ` solves `-∂ᵢ(a'ⁱʲ ∂ⱼ(u ∘ Φ)) = F ∘ Φ`, where `a' = pullbackPrincipal Φ a`.

* **The transformed coefficient.** It is uniformly elliptic with constants determined by `λ`,
  `Λ` and the chart (`TauCeti.PDE.exists_uniformlyEllipticOn_pullbackPrincipal`), and the
  derivatives of order at most `m + 1` of its entries are bounded on `Ω'` by `C₁ A`, with
  `C₁` determined by the chart
  (`TauCeti.PDE.exists_forall_norm_iteratedFDeriv_pullbackPrincipal_apply_le`). The bound on the
  first derivatives makes it Lipschitz on the convex set `Ω'`
  (`TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_of_norm_fderiv_le`).
* **The flat estimate.** These bounds put `a'` in the scope of the local flat estimate
  (`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_halfSpace`) with one ratio `M`
  for all coefficients, so `u ∘ Φ` is bounded in `W^{m+2,2}` near `y₀` by `‖F ∘ Φ‖_{W^{m,2}}` and
  `‖u ∘ Φ‖_{H¹}`.
* **Back to `Ω`.** Precomposition with `Φ` is bounded from `W^{m,2}` and from `H¹`, and
  precomposition with `Ψ` is bounded on `W^{m+2,2}`
  (`TauCeti.PDE.exists_value_eq_value_restrictL_of_push`), with norms fixed by the chart.
* **Interior points.** On a ball `B(x, δ)` with `B(x, 2δ) ⊆ Ω`, the entries of `a` lie in
  `W^{m+1,∞}(B(x, 2δ))` with seminorms at most `A`, and `a` is Lipschitz there, so the scaled
  interior estimate
  (`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_and_seminorm_le_of_thickening`)
  applies with one ratio for all coefficients.
* **Gluing.** Finitely many such neighbourhoods cover the compact closure of `Ω`, and the local
  pieces glue with the sum of their norms as a bound (`TauCeti.Wkp.exists_glue`). Gårding's
  inequality, applied to the equation tested against `u`, bounds `‖u‖_{H¹}` by `‖u‖_{L²}` and
  `‖F‖` (`TauCeti.PDE.UniformlyEllipticOn.norm_le_of_isWeakSolutionDirichlet_of_norm_le`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorem 5.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.13.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace NNReal

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega W : Opens (EuclideanSpace ℝ ι)}

/-- **Bounds for the transformed coefficient, uniformly in the coefficient.** Let `Φ` and `Ψ` be
mutually inverse changes of variables of order `m + 2` between open sets `U'` and `U`, with
Jacobian determinants at least one in absolute value, let `B(y₀, r) ⊆ U'` be mapped by `Φ` into
`W`, and let `s ⊆ B(y₀, r)` be convex and nonempty, mapped by `Φ` into `Ω ∩ W`. Given `λ`, `Λ`
and `A`, there are constants `λ'`, `Λ'`, `M` and `K'` such that for every `a` uniformly elliptic on
`Ω ∩ W` with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `W` whose derivatives of order
at most `m + 1` are bounded by `A` on `Ω ∩ W`, the transformed coefficient `a' = Φ^* a` is
uniformly elliptic on `s` with constants `λ'`, `Λ'`, `K'`-Lipschitz on `s`, with entries of class
`C^{m+1}` on `B(y₀, r)`, and `Λ' ≤ M λ'`, `K' ≤ M λ'` and `‖Dˡ a'ⁱʲ‖ ≤ M λ'` on `s` for
`l ≤ m + 1`. -/
private theorem exists_forall_uniformlyEllipticOn_pullbackPrincipal_and_norm_le [Nonempty ι]
    (m : ℕ) {U' U : Opens (EuclideanSpace ℝ ι)} {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L : ℝ} (hΦ : Wkp.IsChangeOfVariables (m + 2) U' U Φ L 1)
    (hΨ : Wkp.IsChangeOfVariables (m + 2) U U' Ψ L 1)
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y) {y₀ : EuclideanSpace ℝ ι} {r : ℝ}
    (hBU' : ball y₀ r ⊆ (U' : Set (EuclideanSpace ℝ ι))) (hBW : MapsTo Φ (ball y₀ r) W)
    {s : Set (EuclideanSpace ℝ ι)} (hs : Convex ℝ s) (hsB : s ⊆ ball y₀ r) (hsne : s.Nonempty)
    (hsΩ : MapsTo Φ s ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W)) (lam Lam A : ℝ) :
    ∃ lam' Lam' M : ℝ, ∃ K' : ℝ≥0, ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ W,
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      UniformlyEllipticOn s (pullbackPrincipal Φ a) lam' Lam' ∧
      LipschitzOnWith K' (fun x => matrixBilinearForm (pullbackPrincipal Φ a x)) s ∧
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => pullbackPrincipal Φ a x i j) (ball y₀ r)) ∧
      Lam' ≤ M * lam' ∧ (K' : ℝ) ≤ M * lam' ∧
      ∀ i j l, l ≤ m + 1 → ∀ x ∈ s,
        ‖iteratedFDeriv ℝ l (fun y => pullbackPrincipal Φ a y i j) x‖ ≤ M * lam' := by
  have hΦ1 := hΦ.mono (by omega : 1 ≤ m + 2)
  have hΨ1 := hΨ.mono (by omega : 1 ≤ m + 2)
  obtain ⟨lam', Lam', hpull⟩ := exists_uniformlyEllipticOn_pullbackPrincipal hΦ1 hΨ1
    (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) (fun x hx => hBU' (hsB hx)) hsne hsΩ lam Lam
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_iteratedFDeriv_pullbackPrincipal_apply_le ι L L m
  -- `K'` is the Lipschitz constant that the bound `C₁ A` on first derivatives gives, and `M`
  -- bounds `Λ'`, `K'` and `C₁ A` in units of `λ'`.
  set K' : ℝ≥0 := ∑ _i : ι, ∑ _j : ι, (C₁ * A).toNNReal
  refine ⟨lam', Lam', max (Lam' / lam') (max (K' / lam') (C₁ * A / lam')), K',
    fun {a} ha hdiff hA => ?_⟩
  have hlam := (hpull ha).pos
  -- The derivatives of order at most `m + 1` of the transformed entries are at most `C₁ A` on `s`.
  have hd (i j : ι) (l : ℕ) (hl : l ≤ m + 1) (x : EuclideanSpace ℝ ι) (hx : x ∈ s) :
      ‖iteratedFDeriv ℝ l (fun y => pullbackPrincipal Φ a y i j) x‖ ≤ C₁ * A :=
    hC₁ (hΦ.mono (by omega)) hΨ (fun x _ => hΨΦ x) (fun y _ => hΦΨ y)
      (Omega.isOpen.inter W.isOpen) (fun k l' => (hdiff k l').mono inter_subset_right)
      (fun k l' n hn y hy => hA k l' n hn y hy) i j l hl x (hBU' (hsB hx)) (hsΩ hx)
  have hsm (i j : ι) :
      ContDiffOn ℝ (m + 1) (fun x => pullbackPrincipal Φ a x i j) (ball y₀ r) :=
    contDiffOn_pullbackPrincipal_apply hΦ1 hΨ1 (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) hBU' hBW
      ((hΦ.contDiffOn.mono hBU').of_le (by norm_cast; omega)) hΨ.contDiffOn hdiff i j
  refine ⟨hpull ha, lipschitzOnWith_matrixBilinearForm_of_norm_fderiv_le hs
      (fun i j x hx => ((hsm i j).contDiffAt (isOpen_ball.mem_nhds (hsB hx))).differentiableAt
        (by simp))
      (fun i j x hx => by simpa only [norm_iteratedFDeriv_one] using hd i j 1 (by omega) x hx),
    hsm, (div_mul_cancel₀ Lam' hlam.ne').symm.le.trans (by gcongr; exact le_max_left _ _),
    (div_mul_cancel₀ (K' : ℝ) hlam.ne').symm.le.trans
      (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)),
    fun i j l hl x hx => (hd i j l hl x hx).trans
      ((div_mul_cancel₀ (C₁ * A) hlam.ne').symm.le.trans
        (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)))⟩

/-- **The flat side of a straightening chart of order `m + 2`, uniformly in the coefficient.** Let
`Φ` and `Ψ` be mutually inverse continuous changes of variables of order `m + 2` between open sets
`U'` and `U`, with Jacobian determinants at least one in absolute value, let
`H = {c₀ < ⟪x, ν⟫}`, and let `closedBall y₀ r ⊆ U'` meet `H`. Let `Φ` be a change of variables
from `Ω' = H ∩ B(y₀, r)` into `Ω ∩ O`, with inverse `Ψ`, and map `B(y₀, r)` into `O ⊆ W`. Given
`λ`, `Λ` and `A`, there is a constant `C` such that for every `a` as in
`exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph` and every weak solution
`u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)` vanishing on `∂Ω ∩ W`, the restriction
of `u ∘ Φ` to `Ω' ∩ B(y₀, r / 2)` is the value of some `w ∈ W^{m+2,2}(Ω' ∩ B(y₀, r / 2))` with
`‖w‖ ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})`. -/
private theorem exists_value_eq_and_norm_le_of_halfSpace_inter_ball_of_contDiffOn (m : ℕ)
    {U' U O H : Opens (EuclideanSpace ℝ ι)} {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (m + 2) U' U Φ L 1)
    (hΨ : Wkp.IsChangeOfVariables (m + 2) U U' Ψ L 1)
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y) (hΦc : Continuous Φ) (hΨc : Continuous Ψ)
    {ν : EuclideanSpace ℝ ι} (hν : ν ≠ 0) {c₀ : ℝ} (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {y₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hrB : closedBall y₀ r ⊆ (U' : Set (EuclideanSpace ℝ ι)))
    (hne : ((H : Set (EuclideanSpace ℝ ι)) ∩ ball y₀ r).Nonempty) (hΦB : MapsTo Φ (ball y₀ r) O)
    (hΦ' : Wkp.IsChangeOfVariables 1 (H ⊓ ⟨ball y₀ r, isOpen_ball⟩) (Omega ⊓ O) Φ L 1)
    (hΨk : Wkp.IsChangeOfVariables 1 (Omega ⊓ O) (H ⊓ ⟨ball y₀ r, isOpen_ball⟩) Ψ L 1)
    (hOW : (O : Set (EuclideanSpace ℝ ι)) ⊆ W) (lam Lam A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ W,
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
            W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
              fun x => ψ x * W1p.value u x) →
        ∃ w : Wkp mu (H ⊓ ⟨ball y₀ r, isOpen_ball⟩ ⊓ ⟨ball y₀ (r / 2), isOpen_ball⟩) 2 (m + 2),
          Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left
            (hΦ'.w1pCompL ENNReal.ofNat_ne_top (W1p.restrictL inf_le_left u))) ∧
          ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  have : Nonempty ι := not_isEmpty_iff.1 fun _ => hν (by ext i; exact isEmptyElim i)
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball y₀ r, isOpen_ball⟩
  let Ω' : Opens (EuclideanSpace ℝ ι) := H ⊓ B
  let D : Opens (EuclideanSpace ℝ ι) := Omega ⊓ O
  have hBU' : ball y₀ r ⊆ (U' : Set (EuclideanSpace ℝ ι)) := ball_subset_closedBall.trans hrB
  have hΦm : Wkp.IsChangeOfVariables (m + 2) Ω' D Φ L 1 :=
    hΦ.mono_set (fun x hx => hBU' hx.2) hΦ'.mapsTo
  -- Constants for the transformed coefficient on `Ω' ∩ B`, independent of `a`.
  obtain ⟨lam', Lam', M, K', hpull⟩ :=
    exists_forall_uniformlyEllipticOn_pullbackPrincipal_and_norm_le m hΦ hΨ hΨΦ hΦΨ hBU'
      (fun x hx => hOW (hΦB hx))
    (((convex_of_halfSpace hH).inter (convex_ball y₀ r)).inter (convex_ball y₀ r))
    (s := (Ω' : Set (EuclideanSpace ℝ ι)) ∩ B) (fun x hx => hx.2)
    (let ⟨z, hz⟩ := hne; ⟨z, ⟨hz.1, hz.2⟩, hz.2⟩)
    (fun x hx => ⟨(hΦ'.mapsTo hx.1).1, hOW (hΦ'.mapsTo hx.1).2⟩) lam Lam A
  by_cases hlam : 0 < lam'
  swap
  · -- Without admissible constants there is no coefficient to estimate.
    exact ⟨0, le_rfl, fun {_} ha hdiff hA {_ _} _ _ =>
      (hlam (hpull ha hdiff hA).1.pos).elim⟩
  -- The local flat estimate on `Ω' ∩ B(y₀, r / 2)`, with the ratio `M`.
  obtain ⟨C₂, hC₂, hflat⟩ := exists_value_eq_value_restrictL_and_norm_le_of_halfSpace (mu := mu)
    (Omega := Ω') (U := B) (V := ⟨ball y₀ (r / 2), isOpen_ball⟩) hν hH
    (by rw [Opens.coe_inf, inter_assoc]; exact congrArg _ (inter_self _))
    ((isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))) m M
  -- Precomposition with `Φ` from `H¹(Ω ∩ O)` to `H¹(Ω')`, and from `W^{m,2}(Ω)` to `W^{m,2}(Ω')`.
  let Q := hΦ'.w1pCompL (mu := mu) (ENNReal.ofNat_ne_top : (2 : ENNReal) ≠ ⊤)
  let P : Wkp mu Omega 2 m →L[ℝ] Wkp mu Ω' 2 m :=
    (Wkp.compL (hΦm.mono (by omega : m ≤ m + 2))).comp (Wkp.restrictL inf_le_left m)
  refine ⟨C₂ * (‖P‖ / lam' + ‖Q‖), by positivity, fun {a} ha hdiff hA {F u} hu hu0 => ?_⟩
  obtain ⟨hellip, hK', hsm, hLam', hK'M, hd⟩ := hpull ha hdiff hA
  -- `u ∘ Φ` solves `-∂ᵢ(a'ⁱʲ ∂ⱼ(u ∘ Φ)) = P F` on `Ω'` and vanishes on `∂Ω' ∩ B`.
  obtain ⟨w, hw, hwle⟩ := hflat (D := ‖P F‖ / lam') hellip hK' hsm hLam' hK'M
    (fun i j l _ hl x hx => hd i j l hl x hx) (div_mul_cancel₀ _ hlam.ne').symm.le
    (energyFormH1_w1pCompL_restrictL_eq_setIntegral (inf_le_left : D ≤ Omega) hΦm
      (by omega) (by omega) hΨk (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) hu)
    (hΦ'.exists_w1p0_value_ae_eq_mul_value_w1pCompL (U'' := B) ENNReal.ofNat_ne_top
      hΦc.continuousOn hΨc.continuousOn hΨk.mapsTo (fun x _ => hΨΦ x) hΦB
      fun χ hχ hχc hχs => hu0 χ hχ hχc (hχs.trans hOW))
  refine ⟨w, hw, hwle.trans ?_⟩
  have hQ : ‖Q (W1p.restrictL inf_le_left u)‖ ≤ ‖Q‖ * ‖u‖ :=
    (Q.le_opNorm _).trans (by gcongr; exact W1p.norm_restrictL_le _ u)
  have hP : ‖P F‖ / lam' ≤ ‖P‖ / lam' * ‖F‖ := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (P.le_opNorm F) hlam.le
  refine (mul_le_mul_of_nonneg_left ?_ hC₂).trans_eq (mul_assoc _ _ _).symm
  nlinarith [mul_nonneg (div_nonneg (norm_nonneg P) hlam.le) (norm_nonneg u),
    mul_nonneg (norm_nonneg Q) (norm_nonneg F)]

/-- **The local `H^{m+2}` estimate near a straightened boundary portion, uniformly in the
coefficient.** Let `Φ` and `Ψ` be mutually inverse continuous maps which are changes of variables
of order `m + 2` between open sets `U'` and `U`, with Jacobian determinants at least one in absolute
value, such that `Φ` maps the part of `U'` in the half-space `H = {c₀ < ⟪x, ν⟫}` onto `Ω ∩ U`. Let
`y₀ ∈ U'` lie in the closure of `H`, with `Φ y₀ ∈ W`. Given `λ`, `Λ` and `A`, there are an open
neighbourhood `V` of `Φ y₀` and a constant `C` such that for every `a` uniformly elliptic on
`Ω ∩ W` with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `W` whose derivatives of order
at most `m + 1` are bounded by `A` on `Ω ∩ W`, and every weak solution `u ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)` that vanishes on `∂Ω ∩ W`, the restriction of `u` to
`Ω ∩ V` is the value of some `w ∈ W^{m+2,2}(Ω ∩ V)` with `‖w‖ ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})`. -/
private theorem exists_value_eq_value_restrictL_and_norm_le_of_isChangeOfVariables (m : ℕ)
    {U' U : Opens (EuclideanSpace ℝ ι)} {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (m + 2) U' U Φ L 1)
    (hΨ : Wkp.IsChangeOfVariables (m + 2) U U' Ψ L 1)
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y) (hΦc : Continuous Φ)
    (hΨc : Continuous Ψ) {ν : EuclideanSpace ℝ ι} (hν : ν ≠ 0) {c₀ : ℝ}
    (himage : Φ '' ({x | c₀ < ⟪x, ν⟫_ℝ} ∩ U') = (Omega : Set (EuclideanSpace ℝ ι)) ∩ U)
    {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ∈ (U' : Set (EuclideanSpace ℝ ι)))
    (hy₀H : y₀ ∈ closure {x | c₀ < ⟪x, ν⟫_ℝ}) (hy₀W : Φ y₀ ∈ W) (lam Lam A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), Φ y₀ ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
        UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
        (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ W,
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
        ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
              W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
                fun x => ψ x * W1p.value u x) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
            ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  let H : Opens (EuclideanSpace ℝ ι) := ⟨{x | c₀ < ⟪x, ν⟫_ℝ}, isOpen_lt continuous_const
    (continuous_id.inner continuous_const)⟩
  have hΦ1 := hΦ.mono (by omega : 1 ≤ m + 2)
  have hΨ1 := hΨ.mono (by omega : 1 ≤ m + 2)
  -- A ball `B(y₀, r)` meeting `H`, and the chart between the flat domain `H ∩ B(y₀, r)` and the
  -- curved one `Ω ∩ O`, `O = U ∩ Ψ⁻¹ B(y₀, r) ⊆ W`.
  obtain ⟨r, hr, hrB, hne, O, hO, hOW, hΦB, hΦ', hΨk⟩ :=
    exists_ball_and_isChangeOfVariables_inf_ball (H := H) hΦ1 hΨ1 hΨΦ hΦΨ hΦc himage hy₀ hy₀H
      hy₀W
  -- On the flat side, `u ∘ Φ` is `H^{m+2}` near `y₀` with a constant independent of `a`.
  obtain ⟨C₁, hC₁, hflat⟩ := exists_value_eq_and_norm_le_of_halfSpace_inter_ball_of_contDiffOn
    (mu := mu) (W := W) m hΦ hΨ hΨΦ hΦΨ hΦc hΨc hν (H := H) (fun _ => Iff.rfl) hr
    (hrB.trans inter_subset_left) hne hΦB hΦ' hΨk hOW lam Lam A
  -- Precomposition with `Ψ` carries `W^{m+2,2}(Ω' ∩ B(y₀, r / 2))` boundedly to `W^{m+2,2}(Ω ∩ V)`
  -- for a neighbourhood `V` of `Φ y₀`, which does not depend on `a`.
  obtain ⟨V, hV, T, hT⟩ := exists_value_eq_value_restrictL_of_push (mu := mu) (k := m + 2) hΦ1 hΨ1
    (fun _ _ hKU _ _ hAK hmaps =>
      ⟨Wkp.compL (hΨ.mono_set (fun y hy => hKU (hAK hy)) hmaps), Wkp.value_compL_ae _⟩)
    hΨΦ hΦΨ hΨc hy₀ hr (hrB.trans inter_subset_left) hO hΦ' hΨk.mapsTo
  refine ⟨V, hV, ‖T‖ * C₁, by positivity, fun {a} ha hdiff hA {F u} hu hu0 => ?_⟩
  obtain ⟨w, hw, hwle⟩ := hflat ha hdiff hA hu hu0
  refine ⟨T w, hT hw, ?_⟩
  calc ‖T w‖ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
    _ ≤ ‖T‖ * (C₁ * (‖F‖ + ‖u‖)) := by gcongr
    _ = ‖T‖ * C₁ * (‖F‖ + ‖u‖) := by ring

/-- **The local `H^{m+2}` estimate near a `C^{m+2}` boundary portion, uniformly in the
coefficient.** Let `m ≥ 0` and let `Ω` be open, and suppose that in rigid coordinates `e` centred
at `x₀ = e⁻¹ 0`, inside the normal cylinder of half-height `h₀` and radius `r₀`, `Ω` is the region
above the graph of a `C^{m+2}` function `γ` with `γ 0 = 0`. Let `W` be an open neighbourhood of
`x₀`, and fix `λ`, `Λ` and `A`. There are an open neighbourhood `V` of `x₀` and a constant `C`,
depending only on these data, with the following property. Let `a` be uniformly elliptic on
`Ω ∩ W` with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `W` whose derivatives of order
at most `m + 1` are bounded by `A` on `Ω ∩ W`. Let `F ∈ W^{m,2}(Ω)`, and let `u ∈ H¹(Ω)` be a weak
solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`

such that `ψ u ∈ H¹₀(Ω)` for every smooth `ψ` compactly supported in `W`: `u` vanishes on
`∂Ω ∩ W`. Then the restriction of `u` to `Ω ∩ V` is the value of some `w ∈ W^{m+2,2}(Ω ∩ V)` with

`‖w‖_{W^{m+2,2}(Ω ∩ V)} ≤ C (‖F‖_{W^{m,2}(Ω)} + ‖u‖_{H¹(Ω)})`. -/
theorem exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph (m : ℕ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ (m + 2) γ)
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W) (lam Lam A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
        UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
        (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ W,
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
        ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
              W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
                fun x => ψ x * W1p.value u x) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
            ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  -- Flatten the boundary by changes of variables of order `m + 2`: `Φ` maps the flat side `U'`
  -- into `U`, inverse to `Ψ`, and fixes `x₀`.
  obtain ⟨U', U, L, ν, c₀, hΦ, hΨ, hν, himage, hx₀U', hx₀H, hΦx₀⟩ :=
    exists_isChangeOfVariables_halfSpace_of_contDiff_graph (by omega) hh₀ hr₀ hγ0
      (by exact_mod_cast hγ : ContDiff ℝ (m + 2 : ℕ) γ) hgraph
  have h := exists_value_eq_value_restrictL_and_norm_le_of_isChangeOfVariables (mu := mu) (W := W)
    m hΦ hΨ
    (fun x => by simp [-graphFlattening_apply, -graphFlattening_symm_apply])
    (fun y => by simp [-graphFlattening_apply, -graphFlattening_symm_apply])
    (e.symm.continuous.comp ((graphFlattening γ _).symm.continuous.comp e.continuous))
    (e.symm.continuous.comp ((graphFlattening γ _).continuous.comp e.continuous)) hν himage
    hx₀U' hx₀H (by rwa [hΦx₀]) lam Lam A
  rwa [hΦx₀] at h

/-! ### The global estimate -/

omit [DecidableEq ι] in
/-- Scaled seminorm bounds `δ ^ l |U|_l ≤ X` for every `l ≤ k` bound the norm of
`U ∈ W^{k,2}(V)` by `(k + 1) max(1, δ⁻¹) ^ k X`. -/
private theorem norm_le_of_forall_pow_mul_seminorm_le {V : Opens (EuclideanSpace ℝ ι)} {k : ℕ}
    (U : Wkp mu V 2 k) {δ X : ℝ} (hδ : 0 < δ)
    (h : ∀ l (hl : l ≤ k), δ ^ l * Wkp.seminorm k l hl U ≤ X) :
    ‖U‖ ≤ (k + 1) * max 1 δ⁻¹ ^ k * X := by
  calc ‖U‖ ≤ ∑ j : Fin (k + 1), Wkp.seminorm k j j.is_le U := Wkp.norm_le_sum_seminorm k U
    _ ≤ ∑ _j : Fin (k + 1), max 1 δ⁻¹ ^ k * X := Finset.sum_le_sum fun j _ => ?_
    _ = (k + 1) * max 1 δ⁻¹ ^ k * X := by simp; ring
  have hj := h j j.is_le
  calc
    _ = δ⁻¹ ^ (j : ℕ) * (δ ^ (j : ℕ) * Wkp.seminorm k j j.is_le U) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
    _ ≤ max 1 δ⁻¹ ^ k * X := mul_le_mul
        ((pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 j.is_lt))) hj
        (mul_nonneg (by positivity) (apply_nonneg _ _)) (by positivity)

omit [DecidableEq ι] in
/-- A coefficient field whose entries are `C^{m+1}` on `Ω`, with derivatives of order at most
`m + 1` bounded by `A` there, has entries in `W^{m+1,∞}(B)` with seminorms at most `max A 0` on a
ball `B ⊆ Ω`, and is Lipschitz on `B` with a constant determined by `A`. -/
private theorem exists_wkp_top_and_lipschitzOnWith_of_ball (m : ℕ) {x : EuclideanSpace ℝ ι}
    {ρ A : ℝ} (hBρ : ball x ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hdiff : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega)
    (hA : ∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) :
    (∃ Aij : ι → ι → Wkp mu ⟨ball x ρ, isOpen_ball⟩ ⊤ (m + 1),
      (∀ i j, (Wkp.value (m + 1) (Aij i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (ball x ρ)]
        fun y => a y i j) ∧
      ∀ i j l (hl : l ≤ m + 1), Wkp.seminorm (m + 1) l hl (Aij i j) ≤ max A 0) ∧
    LipschitzOnWith (∑ _i : ι, ∑ _j : ι, A.toNNReal) (fun y => matrixBilinearForm (a y))
      (ball x ρ) := by
  choose Aij hAij hAs using fun i j => Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn
    (mu := mu) (Omega := ⟨ball x ρ, isOpen_ball⟩) (m + 1) ((hdiff i j).mono hBρ)
    (R := fun _ => max A 0) (fun _ _ => le_max_right _ _)
    fun l hl y hy => (hA i j l hl y (hBρ hy)).trans (le_max_left _ _)
  exact ⟨⟨Aij, hAij, hAs⟩, lipschitzOnWith_matrixBilinearForm_of_norm_fderiv_le (convex_ball x ρ)
    (fun i j y hy => ((hdiff i j).contDiffAt (Omega.isOpen.mem_nhds (hBρ hy))).differentiableAt
      (by simp))
    fun i j y hy => by simpa only [norm_iteratedFDeriv_one] using hA i j 1 (by omega) y (hBρ hy)⟩

/-- **The interior estimate on a ball, uniformly in the coefficient.** Let `B(x, 2δ) ⊆ Ω`. There
is a constant `C` such that for every `a` uniformly elliptic on `Ω` with constants `λ`, `Λ`, with
entries of class `C^{m+1}` on `Ω` whose derivatives of order at most `m + 1` are bounded by `A`
there, and every weak solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)`, the
function `u` is almost everywhere on `B(x, δ)` the value of some `U ∈ W^{m+2,2}(B(x, δ))` with
`δ ^ l |U|_l ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})` for every `l ≤ m + 2`. -/
private theorem exists_value_ae_eq_and_seminorm_le_of_ball (m : ℕ) {x : EuclideanSpace ℝ ι}
    {δ : ℝ} (hδ : 0 < δ) (hBΩ : ball x (2 * δ) ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (lam Lam A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ U : Wkp mu ⟨ball x δ, isOpen_ball⟩ 2 (m + 2),
          (Wkp.value (m + 2) U : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (ball x δ)]
            W1p.value u ∧
          ∀ l (hl : l ≤ m + 2), δ ^ l * Wkp.seminorm (m + 2) l hl U ≤ C * (‖F‖ + ‖u‖) := by
  let Bρ : Opens (EuclideanSpace ℝ ι) := ⟨ball x (2 * δ), isOpen_ball⟩
  have hBρ : Bρ ≤ Omega := hBΩ
  have hthick : thickening δ (ball x δ) ⊆ (Bρ : Set (EuclideanSpace ℝ ι)) :=
    (thickening_ball x δ δ).trans (ball_subset_ball (by linarith))
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, le_rfl, fun {_} ha _ _ {_ _} _ => (hlam.not_gt ha.pos).elim⟩
  set K : ℝ≥0 := ∑ _i : ι, ∑ _j : ι, A.toNNReal
  set N : ℝ := max 1 δ ^ (m + 2)
  obtain ⟨C₀, hC₀, hint⟩ :=
    UniformlyEllipticOn.exists_value_eq_value_restrictL_and_seminorm_le_of_thickening (ι := ι) m
      ((|Lam| + δ * K + N * max A 0) / lam)
  have hM : (|Lam| + δ * K + N * max A 0) / lam * lam = |Lam| + δ * K + N * max A 0 :=
    div_mul_cancel₀ _ hlam.ne'
  have hN (l : ℕ) (hl : l ≤ m + 2) : δ ^ l ≤ N :=
    (pow_le_pow_left₀ hδ.le (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hl)
  have hN0 : 0 ≤ N := by positivity
  refine ⟨C₀ * max (N / lam) 1, by positivity, fun {a} ha hdiff hA {F u} hu => ?_⟩
  obtain ⟨⟨Aij, hAij, hAs⟩, hK⟩ := exists_wkp_top_and_lipschitzOnWith_of_ball (mu := mu) m hBΩ
    hdiff hA
  obtain ⟨U, hU, hUle⟩ := hint mu (Omega := Bρ) (V := ⟨ball x δ, isOpen_ball⟩) (b := 0) (c := 0)
    (D := N * ‖F‖ / lam) (F := Wkp.restrictL hBρ m F) (u := W1p.restrictL hBρ u) Aij 0 0 hδ
    hthick (ha.mono_set hBρ) hK hAij
    (fun i => (Wkp.value_zero_ae m).trans (ae_of_all _ fun _ => by simp))
    ((Wkp.value_zero_ae m).trans (ae_of_all _ fun _ => by simp))
    (by rw [hM]; linarith [le_abs_self Lam, mul_nonneg hδ.le K.coe_nonneg,
      mul_nonneg hN0 (le_max_right A 0)])
    (by rw [hM]; linarith [abs_nonneg Lam, mul_nonneg hN0 (le_max_right A 0)])
    (fun i j l hl _ => by
      rw [hM]; nlinarith [abs_nonneg Lam, mul_nonneg hδ.le K.coe_nonneg,
        mul_le_mul (hN l (by omega)) (hAs i j l hl) (apply_nonneg _ (Aij i j)) hN0])
    (fun i l hl => by simp only [Pi.zero_apply, map_zero, mul_zero]; positivity)
    (fun l hl => by simp only [map_zero, mul_zero]; positivity)
    (fun l hl => by
      rw [div_mul_cancel₀ _ hlam.ne']
      exact mul_le_mul (hN (l + 2) (by omega)) ((Wkp.seminorm_le_norm hl _).trans
        (Wkp.norm_restrictL_le _ _ F)) (apply_nonneg _ _) (by positivity))
    fun v => (energyFormH1_restrictL_eq_setIntegral hBρ hu v).trans (integral_congr_ae (by
      filter_upwards [Wkp.value_restrictL_ae hBρ m F] with y hy
      rw [hy]))
  refine ⟨U, ?_, fun l hl => (hUle l hl).trans (mul_le_mul_of_nonneg_left ?_ hC₀ |>.trans_eq
    (mul_assoc _ _ _).symm)⟩
  · rw [hU]
    exact (W1p.value_restrictL_ae _ _).trans (ae_restrict_of_ae_restrict_of_subset
      ((self_subset_thickening hδ _).trans hthick) (W1p.value_restrictL_ae hBρ u))
  have h₁ : N * ‖F‖ / lam ≤ max (N / lam) 1 * ‖F‖ := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h₂ : ‖W1p.value (W1p.restrictL hBρ u)‖ ≤ max (N / lam) 1 * ‖u‖ :=
    ((W1p.norm_value_le _).trans (W1p.norm_restrictL_le _ u)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  linarith

/-- **The interior piece of the global `H^{m+2}` estimate.** For `x ∈ Ω` there are a ball `V`
about `x` and a constant `C` such that for every `a` uniformly elliptic on `Ω` with constants
`λ`, `Λ`, with entries of class `C^{m+1}` on `Ω` whose derivatives of order at most `m + 1` are
bounded by `A` there, and every weak solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with
`F ∈ W^{m,2}(Ω)`, the restriction of `u` to `Ω ∩ V` is the value of some
`w ∈ W^{m+2,2}(Ω ∩ V)` with `‖w‖ ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})`. -/
private theorem exists_value_eq_value_restrictL_and_norm_le_of_mem (m : ℕ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))) (lam Lam A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
        (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
        ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
            ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  -- A ball `B(x, δ)` with `B(x, 2δ) ⊆ Ω`.
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen x hx
  obtain ⟨C, hC, hest⟩ := exists_value_ae_eq_and_seminorm_le_of_ball (mu := mu) m
    (half_pos hρ) (by rwa [mul_div_cancel₀ _ two_ne_zero]) lam Lam A
  refine ⟨⟨ball x (ρ / 2), isOpen_ball⟩, mem_ball_self (half_pos hρ),
    (m + 3) * max 1 (ρ / 2)⁻¹ ^ (m + 2) * C, by positivity, fun {a} ha hdiff hA {F u} hu => ?_⟩
  obtain ⟨U, hU, hUle⟩ := hest ha hdiff hA hu
  refine ⟨Wkp.restrictL inf_le_right (m + 2) U, Lp.ext ?_, ?_⟩
  · filter_upwards [Wkp.value_restrictL_ae inf_le_right (m + 2) U,
      W1p.value_restrictL_ae inf_le_left u, ae_restrict_of_ae_restrict_of_subset
        inter_subset_right hU] with y h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  refine (Wkp.norm_restrictL_le _ _ U).trans
    ((norm_le_of_forall_pow_mul_seminorm_le U (half_pos hρ) hUle).trans_eq ?_)
  push_cast
  ring

/-- **The local pieces of the global `H^{m+2}` estimate.** Let `Ω` have `C^{m+2}` boundary,
described as in `exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`, and let `W` be
open with `closure Ω ⊆ W`. Every point `x` of `closure Ω` has an open neighbourhood `V` with a
constant `C` such that for every `a` uniformly elliptic on `Ω` with constants `λ`, `Λ`, with
entries of class `C^{m+1}` on `W` whose derivatives of order at most `m + 1` are bounded by `A` on
`Ω`, and every weak solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)`, the
restriction of `u` to `Ω ∩ V` is the value of some `w ∈ W^{m+2,2}(Ω ∩ V)` with
`‖w‖ ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})`. -/
private theorem exists_value_eq_value_restrictL_and_norm_le_of_mem_closure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ ι))) (lam Lam A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
        (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
        ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
            ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  have hΩW : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W := subset_closure.trans hW
  by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
  · obtain ⟨V, hxV, C, hC, hest⟩ :=
      exists_value_eq_value_restrictL_and_norm_le_of_mem (mu := mu) m hxΩ lam Lam A
    exact ⟨V, hxV, C, hC, fun {_} ha hdiff hA {_ _} _ hu =>
      hest ha (fun i j => (hdiff i j).mono hΩW) hA hu⟩
  -- Boundary points, by flattening the boundary; `u ∈ H¹₀(Ω)` vanishes on all of `∂Ω`.
  obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hgraph⟩ :=
    hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
  have hx₀ : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
  obtain ⟨V, hV, C, hC, hest⟩ := exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph
    (mu := mu) (W := W) m hh₀ hr₀ hγ0 hγ hgraph (hx₀ ▸ hW hx) lam Lam A
  exact ⟨V, hx₀ ▸ hV, C, hC, fun {_} ha hdiff hA {_ _} hu0 hu =>
    hest (ha.mono_set inter_subset_left) hdiff (fun i j l hl y hy => hA i j l hl y hy.1) hu
      fun ψ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu0⟩

/-- **The global `H^{m+2}` estimate in terms of the `H¹` norm.** Under the hypotheses of
`exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`, one constant `C` gives
`‖w‖ ≤ C (‖F‖ + ‖u‖_{H¹})`: finitely many of the neighbourhoods of
`exists_value_eq_value_restrictL_and_norm_le_of_mem_closure` cover the compact closure of `Ω`,
and the local pieces glue with the sum of their norms as a bound. -/
private theorem exists_value_eq_value_and_norm_le_of_contDiff_graph {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) (lam Lam A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  choose V hxV C hC hest using fun x (hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ ι))) =>
    exists_value_eq_value_restrictL_and_norm_le_of_mem_closure (mu := mu) m hbdry hW hx lam Lam A
  -- Finitely many of the neighbourhoods cover the compact set `closure Ω`.
  obtain ⟨t, ht⟩ := hΩ.isCompact_closure.elim_nhds_subcover' (fun x hx => (V x hx : Set _))
    fun x hx => (V x hx).isOpen.mem_nhds (hxV x hx)
  have hcov : Omega ≤ ⨆ i : t, Omega ⊓ V i.val.val i.val.property := fun y hy => by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    exact Opens.mem_iSup.2 ⟨⟨x, hxt⟩, Opens.mem_inf.2 ⟨hy, hyx⟩⟩
  refine ⟨∑ i : t, C i.val.val i.val.property, Finset.sum_nonneg fun i _ => hC _ _,
    fun {a} ha hdiff hA {F u} hu0 hu => ?_⟩
  -- The local pieces, glued along the finite cover.
  choose w hwv hwn using fun i : t => hest _ i.val.property ha hdiff hA hu0 hu
  obtain ⟨v, hv, -, hvn⟩ := Wkp.exists_glue (fun _ => inf_le_left) hcov (m + 2) w
    (u := W1p.value u) fun i => by
      rw [hwv i]
      exact W1p.value_restrictL_ae inf_le_left u
  refine ⟨v, Lp.ext hv, hvn.trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hwn i

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary, uniformly in the coefficients**
(Evans, §6.3.2, Theorem 5). Let `m ≥ 0` and let `Ω` be a bounded open set with `C^{m+2}`
boundary: at every boundary point `x`, in rigid coordinates `e` with `e x = 0`, inside a normal
cylinder, `Ω` is the region above the graph of a `C^{m+2}` function `γ` with `γ 0 = 0`. Let `W` be
open with `closure Ω ⊆ W`, and fix `λ`, `Λ` and `A`. There is a constant `C`, depending only on
`Ω`, `W`, `m` and these numbers, with the following property. Let `a` be uniformly elliptic on `Ω`
with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `W` whose derivatives of order at
most `m + 1` are bounded by `A` on `Ω`. Then every weak solution `u ∈ H¹₀(Ω)` of the Dirichlet
problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

is the value of some `w ∈ W^{m+2,2}(Ω)` with

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`.

The case `m = 0` with a `C^{1,1}` boundary, Lipschitz `a` and lower-order terms is
`TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph`. -/
theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) (lam Lam A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_value_eq_value_and_norm_le_of_contDiff_graph (mu := mu) hΩ m hbdry hW lam Lam A
  by_cases hlam : 0 < lam
  swap
  · exact ⟨0, le_rfl, fun {_} ha _ _ {_ _} _ _ => (hlam ha.pos).elim⟩
  refine ⟨C * (2 + 2 / lam), by positivity, fun {a} ha hdiff hA {F u} hu0 hu => ?_⟩
  obtain ⟨w, hw, hwle⟩ := hC ha hdiff hA hu0 hu
  refine ⟨w, hw, hwle.trans ?_⟩
  -- Gårding's inequality and the equation tested against `u` itself bound `‖u‖_{H¹}`.
  have hu_le := ha.norm_le_of_isWeakSolutionDirichlet_of_norm_le (u := ⟨u, hu0⟩) (beta := 0)
    (gamma := 0) ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (hdiff i j).continuousOn.mono (subset_closure.trans hW)).aestronglyMeasurable
        Omega.isOpen.measurableSet)
    aestronglyMeasurable_zero aestronglyMeasurable_zero (ae_of_all _ fun _ => by simp)
    (ae_of_all _ fun _ => by simp) ((isWeakSolutionDirichlet_iff _ _).2 hu)
  have h2 : 0 ≤ 2 / lam := by positivity
  have hu' : ‖u‖ ≤ 2 / lam * ‖F‖ + ‖W1p.value u‖ := by
    refine (hu_le.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (Wkp.norm_value_le m F) _) h2)).trans_eq ?_
    field_simp
    ring
  nlinarith [norm_nonneg (W1p.value u), norm_nonneg F, mul_nonneg hC0 (norm_nonneg F),
    mul_nonneg hC0 (norm_nonneg (W1p.value u)), mul_nonneg (mul_nonneg hC0 h2) (norm_nonneg F),
    mul_nonneg (mul_nonneg hC0 h2) (norm_nonneg (W1p.value u)), mul_le_mul_of_nonneg_left hu' hC0]

end TauCeti.PDE
