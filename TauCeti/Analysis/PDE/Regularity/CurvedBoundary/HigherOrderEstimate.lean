/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables.Bounds
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Regularity.FlatBoundary.HigherOrderEstimate
import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
import TauCeti.Analysis.Sobolev.LipschitzDomain.Flattening
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.Seminorm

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
(`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`): if moreover the
drift `b` and the mass `c` are of class `Cᵐ` with derivatives of order at most `m` bounded by `B`,
the weak solution `u ∈ H¹₀(Ω)` of the Dirichlet problem for
`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` satisfies

`‖u‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`,

with `C` depending only on `Ω`, an open set `W ⊇ closure Ω` on which the entries of `a` are
`C^{m+1}`, `m`, `λ`, `Λ`, `A` and `B`.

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
  (`TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_of_contDiffOn_of_norm_iteratedFDeriv_one_le`).
* **The flat estimate.** These bounds put `a'` in the scope of the local flat estimate
  (`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_halfSpace`) with one ratio `M`
  for all coefficients, so `u ∘ Φ` is bounded in `W^{m+2,2}` near `y₀` by `‖F ∘ Φ‖_{W^{m,2}}` and
  `‖u ∘ Φ‖_{H¹}`.
* **Back to `Ω`.** Precomposition with `Φ` is bounded from `W^{m,2}` and from `H¹`, and
  precomposition with `Ψ` is bounded on `W^{m+2,2}`
  (`TauCeti.PDE.exists_value_eq_value_restrictL_of_push`), with norms fixed by the chart.
* **Interior points.** Near a point of `Ω` the interior estimate holds with a constant that depends
  on the coefficient only through `λ`, `Λ` and `A`
  (`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mem`).
* **Gluing.** Finitely many such neighbourhoods cover the compact closure of `Ω`, and the local
  pieces glue with the sum of their constants as a constant
  (`TauCeti.Wkp.exists_forall_exists_value_ae_eq_and_norm_le_of_isCompact`). Gårding's
  inequality, applied to the equation tested against `u`, bounds `‖u‖_{H¹}` by `‖u‖_{L²}` and
  `‖F‖` (`TauCeti.PDE.UniformlyEllipticOn.norm_le_of_isWeakSolutionDirichlet_of_norm_le`), and
  `TauCeti.PDE.le_mul_add_of_le_mul_add_of_le_div_mul` combines the two bounds.
* **Lower-order terms.** They are moved to the right-hand side by induction on `m`. Once `u` is
  bounded in `W^{m+1,2}(Ω)` by `‖u‖_{L²}` and `‖F‖` (for `m = 0` by Gårding's inequality, and
  otherwise by the estimate one order lower), the forcing `G = F - ⟨b, ∇u⟩ - c u` of the principal
  equation lies in `W^{m,2}(Ω)` with a norm bound that sees `b` and `c` only through `B`
  (`TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_and_seminorm_le_of_wkp_top`), and the
  estimate for the principal equation applies to `G`.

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
  refine ⟨hpull ha,
    lipschitzOnWith_matrixBilinearForm_of_contDiffOn_of_norm_iteratedFDeriv_one_le hs isOpen_ball
      hsB (by simp) hsm fun i j x hx => hd i j 1 (by omega) x hx,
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
  calc _ ≤ ‖P‖ / lam' * ‖F‖ + ‖Q‖ * ‖u‖ := add_le_add hP hQ
    _ = (‖P‖ / lam' + ‖Q‖) * (‖F‖ + ‖u‖) - (‖P‖ / lam' * ‖u‖ + ‖Q‖ * ‖F‖) := by ring
    _ ≤ (‖P‖ / lam' + ‖Q‖) * (‖F‖ + ‖u‖) := sub_le_self _ (by positivity)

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
  choose V hxV C _ hest using fun x (hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ ι))) =>
    exists_value_eq_value_restrictL_and_norm_le_of_mem_closure (mu := mu) m hbdry hW hx lam Lam A
  -- The local pieces glue along a finite subcover of the compact set `closure Ω`.
  obtain ⟨C', hC'⟩ := Wkp.exists_forall_exists_value_ae_eq_and_norm_le_of_isCompact (mu := mu)
    (p := 2) hΩ.isCompact_closure subset_closure (m + 2) hxV C
  refine ⟨max C' 0, le_max_right _ _, fun {a} ha hdiff hA {F u} hu0 hu => ?_⟩
  obtain ⟨v, hv, hvn⟩ := hC' (W1p.value u) (‖F‖ + ‖u‖) fun x hx => by
    obtain ⟨w, hwv, hwn⟩ := hest x hx ha hdiff hA hu0 hu
    exact ⟨w, by rw [hwv]; exact W1p.value_restrictL_ae inf_le_left u, hwn⟩
  exact ⟨v, Lp.ext hv, hvn.trans (by gcongr; exact le_max_left _ _)⟩

/-- **The global `H^{m+2}` estimate for the principal equation.** Under the hypotheses of
`exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph` with `b = 0` and `c = 0`, one
constant `C` gives `‖w‖ ≤ C (‖u‖_{L²(Ω)} + ‖F‖)`: Gårding's inequality, applied to the equation
tested against `u`, replaces `‖u‖_{H¹}` by `‖u‖_{L²}` and `‖F‖` in the bound of
`exists_value_eq_value_and_norm_le_of_contDiff_graph`. -/
private theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_principal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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
  set κ : ℝ := lam / 2 + |0| + 0 ^ 2 / (2 * lam)
  refine ⟨C * (1 + 2 / lam + 2 * κ / lam), by positivity,
    fun {a} ha hdiff hA {F u} hu0 hu => ?_⟩
  obtain ⟨w, hw, hwle⟩ := hC ha hdiff hA hu0 hu
  refine ⟨w, hw, ?_⟩
  -- Gårding's inequality and the equation tested against `u` itself bound `‖u‖_{H¹}`.
  have hu_le : ‖u‖ ≤ 2 / lam * (‖Wkp.value m F‖ + κ * ‖W1p.value u‖) :=
    ha.norm_le_of_isWeakSolutionDirichlet_of_norm_le (u := ⟨u, hu0⟩) (beta := 0)
      (gamma := 0) ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        (hdiff i j).continuousOn.mono (subset_closure.trans hW)).aestronglyMeasurable
          Omega.isOpen.measurableSet)
      aestronglyMeasurable_zero aestronglyMeasurable_zero (ae_of_all _ fun _ => by simp)
      (ae_of_all _ fun _ => by simp) ((isWeakSolutionDirichlet_iff _ _).2 hu)
  exact le_mul_add_of_le_mul_add_of_le_div_mul hC0 hlam (by positivity) (norm_nonneg F)
    (norm_nonneg _) (hwle.trans_eq (by rw [add_comm]))
    (hu_le.trans (by gcongr; exact Wkp.norm_value_le m F))

omit [DecidableEq ι] in
/-- **The forcing of the principal equation, with its norm.** Fix the order `m` and a bound `B`.
There is a constant `K`, depending only on the dimension, `m` and `B`, with the following property.
Let the principal energy density of `a` be essentially bounded on `Ω`, let the drift `b` and the
mass `c` be of class `Cᵐ` on `Ω` with derivatives of order at most `m` bounded by `B` there, let
`F ∈ W^{m,2}(Ω)`, and let `u`, the value of `w ∈ W^{m+1,2}(Ω)`, be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`. Then `u` is a weak solution of the principal equation
`-∂ᵢ(aⁱʲ ∂ⱼu) = G` for some `G ∈ W^{m,2}(Ω)` with `‖G‖ ≤ (m + 1) ‖F‖ + K ‖w‖`. -/
private theorem exists_forcing_energyFormH1_principal_eq_and_norm_le (m : ℕ) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2} (w : Wkp mu Omega 2 (m + 1)),
      MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) →
      ContDiffOn ℝ m b Omega → ContDiffOn ℝ m c Omega →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l b x‖ ≤ B) →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l c x‖ ≤ B) →
      Wkp.value (m + 1) w = W1p.value u →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∃ G : Wkp mu Omega 2 m, (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value m G x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
        ‖G‖ ≤ (m + 1) * ‖F‖ + K * ‖w‖ := by
  set B' : ℝ := max B 0
  refine ⟨∑ j : Fin (m + 1), (Fintype.card ι : ℝ) ^ (j : ℕ) *
    ∑ l ∈ Finset.range (j + 1), ((j : ℕ).choose l : ℝ) * ((Fintype.card ι : ℝ) * B' + B'),
    by positivity, fun {a b c F u} w ha hb hc hbB hcB hw hu => ?_⟩
  -- The coordinates of `b` and the mass `c` lie in `W^{m,∞}(Ω)`, with seminorms at most `B'`: a
  -- coordinate projection has norm at most one, so it does not increase derivatives.
  have hproj (i : ι) : ‖(EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      rw [one_mul]
      exact PiLp.norm_apply_le y i
  choose Bf hBf hBs using fun i : ι => Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn
    (mu := mu) (Omega := Omega) m (f := fun y => b y i)
    ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.comp_contDiffOn hb)
    (R := fun _ => B') (fun _ _ => le_max_right _ _) fun l hl x hx =>
      (((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
        (hb.contDiffAt (Omega.isOpen.mem_nhds hx)) (by exact_mod_cast hl)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hproj i))).trans
        ((hbB l hl x hx).trans (le_max_left _ _))
  obtain ⟨Cf, hCf, hCs⟩ := Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn (mu := mu)
    (Omega := Omega) m hc (R := fun _ => B') (fun _ _ => le_max_right _ _)
    fun l hl x hx => (hcB l hl x hx).trans (le_max_left _ _)
  obtain ⟨G, hG, hGs⟩ := exists_wkp_forcing_energyFormH1_principal_eq_and_seminorm_le_of_wkp_top
    ha m Bf hBf Cf hCf w hw hu (β := fun _ => B') (γ := fun _ => B') (η := fun _ => ‖w‖) hBs hCs
    fun l hl => Wkp.seminorm_le_norm hl w
  -- The norm is at most the sum of the seminorms, each bounded by the Leibniz estimate.
  refine ⟨G, hG, ?_⟩
  calc ‖G‖ ≤ ∑ j : Fin (m + 1), Wkp.seminorm m j j.is_le G := Wkp.norm_le_sum_seminorm m G
    _ ≤ ∑ j : Fin (m + 1), (‖F‖ + (Fintype.card ι : ℝ) ^ (j : ℕ) *
        (∑ l ∈ Finset.range (j + 1),
          ((j : ℕ).choose l : ℝ) * ((Fintype.card ι : ℝ) * B' + B')) * ‖w‖) :=
      Finset.sum_le_sum fun j _ => (hGs j j.is_le).trans (add_le_add
        (Wkp.seminorm_le_norm j.is_le F) (le_of_eq (by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring)))
    _ = (m + 1) * ‖F‖ + _ * ‖w‖ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Finset.sum_mul]

/-- **The induction step of the global estimate with lower-order terms.** Suppose that, under the
hypotheses of `exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`, every solution
`u` is the value of some `w ∈ W^{m+1,2}(Ω)` with `‖w‖ ≤ C₁ (‖u‖_{L²(Ω)} + ‖F‖)`. Then one
constant `C` gives the same bound in `W^{m+2,2}(Ω)`. The forcing `G = F - ⟪b, ∇u⟫ - c u` of the
principal equation has `‖G‖_{W^{m,2}} ≤ (m + 1) ‖F‖ + K ‖w‖`, with `K` determined by the
dimension, `m` and `B` (`exists_forcing_energyFormH1_principal_eq_and_norm_le`), and the estimate
for the principal equation applies to it. -/
private theorem exists_value_eq_value_and_norm_le_norm_value_of_forall_exists_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) (lam Lam A B C₁ : ℝ)
    (h₁ : ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ContDiffOn ℝ m b Omega → ContDiffOn ℝ m c Omega →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l b x‖ ≤ B) →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l c x‖ ≤ B) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 1), Wkp.value (m + 1) w = W1p.value u ∧
          ‖w‖ ≤ C₁ * (‖W1p.value u‖ + ‖F‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ContDiffOn ℝ m b Omega → ContDiffOn ℝ m c Omega →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l b x‖ ≤ B) →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l c x‖ ≤ B) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖) := by
  obtain ⟨C₀, hC₀, hprin⟩ :=
    exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_principal (mu := mu) hΩ m hbdry
      hW lam Lam A
  obtain ⟨K, hK, hforce⟩ := exists_forcing_energyFormH1_principal_eq_and_norm_le (mu := mu)
    (Omega := Omega) m B
  set C₁' : ℝ := max C₁ 0
  refine ⟨C₀ * (m + 2 + K * C₁'), by positivity,
    fun {a b c} ha hdiff hA hb hc hbB hcB {F u} hu0 hu => ?_⟩
  obtain ⟨w, hw, hwle⟩ := h₁ ha hdiff hA hb hc hbB hcB hu0 hu
  -- The lower-order terms join the forcing `G` of the principal equation.
  obtain ⟨G, hG, hGle⟩ := hforce w (memLp_energyIntegrand_of_continuousOn hΩ.isCompact_closure
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hdiff i j).continuousOn.mono hW)
      continuousOn_const continuousOn_const) hb hc hbB hcB hw hu
  obtain ⟨w', hw', hw'le⟩ := hprin ha hdiff hA hu0 hG
  refine ⟨w', hw', hw'le.trans ?_⟩
  have hwC : ‖w‖ ≤ C₁' * (‖W1p.value u‖ + ‖F‖) :=
    hwle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₀
  have hF := norm_nonneg F
  have hu2 := norm_nonneg (W1p.value u)
  have hKw := mul_le_mul_of_nonneg_left hwC hK
  nlinarith

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary, uniformly in the coefficients**
(Evans, §6.3.2, Theorem 5). Let `m ≥ 0` and let `Ω` be a bounded open set with `C^{m+2}`
boundary: at every boundary point `x`, in rigid coordinates `e` with `e x = 0`, inside a normal
cylinder, `Ω` is the region above the graph of a `C^{m+2}` function `γ` with `γ 0 = 0`. Let `W` be
open with `closure Ω ⊆ W`, and fix `λ`, `Λ`, `A` and `B`. There is a constant `C`, depending only
on `Ω`, `W`, `m` and these numbers, with the following property. Let `a` be uniformly elliptic on
`Ω` with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `W` whose derivatives of order at
most `m + 1` are bounded by `A` on `Ω`, and let the drift `b` and the mass `c` be of class `Cᵐ` on
`Ω`, with derivatives of order at most `m` bounded by `B` there. Then every weak solution
`u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

is the value of some `w ∈ W^{m+2,2}(Ω)` with

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`.

No sign condition on `c` and no smallness of `b` is assumed, so `u` need not be unique, and the
`L²` norm of `u` cannot be dropped from the right-hand side. For a single coefficient field the
estimate is
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_norm_value_of_value_eq_value_of_contDiff_graph`,
whose constant depends on the coefficients themselves. The case `m = 0` with a `C^{1,1}`
boundary and Lipschitz `a` is
`TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph`. -/
theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) (lam Lam A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ContDiffOn ℝ m b Omega → ContDiffOn ℝ m c Omega →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l b x‖ ≤ B) →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l c x‖ ≤ B) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖) := by
  induction m with
  | zero =>
    -- Gårding's inequality bounds `u` in `H¹(Ω)`.
    by_cases hlam : 0 < lam
    swap
    · exact ⟨0, le_rfl, fun {_ _ _} ha _ _ _ _ _ _ {_ _} _ _ => (hlam ha.pos).elim⟩
    set κ : ℝ := lam / 2 + |B| + B ^ 2 / (2 * lam)
    have hκ : 0 ≤ κ := by positivity
    refine exists_value_eq_value_and_norm_le_norm_value_of_forall_exists_norm_le (mu := mu) hΩ 0
      hbdry hW lam Lam A B (2 / lam * (1 + κ))
      fun {a b c} ha hdiff _ hb hc hbB hcB {F u} hu0 hu => ⟨u, Wkp.value_one u, ?_⟩
    have hΩW : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W := subset_closure.trans hW
    have hmΩ := Omega.isOpen.measurableSet
    have hu_le : ‖u‖ ≤ 2 / lam * (‖Wkp.value 0 F‖ + κ * ‖W1p.value u‖) :=
      ha.norm_le_of_isWeakSolutionDirichlet_of_norm_le (u := ⟨u, hu0⟩) (beta := B) (gamma := B)
        ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
          (hdiff i j).continuousOn.mono hΩW).aestronglyMeasurable hmΩ)
        (hb.continuousOn.aestronglyMeasurable hmΩ) (hc.continuousOn.aestronglyMeasurable hmΩ)
        ((ae_restrict_mem hmΩ).mono fun x hx => by simpa using hbB 0 le_rfl x hx)
        ((ae_restrict_mem hmΩ).mono fun x hx => by simpa using hcB 0 le_rfl x hx)
        ((isWeakSolutionDirichlet_iff _ _).2 hu)
    have hF := Wkp.norm_value_le 0 F
    have hu2 := norm_nonneg (W1p.value u)
    calc ‖u‖ ≤ 2 / lam * (‖F‖ + κ * ‖W1p.value u‖) := hu_le.trans (by gcongr)
      _ ≤ 2 / lam * ((1 + κ) * (‖W1p.value u‖ + ‖F‖)) := by
        gcongr
        nlinarith [norm_nonneg F]
      _ = 2 / lam * (1 + κ) * (‖W1p.value u‖ + ‖F‖) := by ring
  | succ m ih =>
    -- The estimate one order lower, applied with `F` seen in `W^{m,2}(Ω)`.
    obtain ⟨C, hC0, hC⟩ := ih fun x hx => by
      obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hgraph⟩ := hbdry x hx
      exact ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ.of_le (by norm_cast; omega), hgraph⟩
    refine exists_value_eq_value_and_norm_le_norm_value_of_forall_exists_norm_le (mu := mu) hΩ
      (m + 1) hbdry hW lam Lam A B C fun {a b c} ha hdiff hA hb hc hbB hcB {F u} hu0 hu => ?_
    obtain ⟨w, hw, hwle⟩ := hC ha (fun i j => (hdiff i j).of_le (by norm_cast; omega))
      (fun i j l hl => hA i j l (by omega)) (hb.of_le (by exact_mod_cast m.le_succ))
      (hc.of_le (by exact_mod_cast m.le_succ)) (fun l hl => hbB l (by omega))
      (fun l hl => hcB l (by omega)) (F := Wkp.lowerOrder m F) hu0
      fun v => by rw [hu v, Wkp.value_succ]
    exact ⟨w, hw, hwle.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Wkp.norm_lowerOrder_le m F)) hC0)⟩

end TauCeti.PDE
