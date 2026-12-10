/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables.Bounds
import TauCeti.Analysis.PDE.Regularity.FlatBoundary.HigherOrderEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.Flattening
import TauCeti.Analysis.Sobolev.Wkp.Gluing

/-!
# The `H^{m+2}` estimate up to a curved boundary, uniformly in the coefficients

Let `m ≥ 0`, let `Ω ⊆ ℝⁿ` be open, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`, with `F ∈ W^{m,2}(Ω)`,

vanishing on a part of `∂Ω` that is the graph of a `C^{m+2}` function, where `a` is uniformly
elliptic with constants `λ ≤ Λ` and has entries of class `C^{m+1}` up to the boundary whose
derivatives of order at most `m + 1` are bounded by `A`. Near such a boundary portion `u` is
`H^{m+2}` (`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiff_graph`).
This file proves the estimate that goes with it, with a constant that depends on the coefficient
only through `λ`, `Λ` and `A`
(`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph`):

`‖u‖_{W^{m+2,2}(Ω ∩ V)} ≤ C (‖F‖_{W^{m,2}(Ω)} + ‖u‖_{H¹(Ω)})`

on a neighbourhood `V` of the boundary point. On a bounded open set with `C^{m+2}` boundary, the
local estimates glue to the global estimate for the Dirichlet problem, uniformly in the coefficient
(`TauCeti.PDE.exists_value_eq_value_and_norm_le_of_contDiff_graph`), and Gårding's inequality turns
`‖u‖_{H¹}` into `‖u‖_{L²}` on the right-hand side
(`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`; Evans, §6.3.2,
Theorem 5, for the operator `-∂ᵢ(aⁱʲ ∂ⱼ ·)`). The constant of
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_norm_value_of_value_eq_value_of_contDiff_graph`
comes from the closed graph theorem and depends on the coefficients themselves. The case `m = 0`,
under a Lipschitz bound on `a` in place of `A`, is
`TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_of_locallyLipschitz_fderiv_graph`.

## The argument

* **The chart.** Near a boundary point, the shear `Ψ(t, y) = (t - γ y, y)` and its inverse `Φ`,
  conjugated by rigid coordinates, are changes of variables of order `m + 2` with Jacobian one
  (`TauCeti.exists_isChangeOfVariables_halfSpace_of_contDiff_graph`), and `Φ` maps a half-space
  near the point onto `Ω` near it. On a small ball `B` in the flat coordinates, `u ∘ Φ` solves
  `-∂ᵢ(a'ⁱʲ ∂ⱼ(u ∘ Φ)) = F ∘ Φ` (`TauCeti.PDE.energyFormH1_w1pCompL_restrictL_eq_setIntegral`),
  where `a' = TauCeti.PDE.pullbackPrincipal Φ a` is uniformly elliptic with constants chosen
  before `a` (`TauCeti.PDE.exists_uniformlyEllipticOn_pullbackPrincipal`) and its derivatives of
  order at most `m + 1` are bounded by a fixed multiple of `A`
  (`TauCeti.PDE.exists_forall_norm_iteratedFDeriv_pullbackPrincipal_apply_le`). On the convex set
  `H ∩ B` these bounds give a Lipschitz bound for `a'`, and they are the normalized bounds of the
  flat estimate.
* **The flat estimate.** The local `H^{m+2}` estimate at a flat boundary, uniformly in the
  coefficients (`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_halfSpace`), bounds
  `u ∘ Φ` in `W^{m+2,2}` on half of `B` by `‖F ∘ Φ‖ + ‖u ∘ Φ‖_{H¹}`. Precomposition with `Φ` is
  bounded on `W^{m,2}` and on `H¹`, and precomposition with `Ψ` carries the bound back to a
  neighbourhood of the boundary point
  (`TauCeti.PDE.exists_value_eq_value_restrictL_of_push`); these operators are fixed by the chart.
* **Interior points.** A ball `B(x, ρ) ⊆ Ω` lies in a half-space `H`, so `Ω ∩ B = H ∩ B` and the
  flat estimate applies to it as well, with no chart.
* **Gluing.** The neighbourhoods depend only on `Ω`, so finitely many cover `closure Ω`, and the
  local pieces glue with the sum of their norms as a bound (`TauCeti.Wkp.exists_glue`).

The global theorems assume `n ≥ 1` (`Nonempty ι`): the half-space containing an interior ball
needs a nonzero normal.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorem 5.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.13.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega W : Opens (EuclideanSpace ℝ ι)}

/-- **The normalized bounds of the flat estimate.** Let `a` be uniformly elliptic on a convex set
`s` with constants `λ ≤ Λ`, with entries of class `C^{m+1}` on an open set `U ⊇ s` whose
derivatives of order at most `m + 1` are bounded by `A` on `s`. Then `x ↦ a(x)` is Lipschitz on
`s` with constant `K = ∑ᵢⱼ max A 0`, and `M = Λ / λ + n² |A| / λ` satisfies the bounds
`Λ ≤ M λ`, `K ≤ M λ` and `‖Dˡ aⁱʲ‖ ≤ M λ` (`2 ≤ l ≤ m + 1`) of
`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mapsTo` on `s`. -/
private theorem lipschitzOnWith_and_le_of_norm_iteratedFDeriv_le {m : ℕ}
    {s U : Set (EuclideanSpace ℝ ι)} (hs : Convex ℝ s) (hU : IsOpen U) (hsU : s ⊆ U)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam A : ℝ}
    (ha : UniformlyEllipticOn s a lam Lam)
    (hdiff : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) U)
    (hA : ∀ i j, ∀ l ≤ m + 1, ∀ x ∈ s, ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) :
    LipschitzOnWith (∑ _i : ι, ∑ _j : ι, A.toNNReal) (fun x => matrixBilinearForm (a x)) s ∧
      Lam ≤ (Lam / lam + (Fintype.card ι : ℝ) ^ 2 * |A| / lam) * lam ∧
      ((∑ _i : ι, ∑ _j : ι, A.toNNReal : ℝ≥0) : ℝ) ≤
        (Lam / lam + (Fintype.card ι : ℝ) ^ 2 * |A| / lam) * lam ∧
      ∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ s, ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤
        (Lam / lam + (Fintype.card ι : ℝ) ^ 2 * |A| / lam) * lam := by
  have hlam := ha.pos
  have hΛ := ha.upper_nonneg
  have hM : (Lam / lam + (Fintype.card ι : ℝ) ^ 2 * |A| / lam) * lam =
      Lam + (Fintype.card ι : ℝ) ^ 2 * |A| := by
    field_simp
  have hK : ((∑ _i : ι, ∑ _j : ι, A.toNNReal : ℝ≥0) : ℝ) = (Fintype.card ι : ℝ) ^ 2 * max A 0 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, Real.coe_toNNReal']
    ring
  have hAabs : max A 0 ≤ |A| := max_le (le_abs_self A) (abs_nonneg A)
  rw [hM]
  refine ⟨lipschitzOnWith_matrixBilinearForm_of_norm_fderiv_le hs
    (fun i j x hx => ((hdiff i j).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hsU hx)))
    fun i j x hx => by simpa only [norm_iteratedFDeriv_one] using hA i j 1 (by omega) x hx,
    le_add_of_nonneg_right (by positivity), ?_, fun i j l _ hl x hx => (hA i j l hl x hx).trans ?_⟩
  · rw [hK]
    nlinarith [sq_nonneg (Fintype.card ι : ℝ)]
  · have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
      have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
      exact one_le_pow₀ (by exact_mod_cast this)
    nlinarith [le_abs_self A, abs_nonneg A]

/-- **The transformed coefficient, uniformly.** Let `Φ` and `Ψ` be mutually inverse changes of
variables of order `m + 2` between open sets `U'` and `U`, with Jacobian determinants at least one
in absolute value, let `B(y₀, r) ⊆ U'` be mapped by `Φ` into `W`, and let `Φ` map a nonempty
subset `s` of the ball into an open set `t ⊆ W`. Given `λ`, `Λ` and `A`, there are constants `λ'`,
`Λ'` and `A'` such that for every `a` uniformly elliptic on `t` with constants `λ`, `Λ`, with
entries of class `C^{m+1}` on `W` whose derivatives of order at most `m + 1` are bounded by `A` on
`t`, the transformed coefficient `a' = TauCeti.PDE.pullbackPrincipal Φ a` is uniformly elliptic on
`s` with constants `λ'`, `Λ'`, has entries of class `C^{m+1}` on `B(y₀, r)`, and has derivatives
of order at most `m + 1` bounded by `A'` on `s`. -/
private theorem exists_uniformlyEllipticOn_and_norm_iteratedFDeriv_pullbackPrincipal_le (m : ℕ)
    {U' U : Opens (EuclideanSpace ℝ ι)} {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (m + 2) U' U Φ L 1)
    (hΨ : Wkp.IsChangeOfVariables (m + 2) U U' Ψ L 1)
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y) [Nonempty ι] {y₀ : EuclideanSpace ℝ ι}
    {r : ℝ} (hBU' : ball y₀ r ⊆ (U' : Set (EuclideanSpace ℝ ι))) (hΦB : MapsTo Φ (ball y₀ r) W)
    {s t : Set (EuclideanSpace ℝ ι)} (hs : s ⊆ ball y₀ r) (hsne : s.Nonempty) (ht : IsOpen t)
    (htW : t ⊆ W) (hmaps : MapsTo Φ s t) (lam Lam A : ℝ) :
    ∃ lam' Lam' A' : ℝ, ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄,
      UniformlyEllipticOn t a lam Lam → (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j, ∀ l ≤ m + 1, ∀ x ∈ t, ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      UniformlyEllipticOn s (pullbackPrincipal Φ a) lam' Lam' ∧
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => pullbackPrincipal Φ a x i j) (ball y₀ r)) ∧
        ∀ i j, ∀ l ≤ m + 1, ∀ x ∈ s,
          ‖iteratedFDeriv ℝ l (fun y => pullbackPrincipal Φ a y i j) x‖ ≤ A' := by
  obtain ⟨lam', Lam', hpull⟩ := exists_uniformlyEllipticOn_pullbackPrincipal
    (hΦ.mono (by omega : 1 ≤ m + 2)) (hΨ.mono (by omega : 1 ≤ m + 2)) (fun x _ => hΨΦ x)
    (fun y _ => hΦΨ y) (hs.trans hBU') hsne hmaps lam Lam
  obtain ⟨C₀, hC₀⟩ := exists_forall_norm_iteratedFDeriv_pullbackPrincipal_apply_le ι L L m
  refine ⟨lam', Lam', C₀ * A, fun a ha hdiff hA => ⟨hpull ha, fun i j => ?_,
    fun i j l hl x hx => hC₀ (hΦ.mono (by omega)) hΨ (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) ht
      (fun k l => (hdiff k l).mono htW) hA i j l hl x (hBU' (hs hx)) (hmaps hx)⟩⟩
  exact contDiffOn_pullbackPrincipal_apply (hΦ.mono (by omega : 1 ≤ m + 2))
    (hΨ.mono (by omega : 1 ≤ m + 2)) (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) hBU' hΦB
    ((hΦ.contDiffOn.mono hBU').of_le (by norm_cast; omega)) hΨ.contDiffOn hdiff i j

/-- **The flat side of a straightening chart, uniformly in the coefficient.** Let `Φ` and `Ψ` be
mutually inverse continuous changes of variables of order `m + 2` between open sets `U'` and `U`,
with Jacobian determinants at least one in absolute value, let `H = {c₀ < ⟪x, ν⟫}`, and let
`closedBall y₀ r ⊆ U'` meet `H`. Let `Φ` be a change of variables from `Ω' = H ∩ B(y₀, r)` into
`Ω ∩ O`, with inverse `Ψ`, and map `B(y₀, r)` into `O ⊆ W`. Given `λ`, `Λ` and `A`, there is a
constant `C` such that for every `a` uniformly elliptic on `Ω ∩ W` with constants `λ`, `Λ`, with
entries of class `C^{m+1}` on `W` whose derivatives of order at most `m + 1` are bounded by `A` on
`Ω ∩ W`, and every weak solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` vanishing on `∂Ω ∩ W`, the
restriction of `u ∘ Φ` to `Ω' ∩ B(y₀, r / 2)` is the value of some
`w ∈ W^{m+2,2}(Ω' ∩ B(y₀, r / 2))` with `‖w‖ ≤ C (‖F‖_{W^{m,2}(Ω)} + ‖u‖_{H¹(Ω)})`. -/
private theorem exists_value_eq_value_and_norm_le_of_halfSpace_inter_ball (m : ℕ)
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄,
      UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j, ∀ l ≤ m + 1, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ W,
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ∀ ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄,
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
  let B'' : Opens (EuclideanSpace ℝ ι) := ⟨ball y₀ r, isOpen_ball⟩
  have hBU' : ball y₀ r ⊆ (U' : Set (EuclideanSpace ℝ ι)) := ball_subset_closedBall.trans hrB
  -- The transformed coefficient on `Ω' = H ∩ B(y₀, r)` has constants independent of `a`.
  obtain ⟨lam', Lam', A', hpull⟩ :=
    exists_uniformlyEllipticOn_and_norm_iteratedFDeriv_pullbackPrincipal_le m hΦ hΨ hΨΦ hΦΨ hBU'
      (fun x hx => hOW (hΦB hx)) (s := ((H ⊓ B'' : Opens (EuclideanSpace ℝ ι)) :
        Set (EuclideanSpace ℝ ι)) ∩ B'') inter_subset_right
      (let ⟨z, hz⟩ := hne; ⟨z, ⟨hz.1, hz.2⟩, hz.2⟩) (Omega.isOpen.inter W.isOpen)
      inter_subset_right (fun x hx => ⟨(hΦ'.mapsTo hx.1).1, hOW (hΦ'.mapsTo hx.1).2⟩) lam Lam A
  -- The estimate near the flat boundary, on `Ω' ∩ B(y₀, r / 2)`, uniformly in the coefficient.
  obtain ⟨C₁, hC₁, hflat⟩ := exists_value_eq_value_restrictL_and_norm_le_of_halfSpace (mu := mu)
    (Omega := H ⊓ B'') (H := H) (U := B'') (V := ⟨ball y₀ (r / 2), isOpen_ball⟩) hν hH
    (by rw [Opens.coe_inf, inter_assoc]; exact congrArg _ (inter_self _))
    ((isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))) m
    (Lam' / lam' + (Fintype.card ι : ℝ) ^ 2 * |A'| / lam')
  -- Precomposition with `Φ` is bounded from `H¹(Ω ∩ O)` to `H¹(Ω')` and from `W^{m,2}(Ω ∩ O)` to
  -- `W^{m,2}(Ω')`.
  have hΦm : Wkp.IsChangeOfVariables (m + 1) (H ⊓ B'') (Omega ⊓ O) Φ L 1 :=
    (hΦ.mono_set (U₁ := H ⊓ B'') (fun x hx => hBU' (Opens.mem_inf.1 hx).2) hΦ'.mapsTo).mono
      (by omega)
  let Q := hΦ'.w1pCompL (mu := mu) (ENNReal.ofNat_ne_top : (2 : ENNReal) ≠ ⊤)
  let R := Wkp.compL (mu := mu) (p := 2) (hΦm.mono (by omega : m ≤ m + 1))
  refine ⟨C₁ * (‖R‖ / |lam'| + ‖Q‖), by positivity, fun a ha hdiff hA F u hu hu0 => ?_⟩
  obtain ⟨hellip, hdiff', hA''⟩ := hpull ha hdiff hA
  have hlam' : 0 < lam' := hellip.pos
  obtain ⟨hLip, hΛ', hK', hbd'⟩ := lipschitzOnWith_and_le_of_norm_iteratedFDeriv_le
    (((convex_of_halfSpace hH).inter (convex_ball y₀ r)).inter (convex_ball y₀ r)) isOpen_ball
    inter_subset_right hellip hdiff' hA''
  -- `u ∘ Φ` solves `-∂ᵢ(a'ⁱʲ ∂ⱼ(u ∘ Φ)) = F ∘ Φ` on `Ω'` and vanishes on `∂Ω' ∩ B(y₀, r)`.
  have hRF : ‖R (Wkp.restrictL inf_le_left m F)‖ ≤ ‖R‖ * ‖F‖ / lam' * lam' := by
    rw [div_mul_cancel₀ _ hlam'.ne']
    exact (R.le_opNorm _).trans (by gcongr; exact Wkp.norm_restrictL_le _ m F)
  obtain ⟨w, hw, hwle⟩ := hflat hellip hLip hdiff' hΛ' hK' hbd' hRF
    (energyFormH1_w1pCompL_restrictL_eq_setIntegral inf_le_left hΦm (by omega) (by omega) hΨk
      (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) hu)
    (hΦ'.exists_w1p0_value_ae_eq_mul_value_w1pCompL ENNReal.ofNat_ne_top hΦc.continuousOn
      hΨc.continuousOn hΨk.mapsTo (fun x _ => hΨΦ x) hΦB
      fun χ hχ hχc hχs => hu0 χ hχ hχc (hχs.trans hOW))
  refine ⟨w, hw, hwle.trans ?_⟩
  have hQ : ‖Q (W1p.restrictL inf_le_left u)‖ ≤ ‖Q‖ * ‖u‖ :=
    (Q.le_opNorm _).trans (by gcongr; exact W1p.norm_restrictL_le _ u)
  rw [abs_of_pos hlam', mul_assoc]
  gcongr
  rw [mul_div_right_comm]
  nlinarith [norm_nonneg F, norm_nonneg u, norm_nonneg Q, div_nonneg (norm_nonneg R) hlam'.le]

/-- **The local `H^{m+2}` estimate near a straightened boundary portion, uniformly in the
coefficient.** Let `Φ` and `Ψ` be mutually inverse continuous maps which are changes of variables
of order `m + 2` between open sets `U'` and `U`, with Jacobian determinants at least one in
absolute value, such that `Φ` maps the part of `U'` in the half-space `H = {c₀ < ⟪x, ν⟫}` onto
`Ω ∩ U`. Let `y₀ ∈ U'` lie in the closure of `H`, with `Φ y₀ ∈ W`. Given `λ`, `Λ` and `A`, there
are an open neighbourhood `V` of `Φ y₀` and a constant `C` such that for every `a` uniformly
elliptic on `Ω ∩ W` with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `W` whose
derivatives of order at most `m + 1` are bounded by `A` on `Ω ∩ W`, and every weak solution
`u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)` that vanishes on `∂Ω ∩ W`, the
restriction of `u` to `Ω ∩ V` is the value of some `w ∈ W^{m+2,2}(Ω ∩ V)` with
`‖w‖ ≤ C (‖F‖_{W^{m,2}(Ω)} + ‖u‖_{H¹(Ω)})`. -/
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
      ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄,
        UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
        (∀ i j, ∀ l ≤ m + 1, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ W,
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
        ∀ ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄,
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
  -- A ball `B(y₀, r)` meeting `H`, and the chart between the flat domain `Ω' = H ∩ B(y₀, r)` and
  -- the curved one `Ω ∩ O`, `O = U ∩ Ψ⁻¹ B(y₀, r)`.
  obtain ⟨r, hr, hrB, hne, O, hO, hOW, hΦB, hΦ', hΨk⟩ :=
    exists_ball_and_isChangeOfVariables_inf_ball (H := H) (hΦ.mono (by omega))
      (hΨ.mono (by omega)) hΨΦ hΦΨ hΦc himage hy₀ hy₀H hy₀W
  -- On the flat side, `u ∘ Φ` is `H^{m+2}` near `y₀` with a constant independent of `a`.
  obtain ⟨C₁, hC₁, hflat⟩ := exists_value_eq_value_and_norm_le_of_halfSpace_inter_ball (mu := mu)
    (W := W) m hΦ hΨ hΨΦ hΦΨ hΦc hΨc hν (H := H) (fun _ => Iff.rfl) hr
    (hrB.trans inter_subset_left) hne hΦB hΦ' hΨk hOW lam Lam A
  -- Precomposition with `Ψ` is a bounded operator `P` from `W^{m+2,2}(Ω' ∩ B(y₀, r / 2))` to
  -- `W^{m+2,2}(Ω ∩ V)` for a neighbourhood `V` of `Φ y₀`, which does not depend on `a`.
  obtain ⟨V, hV, P, hP⟩ := exists_value_eq_value_restrictL_of_push (mu := mu) (k := m + 2)
    (hΦ.mono (by omega)) (hΨ.mono (by omega))
    (fun _ _ hKU _ _ hAK hmaps =>
      ⟨Wkp.compL (hΨ.mono_set (fun y hy => hKU (hAK hy)) hmaps), Wkp.value_compL_ae _⟩)
    hΨΦ hΦΨ hΨc hy₀ hr (hrB.trans inter_subset_left) hO hΦ' hΨk.mapsTo
  refine ⟨V, hV, ‖P‖ * C₁, by positivity, fun a ha hdiff hA F u hu hu0 => ?_⟩
  obtain ⟨w, hw, hwle⟩ := hflat ha hdiff hA hu hu0
  refine ⟨P w, hP hw, ?_⟩
  calc ‖P w‖ ≤ ‖P‖ * ‖w‖ := P.le_opNorm w
    _ ≤ ‖P‖ * (C₁ * (‖F‖ + ‖u‖)) := by gcongr
    _ = ‖P‖ * C₁ * (‖F‖ + ‖u‖) := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The local `H^{m+2}` estimate near a `C^{m+2}` boundary portion, uniformly in the
coefficient.** Let `m ≥ 0` and let `Ω` be open, and suppose that in rigid coordinates `e` centred
at `x₀ = e⁻¹ 0`, inside the normal cylinder of half-height `h₀` and radius `r₀`, `Ω` is the region
above the graph of a `C^{m+2}` function `γ` with `γ 0 = 0`. Let `W` be an open neighbourhood of
`x₀`, and fix `λ`, `Λ` and `A`. There are an open neighbourhood `V` of `x₀` and a constant `C`,
depending only on these data, with the following property. Let `a` be uniformly elliptic on
`Ω ∩ W` with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `W`, up to the boundary, whose
derivatives of order at most `m + 1` are bounded by `A` on `Ω ∩ W`. Let `F ∈ W^{m,2}(Ω)` and let
`u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`

such that `ψ u ∈ H¹₀(Ω)` for every smooth `ψ` compactly supported in `W`: `u` vanishes on
`∂Ω ∩ W`. Then the restriction of `u` to `Ω ∩ V` is the value of some `w ∈ W^{m+2,2}(Ω ∩ V)` with

`‖w‖_{W^{m+2,2}(Ω ∩ V)} ≤ C (‖F‖_{W^{m,2}(Ω)} + ‖u‖_{H¹(Ω)})`.

The regularity alone is
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiff_graph`, and the case
`m = 0` under a Lipschitz bound on `a` is
`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph`. -/
theorem exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph (m : ℕ)
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ (m + 2) γ)
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W) (lam Lam A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄,
        UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
        (∀ i j, ∀ l ≤ m + 1, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ W,
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
        ∀ ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄,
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
  have h := exists_value_eq_value_restrictL_and_norm_le_of_isChangeOfVariables (mu := mu)
    (W := W) m hΦ hΨ
    (fun x => by simp [-graphFlattening_apply, -graphFlattening_symm_apply])
    (fun y => by simp [-graphFlattening_apply, -graphFlattening_symm_apply])
    (e.symm.continuous.comp ((graphFlattening γ _).symm.continuous.comp e.continuous))
    (e.symm.continuous.comp ((graphFlattening γ _).continuous.comp e.continuous)) hν himage
    hx₀U' hx₀H (by rwa [hΦx₀]) lam Lam A
  rwa [hΦx₀] at h

/-- **The interior piece of the global `H^{m+2}` estimate.** For `x ∈ Ω` there are a ball `V`
about `x` and a constant `C` such that for every `a` uniformly elliptic on `Ω` with constants
`λ`, `Λ`, with entries of class `C^{m+1}` on `W ⊇ Ω` whose derivatives of order at most `m + 1`
are bounded by `A` on `Ω`, and every weak solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F`, the
restriction of `u` to `Ω ∩ V` is the value of some `w ∈ W^{m+2,2}(Ω ∩ V)` with
`‖w‖ ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})`. A ball `B(x, ρ) ⊆ Ω` lies in a half-space `H`, so that
`Ω ∩ B(x, ρ) = H ∩ B(x, ρ)`, and the flat estimate applies to it. -/
private theorem exists_value_eq_value_restrictL_and_norm_le_of_mem [Nonempty ι] (m : ℕ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι)))
    (hΩW : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) (lam Lam A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄,
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
        (∀ i j, ∀ l ≤ m + 1, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
        ∀ ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄, u ∈ w1p0Submodule mu Omega 2 →
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
              ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  obtain ⟨ρ, hρ, hρΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  have hBΩ : ball x ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := ball_subset_closedBall.trans hρΩ
  -- The ball `B(x, ρ)` lies in the half-space `H = {⟪x, ν⟫ - ρ < ⟪·, ν⟫}` for a unit vector `ν`.
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set ν : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have hν1 : ‖ν‖ = 1 := by simp [ν]
  have hν : ν ≠ 0 := norm_ne_zero_iff.1 (by rw [hν1]; exact one_ne_zero)
  let H : Opens (EuclideanSpace ℝ ι) := ⟨{y | ⟪x, ν⟫_ℝ - ρ < ⟪y, ν⟫_ℝ},
    isOpen_lt continuous_const (continuous_id.inner continuous_const)⟩
  have hBH : ball x ρ ⊆ (H : Set (EuclideanSpace ℝ ι)) := fun y hy => by
    have h₁ := abs_real_inner_le_norm (y - x) ν
    rw [hν1, mul_one, inner_sub_left, ← dist_eq_norm] at h₁
    have h₂ := (abs_le.1 h₁).1
    have h₃ := mem_ball.1 hy
    simp only [H, Opens.coe_mk, mem_ofPred_eq]
    linarith
  let U : Opens (EuclideanSpace ℝ ι) := ⟨ball x ρ, isOpen_ball⟩
  have hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = ball x ρ := inter_eq_right.2 hBΩ
  obtain ⟨C₁, hC₁, hflat⟩ := exists_value_eq_value_restrictL_and_norm_le_of_halfSpace (mu := mu)
    (Omega := Omega) (H := H) (U := U) (V := ⟨ball x (ρ / 2), isOpen_ball⟩) hν (fun _ => Iff.rfl)
    (by rw [hΩU]; exact (inter_eq_right.2 hBH).symm)
    ((isCompact_closedBall x (ρ / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hρ))) m
    (Lam / lam + (Fintype.card ι : ℝ) ^ 2 * |A| / lam)
  refine ⟨⟨ball x (ρ / 2), isOpen_ball⟩, mem_ball_self (half_pos hρ), C₁ * (1 / |lam| + 1),
    by positivity, fun a ha hdiff hA F u hu0 hu => ?_⟩
  have hlam := ha.pos
  have hdiffU (i j : ι) : ContDiffOn ℝ (m + 1) (fun x => a x i j) U :=
    (hdiff i j).mono (hBΩ.trans hΩW)
  obtain ⟨hLip, hΛ, hK, hbd⟩ := lipschitzOnWith_and_le_of_norm_iteratedFDeriv_le
    (by rw [hΩU]; exact convex_ball x ρ) isOpen_ball inter_subset_right
    (ha.mono_set inter_subset_left) hdiffU fun i j l hl y hy => hA i j l hl y hy.1
  obtain ⟨w, hw, hwle⟩ := hflat (ha.mono_set inter_subset_left) hLip hdiffU hΛ hK hbd
    (D := ‖F‖ / lam) (by rw [div_mul_cancel₀ _ hlam.ne']) hu
    fun ψ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu0
  refine ⟨w, hw, hwle.trans ?_⟩
  rw [abs_of_pos hlam, mul_assoc]
  gcongr
  rw [div_eq_mul_one_div ‖F‖, mul_comm ‖F‖]
  nlinarith [norm_nonneg F, norm_nonneg u, one_div_nonneg.2 hlam.le]

/-- **The local pieces of the global `H^{m+2}` estimate.** Under the boundary hypothesis of
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_of_contDiff_graph`, every point `x` of
`closure Ω` has an open neighbourhood `V` with a constant `C` such that for every `a` uniformly
elliptic on `Ω` with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `W ⊇ closure Ω` whose
derivatives of order at most `m + 1` are bounded by `A` on `Ω`, and every weak solution
`u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F`, the restriction of `u` to `Ω ∩ V` is the value of some
`w ∈ W^{m+2,2}(Ω ∩ V)` with `‖w‖ ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})`. -/
private theorem exists_value_eq_value_restrictL_and_norm_le_of_mem_closure [Nonempty ι] (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ ι))) (lam Lam A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄,
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
        (∀ i j, ∀ l ≤ m + 1, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
        ∀ ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄, u ∈ w1p0Submodule mu Omega 2 →
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
              ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
  · exact exists_value_eq_value_restrictL_and_norm_le_of_mem m hxΩ (subset_closure.trans hW)
      lam Lam A
  -- Boundary points, by flattening the boundary; `u ∈ H¹₀(Ω)` vanishes on all of `∂Ω`.
  obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hgraph⟩ :=
    hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
  have hx₀ : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
  obtain ⟨V, hV, C, hC, hest⟩ := exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph
    (mu := mu) (W := W) m hh₀ hr₀ hγ0 hγ hgraph (hx₀ ▸ hW hx) lam Lam A
  exact ⟨V, hx₀ ▸ hV, C, hC, fun a ha hdiff hA F u hu0 hu =>
    hest (ha.mono_set inter_subset_left) hdiff (fun i j l hl y hy => hA i j l hl y hy.1) hu
      fun ψ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu0⟩

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary, uniformly in the coefficient.**
Let `m ≥ 0` and let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded open set with `C^{m+2}` boundary, described
as in `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_of_contDiff_graph`, let `W` be an
open set containing `closure Ω`, and fix `λ`, `Λ` and `A`. There is a constant `C`, depending only
on `Ω`, `W`, `m` and these numbers, with the following property. Let `a` be uniformly elliptic on
`Ω` with constants `λ`, `Λ`, with entries of class `C^{m+1}` on `W` whose derivatives of order at
most `m + 1` are bounded by `A` on `Ω`, let `F ∈ W^{m,2}(Ω)`, and let `u ∈ H¹₀(Ω)` be a weak
solution of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`, `u = 0` on `∂Ω`.

Then `u` is the value of some `w ∈ W^{m+2,2}(Ω)` with

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{H¹(Ω)} + ‖F‖_{W^{m,2}(Ω)})`.

Finitely many of the neighbourhoods of the local estimates cover `closure Ω`, and the local pieces
glue with the sum of their norms as a bound (`TauCeti.Wkp.exists_glue`). -/
theorem exists_value_eq_value_and_norm_le_of_contDiff_graph [Nonempty ι]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) (lam Lam A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j, ∀ l ≤ m + 1, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ∀ ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖u‖ + ‖F‖) := by
  choose V hxV C hC hest using fun x (hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ ι))) =>
    exists_value_eq_value_restrictL_and_norm_le_of_mem_closure (mu := mu) m hbdry hW hx lam Lam A
  -- Finitely many of the neighbourhoods cover the compact set `closure Ω`.
  obtain ⟨t, ht⟩ := hΩ.isCompact_closure.elim_nhds_subcover' (fun x hx => (V x hx : Set _))
    fun x hx => (V x hx).isOpen.mem_nhds (hxV x hx)
  have hcov : Omega ≤ ⨆ i : t, Omega ⊓ V i.val.val i.val.property := fun y hy => by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    exact Opens.mem_iSup.2 ⟨⟨x, hxt⟩, Opens.mem_inf.2 ⟨hy, hyx⟩⟩
  refine ⟨∑ i : t, C i.val.val i.val.property, Finset.sum_nonneg fun i _ => hC _ _,
    fun a ha hdiff hA F u hu0 hu => ?_⟩
  -- The local pieces, glued along the finite cover.
  choose w hwv hwn using fun i : t => hest _ i.val.property ha hdiff hA hu0 hu
  obtain ⟨v, hv, -, hvn⟩ := Wkp.exists_glue (fun _ => inf_le_left) hcov (m + 2) w
    (u := W1p.value u) fun i => by
      rw [hwv i]
      exact W1p.value_restrictL_ae inf_le_left u
  refine ⟨v, Lp.ext hv, hvn.trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (hwn i).trans_eq (by rw [add_comm])

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary in terms of `‖u‖_{L²}`, uniformly in
the coefficient** (Evans, §6.3.2, Theorem 5, for the principal operator). Under the hypotheses of
`TauCeti.PDE.exists_value_eq_value_and_norm_le_of_contDiff_graph`, there is a constant `C`,
depending only on `Ω`, `W`, `m`, `λ`, `Λ` and `A`, such that every weak solution `u ∈ H¹₀(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) = F` is the value of some `w ∈ W^{m+2,2}(Ω)` with

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`.

Gårding's inequality applied to the equation tested against `u` bounds `‖u‖_{H¹}` by
`(2 / λ) ‖F‖_{L²} + ‖u‖_{L²}`
(`TauCeti.PDE.UniformlyEllipticOn.norm_le_of_isWeakSolutionDirichlet_of_norm_le`). The `L²` norm
of `u` cannot be dropped in this generality, since the estimate does not see whether `u` is
unique. -/
theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph [Nonempty ι]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) (lam Lam A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j, ∀ l ≤ m + 1, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ∀ ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖) := by
  obtain ⟨C, hC, hest⟩ :=
    exists_value_eq_value_and_norm_le_of_contDiff_graph (mu := mu) hΩ m hbdry hW lam Lam A
  refine ⟨C * (1 + 2 / |lam|), by positivity, fun a ha hdiff hA F u hu0 hu => ?_⟩
  have hlam := ha.pos
  obtain ⟨w, hw, hwle⟩ := hest ha hdiff hA hu0 hu
  refine ⟨w, hw, hwle.trans ?_⟩
  -- Gårding's inequality, with no lower-order terms.
  have hu_le : ‖u‖ ≤ 2 / lam * (‖Wkp.value m F‖ + (lam / 2 + |(0 : ℝ)| + 0 ^ 2 / (2 * lam)) *
      ‖W1p.value u‖) :=
    ha.norm_le_of_isWeakSolutionDirichlet_of_norm_le (u := ⟨u, hu0⟩) (b := 0) (c := 0)
      ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        (hdiff i j).continuousOn.mono (subset_closure.trans hW)).aestronglyMeasurable
          Omega.isOpen.measurableSet)
      aestronglyMeasurable_const aestronglyMeasurable_const (by simp) (by simp)
      ((isWeakSolutionDirichlet_iff _ _).2 hu)
  have hF := Wkp.norm_value_le m F
  have h2 : 2 / lam * (lam / 2) = 1 := by field_simp
  rw [abs_zero, add_zero, zero_pow two_ne_zero, zero_div, add_zero, mul_add, ← mul_assoc, h2,
    one_mul] at hu_le
  rw [abs_of_pos hlam]
  calc C * (‖u‖ + ‖F‖) ≤ C * (2 / lam * ‖F‖ + ‖W1p.value u‖ + ‖F‖) := by
        gcongr
        exact hu_le.trans (by gcongr)
    _ ≤ C * (1 + 2 / lam) * (‖W1p.value u‖ + ‖F‖) := by
      rw [mul_assoc]
      gcongr
      nlinarith [norm_nonneg F, norm_nonneg (W1p.value u), div_nonneg zero_le_two hlam.le]

end PDE

end TauCeti
