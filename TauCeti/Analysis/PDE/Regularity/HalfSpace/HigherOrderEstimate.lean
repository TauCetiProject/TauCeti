/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.HalfSpace.HigherOrder
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical

/-!
# The `H^{m+2}` estimate up to a flat boundary, uniformly in the coefficients

Let `Ω` be a half-space `{x | c < ⟪x, ν⟫}`, or more generally a convex open set mapped into
itself by every translation orthogonal to `ν ≠ 0`, let `m ≥ 0`, and let `u ∈ H¹₀(Ω)` be a weak
solution of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

where `a` is uniformly elliptic with constants `λ ≤ Λ`, `K`-Lipschitz, and has entries of class
`C^{m+1}` on `Ω`. Then `u ∈ H^{m+2}(Ω)`
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_of_mapsTo_of_contDiffOn`). This file
proves the accompanying estimate with a constant that depends on the coefficients only through
their bounds (`TauCeti.PDE.exists_value_eq_value_and_seminorm_le_of_mapsTo`, with the half-space
case `TauCeti.PDE.exists_value_eq_value_and_seminorm_le_of_halfSpace`): if

`Λ ≤ M λ`, `K ≤ M λ`, `‖Dˡ aⁱʲ‖ ≤ M λ` on `Ω` (`2 ≤ l ≤ m + 1`) and `|F|_{l,2} ≤ D λ` (`l ≤ m`),

then the element `W ∈ W^{m+2,2}(Ω)` with the value of `u` satisfies

`|W|_{l,2} ≤ C (D + ‖u‖_{H¹(Ω)})` for every `l ≤ m + 2`,

with `C` depending only on the dimension, `m` and `M`. It is the flat model of the global
estimate of Evans (§6.3.2, Theorem 5) and Gilbarg–Trudinger (Theorem 8.13): flattening the
boundary of a domain of class `C^{m+2}` turns the equation in each chart into one of this form,
with coefficient bounds fixed by the chart. The case `m = 0` is the estimate of
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_mapsTo`.

The `Lᵖ` form of division by a coefficient bounded below, used for the normal derivative, is
`TauCeti.Wkp.exists_forall_seminorm_le_of_value_ae_eq_mul_of_le`.

## The argument

The proof is an induction on `m` that follows the regularity proof, keeping track of the
seminorms. Suppose the estimate holds at order `m`, with constant `C`, and that the data are of
order `m + 1`. By regularity `u` is the value of some `U ∈ W^{m+3,2}(Ω)`, and the estimate of
order `m` bounds the seminorms of `U` of order at most `m + 2` by `Q = C (D + ‖u‖)`.

* **Tangential directions.** For `τ` orthogonal to `ν` with `‖τ‖ ≤ 1`, the derivative `∂_τ u`
  lies in `H¹₀(Ω)` (`TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_of_mapsTo`) and
  solves the differentiated equation, whose forcing has its seminorms bounded in terms of those
  of `F`, of the coefficients and of `U` (in the `TauCeti.PDE` namespace,
  `exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_and_seminorm_le_of_wkp_top`).
  The estimate of order `m`, applied to `∂_τ u`, bounds the seminorms of `∂_τ U` of order at most
  `m + 2`.
* **The normal direction.** With `e = ν / ‖ν‖`, the equation, holding almost everywhere, gives
  `ρ ∂_e ∂_e u = z` for `ρ = ⟪e, a e⟫ ≥ λ` and a `z ∈ W^{m+1,2}(Ω)` built from `F`, the
  coefficients and the derivatives of the `∂_τ U`; the Leibniz estimate bounds the seminorms of
  `z`, and dividing by `ρ` bounds those of `∂_e ∂_e U`.
* **Assembly.** Every first derivative of `U` is `⟪e, y⟫ ∂_e U + ∂_{P y} U` with `P y` tangential,
  and every first derivative of `∂_e U` is `⟪e, y⟫ ∂_e ∂_e U + ∂_e ∂_{P y} U`, so
  `|U|_{m+3,2} ≤ ∑ᵢ |∂ᵢU|_{m+2,2}` is bounded by the two previous steps.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorem 5.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.13.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The statement of the flat `H^{m+2}` estimate with constant `C`, which the induction on `m`
carries; it is `TauCeti.PDE.exists_value_eq_value_and_seminorm_le_of_mapsTo`. -/
private def FlatHigherOrderEstimate (m : ℕ) (M C : ℝ) : Prop :=
  ∀ (mu : Measure E) [mu.IsAddHaarMeasure] ⦃Omega : Opens E⦄ ⦃ν : E⦄ ⦃a : E → Matrix ι ι ℝ⦄
    ⦃lam Lam D : ℝ⦄ ⦃K : ℝ≥0⦄ ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p0 mu Omega 2⦄,
    ν ≠ 0 → Convex ℝ (Omega : Set E) →
    (∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega) →
    UniformlyEllipticOn (Omega : Set E) a lam Lam →
    LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega →
    (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
    Lam ≤ M * lam → (K : ℝ) ≤ M * lam →
    (∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ (Omega : Set E),
      ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam) →
    (∀ l (hl : l ≤ m), Wkp.seminorm m l hl F ≤ D * lam) →
    IsWeakSolutionDirichlet a 0 0 (Wkp.value m F) u →
    ∃ W : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) W = W1p.value (u : W1p mu Omega 2) ∧
      ∀ l (hl : l ≤ m + 2), Wkp.seminorm (m + 2) l hl W ≤ C * (D + ‖(u : W1p mu Omega 2)‖)

/-- The Leibniz sums of the estimate: for `l ≤ k`,
`n ^ (l + j) ∑_{s ≤ l} (l choose s) X Y ≤ (n + 1) ^ (k + j) 2 ^ k |X| Y` when `n, Y ≥ 0`. -/
private theorem pow_mul_sum_choose_mul_le {n X Y : ℝ} (hn : 0 ≤ n) (hY : 0 ≤ Y) {j l k : ℕ}
    (hl : l ≤ k) :
    n ^ (l + j) * ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * X * Y ≤
      (n + 1) ^ (k + j) * 2 ^ k * |X| * Y := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpow : n ^ (l + j) * 2 ^ l ≤ (n + 1) ^ (k + j) * 2 ^ k :=
    mul_le_mul ((pow_le_pow_left₀ hn (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))) (pow_le_pow_right₀ one_le_two hl)
      (by positivity) (by positivity)
  calc n ^ (l + j) * (2 ^ l * X * Y) = n ^ (l + j) * 2 ^ l * X * Y := by ring
    _ ≤ n ^ (l + j) * 2 ^ l * |X| * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self X) (by positivity)) hY
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (abs_nonneg X)) hY

/-- The entries of a coefficient field satisfying the bounds of the estimate represent elements
of `W^{m+1,∞}(Ω)` whose seminorms are all at most `M λ`: the entries are bounded by `Λ`, their
first derivatives by the Lipschitz constant `K`, and the higher ones by hypothesis. -/
private theorem exists_wkp_top_coefficient {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {a : E → Matrix ι ι ℝ} {lam Lam M : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega) {m : ℕ}
    (hsmooth : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega)
    (hΛ : Lam ≤ M * lam) (hKM : (K : ℝ) ≤ M * lam)
    (hb : ∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ (Omega : Set E),
      ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam) (i j : ι) :
    ∃ A : Wkp mu Omega ∞ (m + 1),
      (Wkp.value (m + 1) A : E → ℝ) =ᵐ[mu.restrict Omega] (fun x => a x i j) ∧
      ∀ l (hl : l ≤ m + 1), Wkp.seminorm (m + 1) l hl A ≤ M * lam := by
  refine Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn (m + 1)
    (by exact_mod_cast hsmooth i j) (fun _ _ => ha.upper_nonneg.trans hΛ) fun l hl x hx => ?_
  rcases l with _ | _ | l
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (ha.abs_apply_le hx i j).trans hΛ
  · rw [norm_iteratedFDeriv_one]
    exact (norm_fderiv_le_of_lipschitzOn ℝ (Omega.isOpen.mem_nhds hx)
      (lipschitzOnWith_apply_apply_of_matrixBilinearForm hK i j)).trans hKM
  · exact hb i j (l + 2) (by omega) hl x hx

/-- The base of the induction: the `H²` estimate up to the flat boundary. -/
private theorem flatHigherOrderEstimate_zero (M : ℝ) :
    ∃ C, 0 ≤ C ∧ FlatHigherOrderEstimate (ι := ι) 0 M C := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set c : ℝ := n ^ 2 * (n + 2) ^ 2 * (1 + |M|)
  have hc : 0 ≤ c := by positivity
  refine ⟨1 + c * (1 + |M|), by positivity, ?_⟩
  intro mu _ Omega ν a lam Lam D K F u hν _ hΩ ha hK _ hΛ hKM _ hF hu
  have hlam := ha.pos
  obtain ⟨U, hUu, hUn⟩ := ha.exists_lowerOrder_eq_and_norm_le_of_mapsTo hν hΩ hK hu
  have hF0 : ‖Wkp.value 0 F‖ ≤ D * lam :=
    (Wkp.seminorm_zero_apply 0 le_rfl F).symm.trans_le (hF 0 le_rfl)
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hF0) hlam
  set N := ‖(u : W1p mu Omega 2)‖
  have hN : 0 ≤ N := norm_nonneg _
  refine ⟨U, by rw [Wkp.value_succ, hUu]; exact Wkp.value_one _, fun l hl =>
    (Wkp.seminorm_le_norm hl U).trans (hUn.trans ?_)⟩
  -- `1 + Λ / λ ≤ 1 + |M|` and `(‖F‖ + K ‖u‖) / λ ≤ D + |M| ‖u‖`.
  have h₁ : 1 + Lam / lam ≤ 1 + |M| := by
    rw [add_le_add_iff_left, div_le_iff₀ hlam]
    exact hΛ.trans (mul_le_mul_of_nonneg_right (le_abs_self M) hlam.le)
  have h₂ : (‖Wkp.value 0 F‖ + K * N) / lam ≤ D + |M| * N := by
    rw [div_le_iff₀ hlam]
    have hK' : (K : ℝ) * N ≤ |M| * lam * N :=
      mul_le_mul_of_nonneg_right (hKM.trans (mul_le_mul_of_nonneg_right (le_abs_self M) hlam.le))
        hN
    nlinarith
  calc N + n ^ 2 * (n + 2) ^ 2 * (1 + Lam / lam) * ((‖Wkp.value 0 F‖ + K * N) / lam)
      ≤ N + c * (D + |M| * N) := by
        simp only [c]
        gcongr
    _ ≤ (1 + c * (1 + |M|)) * (D + N) := by
        nlinarith [mul_nonneg hc hD, mul_nonneg (mul_nonneg hc (abs_nonneg M)) hD,
          mul_nonneg hc hN, mul_nonneg (mul_nonneg hc (abs_nonneg M)) hN]

omit [DecidableEq ι] in
/-- The `H¹` norm of a function with the value of `∂_τ U`, for `U ∈ W^{k+2,2}(Ω)` and `‖τ‖ ≤ 1`,
is at most `|U|_{1,2} + |U|_{2,2}`. -/
private theorem norm_le_of_value_eq_lineDerivL {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {k : ℕ} (U : Wkp mu Omega 2 (k + 2)) {τ : E} (hτ1 : ‖τ‖ ≤ 1)
    {t : W1p mu Omega 2} (ht : W1p.value t = Wkp.value (k + 1) (Wkp.lineDerivL τ (k + 1) U)) :
    ‖t‖ ≤ Wkp.seminorm (k + 2) 1 (by omega) U + Wkp.seminorm (k + 2) 2 (by omega) U := by
  have h1 : (1 : ℕ) ≤ k + 1 := by omega
  have htT : t = Wkp.toOrderL h1 (Wkp.lineDerivL τ (k + 1) U) := by
    refine W1p.ext_value ?_
    rw [ht, ← Wkp.value_one, Wkp.value_toOrderL]
  have hτU : ∀ j (hj : j ≤ k + 1), Wkp.seminorm (k + 1) j hj (Wkp.lineDerivL τ (k + 1) U) ≤
      Wkp.seminorm (k + 2) (j + 1) (by omega) U := fun j hj =>
    (Wkp.seminorm_lineDerivL_le τ hj U).trans (mul_le_of_le_one_left (apply_nonneg _ _) hτ1)
  rw [htT]
  refine (Wkp.norm_le_sum_seminorm 1 _).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, add_zero]
  rw [Wkp.seminorm_toOrderL, Wkp.seminorm_toOrderL]
  linarith [hτU 0 (by omega), hτU 1 h1]

/-- **The tangential step.** Under the estimate of order `m` with constant `C ≥ 0`, let the data
be of order `m + 1`, let `u` be the value of `U ∈ W^{m+3,2}(Ω)` whose seminorms of order at most
`m + 2` are at most `Q`, and let `τ` be orthogonal to `ν` with `‖τ‖ ≤ 1`. Then the seminorms of
`∂_τ U` of order at most `m + 2` are at most
`C (D + ((n + 1) ^ (m + 3) 2 ^ (m + 1) |M| + 2) Q)`. -/
private theorem seminorm_lineDerivL_le_of_flatHigherOrderEstimate {m : ℕ} {M C : ℝ}
    (h : FlatHigherOrderEstimate (ι := ι) m M C) (hC : 0 ≤ C) {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {ν : E} {a : E → Matrix ι ι ℝ} {lam Lam D Q : ℝ}
    {K : ℝ≥0} {F : Wkp mu Omega 2 (m + 1)} {u : W1p0 mu Omega 2} (hν : ν ≠ 0)
    (hΩc : Convex ℝ (Omega : Set E))
    (hΩ : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega)
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hsmooth : ∀ i j, ContDiffOn ℝ (m + 2) (fun x => a x i j) Omega)
    (hΛ : Lam ≤ M * lam) (hKM : (K : ℝ) ≤ M * lam)
    (hb : ∀ i j l, 2 ≤ l → l ≤ m + 2 → ∀ x ∈ (Omega : Set E),
      ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam)
    (hF : ∀ l (hl : l ≤ m + 1), Wkp.seminorm (m + 1) l hl F ≤ D * lam)
    (hu : IsWeakSolutionDirichlet a 0 0 (Wkp.value (m + 1) F) u)
    (A : ι → ι → Wkp mu Omega ∞ (m + 2))
    (hA : ∀ i j, (Wkp.value (m + 2) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    (hAb : ∀ i j l (hl : l ≤ m + 2), Wkp.seminorm (m + 2) l hl (A i j) ≤ M * lam)
    (U : Wkp mu Omega 2 (m + 3)) (hU : Wkp.value (m + 3) U = W1p.value (u : W1p mu Omega 2))
    (hQ : ∀ l (hl : l ≤ m + 2), Wkp.seminorm (m + 3) l (hl.trans (Nat.le_succ _)) U ≤ Q)
    {τ : E} (hτ : ⟪τ, ν⟫_ℝ = 0) (hτ1 : ‖τ‖ ≤ 1) :
    ∀ l (hl : l ≤ m + 2), Wkp.seminorm (m + 2) l hl (Wkp.lineDerivL τ (m + 2) U) ≤
      C * (D + ((Fintype.card ι + 1 : ℝ) ^ (m + 3) * 2 ^ (m + 1) * |M| + 2) * Q) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hlam := ha.pos
  have hD : 0 ≤ D :=
    nonneg_of_mul_nonneg_left ((apply_nonneg _ _).trans (hF 0 (Nat.zero_le _))) hlam
  have hQ0 : 0 ≤ Q := (apply_nonneg _ _).trans (hQ 0 (Nat.zero_le _))
  set U₁ := Wkp.lowerOrder (m + 2) U
  have hU₁ : Wkp.value (m + 2) U₁ = W1p.value (u : W1p mu Omega 2) := by
    rw [← Wkp.value_succ, hU]
  -- `∂_τ u ∈ H¹₀(Ω)` solves the differentiated equation, with a forcing `G ∈ W^{m,2}(Ω)`.
  obtain ⟨t, ht⟩ := ha.exists_hasWeakLineDerivOn_of_mapsTo hν hΩc hΩ hK hu hτ
  obtain ⟨d, G, hd, hG, hGb⟩ :=
    exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_and_seminorm_le_of_wkp_top m A hA U₁
      hU₁ ((isWeakSolutionDirichlet_iff _ _).1 hu) τ (α := fun _ => M * lam) (β := fun _ => Q)
      (fun i j l hl => hAb i j l hl) fun l hl => by
        rw [Wkp.seminorm_lowerOrder]; exact hQ l hl
  obtain rfl : d = (t : W1p mu Omega 2) := W1p.ext_value (Lp.ext (hd.ae_eq ht))
  set D' := D + (n + 1) ^ (m + 3) * 2 ^ (m + 1) * |M| * Q
  have hGD : ∀ l (hl : l ≤ m), Wkp.seminorm m l hl G ≤ D' * lam := fun l hl => by
    have hX := pow_mul_sum_choose_mul_le (X := M * lam) (j := 2)
      (Nat.cast_nonneg (Fintype.card ι)) hQ0 (show l + 1 ≤ m + 1 by omega)
    rw [abs_mul, abs_of_pos hlam] at hX
    have hY : 0 ≤ D * lam + (n + 1) ^ (m + 1 + 2) * 2 ^ (m + 1) * (|M| * lam) * Q := by
      positivity
    have hGl := hGb l hl
    beta_reduce at hGl
    refine hGl.trans ((mul_le_mul_of_nonneg_left (add_le_add (hF (l + 1) _) hX)
      (norm_nonneg τ)).trans ((mul_le_of_le_one_left hY hτ1).trans_eq ?_))
    simp only [D']
    ring
  -- The estimate of order `m` for `∂_τ u`.
  obtain ⟨T, hT, hTb⟩ := h mu hν hΩc hΩ ha hK
    (fun i j => (hsmooth i j).of_le (by norm_cast; omega)) hΛ hKM
    (fun i j l hl2 hl x hx => hb i j l hl2 (by omega) x hx) hGD
    ((isWeakSolutionDirichlet_iff _ _).2 hG)
  have hTU : Wkp.lineDerivL τ (m + 2) U = T :=
    Wkp.lineDerivL_eq_of_hasWeakLineDerivOn (by rw [hU, hT]; exact ht)
  -- `‖∂_τ u‖_{H¹} ≤ |U|_{1,2} + |U|_{2,2} ≤ 2 Q`.
  have ht2 : ‖(t : W1p mu Omega 2)‖ ≤ 2 * Q :=
    (norm_le_of_value_eq_lineDerivL U hτ1 (by rw [hTU, hT])).trans
      (by linarith [hQ 1 (by omega), hQ 2 (by omega)])
  intro l hl
  rw [hTU]
  refine (hTb l hl).trans (mul_le_mul_of_nonneg_left ?_ hC)
  simp only [D']
  nlinarith

/-- The coefficient `ρ = ∑ᵢⱼ eᵢ eⱼ aⁱʲ = ⟪e, a e⟫` of the purely normal second derivative, for a
unit vector `e`, represents an element of `W^{k,∞}(Ω)` that is at least `λ` almost everywhere on
`Ω`, with seminorms at most `n² |M| λ` when those of the entries of `a` are at most `M λ`. -/
private theorem exists_wkp_top_rho {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {a : E → Matrix ι ι ℝ} {lam Lam M : ℝ} {k : ℕ} {e : E} (he : ‖e‖ = 1)
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam) (A : ι → ι → Wkp mu Omega ∞ k)
    (hA : ∀ i j, (Wkp.value k (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    (hAb : ∀ i j l (hl : l ≤ k), Wkp.seminorm k l hl (A i j) ≤ M * lam) :
    ∃ R : Wkp mu Omega ∞ k, (Wkp.value k R : E → ℝ) =ᵐ[mu.restrict Omega] (fun x =>
        ∑ i, ∑ j, (⟪e, EuclideanSpace.basisFun ι ℝ i⟫_ℝ *
          ⟪e, EuclideanSpace.basisFun ι ℝ j⟫_ℝ) • a x i j) ∧
      (∀ᵐ x ∂mu.restrict Omega, lam ≤ Wkp.value k R x) ∧
      ∀ l (hl : l ≤ k), Wkp.seminorm k l hl R ≤ (Fintype.card ι : ℝ) ^ 2 * |M| * lam := by
  set b := EuclideanSpace.basisFun ι ℝ
  set c : ι → ι → ℝ := fun i j => ⟪e, b i⟫_ℝ * ⟪e, b j⟫_ℝ
  have hc : ∀ i j, ‖c i j‖ ≤ 1 := fun i j => by
    rw [norm_mul]
    exact (mul_le_mul ((norm_inner_le_norm e (b i)).trans (by simp [he, b]))
      ((norm_inner_le_norm e (b j)).trans (by simp [he, b])) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hval : (Wkp.value k (∑ i, ∑ j, c i j • A i j) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => ∑ i, ∑ j, c i j • a x i j := by
    filter_upwards [Wkp.value_finsetSum_ae k Finset.univ fun i => ∑ j, c i j • A i j,
      Filter.eventually_all.2 fun i => Wkp.value_finsetSum_ae k Finset.univ fun j => c i j • A i j,
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
        Wkp.value_smul_ae k (c i j) (A i j),
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hA i j]
      with x h₁ h₂ h₃ h₄
    rw [h₁]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h₂ i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h₃ i j, Pi.smul_apply, h₄ i j]
  refine ⟨∑ i, ∑ j, c i j • A i j, hval, ?_, fun l hl => ?_⟩
  · filter_upwards [hval, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    rw [hx]
    exact ha.le_sum_sum_inner_mul_inner_smul he hxΩ
  -- Each term is at most `M λ ≤ |M| λ`, and there are `n²` of them.
  have hterm : ∀ i j, Wkp.seminorm k l hl (c i j • A i j) ≤ |M| * lam := fun i j => by
    rw [map_smul_eq_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) (hc i j)).trans ((hAb i j l hl).trans
      (mul_le_mul_of_nonneg_right (le_abs_self M) ha.pos.le))
  calc Wkp.seminorm k l hl (∑ i, ∑ j, c i j • A i j)
      ≤ ∑ i, ∑ j, Wkp.seminorm k l hl (c i j • A i j) :=
        (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
          (Finset.sum_le_sum fun i _ =>
            Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, |M| * lam := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [DecidableEq ι] in
/-- The Leibniz estimate in the form used below: if `z ∈ W^{k,2}(Ω)` is the product of `v` and
`w ∈ W^{k,∞}(Ω)`, whose seminorms of order at most `l ≤ k` are at most `Y ≥ 0` and `X`, then
`|z|_{l,2} ≤ (n + 1) ^ k 2 ^ k |X| Y`. -/
private theorem seminorm_le_of_value_ae_eq_mul {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {k l : ℕ} (hl : l ≤ k) {v z : Wkp mu Omega 2 k} {w : Wkp mu Omega ∞ k}
    {X Y : ℝ} (hz : (Wkp.value k z : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => Wkp.value k v x * Wkp.value k w x)
    (hw : ∀ s (hs : s ≤ l), Wkp.seminorm k s (hs.trans hl) w ≤ X)
    (hv : ∀ s (hs : s ≤ l), Wkp.seminorm k s (hs.trans hl) v ≤ Y) (hY : 0 ≤ Y) :
    Wkp.seminorm k l hl z ≤ ((Fintype.card ι : ℝ) + 1) ^ k * 2 ^ k * |X| * Y := by
  have h := Wkp.seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul hl hz
    (A := fun _ => X) (B := fun _ => Y) hw hv
  beta_reduce at h
  rw [finrank_euclideanSpace] at h
  exact h.trans (pow_mul_sum_choose_mul_le (j := 0) (Nat.cast_nonneg _) hY hl)

omit [DecidableEq ι] in
/-- The second derivatives `⟪e, y⟫ ∂_e T (P w) + ∂_w T (P y)` of the equation other than the
purely normal one, for directions `w`, `y` of norm at most one and `P` the projection onto the
hyperplane orthogonal to the unit vector `e`, have seminorms at most `2 R` when the `T τ` along
the tangential `τ` of norm at most one have seminorms at most `R`. -/
private theorem seminorm_smul_lineDerivL_add_lineDerivL_le {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {k : ℕ} {e : E} (he : ‖e‖ = 1) (T : E → Wkp mu Omega 2 (k + 1)) {R : ℝ}
    (hR : ∀ τ, ⟪τ, e⟫_ℝ = 0 → ‖τ‖ ≤ 1 → ∀ l (hl : l ≤ k + 1), Wkp.seminorm (k + 1) l hl (T τ) ≤ R)
    {w y : E} (hw : ‖w‖ ≤ 1) (hy : ‖y‖ ≤ 1) {l : ℕ} (hl : l ≤ k) :
    Wkp.seminorm k l hl (⟪e, y⟫_ℝ • Wkp.lineDerivL e k (T ((ℝ ∙ e)ᗮ.starProjection w)) +
      Wkp.lineDerivL w k (T ((ℝ ∙ e)ᗮ.starProjection y))) ≤ 2 * R := by
  set P := (ℝ ∙ e)ᗮ.starProjection
  have hP : ∀ z, ⟪P z, e⟫_ℝ = 0 := inner_starProjection_orthogonal_singleton_eq_zero ℝ e
  have hPn : ∀ z, ‖z‖ ≤ 1 → ‖P z‖ ≤ 1 := fun z hz =>
    ((ℝ ∙ e)ᗮ.norm_starProjection_apply_le z).trans hz
  have hT₁ : Wkp.seminorm k l hl (Wkp.lineDerivL e k (T (P w))) ≤ R :=
    (Wkp.seminorm_lineDerivL_le e hl (T (P w))).trans
      (by rw [he, one_mul]; exact hR _ (hP _) (hPn w hw) _ _)
  have hT₂ : Wkp.seminorm k l hl (Wkp.lineDerivL w k (T (P y))) ≤ R :=
    (Wkp.seminorm_lineDerivL_le w hl (T (P y))).trans
      ((mul_le_of_le_one_left (apply_nonneg _ _) hw).trans (hR _ (hP _) (hPn y hy) _ _))
  have hey : ‖⟪e, y⟫_ℝ‖ ≤ 1 := (norm_inner_le_norm e y).trans (by rw [he, one_mul]; exact hy)
  refine (map_add_le_add _ _ _).trans ?_
  rw [map_smul_eq_mul]
  linarith [mul_le_of_le_one_left (apply_nonneg (Wkp.seminorm k l hl)
    (Wkp.lineDerivL e k (T (P w)))) hey]

omit [DecidableEq ι] in
/-- **The equation solved for the purely normal second derivative.** Let `e` be a unit vector,
let the entries of `a` be `C^{m+2}` and represent `Aⁱʲ ∈ W^{m+2,∞}(Ω)`, and let `u ∈ H¹₀(Ω)`, the
value of `U ∈ W^{m+2,2}(Ω)`, solve `-∂ᵢ(aⁱʲ ∂ⱼu) = F`, with derivatives `T τ` along the `τ`
orthogonal to `e`. If `Y₁ⁱʲ` and `Y₂ⁱʲ` are the products `(∂ⱼU) (∂ᵢAⁱʲ)` and `Rᵢⱼ Aⁱʲ`, where
`Rᵢⱼ = ⟪e, bⱼ⟫ ∂_e T (P bᵢ) + ∂ᵢ T (P bⱼ)` collects the second derivatives other than `∂_e ∂_e U`,
then `-F - ∑ᵢⱼ (Y₁ⁱʲ + Y₂ⁱʲ) = ρ ∂_e ∂_e U` almost everywhere for `ρ = ⟪e, a e⟫`. -/
private theorem ae_value_neg_add_sum_sum_eq_mul {m : ℕ} {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {a : E → Matrix ι ι ℝ} {F : Wkp mu Omega 2 (m + 1)} {u : W1p0 mu Omega 2}
    {e : E} (he : ‖e‖ = 1) (hsmooth : ∀ i j, ContDiffOn ℝ (m + 2) (fun x => a x i j) Omega)
    (hu : IsWeakSolutionDirichlet a 0 0 (Wkp.value (m + 1) F) u)
    (A : ι → ι → Wkp mu Omega ∞ (m + 2))
    (hA : ∀ i j, (Wkp.value (m + 2) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    (U : Wkp mu Omega 2 (m + 2)) (hU : Wkp.value (m + 2) U = W1p.value (u : W1p mu Omega 2))
    (T : E → Wkp mu Omega 2 (m + 2))
    (hT : ∀ τ, ⟪τ, e⟫_ℝ = 0 →
      HasWeakLineDerivOn mu Omega (Wkp.value (m + 2) U) (Wkp.value (m + 2) (T τ)) τ)
    {Y₁ Y₂ : ι → ι → Wkp mu Omega 2 (m + 1)}
    (hY₁ : ∀ i j, (Wkp.value (m + 1) (Y₁ i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x =>
      Wkp.value (m + 1) (Wkp.lineDerivL (EuclideanSpace.basisFun ι ℝ j) (m + 1) U) x *
        Wkp.value (m + 1) (Wkp.lineDerivL (EuclideanSpace.basisFun ι ℝ i) (m + 1) (A i j)) x)
    (hY₂ : ∀ i j, (Wkp.value (m + 1) (Y₂ i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x =>
      Wkp.value (m + 1) (⟪e, EuclideanSpace.basisFun ι ℝ j⟫_ℝ •
          Wkp.lineDerivL e (m + 1) (T ((ℝ ∙ e)ᗮ.starProjection (EuclideanSpace.basisFun ι ℝ i))) +
        Wkp.lineDerivL (EuclideanSpace.basisFun ι ℝ i) (m + 1)
          (T ((ℝ ∙ e)ᗮ.starProjection (EuclideanSpace.basisFun ι ℝ j)))) x *
        Wkp.value (m + 1) (Wkp.lowerOrder (m + 1) (A i j)) x) :
    (Wkp.value (m + 1) (-F + ∑ i, ∑ j, (-Y₁ i j + -Y₂ i j)) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => (∑ i, ∑ j, (⟪e, EuclideanSpace.basisFun ι ℝ i⟫_ℝ *
          ⟪e, EuclideanSpace.basisFun ι ℝ j⟫_ℝ) • a x i j) *
        Wkp.value m (Wkp.lineDerivL e m (Wkp.lineDerivL e (m + 1) U)) x := by
  set b := EuclideanSpace.basisFun ι ℝ with hb
  set D' : ι → Wkp mu Omega 2 (m + 1) := fun j => Wkp.lineDerivL (b j) (m + 1) U
  have hD : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value (u : W1p mu Omega 2))
      (W1p.value (Wkp.firstOrder m (D' j))) (b j) := fun j => by
    rw [Wkp.value_firstOrder, ← hU]; exact Wkp.hasWeakLineDerivOn_lineDerivL _ _ _
  -- The equation holds almost everywhere, since `u ∈ H²(Ω)`.
  have heq := ae_sum_sum_eq_neg_of_hasWeakLineDerivOn
    (fun i j => (hsmooth i j).of_le (by norm_cast; omega))
    (Wkp.locallyIntegrableOn_value (m + 1) F) hu.energyFormH1_ofTestFunctionₗ hD
  rw [← hb] at heq
  have hg₁ : ∀ᵐ x ∂mu.restrict Omega, ∀ j, ⟪W1p.gradient (u : W1p mu Omega 2) x, b j⟫_ℝ =
      Wkp.value (m + 1) (D' j) x := Filter.eventually_all.2 fun j => by
    filter_upwards [((W1p.hasWeakFDerivOn (u : W1p mu Omega 2)).hasWeakLineDerivOn (b j)).ae_eq
      (by simpa only [Wkp.value_firstOrder] using hD j)] with x hx
    rw [← hx, innerSL_apply_apply]
  -- The products, with the classical derivatives of the entries of `a`.
  have hY₁' : ∀ i j, (Wkp.value (m + 1) (Y₁ i j) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => fderiv ℝ (fun y => a y i j) x (b i) * Wkp.value (m + 1) (D' j) x := fun i j => by
    filter_upwards [hY₁ i j, Wkp.value_lineDerivL_ae_eq_of_contDiffOn (m + 1) (A i j) (b i)
      ((hsmooth i j).of_le (by norm_cast; omega)) (hA i j)] with x h₁ h₂
    rw [h₁, h₂, mul_comm]
  have hY₂' := fun i j => (hY₂ i j).trans (by
    filter_upwards [(Wkp.value_succ (m + 1) (A i j)) ▸ hA i j] with x h
    rw [h, mul_comm] : _ =ᵐ[mu.restrict Omega] fun x => a x i j * Wkp.value (m + 1)
      (⟪e, b j⟫_ℝ • Wkp.lineDerivL e (m + 1) (T ((ℝ ∙ e)ᗮ.starProjection (b i))) +
        Wkp.lineDerivL (b i) (m + 1) (T ((ℝ ∙ e)ᗮ.starProjection (b j)))) x)
  -- By the equation, `ρ ∂_e ∂_e u = -F - ∑ᵢⱼ ((∂ᵢaⁱʲ) ∂ⱼu + aⁱʲ Rᵢⱼ)`.
  filter_upwards [Wkp.ae_value_add_sum_eq (-F) Finset.univ Finset.univ (fun i j => -Y₁ i j)
      (fun i j => -Y₂ i j) (Wkp.ae_forall_value_neg_eq hY₁' _ _)
      (Wkp.ae_forall_value_neg_eq hY₂' _ _),
    Wkp.value_neg_ae (m + 1) F, heq, hg₁, Filter.eventually_all.2 fun i =>
      Filter.eventually_all.2 fun j =>
        Wkp.ae_inner_gradient_firstOrder_lineDerivL_eq he hT (b i) (b j)]
    with x hx hF' hx₀ hx₁ hx₂
  rw [hx, hF', Pi.neg_apply, ← hx₀]
  simp only [hx₁, D', hx₂, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The normal step.** Let `e` be a unit vector, let `F ∈ W^{m+1,2}(Ω)` have seminorms at most
`D λ`, let the entries of `a` be `C^{m+2}` and represent elements of `W^{m+2,∞}(Ω)` with seminorms
at most `M λ`, and let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = F`. Suppose `u` is the value of
`U ∈ W^{m+2,2}(Ω)` with seminorms at most `Q`, whose derivatives `T τ ∈ W^{m+2,2}(Ω)` along the
directions `τ` orthogonal to `e` with `‖τ‖ ≤ 1` have seminorms at most `R`. Then
`ρ ∂_e ∂_e u = z` almost everywhere for `ρ = ⟪e, a e⟫` and some `z ∈ W^{m+1,2}(Ω)` with

`|z|_{l,2} ≤ (D + n² (n + 1) ^ (m + 1) 2 ^ (m + 1) |M| (Q + 2 R)) λ` for `l ≤ m + 1`:

`z` is `-F` minus the terms of the equation other than `ρ ∂_e ∂_e u`, each a product that the
Leibniz estimate bounds. -/
private theorem exists_value_ae_eq_mul_and_seminorm_le {m : ℕ} {M : ℝ} {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {a : E → Matrix ι ι ℝ} {lam Lam D Q R : ℝ}
    {F : Wkp mu Omega 2 (m + 1)} {u : W1p0 mu Omega 2} {e : E} (he : ‖e‖ = 1)
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (hsmooth : ∀ i j, ContDiffOn ℝ (m + 2) (fun x => a x i j) Omega)
    (hF : ∀ l (hl : l ≤ m + 1), Wkp.seminorm (m + 1) l hl F ≤ D * lam)
    (hu : IsWeakSolutionDirichlet a 0 0 (Wkp.value (m + 1) F) u)
    (A : ι → ι → Wkp mu Omega ∞ (m + 2))
    (hA : ∀ i j, (Wkp.value (m + 2) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    (hAb : ∀ i j l (hl : l ≤ m + 2), Wkp.seminorm (m + 2) l hl (A i j) ≤ M * lam)
    (U : Wkp mu Omega 2 (m + 2)) (hU : Wkp.value (m + 2) U = W1p.value (u : W1p mu Omega 2))
    (hQ : ∀ l (hl : l ≤ m + 2), Wkp.seminorm (m + 2) l hl U ≤ Q)
    (T : E → Wkp mu Omega 2 (m + 2))
    (hT : ∀ τ, ⟪τ, e⟫_ℝ = 0 →
      HasWeakLineDerivOn mu Omega (Wkp.value (m + 2) U) (Wkp.value (m + 2) (T τ)) τ)
    (hR : ∀ τ, ⟪τ, e⟫_ℝ = 0 → ‖τ‖ ≤ 1 → ∀ l (hl : l ≤ m + 2), Wkp.seminorm (m + 2) l hl (T τ) ≤ R) :
    ∃ z : Wkp mu Omega 2 (m + 1), (Wkp.value (m + 1) z : E → ℝ) =ᵐ[mu.restrict Omega] (fun x =>
        (∑ i, ∑ j, (⟪e, EuclideanSpace.basisFun ι ℝ i⟫_ℝ *
          ⟪e, EuclideanSpace.basisFun ι ℝ j⟫_ℝ) • a x i j) *
        Wkp.value m (Wkp.lineDerivL e m (Wkp.lineDerivL e (m + 1) U)) x) ∧
      ∀ l (hl : l ≤ m + 1), Wkp.seminorm (m + 1) l hl z ≤
        (D + (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1 : ℝ) ^ (m + 1) * 2 ^ (m + 1) * |M| *
          (Q + 2 * R)) * lam := by
  set b := EuclideanSpace.basisFun ι ℝ
  set P := (ℝ ∙ e)ᗮ.starProjection
  have hlam := ha.pos
  -- The products `(∂ⱼU) (∂ᵢAⁱʲ)` and `Rᵢⱼ Aⁱʲ` in `W^{m+1,2}(Ω)`.
  choose Y₁ hY₁ using fun i j => Wkp.exists_value_ae_eq_mul_top (m + 1)
    (Wkp.lineDerivL (b j) (m + 1) U) (Wkp.lineDerivL (b i) (m + 1) (A i j))
  choose Y₂ hY₂ using fun i j => Wkp.exists_value_ae_eq_mul_top (m + 1)
    (⟪e, b j⟫_ℝ • Wkp.lineDerivL e (m + 1) (T (P (b i))) +
      Wkp.lineDerivL (b i) (m + 1) (T (P (b j)))) (Wkp.lowerOrder (m + 1) (A i j))
  refine ⟨-F + ∑ i, ∑ j, (-Y₁ i j + -Y₂ i j),
    ae_value_neg_add_sum_sum_eq_mul he hsmooth hu A hA U hU T hT hY₁ hY₂, fun l hl => ?_⟩
  -- The Leibniz estimate bounds each product.
  have hQ0 : 0 ≤ Q := (apply_nonneg _ _).trans (hQ 0 (Nat.zero_le _))
  have hML : |M * lam| = |M| * lam := by rw [abs_mul, abs_of_pos hlam]
  have hY : ∀ i j, Wkp.seminorm (m + 1) l hl (Y₁ i j) + Wkp.seminorm (m + 1) l hl (Y₂ i j) ≤
      ((Fintype.card ι : ℝ) + 1) ^ (m + 1) * 2 ^ (m + 1) * (|M| * lam) * (Q + 2 * R) :=
    fun i j => by
      have hb1 : ∀ k, ‖b k‖ ≤ 1 := fun k => by simp [b]
      have hR0 : 0 ≤ R := (apply_nonneg _ _).trans (hR _
        (inner_starProjection_orthogonal_singleton_eq_zero ℝ e (b i))
        (((ℝ ∙ e)ᗮ.norm_starProjection_apply_le (b i)).trans (hb1 i)) 0 (Nat.zero_le _))
      have h₁ := seminorm_le_of_value_ae_eq_mul hl (hY₁ i j) (X := M * lam) (Y := Q)
        (fun s hs => (Wkp.seminorm_lineDerivL_le (b i) _ (A i j)).trans
          ((mul_le_of_le_one_left (apply_nonneg _ _) (hb1 i)).trans (hAb i j _ _)))
        (fun s hs => (Wkp.seminorm_lineDerivL_le (b j) _ U).trans
          ((mul_le_of_le_one_left (apply_nonneg _ _) (hb1 j)).trans (hQ _ _))) hQ0
      have h₂ := seminorm_le_of_value_ae_eq_mul hl (hY₂ i j) (X := M * lam) (Y := 2 * R)
        (fun s hs => (Wkp.seminorm_lowerOrder _ (A i j)).trans_le (hAb i j _ _))
        (fun s hs => seminorm_smul_lineDerivL_add_lineDerivL_le he T hR (hb1 i) (hb1 j) _)
        (mul_nonneg zero_le_two hR0)
      rw [hML] at h₁ h₂
      linarith
  calc Wkp.seminorm (m + 1) l hl (-F + ∑ i, ∑ j, (-Y₁ i j + -Y₂ i j))
      ≤ Wkp.seminorm (m + 1) l hl F + ∑ i, ∑ j,
          (Wkp.seminorm (m + 1) l hl (Y₁ i j) + Wkp.seminorm (m + 1) l hl (Y₂ i j)) := by
        refine (map_add_le_add _ _ _).trans (add_le_add (map_neg_eq_map _ _).le ?_)
        refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
          (Finset.sum_le_sum fun i _ =>
            (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
              (Finset.sum_le_sum fun j _ => ?_))
        refine (map_add_le_add _ _ _).trans ?_
        rw [map_neg_eq_map, map_neg_eq_map]
    _ ≤ D * lam + ∑ _i : ι, ∑ _j : ι,
          ((Fintype.card ι : ℝ) + 1) ^ (m + 1) * 2 ^ (m + 1) * (|M| * lam) * (Q + 2 * R) :=
        add_le_add (hF l hl) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hY i j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [DecidableEq ι] in
/-- The last part of the induction step: if the derivatives of `U ∈ W^{m+3,2}(Ω)` along the unit
directions orthogonal to `e` have top seminorm at most `R` and `|∂_e ∂_e U|_{m+1,2} ≤ S`, then
`|U|_{m+3,2} ≤ n (n (S + R) + R)`. -/
private theorem seminorm_le_of_normal_of_tangential {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {m : ℕ} {e : E} (he : ‖e‖ = 1) (U : Wkp mu Omega 2 (m + 3)) {R S : ℝ}
    (hR : ∀ τ, ⟪τ, e⟫_ℝ = 0 → ‖τ‖ ≤ 1 →
      Wkp.seminorm (m + 2) (m + 2) le_rfl (Wkp.lineDerivL τ (m + 2) U) ≤ R)
    (hS : Wkp.seminorm (m + 1) (m + 1) le_rfl
      (Wkp.lineDerivL e (m + 1) (Wkp.lineDerivL e (m + 2) U)) ≤ S) :
    Wkp.seminorm (m + 3) (m + 3) le_rfl U ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (S + R) + R) := by
  set b := EuclideanSpace.basisFun ι ℝ
  set P := (ℝ ∙ e)ᗮ.starProjection
  have hP : ∀ z, ⟪P z, e⟫_ℝ = 0 := inner_starProjection_orthogonal_singleton_eq_zero ℝ e
  have hPb : ∀ i, ‖P (b i)‖ ≤ 1 := fun i =>
    ((ℝ ∙ e)ᗮ.norm_starProjection_apply_le (b i)).trans (by simp [b])
  have heb : ∀ i, ‖⟪e, b i⟫_ℝ‖ ≤ 1 := fun i =>
    (norm_inner_le_norm e (b i)).trans (by simp [he, b])
  -- Every direction splits into its normal and tangential parts.
  have hdir : ∀ (k : ℕ) (y : E) (V : Wkp mu Omega 2 (k + 1)),
      Wkp.lineDerivL y k V = ⟪e, y⟫_ℝ • Wkp.lineDerivL e k V + Wkp.lineDerivL (P y) k V :=
    fun k y V => by
      conv_lhs => rw [← inner_smul_add_starProjection_eq ℝ he y]
      rw [Wkp.lineDerivL_add_left, Wkp.lineDerivL_smul_left, add_apply, smul_apply]
  -- `|∂_e U|_{m+2} ≤ ∑ⱼ |∂ⱼ ∂_e U|_{m+1} ≤ n (S + R)`, with `∂_{P bⱼ} ∂_e U = ∂_e ∂_{P bⱼ} U`.
  have hDe : Wkp.seminorm (m + 2) (m + 2) le_rfl (Wkp.lineDerivL e (m + 2) U) ≤
      (Fintype.card ι : ℝ) * (S + R) := by
    have hj : ∀ j, Wkp.seminorm (m + 1) (m + 1) le_rfl
        (Wkp.lineDerivL (b j) (m + 1) (Wkp.lineDerivL e (m + 2) U)) ≤ S + R := fun j => by
      rw [hdir, Wkp.lineDerivL_comm (P (b j)) e]
      refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
      · rw [map_smul_eq_mul]
        exact (mul_le_of_le_one_left (apply_nonneg _ _) (heb j)).trans hS
      · exact (Wkp.seminorm_lineDerivL_le e le_rfl _).trans
          (by rw [he, one_mul]; exact hR _ (hP _) (hPb j))
    calc _ ≤ ∑ j, Wkp.seminorm (m + 1) (m + 1) le_rfl
          (Wkp.lineDerivL (b j) (m + 1) (Wkp.lineDerivL e (m + 2) U)) :=
          Wkp.seminorm_succ_self_le_sum_seminorm_lineDerivL b (m + 1) _
      _ ≤ ∑ _j : ι, (S + R) := Finset.sum_le_sum fun j _ => hj j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hi : ∀ i, Wkp.seminorm (m + 2) (m + 2) le_rfl (Wkp.lineDerivL (b i) (m + 2) U) ≤
      (Fintype.card ι : ℝ) * (S + R) + R := fun i => by
    rw [hdir]
    refine (map_add_le_add _ _ _).trans (add_le_add ?_ (hR _ (hP _) (hPb i)))
    rw [map_smul_eq_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) (heb i)).trans hDe
  calc _ ≤ ∑ i, Wkp.seminorm (m + 2) (m + 2) le_rfl (Wkp.lineDerivL (b i) (m + 2) U) :=
        Wkp.seminorm_succ_self_le_sum_seminorm_lineDerivL b (m + 2) U
    _ ≤ ∑ _i : ι, ((Fintype.card ι : ℝ) * (S + R) + R) := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The first part of the induction step: under the estimate of order `m`, a solution with data of
order `m + 1` is the value of some `U ∈ W^{m+3,2}(Ω)` whose seminorms of order at most `m + 2`
are at most `C (D + ‖u‖_{H¹})`. -/
private theorem exists_value_eq_value_and_seminorm_le_of_flatHigherOrderEstimate {m : ℕ}
    {M C : ℝ} (h : FlatHigherOrderEstimate (ι := ι) m M C) {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {ν : E} {a : E → Matrix ι ι ℝ} {lam Lam D : ℝ} {K : ℝ≥0}
    {F : Wkp mu Omega 2 (m + 1)} {u : W1p0 mu Omega 2} (hν : ν ≠ 0)
    (hΩc : Convex ℝ (Omega : Set E))
    (hΩ : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega)
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hsmooth : ∀ i j, ContDiffOn ℝ (m + 2) (fun x => a x i j) Omega)
    (hΛ : Lam ≤ M * lam) (hKM : (K : ℝ) ≤ M * lam)
    (hb : ∀ i j l, 2 ≤ l → l ≤ m + 2 → ∀ x ∈ (Omega : Set E),
      ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam)
    (hF : ∀ l (hl : l ≤ m + 1), Wkp.seminorm (m + 1) l hl F ≤ D * lam)
    (hu : IsWeakSolutionDirichlet a 0 0 (Wkp.value (m + 1) F) u) :
    ∃ U : Wkp mu Omega 2 (m + 3), Wkp.value (m + 3) U = W1p.value (u : W1p mu Omega 2) ∧
      ∀ l (hl : l ≤ m + 2), Wkp.seminorm (m + 3) l (hl.trans (Nat.le_succ _)) U ≤
        C * (D + ‖(u : W1p mu Omega 2)‖) := by
  -- `u ∈ H^{m+3}(Ω)`, and the estimate of order `m` bounds the seminorms of order `≤ m + 2`.
  obtain ⟨U, hU⟩ := ha.exists_value_eq_value_of_mapsTo_of_contDiffOn hν hΩc hΩ hK (m + 1)
    (fun i j => (hsmooth i j).of_le (by norm_cast)) (C := M * lam)
    (fun i j l hl2 hl x hx => hb i j l hl2 hl x hx) hu
  obtain ⟨W₁, hW₁, hW₁b⟩ := h mu hν hΩc hΩ ha hK
    (fun i j => (hsmooth i j).of_le (by norm_cast; omega)) hΛ hKM
    (fun i j l hl2 hl => hb i j l hl2 (by omega)) (F := Wkp.lowerOrder m F)
    (fun l hl => by rw [Wkp.seminorm_lowerOrder]; exact hF l _)
    (by rw [← Wkp.value_succ]; exact hu)
  have hUW : Wkp.lowerOrder (m + 2) U = W₁ :=
    Wkp.ext (m + 2) (by rw [← Wkp.value_succ, hU, hW₁])
  exact ⟨U, hU, fun l hl => by rw [← Wkp.seminorm_lowerOrder hl, hUW]; exact hW₁b l hl⟩

/-- The normal part of the induction step. Under the hypotheses of the normal step, let `u` be the
value of `U ∈ W^{m+3,2}(Ω)` whose seminorms of order at most `m + 2` are at most `Q` and whose
derivatives along the directions `τ` orthogonal to `e` with `‖τ‖ ≤ 1` have seminorms at most `R`.
Then `∂_e ∂_e U` is the quotient of some `z` by `ρ = ⟪e, a e⟫ ≥ λ`, and a bound `cd B` for such
quotients, valid when `|z|_{i,2} ≤ B λ`, gives
`|∂_e ∂_e U|_{m+1,2} ≤ cd (D + n² (n + 1) ^ (m + 1) 2 ^ (m + 1) |M| (Q + 2 R))`. -/
private theorem seminorm_lineDerivL_lineDerivL_le {m : ℕ} {M cd : ℝ} {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {a : E → Matrix ι ι ℝ} {lam Lam D Q R : ℝ}
    {F : Wkp mu Omega 2 (m + 1)} {u : W1p0 mu Omega 2} {e : E} (he : ‖e‖ = 1)
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (hsmooth : ∀ i j, ContDiffOn ℝ (m + 2) (fun x => a x i j) Omega)
    (hF : ∀ l (hl : l ≤ m + 1), Wkp.seminorm (m + 1) l hl F ≤ D * lam)
    (hu : IsWeakSolutionDirichlet a 0 0 (Wkp.value (m + 1) F) u)
    (A : ι → ι → Wkp mu Omega ∞ (m + 2))
    (hA : ∀ i j, (Wkp.value (m + 2) (A i j) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    (hAb : ∀ i j l (hl : l ≤ m + 2), Wkp.seminorm (m + 2) l hl (A i j) ≤ M * lam)
    (U : Wkp mu Omega 2 (m + 3)) (hU : Wkp.value (m + 3) U = W1p.value (u : W1p mu Omega 2))
    (hQ : ∀ l (hl : l ≤ m + 2), Wkp.seminorm (m + 3) l (hl.trans (Nat.le_succ _)) U ≤ Q)
    (hR : ∀ τ, ⟪τ, e⟫_ℝ = 0 → ‖τ‖ ≤ 1 → ∀ l (hl : l ≤ m + 2),
      Wkp.seminorm (m + 2) l hl (Wkp.lineDerivL τ (m + 2) U) ≤ R)
    (hdiv : ∀ ⦃z : Wkp mu Omega 2 (m + 1)⦄ ⦃w : Wkp mu Omega ∞ (m + 1)⦄ ⦃B : ℝ⦄,
      (Wkp.value (m + 1) z : E → ℝ) =ᵐ[mu.restrict Omega] (fun x => Wkp.value (m + 1)
        (Wkp.lineDerivL e (m + 1) (Wkp.lineDerivL e (m + 2) U)) x * Wkp.value (m + 1) w x) →
      (∀ᵐ x ∂mu.restrict Omega, lam ≤ Wkp.value (m + 1) w x) →
      (∀ i (hi : i ≤ m + 1), 1 ≤ i →
        Wkp.seminorm (m + 1) i hi w ≤ (Fintype.card ι : ℝ) ^ 2 * |M| * lam) →
      (∀ i (hi : i ≤ m + 1), Wkp.seminorm (m + 1) i hi z ≤ B * lam) →
      Wkp.seminorm (m + 1) (m + 1) le_rfl
        (Wkp.lineDerivL e (m + 1) (Wkp.lineDerivL e (m + 2) U)) ≤ cd * B) :
    Wkp.seminorm (m + 1) (m + 1) le_rfl (Wkp.lineDerivL e (m + 1) (Wkp.lineDerivL e (m + 2) U)) ≤
      cd * (D + (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1 : ℝ) ^ (m + 1) * 2 ^ (m + 1) *
        |M| * (Q + 2 * R)) := by
  set U₁ := Wkp.lowerOrder (m + 2) U
  have hU₁ : Wkp.value (m + 2) U₁ = W1p.value (u : W1p mu Omega 2) := by
    rw [← Wkp.value_succ, hU]
  -- `ρ ∂_e ∂_e u = z`, with `ρ` represented in `W^{m+1,∞}(Ω)`.
  obtain ⟨z, hz, hzb⟩ := exists_value_ae_eq_mul_and_seminorm_le he ha hsmooth hF hu A hA hAb U₁
    hU₁ (fun l hl => by rw [Wkp.seminorm_lowerOrder]; exact hQ l hl)
    (fun τ => Wkp.lineDerivL τ (m + 2) U)
    (fun τ _ => by rw [← Wkp.value_succ]; exact Wkp.hasWeakLineDerivOn_lineDerivL τ (m + 2) U) hR
  obtain ⟨Rρ, hRρ, hRlam, hRb⟩ := exists_wkp_top_rho (M := M) he ha
    (fun i j => Wkp.lowerOrder (m + 1) (A i j))
    (fun i j => (Wkp.value_succ (m + 1) (A i j)) ▸ hA i j)
    (fun i j l hl => (Wkp.seminorm_lowerOrder hl (A i j)).trans_le (hAb i j l _))
  have hN : Wkp.value (m + 1) (Wkp.lineDerivL e (m + 1) (Wkp.lineDerivL e (m + 2) U)) =
      Wkp.value m (Wkp.lineDerivL e m (Wkp.lineDerivL e (m + 1) U₁)) := by
    rw [Wkp.value_succ, Wkp.lowerOrder_lineDerivL, Wkp.lowerOrder_lineDerivL]
  exact hdiv (by filter_upwards [hz, hRρ] with x h₁ h₂; rw [h₁, h₂, hN, mul_comm]) hRlam
    (fun i hi _ => hRb i hi) hzb

/-- The induction step: the estimate of order `m` for `u` and for its tangential derivatives, and
the equation solved for the purely normal second derivative, give the estimate of order
`m + 1`. -/
private theorem flatHigherOrderEstimate_succ {m : ℕ} {M C : ℝ} (hC : 0 ≤ C)
    (h : FlatHigherOrderEstimate (ι := ι) m M C) :
    ∃ C', 0 ≤ C' ∧ FlatHigherOrderEstimate (ι := ι) (m + 1) M C' := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set κ₁ : ℝ := (n + 1) ^ (m + 3) * 2 ^ (m + 1) * |M| + 2
  set CT : ℝ := C * (1 + κ₁ * C)
  set κ₂ : ℝ := n ^ 2 * (n + 1) ^ (m + 1) * 2 ^ (m + 1) * |M|
  obtain ⟨cd, hcd, hdiv⟩ :=
    @Wkp.exists_forall_seminorm_le_of_value_ae_eq_mul_of_le E _ _ _ _ _ (m + 1) (n ^ 2 * |M|)
  set CN : ℝ := cd * (1 + κ₂ * (C + 2 * CT))
  refine ⟨C + n * (n * (CN + CT) + CT), by positivity, ?_⟩
  intro mu _ Omega ν a lam Lam D K F u hν hΩc hΩ ha hK hsmooth hΛ hKM hb hF hu
  have hD : 0 ≤ D :=
    nonneg_of_mul_nonneg_left ((apply_nonneg _ _).trans (hF 0 (Nat.zero_le _))) ha.pos
  set X := D + ‖(u : W1p mu Omega 2)‖
  have hDX : D ≤ X := le_add_of_nonneg_right (norm_nonneg _)
  have hX : 0 ≤ X := hD.trans hDX
  have hsmooth' : ∀ i j, ContDiffOn ℝ (m + 2) (fun x => a x i j) Omega := fun i j =>
    (hsmooth i j).of_le (by norm_cast)
  obtain ⟨U, hU, hQ⟩ := exists_value_eq_value_and_seminorm_le_of_flatHigherOrderEstimate h hν hΩc
    hΩ ha hK hsmooth' hΛ hKM hb hF hu
  choose A hA hAb using exists_wkp_top_coefficient (mu := mu) ha hK (m := m + 1) hsmooth hΛ hKM hb
  -- The tangential derivatives.
  have hT : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ‖τ‖ ≤ 1 → ∀ l (hl : l ≤ m + 2),
      Wkp.seminorm (m + 2) l hl (Wkp.lineDerivL τ (m + 2) U) ≤ CT * X := fun τ hτ hτ1 l hl =>
    (seminorm_lineDerivL_le_of_flatHigherOrderEstimate h hC hν hΩc hΩ ha hK hsmooth' hΛ hKM hb
      hF hu A hA hAb U hU hQ hτ hτ1 l hl).trans (by
        calc C * (D + κ₁ * (C * X)) ≤ C * (X + κ₁ * (C * X)) := by gcongr
          _ = CT * X := by simp only [CT]; ring)
  -- The purely normal second derivative, along the unit normal `e`.
  set e : E := ‖ν‖⁻¹ • ν
  have he : ‖e‖ = 1 := norm_smul_inv_norm hν
  have heν : ∀ τ, ⟪τ, e⟫_ℝ = 0 → ⟪τ, ν⟫_ℝ = 0 := fun τ hτ => by
    rw [real_inner_smul_right] at hτ
    exact (mul_eq_zero.1 hτ).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hν))
  have hS := (seminorm_lineDerivL_lineDerivL_le he ha hsmooth' hF hu A hA hAb U hU hQ
    (fun τ hτ hτ1 => hT τ (heν τ hτ) hτ1)
    fun z w B hz hw hwb hzb => hdiv mu Omega 2 ha.pos hz hw hwb hzb (m + 1) le_rfl).trans
      (show cd * (D + κ₂ * (C * X + 2 * (CT * X))) ≤ CN * X by
        rw [show CN * X = cd * (X + κ₂ * (C * X + 2 * (CT * X))) by simp only [CN]; ring]
        gcongr)
  -- Assembly.
  refine ⟨U, hU, fun l hl => ?_⟩
  rcases Nat.lt_or_ge l (m + 3) with hlt | hge
  · exact (hQ l (by omega)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hX)
  obtain rfl : l = m + 3 := le_antisymm hl hge
  refine (seminorm_le_of_normal_of_tangential he U (R := CT * X) (fun τ hτ hτ1 =>
    hT τ (heν τ hτ) hτ1 _ le_rfl) hS).trans ?_
  calc n * (n * (CN * X + CT * X) + CT * X) = n * (n * (CN + CT) + CT) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hX

/-! ### The estimate -/

/-- **The `H^{m+2}` estimate up to a flat boundary, uniformly in the coefficients** (Evans, §6.3.2,
Theorem 5; Gilbarg–Trudinger, Theorem 8.13, flat case). Fix `m` and `M`. There is a constant
`C`, depending only on the dimension `n`, on `m` and on `M`, with the following property. Let
`ν ≠ 0` and let `Ω` be convex and mapped into itself by every translation orthogonal to `ν`, as a
half-space `{x | c < ⟪x, ν⟫}` or a slab is. Let `a` be uniformly elliptic on `Ω` with constants
`λ ≤ Λ`, with `x ↦ a(x)` `K`-Lipschitz on `Ω` as a bilinear form, and with entries of class
`C^{m+1}` on `Ω`, and suppose that

`Λ ≤ M λ`, `K ≤ M λ` and `‖Dˡ aⁱʲ(x)‖ ≤ M λ` on `Ω` for `2 ≤ l ≤ m + 1`,

and that `F ∈ W^{m,2}(Ω)` has `|F|_{l,2} ≤ D λ` for `l ≤ m`. Let `u ∈ H¹₀(Ω)` be a weak solution
of the Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼu) = F`. Then `u` is the value of some `W ∈ W^{m+2,2}(Ω)`
with

`|W|_{l,2} ≤ C (D + ‖u‖_{H¹(Ω)})` for every `l ≤ m + 2`.

The constant does not depend on `Ω`, `ν`, `λ` or the coefficients beyond these bounds, and it is
quantitative in `u`, as it must be, since the equation with `F = 0` is invariant under
`u ↦ t u`. No regularity of `∂Ω` is assumed. The regularity alone is
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_of_mapsTo_of_contDiffOn`. -/
theorem exists_value_eq_value_and_seminorm_le_of_mapsTo (m : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure E) [mu.IsAddHaarMeasure] ⦃Omega : Opens E⦄ ⦃ν : E⦄
      ⦃a : E → Matrix ι ι ℝ⦄ ⦃lam Lam D : ℝ⦄ ⦃K : ℝ≥0⦄ ⦃F : Wkp mu Omega 2 m⦄
      ⦃u : W1p0 mu Omega 2⦄,
      ν ≠ 0 → Convex ℝ (Omega : Set E) →
      (∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) Omega Omega) →
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
      Lam ≤ M * lam → (K : ℝ) ≤ M * lam →
      (∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ (Omega : Set E),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam) →
      (∀ l (hl : l ≤ m), Wkp.seminorm m l hl F ≤ D * lam) →
      IsWeakSolutionDirichlet a 0 0 (Wkp.value m F) u →
      ∃ W : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) W = W1p.value (u : W1p mu Omega 2) ∧
        ∀ l (hl : l ≤ m + 2), Wkp.seminorm (m + 2) l hl W ≤
          C * (D + ‖(u : W1p mu Omega 2)‖) := by
  -- The statement is `FlatHigherOrderEstimate m M C`, proved by induction on `m`.
  induction m with
  | zero => exact flatHigherOrderEstimate_zero M
  | succ m ih =>
    obtain ⟨C, hC, h⟩ := ih
    exact flatHigherOrderEstimate_succ hC h

/-- **The `H^{m+2}` estimate up to the boundary of a half-space, uniformly in the coefficients.**
The case `Ω = {x | c < ⟪x, ν⟫}` of `TauCeti.PDE.exists_value_eq_value_and_seminorm_le_of_mapsTo`:
for fixed `m` and `M` one constant `C`, depending only on the dimension, `m` and `M`, gives
`|W|_{l,2} ≤ C (D + ‖u‖_{H¹(Ω)})` for `l ≤ m + 2` under the bounds `Λ ≤ M λ`, `K ≤ M λ`,
`‖Dˡ aⁱʲ‖ ≤ M λ` (`2 ≤ l ≤ m + 1`) and `|F|_{l,2} ≤ D λ` (`l ≤ m`). -/
theorem exists_value_eq_value_and_seminorm_le_of_halfSpace (m : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure E) [mu.IsAddHaarMeasure] ⦃Omega : Opens E⦄ ⦃ν : E⦄ ⦃c : ℝ⦄
      ⦃a : E → Matrix ι ι ℝ⦄ ⦃lam Lam D : ℝ⦄ ⦃K : ℝ≥0⦄ ⦃F : Wkp mu Omega 2 m⦄
      ⦃u : W1p0 mu Omega 2⦄,
      ν ≠ 0 → (∀ x, x ∈ Omega ↔ c < ⟪x, ν⟫_ℝ) →
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
      Lam ≤ M * lam → (K : ℝ) ≤ M * lam →
      (∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ (Omega : Set E),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam) →
      (∀ l (hl : l ≤ m), Wkp.seminorm m l hl F ≤ D * lam) →
      IsWeakSolutionDirichlet a 0 0 (Wkp.value m F) u →
      ∃ W : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) W = W1p.value (u : W1p mu Omega 2) ∧
        ∀ l (hl : l ≤ m + 2), Wkp.seminorm (m + 2) l hl W ≤
          C * (D + ‖(u : W1p mu Omega 2)‖) := by
  obtain ⟨C, hC, h⟩ := exists_value_eq_value_and_seminorm_le_of_mapsTo (ι := ι) m M
  exact ⟨C, hC, fun mu _ Omega ν c a lam Lam D K F u hν hΩ => h mu hν (convex_of_halfSpace hΩ)
    (fun _ hτ => mapsTo_add_smul_of_halfSpace hΩ hτ)⟩

end PDE

end TauCeti
