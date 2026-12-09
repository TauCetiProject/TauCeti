/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.PDE.Ellipticity.Extension
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Regularity.HalfSpace.HigherOrder.Estimate
import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Wkp.Extension.Estimate

/-!
# The local `H^{m+2}` estimate at a flat boundary, uniformly in the coefficients

Let `H` be a half-space `{x | c₀ < ⟪x, ν⟫}`, or more generally a convex open set mapped into itself
by every translation orthogonal to `ν ≠ 0`, and let `Ω` and `U` be open with `Ω ∩ U = H ∩ U`:
inside `U`, the boundary of `Ω` is flat. Let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`, with `F ∈ W^{m,2}(Ω)`, vanishing on `∂Ω ∩ U`, where `a` is uniformly
elliptic with constants `λ ≤ Λ` on `Ω ∩ U`, `K`-Lipschitz there, with entries of class `C^{m+1}`.
Near a flat boundary portion `u` is `H^{m+2}`
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_mapsTo`). This file proves
the estimate that goes with it, with a constant that depends on the coefficients only through
their bounds (`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mapsTo`, with the
half-space case `TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_halfSpace`): for
`V` with compact closure in `U`, if

`Λ ≤ M λ`, `K ≤ M λ`, `‖Dˡ aⁱʲ‖ ≤ M λ` on `Ω ∩ U` (`2 ≤ l ≤ m + 1`) and `‖F‖ ≤ D λ`,

then `‖u‖_{W^{m+2,2}(Ω ∩ V)} ≤ C (D + ‖u‖_{H¹(Ω)})` with `C` depending only on the dimension, `m`,
`M`, `H`, `U` and `V`. It is the local form of the flat estimate
`TauCeti.PDE.exists_value_eq_value_and_seminorm_le_of_mapsTo`, which needs `u ∈ H¹₀(H)` and a field
defined on all of `H`. Flattening a boundary of class `C^{m+2}` in a chart leads to it: this is the
flat input of the global `H^{m+2}` estimate up to a curved boundary (Evans, §6.3.2, Theorem 5)
with a constant uniform in the coefficients.

## The argument

* **The field.** Near `closure V`, `a` agrees with `χ a + (1 - χ) λ I` for a fixed cutoff `χ`
  supported in `U`. This field is uniformly elliptic with constants `λ ≤ Λ` on `H`, and its
  derivatives of order at most `m + 1` are bounded on `H` by `(2 ^ (m + 1) N (M + 1) + 1) λ`, where
  `N` bounds the derivatives of `χ` (`TauCeti.PDE.norm_iteratedFDeriv_smul_add_one_sub_smul_le`).
* **The forcing.** For a fixed smooth compactly supported `ψ`, the forcing
  `ψ F - ⟨∇u, a ∇ψ⟩ - ⟨∇ψ, a ∇u⟩ - u div(a ∇ψ)` of the equation of `ψ u` is the value of some
  `h ∈ W^{k,2}(Ω)` with `‖h‖ ≤ C (‖F‖ + A ‖U‖)` when `u` is the first-order part of
  `U ∈ W^{k+1,2}(Ω)` and the derivatives of order at most `k + 1` of the entries of `a` are bounded
  by `A` (`TauCeti.PDE.exists_value_ae_eq_localizedForcing_and_norm_le`). The multipliers
  `a(eᵢ, ∇ψ) + a(∇ψ, eᵢ)` and `div(a ∇ψ)` are products of the entries of `a` and their first
  derivatives with fixed functions, so they lie in `W^{k,∞}(Ω)` with seminorms at most a fixed
  multiple of `A`, and the Leibniz estimate applies.
* **Induction on `m`.** Let `W` be open with `closure V ⊆ W` and `closure W ⊆ U`. The estimate of
  order `m - 1` on `W` bounds `u` in `W^{m+1,2}(Ω ∩ W)`. A cutoff `ψ` equal to one near
  `closure V` and supported in `W` turns `u` into a solution `ψ u ∈ H¹₀(H)` of an equation on
  `H` whose forcing, the zero extension of `h` above, has the same norm
  (`TauCeti.Wkp.exists_value_ae_eq_indicator_and_norm_eq_of_isClosed`). The flat estimate applies
  to it, and `ψ u = u` on `Ω ∩ V`. For `m = 0` the bound on `u` in `H¹(Ω ∩ W)` is `‖u‖` itself.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorem 5.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.13.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι


section Localization

variable {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega H U V W : Opens (EuclideanSpace ℝ ι)} {ν : EuclideanSpace ℝ ι}

/-- The zero extension `w` of a cutoff `ψ u` with `|ψ|, ‖∇ψ‖ ≤ N` has `‖w‖ ≤ 2 N ‖u‖`. -/
private theorem norm_coe_le_of_value_ae_eq_indicator (hΩH : Omega ≤ H) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {N : ℝ} (hN : 0 ≤ N) (hψN : ∀ x ∈ Omega, |ψ x| ≤ N)
    (hgradN : ∀ x ∈ Omega, ‖∇ ψ x‖ ≤ N) {u : W1p mu Omega 2}
    (hmem : W1p.contDiffSMul ψ hψ hN hψN hgradN u ∈ w1p0Submodule mu Omega 2) {w : W1p0 mu H 2}
    (hwv : W1p.value (w : W1p mu H 2) =ᵐ[mu.restrict H]
      (Omega : Set E).indicator fun x => ψ x * W1p.value u x) :
    ‖(w : W1p mu H 2)‖ ≤ 2 * N * ‖u‖ := by
  have hweq : w = W1p0.extendByZeroL hΩH ⟨_, hmem⟩ := by
    refine Subtype.ext (W1p.ext_value (Lp.ext ?_))
    filter_upwards [hwv, W1p.value_extendByZeroL_contDiffSMul_ae hΩH hψ hN _ _ _ hmem]
      with x h₁ h₂
    exact h₁.trans h₂.symm
  rw [Submodule.norm_coe, hweq, W1p0.norm_extendByZeroL]
  exact W1p.norm_contDiffSMul_le hψ hN _ _ _

/-- **One localization step of the flat estimate.** Let `Ω` agree inside `U` with an open set
`H` as in `TauCeti.PDE.exists_value_eq_value_and_seminorm_le_of_mapsTo`, let `W ⊆ U` be open and
let the closure of `V` be compact and contained in `W`. For a field `a` on the whole space whose
bounds on `H` are those of the flat estimate at order `k`, every solution `u` of
`-div(a ∇u) = F` on `Ω ∩ W`, vanishing on `∂Ω ∩ U`, whose restriction to `Ω ∩ W` is the
first-order part of some `U' ∈ W^{k+1,2}(Ω ∩ W)` with `‖U'‖ ≤ Q`, is `W^{k+2,2}` on `Ω ∩ V` with
norm at most `C (D + Q + ‖u‖)` when `‖F‖ ≤ D λ`. A fixed cutoff equal to one near `closure V` and
supported in `W` takes `u` to a solution on `H`, whose forcing is bounded by
`TauCeti.PDE.exists_value_ae_eq_localizedForcing_and_norm_le`. -/
private theorem exists_value_eq_value_restrictL_and_norm_le_of_cutoff [DecidableEq ι]
    (hν : ν ≠ 0) (hHc : Convex ℝ (H : Set E))
    (hH : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) H H)
    (hΩU : (Omega : Set E) ∩ U = (H : Set E) ∩ U) (hWU : (W : Set E) ⊆ U)
    (hV : IsCompact (closure (V : Set E))) (hVW : closure (V : Set E) ⊆ W) (k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃a : E → Matrix ι ι ℝ⦄ ⦃lam Lam D Q : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃F : Wkp mu (Omega ⊓ W) 2 k⦄ ⦃U' : Wkp mu (Omega ⊓ W) 2 (k + 1)⦄ ⦃u : W1p mu Omega 2⦄,
      UniformlyEllipticOn (H : Set E) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) H →
      (∀ i j, ContDiff ℝ (k + 1) fun x => a x i j) →
      (∃ M₀ : ℝ, ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M₀) →
      (∃ K₀ : ℝ≥0, LipschitzWith K₀ fun x => matrixBilinearForm (a x)) →
      Lam ≤ M * lam → (K : ℝ) ≤ M * lam →
      (∀ i j l, l ≤ k + 1 → ∀ x ∈ (H : Set E),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam) →
      ‖F‖ ≤ D * lam → ‖U'‖ ≤ Q →
      Wkp.firstOrder k U' = W1p.restrictL (inf_le_left : Omega ⊓ W ≤ Omega) u →
      (∀ v : W1p0 mu (Omega ⊓ W) 2,
        energyFormH1 a 0 0 (Wkp.firstOrder k U') (v : W1p mu (Omega ⊓ W) 2) =
          ∫ x in Omega ⊓ W, Wkp.value k F x * W1p.value (v : W1p mu (Omega ⊓ W) 2) x ∂mu) →
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 mu Omega 2,
          W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) →
      ∃ W' : Wkp mu (Omega ⊓ V) 2 (k + 2),
        Wkp.value (k + 2) W' =
          W1p.value (W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u) ∧
        ‖W'‖ ≤ C * (D + Q + ‖u‖) := by
  have hΩH : ∀ x ∈ (U : Set E), x ∈ (Omega : Set E) ↔ x ∈ (H : Set E) :=
    fun x hxU => by simpa only [mem_inter_iff, hxU, and_true] using Set.ext_iff.1 hΩU x
  have hΩ₁H : Omega ⊓ W ≤ H := fun x hx => (hΩH x (hWU hx.2)).1 hx.1
  -- A cutoff `ψ` equal to one near `closure V` and supported in `W`.
  obtain ⟨ψ, N, hψ, -, hψ1, hψc, hψs, hN, hψN, hgradN⟩ :=
    hV.exists_contDiff_cutoff_with_bounds W.isOpen hVW
  obtain ⟨Cf, hCf, hforce⟩ :=
    exists_value_ae_eq_localizedForcing_and_norm_le (mu := mu) (Omega := Omega ⊓ W) k hψ hψc
  obtain ⟨Cs, hCs, hflat⟩ := exists_value_eq_value_and_seminorm_le_of_mapsTo (ι := ι) k M
  refine ⟨(k + 3) * Cs * (Cf * (1 + |M|) + 2 * N), by positivity, ?_⟩
  intro a lam Lam D Q K F U' u ha hK hsmooth ⟨M₀, hM₀⟩ ⟨K₀, hK₀⟩ hΛ hKM hbd hF hQ hU' hu hu0
  have hlam := ha.pos
  have hM : 0 ≤ M := by nlinarith [ha.le]
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg F).trans hF) hlam
  -- The cutoff `ψ u`, extended by zero, solves an equation on `H` with forcing `G`.
  obtain ⟨h, hh, hhle⟩ := hforce (a := a) (A := M * lam) (by positivity)
    (fun i j => (hsmooth i j).contDiffOn) (fun i j l hl x hx => hbd i j l hl x (hΩ₁H hx)) F U'
  have hmem := W1p.contDiffSMul_restrictL_mem_w1p0Submodule hWU hu0 hψ hψc hψs hN hψN hgradN
  rw [← hU'] at hmem
  obtain ⟨w, G, hw, hwv, hGn⟩ := exists_isWeakSolutionDirichlet_value_ae_eq_indicator_and_norm_eq
    hM₀ hK₀ hΩ₁H hu hψ hψc (fun x hx => ⟨(hΩH x (hWU (hψs hx.1))).2 hx.2, hψs hx.1⟩) hN _ _ hmem hh
  -- The flat estimate on `H`, with `‖G‖ / λ ≤ Cf (D + M Q)` and `‖w‖ ≤ 2 N Q`.
  obtain ⟨W3, hW3, hW3s⟩ := hflat mu (D := ‖G‖ / lam) hν hHc hH ha hK
    (fun i j => (hsmooth i j).contDiffOn) hΛ hKM (fun i j l _ hl x hx => hbd i j l hl x hx)
    (fun l hl => (Wkp.seminorm_le_norm hl G).trans (by rw [div_mul_cancel₀ _ hlam.ne'])) hw
  have hwle := (norm_coe_le_of_value_ae_eq_indicator hΩ₁H hψ hN _ _ hmem hwv).trans
    (mul_le_mul_of_nonneg_left (hU' ▸ W1p.norm_restrictL_le _ u) (by positivity))
  have hGle : ‖G‖ / lam ≤ Cf * (D + M * Q) := by
    rw [div_le_iff₀ hlam, hGn]
    nlinarith [mul_le_mul_of_nonneg_left hF hCf, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ M * lam)) hCf]
  -- On `Ω ∩ V`, where `ψ = 1`, the restriction of `W3` has the value of `u`.
  have hVΩ₁ : Omega ⊓ V ≤ Omega ⊓ W := fun x hx => ⟨hx.1, subset_closure.trans hVW hx.2⟩
  refine ⟨Wkp.restrictL (hVΩ₁.trans hΩ₁H) (k + 2) W3,
    value_restrictL_eq_value_restrictL_of_eqOn_one inf_le_left hΩ₁H hVΩ₁
      (fun x hx => interior_subset (hψ1 (subset_closure hx))) (by rw [hW3, ← hU']; exact hwv),
    (Wkp.norm_restrictL_le _ (k + 2) W3).trans ((Wkp.norm_le_sum_seminorm _ W3).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun (j : Fin (k + 2 + 1)) _ => hW3s j j.is_le).trans ?_))⟩
  have hQ0 : 0 ≤ Q := (norm_nonneg U').trans hQ
  have h' : D + M * Q ≤ (1 + |M|) * (D + Q + ‖u‖) := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) hQ0, mul_nonneg (abs_nonneg M) hD,
      mul_nonneg (abs_nonneg M) (norm_nonneg u), norm_nonneg u]
  have h₁ : ‖G‖ / lam + ‖(w : W1p mu H 2)‖ ≤ (Cf * (1 + |M|) + 2 * N) * (D + Q + ‖u‖) := by
    nlinarith [mul_le_mul_of_nonneg_left h' hCf, mul_nonneg hN hD, mul_nonneg hN hQ0]
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ((k + 2 + 1 : ℕ) : ℝ) * (Cs * (‖G‖ / lam + ‖(w : W1p mu H 2)‖))
      ≤ ((k + 2 + 1 : ℕ) : ℝ) * (Cs * ((Cf * (1 + |M|) + 2 * N) * (D + Q + ‖u‖))) := by
        gcongr
    _ = _ := by push_cast; ring

/-- **The local estimate for a field on the whole space**, by induction on `m`. The case of
`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mapsTo` in which the coefficient field
is defined on the whole space, of class `C^{m+1}`, bounded and Lipschitz there, and satisfies the
bounds of the flat estimate on `H`. Each order applies
`exists_value_eq_value_restrictL_and_norm_le_of_cutoff` on a neighbourhood of `closure V`, to
the restriction of `u` given by the estimate of the previous order there. -/
private theorem exists_value_eq_value_restrictL_and_norm_le_of_contDiff [DecidableEq ι]
    (hν : ν ≠ 0) (hHc : Convex ℝ (H : Set E))
    (hH : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) H H)
    (hΩU : (Omega : Set E) ∩ U = (H : Set E) ∩ U) (m : ℕ) (M : ℝ) :
    ∀ ⦃V : Opens E⦄, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃a : E → Matrix ι ι ℝ⦄ ⦃lam Lam D : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄,
      UniformlyEllipticOn (H : Set E) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) H →
      (∀ i j, ContDiff ℝ (m + 1) fun x => a x i j) →
      (∃ M₀ : ℝ, ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M₀) →
      (∃ K₀ : ℝ≥0, LipschitzWith K₀ fun x => matrixBilinearForm (a x)) →
      Lam ≤ M * lam → (K : ℝ) ≤ M * lam →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (H : Set E),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam) →
      ‖F‖ ≤ D * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 mu Omega 2,
          W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) →
      ∃ W' : Wkp mu (Omega ⊓ V) 2 (m + 2),
        Wkp.value (m + 2) W' =
          W1p.value (W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u) ∧
        ‖W'‖ ≤ C * (D + ‖u‖) := by
  induction m with
  | zero =>
    intro V hV hVU
    obtain ⟨W', hWo, hVW, hWU, -⟩ := exists_open_between_and_isCompact_closure hV U.isOpen hVU
    set W : Opens E := ⟨W', hWo⟩
    obtain ⟨C, hC, hstep⟩ := exists_value_eq_value_restrictL_and_norm_le_of_cutoff (mu := mu)
      (W := W) hν hHc hH hΩU (subset_closure.trans hWU) hV hVW 0 M
    refine ⟨2 * C, by positivity,
      fun a lam Lam D K F u ha hK hsmooth hM₀ hK₀ hΛ hKM hbd hF hu hu0 => ?_⟩
    have hΩ₁ : Omega ⊓ W ≤ Omega := inf_le_left
    refine (hstep (U' := W1p.restrictL hΩ₁ u) (F := Wkp.restrictL hΩ₁ 0 F) ha hK hsmooth hM₀ hK₀
      hΛ hKM hbd ((Wkp.norm_restrictL_le hΩ₁ 0 F).trans hF) (W1p.norm_restrictL_le hΩ₁ u)
      (Wkp.firstOrder_zero _) (fun v =>
        (congrArg (fun z => energyFormH1 a 0 0 z (v : W1p mu (Omega ⊓ W) 2))
          (Wkp.firstOrder_zero (W1p.restrictL hΩ₁ u : Wkp mu (Omega ⊓ W) 2 1))).trans
          (energyFormH1_restrictL_eq_setIntegral_restrictL hΩ₁ hu v)) hu0).imp fun W hW =>
      ⟨hW.1, hW.2.trans (by
        nlinarith [mul_nonneg hC (nonneg_of_mul_nonneg_left ((norm_nonneg F).trans hF) ha.pos)])⟩
  | succ m ih =>
    intro V hV hVU
    obtain ⟨W', hWo, hVW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hV U.isOpen hVU
    set W : Opens E := ⟨W', hWo⟩
    obtain ⟨C₁, hC₁, hW⟩ := ih (V := W) hWc hWU
    obtain ⟨C₂, hC₂, hstep⟩ := exists_value_eq_value_restrictL_and_norm_le_of_cutoff (mu := mu)
      (W := W) hν hHc hH hΩU (subset_closure.trans hWU) hV hVW (m + 1) M
    refine ⟨C₂ * (2 + C₁), by positivity,
      fun a lam Lam D K F u ha hK hsmooth hM₀ hK₀ hΛ hKM hbd hF hu hu0 => ?_⟩
    have hΩ₁ : Omega ⊓ W ≤ Omega := inf_le_left
    have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg F).trans hF) ha.pos
    -- By the estimate of order `m`, `u` is `W^{m+2,2}` on `Ω ∩ W`.
    obtain ⟨U2, hU2v, hU2n⟩ := hW (F := Wkp.lowerOrder m F) ha hK
      (fun i j => (hsmooth i j).of_le (by exact_mod_cast Nat.le_succ (m + 1))) hM₀ hK₀ hΛ hKM
      (fun i j l hl => hbd i j l (hl.trans (Nat.le_succ _)))
      ((Wkp.norm_lowerOrder_le m F).trans hF) (fun v => by rw [← Wkp.value_succ]; exact hu v)
      hu0
    have hU2 : Wkp.firstOrder (m + 1) U2 = W1p.restrictL hΩ₁ u :=
      W1p.ext_value (by rw [Wkp.value_firstOrder, hU2v])
    obtain ⟨W3, hW3v, hW3n⟩ := hstep (U' := U2) (F := Wkp.restrictL hΩ₁ (m + 1) F) ha hK hsmooth
      hM₀ hK₀ hΛ hKM hbd ((Wkp.norm_restrictL_le hΩ₁ (m + 1) F).trans hF) hU2n hU2
      (fun v => by rw [hU2]; exact energyFormH1_restrictL_eq_setIntegral_restrictL hΩ₁ hu v) hu0
    refine ⟨W3, hW3v, hW3n.trans ?_⟩
    nlinarith [mul_nonneg hC₂ (norm_nonneg u), mul_nonneg hC₂ hD,
      mul_nonneg (mul_nonneg hC₂ hC₁) (norm_nonneg u), mul_nonneg (mul_nonneg hC₂ hC₁) hD]

/-- **The bounds of the blended field on the flat domain.** Let `χ` be a smooth cutoff with values
in `[0, 1]`, supported in `U`, with derivatives of order at most `m + 1` bounded by `N`, and let
`a` satisfy the hypotheses of `TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mapsTo`
with the constant `M`. Then `χ a + (1 - χ) λ I` satisfies on `H` the hypotheses of the flat
estimate at order `m`, with `M` replaced by `M' = M + (n² + 1) (2 ^ (m + 1) N (M + 1) + 1)`, and it
is of class `C^{m+1}`, bounded and Lipschitz on the whole space. -/
private theorem smul_add_one_sub_smul_bounds [DecidableEq ι] (hHc : Convex ℝ (H : Set E))
    (hΩU : (Omega : Set E) ∩ U = (H : Set E) ∩ U) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ U)
    {m : ℕ} {N : ℝ} (hN : ∀ l ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ l χ x‖ ≤ N)
    {a : E → Matrix ι ι ℝ} {lam Lam M : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn ((Omega : Set E) ∩ U) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) ((Omega : Set E) ∩ U))
    (hsmooth : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) U) (hΛ : Lam ≤ M * lam)
    (hKM : (K : ℝ) ≤ M * lam)
    (hbd : ∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ (Omega : Set E) ∩ U,
      ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam) :
    UniformlyEllipticOn (H : Set E) (fun x => χ x • a x + (1 - χ x) • (lam • 1 : Matrix ι ι ℝ))
      lam Lam ∧
    (∀ i j, ContDiff ℝ (m + 1) fun x => (χ x • a x + (1 - χ x) • (lam • 1 : Matrix ι ι ℝ)) i j) ∧
    (∃ M₀ : ℝ, ∀ x,
      ‖matrixBilinearForm (χ x • a x + (1 - χ x) • (lam • 1 : Matrix ι ι ℝ))‖ ≤ M₀) ∧
    (∃ K₀ : ℝ≥0, LipschitzWith K₀ fun x =>
      matrixBilinearForm (χ x • a x + (1 - χ x) • (lam • 1 : Matrix ι ι ℝ))) ∧
    ∃ K' : ℝ≥0, LipschitzOnWith K' (fun x =>
        matrixBilinearForm (χ x • a x + (1 - χ x) • (lam • 1 : Matrix ι ι ℝ))) H ∧
      Lam ≤ (M + ((Fintype.card ι : ℝ) ^ 2 + 1) * (2 ^ (m + 1) * N * (M + 1) + 1)) * lam ∧
      (K' : ℝ) ≤ (M + ((Fintype.card ι : ℝ) ^ 2 + 1) * (2 ^ (m + 1) * N * (M + 1) + 1)) * lam ∧
      ∀ i j l, l ≤ m + 1 → ∀ x ∈ (H : Set E),
        ‖iteratedFDeriv ℝ l (fun y => (χ y • a y + (1 - χ y) • (lam • 1 : Matrix ι ι ℝ)) i j) x‖
          ≤ (M + ((Fintype.card ι : ℝ) ^ 2 + 1) * (2 ^ (m + 1) * N * (M + 1) + 1)) * lam := by
  set B₀ : ℝ := 2 ^ (m + 1) * N * (M + 1) + 1
  set n : ℝ := (Fintype.card ι : ℝ)
  have hlam := ha.pos
  have hM : 0 ≤ M := by nlinarith [ha.le]
  have hB₀ : 0 ≤ B₀ := by have := (norm_nonneg _).trans (hN 0 (Nat.zero_le _) 0); positivity
  have hχH : tsupport χ ∩ H ⊆ (Omega : Set E) ∩ U := fun x hx => by
    have hx' : x ∈ (H : Set E) ∩ U := ⟨hx.2, hχs hx.1⟩
    rwa [← hΩU] at hx'
  obtain ⟨K₀, M₀, hsm, hK₀, -, hM₀⟩ := exists_lipschitzWith_contDiff_smul_add_one_sub_smul
    (k := m + 1) (Nat.succ_ne_zero m) (fun i j => by exact_mod_cast hsmooth i j) hχ hχc hχs
    (lam • 1)
  have hbd' : ∀ i j l, l ≤ m + 1 → ∀ x ∈ (H : Set E),
      ‖iteratedFDeriv ℝ l (fun y => (χ y • a y + (1 - χ y) • (lam • 1 : Matrix ι ι ℝ)) i j) x‖
        ≤ B₀ * lam := fun i j l hl x hx =>
    norm_iteratedFDeriv_smul_add_one_sub_smul_le (Omega.isOpen.inter U.isOpen) hχ hχH hN ha hK
      (fun i j => (hsmooth i j).mono inter_subset_right) hΛ hKM hbd i j hl hx
  have hK' : ((∑ _i : ι, ∑ _j : ι, (B₀ * lam).toNNReal : ℝ≥0) : ℝ) = n ^ 2 * (B₀ * lam) := by
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
    ring
  have h₁ : 0 ≤ n ^ 2 * B₀ * lam := by positivity
  refine ⟨ha.smul_add_one_sub_smul_smul_one hχI hχH, fun i j => by exact_mod_cast hsm i j,
    ⟨M₀, hM₀⟩, ⟨K₀, hK₀⟩, _, lipschitzOnWith_matrixBilinearForm_of_norm_fderiv_le hHc
      (fun i j x _ => ((hsm i j).differentiable (by simp)).differentiableAt) fun i j x hx => by
        simpa only [norm_iteratedFDeriv_one] using hbd' i j 1 (by omega) x hx,
    hΛ.trans (by nlinarith), by rw [hK']; nlinarith [mul_nonneg hM hlam.le],
    fun i j l hl x hx => (hbd' i j l hl x hx).trans (by nlinarith)⟩

/-- **The local `H^{m+2}` estimate near a flat part of the boundary, uniformly in the
coefficients.** Let `ν ≠ 0`, let `H` be a convex open set mapped into itself by every translation
orthogonal to `ν`, as a half-space `{x | c₀ < ⟪x, ν⟫}` is, and let `Ω` and `U` be open with
`Ω ∩ U = H ∩ U`. Fix `m`, `M` and an open `V` whose closure is compact and contained in `U`.
There is a constant `C` with the following property. Let `a` be uniformly elliptic on `Ω ∩ U`
with constants `λ ≤ Λ`, with `x ↦ a(x)` `K`-Lipschitz on `Ω ∩ U` as a bilinear form and entries
of class `C^{m+1}` on `U`, and suppose that

`Λ ≤ M λ`, `K ≤ M λ` and `‖Dˡ aⁱʲ‖ ≤ M λ` on `Ω ∩ U` for `2 ≤ l ≤ m + 1`.

Let `F ∈ W^{m,2}(Ω)` with `‖F‖ ≤ D λ`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω` such that `ψ u ∈ H¹₀(Ω)` for every smooth `ψ` compactly supported in
`U`: `u` vanishes on `∂Ω ∩ U`. Then the restriction of `u` to `Ω ∩ V` is the value of some
`W ∈ W^{m+2,2}(Ω ∩ V)` with

`‖W‖_{W^{m+2,2}(Ω ∩ V)} ≤ C (D + ‖u‖_{H¹(Ω)})`.

The constant depends only on the dimension, `m`, `M`, `H`, `U` and `V`, not on `λ` or on the
field beyond these bounds. The regularity alone is
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_mapsTo`, and the case
`m = 0` with fixed `λ, Λ, K` is `TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo`.

Near `closure V` the field agrees with `χ a + (1 - χ) λ I` for a fixed cutoff `χ`, whose
derivatives are bounded on `H` in terms of `M λ`
(`TauCeti.PDE.norm_iteratedFDeriv_smul_add_one_sub_smul_le`). For that field the estimate is
proved by induction on `m`: a fixed cutoff `ψ u` of the solution solves an equation on `H`
whose forcing is bounded by `TauCeti.PDE.exists_value_ae_eq_localizedForcing_and_norm_le`, using
the estimate of order `m - 1` on a larger neighbourhood, and the flat estimate
`TauCeti.PDE.exists_value_eq_value_and_seminorm_le_of_mapsTo` applies to it. -/
theorem exists_value_eq_value_restrictL_and_norm_le_of_mapsTo [DecidableEq ι] (hν : ν ≠ 0)
    (hHc : Convex ℝ (H : Set E)) (hH : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) H H)
    (hΩU : (Omega : Set E) ∩ U = (H : Set E) ∩ U) (hV : IsCompact (closure (V : Set E)))
    (hVU : closure (V : Set E) ⊆ U) (m : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃a : E → Matrix ι ι ℝ⦄ ⦃lam Lam D : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄,
      UniformlyEllipticOn ((Omega : Set E) ∩ U) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) ((Omega : Set E) ∩ U) →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) U) →
      Lam ≤ M * lam → (K : ℝ) ≤ M * lam →
      (∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ (Omega : Set E) ∩ U,
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam) →
      ‖F‖ ≤ D * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 mu Omega 2,
          W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) →
      ∃ W : Wkp mu (Omega ⊓ V) 2 (m + 2),
        Wkp.value (m + 2) W = W1p.value (W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u) ∧
        ‖W‖ ≤ C * (D + ‖u‖) := by
  -- A neighbourhood `U₂` of `closure V` with compact closure in `U`, and a cutoff `χ` equal to
  -- one near `closure U₂` and supported in `U`.
  obtain ⟨U₂', hU₂o, hVU₂, hU₂U, hU₂c⟩ := exists_open_between_and_isCompact_closure hV U.isOpen hVU
  set U₂ : Opens E := ⟨U₂', hU₂o⟩
  have hU₂U' : (U₂ : Set E) ⊆ U := subset_closure.trans hU₂U
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχs⟩ := hU₂c.exists_contDiff_cutoff U.isOpen hU₂U
  have hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => hχr (mem_range_self x)
  obtain ⟨Nχ, -, hNχb⟩ := hχc.exists_bound_iteratedFDeriv_of_contDiff (n := m + 1)
    (hχ.of_le (by exact_mod_cast le_top))
  -- The estimate for fields on the whole space, on `Ω₂ = Ω ∩ U₂`.
  set Ω₂ : Opens E := Omega ⊓ U₂
  have hΩ₂ : Ω₂ ≤ Omega := inf_le_left
  have hΩ₂U : (Ω₂ : Set E) ∩ U₂ = (H : Set E) ∩ U₂ := by
    ext x
    have h := Set.ext_iff.1 hΩU x
    exact ⟨fun hx => ⟨(h.1 ⟨hx.1.1, hU₂U' hx.2⟩).1, hx.2⟩,
      fun hx => ⟨⟨(h.2 ⟨hx.1, hU₂U' hx.2⟩).1, hx.2⟩, hx.2⟩⟩
  obtain ⟨C, hC, hcore⟩ := exists_value_eq_value_restrictL_and_norm_le_of_contDiff (mu := mu)
    (Omega := Ω₂) (U := U₂) hν hHc hH hΩ₂U m
    (M + ((Fintype.card ι : ℝ) ^ 2 + 1) * (2 ^ (m + 1) * Nχ * (M + 1) + 1)) hV hVU₂
  refine ⟨C, hC, fun a lam Lam D K F u ha hK hsmooth hΛ hKM hbd hF hu hu0 => ?_⟩
  -- The field `a' = χ a + (1 - χ) λ I`, which agrees with `a` on `U₂`.
  set a' : E → Matrix ι ι ℝ := fun x => χ x • a x + (1 - χ x) • (lam • 1 : Matrix ι ι ℝ)
  obtain ⟨ha', hsm, hM₀, hK₀, K', hLip, hΛ', hK', hbd'⟩ :=
    smul_add_one_sub_smul_bounds hHc hΩU hχ hχI hχc hχs hNχb ha hK hsmooth hΛ hKM hbd
  -- The estimate for `a'` on `Ω₂`, where it agrees with `a`.
  obtain ⟨W, hWv, hWn⟩ := hcore (a := a') (F := Wkp.restrictL hΩ₂ m F)
    (u := W1p.restrictL hΩ₂ u) ha' hLip hsm hM₀ hK₀ hΛ' hK' hbd'
    ((Wkp.norm_restrictL_le hΩ₂ m F).trans hF)
    (fun v => (energyFormH1_restrictL_eq_setIntegral_of_eqOn hΩ₂ (fun x hx => by
        have h1 : χ x = 1 := interior_subset (hχ1 (subset_closure hx.2))
        simp only [a', h1, one_smul, sub_self, zero_smul, add_zero]) hu v).trans
      (integral_congr_ae ((Wkp.value_restrictL_ae hΩ₂ m F).symm.mul EventuallyEq.rfl)))
    (fun _ hψ hψc hψs => W1p.exists_w1p0_value_ae_eq_mul_restrictL hU₂U' hu0 hψ hψc hψs)
  -- Since `V ⊆ U₂`, the sets `Ω ∩ V` and `Ω₂ ∩ V` agree.
  have hVV : Omega ⊓ V ≤ Ω₂ ⊓ V := fun x hx => ⟨⟨hx.1, hVU₂ (subset_closure hx.2)⟩, hx.2⟩
  refine ⟨Wkp.restrictL hVV (m + 2) W, Lp.ext ?_, (Wkp.norm_restrictL_le hVV (m + 2) W).trans
    (hWn.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (W1p.norm_restrictL_le hΩ₂ u)) hC))⟩
  filter_upwards [Wkp.value_restrictL_ae hVV (m + 2) W,
    ae_restrict_of_ae_restrict_of_subset hVV (W1p.value_restrictL_ae inf_le_left
      (W1p.restrictL hΩ₂ u)),
    ae_restrict_of_ae_restrict_of_subset (hVV.trans inf_le_left) (W1p.value_restrictL_ae hΩ₂ u),
    W1p.value_restrictL_ae (inf_le_left : Omega ⊓ V ≤ Omega) u] with x h1 h2 h3 h4
  rw [h1, hWv, h2, h3, h4]

/-- **The local `H^{m+2}` estimate near the boundary of a half-space, uniformly in the
coefficients.** The case `H = {x | c₀ < ⟪x, ν⟫}` of
`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mapsTo`: for `Ω ∩ U = H ∩ U` and `V`
with compact closure in `U`, one constant `C` gives
`‖u‖_{W^{m+2,2}(Ω ∩ V)} ≤ C (D + ‖u‖_{H¹(Ω)})` for every weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = F`
vanishing on `∂Ω ∩ U`, under the bounds `Λ ≤ M λ`, `K ≤ M λ`, `‖Dˡ aⁱʲ‖ ≤ M λ`
(`2 ≤ l ≤ m + 1`) on `Ω ∩ U` and `‖F‖_{W^{m,2}(Ω)} ≤ D λ`. -/
theorem exists_value_eq_value_restrictL_and_norm_le_of_halfSpace [DecidableEq ι] {c₀ : ℝ}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hΩU : (Omega : Set E) ∩ U = (H : Set E) ∩ U) (hV : IsCompact (closure (V : Set E)))
    (hVU : closure (V : Set E) ⊆ U) (m : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃a : E → Matrix ι ι ℝ⦄ ⦃lam Lam D : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃F : Wkp mu Omega 2 m⦄ ⦃u : W1p mu Omega 2⦄,
      UniformlyEllipticOn ((Omega : Set E) ∩ U) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) ((Omega : Set E) ∩ U) →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) U) →
      Lam ≤ M * lam → (K : ℝ) ≤ M * lam →
      (∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ (Omega : Set E) ∩ U,
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam) →
      ‖F‖ ≤ D * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 mu Omega 2,
          W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) →
      ∃ W : Wkp mu (Omega ⊓ V) 2 (m + 2),
        Wkp.value (m + 2) W = W1p.value (W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u) ∧
        ‖W‖ ≤ C * (D + ‖u‖) :=
  exists_value_eq_value_restrictL_and_norm_le_of_mapsTo hν (convex_of_halfSpace hH)
    (fun _ hτ => mapsTo_add_smul_of_halfSpace hH hτ) hΩU hV hVU m M

end Localization

end TauCeti.PDE
