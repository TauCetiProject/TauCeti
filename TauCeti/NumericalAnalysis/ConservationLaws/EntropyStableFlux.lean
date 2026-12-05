/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Entropy-conservative and entropy-stable numerical fluxes

For a system of conservation laws `∂ₜu + ∂ₓf(u) = 0` with states in a real inner product space
`V`, an entropy `η` with entropy variable `w = ∇η` and entropy flux `q`, the entropy flux potential
is `ψ(u) = ⟪w(u), f(u)⟫ - q(u)`. A two-point numerical flux `g` is *entropy conservative* if
`⟪w b - w a, g a b⟫ = ψ b - ψ a` for all states and *entropy stable* if `≤` holds. Tadmor's
numerical entropy flux is `G a b = ½⟪w a + w b, g a b⟫ - ½(ψ a + ψ b)`.

## Main definitions

* `TauCeti.entropyFluxPotential w f qf`: the potential `ψ = ⟪w, f⟫ - q`.
* `TauCeti.tadmorEntropyFlux w f qf g`: Tadmor's numerical entropy flux.
* `TauCeti.entropyConservativeFlux w f qf`: the scalar flux `(ψ b - ψ a) / (w b - w a)`, and `f a`
  on the diagonal.

## Main results

* `TauCeti.tadmorEntropyFlux_sub_sub_inner`: the three-point identity
  `G b c - G a b - ⟪w b, g b c - g a b⟫ = (D a b + D b c) / 2`, where
  `D a b = ⟪w b - w a, g a b⟫ - (ψ b - ψ a)` is the entropy defect at an interface.
* `TauCeti.inner_sub_sub_entropyFluxPotential_eq_add`: for a consistent flux `g` and a numerical
  entropy flux `G` consistent with `q`, the interface defect `D a b` is the sum of the cell
  defects of `G` at `(a, b, b)` and `(a, a, b)`.
* `TauCeti.entropyConservative_iff`, `TauCeti.entropyStable_iff`: a consistent flux is entropy
  conservative (stable) exactly when some numerical entropy flux consistent with `q` satisfies
  the cell entropy equality (inequality); Tadmor's flux is one.
* `TauCeti.hasDerivAt_entropy_le`: the semi-discrete cell entropy inequality along a solution of
  the conservative semi-discrete scheme with an entropy-stable flux.
* `TauCeti.hasDerivAt_entropyFluxPotential_real`: for a scalar law with `q' = w f'`, the potential
  has derivative `ψ' = f w'`.
* `TauCeti.sub_mul_entropyConservativeFlux`: the scalar flux `g*` is entropy conservative where
  `w` separates points.
* `TauCeti.entropyConservativeFlux_spec`: for a scalar law with strictly convex entropy, the
  flux `(ψ b - ψ a) / (w b - w a)` is continuous, equals the `η''`-weighted average of `f`, and is
  the only entropy-conservative flux off the diagonal.

## References

* E. Tadmor, *Entropy stability theory for difference approximations of nonlinear conservation
  laws and related time-dependent problems*, Acta Numerica 12 (2003), 451–512: (3.9)–(3.11) and
  Theorem 3.1 (pp. 463–464), (4.4) (p. 465) and Example 4.2 (p. 466).
* The scalar core of the cell entropy inequality is adapted from B. Braams, `lean-NASC`
  (https://github.com/bjbraams/lean-NASC), file `NASC/ConservationLaws/Basic.lean`, theorem
  `NASC.tadmor_cell_entropy_le`.
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti

section Tadmor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The entropy flux potential `ψ(u) = ⟪w(u), f(u)⟫ - q(u)` of an entropy variable `w`. -/
def entropyFluxPotential (w f : V → V) (qf : V → ℝ) (u : V) : ℝ := ⟪w u, f u⟫_ℝ - qf u

/-- Unfolds `entropyFluxPotential`. -/
theorem entropyFluxPotential_def (w f : V → V) (qf : V → ℝ) (u : V) :
    entropyFluxPotential w f qf u = ⟪w u, f u⟫_ℝ - qf u := (rfl)

/-- Tadmor's numerical entropy flux `½⟪w a + w b, g a b⟫ - ½(ψ a + ψ b)`. -/
noncomputable def tadmorEntropyFlux (w f : V → V) (qf : V → ℝ) (g : V → V → V) (a b : V) : ℝ :=
  ⟪w a + w b, g a b⟫_ℝ / 2 -
    (entropyFluxPotential w f qf a + entropyFluxPotential w f qf b) / 2

/-- Unfolds `tadmorEntropyFlux`. -/
theorem tadmorEntropyFlux_def (w f : V → V) (qf : V → ℝ) (g : V → V → V) (a b : V) :
    tadmorEntropyFlux w f qf g a b = ⟪w a + w b, g a b⟫_ℝ / 2 -
      (entropyFluxPotential w f qf a + entropyFluxPotential w f qf b) / 2 := (rfl)

/-- Tadmor's numerical entropy flux of a consistent flux is consistent with the entropy flux. -/
theorem tadmorEntropyFlux_self (w f : V → V) (qf : V → ℝ) {g : V → V → V}
    (hg : ∀ u, g u u = f u) (u : V) : tadmorEntropyFlux w f qf g u u = qf u := by
  simp only [tadmorEntropyFlux_def, entropyFluxPotential_def, hg, inner_add_left]
  ring

/-- **The three-point identity for Tadmor's flux.** The cell entropy defect
`G b c - G a b - ⟪w b, g b c - g a b⟫` is half the sum of the interface defects
`⟪w b - w a, g a b⟫ - (ψ b - ψ a)` and `⟪w c - w b, g b c⟫ - (ψ c - ψ b)`. -/
theorem tadmorEntropyFlux_sub_sub_inner (w f : V → V) (qf : V → ℝ) (g : V → V → V) (a b c : V) :
    tadmorEntropyFlux w f qf g b c - tadmorEntropyFlux w f qf g a b - ⟪w b, g b c - g a b⟫_ℝ =
      ((⟪w b - w a, g a b⟫_ℝ - (entropyFluxPotential w f qf b - entropyFluxPotential w f qf a)) +
        (⟪w c - w b, g b c⟫_ℝ -
          (entropyFluxPotential w f qf c - entropyFluxPotential w f qf b))) / 2 := by
  simp only [tadmorEntropyFlux_def, inner_add_left, inner_sub_left, inner_sub_right]
  ring

/-- **The interface defect as a sum of cell defects.** If `g` is consistent with `f` and `G` is
consistent with `q`, then the interface defect `⟪w b - w a, g a b⟫ - (ψ b - ψ a)` is the sum of
the cell defects `G c d - G b c - ⟪w c, g c d - g b c⟫` at `(a, b, b)` and at `(a, a, b)`. -/
theorem inner_sub_sub_entropyFluxPotential_eq_add (w f : V → V) (qf : V → ℝ) {g : V → V → V}
    {G : V → V → ℝ} (hG : ∀ u, G u u = qf u) (hg : ∀ u, g u u = f u) (a b : V) :
    ⟪w b - w a, g a b⟫_ℝ - (entropyFluxPotential w f qf b - entropyFluxPotential w f qf a) =
      (G b b - G a b - ⟪w b, g b b - g a b⟫_ℝ) + (G a b - G a a - ⟪w a, g a b - g a a⟫_ℝ) := by
  simp only [hG, hg, inner_sub_left, inner_sub_right, entropyFluxPotential_def]
  ring

/-- **Entropy-conservative fluxes** (Tadmor, Theorem 3.1). A consistent two-point flux satisfies
`⟪w b - w a, g a b⟫ = ψ b - ψ a` for all states exactly when the semi-discrete scheme has a
cell entropy equality with some consistent numerical entropy flux; Tadmor's flux is one. -/
theorem entropyConservative_iff (w f : V → V) (qf : V → ℝ) (g : V → V → V)
    (hg : ∀ u, g u u = f u) :
    (∀ a b, ⟪w b - w a, g a b⟫_ℝ = entropyFluxPotential w f qf b - entropyFluxPotential w f qf a) ↔
      ∃ G : V → V → ℝ, (∀ u, G u u = qf u) ∧ ∀ a b c, G b c - G a b = ⟪w b, g b c - g a b⟫_ℝ := by
  constructor
  · refine fun h ↦ ⟨tadmorEntropyFlux w f qf g, tadmorEntropyFlux_self w f qf hg, fun a b c ↦ ?_⟩
    linarith [tadmorEntropyFlux_sub_sub_inner w f qf g a b c, h a b, h b c]
  · rintro ⟨G, hG, hcell⟩ a b
    linarith [inner_sub_sub_entropyFluxPotential_eq_add w f qf hG hg a b, hcell a b b,
      hcell a a b]

/-- **Entropy-stable fluxes** (Tadmor, Theorem 3.1, the entropy-stable case). A consistent
two-point flux satisfies `⟪w b - w a, g a b⟫ ≤ ψ b - ψ a` for all states exactly when the
semi-discrete scheme has a cell entropy inequality with some consistent numerical entropy flux;
Tadmor's flux is one. -/
theorem entropyStable_iff (w f : V → V) (qf : V → ℝ) (g : V → V → V) (hg : ∀ u, g u u = f u) :
    (∀ a b, ⟪w b - w a, g a b⟫_ℝ ≤ entropyFluxPotential w f qf b - entropyFluxPotential w f qf a) ↔
      ∃ G : V → V → ℝ, (∀ u, G u u = qf u) ∧ ∀ a b c, G b c - G a b ≤ ⟪w b, g b c - g a b⟫_ℝ := by
  constructor
  · refine fun h ↦ ⟨tadmorEntropyFlux w f qf g, tadmorEntropyFlux_self w f qf hg, fun a b c ↦ ?_⟩
    linarith [tadmorEntropyFlux_sub_sub_inner w f qf g a b c, h a b, h b c]
  · rintro ⟨G, hG, hcell⟩ a b
    linarith [inner_sub_sub_entropyFluxPotential_eq_add w f qf hG hg a b, hcell a b b,
      hcell a a b]

/-- **The semi-discrete entropy inequality** (Tadmor, (3.9) and Theorem 3.1). Along a solution of
`u_j' = -(g(u_j, u_{j+1}) - g(u_{j-1}, u_j)) / Δx` with an entropy-stable flux, the entropy
`η` with gradient `w` satisfies `(η ∘ u_j)' ≤ -(G_{j+1/2} - G_{j-1/2}) / Δx` with Tadmor's flux.
Consistency of `g` is not needed. -/
theorem hasDerivAt_entropy_le (η : V → ℝ) (w f : V → V) (qf : V → ℝ) (g : V → V → V)
    (hη : ∀ u, HasFDerivAt η (innerSL ℝ (w u)) u)
    (hstab : ∀ a b, ⟪w b - w a, g a b⟫_ℝ ≤
      entropyFluxPotential w f qf b - entropyFluxPotential w f qf a)
    {Δx : ℝ} (hΔx : 0 < Δx) (u : ℝ → ℤ → V)
    (hu : ∀ t j, HasDerivAt (fun s => u s j) (-(1 / Δx) • (g (u t j) (u t (j + 1)) -
      g (u t (j - 1)) (u t j))) t) (t : ℝ) (j : ℤ) :
    ∃ d, HasDerivAt (fun s => η (u s j)) d t ∧
      d ≤ -(tadmorEntropyFlux w f qf g (u t j) (u t (j + 1)) -
        tadmorEntropyFlux w f qf g (u t (j - 1)) (u t j)) / Δx := by
  refine ⟨_, (hη (u t j)).comp_hasDerivAt t (hu t j), ?_⟩
  have hcell := tadmorEntropyFlux_sub_sub_inner w f qf g (u t (j - 1)) (u t j) (u t (j + 1))
  have h1 := hstab (u t (j - 1)) (u t j)
  have h2 := hstab (u t j) (u t (j + 1))
  rw [innerSL_apply_apply, inner_smul_right, le_div_iff₀ hΔx]
  field_simp
  linarith

end Tadmor

/-! ### The scalar entropy-conservative flux -/

/-- The scalar entropy-conservative flux `g*(a, b) = (ψ b - ψ a) / (w b - w a)`, and `f a`
on the diagonal. -/
noncomputable def entropyConservativeFlux (w f qf : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a = b then f a else
    (entropyFluxPotential (V := ℝ) w f qf b - entropyFluxPotential (V := ℝ) w f qf a) / (w b - w a)

/-- On the diagonal the scalar entropy-conservative flux is `f`. -/
@[simp]
theorem entropyConservativeFlux_self (w f qf : ℝ → ℝ) (a : ℝ) :
    entropyConservativeFlux w f qf a a = f a :=
  by simp [entropyConservativeFlux]

/-- Off the diagonal the scalar entropy-conservative flux is `(ψ b - ψ a) / (w b - w a)`. -/
theorem entropyConservativeFlux_of_ne (w f qf : ℝ → ℝ) {a b : ℝ} (h : a ≠ b) :
    entropyConservativeFlux w f qf a b =
      (entropyFluxPotential (V := ℝ) w f qf b - entropyFluxPotential (V := ℝ) w f qf a) /
        (w b - w a) :=
  by simp [entropyConservativeFlux, h]

/-- **The scalar flux is entropy conservative.** If `w a ≠ w b` whenever `a ≠ b`, then
`(w b - w a) g*(a, b) = ψ b - ψ a`. -/
theorem sub_mul_entropyConservativeFlux (w f qf : ℝ → ℝ) {a b : ℝ} (h : a ≠ b → w a ≠ w b) :
    (w b - w a) * entropyConservativeFlux w f qf a b =
      entropyFluxPotential (V := ℝ) w f qf b - entropyFluxPotential (V := ℝ) w f qf a := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [entropyConservativeFlux_of_ne w f qf hab,
      mul_div_cancel₀ _ (sub_ne_zero.mpr (h hab).symm)]

/-- The scalar entropy flux potential is `w u * f u - q u`. -/
theorem entropyFluxPotential_real (w f qf : ℝ → ℝ) (u : ℝ) :
    entropyFluxPotential (V := ℝ) w f qf u = w u * f u - qf u := by
  simp only [entropyFluxPotential_def, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **The derivative of the scalar entropy flux potential.** If `w'` is the derivative of `w`, `f`
is differentiable and `q' = w f'` at `u`, then `ψ' = f w'` at `u`. -/
theorem hasDerivAt_entropyFluxPotential_real {w f qf : ℝ → ℝ} {w' u : ℝ} (hw : HasDerivAt w w' u)
    (hf : DifferentiableAt ℝ f u) (hq : HasDerivAt qf (w u * deriv f u) u) :
    HasDerivAt (entropyFluxPotential (V := ℝ) w f qf) (f u * w') u := by
  rw [show entropyFluxPotential (V := ℝ) w f qf = fun u ↦ w u * f u - qf u from
    funext (entropyFluxPotential_real w f qf)]
  convert (hw.mul hf.hasDerivAt).sub hq using 1
  ring

/-- The scalar entropy-conservative flux is symmetric. -/
theorem entropyConservativeFlux_comm (w f qf : ℝ → ℝ) (a b : ℝ) :
    entropyConservativeFlux w f qf a b = entropyConservativeFlux w f qf b a := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · rw [entropyConservativeFlux_of_ne w f qf hab, entropyConservativeFlux_of_ne w f qf hab.symm,
      ← neg_sub (w a), ← neg_sub (entropyFluxPotential _ _ _ a), neg_div_neg_eq]

/-- **The flux is a mean value of `f`.** If `w` has positive derivative `w'` on an
order-connected set `I`, and `ψ' = f w'` on `I`, then for `a, b ∈ I` the flux
`g*(a, b) = (ψ b - ψ a) / (w b - w a)` is `f ξ` for some `ξ` between `a` and `b` (Cauchy's mean
value theorem). -/
theorem exists_mem_uIcc_entropyConservativeFlux_eq {w w' f qf : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hw : ∀ u ∈ I, HasDerivAt w (w' u) u) (hw' : ∀ u ∈ I, 0 < w' u)
    (hψ : ∀ u ∈ I, HasDerivAt (entropyFluxPotential (V := ℝ) w f qf) (f u * w' u) u)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∃ ξ ∈ uIcc a b, entropyConservativeFlux w f qf a b = f ξ := by
  wlog hab : a ≤ b generalizing a b
  · obtain ⟨ξ, hξ, h⟩ := this hb ha (le_of_not_ge hab)
    exact ⟨ξ, uIcc_comm a b ▸ hξ, entropyConservativeFlux_comm w f qf a b ▸ h⟩
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, left_mem_uIcc, entropyConservativeFlux_self w f qf a⟩
  have hsub : Icc a b ⊆ I := hI.out ha hb
  have hmono : StrictMonoOn w I := strictMonoOn_of_deriv_pos hI.convex
    (fun x hx ↦ (hw x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ (hw x (interior_subset hx)).deriv ▸ hw' x (interior_subset hx)
  obtain ⟨c, hc, hcw⟩ := exists_ratio_hasDerivAt_eq_ratio_slope w w' hab
    (fun x hx ↦ (hw x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hw x (hsub (Ioo_subset_Icc_self hx))) (entropyFluxPotential (V := ℝ) w f qf)
    (fun u ↦ f u * w' u) (fun x hx ↦ (hψ x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hψ x (hsub (Ioo_subset_Icc_self hx)))
  have hne : w b - w a ≠ 0 := (sub_pos.mpr (hmono ha hb hab)).ne'
  have hpos := hw' c (hsub (Ioo_subset_Icc_self hc))
  refine ⟨c, Icc_subset_uIcc (Ioo_subset_Icc_self hc), ?_⟩
  rw [entropyConservativeFlux_of_ne w f qf hab.ne, div_eq_iff hne]
  refine mul_right_cancel₀ hpos.ne' ?_
  linear_combination hcw

/-- **The scalar entropy-conservative flux** (Tadmor, (4.4) and Example 4.2). On an interval
`I` where `η'` has positive derivative `η''`, `f` is differentiable and `q' = η' f'`, the flux
`g*` (with `w = η'`) is continuous on `I ×ˢ I`, off the diagonal it is the `η''`-weighted average
`(∫ₐᵇ f η'') / (w b - w a)`, and any two-point flux satisfying the entropy-conservation identity
`(w b - w a) g a b = ψ b - ψ a` on `I` agrees with `g*` off the diagonal. The positivity of `η''`
forces `η'` to be differentiable on `I`, and it makes `η''` integrable on compact subintervals. -/
theorem entropyConservativeFlux_spec {η f qf : ℝ → ℝ} {I : Set ℝ}
    (hIc : Convex ℝ I) (hη2 : ∀ u ∈ I, 0 < deriv (deriv η) u)
    (hf : ∀ u ∈ I, DifferentiableAt ℝ f u)
    (hq : ∀ u ∈ I, HasDerivAt qf (deriv η u * deriv f u) u) :
    ContinuousOn (fun z : ℝ × ℝ => entropyConservativeFlux (deriv η) f qf z.1 z.2) (I ×ˢ I) ∧
    (∀ a ∈ I, ∀ b ∈ I, a ≠ b → entropyConservativeFlux (deriv η) f qf a b =
      (∫ u in a..b, f u * deriv (deriv η) u) / (deriv η b - deriv η a)) ∧
    ∀ g : ℝ → ℝ → ℝ, (∀ a ∈ I, ∀ b ∈ I, (deriv η b - deriv η a) * g a b =
        entropyFluxPotential (V := ℝ) (deriv η) f qf b -
          entropyFluxPotential (V := ℝ) (deriv η) f qf a) →
      ∀ a ∈ I, ∀ b ∈ I, a ≠ b → g a b = entropyConservativeFlux (deriv η) f qf a b := by
  set w := deriv η
  set ψ := entropyFluxPotential (V := ℝ) w f qf
  have hw (u : ℝ) (hu : u ∈ I) : HasDerivAt w (deriv w u) u :=
    (differentiableAt_of_deriv_ne_zero (hη2 u hu).ne').hasDerivAt
  have hψ (u : ℝ) (hu : u ∈ I) : HasDerivAt ψ (f u * deriv w u) u :=
    hasDerivAt_entropyFluxPotential_real (hw u hu) (hf u hu) (hq u hu)
  have hmono : StrictMonoOn w I := strictMonoOn_of_deriv_pos hIc
    (fun x hx ↦ (hw x hx).continuousAt.continuousWithinAt) fun x hx ↦ hη2 x (interior_subset hx)
  have hne {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) : w b - w a ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hab (hmono.injOn hb ha h).symm
  refine ⟨?_, fun a ha b hb hab ↦ ?_, fun g hg a ha b hb hab ↦ ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    rcases eq_or_ne a b with rfl | hab
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp (hf a ha).continuousAt ε hε
      refine ⟨δ, hδ, fun z hz hzd ↦ ?_⟩
      obtain ⟨ξ, hξ, heq⟩ := exists_mem_uIcc_entropyConservativeFlux_eq hIc.ordConnected hw hη2
        hψ hz.1 hz.2
      rw [Prod.dist_eq, max_lt_iff] at hzd
      have hball : uIcc z.1 z.2 ⊆ Metric.ball a δ :=
        (convex_ball a δ).ordConnected.uIcc_subset hzd.1 hzd.2
      dsimp only
      rw [heq, entropyConservativeFlux_self]
      exact hfδ (hball hξ)
    · have hcont : ContinuousAt (fun z : ℝ × ℝ ↦ (ψ z.2 - ψ z.1) / (w z.2 - w z.1)) (a, b) :=
        (((hψ b hb).continuousAt.comp' continuous_snd.continuousAt).sub
          ((hψ a ha).continuousAt.comp' continuous_fst.continuousAt)).div
        (((hw b hb).continuousAt.comp' continuous_snd.continuousAt).sub
          ((hw a ha).continuousAt.comp' continuous_fst.continuousAt)) (hne ha hb hab)
      refine (hcont.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hab] with z hz
      exact (entropyConservativeFlux_of_ne w f qf hz).symm
  · have hsub : uIcc a b ⊆ I := hIc.ordConnected.uIcc_subset ha hb
    have hsub' : Icc (min a b) (max a b) ⊆ I := by rw [Icc_min_max]; exact hsub
    have hw' : MeasureTheory.IntegrableOn (deriv w) (uIcc a b) := by
      rw [← Icc_min_max, integrableOn_Icc_iff_integrableOn_Ioc]
      exact intervalIntegral.integrableOn_deriv_of_nonneg
        (fun x hx ↦ (hw x (hsub' hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hw x (hsub' (Ioo_subset_Icc_self hx)))
        fun x hx ↦ (hη2 x (hsub' (Ioo_subset_Icc_self hx))).le
    have hint : IntervalIntegrable (fun u ↦ f u * deriv w u) MeasureTheory.volume a b :=
      (intervalIntegrable_iff' (μ := MeasureTheory.volume)).mpr
        (hw'.continuousOn_mul (fun x hx ↦ (hf x (hsub hx)).continuousAt.continuousWithinAt)
          isCompact_uIcc)
    rw [entropyConservativeFlux_of_ne w f qf hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hψ x (hsub hx)) hint]
  · rw [entropyConservativeFlux_of_ne w f qf hab, eq_div_iff (hne ha hb hab), mul_comm]
    exact hg a ha b hb

end TauCeti
