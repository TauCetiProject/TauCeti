/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary.SobolevCoefficients
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Ellipticity.SobolevCoefficients

/-!
# The `H²` and `H^{m+2}` estimates up to a curved boundary normalized by the ellipticity constant

On a bounded open set `Ω` with `C^{1,1}`, respectively `C^{m+2}`, boundary, the weak solutions
`u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`,

satisfy the global estimates

`‖u‖_{W^{2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{L²(Ω)})` and
`‖u‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`

with constants that depend on the ellipticity constants `λ`, `Λ` and on bounds for the
coefficients
(`TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph` in
`TauCeti.Analysis.PDE.Regularity.CurvedBoundary`, and
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top` in
`TauCeti.Analysis.PDE.Regularity.CurvedBoundary.SobolevCoefficients`). Replacing `(a, b, c, F)` by
`(a / λ, b / λ, c / λ, F / λ)` changes neither the weak solutions nor the regularity of `u`, and
normalizes the ellipticity constants to `1` and `Λ / λ`. This file states both estimates in this
normalized form: the constant depends on `λ` and `Λ` only through a bound `ratio` for `Λ / λ`,
the coefficient bounds are measured relative to `λ`, and the forcing enters as `‖F‖ / λ`.

* `exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph_of_le_mul`
  (in the namespace `TauCeti.PDE`): the global `H²` estimate up to a `C^{1,1}` boundary, for `a`
  uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` whose bilinear forms are `K`-Lipschitz
  with `K ≤ M λ`, and `b`, `c` with `‖b‖ ≤ β λ`, `|c| ≤ γ λ`.
* `exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top_of_le_mul`
  (in the namespace `TauCeti.PDE`): the global `H^{m+2}` estimate up to a `C^{m+2}` boundary, for
  `a` uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` and entries in `W^{m+1,∞}(Ω)` whose
  seminorms of orders `1, …, m + 1` are at most `A λ`, and `b`, `c` with components in `W^{m,∞}(Ω)`
  whose seminorms are at most `B λ`.
* `TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_le_mul`:
  its case of classical coefficients, for `a` uniformly elliptic with
  constants `λ ≤ Λ ≤ ratio · λ` whose entries have derivatives of order at most `m + 1` bounded
  by `A λ`, and `b`, `c` whose derivatives of order at most `m` are bounded by `B λ`.

The local estimates near a single boundary portion, from which the global ones are assembled, are
normalized in the same way. For a solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` vanishing on the
portion, its restriction to a neighbourhood `V` of the boundary point satisfies
`‖u‖_{W^{k,2}(Ω ∩ V)} ≤ C (‖F‖ / λ + ‖u‖_{H¹(Ω)})`, with `V` and `C` independent of `λ`:

* `exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph_of_le_mul`
  (in the namespace `TauCeti.PDE`): `k = 2`, near a `C^{1,1}` graph, for `K`-Lipschitz `a` with
  `K ≤ M λ` and `F ∈ L²(Ω)`.
* `TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph_of_le_mul`:
  `k = m + 2`, near a `C^{m+2}` graph, for `a` whose entries have derivatives of order at most
  `m + 1` bounded by `A λ`, and `F ∈ W^{m,2}(Ω)`.

The local estimates at a flat boundary have the same normalized form
(`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo_of_le_mul` and
`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mapsTo`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorems 4 and 5.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The global `H²` estimate up to a `C^{1,1}` boundary, normalized by the ellipticity
constant** (Evans, §6.3.2, Theorem 4, for a `C²` boundary). Let `Ω` be a bounded open set with
`C^{1,1}` boundary, described as in
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph`, and fix
`ratio`, `M`, `β` and `γ`. There is a constant `C`, depending only on `Ω` and these numbers, with
the following property. Let `a` be uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`
and `K`-Lipschitz on `Ω` in the operator norm of its bilinear forms, with `K ≤ M λ`, and let `b`,
`c` be measurable with `‖b‖ ≤ β λ` and `|c| ≤ γ λ` almost everywhere on `Ω`. Then every weak
solution `u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, `u = 0` on `∂Ω`, with `f ∈ L²(Ω)`,

is the first-order part of some `w ∈ W^{2,2}(Ω)` with

`‖w‖_{W^{2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖f‖_{L²(Ω)} / λ)`.

The equation is invariant under dividing `(a, b, c, f)` by `λ`, which normalizes the ellipticity
constants to `1` and `Λ / λ`; so `λ` and `Λ` enter only through `Λ / λ`, while the coefficient
bounds and the forcing are measured relative to `λ`. Compare
`TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph`, whose
constant depends on `λ`, `Λ`, `K`, `β` and `γ` separately. -/
theorem exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph_of_le_mul
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ratio M beta gamma : ℝ) :
    ∃ C : ℝ, ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {lam Lam : ℝ} {K : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega → (K : ℝ) ≤ M * lam →
      AEStronglyMeasurable b (mu.restrict Omega) → AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta * lam) →
      (∀ᵐ x ∂mu.restrict Omega, |c x| ≤ gamma * lam) →
      ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
        u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖f‖ / lam) := by
  obtain ⟨C, hC⟩ := exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph
    (mu := mu) hΩ hbdry 1 ratio M.toNNReal beta gamma
  refine ⟨C, fun {a b c lam Lam K} ha hratio hK hKM hb hc hbβ hcγ {f u} hu0 hu => ?_⟩
  have hlam := ha.pos
  obtain ⟨w, hw, hle⟩ := hC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := lam⁻¹ • c) (f := lam⁻¹ • f)
    (ha.inv_smul_of_le_mul hratio) (hK.matrixBilinearForm_inv_smul_of_le_mul hlam hKM)
    (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (hbβ.mono fun x hx => (norm_inv_smul_le_iff hlam).2 (hx.trans_eq (mul_comm _ _)))
    (hcγ.mono fun x hx => by
      rw [Pi.smul_apply, ← Real.norm_eq_abs, norm_inv_smul_le_iff hlam, Real.norm_eq_abs, mul_comm]
      exact hx)
    hu0 fun v =>
      energyFormH1_smul_coefficients_eq_integral_mul_of_eq lam⁻¹ (Lp.coeFn_smul lam⁻¹ f) (hu v)
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary for coefficients of Sobolev class,
normalized by the ellipticity constant** (Evans, §6.3.2, Theorems 4 and 5). Let `m ≥ 0` and let `Ω`
be a bounded open set with `C^{m+2}` boundary, described as in
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top`, and fix
`ratio`, `A` and `B`. There is a constant `C ≥ 0`, depending only on `Ω`, `m` and these numbers,
with the following property. Let `a` be uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, with entries the values of `Aⁱʲ ∈ W^{m+1,∞}(Ω)`, and let the components of the
drift `b` and the mass `c` be the values of `Bᵢ, C₀ ∈ W^{m,∞}(Ω)`, with

`|Aⁱʲ|_{l,∞} ≤ A λ` (`1 ≤ l ≤ m + 1`), `|Bᵢ|_{l,∞} ≤ B λ` and `|C₀|_{l,∞} ≤ B λ` (`l ≤ m`).

Then every weak solution `u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

is the value of some `w ∈ W^{m+2,2}(Ω)` with

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)} / λ)`.

The equation is invariant under dividing `(a, b, c, F)` by `λ`, which normalizes the ellipticity
constants to `1` and `Λ / λ`; so `λ` and `Λ` enter only through `Λ / λ`, while the coefficient
bounds and the forcing are measured relative to `λ`. -/
theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top_of_le_mul
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ratio A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}
      (Aij : ι → ι → Wkp mu Omega ∞ (m + 1)) (Bi : ι → Wkp mu Omega ∞ m) (C₀ : Wkp mu Omega ∞ m),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      (∀ i j, (Wkp.value (m + 1) (Aij i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
        fun x => a x i j) →
      (∀ i j l (hl : l ≤ m + 1), 1 ≤ l → Wkp.seminorm (m + 1) l hl (Aij i j) ≤ A * lam) →
      (∀ i, (Wkp.value m (Bi i) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i) →
      (Wkp.value m C₀ : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] c →
      (∀ i l (hl : l ≤ m), Wkp.seminorm m l hl (Bi i) ≤ B * lam) →
      (∀ l (hl : l ≤ m), Wkp.seminorm m l hl C₀ ≤ B * lam) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖ / lam) := by
  obtain ⟨C, hC0, hC⟩ := exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top
    (mu := mu) hΩ m hbdry 1 ratio A B
  refine ⟨C, hC0, fun {a b c lam Lam} Aij Bi C₀ ha hratio hAij hA hBi hC₀ hB hCB {F u} hu0 hu => ?_⟩
  have hlam := ha.pos
  -- Dividing an element of `W^{k,∞}(Ω)` by `λ` divides its values and its seminorms by `λ`.
  have hval {k : ℕ} (X : Wkp mu Omega ∞ k) {f : EuclideanSpace ℝ ι → ℝ}
      (hX : (Wkp.value k X : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] f) :
      (Wkp.value k (lam⁻¹ • X) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
        fun x => lam⁻¹ * f x := by
    filter_upwards [Wkp.value_smul_ae k lam⁻¹ X, hX] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  have hsemi {k l : ℕ} (hl : l ≤ k) (X : Wkp mu Omega ∞ k) {R : ℝ}
      (hX : Wkp.seminorm k l hl X ≤ R * lam) : Wkp.seminorm k l hl (lam⁻¹ • X) ≤ R := by
    rwa [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_le_iff₀' hlam]
  obtain ⟨w, hw, hle⟩ := hC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := lam⁻¹ • c) (F := lam⁻¹ • F)
    (fun i j => lam⁻¹ • Aij i j) (fun i => lam⁻¹ • Bi i) (lam⁻¹ • C₀)
    (ha.inv_smul_of_le_mul hratio) (fun i j => hval _ (hAij i j))
    (fun i j l hl hl1 => hsemi hl _ (hA i j l hl hl1)) (fun i => hval _ (hBi i)) (hval _ hC₀)
    (fun i l hl => hsemi hl _ (hB i l hl)) (fun l hl => hsemi hl _ (hCB l hl)) hu0 fun v =>
      energyFormH1_smul_coefficients_eq_integral_mul_of_eq lam⁻¹ (Wkp.value_smul_ae m lam⁻¹ F)
        (hu v)
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary, normalized by the ellipticity
constant** (Evans, §6.3.2, Theorem 5). Let `m ≥ 0` and let `Ω` be a bounded open set with
`C^{m+2}` boundary, described as in
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top`, and fix
`ratio`, `A` and `B`. There is a constant `C ≥ 0`, depending only on `Ω`, `m` and these numbers,
with the following property. Let `a` be uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, with entries of class `C^{m+1}` on `Ω` whose derivatives of order at most
`m + 1` are bounded by `A λ` there, and let the drift `b` and the mass `c` be of class `Cᵐ` on `Ω`,
with derivatives of order at most `m` bounded by `B λ` there. Then every weak solution
`u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

is the value of some `w ∈ W^{m+2,2}(Ω)` with

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)} / λ)`.

This is the case of classical coefficients of
`exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top_of_le_mul`. Compare
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`, whose constant
depends on `λ`, `Λ`, `A` and `B` separately. -/
theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_le_mul
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ratio A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A * lam) →
      ContDiffOn ℝ m b Omega → ContDiffOn ℝ m c Omega →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l b x‖ ≤ B * lam) →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l c x‖ ≤ B * lam) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖ / lam) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top_of_le_mul (mu := mu)
      hΩ m hbdry ratio (max A 0) (max B 0)
  refine ⟨C, hC0,
    fun {a b c lam Lam} ha hratio hdiff hA hb hc hbB hcB {F u} hu0 hu => ?_⟩
  have hlam := ha.pos
  have hle (R : ℝ) : R * lam ≤ max R 0 * lam := by gcongr; exact le_max_left _ _
  -- The coefficients are values of elements of `W^{m+1,∞}(Ω)` and `W^{m,∞}(Ω)`.
  choose Aij hAij hAs using fun i j => Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn
    (mu := mu) (Omega := Omega) (m + 1) (hdiff i j) (R := fun _ => max A 0 * lam)
    (fun _ _ => by positivity) fun l hl x hx => (hA i j l hl x hx).trans (hle A)
  obtain ⟨Bi, hBi, hBs⟩ := Wkp.exists_forall_value_ae_eq_and_seminorm_le_of_contDiffOn (mu := mu)
    m hb (R := fun _ => max B 0 * lam) (fun _ _ => by positivity)
    fun l hl x hx => (hbB l hl x hx).trans (hle B)
  obtain ⟨C₀, hC₀, hCs⟩ := Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn (mu := mu)
    (Omega := Omega) m hc (R := fun _ => max B 0 * lam) (fun _ _ => by positivity)
    fun l hl x hx => (hcB l hl x hx).trans (hle B)
  exact hC Aij Bi C₀ ha hratio hAij (fun i j l hl _ => hAs i j l hl) hBi hC₀ hBs hCs hu0 hu

/-! ### The local estimates -/

section Local

variable {W : Opens (EuclideanSpace ℝ ι)}

/-- **The local `H²` estimate near a `C^{1,1}` boundary portion, normalized by the ellipticity
constant.** Let `Ω` be open, and suppose that in rigid coordinates `e` centred at `x₀ = e⁻¹ 0`,
inside the normal cylinder of half-height `h₀` and radius `r₀`, `Ω` is the region above the graph
of a differentiable function `γ` with locally Lipschitz derivative and `γ 0 = 0`. Let `W` be an
open neighbourhood of `x₀`, and fix `ratio` and `M`. There are an open neighbourhood `V` of `x₀`
and a constant `C`, depending only on these data, with the following property. Let `a` be
uniformly elliptic on `Ω ∩ W` with constants `λ ≤ Λ ≤ ratio · λ` and `K`-Lipschitz on `Ω ∩ W` in
the operator norm of its bilinear forms, with `K ≤ M λ`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`, with `f ∈ L²(Ω)`,

such that `ψ u ∈ H¹₀(Ω)` for every smooth `ψ` compactly supported in `W`. Then the restriction of
`u` to `Ω ∩ V` is the first-order part of some `w ∈ W^{2,2}(Ω ∩ V)` with

`‖w‖_{W^{2,2}(Ω ∩ V)} ≤ C (‖f‖_{L²(Ω)} / λ + ‖u‖_{H¹(Ω)})`.

The equation is invariant under dividing `(a, f)` by `λ`, which normalizes the ellipticity
constants to `1` and `Λ / λ`; so `λ` and `Λ` enter only through `Λ / λ`, while the Lipschitz
constant and the forcing are measured relative to `λ`. Compare
`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph`, whose
neighbourhood and constant depend on `λ`, `Λ` and `K` separately. -/
theorem exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph_of_le_mul
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : Differentiable ℝ γ) (hDγ : LocallyLipschitz (fderiv ℝ γ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W) (ratio M : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0},
        UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
        Lam ≤ ratio * lam →
        LipschitzOnWith K (fun x => matrixBilinearForm (a x))
          ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) → (K : ℝ) ≤ M * lam →
        ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
              W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
                fun x => ψ x * W1p.value u x) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 2, Wkp.lowerOrder 1 w = W1p.restrictL inf_le_left u ∧
            ‖w‖ ≤ C * (‖f‖ / lam + ‖u‖) := by
  obtain ⟨V, hV, C, hC, hest⟩ :=
    exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph (mu := mu)
      hh₀ hr₀ hγ0 hγ hDγ hgraph hW 1 ratio M.toNNReal
  refine ⟨V, hV, C, hC, fun {a lam Lam K} ha hratio hK hKM {f u} hu hu0 => ?_⟩
  have hlam := ha.pos
  obtain ⟨w, hw, hle⟩ := hest (a := lam⁻¹ • a) (f := lam⁻¹ • f) (ha.inv_smul_of_le_mul hratio)
    (hK.matrixBilinearForm_inv_smul_of_le_mul hlam hKM)
    (fun v => by
      simpa only [smul_zero] using energyFormH1_smul_coefficients_eq_integral_mul_of_eq lam⁻¹
        (Lp.coeFn_smul lam⁻¹ f) (hu v)) hu0
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

/-- **The local `H^{m+2}` estimate near a `C^{m+2}` boundary portion, normalized by the
ellipticity constant.** Let `m ≥ 0` and let `Ω` be open, and suppose that in rigid coordinates `e`
centred at `x₀ = e⁻¹ 0`, inside the normal cylinder of half-height `h₀` and radius `r₀`, `Ω` is the
region above the graph of a `C^{m+2}` function `γ` with `γ 0 = 0`. Let `W` be an open
neighbourhood of `x₀`, and fix `ratio` and `A`. There are an open neighbourhood `V` of `x₀` and a
constant `C`, depending only on these data, with the following property. Let `a` be uniformly
elliptic on `Ω ∩ W` with constants `λ ≤ Λ ≤ ratio · λ`, with entries of class `C^{m+1}` on `W`
whose derivatives of order at most `m + 1` are bounded by `A λ` on `Ω ∩ W`. Let
`F ∈ W^{m,2}(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`

such that `ψ u ∈ H¹₀(Ω)` for every smooth `ψ` compactly supported in `W`. Then the restriction of
`u` to `Ω ∩ V` is the value of some `w ∈ W^{m+2,2}(Ω ∩ V)` with

`‖w‖_{W^{m+2,2}(Ω ∩ V)} ≤ C (‖F‖_{W^{m,2}(Ω)} / λ + ‖u‖_{H¹(Ω)})`.

The equation is invariant under dividing `(a, F)` by `λ`, which normalizes the ellipticity
constants to `1` and `Λ / λ`; so `λ` and `Λ` enter only through `Λ / λ`, while the coefficient
bounds and the forcing are measured relative to `λ`. Compare
`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph`, whose neighbourhood
and constant depend on `λ`, `Λ` and `A` separately. -/
theorem exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph_of_le_mul (m : ℕ)
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ (m + 2) γ)
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W) (ratio A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ},
        UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
        Lam ≤ ratio * lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
        (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ W,
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A * lam) →
        ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
              W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
                fun x => ψ x * W1p.value u x) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
            ‖w‖ ≤ C * (‖F‖ / lam + ‖u‖) := by
  obtain ⟨V, hV, C, hC, hest⟩ := exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph
    (mu := mu) m hh₀ hr₀ hγ0 hγ hgraph hW 1 ratio A
  refine ⟨V, hV, C, hC, fun {a lam Lam} ha hratio hdiff hA {F u} hu hu0 => ?_⟩
  have hlam := ha.pos
  obtain ⟨w, hw, hle⟩ := hest (a := lam⁻¹ • a) (F := lam⁻¹ • F) (ha.inv_smul_of_le_mul hratio)
    (fun i j => (hdiff i j).const_smul lam⁻¹)
    (fun i j l hl x hx => by
      simp only [Pi.smul_apply, Matrix.smul_apply]
      rw [iteratedFDeriv_fun_const_smul_apply, norm_inv_smul_le_iff hlam]
      exact (hA i j l hl x hx).trans_eq (mul_comm _ _))
    (fun v => by
      simpa only [smul_zero] using energyFormH1_smul_coefficients_eq_integral_mul_of_eq lam⁻¹
        (Wkp.value_smul_ae m lam⁻¹ F) (hu v)) hu0
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

end Local

end TauCeti.PDE
