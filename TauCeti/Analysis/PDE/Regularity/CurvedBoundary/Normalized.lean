/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary.HigherOrderEstimate

/-!
# The global `H²` and `H^{m+2}` estimates normalized by the ellipticity constant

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
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph` in
`TauCeti.Analysis.PDE.Regularity.CurvedBoundary.HigherOrderEstimate`). Replacing `(a, b, c, F)` by
`(a / λ, b / λ, c / λ, F / λ)` changes neither the weak solutions nor the regularity of `u`, and
normalizes the ellipticity constants to `1` and `Λ / λ`. This file states both estimates in this
normalized form: the constant depends on `λ` and `Λ` only through a bound `ratio` for `Λ / λ`,
the coefficient bounds are measured relative to `λ`, and the forcing enters as `‖F‖ / λ`.

* `exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph_of_le_mul`
  (in the namespace `TauCeti.PDE`): the global `H²` estimate up to a `C^{1,1}` boundary, for `a`
  uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` whose bilinear forms are `K`-Lipschitz
  with `K ≤ M λ`, and `b`, `c` with `‖b‖ ≤ β λ`, `|c| ≤ γ λ`.
* `TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_le_mul`:
  the global `H^{m+2}` estimate up to a `C^{m+2}` boundary, for `a` uniformly elliptic with
  constants `λ ≤ Λ ≤ ratio · λ` whose entries have derivatives of order at most `m + 1` bounded
  by `A λ`, and `b`, `c` whose derivatives of order at most `m` are bounded by `B λ`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorems 4 and 5.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dividing a coefficient field with ellipticity constants `λ ≤ Λ ≤ ratio · λ` by `λ` gives the
ellipticity constants `1` and `ratio`. -/
private theorem uniformlyEllipticOn_inv_smul {s : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam ratio : ℝ}
    (ha : UniformlyEllipticOn s a lam Lam) (hratio : Lam ≤ ratio * lam) :
    UniformlyEllipticOn s (lam⁻¹ • a) 1 ratio := by
  have hell := ha.const_smul (inv_pos.2 ha.pos)
  rw [inv_mul_cancel₀ ha.pos.ne'] at hell
  exact hell.mono_constants one_pos le_rfl ((inv_mul_le_iff₀ ha.pos).2 (by linarith))

/-- The bound `‖lam⁻¹ • x‖ ≤ M` for `0 < λ` and `‖x‖ ≤ M λ`. -/
private theorem norm_inv_smul_le_of_le_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {lam M : ℝ} (hlam : 0 < lam) {x : V} (hx : ‖x‖ ≤ M * lam) : ‖lam⁻¹ • x‖ ≤ M := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
  exact (inv_mul_le_iff₀ hlam).2 (by linarith)

/-- Dividing a `Cⁿ` function by `λ > 0` divides its derivatives by `λ`: derivative bounds `B λ`
of order at most `n` on `s` become bounds `B`. -/
private theorem norm_iteratedFDeriv_inv_smul_le {X V : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] {s t : Set X} (ht : IsOpen t)
    (hst : s ⊆ t) {lam B : ℝ} (hlam : 0 < lam) {n : ℕ} {g : X → V} (hg : ContDiffOn ℝ n g t)
    (hgB : ∀ l ≤ n, ∀ x ∈ s, ‖iteratedFDeriv ℝ l g x‖ ≤ B * lam) :
    ∀ l ≤ n, ∀ x ∈ s, ‖iteratedFDeriv ℝ l (lam⁻¹ • g) x‖ ≤ B := fun l hl x hx => by
  rw [iteratedFDeriv_const_smul_apply ((hg.contDiffAt (ht.mem_nhds (hst hx))).of_le
    (by exact_mod_cast hl))]
  exact norm_inv_smul_le_of_le_mul hlam (hgB l hl x hx)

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
  -- The bilinear forms of `λ⁻¹ a` are those of `a` scaled by `λ⁻¹`.
  have hK' : LipschitzOnWith M.toNNReal (fun x => matrixBilinearForm ((lam⁻¹ • a) x)) Omega := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    -- The generic scalar-multiplication classes on bilinear maps are slow to infer, so the scaled
    -- difference is bounded through the operator norm.
    have hxy := hK.dist_le_mul x hx y hy
    rw [dist_eq_norm] at hxy
    beta_reduce
    calc _ = ‖lam⁻¹ • matrixBilinearForm (a x - a y)‖ := by
          rw [dist_eq_norm, Pi.smul_apply, Pi.smul_apply, ← matrixBilinearForm_sub, ← smul_sub,
            matrixBilinearForm_smul]
      _ ≤ ‖lam⁻¹‖ * ‖matrixBilinearForm (a x - a y)‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ lam⁻¹ * (K * dist x y) := by
          rw [Real.norm_of_nonneg (inv_nonneg.2 hlam.le), matrixBilinearForm_sub]
          gcongr
      _ ≤ M.toNNReal * dist x y := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          exact ((inv_mul_le_iff₀ hlam).2 (by linarith)).trans (Real.le_coe_toNNReal M)
  obtain ⟨w, hw, hle⟩ := hC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := lam⁻¹ • c) (f := lam⁻¹ • f)
    (uniformlyEllipticOn_inv_smul ha hratio) hK' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (hbβ.mono fun x hx => norm_inv_smul_le_of_le_mul hlam hx)
    (hcγ.mono fun x hx => by
      simpa [Real.norm_eq_abs] using norm_inv_smul_le_of_le_mul hlam (x := c x) (by simpa using hx))
    hu0 fun v => by
      rw [energyFormH1_smul_coefficients, hu v, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul lam⁻¹ f] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary, normalized by the ellipticity
constant** (Evans, §6.3.2, Theorem 5). Let `m ≥ 0` and let `Ω` be a bounded open set with
`C^{m+2}` boundary, described as in
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`. Let `W` be open with
`closure Ω ⊆ W`, and fix `ratio`, `A` and `B`. There is a constant `C ≥ 0`, depending only on `Ω`,
`W`, `m` and these numbers, with the following property. Let `a` be uniformly elliptic on `Ω` with
constants `λ ≤ Λ ≤ ratio · λ`, with entries of class `C^{m+1}` on `W` whose derivatives of order at
most `m + 1` are bounded by `A λ` on `Ω`, and let the drift `b` and the mass `c` be of class `Cᵐ`
on `Ω`, with derivatives of order at most `m` bounded by `B λ` there. Then every weak solution
`u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

is the value of some `w ∈ W^{m+2,2}(Ω)` with

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)} / λ)`.

The equation is invariant under dividing `(a, b, c, F)` by `λ`, which normalizes the ellipticity
constants to `1` and `Λ / λ`; so `λ` and `Λ` enter only through `Λ / λ`, while the coefficient
bounds and the forcing are measured relative to `λ`. Compare
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`, whose constant
depends on `λ`, `Λ`, `A` and `B` separately. -/
theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_le_mul
    {W : Opens (EuclideanSpace ℝ ι)}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) (ratio A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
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
  obtain ⟨C, hC0, hC⟩ := exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph
    (mu := mu) hΩ m hbdry hW 1 ratio A B
  refine ⟨C, hC0,
    fun {a b c lam Lam} ha hratio hdiff hA hb hc hbB hcB {F u} hu0 hu => ?_⟩
  have hlam := ha.pos
  have hΩW : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W := subset_closure.trans hW
  obtain ⟨w, hw, hle⟩ := hC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := lam⁻¹ • c) (F := lam⁻¹ • F)
    (uniformlyEllipticOn_inv_smul ha hratio) (fun i j => (hdiff i j).const_smul lam⁻¹)
    (fun i j => norm_iteratedFDeriv_inv_smul_le W.isOpen hΩW hlam (hdiff i j) (hA i j))
    (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_iteratedFDeriv_inv_smul_le Omega.isOpen subset_rfl hlam hb hbB)
    (norm_iteratedFDeriv_inv_smul_le Omega.isOpen subset_rfl hlam hc hcB) hu0 fun v => by
      rw [energyFormH1_smul_coefficients, hu v, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Wkp.value_smul_ae m lam⁻¹ F] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

end TauCeti.PDE
