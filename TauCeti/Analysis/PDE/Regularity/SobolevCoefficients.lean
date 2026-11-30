/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Restriction
public import TauCeti.Analysis.PDE.Regularity.Interior.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Interior `Hᵏ` regularity for coefficients with bounded weak derivatives

Let `k ≥ 0`, let `a` be a uniformly elliptic coefficient field on `Ω` whose entries lie in
`W^{k+1,∞}(Ω)`, let the drift `b` and the mass `c` lie in `W^{k,∞}(Ω)`, and let `u ∈ H¹(Ω)` be a
weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`, with `F ∈ W^{k,2}(Ω)`,

with no boundary condition on `u` and nothing assumed about `∂Ω`. Then `u ∈ H^{k+2}_loc(Ω)`
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_wkp_top`). This is
Gilbarg–Trudinger's Theorem 8.10, whose coefficients are of class `C^{k,1}`, which is
`W^{k+1,∞}` locally. A coefficient of class `C^{k+1}` on `Ω` lies in `W^{k+1,∞}` on every open set
with compact closure in `Ω`, so interior `Hᵏ` regularity for coefficients of class `C^{k+1}`
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn`, Evans, §6.3.1,
Theorem 2) is a case of this result. At `k = 0` the principal coefficients are in `W^{1,∞}`, so
locally Lipschitz, and the drift and mass only bounded, which is interior `H²` regularity.

## The argument

The proof is an induction on `k`. A coefficient in `W^{m,∞}(Ω)` multiplies `W^{m,2}(Ω)` into
itself (`TauCeti.Wkp.exists_value_ae_eq_mul_top`), with the weak Leibniz rule. Two steps use it.

* **Lower-order terms.** If `u ∈ H^{k+1}(Ω)`, then `F - ⟪b, ∇u⟫ - c u ∈ W^{k,2}(Ω)`, so `u` solves
  the principal equation `-∂ᵢ(aⁱʲ ∂ⱼu) = F - ⟪b, ∇u⟫ - c u` with data in `W^{k,2}(Ω)`
  (`TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top`).
* **Differentiating the equation.** If the entries of `a` lie in `W^{k+2,∞}(Ω)`, `u ∈ H^{k+2}(Ω)`
  solves the principal equation with data `F ∈ W^{k+1,2}(Ω)`, and `d = ∂ₑu`, then
  `aⁱʲ ∂ⱼd = ∂ₑ(aⁱʲ ∂ⱼu) - (∂ₑaⁱʲ) ∂ⱼu` by the Leibniz rule. Moving `∂ₑ` onto the test function in
  the first term and `∂ᵢ` onto the product in the second shows that `d` solves the principal
  equation with data `∂ₑF + ∑ᵢⱼ ∂ᵢ((∂ₑaⁱʲ) ∂ⱼu)`, which lies in `W^{k,2}(Ω)` because
  `(∂ₑaⁱʲ) ∂ⱼu ∈ W^{k+1,2}(Ω)`. Unlike the computation for `C²` coefficients
  (`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn`), no classical
  second derivative of `a` appears: the derivative `∂ᵢ` falls on the Sobolev product.

The case `k = 0` is interior `H²` regularity for locally Lipschitz coefficients
(`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn`). Since the
energy form only sees `a` almost everywhere, the coefficient field is first replaced by the precise
representatives of its entries, which are locally Lipschitz; it stays uniformly elliptic
(`TauCeti.PDE.UniformlyEllipticOn.of_ae_eq_of_continuousOn`). In the step, the equation is first
restricted to an open set between `V` and `Ω` with compact closure in `Ω`
(`TauCeti.PDE.exists_energyFormH1_restrictL_eq_setIntegral`).

## Main declarations

* `TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_wkp_top`: for
  principal coefficients in `W^{k+2,∞}(Ω)`, `u ∈ H^{k+2}(Ω)` and data in `W^{k+1,2}(Ω)`, each first
  derivative of a weak solution of the principal equation solves one with data in `W^{k,2}(Ω)`.
* `TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top`: for drift and mass in
  `W^{k,∞}(Ω)`, `u ∈ H^{k+1}(Ω)` and data in `W^{k,2}(Ω)`, the forcing of the principal equation
  lies in `W^{k,2}(Ω)`.
* `TauCeti.PDE.exists_energyFormH1_restrictL_eq_setIntegral`: a weak solution with data in
  `W^{k,2}(Ω)` restricts to a weak solution on an open set between a compactly contained `V` and
  `Ω`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_wkp_top`: interior
  `H^{k+2}` regularity for principal coefficients in `W^{k+1,∞}(Ω)`, lower-order coefficients in
  `W^{k,∞}(Ω)` and data in `W^{k,2}(Ω)`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.10.
* L. C. Evans, *Partial Differential Equations*, §6.3.1, Theorem 2.
-/

public section

noncomputable section

open LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-! ### Differentiating the equation -/

/-- One entry of the differentiated equation. Let `A ∈ W^{k+2,∞}(Ω)` represent a coefficient `α`,
let `P` be the weak derivative of `u` in the direction `w` and `d` that in the direction `e`, let
`R` represent `P ∂ₑA`, and let `S` be the weak derivative of `R` in the direction `v`. Then for
every test function `φ`

`∫ (∂ᵥφ) α ⟪∇d, w⟫ = -∫ (∂ᵥ∂ₑφ) α ⟪∇u, w⟫ + ∫ φ S`. -/
private theorem integral_lineDeriv_smul_smul_innerSL_gradient_eq {k : ℕ}
    {α : EuclideanSpace ℝ ι → ℝ} {A : Wkp mu Omega ∞ (k + 2)}
    (hA : (Wkp.value (k + 2) A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] α)
    {u d : W1p mu Omega 2} {e v w : EuclideanSpace ℝ ι} {P : Wkp mu Omega 2 (k + 1)}
    (hP : HasWeakLineDerivOn mu Omega (W1p.value u) (Wkp.value (k + 1) P) w)
    (hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e)
    {R : Wkp mu Omega 2 (k + 1)}
    (hR : (Wkp.value (k + 1) R : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      fun x => Wkp.value (k + 1) P x * Wkp.value (k + 1) (Wkp.lineDerivL e (k + 1) A) x)
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v •
        (α x • innerSL ℝ (W1p.gradient d x) w) ∂mu =
      -∫ x, lineDeriv ℝ (∂_{e} φ : 𝓓(Omega, ℝ)) x v •
          (α x • innerSL ℝ (W1p.gradient u x) w) ∂mu +
        ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • Wkp.value k (Wkp.lineDerivL v k R) x ∂mu := by
  -- The Leibniz rule for `P A` in the direction `e`.
  have hL := Wkp.hasWeakLineDerivOn_value_mul_top P A e
  set D := fun x => Wkp.value k (Wkp.lineDerivL e k P) x * Wkp.value (k + 2) A x +
    Wkp.value (k + 1) P x * Wkp.value (k + 1) (Wkp.lineDerivL e (k + 1) A) x
  have hS := Wkp.hasWeakLineDerivOn_lineDerivL v k R
  -- `⟪∇d, w⟫ = ∂_w ∂ₑ u = ∂ₑ ∂_w u` is the value of `∂ₑP`.
  have hdw := ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn w).ae_eq
    (hP.comm (Wkp.hasWeakLineDerivOn_lineDerivL e k P) hd)
  have huw := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn w).ae_eq hP
  -- Pointwise, `α ⟪∇d, w⟫ = D - R` and `α ⟪∇u, w⟫ = P A` almost everywhere on `Ω`.
  have h₁ : ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v •
      (α x • innerSL ℝ (W1p.gradient d x) w) ∂mu =
        ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v • (D x - Wkp.value (k + 1) R x) ∂mu := by
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := mu) φ v,
      ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := mu) φ v]
    refine integral_congr_ae ?_
    filter_upwards [hA, hdw, hR] with x hA hdw hR
    simp only [D, hR, ← hA, hdw, smul_eq_mul]
    ring
  have h₂ : ∫ x, lineDeriv ℝ (∂_{e} φ : 𝓓(Omega, ℝ)) x v •
      (α x • innerSL ℝ (W1p.gradient u x) w) ∂mu =
        ∫ x, lineDeriv ℝ (∂_{v} φ : 𝓓(Omega, ℝ)) x e •
          (Wkp.value (k + 1) P x * Wkp.value (k + 2) A x) ∂mu := by
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := mu) (∂_{e} φ) v,
      ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := mu) (∂_{v} φ) e]
    refine integral_congr_ae ?_
    filter_upwards [hA, huw] with x hA huw
    rw [TestFunction.lineDeriv_lineDerivOp_comm φ v e x, ← hA, huw]
    simp only [smul_eq_mul]
    ring
  have hintD := (∂_{v} φ).integrable_smul hL.locallyIntegrableOn_deriv
  have hintR := (∂_{v} φ).integrable_smul hS.locallyIntegrableOn
  simp only [TestFunction.lineDerivOp_apply] at hintD hintR
  rw [h₁, h₂, hL.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{v} φ), neg_neg]
  simp only [smul_sub]
  rw [integral_sub hintD hintR, hS.integral_lineDeriv_smul_eq_neg_integral_smul φ]
  simp only [TestFunction.lineDerivOp_apply, sub_neg_eq_add]

omit [mu.IsAddHaarMeasure] in
/-- Integration against a test function, over `Ω` or over the whole space. -/
private theorem setIntegral_mul_eq_integral_smul (f : EuclideanSpace ℝ ι → ℝ)
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x in Omega, f x * (φ : EuclideanSpace ℝ ι → ℝ) x ∂mu =
      ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • f x ∂mu := by
  rw [← setIntegral_smul_eq_integral_smul]
  simp only [smul_eq_mul, mul_comm]

/-- Integration of a sum of Sobolev functions against a test function, term by term. -/
private theorem integral_smul_value_add_sum_sum {k : ℕ} (φ : 𝓓(Omega, ℝ))
    (G : Wkp mu Omega 2 k) (S : ι → ι → Wkp mu Omega 2 k) :
    ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • Wkp.value k (G + ∑ i, ∑ j, S i j) x ∂mu =
      ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • Wkp.value k G x ∂mu +
        ∑ i, ∑ j, ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • Wkp.value k (S i j) x ∂mu := by
  have hloc : ∀ G : Wkp mu Omega 2 k, Integrable
      (fun x => (φ : EuclideanSpace ℝ ι → ℝ) x • Wkp.value k G x) mu := fun G =>
    φ.integrable_smul (Lp.locallyIntegrableOn _ (by norm_num))
  -- The value of `G + ∑ᵢⱼ Sᵢⱼ` is almost everywhere the sum of the values.
  have hval : ∀ᵐ x ∂mu.restrict Omega, Wkp.value k (G + ∑ i, ∑ j, S i j) x =
      Wkp.value k G x + ∑ i, ∑ j, Wkp.value k (S i j) x := by
    filter_upwards [Wkp.value_add_ae k G (∑ i, ∑ j, S i j),
      Wkp.value_finsetSum_ae k Finset.univ fun i => ∑ j, S i j,
      Filter.eventually_all.2 fun i => Wkp.value_finsetSum_ae k Finset.univ (S i)]
      with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂]
    simp only [h₃]
  rw [← setIntegral_smul_eq_integral_smul φ, integral_congr_ae (hval.mono fun x hx => by rw [hx]),
    setIntegral_smul_eq_integral_smul φ]
  simp only [smul_add, Finset.smul_sum]
  rw [integral_add (hloc _) (integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => hloc _), integral_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => hloc _]
  simp only [integral_finsetSum _ fun _ _ => hloc _]

/-- Coefficients continuous on `Ω` whose entries agree almost everywhere on `Ω` with elements of
`W^{m,∞}(Ω)` have an essentially bounded drift- and mass-free energy density on `Ω`. -/
private theorem memLp_energyIntegrand_of_continuousOn_of_wkp_top {m : ℕ}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcont : ∀ i j, ContinuousOn (fun x => a x i j) Omega)
    (hA : ∀ i j, ∃ A : Wkp mu Omega ∞ m,
      (Wkp.value m A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j) :
    MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) := by
  have hmem : ∀ i j, MemLp (fun x => a x i j) ⊤ (mu.restrict Omega) := fun i j =>
    (Lp.memLp (Wkp.value m (hA i j).choose)).ae_eq (hA i j).choose_spec
  refine memLp_top_of_bound (f := fun x => energyIntegrand (a x) 0 0)
    (aestronglyMeasurable_energyIntegrand (b := fun _ => 0) (c := fun _ => 0)
      (ContinuousOn.aestronglyMeasurable (β := ι → ι → ℝ)
        (continuousOn_pi.2 fun i => continuousOn_pi.2 (hcont i)) Omega.isOpen.measurableSet)
      aestronglyMeasurable_const aestronglyMeasurable_const)
    (∑ i, ∑ j, lpNorm (fun x => a x i j) ⊤ (mu.restrict Omega) + 0 + 0) ?_
  -- Almost everywhere, each entry is bounded by its `L^∞` norm.
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    ae_le_lpNorm_exponent_top (hmem i j)] with x hx
  refine opNorm_energyIntegrand_le_of_bounds
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg) (fun eta xi => ?_)
    (by simp) (by simp)
  simpa [Real.norm_eq_abs] using (matrixBilinearForm (a x)).le_of_opNorm₂_le_of_le
    ((norm_matrixBilinearForm_le_sum_abs (a x)).trans (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => (Real.norm_eq_abs (a x i j)) ▸ hx i j)) le_rfl le_rfl

/-- The precise representatives of the entries of a coefficient field in `W^{m+1,∞}(Ω)` form a
coefficient field with locally Lipschitz entries, equal almost everywhere on `Ω` to the given one,
whose entries again agree almost everywhere on `Ω` with elements of `W^{m+1,∞}(Ω)`. -/
private theorem exists_locallyLipschitzOn_ae_eq_of_wkp_top {m : ℕ}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA : ∀ i j, ∃ A : Wkp mu Omega ∞ (m + 1),
      (Wkp.value (m + 1) A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      (∀ i j, LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι)) fun x => a' x i j) ∧
        a' =ᵐ[mu.restrict Omega] a ∧
        ∀ i j, ∃ A : Wkp mu Omega ∞ (m + 1),
          (Wkp.value (m + 1) A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
            fun x => a' x i j := by
  choose A hA using hA
  set a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x => Matrix.of fun i j =>
    MeasureTheory.preciseRepresentative mu (W1p.value (Wkp.firstOrder m (A i j))) x
  have ha'a : ∀ i j, (fun x => a' x i j) =ᵐ[mu.restrict Omega] fun x => a x i j := fun i j =>
    (W1p.ae_eq_preciseRepresentative (Wkp.firstOrder m (A i j))).symm.trans
      (by rw [Wkp.value_firstOrder]; exact hA i j)
  refine ⟨a', fun i j => W1p.locallyLipschitzOn_preciseRepresentative _, ?_,
    fun i j => ⟨A i j, (hA i j).trans (ha'a i j).symm⟩⟩
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (ha'a i)] with x hx
  ext i j
  exact hx i j

/-- The differentiated equation of
`TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_wkp_top`, when the
entries of `a` are themselves continuous on `Ω`. -/
private theorem exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_wkp_top_of_continuousOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (k : ℕ)
    (hcont : ∀ i j, ContinuousOn (fun x => a x i j) Omega)
    (hA : ∀ i j, ∃ A : Wkp mu Omega ∞ (k + 2),
      (Wkp.value (k + 2) A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    {F : Wkp mu Omega 2 (k + 1)} {u : W1p mu Omega 2}
    (hw : ∃ w : Wkp mu Omega 2 (k + 2), Wkp.value (k + 2) w = W1p.value u)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value (k + 1) F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (e : EuclideanSpace ℝ ι) :
    ∃ (d : W1p mu Omega 2) (G : Wkp mu Omega 2 k),
      HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 d (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value k G x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have hcoeff := memLp_energyIntegrand_of_continuousOn_of_wkp_top hcont hA
  obtain ⟨w, hw⟩ := hw
  set b := EuclideanSpace.basisFun ι ℝ
  choose A hA using hA
  -- The first derivatives `P j = ∂ⱼu` and `∂ₑu` of `u`, and the products `R i j = P j ∂ₑAⁱʲ`.
  set P := fun j => Wkp.lineDerivL (b j) (k + 1) w
  have hP : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u) (Wkp.value (k + 1) (P j)) (b j) :=
    fun j => hw ▸ Wkp.hasWeakLineDerivOn_lineDerivL (b j) (k + 1) w
  set d := Wkp.firstOrder k (Wkp.lineDerivL e (k + 1) w)
  have hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e := by
    rw [Wkp.value_firstOrder, ← hw]
    exact Wkp.hasWeakLineDerivOn_lineDerivL e (k + 1) w
  choose R hR using fun i j =>
    Wkp.exists_value_ae_eq_mul_top (k + 1) (P j) (Wkp.lineDerivL e (k + 1) (A i j))
  set S := fun i j => Wkp.lineDerivL (b i) k (R i j)
  refine ⟨d, Wkp.lineDerivL e k F + ∑ i, ∑ j, S i j, hd, ?_⟩
  have hut := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction (b := 0) (c := 0)
    hcoeff _ u).1 hu
  refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction (b := 0) (c := 0)
    hcoeff _ _).2 fun φ => ?_
  -- Entry by entry, the energy form of `d` is that of `u` against `∂ₑφ` plus the commutator.
  rw [energyFormH1_ofTestFunctionₗ_eq_sum_sum hcont, Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => integral_lineDeriv_smul_smul_innerSL_gradient_eq (hA i j)
      (hP j) hd (hR i j) φ]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [← energyFormH1_ofTestFunctionₗ_eq_sum_sum hcont u (∂_{e} φ), hut (∂_{e} φ),
    setIntegral_mul_eq_integral_smul, setIntegral_mul_eq_integral_smul]
  -- `-∫ F ∂ₑφ = ∫ (∂ₑF) φ` is the definition of the weak derivative of `F`.
  have hF := (Wkp.hasWeakLineDerivOn_lineDerivL e k F).integral_lineDeriv_smul_eq_neg_integral_smul
    φ
  simp only [TestFunction.lineDerivOp_apply] at hF ⊢
  rw [hF, neg_neg]
  conv_rhs => rw [integral_smul_value_add_sum_sum]

/-- **The derivative of a weak solution with coefficients in `W^{k+2,∞}`.** Let the entries of `a`
agree almost everywhere on `Ω` with elements of `W^{k+2,∞}(Ω)`, let `F ∈ W^{k+1,2}(Ω)`, and let
`u ∈ H^{k+2}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = F` against `H¹₀(Ω)`. Then along every direction `e` the
derivative `∂ₑu ∈ H¹(Ω)` solves `-∂ᵢ(aⁱʲ ∂ⱼ(∂ₑu)) = G` against `H¹₀(Ω)` for some
`G ∈ W^{k,2}(Ω)`, namely `G = ∂ₑF + ∑ᵢⱼ ∂ᵢ((∂ₑaⁱʲ) ∂ⱼu)`. -/
theorem exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_wkp_top
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (k : ℕ)
    (hA : ∀ i j, ∃ A : Wkp mu Omega ∞ (k + 2),
      (Wkp.value (k + 2) A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    {F : Wkp mu Omega 2 (k + 1)} {u : W1p mu Omega 2}
    (hw : ∃ w : Wkp mu Omega 2 (k + 2), Wkp.value (k + 2) w = W1p.value u)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value (k + 1) F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (e : EuclideanSpace ℝ ι) :
    ∃ (d : W1p mu Omega 2) (G : Wkp mu Omega 2 k),
      HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 d (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value k G x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  -- The energy form only sees `a` almost everywhere: use the continuous precise representatives.
  obtain ⟨a', hlip, ha'a, hA'⟩ := exists_locallyLipschitzOn_ae_eq_of_wkp_top hA
  simp only [energyFormH1_congr_ae ha'a.symm .rfl .rfl] at hu ⊢
  exact exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_wkp_top_of_continuousOn k
    (fun i j => (hlip i j).continuousOn) hA' hw hu e

/-! ### Moving lower-order terms to the right-hand side -/

/-- A drift whose components agree almost everywhere on `Ω` with elements of `W^{k,∞}(Ω)` is
essentially bounded on `Ω`. -/
private theorem memLp_top_of_forall_exists_wkp_top {k : ℕ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : ∀ i, ∃ B : Wkp mu Omega ∞ k,
      (Wkp.value k B : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i) :
    MemLp b ⊤ (mu.restrict Omega) :=
  memLp_piLp_iff.2 fun i => (Lp.memLp (Wkp.value k (hb i).choose)).ae_eq (hb i).choose_spec

/-- **The forcing of the principal equation inherits the regularity of the solution.** Let the
coordinates `bᵢ` of the drift and the mass `c` lie in `W^{k,∞}(Ω)`, let the principal energy
density of `a` be essentially bounded on `Ω`, let `F ∈ W^{k,2}(Ω)`, and let `u ∈ H^{k+1}(Ω)` be a
weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`.

Then `u` is a weak solution of the principal equation `-∂ᵢ(aⁱʲ ∂ⱼu) = G` in `Ω` with
`G = F - ⟪b, ∇u⟫ - c u ∈ W^{k,2}(Ω)`: multiplication by elements of `W^{k,∞}(Ω)` preserves
`W^{k,2}(Ω)` (`TauCeti.Wkp.exists_value_ae_eq_mul_top`), and `∇u` and `u` lie in it.

No ellipticity is needed, and no boundary condition is imposed on `u`. -/
theorem exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega)) (k : ℕ)
    (hb : ∀ i, ∃ B : Wkp mu Omega ∞ k,
      (Wkp.value k B : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i)
    (hc : ∃ C : Wkp mu Omega ∞ k,
      (Wkp.value k C : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] c)
    {F : Wkp mu Omega 2 k}
    {u : W1p mu Omega 2} (hw : ∃ w : Wkp mu Omega 2 (k + 1), Wkp.value (k + 1) w = W1p.value u)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ G : Wkp mu Omega 2 k, ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k G x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  obtain ⟨w, hw⟩ := hw
  choose B hB using hb
  obtain ⟨C, hC⟩ := hc
  set e := EuclideanSpace.basisFun ι ℝ
  -- The drift is `⟪b, ∇u⟫ = ∑ᵢ bᵢ ∂ᵢu`, a sum of products of first derivatives with elements of
  -- `W^{k,∞}(Ω)`.
  choose D hD using fun i => Wkp.exists_hasWeakLineDerivOn_value k w (e i)
  rw [hw] at hD
  choose M hM using fun i => Wkp.exists_value_ae_eq_mul_top k (D i) (B i)
  obtain ⟨N, hN⟩ := Wkp.exists_value_ae_eq_mul_top k (Wkp.lowerOrder k w) C
  refine ⟨F - ∑ i, M i - N, fun v => ?_⟩
  rw [energyFormH1_principal_eq_setIntegral_sub ha
    (memLp_piLp_iff.2 fun i => (Lp.memLp (Wkp.value k (B i))).ae_eq (hB i))
    ((Lp.memLp (Wkp.value k C)).ae_eq hC) hu v]
  refine integral_congr_ae ?_
  have hDi : ∀ᵐ x ∂mu.restrict Omega, ∀ i, Wkp.value k (D i) x = ⟪e i, W1p.gradient u x⟫_ℝ :=
    Filter.eventually_all.2 fun i => by
      filter_upwards [(hD i).ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (e i))] with x hx
      rw [hx, innerSL_apply_apply, real_inner_comm]
  have hval : Wkp.value k (Wkp.lowerOrder k w) = W1p.value u := by rw [← Wkp.value_succ, hw]
  rw [Wkp.value_sub, Wkp.value_sub]
  filter_upwards [Lp.coeFn_sub (Wkp.value k F - Wkp.value k (∑ i, M i)) (Wkp.value k N),
    Lp.coeFn_sub (Wkp.value k F) (Wkp.value k (∑ i, M i)),
    Wkp.value_finsetSum_ae k Finset.univ M, hDi, Filter.eventually_all.2 hM,
    Filter.eventually_all.2 hB, hN, hC] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₇, hval, h₈,
    ← e.sum_inner_mul_inner (b x) (W1p.gradient u x)]
  simp only [h₅, h₄, h₆, e, EuclideanSpace.inner_basisFun_real, mul_comm]

/-! ### Interior `H^{k+2}` regularity -/

/-- A weak solution restricts to an intermediate open set: for `V` with compact closure inside
`Ω` there is an open `W` with `closure V ⊆ W`, `closure W` compact and contained in `Ω`, on which
the restriction of `u` solves the same equation with the restricted data. -/
theorem exists_energyFormH1_restrictL_eq_setIntegral
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {k : ℕ} {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ (W : Opens (EuclideanSpace ℝ ι)) (hWΩ : W ≤ Omega),
      closure (V : Set (EuclideanSpace ℝ ι)) ⊆ W ∧
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega ∧
      IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) ∧
      ∀ v : W1p0 mu W 2, energyFormH1 a b c (W1p.restrictL hWΩ u) (v : W1p mu W 2) =
        ∫ x in W, Wkp.value k (Wkp.restrictL hWΩ k F) x * W1p.value (v : W1p mu W 2) x ∂mu := by
  obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
    exists_open_between_and_isCompact_closure hV Omega.isOpen hVΩ
  have hWΩ : (⟨W₀, hW₀⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega :=
    SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ₀)
  refine ⟨⟨W₀, hW₀⟩, hWΩ, hVW₀, hWΩ₀, hWc, fun v => ?_⟩
  rw [energyFormH1_restrictL_eq_setIntegral hWΩ hu v]
  refine integral_congr_ae ?_
  filter_upwards [Wkp.value_restrictL_ae hWΩ k F] with x hx
  rw [hx]

/-- A function agreeing almost everywhere with an element of `W^{m+1,∞}(Ω)` agrees with one of
`W^{m,∞}(Ω)`. -/
private theorem exists_wkp_top_of_succ {m : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (h : ∃ A : Wkp mu Omega ∞ (m + 1),
      (Wkp.value (m + 1) A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] f) :
    ∃ A : Wkp mu Omega ∞ m, (Wkp.value m A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] f :=
  let ⟨A, hA⟩ := h
  ⟨Wkp.lowerOrder m A, by rwa [← Wkp.value_succ]⟩

/-- A function agreeing almost everywhere on `Ω` with an element of `W^{m,∞}(Ω)` agrees almost
everywhere on an open `W ⊆ Ω` with an element of `W^{m,∞}(W)`. -/
private theorem exists_wkp_top_restrict {W : Opens (EuclideanSpace ℝ ι)} (hWΩ : W ≤ Omega)
    {m : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (h : ∃ A : Wkp mu Omega ∞ m,
      (Wkp.value m A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] f) :
    ∃ A : Wkp mu W ∞ m, (Wkp.value m A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict W] f :=
  let ⟨A, hA⟩ := h
  ⟨Wkp.restrictL hWΩ m A, (Wkp.value_restrictL_ae hWΩ m A).trans
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hWΩ) hA)⟩

/-- Interior `H^{k+2}` regularity when the entries of `a` are themselves locally Lipschitz on `Ω`,
as the precise representatives of elements of `W^{k+1,∞}(Ω)` are. -/
private theorem UniformlyEllipticOn.exists_value_eq_value_restrictL_of_wkp_top_of_locallyLipschitzOn
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) (k : ℕ)
    (hlip : ∀ i j, LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι)) fun x => a x i j)
    (hA : ∀ i j, ∃ A : Wkp mu Omega ∞ (k + 1),
      (Wkp.value (k + 1) A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : ∀ i, ∃ B : Wkp mu Omega ∞ k,
      (Wkp.value k B : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i)
    (hc : ∃ C : Wkp mu Omega ∞ k,
      (Wkp.value k C : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] c)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) := by
  induction k generalizing Omega V b c u with
  | zero =>
    -- Interior `H²` regularity for locally Lipschitz coefficients and bounded lower-order terms.
    obtain ⟨C, hC⟩ := hc
    obtain ⟨U, hU⟩ := ha.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn
      (locallyLipschitzOn_matrixBilinearForm_of_forall hlip)
      (memLp_top_of_forall_exists_wkp_top hb) ((Lp.memLp (Wkp.value 0 C)).ae_eq hC) hu hV hVΩ
    exact ⟨U, by rw [Wkp.value_succ, Wkp.value_one, hU]⟩
  | succ k ih =>
    set e := EuclideanSpace.basisFun ι ℝ
    obtain ⟨W, hWΩ, hVW₀, hWΩ₀, hWc, huW⟩ := exists_energyFormH1_restrictL_eq_setIntegral hu hV hVΩ
    have hVW : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW₀)
    have hVΩ' : V ≤ Omega := hVW.trans hWΩ
    have hWΩ' : (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hWΩ
    have haW := ha.mono_set hWΩ'
    have hlipW : ∀ i j, LocallyLipschitzOn (W : Set (EuclideanSpace ℝ ι)) fun x => a x i j :=
      fun i j => (hlip i j).mono hWΩ'
    -- By induction, `u ∈ H^{k+2}(W)`, so on `W` it solves the principal equation with data in
    -- `W^{k+1,2}(W)`.
    obtain ⟨U₂, hU₂⟩ := ih ha hlip (fun i j => exists_wkp_top_of_succ (hA i j))
      (fun i => exists_wkp_top_of_succ (hb i))
      (exists_wkp_top_of_succ hc) (F := Wkp.lowerOrder k F)
      (fun v => by rw [hu v, Wkp.value_succ]) hWc hWΩ₀
    have hcoeffW := haW.memLp_energyIntegrand_zero_zero (mu := mu)
      (ContinuousOn.aestronglyMeasurable (β := ι → ι → ℝ) (continuousOn_pi.2 fun i =>
        continuousOn_pi.2 fun j => (hlipW i j).continuousOn) W.isOpen.measurableSet)
    obtain ⟨G, hG⟩ := exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top hcoeffW (k + 1)
      (fun i => exists_wkp_top_restrict hWΩ (hb i)) (exists_wkp_top_restrict hWΩ hc) ⟨U₂, hU₂⟩ huW
    -- Each `∂ₗu` solves a principal equation on `W` with data in `W^{k,2}(W)`, so by induction,
    -- with no lower-order terms, it lies in `W^{k+2,2}(V)`.
    have hderiv : ∀ l, ∃ Z : Wkp mu V 2 (k + 2), HasWeakLineDerivOn mu V
        (W1p.value (W1p.restrictL hVΩ' u)) (Wkp.value (k + 2) Z) (e l) := fun l => by
      obtain ⟨d, G', hd, hdG⟩ :=
        exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_wkp_top k
          (fun i j => exists_wkp_top_restrict hWΩ (hA i j)) ⟨U₂, hU₂⟩ hG (e l)
      obtain ⟨Z, hZ⟩ := ih haW hlipW
        (fun i j => exists_wkp_top_of_succ (exists_wkp_top_restrict hWΩ (hA i j)))
        (b := 0) (c := 0) (fun _ => ⟨0, Wkp.value_zero_ae _⟩) ⟨0, Wkp.value_zero_ae _⟩ hdG hV hVW₀
      refine ⟨Z, ((hd.mono hVW).congr_ae ?_).congr_ae_deriv ?_⟩
      · exact ((W1p.value_restrictL_ae hWΩ u).filter_mono
          (ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hVW)))).trans
          (W1p.value_restrictL_ae hVΩ' u).symm
      · rw [hZ]
        exact (W1p.value_restrictL_ae hVW d).symm
    exact Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn e _ (k + 2) hderiv

/-- **Interior `H^{k+2}` regularity for coefficients with bounded weak derivatives.** Let `a` be
uniformly elliptic on `Ω`, with entries in `W^{k+1,∞}(Ω)`, let the components of the drift `b`
and the mass `c` lie in `W^{k,∞}(Ω)`, all in the sense of agreeing almost everywhere on `Ω` with
elements of these spaces, let `F ∈ W^{k,2}(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`,

in the sense that `∫_Ω (⟨∇v, a ∇u⟩ + ⟪b, ∇u⟫ v + c u v) = ∫_Ω F v` for every `v ∈ H¹₀(Ω)`,
with no boundary condition on `u`. Then `u ∈ H^{k+2}_loc(Ω)`: on every open `V` whose closure is
compact and contained in `Ω`, the restriction of `u` is the value of an element of
`W^{k+2,2}(V)`.

No regularity of `∂Ω`, sign of `c` or smallness of `b` is assumed. At `k = 0` the principal
coefficients are in `W^{1,∞}`, so locally Lipschitz, and the lower-order coefficients bounded. -/
theorem UniformlyEllipticOn.exists_value_eq_value_restrictL_of_wkp_top [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) (k : ℕ)
    (hA : ∀ i j, ∃ A : Wkp mu Omega ∞ (k + 1),
      (Wkp.value (k + 1) A : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => a x i j)
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : ∀ i, ∃ B : Wkp mu Omega ∞ k,
      (Wkp.value k B : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i)
    (hc : ∃ C : Wkp mu Omega ∞ k,
      (Wkp.value k C : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] c)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) := by
  -- Replace the entries of `a` by their precise representatives, which are locally Lipschitz.
  obtain ⟨a', hlip, ha'a, hA'⟩ := exists_locallyLipschitzOn_ae_eq_of_wkp_top hA
  have ha' : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' lam Lam :=
    ha.of_ae_eq_of_continuousOn Omega.isOpen (continuousOn_pi.2 fun i => continuousOn_pi.2
      fun j => (hlip i j).continuousOn) ha'a
  exact ha'.exists_value_eq_value_restrictL_of_wkp_top_of_locallyLipschitzOn k hlip hA' hb hc
    (fun v => by rw [energyFormH1_congr_ae ha'a .rfl .rfl]; exact hu v) hV hVΩ

end PDE

end TauCeti
