/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
public import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
public import TauCeti.Analysis.PDE.Regularity.Interior.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
import TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Interior `Hᵏ` regularity and estimates

Let `k ≥ 0`, let `a` be a uniformly elliptic coefficient field on `Ω` whose entries are of class
`C^{k+1}` on `Ω`, let the drift `b` and the mass `c` lie in `W^{k,∞}_loc(Ω)`, for instance be of
class `Cᵏ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of the divergence-form equation

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = f` in `Ω`, with `f ∈ W^{k,2}(Ω)`,

meaning `∫_Ω (⟨∇v, a ∇u⟩ + ⟪b, ∇u⟫ v + c u v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, with no
boundary condition on `u`, nothing assumed about `∂Ω` and no sign condition on `c`. This file
proves that `u ∈ H^{k+2}_loc(Ω)`: on every open `V` whose closure is compact and contained in `Ω`,
the restriction of `u` is the value of an element of `W^{k+2,2}(V)`. Each derivative of the data
and of the coefficients buys one more derivative of the solution, so smooth data give a solution
in every `H^m_loc(Ω)`. A constant matrix `A` is the special case
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL`.

Evans (§6.3.1, Theorem 2) assumes all coefficients of class `C^{k+1}`; here the drift and the mass
need only have `k` locally bounded weak derivatives, that is, lie in `W^{k,∞}` on every open set
whose closure is compact and contained in `Ω`. At `k = 0` they are only locally essentially
bounded. The coefficients and their derivatives need not be bounded on `Ω`: only their values on
compact subsets of `Ω` enter.

## Differentiating the equation

The induction on `k` rests on differentiating the equation. When `A` is constant, a weak
derivative of a weak solution is again a weak solution, with the derivative of the data as
right-hand side. If `u` solves `-div(A ∇u) = f`, `∂ₑu ∈ H¹(Ω)` and `∂ₑf ∈ L²(Ω)`, then `∂ₑu`
solves `-div(A ∇(∂ₑu)) = ∂ₑf` (`TauCeti.PDE.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn`).
Since weak derivatives commute (`TauCeti.HasWeakLineDerivOn.comm`), the derivative `∂ₑ` moves
from `∂ⱼ(∂ₑu)` onto the test function, so `a(∂ₑu, φ) = -a(u, ∂ₑφ) = -∫ f ∂ₑφ = ∫ (∂ₑf) φ`.

For a variable field the derivative also falls on `a`, and `∂ₑu` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(∂ₑu)) = ∂ₑf + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu)`
(`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn`). On a set `Ω`
with compact closure inside the open set where `a` is `C^{k+2}`, multiplication by the first and
second derivatives of `a`, which are `Cᵏ`, preserves `W^{k,2}(Ω)`
(`TauCeti.Wkp.exists_value_ae_eq_mul_of_contDiffOn`), so for
`u ∈ H^{k+2}(Ω)` and `f ∈ W^{k+1,2}(Ω)` the right-hand side lies in `W^{k,2}(Ω)`
(`TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_contDiffOn`).

## Lower-order terms

The drift and mass terms move to the right-hand side: `u` solves the principal equation
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - ⟪b, ∇u⟫ - c u` (`TauCeti.PDE.energyFormH1_principal_eq_setIntegral_sub`). If
`u ∈ H^{k+1}(Ω)` and `f ∈ W^{k,2}(Ω)`, this forcing lies in `W^{k,2}(Ω)` when the coordinates of
`b` and the mass `c` lie in `W^{k,∞}(Ω)`, since multiplication by `W^{k,∞}(Ω)` preserves
`W^{k,2}(Ω)` (`TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top`); this is the
case on sets with compact closure where `b` and `c` are `Cᵏ`
(`TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_contDiffOn`). So each derivative of
`u` gained by the induction below is spent once more on the forcing, and the bootstrap closes
with no smallness of `b` and no sign of `c`.

## The induction

The case `k = 0` is interior `H²` regularity for locally Lipschitz coefficients, for instance `C¹`
ones, and locally bounded lower-order terms
(`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn`). For the
step, fix `V` and an open `W` with `closure V ⊆ W` and `closure W` compact in `Ω`. By the
induction hypothesis the solution lies in `H^{k+2}(W)`, so it solves the principal equation on `W`
with data in `W^{k+1,2}(W)`, and each `∂ᵢu` lies in `H¹(W)` and solves a principal equation on `W`
with data in `W^{k,2}(W)`. The induction hypothesis, with no lower-order terms, puts `∂ᵢu` in
`W^{k+2,2}(V)` for every `i`, and a function whose first weak derivatives lie in `W^{k+2,2}(V)`
lies in `W^{k+3,2}(V)` (`TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn`).

## The estimate

The regularity statement comes with the estimate of Evans (§6.3.1, Theorem 2), proved here for
drift and mass of class `Cᵏ` on `Ω` rather than in `W^{k,∞}_loc(Ω)`: for `V` as above there is a
constant `C`, depending on `k`, `V`, `Ω` and the coefficients, with
`‖u‖_{W^{k+2,2}(V)} ≤ C (‖F‖_{W^{k,2}(Ω)} + ‖u‖_{L²(Ω)})` for every weak solution `u` with forcing
`F`. It is proved in two steps.

* **With `‖u‖_{H¹}` on the right.** The bound with `‖u‖_{H¹(W)}` in place of `‖u‖_{L²(Ω)}`, on an
  open `W` between `V` and `Ω` with compact closure in `Ω`, follows from regularity by the closed
  graph theorem. On `W` the coefficients are bounded, so the energy form is continuous on `H¹(W)`
  and the solution-forcing pairs `(u, F)` on `W` form a closed subspace of `H¹(W) × W^{k,2}(W)`,
  a Banach space. Regularity on `W` sends each pair to the element of `W^{k+2,2}(V)` with the
  value of `u`, and this map has a closed graph because the value map on `W^{k+2,2}(V)` is
  continuous and injective (`ContinuousLinearMap.exists_norm_le_of_range_le_range`).
* **Removing the gradient.** Caccioppoli's inequality with lower-order terms, on a set at positive
  distance `δ` from `∂Ω` (`TauCeti.PDE.exists_toReal_eLpNorm_gradient_le_of_thickening`), bounds
  `‖∇u‖_{L²(W)}` by `C (δ ‖F‖_{L²(Ω)} / λ + ‖u‖_{L²(Ω)} / δ)`, with `C` depending on the dimension
  and the bounds of the coefficients on a compact neighbourhood of `closure W` in `Ω`, where they
  are bounded. Hence `‖u‖_{H¹(W)} ≤ C (‖F‖_{L²(Ω)} + ‖u‖_{L²(Ω)})`
  (`TauCeti.PDE.UniformlyEllipticOn.exists_norm_restrictL_le_of_continuousOn`).

## Main declarations

* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_of_hasWeakLineDerivOn`: a weak derivative
  moves from the solution to the test function across the constant-coefficient energy form.
* `TauCeti.PDE.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn`: a weak derivative of a weak
  solution of a constant-coefficient equation solves the differentiated equation.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_sub_setIntegral`: for `C¹`
  coefficients, a weak derivative `∂ₑu` of a weak solution, on any open `V ⊆ Ω`, solves the
  equation differentiated along `e`, with the derivative of the coefficients kept in divergence
  form; no compactness of `V` in `Ω` is needed.
* `UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_sub_of_contDiffOn`:
  for `C¹` coefficients and `L²` data, each first derivative of a weak solution lies in `H¹` on
  compactly contained open sets and solves the equation differentiated in the sense of
  distributions.
* `TauCeti.PDE.UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_setIntegral`:
  its constant-coefficient case: for `L²` data, each first derivative of a weak solution lies in
  `H¹` on compactly contained open sets and solves the equation with the distributional derivative
  of the data.
* `TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_bddDerivOn`: for
  `C^{k+2}` coefficients with bounded derivatives, `u ∈ H^{k+2}` and data in `W^{k+1,2}`, each
  first derivative of a weak solution solves an equation with data in `W^{k,2}`.
* `TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_contDiffOn`: the same
  for `C^{k+2}` coefficients on a neighbourhood of the compact set `closure Ω`.
* `TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top`: for drift and mass in
  `W^{k,∞}`, `u ∈ H^{k+1}` and data in `W^{k,2}`, the forcing of the principal equation lies in
  `W^{k,2}`.
* `TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_contDiffOn`: the same for `Cᵏ`
  drift and mass on a neighbourhood of the compact set `closure Ω`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top`:
  interior `H^{k+2}` regularity for principal coefficients of class `C^{k+1}`, lower-order
  coefficients in `W^{k,∞}_loc` and data in `W^{k,2}`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn`: its case of
  lower-order coefficients of class `Cᵏ`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL`: its constant-coefficient
  case.
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL_of_contDiffOn`: the
  interior `H^{k+2}` estimate `‖u‖_{W^{k+2,2}(V)} ≤ C (‖F‖_{W^{k,2}(Ω)} + ‖u‖_{L²(Ω)})` for
  principal coefficients of class `C^{k+1}` and drift and mass of class `Cᵏ`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL`: its
  constant-coefficient case.

## References

* L. C. Evans, *Partial Differential Equations*, §6.3.1, Theorem 2 (higher interior regularity).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.10.
-/

public section

noncomputable section

open LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}

/-! ### Differentiating the equation -/

/-- **A derivative moves across the constant-coefficient energy form.** Let `A` be a constant
matrix and `a(u, v) = ∫_Ω ⟨∇v, A ∇u⟩`. If `u, d ∈ H¹(Ω)` and `d` is the weak derivative of `u`
in a direction `e`, then `a(d, φ) = -a(u, ∂ₑφ)` for every test function `φ` on `Ω`.

No ellipticity is needed. This is the case `∂ₑA = 0` of
`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_neg_of_hasWeakLineDerivOn {u d : W1p mu Omega 2}
    {e : EuclideanSpace ℝ ι} (hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e)
    (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 (fun _ => A) 0 0 d (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      -energyFormH1 (fun _ => A) 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 (∂_{e} φ)) := by
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn (a := fun _ => A)
    (fun i j => contDiffOn_const) hd, sub_eq_self]
  -- The derivative of the constant field vanishes, and so does its energy form.
  have h0 : (fun x => Matrix.of fun i j => fderiv ℝ (fun _ => A i j) x e) = fun _ => 0 := by
    ext x i j
    simp
  rw [h0]
  simp [energyFormH1_zero_zero_eq_setIntegral]

/-- **A weak derivative of a weak solution is a weak solution.** Let `A` be a constant matrix and
let `u ∈ H¹(Ω)` satisfy `a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, where
`a(u, v) = ∫_Ω ⟨∇v, A ∇u⟩`. If, in a direction `e`, `u` has a weak derivative `∂ₑu ∈ H¹(Ω)` and
`f` has a weak derivative `∂ₑf ∈ L²(Ω)`, then `a(∂ₑu, v) = ∫_Ω (∂ₑf) v` for every
`v ∈ H¹₀(Ω)`: the derivative `∂ₑu` solves `-div(A ∇(∂ₑu)) = ∂ₑf` in `Ω`.

No ellipticity is needed, and no boundary condition is imposed on `u`. -/
theorem energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn {f g : Lp ℝ 2 (mu.restrict Omega)}
    {u d : W1p mu Omega 2} {e : EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 (fun _ => A) 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e)
    (hf : HasWeakLineDerivOn mu Omega f g e) (v : W1p0 mu Omega 2) :
    energyFormH1 (fun _ => A) 0 0 d (v : W1p mu Omega 2) =
      ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have hcoeff := memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega) A
  have hu' := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff f u).1 hu
  refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff g d).2 (fun φ => ?_) v
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_of_hasWeakLineDerivOn hd, hu' (∂_{e} φ)]
  -- `-∫ f ∂ₑφ = ∫ (∂ₑf) φ` is the definition of the weak derivative of `f`.
  have hfφ := hf.integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← setIntegral_smul_eq_integral_smul] at hfφ
  simp only [TestFunction.lineDerivOp_apply, smul_eq_mul] at hfφ ⊢
  rw [neg_eq_iff_eq_neg]
  simpa only [mul_comm] using hfφ

/-- **The differentiated equation with `C¹` coefficients.** Let `u` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`, where the entries of `a` are `C¹` on `Ω`, let `V ≤ Ω` and let `d ∈ H¹(V)`
be the weak derivative of `u` in a direction `e` on `V`. Then
`a(d, φ) = -∫_V f ∂ₑφ - ∫_V ⟨∇φ, (∂ₑa) ∇u⟩` for every test function `φ` on `V`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_sub_setIntegral
    {V : Opens (EuclideanSpace ℝ ι)} (hVΩ : V ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Omega) {f : EuclideanSpace ℝ ι → ℝ}
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {e : EuclideanSpace ℝ ι} {d : W1p mu V 2}
    (hd : HasWeakLineDerivOn mu V (W1p.value (W1p.restrictL hVΩ u)) (W1p.value d) e)
    (φ : 𝓓(V, ℝ)) :
    energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ mu V 2 φ) =
      -(∫ x in V, f x * lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x e ∂mu) -
        ∫ x in V, matrixBilinearForm (Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x e)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) ∂mu := by
  -- `u` solves the equation on `V`, tested against `∂ₑφ`.
  have h₁ : energyFormH1 a 0 0 (W1p.restrictL hVΩ u) (W1p.ofTestFunctionₗ mu V 2 (∂_{e} φ)) =
      ∫ x in V, f x * lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x e ∂mu :=
    (energyFormH1_restrictL_eq_setIntegral hVΩ hu
      ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (∂_{e} φ)⟩).trans <| integral_congr_ae <| by
        filter_upwards [testFunctionLp_apply_ae (mu := mu) 2 (∂_{e} φ)] with x hx
        rw [W1p.value_ofTestFunctionₗ, hx, TestFunction.lineDerivOp_apply]
  -- The gradient of the restriction of `u` is that of `u`.
  have h₂ : energyFormH1 (fun x => Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x e) 0 0
      (W1p.restrictL hVΩ u) (W1p.ofTestFunctionₗ mu V 2 φ) =
      ∫ x in V, matrixBilinearForm (Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x e)
        (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) ∂mu := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ,
      W1p.gradient_restrictL_ae hVΩ u] with x hx hux
    rw [W1p.gradient_ofTestFunctionₗ, hx, hux]
  -- The derivative moves onto the test function.
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn
      (fun i j => (ha i j).mono (SetLike.coe_subset_coe.mpr hVΩ)) hd, h₁, h₂]

/-- **The derivative of a weak solution with `C¹` coefficients and `L²` data.** Let `a` be
uniformly elliptic on `Ω` with entries `C¹` on `Ω`, let `f ∈ L²(Ω)`, and let `u ∈ H¹(Ω)` be a weak
solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`, in the sense that `∫_Ω ⟨∇v, a ∇u⟩ = ∫_Ω f v` for every
`v ∈ H¹₀(Ω)`. Let `V` be open with compact closure contained in `Ω`. Then in every direction `e`
the weak derivative `d = ∂ₑu` lies in `H¹(V)` and satisfies

`∫_V ⟨∇φ, a ∇d⟩ = -∫_V f ∂ₑφ - ∫_V ⟨∇φ, (∂ₑa) ∇u⟩`

for every test function `φ` on `V`: it is a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼd) = ∂ₑf + ∂ᵢ((∂ₑaⁱʲ) ∂ⱼu)` in `V`, with both derivatives on the right taken in the
sense of distributions.

No regularity of `f` beyond `L²` and no regularity of `∂Ω` is assumed. -/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_sub_of_contDiffOn
    [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Omega) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) (e : EuclideanSpace ℝ ι) :
    ∃ d : W1p mu V 2, HasWeakLineDerivOn mu V (W1p.value u) (W1p.value d) e ∧
      ∀ φ : 𝓓(V, ℝ), energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ mu V 2 φ) =
        -(∫ x in V, f x * lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x e ∂mu) -
          ∫ x in V, matrixBilinearForm (Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x e)
            (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) ∂mu := by
  have hVΩ' : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
  have hu' : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, hf.toLp f x * W1p.value (v : W1p mu Omega 2) x ∂mu := fun v => by
    rw [hu v]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  -- Interior `H²` regularity puts `u` in `H²(V)`, so `∂ₑu` lies in `H¹(V)`.
  obtain ⟨U, hU⟩ := hell.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn
    (locallyLipschitzOn_matrixBilinearForm_of_contDiffOn Omega.isOpen ha) MemLp.zero MemLp.zero
    hu' hV hVΩ
  have hUv : Wkp.value 2 U = W1p.value (W1p.restrictL hVΩ' u) := by
    rw [Wkp.value_succ, Wkp.value_one, hU]
  obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 U e
  rw [hUv, Wkp.value_one] at hd
  exact ⟨d, hd.congr_ae (W1p.value_restrictL_ae hVΩ' u),
    energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_sub_setIntegral hVΩ' ha hu hd⟩

/-- **The derivative of a weak solution with `L²` data.** Let `A` be a constant, uniformly
elliptic matrix, `f ∈ L²(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(Aⁱʲ ∂ⱼu) = f` in
`Ω`, in the sense that `∫_Ω ⟨∇v, A ∇u⟩ = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`. Let `V` be open with
compact closure contained in `Ω`. Then in every direction `e` the weak derivative `∂ₑu` lies in
`H¹(V)` and satisfies `∫_V ⟨∇φ, A ∇∂ₑu⟩ = -∫_V f ∂ₑφ` for every test function `φ` on `V`: it is
a weak solution of `-∂ᵢ(Aⁱʲ ∂ⱼ∂ₑu) = ∂ₑf` in `V`, with the derivative of the data taken in the
sense of distributions.

No regularity of `f` beyond `L²` and no regularity of `∂Ω` is assumed. This is the constant case of
`UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_sub_of_contDiffOn`. -/
theorem UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_setIntegral
    {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 (fun _ => A) 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) (e : EuclideanSpace ℝ ι) :
    ∃ d : W1p mu V 2, HasWeakLineDerivOn mu V (W1p.value u) (W1p.value d) e ∧
      ∀ φ : 𝓓(V, ℝ), energyFormH1 (fun _ => A) 0 0 d (W1p.ofTestFunctionₗ mu V 2 φ) =
        -∫ x in V, f x * lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x e ∂mu := by
  classical
  obtain ⟨d, hd, hdeq⟩ :=
    UniformlyEllipticOn.exists_hasWeakLineDerivOn_and_energyFormH1_eq_neg_sub_of_contDiffOn
      (uniformlyEllipticOn_const _ hlam hA) (fun _ _ => contDiffOn_const) hf hu hV hVΩ e
  refine ⟨d, hd, fun φ => ?_⟩
  -- The derivative of the constant field vanishes, and so does its energy density.
  rw [hdeq φ]
  simp [matrixBilinearForm_apply, Matrix.mulVec, dotProduct]

/-! ### Differentiating the equation with differentiable coefficients -/

omit [mu.IsAddHaarMeasure] in
/-- Coefficients whose entries have bounded derivatives on `Ω`, of any order, give an essentially
bounded drift- and mass-free energy integrand on `Ω`: the entries are continuous and bounded. -/
private theorem memLp_energyIntegrand_of_bddDerivOn {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {k : ℕ} (ha : ∀ i j, BddDerivOn ℝ k (fun x => a x i j) (Omega : Set (EuclideanSpace ℝ ι))) :
    MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) := by
  choose C hC using fun i j => (ha i j).exists_norm_le
  refine memLp_energyIntegrand_of_abs_apply_le (fun i j => (ha i j).contDiffOn.continuousOn)
    (M := ∑ i, ∑ j, |C i j|) fun i j x hx => ?_
  rw [← Real.norm_eq_abs]
  exact (hC i j x hx).trans ((le_abs_self _).trans ((Finset.single_le_sum
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i => ∑ j, |C i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))))

/-- **The derivative of a weak solution with coefficients with bounded derivatives.** Let the
entries of `a` be of class `C^{k+2}` on `Ω` with derivatives of order at most `k + 2` bounded on
`Ω`, let `F ∈ W^{k+1,2}(Ω)`, and let `u ∈ H^{k+2}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = F` against
`H¹₀(Ω)`. Then along every direction `e` the derivative `∂ₑu ∈ H¹(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(∂ₑu)) = G` against `H¹₀(Ω)` for some `G ∈ W^{k,2}(Ω)`. Neither `Ω` nor
`closure Ω` need be bounded, and no ellipticity and no boundary condition on `u` is used. -/
theorem exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_bddDerivOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (k : ℕ)
    (ha : ∀ i j, BddDerivOn ℝ (k + 2) (fun x => a x i j) (Omega : Set (EuclideanSpace ℝ ι)))
    {F : Wkp mu Omega 2 (k + 1)} {u : W1p mu Omega 2}
    (hw : ∃ w : Wkp mu Omega 2 (k + 2), Wkp.value (k + 2) w = W1p.value u)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value (k + 1) F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (e : EuclideanSpace ℝ ι) :
    ∃ (d : W1p mu Omega 2) (G : Wkp mu Omega 2 k),
      HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 d (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value k G x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  obtain ⟨w, hw⟩ := hw
  set b := EuclideanSpace.basisFun ι ℝ
  have hΩo := Omega.isOpen
  have haΩ : ∀ i j, ContDiffOn ℝ 2 (fun x => a x i j) Omega := fun i j =>
    (ha i j).contDiffOn.of_le (by norm_cast; omega)
  have hcoeff := memLp_energyIntegrand_of_bddDerivOn (mu := mu) ha
  -- The first and second weak derivatives of `u`, from `u ∈ H^{k+2}(Ω)`.
  choose D hD using fun j => Wkp.exists_hasWeakLineDerivOn_value (k + 1) w (b j)
  choose E hE using fun i j => Wkp.exists_hasWeakLineDerivOn_value k (D j) (b i)
  obtain ⟨De, hDe⟩ := Wkp.exists_hasWeakLineDerivOn_value (k + 1) w e
  obtain ⟨Fe, hFe⟩ := Wkp.exists_hasWeakLineDerivOn_value k F e
  rw [hw] at hD hDe
  have hD' : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u)
      (W1p.value (Wkp.firstOrder k (D j))) (b j) := fun j => by
    rw [Wkp.value_firstOrder]; exact hD j
  -- The commutator terms `∂ᵢ∂ₑaⁱʲ ∂ⱼu` and `∂ₑaⁱʲ ∂ᵢ∂ⱼu` lie in `W^{k,2}(Ω)`.
  choose M₁ hM₁ using fun i j => Wkp.exists_value_ae_eq_mul_of_bddDerivOn
    (((ha i j).fderiv_apply hΩo e).fderiv_apply hΩo (b i)) (Wkp.lowerOrder k (D j))
  choose M₂ hM₂ using fun i j => Wkp.exists_value_ae_eq_mul_of_bddDerivOn
    (((ha i j).fderiv_apply hΩo e).of_le (Nat.le_succ k)) (E i j)
  have hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value (Wkp.firstOrder k De)) e := by
    rw [Wkp.value_firstOrder]; exact hDe
  refine ⟨Wkp.firstOrder k De, Fe + ∑ i, ∑ j, (M₁ i j + M₂ i j), hd, ?_⟩
  -- The differentiated equation, tested on test functions.
  have hut := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction (b := 0) (c := 0)
    hcoeff _ u).1 hu
  refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction (b := 0) (c := 0)
    hcoeff _ _).2 fun φ => ?_
  rw [energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn haΩ hut hd hD' hFe φ]
  refine integral_congr_ae ?_
  -- Identify the commutator terms with the values of `M₁` and `M₂`.
  have hu₁ : ∀ᵐ x ∂mu.restrict Omega, ∀ i j, Wkp.value k (M₁ i j) x =
      fderiv ℝ (fun y => fderiv ℝ (fun z => a z i j) y e) x (b i) *
        ⟪W1p.gradient u x, b j⟫_ℝ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    filter_upwards [hM₁ i j, (hD j).ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j))]
      with x h₁ h₂
    rw [h₁, ← Wkp.value_succ, h₂, innerSL_apply_apply]
  have hu₂ : ∀ᵐ x ∂mu.restrict Omega, ∀ i j, Wkp.value k (M₂ i j) x =
      fderiv ℝ (fun y => a y i j) x e *
        ⟪W1p.gradient (Wkp.firstOrder k (D j)) x, b i⟫_ℝ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have h := (W1p.hasWeakFDerivOn (Wkp.firstOrder k (D j))).hasWeakLineDerivOn (b i)
    rw [Wkp.value_firstOrder] at h
    filter_upwards [hM₂ i j, (hE i j).ae_eq h] with x h₁ h₂
    rw [h₁, h₂, innerSL_apply_apply]
  filter_upwards [Wkp.ae_value_add_sum_eq Fe Finset.univ Finset.univ M₁ M₂
    (hu₁.mono fun x h i _ j _ ↦ h i j) (hu₂.mono fun x h i _ j _ ↦ h i j)] with x hx
  rw [hx]

/-- **The derivative of a weak solution with `C^{k+2}` coefficients.** Let the entries of `a` be
of class `C^{k+2}` on an open set `U`, let `Ω` have compact closure contained in `U`, let
`F ∈ W^{k+1,2}(Ω)`, and let `u ∈ H^{k+2}(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`,
in the sense that `∫_Ω ⟨∇v, a ∇u⟩ = ∫_Ω F v` for every `v ∈ H¹₀(Ω)`. Then in every direction `e`
the weak derivative `∂ₑu` lies in `H¹(Ω)` and is a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼ(∂ₑu)) = G` in `Ω`

for some `G ∈ W^{k,2}(Ω)`. The differentiated equation
(`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn`) has right-hand
side `∂ₑF + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu)`, which lies in `W^{k,2}(Ω)` because multiplication
by the first and second derivatives of `a`, which are `Cᵏ`, preserves it. This is the case of
`TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_bddDerivOn` in which the
compactness of `closure Ω` bounds the derivatives of `a` on `Ω`.

No ellipticity is needed, and no boundary condition is imposed on `u`. -/
theorem exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_contDiffOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (hΩ : IsCompact (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hΩU : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ U) (k : ℕ)
    (ha : ∀ i j, ContDiffOn ℝ (k + 2) (fun x => a x i j) U) {F : Wkp mu Omega 2 (k + 1)}
    {u : W1p mu Omega 2} (hw : ∃ w : Wkp mu Omega 2 (k + 2), Wkp.value (k + 2) w = W1p.value u)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value (k + 1) F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (e : EuclideanSpace ℝ ι) :
    ∃ (d : W1p mu Omega 2) (G : Wkp mu Omega 2 k),
      HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 d (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value k G x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  -- The compactness of `closure Ω` bounds the derivatives of the entries on `Ω`.
  exact exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_bddDerivOn k
    (fun i j => ContDiffOn.bddDerivOn_of_isCompact_closure (by exact_mod_cast ha i j)
      hU.uniqueDiffOn Omega.isOpen hΩ hΩU) hw hu e

/-! ### Moving lower-order terms to the right-hand side -/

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

/-- The lower-order terms `⟪b, ∇u⟫ + c u` of `u ∈ H^{k+1}(Ω)`, for coefficients of class `Cᵏ` on a
neighbourhood of the compact set `closure Ω`, lie in `W^{k,2}(Ω)`. -/
theorem exists_wkp_value_ae_eq_inner_gradient_add_mul
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (hΩ : IsCompact (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hΩU : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ U) (k : ℕ)
    (hb : ContDiffOn ℝ k b U) (hc : ContDiffOn ℝ k c U) {u : W1p mu Omega 2}
    (w : Wkp mu Omega 2 (k + 1)) (hw : Wkp.value (k + 1) w = W1p.value u) :
    ∃ G : Wkp mu Omega 2 k, (Wkp.value k G : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x := by
  set e := EuclideanSpace.basisFun ι ℝ
  choose D hD using fun i ↦ Wkp.exists_hasWeakLineDerivOn_value k w (e i)
  rw [hw] at hD
  choose M hM using fun i ↦ Wkp.exists_value_ae_eq_mul_of_contDiffOn hU.uniqueDiffOn hΩ hΩU k
    (hb.inner ℝ (contDiffOn_const (c := e i))) (D i)
  obtain ⟨N, hN⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn hU.uniqueDiffOn hΩ hΩU
    k hc (Wkp.lowerOrder k w)
  refine ⟨∑ i, M i + N, ?_⟩
  have hDi : ∀ᵐ x ∂mu.restrict Omega, ∀ i, Wkp.value k (D i) x = ⟪e i, W1p.gradient u x⟫_ℝ :=
    Filter.eventually_all.2 fun i ↦ by
      filter_upwards [(hD i).ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (e i))] with x hx
      rw [hx, innerSL_apply_apply, real_inner_comm]
  have hMi : ∀ᵐ x ∂mu.restrict Omega, ∀ i, Wkp.value k (M i) x = ⟪b x, e i⟫_ℝ *
      Wkp.value k (D i) x := Filter.eventually_all.2 hM
  have hval : Wkp.value k (Wkp.lowerOrder k w) = W1p.value u := by rw [← Wkp.value_succ, hw]
  rw [Wkp.value_add]
  filter_upwards [Lp.coeFn_add (Wkp.value k (∑ i, M i)) (Wkp.value k N),
    Wkp.value_finsetSum_ae k Finset.univ M, hDi, hMi, hN] with x h₁ h₂ h₃ h₄ h₅
  simp only [h₁, Pi.add_apply, h₂, h₅, hval, h₄, h₃, e.sum_inner_mul_inner]

/-- **The forcing of the principal equation inherits the regularity of the solution.** Let the
drift `b` and the mass `c` be of class `Cᵏ` on an open set `U`, let `Ω` have compact closure
contained in `U`, let the principal energy density of `a` be essentially bounded on `Ω`, let
`F ∈ W^{k,2}(Ω)`, and let `u ∈ H^{k+1}(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`.

Then `u` is a weak solution of the principal equation `-∂ᵢ(aⁱʲ ∂ⱼu) = G` in `Ω` with
`G = F - ⟪b, ∇u⟫ - c u ∈ W^{k,2}(Ω)`. This is the case of
`TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top` where the coefficients are
`Cᵏ` up to the boundary of `Ω`, so that they lie in `W^{k,∞}(Ω)`.

No ellipticity is needed, and no boundary condition is imposed on `u`. -/
theorem exists_wkp_forcing_energyFormH1_principal_eq_of_contDiffOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U)
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hΩ : IsCompact (closure (Omega : Set (EuclideanSpace ℝ ι))))
    (hΩU : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ U) (k : ℕ) (hb : ContDiffOn ℝ k b U)
    (hc : ContDiffOn ℝ k c U) {F : Wkp mu Omega 2 k}
    {u : W1p mu Omega 2} (hw : ∃ w : Wkp mu Omega 2 (k + 1), Wkp.value (k + 1) w = W1p.value u)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ G : Wkp mu Omega 2 k, ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k G x * W1p.value (v : W1p mu Omega 2) x ∂mu :=
  exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top ha k
    (fun i => Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k hU
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.comp_contDiffOn hb) hΩ
      subset_closure hΩU)
    (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k hU hc hΩ subset_closure hΩU) hw hu

/-! ### Interior `H^{k+2}` regularity -/

/-- A weak solution restricts to an intermediate open set: for `V` with compact closure inside
`Ω` there is an open `W` with `closure V ⊆ W`, `closure W` compact and contained in `Ω`, on which
the restriction of `u` solves the same equation with the restricted data. -/
private theorem exists_energyFormH1_restrictL_eq_setIntegral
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

/-- The case `k = 0` of
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top`:
interior `H²` regularity for `C¹` principal coefficients and locally essentially bounded drift and
mass, from the locally Lipschitz case on an intermediate open set. -/
private theorem exists_value_eq_value_restrictL_two_of_wkpLoc_top [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hdiff : ∀ i j, ContDiffOn ℝ ((0 : ℕ) + 1) (fun x => a x i j) Omega)
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : ∀ W : Opens (EuclideanSpace ℝ ι), IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) →
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega → ∀ i, ∃ B : Wkp mu W ∞ 0,
        (Wkp.value 0 B : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict W] fun x => b x i)
    (hc : ∀ W : Opens (EuclideanSpace ℝ ι), IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) →
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega → ∃ C : Wkp mu W ∞ 0,
        (Wkp.value 0 C : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict W] c)
    {F : Wkp mu Omega 2 0} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value 0 F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 (0 + 2), Wkp.value (0 + 2) U =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) := by
  -- Interior `H²` regularity with bounded lower-order terms on an intermediate set `W`.
  obtain ⟨W, hWΩ, hVW₀, hWΩ₀, hWc, huW⟩ := exists_energyFormH1_restrictL_eq_setIntegral hu hV hVΩ
  obtain ⟨C, hC⟩ := hc W hWc hWΩ₀
  obtain ⟨U, hU⟩ := (ha.mono_set (SetLike.coe_subset_coe.mpr hWΩ))
    |>.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn
    (locallyLipschitzOn_matrixBilinearForm_of_contDiffOn W.isOpen
      fun i j => ((hdiff i j).mono (SetLike.coe_subset_coe.mpr hWΩ)).of_le (by simp))
    (memLp_piLp_iff.2 fun i => (hb W hWc hWΩ₀ i).elim fun B hB => (Lp.memLp _).ae_eq hB)
    ((Lp.memLp (Wkp.value 0 C)).ae_eq hC) huW hV hVW₀
  exact ⟨U, by rw [Wkp.value_succ, Wkp.value_one, hU, W1p.restrictL_restrictL]⟩

/-- **Interior `H^{k+2}` regularity with lower-order coefficients in `W^{k,∞}_loc`.** Let `a` be
uniformly elliptic on `Ω`, with entries of class `C^{k+1}` on `Ω`, let the coordinates `bᵢ` of the
drift and the mass `c` lie in `W^{k,∞}_loc(Ω)`, in the sense that on every open `W` whose closure
is compact and contained in `Ω` they represent elements of `W^{k,∞}(W)`, let `F ∈ W^{k,2}(Ω)`, and
let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`,

in the sense that `∫_Ω (⟨∇v, a ∇u⟩ + ⟪b, ∇u⟫ v + c u v) = ∫_Ω F v` for every `v ∈ H¹₀(Ω)`,
with no boundary condition on `u`. Then `u ∈ H^{k+2}_loc(Ω)`: on every open `V` whose closure is
compact and contained in `Ω`, the restriction of `u` is the value of an element of
`W^{k+2,2}(V)`.

At `k = 0` the drift and the mass are only locally essentially bounded. No regularity of `∂Ω`,
sign of `c` or smallness of `b` is assumed, and the coefficients and their derivatives need not be
bounded on `Ω`. -/
theorem UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) (k : ℕ)
    (hdiff : ∀ i j, ContDiffOn ℝ (k + 1) (fun x => a x i j) Omega)
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : ∀ W : Opens (EuclideanSpace ℝ ι), IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) →
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega → ∀ i, ∃ B : Wkp mu W ∞ k,
        (Wkp.value k B : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict W] fun x => b x i)
    (hc : ∀ W : Opens (EuclideanSpace ℝ ι), IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) →
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega → ∃ C : Wkp mu W ∞ k,
        (Wkp.value k C : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict W] c)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) := by
  induction k generalizing Omega V b c u with
  | zero => exact exists_value_eq_value_restrictL_two_of_wkpLoc_top ha hdiff hb hc hu hV hVΩ
  | succ k ih =>
    set e := EuclideanSpace.basisFun ι ℝ
    obtain ⟨W, hWΩ, hVW₀, hWΩ₀, hWc, huW⟩ := exists_energyFormH1_restrictL_eq_setIntegral hu hV hVΩ
    have hVW : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW₀)
    have hVΩ' : V ≤ Omega := hVW.trans hWΩ
    -- By induction, `u ∈ H^{k+2}(W)`, so on `W` it solves the principal equation with data in
    -- `W^{k+1,2}(W)`.
    -- The coefficients are one order more regular than the induction hypothesis needs.
    have hdiff' : ∀ i j, ContDiffOn ℝ (k + 1 + 1) (fun x => a x i j) Omega := fun i j => by
      simpa only [Nat.cast_add, Nat.cast_one] using hdiff i j
    obtain ⟨U₂, hU₂⟩ := ih ha (fun i j => (hdiff' i j).of_le le_self_add)
      (fun W' hW'c hW'Ω i => by
        obtain ⟨B, hB⟩ := hb W' hW'c hW'Ω i
        exact ⟨Wkp.lowerOrder k B, by rwa [Wkp.value_succ] at hB⟩)
      (fun W' hW'c hW'Ω => by
        obtain ⟨C, hC⟩ := hc W' hW'c hW'Ω
        exact ⟨Wkp.lowerOrder k C, by rwa [Wkp.value_succ] at hC⟩)
      (F := Wkp.lowerOrder k F) (fun v => by rw [hu v, Wkp.value_succ]) (V := W) hWc hWΩ₀
    have haW : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict W) :=
      memLp_energyIntegrand_of_continuousOn hWc
        ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
          (hdiff i j).continuousOn).mono hWΩ₀) continuousOn_const continuousOn_const
    obtain ⟨G, hG⟩ := exists_wkp_forcing_energyFormH1_principal_eq_of_wkp_top haW (k + 1)
      (hb W hWc hWΩ₀) (hc W hWc hWΩ₀) ⟨U₂, hU₂⟩ huW
    -- Each `∂ₗu` solves a principal equation on `W` with data in `W^{k,2}(W)`, so by induction,
    -- with no lower-order terms, it lies in `W^{k+2,2}(V)`.
    have hzero : ∀ W' : Opens (EuclideanSpace ℝ ι), ∃ Z : Wkp mu W' ∞ k,
        (Wkp.value k Z : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict W'] 0 := fun W' =>
      (Wkp.exists_value_ae_eq_const k 0).imp fun _ h => h.1
    have hderiv : ∀ l, ∃ Z : Wkp mu V 2 (k + 2), HasWeakLineDerivOn mu V
        (W1p.value (W1p.restrictL hVΩ' u)) (Wkp.value (k + 2) Z) (e l) := fun l => by
      obtain ⟨d, G', hd, hdG⟩ :=
        exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_contDiffOn Omega.isOpen
          hWc hWΩ₀ k (fun i j => by simpa only [add_assoc, one_add_one_eq_two] using hdiff' i j)
          ⟨U₂, hU₂⟩ hG (e l)
      obtain ⟨Z, hZ⟩ := ih (ha.mono_set (SetLike.coe_subset_coe.mpr hWΩ))
        (fun i j => ((hdiff' i j).mono (SetLike.coe_subset_coe.mpr hWΩ)).of_le le_self_add)
        (fun W' _ _ _ => hzero W') (fun W' _ _ => hzero W') hdG hV hVW₀
      refine ⟨Z, ((hd.mono hVW).congr_ae ?_).congr_ae_deriv ?_⟩
      · exact ((W1p.value_restrictL_ae hWΩ u).filter_mono
          (ae_mono (Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hVW)))).trans
          (W1p.value_restrictL_ae hVΩ' u).symm
      · rw [hZ]
        exact (W1p.value_restrictL_ae hVW d).symm
    exact Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn e _ (k + 2) hderiv

/-- **Interior `H^{k+2}` regularity for differentiable coefficients.** Let `a` be uniformly
elliptic on `Ω`, with entries of class `C^{k+1}` on `Ω`, let the drift `b` and the mass `c` be of
class `Cᵏ` on `Ω`, let `F ∈ W^{k,2}(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`,

in the sense that `∫_Ω (⟨∇v, a ∇u⟩ + ⟪b, ∇u⟫ v + c u v) = ∫_Ω F v` for every `v ∈ H¹₀(Ω)`,
with no boundary condition on `u`. Then `u ∈ H^{k+2}_loc(Ω)`: on every open `V` whose closure is
compact and contained in `Ω`, the restriction of `u` is the value of an element of
`W^{k+2,2}(V)`. This is the case of
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top` where
the drift and the mass are `Cᵏ`, so that they lie in `W^{k,∞}_loc(Ω)`.

No regularity of `∂Ω`, sign of `c` or smallness of `b` is assumed, and the coefficients and
their derivatives need not be bounded on `Ω`. -/
theorem UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) (k : ℕ)
    (hdiff : ∀ i j, ContDiffOn ℝ (k + 1) (fun x => a x i j) Omega)
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiffOn ℝ k b Omega) (hc : ContDiffOn ℝ k c Omega)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) :=
  ha.exists_value_eq_value_restrictL_of_contDiffOn_of_wkpLoc_top k hdiff
    (fun _ hWc hWΩ i => Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Omega.isOpen
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.comp_contDiffOn hb) hWc
      subset_closure hWΩ)
    (fun _ hWc hWΩ => Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Omega.isOpen hc hWc
      subset_closure hWΩ) hu hV hVΩ

/-- **Interior `H^{k+2}` regularity for a constant principal coefficient.** Let `A` be a
constant, uniformly elliptic matrix, let the drift `b` and the mass `c` be of class `Cᵏ` on `Ω`,
let `F ∈ W^{k,2}(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(Aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`,

in the sense that `∫_Ω (⟨∇v, A ∇u⟩ + ⟪b, ∇u⟫ v + c u v) = ∫_Ω F v` for every `v ∈ H¹₀(Ω)`,
with no boundary condition on `u`. Then `u ∈ H^{k+2}_loc(Ω)`: on every open `V` whose closure is
compact and contained in `Ω`, the restriction of `u` is the value of an element of
`W^{k+2,2}(V)`. This is the constant case of
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn`.

No regularity of `∂Ω` is assumed. -/
theorem UniformlyEllipticOn.exists_value_eq_value_restrictL {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (k : ℕ)
    (hb : ContDiffOn ℝ k b Omega) (hc : ContDiffOn ℝ k c Omega)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 (fun _ => A) b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
      W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) := by
  classical
  exact (uniformlyEllipticOn_const _ hlam hA).exists_value_eq_value_restrictL_of_contDiffOn k
    (fun _ _ => contDiffOn_const) hb hc hu hV hVΩ

/-! ### The interior `H^{k+2}` estimate -/

/-- For coefficients with an essentially bounded energy density on `W`, the pairs
`(u, F) ∈ H¹(W) × W^{k,2}(W)` such that `u` is a weak solution on `W` with forcing `F` form a
closed subspace, since the energy form is continuous on `H¹(W)`. -/
private theorem exists_isClosed_and_mem_iff_energyFormH1_eq {W : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict W)) (k : ℕ) :
    ∃ S : Submodule ℝ (W1p mu W 2 × Wkp mu W 2 k), IsClosed (S : Set (W1p mu W 2 × Wkp mu W 2 k)) ∧
      ∀ p, p ∈ S ↔ ∀ v : W1p0 mu W 2, energyFormH1 a b c p.1 (v : W1p mu W 2) =
        ∫ x in W, Wkp.value k p.2 x * W1p.value (v : W1p mu W 2) x ∂mu := by
  -- `S` is the joint kernel of the functionals `(u, F) ↦ a(u, v) - ∫ F v`.
  let φ : W1p0 mu W 2 → (W1p mu W 2 × Wkp mu W 2 k) →L[ℝ] ℝ := fun v =>
    ((energyFormH1L hcoeff).flip (v : W1p mu W 2)).comp (ContinuousLinearMap.fst ℝ _ _) -
      ((innerSL ℝ (W1p.value (v : W1p mu W 2))).comp (Wkp.valueL k)).comp
        (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨⨅ v, LinearMap.ker (φ v : (W1p mu W 2 × Wkp mu W 2 k) →ₗ[ℝ] ℝ), ?_, fun p => ?_⟩
  · rw [Submodule.coe_iInf]
    exact isClosed_iInter fun v => (φ v).isClosed_ker
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine forall_congr' fun v => ?_
  have hφ : φ v p = energyFormH1 a b c p.1 (v : W1p mu W 2) -
      ∫ x in W, Wkp.value k p.2 x * W1p.value (v : W1p mu W 2) x ∂mu := by
    simp only [φ, _root_.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
      energyFormH1L_apply, innerSL_apply_apply, Wkp.valueL_apply, L2.inner_def,
      RCLike.inner_apply, conj_trivial]
  rw [hφ, sub_eq_zero]

/-- The interior `H^{k+2}` estimate with the `H¹` norm of the solution on the right: there is an
open `W` between `V` and `Ω`, with compact closure in `Ω`, such that
`‖u‖_{W^{k+2,2}(V)} ≤ C (‖F‖_{W^{k,2}(Ω)} + ‖u‖_{H¹(W)})`, by the closed graph theorem. -/
private theorem UniformlyEllipticOn.exists_norm_le_norm_add_norm_of_value_eq_value_restrictL
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) (k : ℕ)
    (hdiff : ∀ i j, ContDiffOn ℝ (k + 1) (fun x => a x i j) Omega)
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiffOn ℝ k b Omega) (hc : ContDiffOn ℝ k c Omega)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ (W : Opens (EuclideanSpace ℝ ι)) (hWΩ : closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega),
      IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) ∧ ∃ C, 0 ≤ C ∧
      ∀ (F : Wkp mu Omega 2 k) (u : W1p mu Omega 2),
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∀ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
          W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) →
        ‖U‖ ≤ C * (‖F‖ +
          ‖W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)) u‖) := by
  -- An intermediate open set `W`, on which the coefficients are bounded.
  obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
    exists_open_between_and_isCompact_closure hV Omega.isOpen hVΩ
  set W : Opens (EuclideanSpace ℝ ι) := ⟨W₀, hW₀⟩
  have hWΩ : W ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ₀)
  have hVW : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW₀)
  have hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict W) :=
    memLp_energyIntegrand_of_continuousOn hWc
      ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hdiff i j).continuousOn).mono
        hWΩ₀) (hb.continuousOn.mono hWΩ₀) (hc.continuousOn.mono hWΩ₀)
  -- The closed subspace of solution-forcing pairs on `W`.
  obtain ⟨S, hS, hmem⟩ := exists_isClosed_and_mem_iff_energyFormH1_eq hcoeff k
  have : CompleteSpace S := hS.completeSpace_coe
  -- Interior regularity on `W` factors the value map through `W^{k+2,2}(V)`, boundedly.
  let f : S →L[ℝ] Lp ℝ 2 (mu.restrict V) :=
    W1p.valueL.comp ((W1p.restrictL hVW).comp ((ContinuousLinearMap.fst ℝ _ _).comp S.subtypeL))
  have hf (p : S) : f p = W1p.value (W1p.restrictL hVW (p : W1p mu W 2 × Wkp mu W 2 k).1) := by
    simp only [f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      Submodule.subtypeL_apply, W1p.valueL_apply]
  have hrange : LinearMap.range (f : S →ₗ[ℝ] Lp ℝ 2 (mu.restrict V)) ≤
      LinearMap.range (Wkp.valueL (mu := mu) (Omega := V) (p := 2) (k + 2) :
        Wkp mu V 2 (k + 2) →ₗ[ℝ] Lp ℝ 2 (mu.restrict V)) := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨U, hU⟩ := (ha.mono_set (SetLike.coe_subset_coe.mpr hWΩ))
      |>.exists_value_eq_value_restrictL_of_contDiffOn k
      (fun i j => (hdiff i j).mono (SetLike.coe_subset_coe.mpr hWΩ))
      (hb.mono (SetLike.coe_subset_coe.mpr hWΩ)) (hc.mono (SetLike.coe_subset_coe.mpr hWΩ))
      ((hmem p).1 p.property) hV hVW₀
    exact ⟨U, by rw [ContinuousLinearMap.coe_coe, Wkp.valueL_apply, hU]; exact (hf p).symm⟩
  have hinj : Function.Injective (Wkp.valueL (mu := mu) (Omega := V) (p := 2) (k + 2)) :=
    fun U U' h => Wkp.ext (k + 2) (by rwa [Wkp.valueL_apply, Wkp.valueL_apply] at h)
  obtain ⟨C, hC0, hC⟩ := ContinuousLinearMap.exists_norm_le_of_range_le_range (𝕜 := ℝ) (E := S)
    (F := Lp ℝ 2 (mu.restrict V)) (G := Wkp mu V 2 (k + 2)) f (Wkp.valueL (k + 2)) hinj hrange
  refine ⟨W, hWΩ₀, hWc, C, hC0, fun F u hu U hU => ?_⟩
  -- The restriction of a solution on `Ω` is a solution on `W`.
  have hp : (W1p.restrictL hWΩ u, Wkp.restrictL hWΩ k F) ∈ S := by
    refine (hmem _).2 fun v => ?_
    rw [energyFormH1_restrictL_eq_setIntegral hWΩ hu v]
    refine integral_congr_ae ?_
    filter_upwards [Wkp.value_restrictL_ae hWΩ k F] with x hx
    rw [hx]
  have hle := hC ⟨_, hp⟩ U (by rw [Wkp.valueL_apply, hf, W1p.restrictL_restrictL, hU])
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [← Submodule.norm_coe, Prod.norm_def]
  exact max_le (le_add_of_nonneg_left (norm_nonneg F))
    ((Wkp.norm_restrictL_le hWΩ k F).trans (le_add_of_nonneg_right (norm_nonneg _)))

/-- **The interior `H^{k+2}` estimate** (Evans, §6.3.1, Theorem 2). Let `a` be uniformly elliptic
on `Ω`, with entries of class `C^{k+1}` on `Ω`, let the drift `b` and the mass `c` be of class `Cᵏ`
on `Ω`, and let `V` be an open set whose closure is compact and contained in `Ω`. Then there is a
constant `C`, depending on `k`, `V`, `Ω` and the coefficients, such that every weak solution
`u ∈ H¹(Ω)` of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`, with `F ∈ W^{k,2}(Ω)`,

satisfies `‖u‖_{W^{k+2,2}(V)} ≤ C (‖F‖_{W^{k,2}(Ω)} + ‖u‖_{L²(Ω)})`. Here the restriction of `u` to
`V` is identified with the element `U` of `W^{k+2,2}(V)` that has the same value, which exists by
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn`.

As for the regularity statement, no regularity of `∂Ω`, sign of `c` or smallness of `b` is
assumed, and the coefficients need not be bounded on `Ω`. -/
theorem UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL_of_contDiffOn
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) (k : ℕ)
    (hdiff : ∀ i j, ContDiffOn ℝ (k + 1) (fun x => a x i j) Omega)
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : ContDiffOn ℝ k b Omega) (hc : ContDiffOn ℝ k c Omega)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ C, 0 ≤ C ∧ ∀ (F : Wkp mu Omega 2 k) (u : W1p mu Omega 2),
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
        W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) →
      ‖U‖ ≤ C * (‖F‖ + ‖W1p.value u‖) := by
  -- The `H^{k+2}(V)` norm is bounded by the `H¹(W)` norm, and that by the `L²(Ω)` norms.
  obtain ⟨W, hWΩ, hWc, C₁, hC₁, hW⟩ :=
    ha.exists_norm_le_norm_add_norm_of_value_eq_value_restrictL (mu := mu) k hdiff hb hc hV hVΩ
  obtain ⟨C₂, hC₂, hH1⟩ := ha.exists_norm_restrictL_le_of_continuousOn (mu := mu)
    ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hdiff i j).continuousOn)
      |>.aestronglyMeasurable Omega.isOpen.measurableSet) hb.continuousOn hc.continuousOn hWc hWΩ
  refine ⟨C₁ * (1 + C₂), by positivity, fun F u hu U hU => ?_⟩
  calc ‖U‖ ≤ _ := hW F u hu U hU
    _ ≤ C₁ * (‖F‖ + C₂ * (‖F‖ + ‖W1p.value u‖)) := by
        gcongr
        exact (hH1 _ u hu).trans (by gcongr; exact Wkp.norm_value_le k F)
    _ ≤ C₁ * ((1 + C₂) * (‖F‖ + ‖W1p.value u‖)) := by
        gcongr
        linarith [norm_nonneg (W1p.value u)]
    _ = C₁ * (1 + C₂) * (‖F‖ + ‖W1p.value u‖) := by ring

/-- **The interior `H^{k+2}` estimate for a constant principal coefficient.** Let `A` be a
constant, uniformly elliptic matrix, let the drift `b` and the mass `c` be of class `Cᵏ` on `Ω`,
and let `V` be an open set whose closure is compact and contained in `Ω`. Then there is a
constant `C` such that every weak solution `u ∈ H¹(Ω)` of

`-∂ᵢ(Aⁱʲ ∂ⱼu) + ⟪b, ∇u⟫ + c u = F` in `Ω`, with `F ∈ W^{k,2}(Ω)`,

satisfies `‖u‖_{W^{k+2,2}(V)} ≤ C (‖F‖_{W^{k,2}(Ω)} + ‖u‖_{L²(Ω)})`. This is the constant case of
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL_of_contDiffOn`. -/
theorem UniformlyEllipticOn.exists_norm_le_of_value_eq_value_restrictL {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (k : ℕ)
    (hb : ContDiffOn ℝ k b Omega) (hc : ContDiffOn ℝ k c Omega)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ C, 0 ≤ C ∧ ∀ (F : Wkp mu Omega 2 k) (u : W1p mu Omega 2),
      (∀ v : W1p0 mu Omega 2, energyFormH1 (fun _ => A) b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ U : Wkp mu V 2 (k + 2), Wkp.value (k + 2) U =
        W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) →
      ‖U‖ ≤ C * (‖F‖ + ‖W1p.value u‖) := by
  classical
  exact (uniformlyEllipticOn_const _ hlam hA)
    |>.exists_norm_le_of_value_eq_value_restrictL_of_contDiffOn k (fun _ _ => contDiffOn_const)
      hb hc hV hVΩ

end PDE

end TauCeti
