/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Contraction
public import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Mean oscillation of the Hessian for non-divergence-form equations

Let `A` be a constant coefficient matrix, uniformly elliptic with constants `0 < λ ≤ Λ`, and let
`u ∈ W^{2,2}(Ω)` be a strong solution of

`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on a ball `B_r = ball x₀ r ⊆ Ω ⊆ ℝ^{n+1}`.

Then `f ∈ L²(B_r)`, and this file proves that the square mean oscillation
`ψ(t) = ∫_{B_t} ‖D²u - (D²u)_{B_t}‖²` of the weak Hessian decays from `B_r` to `B_ρ` like that of a
solution of the homogeneous equation, up to the `L²` norm of `f`:

`ψ(ρ) ≤ (n + 1)² (4 D (ρ / r)^(n + 3) ψ(r) + ((4 D + 2) / λ²) ∫_{B_r} f²)`

for `0 < ρ ≤ r`, with `D = 2^(3n + 13) (n + 2)² (Λ / λ)^((n + 3) / 2)`
(`TauCeti.PDE.setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_add_of_sum_mul_inner_eq`).
Here `D²u` is the weak Hessian `TauCeti.Wkp.iteratedGradient 1 u`, with the operator norm.
Dividing by `|B_ρ|` and writing `κ = r / ρ`, it gives the estimate

`⨍_{B_ρ} ‖D²u - (D²u)_{B_ρ}‖² ≤ C κ⁻² ⨍_{B_r} ‖D²u‖² + C κ^(n + 1) ⨍_{B_r} f²`

for the mean oscillation of the Hessian in Krylov's proof of the `W^{2,p}` estimates for
coefficients of vanishing mean oscillation, where it is combined with the Fefferman–Stein
inequality for the sharp maximal function.

For a measurable coefficient matrix `a`, neither continuous nor symmetric, and a strong solution
of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` on `B_r`, freezing the coefficients at `A` gives
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f + ∑ᵢⱼ (A - a)ᵢⱼ ∂ᵢ∂ⱼu`. With `θ(x) = ‖a(x) - A‖`, in the operator norm of the
attached bilinear forms `TauCeti.PDE.matrixBilinearForm`, the extra term is at most
`(n + 1) θ ‖D²u‖` (`Matrix.abs_contraction_le_mul_norm_matrixBilinearForm_mul_norm`), so

`ψ(ρ) ≤ (n + 1)² (4 D (ρ / r)^(n + 3) ψ(r)`
`  + (2 (4 D + 2) / λ²) (∫_{B_r} f² + (n + 1)² ∫_{B_r} θ² ‖D²u‖²))`

(`setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le`).
If `θ ≤ K` on `B_r` and `D²u ∈ L^{2q}(B_r)` for Hölder conjugate exponents `q, q'`, Hölder's
inequality turns the coefficient term into the mean deviation `⨍_{B_r} θ`, which gives the
scale-invariant averaged form
(`setAverage_ball_norm_iteratedGradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le`).
These are the non-divergence counterparts of the gradient estimates in
`TauCeti.Analysis.PDE.Regularity.MeanOscillation`.

## The argument

Each first derivative `∂ₖu` lies in `H¹(Ω)`, and differentiating the equation shows that it
solves the divergence-form equation `-div(A ∇(∂ₖu)) = -div(f eₖ)` weakly: for every test function
`φ`, moving `∂ₖ` and then the remaining derivative onto `φ` gives
`∫ ⟨A ∇(∂ₖu), ∇φ⟩ = ∫ f ∂ₖφ`
(`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn` and
`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn`; for any
`u ∈ W^{2,2}(Ω)`, with `f = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`, this is
`TauCeti.PDE.exists_gradient_ae_eq_iteratedGradient_apply_and_energyFormH1_eq`, and along any
direction
`TauCeti.PDE.gradient_ae_eq_iteratedGradient_apply_and_energyFormH1_eq_of_hasWeakLineDerivOn`). The
comparison with the frozen problem for divergence-form equations with `L²` data
(`TauCeti.PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_forall_energyFormH1_eq`)
then bounds the square mean oscillation of `∇(∂ₖu)`, which is the column `D²u eₖ` of the Hessian
by the symmetry of weak second derivatives; along any direction `τ`, the column `D²u τ` satisfies
the same estimate, with no equation for `u` assumed
(`TauCeti.PDE.setIntegral_ball_norm_iteratedGradient_apply_sub_setAverage_sq_le`). Summing over
`k`, the operator norm is controlled by the columns: `‖T‖² ≤ (n + 1) ∑ₖ ‖T eₖ‖²` and `‖T eₖ‖ ≤ ‖T‖`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS, 2008,
  Chapter 3 (mean oscillation estimates for the second derivatives).
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475 (freezing coefficients of small mean
  oscillation).
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Section 5.3 (comparison with the frozen problem).
-/

public section

open InnerProductSpace MeasureTheory Metric TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ r : ℝ}

/-- A strong solution `u ∈ W^{2,2}(Ω)` of `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` with constant `A` has first
derivatives `∂ᵥu ∈ H¹(Ω)` solving `-div(A ∇(∂ᵥu)) = -div(f v)` weakly. -/
private theorem energyFormH1_eq_setIntegral_inner_smul
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (heq : ∀ᵐ x ∂(volume.restrict Omega), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    {D : Fin (n + 1) → W1p volume Omega 2}
    (hD : ∀ j, HasWeakLineDerivOn volume Omega (W1p.value (Wkp.lowerOrder 1 u))
      (W1p.value (D j)) (EuclideanSpace.single j 1))
    (hDg : ∀ i j, (fun x => ⟪W1p.gradient (D j) x, EuclideanSpace.single i 1⟫_ℝ)
      =ᵐ[volume.restrict Omega]
        fun x => ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ)
    {v : EuclideanSpace ℝ (Fin (n + 1))} {d : W1p volume Omega 2}
    (hd : HasWeakLineDerivOn volume Omega (W1p.value (Wkp.lowerOrder 1 u)) (W1p.value d) v)
    (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 (fun _ => A) 0 0 d (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∫ x in Omega, ⟪f x • v, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
  have hA : ∀ i j, ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => A i j) Omega :=
    fun _ _ => contDiffOn_const
  have hD' : ∀ j, HasWeakLineDerivOn volume Omega (W1p.value (Wkp.lowerOrder 1 u))
      (W1p.value (D j)) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) := by
    simpa only [EuclideanSpace.basisFun_apply] using hD
  -- Move `∂ᵥ` from `∂ᵥu` onto the test function; the coefficients are constant.
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn
      (fun i j => (hA i j).of_le (by simp)) hd φ,
    energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn hA hD']
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul, zero_add,
    EuclideanSpace.basisFun_apply]
  -- The energy form with zero coefficients vanishes.
  have h0 : energyFormH1 (fun _ => Matrix.of fun _ _ => (0 : ℝ)) 0 0 (Wkp.lowerOrder 1 u)
      (W1p.ofTestFunctionₗ volume Omega 2 φ) = 0 := by
    rw [energyFormH1_zero_zero_eq_setIntegral _ (Wkp.lowerOrder 1 u)]
    simp [Matrix.mulVec, dotProduct]
  rw [h0, sub_zero, neg_neg]
  refine integral_congr_ae ?_
  filter_upwards [heq, ae_all_iff.2 fun i => ae_all_iff.2 fun j => hDg i j] with x hx hxD
  simp only [hxD, hx, real_inner_smul_left, TestFunction.lineDerivOp_apply]
  rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, real_inner_comm,
    inner_gradient_left, mul_comm]

/-- The weak Hessian of `u` is square integrable on `Ω`. -/
private theorem memLp_iteratedGradient_one
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2) :
    MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict Omega) :=
  Lp.memLp _

/-- Each column of the weak Hessian of `u` is square integrable on `Ω`. -/
private theorem memLp_iteratedGradient_one_apply
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    MemLp (fun x => Wkp.iteratedGradient 1 u x v : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) 2 (volume.restrict Omega) :=
  (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) v).comp_memLp'
    (memLp_iteratedGradient_one u)

/-- The set average of the weak Hessian over a ball in `Ω`, applied to a vector, is the set
average of the corresponding column. -/
private theorem setAverage_ball_iteratedGradient_apply
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {t : ℝ} (ht : ball x₀ t ⊆ Omega) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (⨍ y in ball x₀ t, Wkp.iteratedGradient 1 u y) v =
      ⨍ y in ball x₀ t, Wkp.iteratedGradient 1 u y v :=
  ContinuousLinearMap.average_apply
    ((memLp_iteratedGradient_one u).integrableOn_of_subset one_le_two ht
      measure_ball_lt_top.ne) v

/-- **The differentiated equation for constant coefficients, in one direction.** Let
`u ∈ W^{2,2}(Ω)`, `Ω ⊆ ℝ^{n+1}` open, and let `d ∈ H¹(Ω)` be its weak derivative `∂ᵥu` along `v`.
Then the gradient of `d` is the column `D²u v` of the weak Hessian almost everywhere, and for every
constant matrix `A`, `d` solves the equation `-div(A ∇d) = -div(g v)` weakly in `Ω`, with
`g = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`: for every test function `φ`, `∫_Ω ⟨A ∇d, ∇φ⟩ = ∫_Ω g ∂ᵥφ`. No equation for
`u` is assumed. -/
theorem gradient_ae_eq_iteratedGradient_apply_and_energyFormH1_eq_of_hasWeakLineDerivOn
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {v : EuclideanSpace ℝ (Fin (n + 1))} {d : W1p volume Omega 2}
    (hd : HasWeakLineDerivOn volume Omega (Wkp.value 2 u) (W1p.value d) v) :
    (W1p.gradient d : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict Omega] (fun x => Wkp.iteratedGradient 1 u x v) ∧
      ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (φ : 𝓓(Omega, ℝ)),
        energyFormH1 (fun _ => A) 0 0 d (W1p.ofTestFunctionₗ volume Omega 2 φ) =
          ∫ x in Omega, ⟪(∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x
            (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) • v,
              ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
  choose D hD₀ hDg using fun j : Fin (n + 1) =>
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u (EuclideanSpace.single j 1)
  have hD : ∀ j, HasWeakLineDerivOn volume Omega (W1p.value (Wkp.lowerOrder 1 u))
      (W1p.value (D j)) (EuclideanSpace.single j 1) := fun j => by
    simpa only [Wkp.value_succ 1 u, Wkp.value_one] using hD₀ j
  have hd₁ : HasWeakLineDerivOn volume Omega (W1p.value (Wkp.lowerOrder 1 u)) (W1p.value d) v := by
    simpa only [Wkp.value_succ 1 u, Wkp.value_one] using hd
  refine ⟨?_, fun A φ => energyFormH1_eq_setIntegral_inner_smul u (A := A)
    (ae_of_all _ fun _ => rfl) hD (fun i j => hDg j _) hd₁ φ⟩
  -- `d` is the derivative along `v` whose gradient is given by the weak Hessian.
  obtain ⟨d', hd'₀, hd'g⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u v
  obtain rfl : d' = d := W1p.ext_value (Lp.ext (hd'₀.ae_eq hd))
  filter_upwards [ae_all_iff.2 fun i => hd'g (EuclideanSpace.single i 1),
    ae_all_iff.2 fun i => Wkp.inner_iteratedGradient_one_apply_ae_eq u
      (EuclideanSpace.single i 1) v] with x h1 h2
  refine ext_inner_right_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis fun i => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [h1 i, h2 i]

/-- **The differentiated equation for constant coefficients.** Let `u ∈ W^{2,2}(Ω)`, `Ω ⊆ ℝ^{n+1}`
open. Its weak first derivatives are elements `Dₖ = ∂ₖu` of `H¹(Ω)` whose gradients are the columns
`D²u eₖ` of the weak Hessian almost everywhere, and which solve, for every constant matrix `A`, the
equation `-div(A ∇Dₖ) = -div(g eₖ)` weakly in `Ω`, with `g = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`: for every test
function `φ`, `∫_Ω ⟨A ∇Dₖ, ∇φ⟩ = ∫_Ω g ∂ₖφ`. No equation for `u` is assumed. -/
theorem exists_gradient_ae_eq_iteratedGradient_apply_and_energyFormH1_eq
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2) :
    ∃ D : Fin (n + 1) → W1p volume Omega 2,
      (∀ k, (W1p.gradient (D k) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
          =ᵐ[volume.restrict Omega]
        fun x => Wkp.iteratedGradient 1 u x (EuclideanSpace.single k 1)) ∧
      ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin (n + 1)) (φ : 𝓓(Omega, ℝ)),
        energyFormH1 (fun _ => A) 0 0 (D k) (W1p.ofTestFunctionₗ volume Omega 2 φ) =
          ∫ x in Omega, ⟪(∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x
            (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) • EuclideanSpace.single k 1,
              ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
  choose D hD using fun k : Fin (n + 1) =>
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u (EuclideanSpace.single k 1)
  have h := fun k =>
    gradient_ae_eq_iteratedGradient_apply_and_energyFormH1_eq_of_hasWeakLineDerivOn u (hD k).1
  exact ⟨D, fun k => (h k).1, fun A k => (h k).2 A⟩

/-- The square mean oscillation of the Hessian over a ball in `Ω` is controlled by the sum of
those of its columns, with the factor `n + 1`. -/
private theorem setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_sum
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {t : ℝ} (ht : ball x₀ t ⊆ Omega) :
    ∫ x in ball x₀ t,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ t, Wkp.iteratedGradient 1 u y‖ ^ 2 ≤
      (n + 1) * ∑ k, ∫ x in ball x₀ t, ‖(Wkp.iteratedGradient 1 u x -
        ⨍ y in ball x₀ t, Wkp.iteratedGradient 1 u y) (EuclideanSpace.single k 1)‖ ^ 2 := by
  have hH := memLp_iteratedGradient_one u
  have hint : ∀ k : Fin (n + 1), Integrable (fun x => ‖(Wkp.iteratedGradient 1 u x -
      ⨍ y in ball x₀ t, Wkp.iteratedGradient 1 u y) (EuclideanSpace.single k 1)‖ ^ 2)
        (volume.restrict (ball x₀ t)) := fun k =>
    (memLp_iteratedGradient_one_apply u (EuclideanSpace.single k 1)
      ).integrableOn_norm_sub_sq_of_subset ht measure_ball_lt_top.ne
      ((⨍ y in ball x₀ t, Wkp.iteratedGradient 1 u y) (EuclideanSpace.single k 1))
  rw [← integral_finsetSum _ fun k _ => hint k, ← integral_const_mul]
  refine setIntegral_mono_on ?_ ((integrable_finsetSum _ fun k _ => hint k).const_mul _)
    measurableSet_ball fun x _ => ?_
  · exact hH.integrableOn_norm_sub_sq_of_subset ht measure_ball_lt_top.ne _
  · simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, EuclideanSpace.basisFun_apply] using
      ContinuousLinearMap.opNorm_sq_le_card_mul_sum_norm_apply_sq_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)

/-- **The interior estimate for one column of the Hessian.** Let `u ∈ W^{2,2}(Ω)` and let `A` be a
constant matrix, uniformly elliptic on `B(x₀, r) ⊆ Ω` with constants `λ, Λ`. For every direction
`τ` and `0 < ρ ≤ r`, the square mean oscillation of the column `D²u τ` decays from `B(x₀, r)` to
`B(x₀, ρ)` like that of a solution of the homogeneous equation, up to the `L²` norm of
`g = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`: with `D = 2^(3n + 13) (n + 2)² (Λ / λ)^((n + 3) / 2)`,

`∫_{B_ρ} ‖D²u τ - (D²u τ)_{B_ρ}‖² ≤ 4 D (ρ / r)^(n + 3) ∫_{B_r} ‖D²u τ - (D²u τ)_{B_r}‖²`
`  + ((4 D + 2) / λ²) ‖τ‖² ∫_{B_r} g²`.

No equation for `u` is assumed: the derivative `∂_τ u ∈ H¹(Ω)` solves `-div(A ∇(∂_τ u)) = -div(g τ)`
and its gradient is `D²u τ`. -/
theorem setIntegral_ball_norm_iteratedGradient_apply_sub_setAverage_sq_le
    {lam Lam : ℝ} (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    (hball : ball x₀ r ⊆ Omega) (hρ : 0 < ρ) (hρr : ρ ≤ r) (τ : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x in ball x₀ ρ, ‖Wkp.iteratedGradient 1 u x τ -
        ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y τ‖ ^ 2 ≤
      4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ (n + 3) *
          (∫ x in ball x₀ r, ‖Wkp.iteratedGradient 1 u x τ -
            ⨍ y in ball x₀ r, Wkp.iteratedGradient 1 u y τ‖ ^ 2) +
        (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
          ‖τ‖ ^ 2 * ∫ x in ball x₀ r, Matrix.contraction A (Wkp.iteratedGradient 1 u x) ^ 2 := by
  -- The derivative `d = ∂_τ u ∈ H¹(Ω)` solves `-div(A ∇d) = -div(g τ)`, and `∇d = D²u τ`.
  obtain ⟨d, hd, -⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u τ
  obtain ⟨hcol, hdeq⟩ :=
    gradient_ae_eq_iteratedGradient_apply_and_energyFormH1_eq_of_hasWeakLineDerivOn u hd
  have hGc : MemLp (fun x => (∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) • τ - 0) 2
      (volume.restrict (ball x₀ r)) := by
    simpa only [sub_zero, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Matrix.contraction_apply] using
      (((ContinuousLinearMap.toSpanSingleton ℝ τ).comp (Matrix.contraction A)).comp_memLp'
        (memLp_iteratedGradient_one u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have h := setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_forall_energyFormH1_eq hA
    (hdeq A) hball hGc hρ hρr
  -- Replace `∇d` by the column `D²u τ` on the balls.
  have hosc (s : ℝ) (hs : s ≤ r) :
      ∫ x in ball x₀ s, ‖W1p.gradient d x - ⨍ y in ball x₀ s, W1p.gradient d y‖ ^ 2 =
        ∫ x in ball x₀ s, ‖Wkp.iteratedGradient 1 u x τ -
          ⨍ y in ball x₀ s, Wkp.iteratedGradient 1 u y τ‖ ^ 2 := by
    have hcs := ae_restrict_of_ae_restrict_of_subset ((ball_subset_ball hs).trans hball) hcol
    rw [average_congr hcs]
    exact integral_congr_ae (hcs.mono fun x hx => by simp only [hx])
  rw [hosc ρ hρr, hosc r le_rfl] at h
  refine h.trans_eq ?_
  have hG (x : EuclideanSpace ℝ (Fin (n + 1))) : ‖(∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) • τ - 0‖ ^ 2 =
        ‖τ‖ ^ 2 * Matrix.contraction A (Wkp.iteratedGradient 1 u x) ^ 2 := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Matrix.contraction_apply,
      mul_comm]
  simp only [hG, integral_const_mul]
  ring

/-- The comparison estimate for one column of the Hessian of a strong solution on all of `Ω`. -/
private theorem setIntegral_ball_norm_column_sub_setAverage_sq_le_aux
    {lam Lam : ℝ} (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hball : ball x₀ r ⊆ Omega)
    (heq : ∀ᵐ x ∂(volume.restrict Omega), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (k : Fin (n + 1)) :
    ∫ x in ball x₀ ρ, ‖(Wkp.iteratedGradient 1 u x -
        ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y) (EuclideanSpace.single k 1)‖ ^ 2 ≤
      4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ (n + 3) *
          (∫ x in ball x₀ r,
            ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ r, Wkp.iteratedGradient 1 u y‖ ^ 2) +
        (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
          ∫ x in ball x₀ r, f x ^ 2 := by
  have hρΩ : ball x₀ ρ ⊆ Omega := (ball_subset_ball hρr).trans hball
  have h := setIntegral_ball_norm_iteratedGradient_apply_sub_setAverage_sq_le hA u hball hρ hρr
    (EuclideanSpace.single k (1 : ℝ))
  -- On `B_r ⊆ Ω` the contraction `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu` is `f`, and `‖eₖ‖ = 1`.
  have hcf : ∫ x in ball x₀ r, Matrix.contraction A (Wkp.iteratedGradient 1 u x) ^ 2 =
      ∫ x in ball x₀ r, f x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball heq] with x hx
    rw [Matrix.contraction_apply, hx]
  rw [hcf, PiLp.norm_single, norm_one, one_pow, mul_one] at h
  simp only [sub_apply, setAverage_ball_iteratedGradient_apply u hρΩ]
  -- The oscillation of the column is at most that of the whole Hessian.
  refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) (pow_nonneg (div_nonneg hρ.le (hρ.trans_le hρr).le) _))) _)
  refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun x _ => ?_
  · exact (memLp_iteratedGradient_one_apply u _).integrableOn_norm_sub_sq_of_subset hball
      measure_ball_lt_top.ne _
  · exact (memLp_iteratedGradient_one u).integrableOn_norm_sub_sq_of_subset hball
      measure_ball_lt_top.ne _
  · rw [← setAverage_ball_iteratedGradient_apply u hball, ← sub_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans (by simp)) 2

/-- The core estimate, for a strong solution on all of `Ω`. -/
private theorem setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_aux
    {lam Lam : ℝ} (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hball : ball x₀ r ⊆ Omega)
    (heq : ∀ᵐ x ∂(volume.restrict Omega), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∫ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y‖ ^ 2 ≤
      (n + 1) ^ 2 *
        (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ (n + 3) *
            (∫ x in ball x₀ r,
              ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ r, Wkp.iteratedGradient 1 u y‖ ^ 2) +
          (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
            ∫ x in ball x₀ r, f x ^ 2) := by
  have hρΩ : ball x₀ ρ ⊆ Omega := (ball_subset_ball hρr).trans hball
  refine (setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_sum u hρΩ).trans ?_
  calc (n + 1) * ∑ k, ∫ x in ball x₀ ρ, ‖(Wkp.iteratedGradient 1 u x -
          ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y) (EuclideanSpace.single k 1)‖ ^ 2
      ≤ (n + 1) * ∑ _k : Fin (n + 1), (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 *
          √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ (n + 3) * (∫ x in ball x₀ r,
          ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ r, Wkp.iteratedGradient 1 u y‖ ^ 2) +
          (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
            ∫ x in ball x₀ r, f x ^ 2) := by
        gcongr with k
        exact setIntegral_ball_norm_column_sub_setAverage_sq_le_aux hA u hball heq hρ hρr k
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Mean oscillation of the Hessian for constant coefficients.** Let `A` be a constant
coefficient matrix, uniformly elliptic with constants `0 < λ ≤ Λ`, and let `u ∈ W^{2,2}(Ω)`,
`Ω ⊆ ℝ^{n+1}` open, solve `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on a ball `B_r = ball x₀ r ⊆ Ω`.
Then for `0 < ρ ≤ r` the square mean oscillation
`ψ(t) = ∫_{B_t} ‖D²u - (D²u)_{B_t}‖²` of the weak Hessian satisfies

`ψ(ρ) ≤ (n + 1)² (4 D (ρ / r)^(n + 3) ψ(r) + ((4 D + 2) / λ²) ∫_{B_r} f²)`,

with `D = 2^(3n + 13) (n + 2)² (Λ / λ)^((n + 3) / 2)`. Here `D²u` is the weak Hessian
`TauCeti.Wkp.iteratedGradient 1 u`, with the operator norm, and `∂ᵢ∂ⱼu = ⟪D²u eᵢ, eⱼ⟫`. -/
theorem setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_add_of_sum_mul_inner_eq
    {lam Lam : ℝ} (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hball : ball x₀ r ⊆ Omega)
    (heq : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∫ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y‖ ^ 2 ≤
      (n + 1) ^ 2 *
        (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ (n + 3) *
            (∫ x in ball x₀ r,
              ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ r, Wkp.iteratedGradient 1 u y‖ ^ 2) +
          (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
            ∫ x in ball x₀ r, f x ^ 2) := by
  -- Restrict `u` to `B_r`, where the equation holds almost everywhere.
  set B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hHB : Wkp.iteratedGradient 1 (Wkp.restrictL hB 2 u)
      =ᵐ[volume.restrict (ball x₀ r)] Wkp.iteratedGradient 1 u :=
    Wkp.iteratedGradient_restrictL_ae hB 1 u
  have heqB : ∀ᵐ x ∂(volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      ∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 (Wkp.restrictL hB 2 u) x
        (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x := by
    filter_upwards [heq, hHB] with x hx h
    rw [h]
    exact hx
  have key := setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_aux hA
    (Wkp.restrictL hB 2 u) (Omega := B) subset_rfl heqB hρ hρr
  have hHρ := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρr) hHB
  rwa [average_congr hHρ, integral_congr_ae (hHρ.mono fun x hx => by rw [hx]),
    average_congr hHB, integral_congr_ae (hHB.mono fun x hx => by rw [hx])] at key

/-- **Freezing the coefficients.** Let `u ∈ W^{2,2}(Ω)` solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost
everywhere on a measurable set `S ⊆ Ω`. Freezing the coefficients at a constant matrix `A` changes
the right-hand side by at most `(n + 1) ‖a - A‖ ‖D²u‖`, the norm of `a - A` being that of the
attached bilinear forms; when `a` is measurable and `‖a - A‖` is bounded on `S`, this bound and `f`
are square integrable on `S`. -/
private theorem abs_contraction_sub_le_and_memLp {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : MeasurableSet S) {K : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict S))
    (haK : ∀ x ∈ S, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hS' : S ⊆ Omega)
    (heq : ∀ᵐ x ∂(volume.restrict S), ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x) :
    (∀ᵐ x ∂(volume.restrict S),
      |Matrix.contraction A (Wkp.iteratedGradient 1 u x) - f x| ≤
        (n + 1) * ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ *
          ‖Wkp.iteratedGradient 1 u x‖) ∧
      MemLp (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ *
        ‖Wkp.iteratedGradient 1 u x‖) 2 (volume.restrict S) ∧
      MemLp f 2 (volume.restrict S) := by
  set H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ⇑(Wkp.iteratedGradient 1 u)
  set θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hH2 : MemLp H 2 (volume.restrict S) :=
    (Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure (Measure.restrict_mono hS' le_rfl)
  have hθm := aestronglyMeasurable_norm_matrixBilinearForm_sub ha A
  -- The frozen right-hand side differs from `f` by at most `(n + 1) θ ‖D²u‖`.
  have hdiff : ∀ᵐ x ∂(volume.restrict S),
      |Matrix.contraction A (H x) - f x| ≤ (n + 1) * θ x * ‖H x‖ := by
    filter_upwards [heq] with x hx
    rw [← Matrix.contraction_apply] at hx
    rw [← hx]
    exact_mod_cast
      Matrix.abs_contraction_sub_contraction_le_mul_norm_matrixBilinearForm_sub_mul_norm A (a x)
        (H x)
  -- `f` differs from the square integrable `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu` by at most `(n + 1) K ‖D²u‖`.
  have hθH : MemLp (fun x => θ x * ‖H x‖) 2 (volume.restrict S) := by
    refine hH2.of_le_mul (c := K) (hθm.mul hH2.aestronglyMeasurable.norm) ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [norm_mul, norm_norm,
      Real.norm_of_nonneg (norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A))]
    exact mul_le_mul_of_nonneg_right (haK x hx) (norm_nonneg _)
  refine ⟨hdiff, hθH, ?_⟩
  have hf₀ : MemLp (fun x => Matrix.contraction A (H x)) 2 (volume.restrict S) :=
    (Matrix.contraction A).comp_memLp' hH2
  have hm : AEStronglyMeasurable f (volume.restrict S) := by
    have hc : Continuous (Function.uncurry fun (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =>
          Matrix.contraction M T) := by
      simp only [Function.uncurry_def, Matrix.contraction_apply]
      fun_prop
    refine (hc.comp_aestronglyMeasurable₂ ha hH2.aestronglyMeasurable).congr ?_
    filter_upwards [heq] with x hx
    rw [Matrix.contraction_apply, hx]
  have hsub : MemLp (fun x => Matrix.contraction A (H x) - f x) 2
      (volume.restrict S) := by
    refine hθH.of_le_mul (c := n + 1) (hf₀.aestronglyMeasurable.sub hm) ?_
    filter_upwards [hdiff] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A)) (norm_nonneg (H x)))]
    linarith
  exact (hf₀.sub hsub).ae_eq (ae_of_all _ fun x => by simp)

/-- **The frozen right-hand side.** Let `u ∈ W^{2,2}(Ω)` solve
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on a measurable set `S ⊆ Ω`, with `a` measurable on `S` and
`θ = ‖a - A‖` bounded there for a constant matrix `A`. Then the frozen right-hand side
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu` satisfies `∫_S (∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu)² ≤ 2 (∫_S f² + (n + 1)² ∫_S θ² ‖D²u‖²)`. -/
theorem setIntegral_contraction_sq_le {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : MeasurableSet S) {K : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict S))
    (haK : ∀ x ∈ S, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hS' : S ⊆ Omega)
    (heq : ∀ᵐ x ∂(volume.restrict S), ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x) :
    ∫ x in S, Matrix.contraction A (Wkp.iteratedGradient 1 u x) ^ 2 ≤
      2 * ((∫ x in S, f x ^ 2) + (n + 1) ^ 2 *
        ∫ x in S, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
          ‖Wkp.iteratedGradient 1 u x‖ ^ 2) := by
  obtain ⟨hdiff, hθH, hf⟩ := abs_contraction_sub_le_and_memLp hS ha haK u hS' heq
  set H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ⇑(Wkp.iteratedGradient 1 u)
  set θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hH2 : MemLp H 2 (volume.restrict S) :=
    (Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure (Measure.restrict_mono hS' le_rfl)
  have hf₀ : MemLp (fun x => Matrix.contraction A (H x)) 2 (volume.restrict S) :=
    (Matrix.contraction A).comp_memLp' hH2
  have hf2 := hf.integrable_sq
  have hθH2 : Integrable (fun x => θ x ^ 2 * ‖H x‖ ^ 2) (volume.restrict S) :=
    hθH.integrable_sq.congr (ae_of_all _ fun x => mul_pow (θ x) ‖H x‖ 2)
  calc ∫ x in S, Matrix.contraction A (H x) ^ 2
      ≤ ∫ x in S, 2 * (f x ^ 2 + (n + 1) ^ 2 * (θ x ^ 2 * ‖H x‖ ^ 2)) := by
        refine integral_mono_ae hf₀.integrable_sq
          ((hf2.add (hθH2.const_mul _)).const_mul 2) ?_
        filter_upwards [hdiff] with x hx
        have h1 : |Matrix.contraction A (H x)| ≤ |f x| + (n + 1) * θ x * ‖H x‖ := by
          have := abs_sub_abs_le_abs_sub (Matrix.contraction A (H x)) (f x)
          linarith
        have h0 : 0 ≤ (n + 1) * θ x * ‖H x‖ := (abs_nonneg _).trans hx
        nlinarith [abs_nonneg (f x), sq_abs (Matrix.contraction A (H x)), sq_abs (f x),
          sq_nonneg (|f x| - (n + 1) * θ x * ‖H x‖), abs_nonneg (Matrix.contraction A (H x))]
    _ = _ := by
        rw [integral_const_mul, integral_add hf2 (hθH2.const_mul _), integral_const_mul]

/-- **Mean oscillation of the Hessian for variable coefficients.** Let `u ∈ W^{2,2}(Ω)`,
`Ω ⊆ ℝ^{n+1}` open, solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on a ball `B_r = ball x₀ r ⊆ Ω`,
let `A` be a constant matrix, uniformly elliptic with constants `0 < λ ≤ Λ`, and suppose that `a`
is measurable on `B_r` and that the deviation `θ(x) = ‖a(x) - A‖`, in the operator norm of the
attached bilinear forms, is bounded there. Then for `0 < ρ ≤ r` the square mean oscillation
`ψ(t) = ∫_{B_t} ‖D²u - (D²u)_{B_t}‖²` of the weak Hessian satisfies

`ψ(ρ) ≤ (n + 1)² (4 D (ρ / r)^(n + 3) ψ(r)`
`  + (2 (4 D + 2) / λ²) (∫_{B_r} f² + (n + 1)² ∫_{B_r} θ² ‖D²u‖²))`,

with `D = 2^(3n + 13) (n + 2)² (Λ / λ)^((n + 3) / 2)`. Neither continuity nor symmetry of `a` is
assumed. -/
theorem
    setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le
    {lam Lam K : ℝ} (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ r)))
    (haK : ∀ x ∈ ball x₀ r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hball : ball x₀ r ⊆ Omega)
    (heq : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∫ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y‖ ^ 2 ≤
      (n + 1) ^ 2 *
        (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ (n + 3) *
            (∫ x in ball x₀ r,
              ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ r, Wkp.iteratedGradient 1 u y‖ ^ 2) +
          2 * (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
            ((∫ x in ball x₀ r, f x ^ 2) + (n + 1) ^ 2 *
              ∫ x in ball x₀ r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
                ‖Wkp.iteratedGradient 1 u x‖ ^ 2)) := by
  -- Freeze the coefficients at `A`: `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f + ∑ᵢⱼ (A - a)ᵢⱼ ∂ᵢ∂ⱼu`, and apply the
  -- constant-coefficient estimate with the frozen right-hand side.
  refine (setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_add_of_sum_mul_inner_eq
    hA u (f := fun x => Matrix.contraction A (Wkp.iteratedGradient 1 u x)) hball
    (ae_of_all _ fun x => (Matrix.contraction_apply A _).symm) hρ hρr).trans ?_
  gcongr ?_ * (?_ + ?_)
  · exact le_rfl
  calc _ ≤ (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
          (2 * ((∫ x in ball x₀ r, f x ^ 2) + (n + 1) ^ 2 *
            ∫ x in ball x₀ r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
              ‖Wkp.iteratedGradient 1 u x‖ ^ 2)) := by
        gcongr
        exact setIntegral_contraction_sq_le measurableSet_ball ha haK u hball heq
    _ = _ := by ring

/-- **Mean oscillation of the Hessian for variable coefficients, averaged form.** Let
`u ∈ W^{2,2}(Ω)`, `Ω ⊆ ℝ^{n+1}` open, solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on a ball
`B_r = ball x₀ r ⊆ Ω`, and let `A` be a constant matrix, uniformly elliptic with constants
`0 < λ ≤ Λ`. Suppose that `a` is measurable on `B_r` with `θ(x) = ‖a(x) - A‖ ≤ K` there, in the
operator norm of the attached bilinear forms, and that `D²u ∈ L^{2q}(B_r)` for a pair of Hölder
conjugate exponents `q, q'`. Then for `0 < ρ ≤ r`

`⨍_{B_ρ} ‖D²u - (D²u)_{B_ρ}‖² ≤ (n + 1)² (4 D (ρ / r)² ⨍_{B_r} ‖D²u - (D²u)_{B_r}‖²`
`  + (2 (4 D + 2) / λ²) (r / ρ)^(n + 1) (⨍_{B_r} f² + (n + 1)² E))`

with `E = (K^(2q' - 1) ⨍_{B_r} θ)^(1/q') (⨍_{B_r} ‖D²u‖^(2q))^(1/q)` and
`D = 2^(3n + 13) (n + 2)² (Λ / λ)^((n + 3) / 2)`. Every average is invariant under dilations, and
the coefficients enter only through the mean deviation `⨍_{B_r} θ`. -/
theorem setAverage_ball_norm_iteratedGradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le
    {lam Lam K : ℝ} (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ r)))
    (haK : ∀ x ∈ ball x₀ r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hball : ball x₀ r ⊆ Omega)
    (heq : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x)
    {q q' : ℝ} (hq : q.HolderConjugate q')
    (hHq : MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (ENNReal.ofReal (2 * q)) (volume.restrict (ball x₀ r)))
    (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ⨍ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y‖ ^ 2 ≤
      (n + 1) ^ 2 *
        (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ 2 *
            (⨍ x in ball x₀ r,
              ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ r, Wkp.iteratedGradient 1 u y‖ ^ 2) +
          2 * (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
            (r / ρ) ^ (n + 1) *
            ((⨍ x in ball x₀ r, f x ^ 2) + (n + 1) ^ 2 *
              ((K ^ (2 * q' - 1) *
                  ⨍ x in ball x₀ r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) ^ q'⁻¹ *
                (⨍ x in ball x₀ r, ‖Wkp.iteratedGradient 1 u x‖ ^ (2 * q)) ^ q⁻¹))) := by
  have hr : 0 < r := hρ.trans_le hρr
  set θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hθm : AEStronglyMeasurable θ (volume.restrict (ball x₀ r)) :=
    aestronglyMeasurable_norm_matrixBilinearForm_sub ha A
  have hθ : ∀ᵐ x ∂volume.restrict (ball x₀ r), 0 ≤ θ x ∧ θ x ≤ K :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx =>
      ⟨norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A), haK x hx⟩
  have key :=
    setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le
      hA ha haK u hball heq hρ hρr
  -- Pass to averages, using `|B_ρ| = (ρ / r)^(n + 1) |B_r|` and Hölder's inequality with
  -- exponents `q'` and `q` for the coefficient term `∫ θ² ‖D²u‖²`.
  have hV : 0 < volume.real (ball x₀ r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have hVρ : volume.real (ball x₀ ρ) = (ρ / r) ^ (n + 1) * volume.real (ball x₀ r) := by
    simp only [Measure.addHaar_real_ball_of_pos _ _ hρ, Measure.addHaar_real_ball_of_pos _ _ hr,
      finrank_euclideanSpace_fin, div_pow]
    field_simp
  refine (setAverage_le_of_setIntegral_le_add_sq_mul_norm_sq
    (C₁ := (n + 1) ^ 2 * (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3))))
    (C₂ := (n + 1) ^ 2 *
      (2 * (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2))
    (M := (n + 1) ^ 2) (G := fun x => f x ^ 2) hV (div_pos hρ hr) hVρ
    (by have := hA.pos; positivity) (by positivity) hq hθm hθ hHq
    (key.trans_eq (by ring))).trans_eq ?_
  rw [inv_div]
  ring

end PDE

end TauCeti
