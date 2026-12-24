/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Energy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.ODE.Gronwall.Forcing
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.Instances.Matrix.MulVec

/-!
# Weighted energies of linear symmetric hyperbolic systems

Multiplying every coefficient of a linear system `S` by a scalar weight `φ(t, x)` gives the system
`S.weight φ`, whose differential expression is `φ` times that of `S`. Its energy matrix is
`φ K + ∂ₜφ A⁰ + Σⱼ ∂ⱼφ Aʲ`, where `K = S.energyMatrix`. So the energy identity for `S.weight φ` is
an identity for the *weighted energy* `E(t) = ∫ φ⟪A⁰u, u⟫ dx` of `S`, with the *flux term*
`∂ₜφ⟪A⁰u, u⟫ + Σⱼ ∂ⱼφ⟪Aʲu, u⟫`.

When `φ` is supported in a fixed compact set of space, the solution `u` needs neither compact
support nor integrability: `u` may be multiplied by a cutoff equal to `1` near that compact set
without changing the weighted energy or the weighted equation.

* `LinearSystem.weight`, `LinearSystem.apply_weight`, `LinearSystem.energyMatrix_weight`: the
  weighted system, its differential expression and its energy matrix;
* `LinearSystem.IsClassicalSolution.hasDerivAt_integral_weight_mul_dotProduct_A0`: on `(0, T)`,
  `E' = ∫ (∂ₜφ⟪A⁰u, u⟫ + Σⱼ ∂ⱼφ⟪Aʲu, u⟫ + φ (⟪K u, u⟫ + 2⟪u, F⟫)) dx`;
* `LinearSystem.IsClassicalSolution.integral_weight_mul_dotProduct_A0_le`: if `φ ≥ 0`, the flux
  term is nonpositive, `⟪A⁰ξ, ξ⟫ ≥ λ|ξ|²`, and `⟪K ξ, ξ⟫ ≤ κ|ξ|²` where `φ ≠ 0`, then
  `E(t) ≤ e^{(κ+1)t/λ} (E(0) + ∫₀ᵗ ∫ φ|F|² dx ds)`.

The weight `coneWeight` of a propagation cone has a nonpositive flux term, which gives finite
propagation speed in `TauCeti.Analysis.PDE.SymmetricHyperbolic.FinitePropagation`.

## References

* F. John, *Partial Differential Equations* (1982), Ch. 5, §3(a), for the energy identity.
* P. D. Lax, *Hyperbolic Partial Differential Equations* (2006), Theorem 4.5, p. 43, for the energy
  method on lens-shaped domains.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped Topology

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ}

/-! ### The weighted system -/

/-- The linear system with every coefficient of `S` multiplied by the scalar weight `φ`. -/
noncomputable def LinearSystem.weight (S : LinearSystem n N)
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : LinearSystem n N where
  A0 t x := φ t x • S.A0 t x
  A j t x := φ t x • S.A j t x
  B t x := φ t x • S.B t x

section Weight

variable (S : LinearSystem n N) (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
  (x : EuclideanSpace ℝ (Fin n))

/-- The time coefficient of the weighted system. -/
@[simp] theorem LinearSystem.weight_A0 : (S.weight φ).A0 t x = φ t x • S.A0 t x := by
  rw [weight]

/-- The spatial coefficients of the weighted system. -/
@[simp] theorem LinearSystem.weight_A (j : Fin n) :
    (S.weight φ).A j t x = φ t x • S.A j t x := by
  rw [weight]

/-- The zeroth-order coefficient of the weighted system. -/
@[simp] theorem LinearSystem.weight_B : (S.weight φ).B t x = φ t x • S.B t x := by
  rw [weight]

/-- The differential expression of the weighted system is the weight times that of the system. -/
@[simp] theorem LinearSystem.apply_weight (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) :
    (S.weight φ).apply u t x = φ t x • S.apply u t x := by
  simp only [apply_def, weight_A0, weight_A, weight_B, smul_mulVec, smul_add, Finset.smul_sum]

variable {S φ t x}

/-- **The energy matrix of the weighted system**, `φ K + ∂ₜφ A⁰ + Σⱼ ∂ⱼφ Aʲ` with
`K = S.energyMatrix`. -/
theorem LinearSystem.energyMatrix_weight (hφt : DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hφx : DifferentiableAt ℝ (φ t) x)
    (hA0 : ∀ a b, DifferentiableAt ℝ (fun s ↦ S.A0 s x a b) t)
    (hA : ∀ j a b, DifferentiableAt ℝ (fun y ↦ S.A j t y a b) x) :
    (S.weight φ).energyMatrix t x = φ t x • S.energyMatrix t x +
      (deriv (fun s ↦ φ s x) t • S.A0 t x +
        ∑ j, fderiv ℝ (φ t) x (EuclideanSpace.single j 1) • S.A j t x) := by
  ext a b
  have hj (j : Fin n) : fderiv ℝ (fun y ↦ φ t y * S.A j t y a b) x (EuclideanSpace.single j 1) =
      φ t x * fderiv ℝ (fun y ↦ S.A j t y a b) x (EuclideanSpace.single j 1) +
        fderiv ℝ (φ t) x (EuclideanSpace.single j 1) * S.A j t x a b := by
    rw [fderiv_fun_mul hφx (hA j a b)]
    simp [mul_comm]
  simp only [energyMatrix_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, transpose_apply, matDt_apply, matDx_apply, weight_A0, weight_A, weight_B,
    smul_eq_mul, deriv_fun_mul hφt (hA0 a b), hj, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A classical solution of a system solves the weighted system with the weighted source. -/
theorem LinearSystem.IsClassicalSolution.weight
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)} {T : ℝ} (hu : S.IsClassicalSolution F T u)
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    (S.weight φ).IsClassicalSolution (fun t x ↦ φ t x • F t x) T u :=
  ((S.weight φ).isClassicalSolution_iff _ _ _).2 ⟨hu.contDiffOn, fun _ ht x ↦ by
    rw [apply_weight, hu.apply_eq ht x]⟩

end Weight

/-! ### The weighted energy -/

section WeightedEnergy

variable {S : LinearSystem n N} {F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)}
  {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {K : Set (EuclideanSpace ℝ (Fin n))} {T t : ℝ}

/-- A cutoff `χ` in space that equals `1` near every point where `φ ≠ 0` does not affect the
weighted equation: `χ u` solves the weighted system with the same weighted source as `u`. -/
private theorem isClassicalSolution_weight_cutoff (hu : S.IsClassicalSolution F T u)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (h1 : ∀ t ∈ Ioo 0 T, ∀ x, φ t x ≠ 0 → χ =ᶠ[𝓝 x] 1) :
    (S.weight φ).IsClassicalSolution (fun t x ↦ φ t x • F t x) T fun t x ↦ χ x • u t x := by
  refine ((S.weight φ).isClassicalSolution_iff _ _ _).2
    ⟨(hχ.comp contDiff_snd).contDiffOn.smul hu.contDiffOn, fun t ht x ↦ ?_⟩
  rw [LinearSystem.apply_weight]
  by_cases h : φ t x = 0
  · simp [h]
  have hx := h1 t ht x h
  have htime : (fun s ↦ χ x • u s x) = fun s ↦ u s x := by simp [hx.eq_of_nhds]
  have hspace : (fun y ↦ χ y • u t y) =ᶠ[𝓝 x] u t := by
    filter_upwards [hx] with y hy
    simp [hy]
  rw [← hu.apply_eq ht x, LinearSystem.apply_def, LinearSystem.apply_def, htime,
    hspace.fderiv_eq, hspace.eq_of_nhds]

/-- The weighted energy `t ↦ ∫ φ⟪A⁰u, u⟫(t)` is continuous on `[0, T]` when `u` is continuous on
the closed slab `[0, T] × ℝⁿ`, `φ` and `A⁰` are jointly continuous, and `φ` vanishes outside a
fixed compact set of space at every time of `[0, T]`. -/
theorem LinearSystem.continuousOn_integral_weight_mul_dotProduct_A0 (S : LinearSystem n N)
    (hu : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (hA0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A0 p.1 p.2)
    (hφ : Continuous (uncurry φ)) (hK : IsCompact K) (hφK : ∀ t ∈ Icc 0 T, ∀ x ∉ K, φ t x = 0) :
    ContinuousOn (fun t ↦ ∫ x, φ t x * (u t x ⬝ᵥ (S.A0 t x *ᵥ u t x))) (Icc 0 T) := by
  refine continuousOn_integral_of_compact_support hK (hφ.continuousOn.mul
    (hu.dotProduct (hA0.continuousOn.matrix_mulVec hu))) fun t x ht hx ↦ ?_
  simp [hφK t ht x hx]

/-- A `C¹` scalar times a `C¹` matrix field is `C¹`, in the entrywise form used for
coefficients. -/
private theorem contDiff_smul_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {M : E → Matrix (Fin N) (Fin N) ℝ} (hf : ContDiff ℝ 1 f)
    (hM : ContDiff ℝ 1 fun y ↦ of.symm (M y)) : ContDiff ℝ 1 fun y ↦ of.symm (f y • M y) := by
  convert hf.smul hM using 1
  ext y a b
  simp

/-- **Derivative of the weighted energy.** Let `u` be a classical solution on `[0, T]` with source
`F`, let `A⁰` and the weight `φ` be jointly `C¹`, and let `φ` vanish outside a fixed compact set of
space at every time of `[0, T]`. Then `E(s) = ∫ φ⟪A⁰u, u⟫(s)` has derivative
`∫ (∂ₜφ⟪A⁰u, u⟫ + Σⱼ ∂ⱼφ⟪Aʲu, u⟫ + φ (⟪K u, u⟫ + 2⟪u, F⟫))` at every `t ∈ (0, T)` where `A⁰` and
the `Aʲ` are symmetric and the `Aʲ` are `C¹` in space, `K` being `S.energyMatrix`. Nothing is
assumed about the size or the support of `u`. -/
theorem LinearSystem.IsClassicalSolution.hasDerivAt_integral_weight_mul_dotProduct_A0
    (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun y ↦ of.symm (S.A j t y))
    (hS0 : ∀ x, (S.A0 t x).IsSymm) (hS : ∀ j x, (S.A j t x).IsSymm)
    (hφ : ContDiff ℝ 1 (uncurry φ)) (hK : IsCompact K)
    (hφK : ∀ s ∈ Icc 0 T, ∀ x ∉ K, φ s x = 0) :
    HasDerivAt (fun s ↦ ∫ x, φ s x * (u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)))
      (∫ x, (deriv (fun s ↦ φ s x) t * (u t x ⬝ᵥ (S.A0 t x *ᵥ u t x)) +
          ∑ j, fderiv ℝ (φ t) x (EuclideanSpace.single j 1) * (u t x ⬝ᵥ (S.A j t x *ᵥ u t x)) +
        φ t x * (u t x ⬝ᵥ (S.energyMatrix t x *ᵥ u t x) + 2 * (u t x ⬝ᵥ F t x)))) t := by
  -- Replace `u` by `χ u`, with `χ` a cutoff equal to `1` near `K`.
  obtain ⟨R, hR0, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχ1 (x) (hx : x ∈ K) : χ =ᶠ[𝓝 x] 1 := χ.eventuallyEq_one_of_mem_ball <|
    Metric.closedBall_subset_ball (lt_add_one R) (hKR hx)
  have hφχ (s) (hs : s ∈ Icc 0 T) (x) (h : φ s x ≠ 0) : χ x = 1 :=
    (hχ1 x (by_contra fun hx ↦ h (hφK s hs x hx))).eq_of_nhds
  have hφt : ContDiff ℝ 1 (φ t) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have h := (isClassicalSolution_weight_cutoff hu χ.contDiff fun s hs x hx ↦
      hχ1 x (by_contra fun hxK ↦ hx (hφK s (Ioo_subset_Icc_self hs) x hxK))
    ).hasDerivAt_integral_dotProduct_A0 (R := R + 2) ht
    (contDiff_smul_matrix hφ hA0) (fun j ↦ contDiff_smul_matrix hφt (hA j))
    (fun x ↦ by simpa only [LinearSystem.weight_A0] using (hS0 x).smul _)
    (fun j x ↦ by simpa only [LinearSystem.weight_A] using (hS j x).smul _)
    (fun s _ x hx ↦ by rw [χ.zero_of_le_dist (by simpa using hx.le), zero_smul])
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (integral_congr_ae (.of_forall fun x ↦ ?_))
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases h0 : φ s x = 0
    · simp [h0]
    · simp [hφχ s (Ioo_subset_Icc_self hs) x h0, smul_mulVec]
  · have ht' := Ioo_subset_Icc_self ht
    have hφs : DifferentiableAt ℝ (fun s ↦ φ s x) t :=
      (hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t
    simp only [LinearSystem.energyMatrix_weight hφs (hφt.differentiable one_ne_zero x)
      (differentiableAt_entry_fst (hA0.differentiable one_ne_zero (t, x)))
      fun j a b ↦ differentiableAt_pi.1
        (differentiableAt_pi.1 ((hA j).differentiable one_ne_zero x) a) b]
    by_cases hx : x ∈ K
    · simp only [(hχ1 x hx).eq_of_nhds, Pi.one_apply, one_smul, add_mulVec, smul_mulVec,
        sum_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      ring
    · -- Outside `K` the weight vanishes near `(t, x)`, together with its derivatives.
      have hφt0 : (fun s ↦ φ s x) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hφK s (Ioo_subset_Icc_self hs) x hx
      have hφx0 : φ t =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact hφK t ht' y hy
      simp [hφt0.deriv_eq, hφx0.fderiv_eq, hφK t ht' x hx]

/-- The pointwise estimate of the weighted energy inequality: `2⟪v, f⟫ ≤ |v|² + |f|²`, and
`(κ + 1)|v|² ≤ (κ + 1)/λ ⟪A⁰v, v⟫`. -/
private theorem dotProduct_mulVec_add_two_mul_le {A₀ M : Matrix (Fin N) (Fin N) ℝ} {lam κ : ℝ}
    (hlam : 0 < lam) (hκ0 : -1 ≤ κ) {v : Fin N → ℝ} (hA₀ : lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A₀ *ᵥ v))
    (hM : v ⬝ᵥ (M *ᵥ v) ≤ κ * (v ⬝ᵥ v)) (f : Fin N → ℝ) :
    v ⬝ᵥ (M *ᵥ v) + 2 * (v ⬝ᵥ f) ≤ (κ + 1) / lam * (v ⬝ᵥ (A₀ *ᵥ v)) + f ⬝ᵥ f := by
  have h := dotProduct_star_self_nonneg (v - f)
  simp only [star_trivial, sub_dotProduct, dotProduct_sub, dotProduct_comm f v] at h
  have h' : (κ + 1) * (v ⬝ᵥ v) ≤ (κ + 1) / lam * (v ⬝ᵥ (A₀ *ᵥ v)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam, mul_assoc, mul_comm _ lam]
    exact mul_le_mul_of_nonneg_left hA₀ (by linarith)
  linarith

/-- For a classical solution with source `F`, the function `s ↦ ∫ φ|F|²(s)` is integrable on
`[0, T]` and its integrand is integrable at every time of `(0, T)`, although `F` is only known to
be the value of a differential expression on the open slab. -/
private theorem integrable_weight_mul_source (hu : S.IsClassicalSolution F T u)
    (hA0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A0 p.1 p.2)
    (hA : ∀ j, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.A j p.1 p.2)
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
    (hφ : Continuous (uncurry φ)) (hK : IsCompact K)
    (hφK : ∀ s ∈ Icc 0 T, ∀ x ∉ K, φ s x = 0) :
    IntegrableOn (fun s ↦ ∫ x, φ s x * (F s x ⬝ᵥ F s x)) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T, Integrable fun x ↦ φ s x * (F s x ⬝ᵥ F s x) := by
  -- On the open slab `F` agrees with a function `G` continuous on the closed slab.
  obtain ⟨G, hG, hGF⟩ := hu.exists_continuousOn_eq_source hA0 hA hB
  have hGG : ContinuousOn (uncurry fun s x ↦ φ s x * (G s x ⬝ᵥ G s x)) (Icc 0 T ×ˢ univ) :=
    hφ.continuousOn.mul (hG.dotProduct hG)
  have hGK (s) (hs : s ∈ Icc 0 T) (x) (hx : x ∉ K) : φ s x * (G s x ⬝ᵥ G s x) = 0 := by
    simp [hφK s hs x hx]
  have hcont : ContinuousOn (fun s ↦ ∫ x, φ s x * (G s x ⬝ᵥ G s x)) (Icc 0 T) :=
    continuousOn_integral_of_compact_support hK hGG fun s x hs hx ↦ hGK s hs x hx
  refine ⟨(integrableOn_Icc_iff_integrableOn_Ioo eNorm_ne_top eNorm_ne_top).2 ?_, fun s hs ↦ ?_⟩
  · refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun s hs ↦ ?_)
      measurableSet_Ioo
    simp only [hGF s hs]
  · have hs' := Ioo_subset_Icc_self hs
    have hGs : Continuous fun x ↦ φ s x * (G s x ⬝ᵥ G s x) :=
      hGG.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hs', mem_univ x⟩
    simpa only [hGF s hs] using
      hGs.integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hGK s hs'))

/-- **The weighted energy inequality.** Let `S` be symmetric hyperbolic with constant `λ`, with
`A⁰` and `Aʲ` of class `C¹` and `B` continuous, and let `φ ≥ 0` be a `C¹` weight vanishing outside a
fixed compact set of space at every time of `[0, T]`, whose flux term
`∂ₜφ⟪A⁰ξ, ξ⟫ + Σⱼ ∂ⱼφ⟪Aʲξ, ξ⟫` is nonpositive. If `κ ≥ -1` and `⟪K ξ, ξ⟫ ≤ κ|ξ|²` wherever `φ ≠ 0`,
`K` being `S.energyMatrix`, then the weighted energy `E(t) = ∫ φ⟪A⁰u, u⟫(t)` of a classical solution
`u` on `[0, T]` satisfies, for `t ∈ [0, T]`,
`E(t) ≤ e^{(κ+1)t/λ} (E(0) + ∫₀ᵗ ∫ φ|F|² dx ds)`. -/
theorem LinearSystem.IsClassicalSolution.integral_weight_mul_dotProduct_A0_le {lam κ : ℝ}
    (hu : S.IsClassicalSolution F T u) (hS : S.IsSymmetricHyperbolic lam)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
    (hφ : ContDiff ℝ 1 (uncurry φ)) (hφ0 : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ φ s x) (hK : IsCompact K)
    (hφK : ∀ s ∈ Icc 0 T, ∀ x ∉ K, φ s x = 0)
    (hflux : ∀ s ∈ Ioo 0 T, ∀ x, ∀ ξ : Fin N → ℝ,
      deriv (fun r ↦ φ r x) s * (ξ ⬝ᵥ (S.A0 s x *ᵥ ξ)) +
        ∑ j, fderiv ℝ (φ s) x (EuclideanSpace.single j 1) * (ξ ⬝ᵥ (S.A j s x *ᵥ ξ)) ≤ 0)
    (hκ0 : -1 ≤ κ)
    (hκ : ∀ s ∈ Ioo 0 T, ∀ x, φ s x ≠ 0 → ∀ ξ : Fin N → ℝ,
      ξ ⬝ᵥ (S.energyMatrix s x *ᵥ ξ) ≤ κ * (ξ ⬝ᵥ ξ))
    (ht : t ∈ Icc 0 T) :
    ∫ x, φ t x * (u t x ⬝ᵥ (S.A0 t x *ᵥ u t x)) ≤ Real.exp ((κ + 1) / lam * t) *
      ((∫ x, φ 0 x * (u 0 x ⬝ᵥ (S.A0 0 x *ᵥ u 0 x))) +
        ∫ s in 0..t, ∫ x, φ s x * (F s x ⬝ᵥ F s x)) := by
  obtain ⟨hlam, hco⟩ := (S.isSymmetricHyperbolic_iff lam).1 hS
  have hIoo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hK1 : 0 ≤ (κ + 1) / lam := div_nonneg (by linarith) hlam.le
  have hF0 (s x) : 0 ≤ F s x ⬝ᵥ F s x := by simpa using dotProduct_star_self_nonneg (F s x)
  obtain ⟨hδ, hintF⟩ := integrable_weight_mul_source hu hA0.continuous
    (fun j ↦ (hA j).continuous) hB hφ.continuous hK hφK
  have h := le_exp_mul_add_integral_of_hasDerivWithinAt_le_of_nonneg ht.1
    ((S.continuousOn_integral_weight_mul_dotProduct_A0 hu.contDiffOn.continuousOn hA0.continuous
      hφ.continuous hK hφK).mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hu.hasDerivAt_integral_weight_mul_dotProduct_A0 (hIoo hs) hA0
      (fun j ↦ (hA j).comp (contDiff_const.prodMk contDiff_id)) (fun x ↦ (hco s x).1)
      (fun j x ↦ (hco s x).2.1 j) hφ hK hφK).hasDerivWithinAt)
    (hδ.mono_set (Icc_subset_Icc_right ht.2)) hK1
    (fun s hs ↦ integral_nonneg fun x ↦
      mul_nonneg (hφ0 s (Ioo_subset_Icc_self (hIoo hs)) x) (hF0 s x)) fun s hs ↦ ?_
  · simpa only [sub_zero] using h
  have hs' := hIoo hs
  have hs'' := Ioo_subset_Icc_self hs'
  have hus := (hu.contDiff_space hs').continuous
  have hint0 : Integrable fun x ↦ φ s x * (u s x ⬝ᵥ (S.A0 s x *ᵥ u s x)) :=
    ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).mul (hus.dotProduct
      ((hA0.continuous.comp (continuous_const.prodMk continuous_id)).matrix_mulVec hus))
      ).integrable_of_hasCompactSupport (.intro hK fun x hx ↦ by simp [hφK s hs'' x hx])
  rw [← integral_const_mul, ← integral_add (hint0.const_mul _) (hintF s hs')]
  -- Compare the integrands; that of the derivative need not be known to be integrable.
  have hle (x : EuclideanSpace ℝ (Fin n)) :
      φ s x * (u s x ⬝ᵥ (S.energyMatrix s x *ᵥ u s x) + 2 * (u s x ⬝ᵥ F s x)) ≤
        (κ + 1) / lam * (φ s x * (u s x ⬝ᵥ (S.A0 s x *ᵥ u s x))) + φ s x * (F s x ⬝ᵥ F s x) := by
    by_cases h0 : φ s x = 0
    · simp [h0]
    · exact (mul_le_mul_of_nonneg_left (dotProduct_mulVec_add_two_mul_le hlam hκ0
        ((hco s x).2.2 _) (hκ s hs' x h0 _) _) (hφ0 s hs'' x)).trans_eq (by ring)
  exact MeasureTheory.integral_mono_of_integral_nonneg
    (.of_forall fun x ↦ (add_le_add (hflux s hs' x (u s x)) (hle x)).trans_eq (zero_add _))
    ((hint0.const_mul _).add (hintF s hs')) (integral_nonneg fun x ↦ add_nonneg
      (mul_nonneg hK1 (mul_nonneg (hφ0 s hs'' x) (hS.dotProduct_A0_nonneg s x _)))
      (mul_nonneg (hφ0 s hs'' x) (hF0 s x)))

end WeightedEnergy

end TauCeti.SymmetricHyperbolic
