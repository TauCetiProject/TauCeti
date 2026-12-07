/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Manifold
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection

/-!
# Taubes's `L²` bound on `∂bar_a α` for solutions of the large-parameter equations

On a closed symplectic four-manifold Taubes writes a solution of the Seiberg–Witten equations
perturbed by `r ω` through its normalized spinor `χ = α u₀ + β`, with `u₀` the canonical unit
spinor and `β` orthogonal to the complex line `ℂ u₀`. Among his coarse estimates is the bound

`‖∂bar_a α‖₂ ≤ C r^(-1/2) (‖∇_a α‖₂ + 1)`

on the complex-antilinear part of the covariant derivative of `α`, with `C` independent of `r` and
of the solution: the `L²` norm of `∂bar_a α` is smaller by `r^(-1/2)` than that of `∇_a α`. This
file derives it for the solutions of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds`, from two results.

* **The projected Dirac equation.** Let `∇'` be the connection adapted to the unit section `u₀`
  (`CovariantDerivative.unitSectionConnection`) of a reference connection `∇₀`, and suppose the
  twisted connection `∇ + b' ⊗ J` of the solution is `∇' + b ⊗ J` for a real one-form `b`. Write
  `P χ = f u₀ + g J u₀`, `α = f + i g`. If `D_{A₀} u₀ = 0`, the Dirac equation bounds the
  complex-antilinear part `D` of `dα + i b α` pointwise by the Hilbert–Schmidt norm of the
  covariant derivative of `β = χ - P χ`, `|D|² ≤ ⟪∇''β, ∇''β⟫`
  (`TauCeti.SeibergWitten.norm_sq_le_innerCovariantDerivative_of_diracOperator_add_eq_zero`).
  At a point where the Kähler form is closed, `D_{A₀} u₀ = 0` holds by Taubes's identity
  (`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`).
* **The `L²` bound on `β`.** Integrating the projected Weitzenböck inequality for `β` gives
  `∫ |∇''β|² + (r / 16) ∫ |β|² ≤ (8 C² / r) (∫ |∇''φ|² + ∫ |φ|²)` for `φ = P χ`
  (`TauCeti.SeibergWitten.`
  `integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`).

Together, for `0 < r` and `8 C ≤ r`,

`∫ |D|² + (r / 16) ∫ |β|² ≤ (8 C² / r) (∫ |∇''φ|² + ∫ |φ|²)`

(`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`),
and, since `|φ|² ≤ |χ|² ≤ 1 + (C² + 8 C) / r ≤ 2` once `C² + 8 C ≤ r`,

`‖D‖₂ ≤ (2 √2 C / √r) (‖∇''φ‖₂ + √(2 Vol M))`

(`TauCeti.SeibergWitten.sqrt_integral_norm_sq_le_of_unitSectionConnection`). Here `‖∇''φ‖₂` is
the `L²` norm of the Hilbert–Schmidt norm of the covariant derivative of `φ = α u₀`, which is
`∇''φ = (dα + i b α) u₀ + α ∇' u₀`, a complex number `z` acting by `Re z + Im z J`. When `J` is an
isometry and `|∇' u₀|` is bounded, as on a closed manifold, `‖∇''φ‖₂` is at most
`‖dα + i b α‖₂` plus a constant times `‖φ‖₂ ≤ √(2 Vol M)`, and the bound is Taubes's estimate.

As in `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds`, the frames, the
projection `P`, the canonical spinor `u₀` and the reference connections are inputs: on a
symplectic four-manifold they come from the canonical `Spinᶜ` structure and the symplectic form,
whose global construction is not part of this file.

## Main results

* `TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`:
  `∫ |∂bar_b α|² + (r / 16) ∫ |β|² ≤ (8 C² / r) (∫ |∇''φ|² + ∫ |φ|²)`.
* `TauCeti.SeibergWitten.sqrt_integral_norm_sq_le_of_unitSectionConnection`:
  `‖∂bar_b α‖₂ ≤ (2 √2 C / √r) (‖∇''φ‖₂ + √(2 Vol M))`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2 (Proposition 2.4 and its proof).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V]
  [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceDBarBound :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hcov : cov.IsMetricCompatible) (θ : SmoothForm I M ℝ 1)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  (hJp : ∀ x, cov.hom cov J x = 0)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiff (T% (fun y ↦ c y (v y) (s y))))
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → ∀ x w, cov (fun y ↦ c y (v y) (s y)) x w =
      c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
  (τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : Π x : M, V x ≃ₗᵢ[ℝ] W)
  (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s) {G : M → ⋀[ℝ]^2 U}
  (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
  {χ₀ : M → positiveHalfSpinors o ρ} (hχ₀ : ∀ x, κ x (σ x) = χ₀ x) {r : ℝ}
  {Ω η : M → ⋀[ℝ]^2 U}
  (hF : ∀ x, G x + o.hodgeStar hkl (G x) =
    r • (quadraticTwoForm o ρ hkl (χ₀ x) : ⋀[ℝ]^2 U) - (r / 4) • Ω x + η x)
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫ = ⟪u, P x v⟫) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  (hPκ : ∀ x, κ x (P x (σ x)) = cliffordProjection o ρ (Ω x) (χ₀ x))
  {c₁ c₂ K Kη : ℝ} (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
  (hR : ∀ x (s : V x), ‖(2 : ℝ)⁻¹ • ∑ i, ∑ j,
    c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (c x (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (cov.curvatureTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) s))‖ ≤ K * ‖s‖)
  (hη : ∀ x, ‖η x‖ ≤ Kη)
  (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
  {e : OrthonormalBasis (Fin 4) ℝ U} {J₀ : AlmostComplexStructure U}
  (he₀ : J₀ (e 0) = e 1) (he₂ : J₀ (e 2) = e 3)
  {cov₀ : _root_.CovariantDerivative I F V} (hJ₀ : ∀ x, cov₀.hom cov₀ J x = 0)
  {JT : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {u : Π y : M, V y} (hu : MDiff (T% u)) (hu₁ : ∀ x, ‖u x‖ = 1)
  (hcan : ∀ x v, c x (JT x v) (u x) = J x (c x v (u x)))
  (hτJ : ∀ x a, τ x (JT x a) = J₀ (τ x a)) (hu₀ : ∀ x, κ x (u x) ∈ positiveHalfSpinors o ρ)
  (hDu : ∀ x, (cov₀.unitSectionConnection J u).diracOperator c u x = 0)
  {b : Π x : M, TangentSpace I x →L[ℝ] ℝ}
  (hb : ∀ (s : Π y : M, V y) x w, cov.addOneForm (smulRightOneForm θ J) s x w =
    cov₀.unitSectionConnection J u s x w + b x w • J x (s x))
  {f g : M → ℝ} (hf : MDiff f) (hg : MDiff g)
  (hPσ : ∀ x, P x (σ x) = f x • u x + g x • J x (u x))
  {L Dbar : Π x : M, TangentSpace I x →L[ℝ] ℂ}
  (hL : ∀ x w, L x w = ⟨mvfderiv I f x w - b x w * g x, mvfderiv I g x w + b x w * f x⟩)
  (hDbar : ∀ x w, Dbar x w = (L x w + Complex.I * L x (JT x w)) / 2)
include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁
  hP₂ hR hη hD he₀ he₂ hJ₀ hu hu₁ hcan hτJ hu₀ hDu hb hf hg hPσ hL hDbar

/-- **Taubes's `L²` bound on `∂bar_a α` for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, on a compact manifold
without boundary, suppose that the twisted connection `∇'' = ∇ + b' ⊗ J` of the solution is the
connection adapted to a unit section `u₀` of the canonical line, twisted by a real one-form `b`,
that `D_{A₀} u₀ = 0` everywhere for the adapted connection, and that `φ = P χ = f u₀ + g J u₀`.
Then the complex-antilinear part `D` of the covariant derivative `dα + i b α` of `α = f + i g`
and the component `β = χ - P χ` satisfy, for `0 < r` and `8 C ≤ r`,

`∫ |D|² + (r / 16) ∫ |β|² ≤ (8 C² / r) (∫ |∇''φ|² + ∫ |φ|²)`

for the Riemannian volume, with `|∇''φ|²` the squared Hilbert–Schmidt norm
(`CovariantDerivative.innerCovariantDerivative`). -/
theorem integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r) (hCr : 8 * C ≤ r) :
    ∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M +
      r / 16 * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M ≤
      8 * C ^ 2 / r *
        (∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
            (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M +
          ∫ x, ‖P x (σ x)‖ ^ 2 ∂riemannianVolume I M) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  have hβ : CMDiff ∞ (T% (fun y ↦ σ y - P y (σ y))) := hσ.sub_section (hP.clm_bundle_apply hσ)
  -- Pointwise, `|D|²` is at most the squared Hilbert–Schmidt norm of `∇''β`.
  have hpt (x : M) : ‖Dbar x‖ ^ 2 ≤
      cov'.innerCovariantDerivative (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) x := by
    have hsplit : f • u + g • (fun y ↦ J y (u y)) + (fun z ↦ σ z - P z (σ z)) = σ := by
      funext y
      simp [hPσ y]
    refine norm_sq_le_innerCovariantDerivative_of_diracOperator_add_eq_zero hQ he₀ he₂ hρ
      ((hJs x).mdifferentiableAt (by simp)) (hJ₀ x) (hu x) (hu₁ x) (hcan x) (τ x) (κ x) (hκc x)
      (hκJ x) (hτJ x) (hu₀ x) (hDu x) (fun s w ↦ hb s x w) (hf x) (hg x)
      ((hβ x).mdifferentiableAt (by simp)) ?_ (hL x) (hDbar x)
    rw [hsplit]
    exact hD x
  have hint := integral_mono_of_nonneg (μ := riemannianVolume I M)
    (.of_forall fun _ ↦ by positivity)
    ((cov'.contMDiff_innerCovariantDerivative hβ hβ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (.of_forall hpt)
  have h := integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero o
    hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁
    hP₂ hR hη hD hC hr hCr
  linarith

/-- **Taubes's `L²` bound on `∂bar_a α` for solutions, in norms.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`,
with `0 < r` and `C² + 8 C ≤ r`,

`‖D‖₂ ≤ (2 √2 C / √r) (‖∇''φ‖₂ + √(2 Vol M))`,

with `‖∇''φ‖₂` the `L²` norm of the Hilbert–Schmidt norm of `∇''φ`. This is Taubes's estimate
`‖∂bar_a α‖₂ ≤ C' r^(-1/2) (‖∇_a α‖₂ + 1)`: the coarse bound `|χ|² ≤ 1 + (C² + 8 C) / r ≤ 2`
bounds `‖φ‖₂²` by `2 Vol M`. -/
theorem sqrt_integral_norm_sq_le_of_unitSectionConnection {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    √(∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M) ≤
      2 * √2 * C / √r *
        (√(∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
            (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M) +
          √(2 * riemannianTotalVolume I M)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · simp [integral_of_isEmpty, riemannianTotalVolume_def, Set.univ_eq_empty_iff.2 hM]
  set T := ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
    (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M
  set T' := 2 * riemannianTotalVolume I M
  -- The constants are nonnegative: `u x` is a unit vector, so `K ≥ 0`.
  have hK : 0 ≤ K := by
    have h := hR x (u x)
    rw [hu₁ x, mul_one] at h
    exact (norm_nonneg _).trans h
  have hC0 : 0 ≤ C := le_trans (add_nonneg (add_nonneg
    (mul_nonneg (by positivity) ((norm_nonneg (cov.hom cov P x)).trans (hP₁ x)))
    ((norm_nonneg _).trans (hP₂ x)))
    (add_nonneg hK (mul_nonneg (by positivity) ((norm_nonneg (η x)).trans (hη x))))) hC
  have hCr : 8 * C ≤ r := by nlinarith [sq_nonneg C]
  have hT : 0 ≤ T := integral_nonneg fun y ↦ innerCovariantDerivative_self_nonneg _ _ y
  have hT' : 0 ≤ T' := mul_nonneg zero_le_two riemannianTotalVolume_nonneg
  -- `|φ|² ≤ |χ|² ≤ 1 + (C² + 8 C) / r ≤ 2` everywhere.
  have hφ : ∫ y, ‖P y (σ y)‖ ^ 2 ∂riemannianVolume I M ≤ T' := by
    refine integral_le_mul_riemannianTotalVolume (fun _ ↦ by positivity) fun y ↦ ?_
    have hPσ' : ‖P y (σ y)‖ ≤ ‖σ y‖ :=
      (ContinuousLinearMap.isSymmetricProjection_of_apply (hPP y) (hPadj y)).norm_apply_le (σ y)
    have hχ := norm_sq_le_one_add_div_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
      hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr y
    have hdiv : (C ^ 2 + 8 * C) / r ≤ 1 := (div_le_one hr).2 hrK
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hPσ' 2]
  have hZ := integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
    he₀ he₂ hJ₀ hu hu₁ hcan hτJ hu₀ hDu hb hf hg hPσ hL hDbar hC hr hCr
  have hβ0 : 0 ≤ r / 16 * ∫ y, ‖σ y - P y (σ y)‖ ^ 2 ∂riemannianVolume I M :=
    mul_nonneg (by positivity) (integral_nonneg fun y ↦ by positivity)
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (div_nonneg (mul_nonneg (by positivity) hC0)
    (Real.sqrt_nonneg r)) (by positivity), ?_⟩
  have hsum : T + T' ≤ (√T + √T') ^ 2 := by
    nlinarith [Real.sqrt_nonneg T, Real.sqrt_nonneg T', Real.sq_sqrt hT, Real.sq_sqrt hT']
  calc ∫ y, ‖Dbar y‖ ^ 2 ∂riemannianVolume I M
      ≤ 8 * C ^ 2 / r * (T + ∫ y, ‖P y (σ y)‖ ^ 2 ∂riemannianVolume I M) := by linarith
    _ ≤ 8 * C ^ 2 / r * (T + T') := by gcongr
    _ ≤ 8 * C ^ 2 / r * (√T + √T') ^ 2 := by gcongr
    _ = (2 * √2 * C / √r * (√T + √T')) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt zero_le_two]
      ring

end TauCeti.SeibergWitten
