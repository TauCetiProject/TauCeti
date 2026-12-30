/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Manifold
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Bounds
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.Real.Sqrt

/-!
# Taubes's `L²` bound on `∂bar_a α` for solutions of the large-parameter equations

On a closed symplectic four-manifold Taubes writes a solution of the Seiberg–Witten equations
perturbed by `r ω` through its normalized spinor `χ = α u₀ + β`, with `u₀` a unit section of the
canonical line and `β` orthogonal to `ℂ u₀`. The Dirac equation, together with `D_{A₀} u₀ = 0`,
says that the complex-antilinear part `∂bar_a α` of the covariant derivative `∇_a α` of `α` is
controlled by the derivative of `β`. Combined with the `L²` bound on `β` this gives Taubes's
estimate

`‖∂bar_a α‖₂ ≤ C' r^(-1/2) (‖∂_a α‖₂ + 1)`,

with `C'` independent of `r` and of the solution: the antiholomorphic part of the derivative of `α`
is of order `r^(-1/2)` relative to `‖∂_a α‖₂ + 1` in `L²`. It is of absolute order `r^(-1/2)` only
for solutions whose `‖∂_a α‖₂` is bounded independently of `r`. This file proves it for the
solutions of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Bounds`, in the following setting.

* The reference connection `∇` is adapted to a smooth unit section `u` of the canonical line:
  `∇u` is orthogonal to `J u` (`CovariantDerivative.phaseForm`), so that `∇` is its own adapted
  connection (`CovariantDerivative.unitSectionConnection_eq_self_iff`), and `D_∇ u = 0`. These are
  the properties of Taubes's canonical connection `A₀` and spinor `u₀`; on an almost Kähler
  manifold the second holds where `dω = 0`
  (`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`).
* The projection `P` onto the canonical line is the orthogonal projection onto `ℂ u`,
  `P s = ⟪u, s⟫ u + ⟪J u, s⟫ J u`. Then `φ = P χ = f u + g J u` with `α = f + i g`,
  `f = ⟪u, χ⟫`, `g = ⟪J u, χ⟫`.
* The solution's connection is `∇' = ∇ + θ ⊗ J`, the covariant derivative of `α` is
  `L = dα + i θ α`, and `∂bar_a α` is its complex-antilinear part
  `D w = (L w + i L (J_M w)) / 2` for the almost complex structure `J_M` of `M`, which the frames
  carry to a model complex structure.

**Pointwise steps.** At every point the projected Dirac equation bounds `|D| ≤ |∇'β|`, with the
Hilbert–Schmidt norm `|∇'β|² = ⟪∇'β, ∇'β⟫`
(`TauCeti.SeibergWitten.norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero`). Since
`∇'φ = L u + α ∇u` (`TauCeti.SeibergWitten.covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero`)
and `∇u = (∇P) u`, the Hilbert–Schmidt norm of `∇'φ` is controlled by `L`, the bound `|∇P| ≤ c₁`
and `|χ|`: `|∇'φ|² ≤ 8 n |L|² + 8 n c₁² |χ|² = 32 |L|² + 32 c₁² |χ|²` in dimension `n = 4`
(`TauCeti.SeibergWitten.innerCovariantDerivative_le_of_phaseForm_eq_zero`).

**Integration.** The `L²` bound on `β`
(`TauCeti.SeibergWitten.`
`integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`)
gives `∫ |D|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)`. Writing `L = (L - D) + D` and absorbing the
resulting multiple of `∫ |D|²` once `r ≥ 1024 C² + 8 C`, with `|χ|² ≤ 2` from the coarse bound
(`TauCeti.SeibergWitten.norm_sq_le_two_of_diracOperator_eq_zero`), gives

`∫ |∂bar_a α|² ≤ (1024 C² / r) (∫ |∂_a α|² + (c₁² + 1) Vol(M))`,

where `∂_a α = L - D` is the complex-linear part of `L`. The norms of `D`, `L` and `L - D` are
operator norms, and the square integrability of `∂_a α` is a hypothesis.

**The adapted connection of another reference connection.** When instead the solution's
connection is `∇'' = ∇' + b ⊗ J`, for the connection `∇'` adapted to `u₀` of an arbitrary
reference connection, and `P` is any symmetric projection commuting with `J` with
`P χ = α u₀`, the same argument bounds `∫ |∂bar_b α|²` by `(8 C² / r) (∫ |∇''φ|² + ∫ |φ|²)`.
Here `∇''φ = L u₀ + α ∇'u₀`, so `|∇''φ|² ≤ 8 |L|² + 8 |∇'u₀|² |φ|²`
(`TauCeti.SeibergWitten.innerCovariantDerivative_smul_add_smul_le`), and a bound `|∇'u₀| ≤ c₀`
takes the place of the bound `c₁` on `∇P`: the same absorption gives
`∫ |∂bar_b α|² ≤ (1024 C² / r) (∫ |∂_b α|² + (c₀² + 1) Vol(M))`.

## Main results

* `TauCeti.SeibergWitten.integral_norm_sq_le_div_mul_of_diracOperator_eq_zero`: for solutions,
  when `|∂bar_a α|²` is integrable, the absolute bound
  `∫ |∂bar_a α|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)` for `φ = P χ`.
* `TauCeti.SeibergWitten.`
  `integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero`:
  Taubes's `L²` bound on `∂bar_a α` for solutions.
* `TauCeti.SeibergWitten.`
  `sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_diracOperator_eq_zero`:
  its norm form `‖∂bar_a α‖₂ ≤ (32 C / √r) (‖∂_a α‖₂ + √((c₁² + 1) Vol M))`.
* `TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`:
  when the solution's connection is the connection adapted to `u₀`
  (`CovariantDerivative.unitSectionConnection`) of another reference connection, twisted by a real
  one-form `b`, and `P χ = f u₀ + g J u₀` for an arbitrary projection `P`,
  `∫ |∂bar_b α|² + (r / 16) ∫ |β|² ≤ (8 C² / r) (∫ |∇''φ|² + ∫ |φ|²)` for `8 C ≤ r`, with the
  Hilbert–Schmidt norm of `∇''φ` on the right.
* `TauCeti.SeibergWitten.sqrt_integral_norm_sq_le_of_unitSectionConnection`: its norm form
  `‖∂bar_b α‖₂ ≤ (2 √2 C / √r) (‖∇''φ‖₂ + √(2 Vol M))`.
* `TauCeti.SeibergWitten.`
  `integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_unitSectionConnection`: Taubes's
  bound in this setting, `∫ |∂bar_b α|² ≤ (1024 C² / r) (∫ |∂_b α|² + (c₀² + 1) Vol(M))`, when
  `|∇'u₀| ≤ c₀` for the connection `∇'` adapted to `u₀`.
* `TauCeti.SeibergWitten.`
  `sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_unitSectionConnection`: its norm form
  `‖∂bar_b α‖₂ ≤ (32 C / √r) (‖∂_b α‖₂ + √((c₀² + 1) Vol M))`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and Section 2.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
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

/-! ### The `L²` bound for solutions -/

section Global

variable [FiniteDimensional ℂ W] [IsContMDiffRiemannianBundle I ∞ F V]
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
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
  {JT : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  (hτJ : ∀ x a, τ x (JT x a) = J₀ (τ x a))
  {u : Π x : M, V x} (hu : CMDiff ∞ (T% u)) (hu₁ : ∀ x, ‖u x‖ = 1)
  (hcan : ∀ x v, c x (JT x v) (u x) = J x (c x v (u x)))
  (hu₀ : ∀ x, κ x (u x) ∈ positiveHalfSpinors o ρ)
  (hphase : ∀ x, cov.phaseForm J u x = 0) (hD₀ : ∀ x, cov.diracOperator c u x = 0)
  (hPu : ∀ x s, P x s = ⟪u x, s⟫ • u x + ⟪J x (u x), s⟫ • J x (u x))
  {L D : Π x : M, TangentSpace I x →L[ℝ] ℂ}
  (hL : ∀ x w, L x w =
    ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w - θ.val x ![w] * ⟪J x (u x), σ x⟫,
      mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w + θ.val x ![w] * ⟪u x, σ x⟫⟩)
  (hDL : ∀ x w, D x w = (L x w + Complex.I * L x (JT x w)) / 2)

omit [FiniteDimensional ℂ W] [TopologicalSpace M] [T2Space M] in
include hκJ hPu hu₁ in
/-- If the isometries `κ` carry `J` to multiplication by `i` and `u` is a unit section, the
projection `P s = ⟪u, s⟫ u + ⟪J u, s⟫ J u` onto the canonical line is a symmetric projection
commuting with `J`: the hypotheses on `P` of the coarse bounds hold. -/
theorem inner_apply_eq_inner_apply_and_apply_apply_eq_apply_and_comp_eq_comp_of_isometry :
    (∀ x (a b : V x), ⟪P x a, b⟫ = ⟪a, P x b⟫) ∧ (∀ x s, P x (P x s) = P x s) ∧
      ∀ x, (P x).comp (J x) = (J x).comp (P x) := by
  have hJ (x : M) := inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x)
  have hJJ (x : M) := apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x)
  exact ⟨fun x ↦ inner_apply_eq_inner_apply_of_apply_eq_inner_smul_add (hPu x),
    fun x ↦ apply_apply_eq_apply_of_apply_eq_inner_smul_add (hJ x) (hPu x) (hJJ x) (hu₁ x),
    fun x ↦ comp_eq_comp_of_apply_eq_inner_smul_add (hJ x) (hPu x) (hJJ x)⟩

variable [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

local instance instIsContinuousRiemannianBundleDBarBound :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

omit [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- **Absorption.** If `Z ≥ 0` satisfies `Z ≤ (8 C² / r) (64 T + 64 Z + (64 c₁² + 2) V)` with
`V ≥ 0` and `1024 C² ≤ r`, then `Z ≤ (1024 C² / r) (T + (c₁² + 1) V)`. -/
private theorem le_div_mul_add_of_le_div_mul {Z T V c₁ C : ℝ} (hr : 0 < r)
    (hCr : 1024 * C ^ 2 ≤ r) (hZ0 : 0 ≤ Z) (hV : 0 ≤ V)
    (hZ : Z ≤ 8 * C ^ 2 / r * (64 * T + 64 * Z + (64 * c₁ ^ 2 + 2) * V)) :
    Z ≤ 1024 * C ^ 2 / r * (T + (c₁ ^ 2 + 1) * V) := by
  have hsmall : 512 * C ^ 2 / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr]
    linarith
  have hZZ : 512 * C ^ 2 / r * Z ≤ Z / 2 := by nlinarith
  have hrest : 0 ≤ 496 * (C ^ 2 / r) * V := by positivity
  have h₁ : 8 * C ^ 2 / r * (64 * T + 64 * Z + (64 * c₁ ^ 2 + 2) * V) =
      512 * C ^ 2 / r * T + 512 * C ^ 2 / r * Z + 8 * C ^ 2 / r * ((64 * c₁ ^ 2 + 2) * V) := by
    ring
  have h₂ : 1024 * C ^ 2 / r * (T + (c₁ ^ 2 + 1) * V) =
      2 * (512 * C ^ 2 / r * T) + 2 * (8 * C ^ 2 / r * ((64 * c₁ ^ 2 + 2) * V)) +
        2 * (496 * (C ^ 2 / r) * V) := by
    ring
  linarith

include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD
  hu₁ hPu hu hphase hL

/-- **The integrated bound on `∇'φ`.** For solutions, with `C² + 8 C ≤ r`, if `|∂_a α|²` and
`|∂bar_a α|²` are integrable, then
`∫ |∇'φ|² ≤ 64 ∫ |∂_a α|² + 64 ∫ |∂bar_a α|² + 64 c₁² Vol(M)`, for the squared
Hilbert–Schmidt norm `|∇'φ|²` of the derivative of `φ = P χ`, given that `P` is a symmetric
projection commuting with `J`. -/
private theorem
    integral_innerCovariantDerivative_le_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero
    (hPadj : ∀ x (a b : V x), ⟪P x a, b⟫ = ⟪a, P x b⟫) (hPP : ∀ x s, P x (P x s) = P x s)
    (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x)) {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - D x‖ ^ 2) (riemannianVolume I M))
    (hDi : Integrable (fun x ↦ ‖D x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative (fun z ↦ P z (σ z))
        (fun z ↦ P z (σ z)) x ∂riemannianVolume I M ≤
      64 * ∫ x, ‖L x - D x‖ ^ 2 ∂riemannianVolume I M +
        64 * ∫ x, ‖D x‖ ^ 2 ∂riemannianVolume I M +
        64 * c₁ ^ 2 * riemannianTotalVolume I M := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  set μ := riemannianVolume I M
  have hσ2 := norm_sq_le_two_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc
    hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr hCr
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have hσi : Integrable (fun x ↦ ‖σ x‖ ^ 2) μ :=
    ((contMDiff_norm_sq_bundle I ∞ F V).comp hσ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  -- Pointwise, from `∇'φ = L u + α ∇u` and `|L| ≤ |∂_a α| + |∂bar_a α|`.
  have hpt (x : M) : cov'.innerCovariantDerivative (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ≤
      64 * ‖L x - D x‖ ^ 2 + 64 * ‖D x‖ ^ 2 + 32 * c₁ ^ 2 * ‖σ x‖ ^ 2 := by
    have h := innerCovariantDerivative_le_of_phaseForm_eq_zero hcov
      ((hJs x).mdifferentiableAt (by simp)) (hJp x)
      (fun y ↦ inner_apply_eq_neg_inner_apply_of_isometry (κ y).toLinearIsometry (hκJ y))
      (apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x))
      ((hu x).mdifferentiableAt (by simp)) hu₁ hPu
      ((hP x).mdifferentiableAt (by simp)) (hphase x) θ ((hσ x).mdifferentiableAt (by simp))
      (hL x)
    have hE : (finrank ℝ E : ℝ) = 4 := mod_cast
      (τ x).toLinearEquiv.finrank_eq.trans (Fact.out : finrank ℝ U = 4)
    rw [hE] at h
    have hLD : ‖L x‖ ≤ ‖L x - D x‖ + ‖D x‖ := by
      simpa using norm_add_le (L x - D x) (D x)
    have hP1 : ‖cov.hom cov P x‖ ^ 2 ≤ c₁ ^ 2 :=
      pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) (hP₁ x) 2
    have hL2 : ‖L x‖ ^ 2 ≤ 2 * ‖L x - D x‖ ^ 2 + 2 * ‖D x‖ ^ 2 := by
      nlinarith [norm_nonneg (L x), sq_nonneg (‖L x - D x‖ - ‖D x‖)]
    nlinarith [sq_nonneg ‖σ x‖]
  have hσv : ∫ x, ‖σ x‖ ^ 2 ∂μ ≤ 2 * riemannianTotalVolume I M :=
    integral_le_mul_riemannianTotalVolume (fun _ ↦ by positivity) hσ2
  have h₁ := integral_add ((hint.const_mul 64).add (hDi.const_mul 64))
    (hσi.const_mul (32 * c₁ ^ 2))
  have h₂ := integral_add (hint.const_mul 64) (hDi.const_mul 64)
  simp only [Pi.add_apply] at h₁ h₂
  calc _ ≤ ∫ x, (64 * ‖L x - D x‖ ^ 2 + 64 * ‖D x‖ ^ 2 + 32 * c₁ ^ 2 * ‖σ x‖ ^ 2) ∂μ :=
        integral_mono (((cov'.contMDiff_innerCovariantDerivative hφ hφ).continuous
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (((hint.const_mul _).add (hDi.const_mul _)).add (hσi.const_mul _)) hpt
    _ = 64 * ∫ x, ‖L x - D x‖ ^ 2 ∂μ + 64 * ∫ x, ‖D x‖ ^ 2 ∂μ +
        32 * c₁ ^ 2 * ∫ x, ‖σ x‖ ^ 2 ∂μ := by
      rw [h₁, h₂, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ _ := by nlinarith [sq_nonneg c₁]

include he₀ he₂ hτJ hcan hu₀ hD₀ hDL

/-- **The `L²` bound on `β` controls `∂bar_a α`.** For solutions, with `8 C ≤ r`, if
`|∂bar_a α|²` is integrable, then `∫ |∂bar_a α|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)` for `φ = P χ`,
from the pointwise bound `|∂bar_a α|² ≤ |∇'β|²` and the `L²` bound on `β = χ - P χ`. -/
theorem integral_norm_sq_le_div_mul_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r) (hCr : 8 * C ≤ r)
    (hDi : Integrable (fun x ↦ ‖D x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, ‖D x‖ ^ 2 ∂riemannianVolume I M ≤
      8 * C ^ 2 / r * (∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M +
        ∫ x, ‖P x (σ x)‖ ^ 2 ∂riemannianVolume I M) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set μ := riemannianVolume I M
  obtain ⟨hPadj, hPP, hPJ⟩ :=
    inner_apply_eq_inner_apply_and_apply_apply_eq_apply_and_comp_eq_comp_of_isometry κ hκJ hu₁ hPu
  have hB := integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero
    o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ
    hP₁ hP₂ hR hη hD hC hr hCr
  have hβ : CMDiff ∞ (T% (fun y ↦ σ y - P y (σ y))) := hσ.sub_section (hP.clm_bundle_apply hσ)
  -- `|∂bar_a α|² ≤ |∇'β|²` pointwise, from the projected Dirac equation.
  have hZβ := integral_mono hDi
    (((contMDiff_innerCovariantDerivative _ hβ hβ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun x ↦ norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero hQ he₀ he₂ hρ
      ((hJs x).mdifferentiableAt (by simp)) (hJp x) ((hu x).mdifferentiableAt (by simp)) (hu₁ x)
      (hcan x) (τ x) (κ x) (hκc x) (hκJ x) (hτJ x) (hu₀ x) (hphase x) (hD₀ x) hPu
      ((hP x).mdifferentiableAt (by simp)) θ ((hσ x).mdifferentiableAt (by simp)) (hD x) (hL x)
      (hDL x)
  have h16 : 0 ≤ r / 16 * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂μ := by
    have := integral_nonneg (μ := μ) (f := fun x ↦ ‖σ x - P x (σ x)‖ ^ 2) fun x ↦ by positivity
    positivity
  linarith

/-- **Taubes's `L²` bound on `∂bar_a α` for solutions.** On a compact manifold without boundary,
let `χ` solve the Dirac equation of `∇' = ∇ + θ ⊗ J` and the large-parameter curvature equation,
as in `TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, where the reference
connection `∇` is adapted to a smooth unit section `u` of the canonical line, `D_∇ u = 0`, and `P`
is the projection onto `ℂ u`. Write `α = ⟪u, χ⟫ + i ⟪J u, χ⟫`, let `L = dα + i θ α` be its
covariant derivative and `D` the complex-antilinear part of `L`, so that `D = ∂bar_a α` and
`L - D = ∂_a α`. If `∂_a α` is square integrable, `C ≥ 2 n c₁ + c₂ + K + (√2 / 2) K_η`, `0 < r` and
`1024 C² + 8 C ≤ r`, then

`∫ |∂bar_a α|² ≤ (1024 C² / r) (∫ |∂_a α|² + (c₁² + 1) Vol(M))`

for the Riemannian volume, with operator norms. -/
theorem integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : 1024 * C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - D x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, ‖D x‖ ^ 2 ∂riemannianVolume I M ≤
      1024 * C ^ 2 / r * (∫ x, ‖L x - D x‖ ^ 2 ∂riemannianVolume I M +
        (c₁ ^ 2 + 1) * riemannianTotalVolume I M) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  set μ := riemannianVolume I M
  have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have hCr' : C ^ 2 + 8 * C ≤ r := by nlinarith
  -- If `|∂bar_a α|²` is not integrable, its integral vanishes.
  by_cases hDi : Integrable (fun x ↦ ‖D x‖ ^ 2) μ; swap
  · rw [integral_undef hDi]
    have := riemannianTotalVolume_nonneg (I := I) (M := M)
    positivity
  -- `P` is a symmetric projection commuting with `J`.
  obtain ⟨hPadj, hPP, hPJ⟩ :=
    inner_apply_eq_inner_apply_and_apply_apply_eq_apply_and_comp_eq_comp_of_isometry κ hκJ hu₁ hPu
  -- `|P χ|² ≤ |χ|² ≤ 2`.
  have hPσ := norm_apply_sq_le_two_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr hCr'
  -- `∫ |∂bar_a α|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)`, and `∫ |∇'φ|²` is bounded through `L`.
  have hZ := integral_norm_sq_le_div_mul_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
    hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD he₀ he₂ hτJ hu hu₁ hcan hu₀
    hphase hD₀ hPu hL hDL hC hr (by nlinarith) hDi
  have hφ :=
    integral_innerCovariantDerivative_le_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero o
      hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη
      hD hu hu₁ hphase hPu hL hPadj hPP hPJ hC hr hCr' hint hDi
  have hφv : ∫ x, ‖P x (σ x)‖ ^ 2 ∂μ ≤ 2 * riemannianTotalVolume I M :=
    integral_le_mul_riemannianTotalVolume (fun _ ↦ by positivity) hPσ
  -- Absorb the multiple of `∫ |∂bar_a α|²` on the right.
  refine le_div_mul_add_of_le_div_mul hr (by nlinarith) (integral_nonneg fun _ ↦ by positivity)
    riemannianTotalVolume_nonneg (hZ.trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Taubes's `L²` bound on `∂bar_a α` for solutions, in norm form.** Under the hypotheses of
`TauCeti.SeibergWitten.`
`integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero`,

`‖∂bar_a α‖₂ ≤ (32 C / √r) (‖∂_a α‖₂ + √((c₁² + 1) Vol M))`,

with `L²` norms written `√(∫ |f|²)`. This is Taubes's estimate
`‖∂bar_a α‖₂ ≤ C' r^(-1/2) (‖∂_a α‖₂ + 1)` with `C' = 32 C max 1 √((c₁² + 1) Vol M)`. -/
theorem sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : 1024 * C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - D x‖ ^ 2) (riemannianVolume I M)) :
    √(∫ x, ‖D x‖ ^ 2 ∂riemannianVolume I M) ≤
      32 * C / √r * (√(∫ x, ‖L x - D x‖ ^ 2 ∂riemannianVolume I M) +
        √((c₁ ^ 2 + 1) * riemannianTotalVolume I M)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have h := integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero o hQ hkl
    hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD he₀ he₂
    hτJ hu hu₁ hcan hu₀ hphase hD₀ hPu hL hDL hC hr hCr hint
  exact Real.sqrt_le_div_sqrt_mul_add_sqrt hr.le (by positivity) (h.trans_eq (by ring))

end Global

/-! ### The bound in terms of `∇''φ`, for the adapted connection twisted by a one-form -/

section UnitSectionConnection

variable [FiniteDimensional ℂ W] [IsContMDiffRiemannianBundle I ∞ F V]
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

/-- **Taubes's `L²` bound on `∂bar_a α` for solutions, with `∇''φ`.** Under the hypotheses of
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
      ((hJs x).mdifferentiableAt (by simp)) (hJ₀ x) (hu x) (hu₁ x) (hcan x) (τ x)
      (κ x).toLinearIsometry (κ x).toLinearIsometry (hκc x) (hκJ x) (hκJ x) (hτJ x) (hu₀ x) (hDu x)
      (fun s w ↦ hb s x w) (hf x) (hg x)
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

/-- **Taubes's `L²` bound on `∂bar_a α` for solutions, with `∇''φ`, in norms.** Under the
hypotheses of
`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`,
with `0 < r` and `C² + 8 C ≤ r`,

`‖D‖₂ ≤ (2 √2 C / √r) (‖∇''φ‖₂ + √(2 Vol M))`,

with `‖∇''φ‖₂` the `L²` norm of the Hilbert–Schmidt norm of `∇''φ`: the coarse bound
`|χ|² ≤ 1 + (C² + 8 C) / r ≤ 2` bounds `‖φ‖₂²` by `2 Vol M`. This is Taubes's estimate
`‖∂bar_a α‖₂ ≤ C' r^(-1/2) (‖∂_a α‖₂ + 1)` with `‖∇''φ‖₂` in place of `‖∂_a α‖₂`; the
comparison of the two, through a bound on the derivative of `u₀`, is
`TauCeti.SeibergWitten.`
`sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_unitSectionConnection`. -/
theorem sqrt_integral_norm_sq_le_of_unitSectionConnection {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    √(∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M) ≤
      2 * √2 * C / √r *
        (√(∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
            (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M) +
          √(2 * riemannianTotalVolume I M)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  have hC0 := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have hCr : 8 * C ≤ r := by nlinarith [sq_nonneg C]
  -- `∫ |φ|² ≤ 2 Vol M`, from the coarse bound `|χ|² ≤ 1 + (C² + 8 C) / r ≤ 2`.
  have hφ := integral_norm_sq_le_two_mul_riemannianTotalVolume_of_diracOperator_eq_zero o hQ hkl hρ
    h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη
    hD hC hr hrK
  have hZ := integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
    he₀ he₂ hJ₀ hu hu₁ hcan hτJ hu₀ hDu hb hf hg hPσ hL hDbar hC hr hCr
  have hβ0 : 0 ≤ r / 16 * ∫ y, ‖σ y - P y (σ y)‖ ^ 2 ∂riemannianVolume I M :=
    mul_nonneg (by positivity) (integral_nonneg fun y ↦ by positivity)
  refine Real.sqrt_le_div_sqrt_mul_add_sqrt hr.le (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  calc _ ≤ 8 * C ^ 2 / r * ((∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M) +
        ∫ y, ‖P y (σ y)‖ ^ 2 ∂riemannianVolume I M) := by linarith
    _ ≤ _ := by
      rw [show 2 ^ 2 * 2 * C ^ 2 = 8 * C ^ 2 by ring]
      gcongr

omit he₀ he₂ hcan hτJ hu₀ hDu hDbar in
/-- **The integrated bound on `∇''φ`.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`, let
`|∇'u₀| ≤ c₀` everywhere, in operator norm, for the connection `∇'` adapted to `u₀`. For
`C² + 8 C ≤ r`, if `|∂_b α|²` and `|∂bar_b α|²` are integrable, then
`∫ |∇''φ|² ≤ 16 ∫ |∂_b α|² + 16 ∫ |∂bar_b α|² + 16 c₀² Vol(M)`, from the pointwise bound
`|∇''φ|² ≤ 8 |L|² + 8 c₀² |φ|²` and the coarse bound `|φ|² ≤ 2`. -/
private theorem integral_innerCovariantDerivative_le_of_unitSectionConnection {C c₀ : ℝ}
    (hdu : ∀ x, ‖cov₀.unitSectionConnection J u u x‖ ≤ c₀)
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - Dbar x‖ ^ 2) (riemannianVolume I M))
    (hDi : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative (fun z ↦ P z (σ z))
        (fun z ↦ P z (σ z)) x ∂riemannianVolume I M ≤
      16 * ∫ x, ‖L x - Dbar x‖ ^ 2 ∂riemannianVolume I M +
        16 * ∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M +
        16 * c₀ ^ 2 * riemannianTotalVolume I M := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  set μ := riemannianVolume I M
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  have hφe : (fun y ↦ P y (σ y)) = f • u + g • fun y ↦ J y (u y) := funext hPσ
  -- `|P χ|² ≤ |χ|² ≤ 2`, from the coarse bound.
  have hφ2 := norm_apply_sq_le_two_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr hCr
  -- Pointwise, from `∇''φ = L u₀ + α ∇'u₀` and `|L| ≤ |∂_b α| + |∂bar_b α|`.
  have hpt (x : M) : cov'.innerCovariantDerivative (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ≤
      16 * ‖L x - Dbar x‖ ^ 2 + 16 * ‖Dbar x‖ ^ 2 + 16 * c₀ ^ 2 := by
    have h := innerCovariantDerivative_smul_add_smul_le ((hJs x).mdifferentiableAt (by simp))
      (hJ₀ x) (inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x))
      (apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x)) (hu x) (hu₁ x)
      (fun s w ↦ hb s x w)
      (hf x) (hg x) (hL x)
    rw [← hφe] at h
    have hE : (finrank ℝ E : ℝ) = 4 := mod_cast
      (τ x).toLinearEquiv.finrank_eq.trans (Fact.out : finrank ℝ U = 4)
    rw [hE] at h
    have hLD : ‖L x‖ ≤ ‖L x - Dbar x‖ + ‖Dbar x‖ := by
      simpa using norm_add_le (L x - Dbar x) (Dbar x)
    have hL2 : ‖L x‖ ^ 2 ≤ 2 * ‖L x - Dbar x‖ ^ 2 + 2 * ‖Dbar x‖ ^ 2 := by
      nlinarith [norm_nonneg (L x), sq_nonneg (‖L x - Dbar x‖ - ‖Dbar x‖)]
    have hdx : ‖cov₀.unitSectionConnection J u u x‖ ^ 2 ≤ c₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hdu x) 2
    have hdu2 := mul_le_mul hdx (hφ2 x) (sq_nonneg _) (sq_nonneg c₀)
    nlinarith
  have h₁ := integral_add ((hint.const_mul 16).add (hDi.const_mul 16))
    (integrable_const (μ := μ) (16 * c₀ ^ 2))
  have h₂ := integral_add (hint.const_mul 16) (hDi.const_mul 16)
  simp only [Pi.add_apply] at h₁ h₂
  calc _ ≤ ∫ x, (16 * ‖L x - Dbar x‖ ^ 2 + 16 * ‖Dbar x‖ ^ 2 + 16 * c₀ ^ 2) ∂μ :=
        integral_mono (((cov'.contMDiff_innerCovariantDerivative hφ hφ).continuous
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (((hint.const_mul _).add (hDi.const_mul _)).add (integrable_const _)) hpt
    _ = _ := by
      rw [h₁, h₂, integral_const_mul, integral_const_mul, integral_const_riemannianVolume]

/-- **Taubes's `L²` bound on `∂bar_b α` for the adapted connection twisted by a one-form.** Under
the hypotheses of
`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`,
let `|∇'u₀| ≤ c₀` everywhere, in operator norm, for the connection `∇'` adapted to `u₀`. If
`∂_b α = L - D` is square integrable, `0 < r` and `1024 C² + 8 C ≤ r`, then

`∫ |∂bar_b α|² ≤ (1024 C² / r) (∫ |∂_b α|² + (c₀² + 1) Vol(M))`

for the Riemannian volume, with operator norms. The comparison with
`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection` is
`|∇''φ|² ≤ 8 |L|² + 8 c₀² |φ|²`, since `∇''φ = L u₀ + α ∇'u₀`
(`TauCeti.SeibergWitten.innerCovariantDerivative_smul_add_smul_le`), and the multiple of
`∫ |∂bar_b α|²` that `L = ∂_b α + ∂bar_b α` brings to the right is absorbed for large `r`. -/
theorem integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_unitSectionConnection {C c₀ : ℝ}
    (hdu : ∀ x, ‖cov₀.unitSectionConnection J u u x‖ ≤ c₀)
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : 1024 * C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - Dbar x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M ≤
      1024 * C ^ 2 / r * (∫ x, ‖L x - Dbar x‖ ^ 2 ∂riemannianVolume I M +
        (c₀ ^ 2 + 1) * riemannianTotalVolume I M) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  set μ := riemannianVolume I M
  have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have hCr' : C ^ 2 + 8 * C ≤ r := by nlinarith
  -- If `|∂bar_b α|²` is not integrable, its integral vanishes.
  by_cases hDi : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) μ; swap
  · rw [integral_undef hDi]
    have := riemannianTotalVolume_nonneg (I := I) (M := M)
    positivity
  -- `∫ |∂bar_b α|² ≤ (8 C² / r) (∫ |∇''φ|² + ∫ |φ|²)`, and `∫ |∇''φ|²` is bounded through `L`.
  have hZ := integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
    he₀ he₂ hJ₀ hu hu₁ hcan hτJ hu₀ hDu hb hf hg hPσ hL hDbar hC hr (by nlinarith)
  have hφ := integral_innerCovariantDerivative_le_of_unitSectionConnection o hQ hkl hρ h₂ hcov θ
    hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hJ₀
    hu hu₁ hb hf hg hPσ hL hdu hC hr hCr' hint hDi
  have hφv := integral_norm_sq_le_two_mul_riemannianTotalVolume_of_diracOperator_eq_zero o hQ hkl hρ
    h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη
    hD hC hr hCr'
  have hβ0 : 0 ≤ r / 16 * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hT : 0 ≤ ∫ x, ‖L x - Dbar x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hZ0 : 0 ≤ ∫ x, ‖Dbar x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hV := riemannianTotalVolume_nonneg (I := I) (M := M)
  -- Absorb the multiple of `∫ |∂bar_b α|²` on the right.
  refine le_div_mul_add_of_le_div_mul hr (by nlinarith) hZ0 hV ((le_of_add_le_of_nonneg_left
    hZ hβ0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  nlinarith [mul_nonneg (sq_nonneg c₀) hV]

/-- **Taubes's `L²` bound on `∂bar_b α` for the adapted connection twisted by a one-form, in norm
form.** Under the hypotheses of `TauCeti.SeibergWitten.`
`integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_unitSectionConnection`,

`‖∂bar_b α‖₂ ≤ (32 C / √r) (‖∂_b α‖₂ + √((c₀² + 1) Vol M))`,

with `L²` norms written `√(∫ |f|²)`. This is Taubes's estimate
`‖∂bar_a α‖₂ ≤ C' r^(-1/2) (‖∂_a α‖₂ + 1)` with `C' = 32 C max 1 √((c₀² + 1) Vol M)`. -/
theorem sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_unitSectionConnection {C c₀ : ℝ}
    (hdu : ∀ x, ‖cov₀.unitSectionConnection J u u x‖ ≤ c₀)
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : 1024 * C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - Dbar x‖ ^ 2) (riemannianVolume I M)) :
    √(∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M) ≤
      32 * C / √r * (√(∫ x, ‖L x - Dbar x‖ ^ 2 ∂riemannianVolume I M) +
        √((c₀ ^ 2 + 1) * riemannianTotalVolume I M)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have h := integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_unitSectionConnection o hQ hkl
    hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR
    hη hD he₀ he₂ hJ₀ hu hu₁ hcan hτJ hu₀ hDu hb hf hg hPσ hL hDbar hdu hC hr hCr hint
  exact Real.sqrt_le_div_sqrt_mul_add_sqrt hr.le (by positivity) (h.trans_eq (by ring))

end UnitSectionConnection

end TauCeti.SeibergWitten
