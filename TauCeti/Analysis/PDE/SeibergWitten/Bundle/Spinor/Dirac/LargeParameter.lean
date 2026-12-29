/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordProjection
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Weitzenbock
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric

/-!
# The Weitzenböck formula at large parameter

Let `B` be a Riemannian four-manifold, `s` a smooth `Spinᶜ` structure on `TB` and `A` a connection
on its determinant circle bundle, with real curvature `F_A = i F`. Taubes perturbs the curvature
equation by a large multiple of a two-form `Ω`, such as a symplectic form: for a two-form `G`, the
curvature of a reference connection, he considers the equations

`D_A⁺ ψ = 0`, `F_A⁺ = q(ψ) + G⁺ - (t² / 4) Ω`

with a real parameter `t`. This file writes their consequences for the normalized spinor
`χ = t⁻¹ ψ`, for an arbitrary `Spinᶜ` structure. The reference two-form `G` need not be the
curvature of a connection on the determinant of `s`; when `s` is a twist `s' ⊗ E`, `G` is the
curvature `F_{A₀}` of a connection on the determinant of `s'`.

**The equation for `χ`.** With the curvature term `R_G = Scal / 4 + C(G) / 2` of the Weitzenböck
formula (`TauCeti.SpinCStructure.weitzenbockTerm`), and since `C(Ω) = 4 P(Ω) - 2` for the Clifford
projection `P(Ω)`,

`∇_A*∇_A χ + (t² / 4) (|χ|² - 1) χ + (t² / 2) (χ - P(Ω) χ) + R_G χ = 0`.

**The maximum principle.** If `|Ω|² = 2`, as for the Kähler form of an orthogonal almost complex
structure, then `|χ|² ≤ 1 + 4 K / t²` for bounds `|G| ≤ K` and `|Scal| ≤ K` on a compact manifold.

## Main results

* `TauCeti.SpinCStructure.roughLaplacian_add_weitzenbockTerm_eq_zero_of_selfDualPart_eq`: the
  equation for `χ`.
* `TauCeti.SpinCStructure.norm_sq_le_one_add_of_selfDualPart_eq`: the maximum principle.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822, Section 2.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and §2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceLargeParameter :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- The curvature two-form `F` of a circle connection at `x`, `F_A = i F`, as a two-vector. -/
local notation "F♯[" hA' ", " x "]" => LinearEquiv.symm (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA') x)

namespace TauCeti.SpinCStructure

/-- Division of the Weitzenböck equation of `t χ` by `t`, with `v = χ` and `p = P(Ω) χ`. -/
private theorem vectorEquation_of_smul {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y]
    [IsScalarTower ℝ ℂ Y] {Δ C v p : Y} {n κ t : ℝ} (ht : t ≠ 0)
    (h : t • Δ + (κ / 4) • t • v + (t ^ 2 * n ^ 2 / 4) • t • v +
      (2 : ℝ)⁻¹ • (t • C - (t ^ 2 / 4) • ((4 : ℂ) • t • p - (2 : ℂ) • t • v)) = 0) :
    Δ + (t ^ 2 / 4 * (n ^ 2 - 1)) • v + (t ^ 2 / 2) • (v - p) +
      ((κ / 4) • v + (2 : ℝ)⁻¹ • C) = 0 := by
  refine (smul_eq_zero.1 ?_).resolve_left ht
  rw [← h]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  push_cast
  module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

variable [IB.Boundaryless] [SigmaCompactSpace B]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {o hQ b ρ hρ}

-- The tangent spaces have the dimension of the model space.
local instance factFinrankTangentSpaceLargeParameter (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by
`s`. -/
local notation "⋆[" x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (s : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The `Spinᶜ` connection `∇_A` on `W⁺`, over the Levi-Civita connection. -/
local notation "∇⁺" => AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
  (SpinCStructure.connectionForm s hs (CovariantDerivative.orthonormalFrameConnectionForm
    (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection IB B)
      (isMetricCompatible_leviCivitaConnection IB)) A)

/-- The `Spinᶜ` connection on `W⁺` of a connection form is smooth. -/
local notation "smooth∇⁺" hA => AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
  (F := o.HalfSpinModel hQ b ρ hρ 1) (SpinCStructure.isConnectionForm_connectionForm s hs _ A
    (CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
      (leviCivitaConnection IB B) (isMetricCompatible_leviCivitaConnection IB)) hA) ⊤

/-- The chiral Dirac operator `D_A⁺`, over the Levi-Civita connection. -/
local notation "D⁺" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A
  (leviCivitaConnection IB B) rfl (isMetricCompatible_leviCivitaConnection IB)

/-- **The projected Weitzenböck equation at large parameter.** Let `χ` be a smooth positive spinor
with `D_A⁺ (t χ) = 0` for a real `t ≠ 0`, and suppose that at `x`, for two-vectors `G` and `Ω`,
`F_A⁺ = q(t χ) + (G + ⋆G) / 2 - (t² / 4) Ω`. Then at `x`

`∇_A*∇_A χ + (t² / 4) (|χ|² - 1) χ + (t² / 2) (χ - P(Ω) χ) + R_G χ = 0`,

with `P(Ω)` the Clifford projection and `R_G = Scal / 4 + C(G) / 2`. -/
theorem roughLaplacian_add_weitzenbockTerm_eq_zero_of_selfDualPart_eq
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA : IsConnectionForm A) {t : ℝ} (ht : t ≠ 0)
    {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hD : ∀ y, D⁺ (t • χ) y = 0) {x : B} {G Ω : ⋀[ℝ]^2 (TangentSpace IB x)}
    (hF : (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
      s.quadraticTwoForm o hQ b ρ hρ x (t • χ x) +
        ((2 : ℝ)⁻¹ • (G + ⋆[x] G) - (t ^ 2 / 4) • Ω)) :
    haveI := smooth∇⁺ hA
    (∇⁺).roughLaplacian (leviCivitaConnection IB B) χ x +
      (t ^ 2 / 4 * (‖χ x‖ ^ 2 - 1)) • χ x +
        (t ^ 2 / 2) • (χ x - s.cliffordProjection o hQ b ρ hρ x Ω (χ x)) +
          s.weitzenbockTerm o hQ b ρ hρ x G (χ x) = 0 := by
  have h := s.halfSpinorDiracOperator_halfSpinorDiracOperator_eq_of_selfDualPart_eq hs h₂ hA
    (ψ := t • χ) (hχ.const_smul_section (a := t)) hF
  rw [funext hD, halfSpinorDiracOperator_def] at h
  replace h := h.symm.trans (CovariantDerivative.diracOperator_zero _ _ x)
  -- `C((G + ⋆G) / 2) = C(G)`, and `C(Ω) = 4 P(Ω) - 2`.
  have hC : s.cliffordRestriction o hQ b ρ hρ x ((2 : ℝ)⁻¹ • (G + ⋆[x] G) - (t ^ 2 / 4) • Ω) =
      s.cliffordRestriction o hQ b ρ hρ x G -
        (t ^ 2 / 4) • s.cliffordRestriction o hQ b ρ hρ x Ω := by
    rw [map_sub, _root_.map_smul, _root_.map_smul, map_add, cliffordRestriction_hodgeStar,
      ← two_smul ℝ (s.cliffordRestriction o hQ b ρ hρ x G), inv_smul_smul₀ two_ne_zero]
  have hreal (f : s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℂ] s.halfSpinorBundle o hQ b ρ hρ 1 x) :
      f ((t • χ) x) = t • f (χ x) := by
    rw [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), _root_.map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hno : ‖(t • χ) x‖ ^ 2 = t ^ 2 * ‖χ x‖ ^ 2 := by
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [CovariantDerivative.roughLaplacian_const_smul, hC, sub_apply, smul_apply,
    s.cliffordRestriction_eq_cliffordProjection Ω, sub_apply, smul_apply, smul_apply,
    one_apply_eq_self, hreal, hreal, hno, Pi.smul_apply] at h
  rw [weitzenbockTerm_apply]
  exact vectorEquation_of_smul ht h

/-- **The maximum principle at large parameter.** Let `B` be compact, and `χ` a smooth positive
spinor with `D_A⁺ (t χ) = 0` and `F_A⁺ = q(t χ) + (G + ⋆G) / 2 - (t² / 4) Ω` for a real `t ≠ 0` and
fields of two-vectors `G` and `Ω` with `|Ω|² = 2`. If `|G| ≤ K` and `|Scal| ≤ K`, then
`|χ|² ≤ 1 + 4 K / t²`. -/
theorem norm_sq_le_one_add_of_selfDualPart_eq [CompactSpace B]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA : IsConnectionForm A) {t K : ℝ}
    (ht : t ≠ 0) {χ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hχ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (χ y)))
    (hD : ∀ y, D⁺ (t • χ) y = 0) {G Ω : ∀ x : B, ⋀[ℝ]^2 (TangentSpace IB x)}
    (hΩ : ∀ x, ‖Ω x‖ ^ 2 = 2)
    (hK : ∀ x : B, ‖G x‖ ≤ K ∧ |(leviCivitaConnection IB B).scalarCurvature x| ≤ K)
    (hF : ∀ x, (2 : ℝ)⁻¹ • (F♯[hA, x] + ⋆[x] F♯[hA, x]) =
      s.quadraticTwoForm o hQ b ρ hρ x (t • χ x) +
        ((2 : ℝ)⁻¹ • (G x + ⋆[x] (G x)) - (t ^ 2 / 4) • Ω x)) (x : B) :
    ‖χ x‖ ^ 2 ≤ 1 + 4 * K / t ^ 2 := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK x).1
  have hη (y : B) : 2 * √2 * ‖(2 : ℝ)⁻¹ • (G y + ⋆[y] (G y)) - (t ^ 2 / 4) • Ω y‖ -
      (leviCivitaConnection IB B).scalarCurvature y ≤ t ^ 2 + 4 * K := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have h2' : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hle : ‖(2 : ℝ)⁻¹ • (G y + ⋆[y] (G y)) - (t ^ 2 / 4) • Ω y‖ ≤ K + t ^ 2 / 4 * √2 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 zero_le_two)]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.2 zero_le_two)).trans ?_
        rw [Orientation.norm_hodgeStar]
        linarith [(hK y).1]
      · rw [norm_smul, ← hΩ y, Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * √2)
    have h₂ := neg_le_of_abs_le (hK y).2
    nlinarith
  have h := s.norm_sq_le_max_of_halfSpinorDiracOperator_eq_zero hs h₂ hA (ψ := t • χ)
    (hχ.const_smul_section (a := t)) hD hF hη x
  have ht2 : 0 < t ^ 2 := by positivity
  rw [max_eq_right (by positivity), Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  rw [one_add_div ht2.ne', le_div_iff₀ ht2]
  linarith

end TauCeti.SpinCStructure
