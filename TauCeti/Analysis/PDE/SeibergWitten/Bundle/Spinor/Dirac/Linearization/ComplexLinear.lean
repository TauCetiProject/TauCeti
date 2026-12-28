/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Rescaled
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordComplexLinear

/-!
# Joining the linearized Seiberg–Witten equations to a complex-linear operator

Let `B` be a closed oriented Riemannian four-manifold with a compatible almost complex structure
`j`, `s` a `Spinᶜ` structure on `TB` inducing the orientation, `A` a connection on its determinant
circle bundle and `ψ` a positive spinor. The gauge-fixed linearization at `(A, ψ)`
(`TauCeti.SpinCStructure.gaugeFixedLinearization`) sends `(θ, φ)` to

`(2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

and is only real linear. Following Taubes, this file joins it to a complex-linear operator through
operators

`L_t(θ, φ) = (T_t θ, 0) + ((1 + t) Re⟪i ψ, φ⟫, -q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`,

`t ∈ [0, 1]`, where `T_t` is the homotopy of
`TauCeti.SeibergWitten.abelianDeformationHomotopy` from `T θ = (2 div θ♯, d⁺θ)` to a complex-linear
operator (`TauCeti.SpinCStructure.complexLinearHomotopy`).

* `L_0` is the gauge-fixed linearization
  (`TauCeti.SpinCStructure.complexLinearHomotopy_zero`).
* If `c(j v) ψ = i c(v) ψ` for every tangent vector `v`, then `L_1` is complex linear, for the
  complex structures `(θ, φ) ↦ (j₁ θ, i φ)` and `(f, η, χ) ↦ (J_S(f, η), i χ)`
  (`TauCeti.SpinCStructure.complexLinearHomotopy_one_covectorComplexStructure_I_smul`). The factor
  `1 + t` in the gauge row is what makes this true: the polarization `q'(ψ, φ)` pairs with the
  Kähler form to `Re⟪φ, ψ⟫`, which `J_S` doubles.
* If `u` vanishes nowhere, then for every sufficiently large `r` all the operators `L_t`,
  `0 ≤ t ≤ 1`, at `(A, √r u)` have trivial kernel on smooth variations, with a threshold for `r`
  that does not depend on `t`
  (`TauCeti.SpinCStructure.exists_forall_eq_zero_of_complexLinearHomotopy_sqrt_smul_eq_zero`).
  Here `T_t - T` has order zero and does not involve `r`, whereas the `L²` estimate for the
  linearization has a constant proportional to `r`.

The two properties of the path are what compares the orientation of the determinant line of the
linearization with the complex orientation at the end of the path. The determinant line itself, and
the surjectivity of `L_t` on Sobolev completions, are not treated here.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.SeibergWitten (abelianDeformationHomotopy abelianDeformationOperator
  deformationTargetEval rescaledDeformationComplexStructure)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {oX : Manifold.Orientation IB B (Fin (2 + 2))} {j : SmoothAlmostComplexStructure IB B}
  (hjo : j.IsCompatibleOrientation oX)

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceComplexLinear (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- Smoothness of a section of `W⁺`. -/
local notation "Smooth⁺ " ψ => ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
  (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y))

/-- The polarization `q'(ψ, φ)` at `x`, as a two-vector. -/
local notation "q'[" s ", " ψ ", " φ "]" => LinearEquiv.symm (SpinCStructure.twoFormEquiv hQ b s _)
  (SpinCStructure.quadraticTwoFormPolarBundle o hQ b ρ hρ s _ ψ φ)

/-- The metric dual `θ♯` of a smooth one-form. -/
local notation:max θ "♯" => RoughForm.metricDual (Subtype.val θ)

variable (A') in
/-- **The path from the gauge-fixed linearization to a complex-linear operator**: at a positive
spinor `ψ`,

`L_t(θ, φ) = (T_t θ, 0) + ((1 + t) Re⟪i ψ, φ⟫, -q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`,

where `T_t` is the homotopy from `T θ = (2 div θ♯, d⁺θ)` to its complex-linear counterpart
(`TauCeti.SeibergWitten.abelianDeformationHomotopy`) defined by the almost complex structure. -/
def complexLinearHomotopy (t : ℝ) (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    ℝ × ⋀[ℝ]^2 (TangentSpace IB x) × s.halfSpinorBundle o hQ b ρ hρ (-1) x :=
  ((deformationTargetEval oX x (abelianDeformationHomotopy oX j hjo t p.1)).1 +
      (1 + t) * (⟪Complex.I • ψ x, p.2 x⟫_ℂ).re,
    (deformationTargetEval oX x (abelianDeformationHomotopy oX j hjo t p.1)).2 - q'[s, ψ x, p.2 x],
    s.diracRow hs A' ψ p x)

theorem complexLinearHomotopy_apply (t : ℝ) (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.complexLinearHomotopy hs A' hjo t ψ p x =
      ((deformationTargetEval oX x (abelianDeformationHomotopy oX j hjo t p.1)).1 +
          (1 + t) * (⟪Complex.I • ψ x, p.2 x⟫_ℂ).re,
        (deformationTargetEval oX x (abelianDeformationHomotopy oX j hjo t p.1)).2 -
          q'[s, ψ x, p.2 x],
        s.diracRow hs A' ψ p x) :=
  (rfl)

/-- `L_t` is additive in the variation, at a point where the spinor components are
differentiable. -/
theorem complexLinearHomotopy_add (t : ℝ) (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    {p p' : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)} {x : B}
    (hp : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p.2 y)) x)
    (hp' : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p'.2 y)) x) :
    s.complexLinearHomotopy hs A' hjo t ψ (p + p') x =
      s.complexLinearHomotopy hs A' hjo t ψ p x + s.complexLinearHomotopy hs A' hjo t ψ p' x := by
  simp only [complexLinearHomotopy_apply, s.diracRow_add hs ψ hp hp', Prod.fst_add, Prod.snd_add,
    Pi.add_apply, map_add, inner_add_right, Complex.add_re, Prod.mk_add_mk]
  refine Prod.ext (by ring) (Prod.ext ?_ rfl)
  exact add_sub_add_comm _ _ _ _

/-- `L_t` commutes with multiplication of the variation by a real constant, at a point where the
spinor component is differentiable. -/
theorem complexLinearHomotopy_smul (t : ℝ) (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (a : ℝ)
    {p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)} {x : B}
    (hp : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (p.2 y)) x) :
    s.complexLinearHomotopy hs A' hjo t ψ (a • p) x =
      a • s.complexLinearHomotopy hs A' hjo t ψ p x := by
  simp only [complexLinearHomotopy_apply, s.diracRow_smul hs ψ a hp, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, _root_.map_smul, inner_smul_right_eq_smul, Complex.smul_re, Prod.smul_mk,
    smul_eq_mul]
  refine Prod.ext (by ring) (Prod.ext ?_ rfl)
  exact (smul_sub _ _ _).symm

omit [T2Space B] [SigmaCompactSpace B] [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The gauge row is the first component of `T θ` plus `Re⟪i ψ, φ⟫`. -/
private theorem gaugeAdjoint_eq_deformationTargetEval_fst_add
    (ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (θ : SmoothForm IB B ℝ 1) (x : B) :
    SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ) x =
      (deformationTargetEval oX x (abelianDeformationOperator oX θ)).1 +
        (⟪Complex.I • ψ x, φ x⟫_ℂ).re := by
  rw [SeibergWitten.deformationTargetEval_abelianDeformationOperator,
    SeibergWitten.gaugeAdjoint_apply]

omit [T2Space B] [SigmaCompactSpace B] [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The curvature row is the second component of `T θ` minus `q'(ψ, φ)`, when `s` induces the
orientation of the four-manifold. -/
private theorem curvatureRow_eq_deformationTargetEval_snd_sub
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x)
    (ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y) (θ : SmoothForm IB B ℝ 1) (x : B) :
    s.curvatureRow ψ (θ, φ) x =
      (deformationTargetEval oX x (abelianDeformationOperator oX θ)).2 - q'[s, ψ x, φ x] := by
  rw [SeibergWitten.deformationTargetEval_abelianDeformationOperator, curvatureRow_apply, hoX x]

/-- **The path starts at the gauge-fixed linearization**, when `s` induces the orientation of the
four-manifold. -/
theorem complexLinearHomotopy_zero
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x) (ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)
    (p : SmoothForm IB B ℝ 1 × (∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y)) (x : B) :
    s.complexLinearHomotopy hs A' hjo 0 ψ p x = s.gaugeFixedLinearization hs A' ψ p x := by
  rw [complexLinearHomotopy_apply, gaugeFixedLinearization_apply,
    SeibergWitten.abelianDeformationHomotopy_zero,
    gaugeAdjoint_eq_deformationTargetEval_fst_add,
    curvatureRow_eq_deformationTargetEval_snd_sub s hoX, add_zero, one_mul]

omit [T2Space B] [SigmaCompactSpace B] [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)] in
include hjo in
/-- The metric dual intertwines `j₁` with `j`: `(j₁ θ)♯ = j θ♯`. -/
private theorem metricDual_covectorComplexStructure (θ : SmoothForm IB B ℝ 1) (x : B) :
    (j.covectorComplexStructure θ)♯ x = j x (θ♯ x) := by
  let _ := oX.fact_finrank_tangentSpace x
  refine ext_inner_right ℝ fun v ↦ ?_
  have h := AlmostComplexStructure.inner_apply_left (J := j.almostComplexStructureAt x)
    (fun u w ↦ by simpa using hjo.inner_apply_apply x u w) (θ♯ x) v
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
  rw [RoughForm.inner_metricDual, SmoothAlmostComplexStructure.covectorComplexStructure_apply_vec,
    h, RoughForm.inner_metricDual]

/-- **The path ends at a complex-linear operator.** Let `ψ` be a positive spinor with
`c(j v) ψ = i c(v) ψ` for every tangent vector `v` at `x`, such as a real multiple of the canonical
spinor of `j`. Then `L_1(j₁ θ, i φ) = (J_S(f, η), i χ)` at `x` for `(f, η, χ) = L_1(θ, φ)`, where
`j₁` is the complex structure of `j` on one-forms and `J_S` the one on `ℝ ⊕ Λ⁺`
(`TauCeti.SeibergWitten.rescaledDeformationComplexStructure`). -/
theorem complexLinearHomotopy_one_covectorComplexStructure_I_smul
    {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (θ : SmoothForm IB B ℝ 1) {x : B}
    (hψ : ∀ v, s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) (ψ x) =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v (ψ x))
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (φ y)) x) :
    s.complexLinearHomotopy hs A' hjo 1 ψ
        (j.covectorComplexStructure θ, fun y ↦ Complex.I • φ y) x =
      (let L := s.complexLinearHomotopy hs A' hjo 1 ψ (θ, φ) x
       let F := rescaledDeformationComplexStructure (j.almostComplexStructureAt x) (L.1, L.2.1)
       (F.1, F.2, Complex.I • L.2.2)) := by
  let _ := oX.fact_finrank_tangentSpace x
  have hjx (u w : TangentSpace IB x) :
      ⟪j.almostComplexStructureAt x u, j.almostComplexStructureAt x w⟫_ℝ = ⟪u, w⟫_ℝ := by
    simpa using hjo.inner_apply_apply x u w
  have hψ' (v : TangentSpace IB x) := by
    simpa only [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hψ v
  have hω := (real_inner_comm _ _).trans
    (s.inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle_kahlerForm hjx hψ' Fact.out (φ x))
  have hq := s.twoFormEquiv_symm_quadraticTwoFormPolarBundle_I_smul_right hjx hψ' (φ x)
  have hre : (⟪Complex.I • ψ x, Complex.I • φ x⟫_ℂ).re = (⟪φ x, ψ x⟫_ℂ).re := by
    rw [inner_smul_left, inner_smul_right, ← inner_conj_symm (ψ x) (φ x)]
    simp [-inner_conj_symm, ← mul_assoc]
  simp only [complexLinearHomotopy_apply,
    SeibergWitten.deformationTargetEval_abelianDeformationHomotopy_one,
    SeibergWitten.rescaledDeformationComplexStructure_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [hre, inner_sub_right, hω]
    ring
  · dsimp only
    rw [hq, map_sub]
    module
  · dsimp only
    rw [diracRow_apply, diracRow_apply, s.halfSpinorDiracOperator_complex_smul hs A' _ _ _ _ hφ]
    dsimp only
    rw [metricDual_covectorComplexStructure hjo, hψ, smul_add, smul_comm]

/-- If two pairs `β` and `β₀` differ by at most `C |t| n` and `t ∈ [0, 1]`, then the squares of the
components of the difference add up to at most `2 C² n²`. -/
private theorem sq_fst_add_norm_snd_sq_le {G : Type*} [SeminormedAddCommGroup G] {β : ℝ × G}
    {C t n : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : ‖β‖ ≤ C * |t| * n) :
    β.1 ^ 2 + ‖β.2‖ ^ 2 ≤ 2 * C ^ 2 * n ^ 2 := by
  have h₁ : β.1 ^ 2 ≤ ‖β‖ ^ 2 := by
    rw [← sq_abs β.1, ← Real.norm_eq_abs]
    gcongr
    exact norm_fst_le β
  have h₂ : ‖β.2‖ ^ 2 ≤ ‖β‖ ^ 2 := by
    gcongr
    exact norm_snd_le β
  have h₃ : ‖β‖ ^ 2 ≤ C ^ 2 * n ^ 2 := calc
    ‖β‖ ^ 2 ≤ (C * |t| * n) ^ 2 := by gcongr
    _ = t ^ 2 * (C ^ 2 * n ^ 2) := by rw [mul_pow, mul_pow, sq_abs]; ring
    _ ≤ 1 * (C ^ 2 * n ^ 2) := by
      gcongr
      exact pow_le_one₀ ht.1 ht.2
    _ = C ^ 2 * n ^ 2 := one_mul _
  linarith

/-- The algebra of `sq_add_norm_sq_add_norm_sq_le_of_complexLinearHomotopy_eq_zero`. -/
private theorem sq_add_norm_sq_le_of_eq_zero {G H : Type*} [SeminormedAddCommGroup G]
    [SeminormedAddCommGroup H] {β β₀ : ℝ × G} {C n m t a : ℝ} {q : G}
    (h₁ : β.1 + (1 + t) * a = 0) (h₂ : β.2 - q = 0)
    (hle : (β - β₀).1 ^ 2 + ‖(β - β₀).2‖ ^ 2 ≤ 2 * C ^ 2 * n ^ 2) :
    (β₀.1 + a + t * a) ^ 2 + ‖β₀.2 - q‖ ^ 2 + ‖(0 : H)‖ ^ 2 ≤
      2 * C ^ 2 * (n ^ 2 + m ^ 2) := by
  rw [Prod.fst_sub, Prod.snd_sub, sub_eq_zero.1 h₂, norm_sub_rev] at hle
  rw [norm_zero, show β₀.1 + a + t * a = -(β.1 - β₀.1) by linear_combination h₁, neg_sq]
  nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg m)]

/-- Where `L_t(θ, φ)` vanishes, `t ∈ [0, 1]`, the rows of the linearization cancel `T θ - T_t θ` and
`t Re⟪i ψ, φ⟫`, so they are bounded by `θ`. -/
private theorem sq_add_norm_sq_add_norm_sq_le_of_complexLinearHomotopy_eq_zero
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x)
    {t C : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {ψ φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    {θ : SmoothForm IB B ℝ 1} {x : B}
    (hC : ‖deformationTargetEval oX x
      (abelianDeformationHomotopy oX j hjo t θ - abelianDeformationOperator oX θ)‖ ≤
        C * |t| * ‖θ♯ x‖)
    (h : s.complexLinearHomotopy hs A' hjo t ψ (θ, φ) x = 0) :
    (SeibergWitten.gaugeAdjoint IB ψ (θ♯, φ) x + t * (⟪Complex.I • ψ x, φ x⟫_ℂ).re) ^ 2 +
        ‖s.curvatureRow ψ (θ, φ) x‖ ^ 2 + ‖s.diracRow hs A' ψ (θ, φ) x‖ ^ 2 ≤
      2 * C ^ 2 * (‖θ♯ x‖ ^ 2 + ‖φ x‖ ^ 2) := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
  rw [map_sub] at hC
  rw [show s.diracRow hs A' ψ (θ, φ) x = 0 from h₃, gaugeAdjoint_eq_deformationTargetEval_fst_add,
    s.curvatureRow_eq_deformationTargetEval_snd_sub hoX]
  exact sq_add_norm_sq_le_of_eq_zero h₁ h₂ (sq_fst_add_norm_snd_sq_le ht hC)

variable [IB.Boundaryless] [CompactSpace B]

/-- **Injectivity along the path, uniformly in `t`.** Let `u` be a nowhere-vanishing smooth positive
spinor on a closed almost Hermitian four-manifold. For every sufficiently large `r` and every
`t ∈ [0, 1]`, a smooth variation `(θ, φ)` with `L_t(θ, φ) = 0` at `(A, √r u)` is zero. The threshold
for `r` does not depend on `t`. -/
theorem exists_forall_eq_zero_of_complexLinearHomotopy_sqrt_smul_eq_zero
    (hoX : ∀ x, s.fiberOrientation (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A')
    {u : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y} (hu : Smooth⁺ u) (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (θ : SmoothForm IB B ℝ 1)
      (φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y), (Smooth⁺ φ) →
      (∀ x, s.complexLinearHomotopy hs A' hjo t (√r • u) (θ, φ) x = 0) → θ = 0 ∧ φ = 0 := by
  obtain ⟨C, hC⟩ :=
    SeibergWitten.exists_forall_norm_abelianDeformationHomotopy_sub_le (I := IB) oX j hjo
  obtain ⟨R, hR⟩ := s.exists_forall_eq_zero_of_sq_add_norm_sq_add_norm_sq_le_mul hs h₂ hA' hu hu₀
    (2 * C ^ 2)
  exact ⟨R, fun r hr t ht θ φ hφ h ↦ hR r hr t ht.1 θ φ hφ fun x ↦
    s.sq_add_norm_sq_add_norm_sq_le_of_complexLinearHomotopy_eq_zero hs hjo hoX ht (hC t θ x)
      (h x)⟩

end TauCeti.SpinCStructure
