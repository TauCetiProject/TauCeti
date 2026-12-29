/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.MonopoleMap.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Elliptic

/-!
# Charge conjugation of the gauge-fixed linearized Seiberg–Witten equations

Let `s` be a smooth `Spinᶜ` structure on a Riemannian four-manifold `B`, with charge conjugate `s'`,
let `A` be a connection on its determinant circle bundle, with conjugate `Ā`, and let `ψ` be a
smooth positive spinor. Charge conjugation of spinors `Θ` is conjugate linear, and `κ` identifies
the self-dual two-forms of `s` with those of `s'`. A variation `(θ, φ)` of `(A, ψ)`, for the
connections `A + i θ`, has the charge conjugate `(-θ, Θ φ)`, a variation of `(Ā, Θ ψ)`. This file
proves that the gauge-fixed linearizations

`ℒ(θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`) at `(A, ψ)` and at `(Ā, Θ ψ)` correspond:

`ℒ'(-θ, Θ φ) = (-f, -κ ω, Θ χ)`, where `(f, ω, χ) = ℒ(θ, φ)`

(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection_chargeConj`). The rows change sign for
different reasons. In the gauge row and in the curvature row the operator `(2 div, d⁺)` is odd in
`θ`, and `Re⟪i ψ, φ⟫` and `q'(ψ, φ)` change sign because `Θ` is conjugate linear. In the Dirac row
`D_A⁺` commutes with `Θ`, and `(i / 2) c(θ♯) ψ` keeps its sign because both `i` and `θ` change
theirs.

Scaling the spinor `ψ` to zero joins `ℒ` to the direct sum of `T = (2 div, d⁺)` and `D_A⁺`. Since
`Θ` is real linear, the relation holds along the whole path, so that the determinant lines at its
two ends can be compared.

## Main definitions

* `TauCeti.SpinCStructure.abelianDeformationTargetChargeConjEquiv`: the isomorphism
  `(f, ω) ↦ (f, κ ω)` of the sections of `ℝ ⊕ Λ⁺_s` and `ℝ ⊕ Λ⁺_{s'}`, the targets of the abelian
  deformation operators.
* `TauCeti.SpinCStructure.variationChargeConjEquiv`: charge conjugation `(θ, φ) ↦ (-θ, Θ φ)` of
  variations.
* `TauCeti.SpinCStructure.gaugeFixedTargetChargeConjEquiv`: the isomorphism
  `(f, ω, χ) ↦ (-f, -κ ω, Θ χ)` of the values.

## Main results

* `TauCeti.SpinCStructure.abelianDeformationSection_chargeConj`: the abelian deformation operators
  of `s` and `s'` agree through `κ`.
* `TauCeti.SpinCStructure.gaugeFixedPotentialSection_chargeConj`: the relation for the terms of
  order zero.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationSection_chargeConj`: the relation for the
  gauge-fixed linearizations.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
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
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_linearizationChargeConjModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S'⁺" => o.HalfSpinModel hQ b ρ' hρ' 1
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The bundle of one-forms `Λ¹ T*B`. -/
local notation "Λ¹B" => fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x

/-! ### The isomorphisms of sections -/

variable (o hQ b) in
/-- The isomorphism `(f, ω) ↦ (f, κ ω)` of the smooth sections of `ℝ ⊕ Λ⁺_s` and of
`ℝ ⊕ Λ⁺_{s'}`, for the charge conjugate `s'` of `s`. -/
def abelianDeformationTargetChargeConjEquiv :
    Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯ ≃ₗ[C^∞⟮IB, B; ℝ⟯]
      Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.chargeConj.selfDualTwoFormBundle o hQ b⟯ :=
  ContMDiffSection.prodCongr (.refl _ _) (s.selfDualChargeConjSectionLinearEquiv o hQ b)

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The isomorphism `(f, ω) ↦ (f, κ ω)` is the direct sum of the identity on functions and of the
identification `κ` of smooth self-dual two-forms. -/
theorem abelianDeformationTargetChargeConjEquiv_def :
    s.abelianDeformationTargetChargeConjEquiv o hQ b =
      ContMDiffSection.prodCongr (.refl _ _) (s.selfDualChargeConjSectionLinearEquiv o hQ b) :=
  (rfl)

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The value of `(f, ω) ↦ (f, κ ω)` at a point. -/
@[simp]
theorem abelianDeformationTargetChargeConjEquiv_apply
    (u : Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯) (x : B) :
    s.abelianDeformationTargetChargeConjEquiv o hQ b u x =
      ((u x).1, s.selfDualTwoFormBundleChargeConjEquiv o hQ b x (u x).2) := by
  simp [abelianDeformationTargetChargeConjEquiv]

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The value of the inverse `(f, ω) ↦ (f, κ⁻¹ ω)` at a point. -/
@[simp]
theorem abelianDeformationTargetChargeConjEquiv_symm_apply
    (u : Cₛ^∞⟮IB; ℝ × Λ⁺, Trivial B ℝ ×ᵇ s.chargeConj.selfDualTwoFormBundle o hQ b⟯) (x : B) :
    (s.abelianDeformationTargetChargeConjEquiv o hQ b).symm u x =
      ((u x).1, (s.selfDualTwoFormBundleChargeConjEquiv o hQ b x).symm (u x).2) := by
  simp [abelianDeformationTargetChargeConjEquiv]

/-- **Charge conjugation of variations** `(θ, φ) ↦ (-θ, Θ φ)`, where `θ` is the variation of the
coordinate of the connections `A + i θ`. -/
def variationChargeConjEquiv :
    Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S⁺, Λ¹B ×ᵇ s.halfSpinorBundle o hQ b ρ hρ 1⟯
      ≃ₗ[C^∞⟮IB, B; ℝ⟯]
    Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S'⁺, Λ¹B ×ᵇ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' 1⟯ :=
  ContMDiffSection.prodCongr (.neg _)
    (s.halfSpinorSectionChargeConjLinearEquiv IB hρ hρ' j hj (map_one _))

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- Charge conjugation of variations is the direct sum of `-1` on one-forms and of charge
conjugation `Θ` of spinors. -/
theorem variationChargeConjEquiv_def :
    s.variationChargeConjEquiv (o := o) (hQ := hQ) (b := b) (hρ := hρ) (hρ' := hρ')
        (IB := IB) j hj =
      ContMDiffSection.prodCongr (.neg _)
        (s.halfSpinorSectionChargeConjLinearEquiv IB hρ hρ' j hj (map_one _)) :=
  (rfl)

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The value of the charge conjugate `(-θ, Θ φ)` of a variation at a point. -/
@[simp]
theorem variationChargeConjEquiv_apply
    (σ : Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S⁺, Λ¹B ×ᵇ s.halfSpinorBundle o hQ b ρ hρ 1⟯) (x : B) :
    s.variationChargeConjEquiv (hρ' := hρ') j hj σ x =
      (-(σ x).1, s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) x (σ x).2) := by
  simp [variationChargeConjEquiv]

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The value of the inverse `(θ, φ) ↦ (-θ, Θ⁻¹ φ)` of charge conjugation of variations at a
point. -/
@[simp]
theorem variationChargeConjEquiv_symm_apply
    (σ : Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S'⁺,
      Λ¹B ×ᵇ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' 1⟯) (x : B) :
    (s.variationChargeConjEquiv (hρ := hρ) j hj).symm σ x =
      (-(σ x).1,
        (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) x).symm (σ x).2) := by
  simp [variationChargeConjEquiv]

/-- **Charge conjugation of the values of the gauge-fixed linearization**:
`(f, ω, χ) ↦ (-f, -κ ω, Θ χ)`. -/
def gaugeFixedTargetChargeConjEquiv :
    Cₛ^∞⟮IB; (ℝ × Λ⁺) × o.HalfSpinModel hQ b ρ hρ (-1), s.gaugeFixedTargetBundle o hQ b ρ hρ⟯
      ≃ₗ[C^∞⟮IB, B; ℝ⟯]
    Cₛ^∞⟮IB; (ℝ × Λ⁺) × o.HalfSpinModel hQ b ρ' hρ' (-1),
      s.chargeConj.gaugeFixedTargetBundle o hQ b ρ' hρ'⟯ :=
  ContMDiffSection.prodCongr ((s.abelianDeformationTargetChargeConjEquiv o hQ b).trans (.neg _))
    (s.halfSpinorSectionChargeConjLinearEquiv IB hρ hρ' j hj (by simp))

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- Charge conjugation of the values of the gauge-fixed linearization is the direct sum of
`(f, ω) ↦ -(f, κ ω)` and of charge conjugation `Θ` of negative spinors. -/
theorem gaugeFixedTargetChargeConjEquiv_def :
    s.gaugeFixedTargetChargeConjEquiv (o := o) (hQ := hQ) (b := b) (hρ := hρ) (hρ' := hρ')
        (IB := IB) j hj =
      ContMDiffSection.prodCongr ((s.abelianDeformationTargetChargeConjEquiv o hQ b).trans (.neg _))
        (s.halfSpinorSectionChargeConjLinearEquiv IB hρ hρ' j hj (by simp)) :=
  (rfl)

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The value of `(-f, -κ ω, Θ χ)` at a point. -/
@[simp]
theorem gaugeFixedTargetChargeConjEquiv_apply
    (w : Cₛ^∞⟮IB; (ℝ × Λ⁺) × o.HalfSpinModel hQ b ρ hρ (-1),
      s.gaugeFixedTargetBundle o hQ b ρ hρ⟯) (x : B) :
    s.gaugeFixedTargetChargeConjEquiv (hρ' := hρ') j hj w x =
      ((-(w x).1.1, -s.selfDualTwoFormBundleChargeConjEquiv o hQ b x (w x).1.2),
        s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (by simp) x (w x).2) := by
  simp [gaugeFixedTargetChargeConjEquiv]

omit [FiniteDimensional ℝ EB] [T2Space B] in
/-- The value of the inverse `(f, ω, χ) ↦ (-f, -κ⁻¹ ω, Θ⁻¹ χ)` at a point. -/
@[simp]
theorem gaugeFixedTargetChargeConjEquiv_symm_apply
    (w : Cₛ^∞⟮IB; (ℝ × Λ⁺) × o.HalfSpinModel hQ b ρ' hρ' (-1),
      s.chargeConj.gaugeFixedTargetBundle o hQ b ρ' hρ'⟯) (x : B) :
    (s.gaugeFixedTargetChargeConjEquiv (hρ := hρ) j hj).symm w x =
      ((-(w x).1.1, -(s.selfDualTwoFormBundleChargeConjEquiv o hQ b x).symm (w x).1.2),
        (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (by simp) x).symm (w x).2) := by
  simp [gaugeFixedTargetChargeConjEquiv]

/-! ### The intertwining relations -/

variable [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearizationChargeConj (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
      finrank_euclideanSpace_fin)⟩

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceLinearizationChargeConj :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

omit [T2Space B] in
/-- **The abelian deformation operator of the charge conjugate** is that of `s`, through the
identification of the self-dual two-forms: `T_{s'} θ = (2 div θ♯, κ d⁺θ)`. -/
theorem abelianDeformationSection_chargeConj
    (θ : Cₛ^∞⟮IB; EB [⋀^Fin 1]→L[ℝ] ℝ, Λ¹B⟯) :
    s.chargeConj.abelianDeformationSection o hQ b
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) θ =
      s.abelianDeformationTargetChargeConjEquiv o hQ b
        (s.abelianDeformationSection o hQ b hs θ) := by
  ext x : 1
  simp only [abelianDeformationTargetChargeConjEquiv_apply, abelianDeformationSection_apply,
    selfDualDerivSection_apply, selfDualPartSection_apply, selfDualPartForm_chargeConj]

variable [ContMDiffFiberBundle ∞ SpinC s.P IB IC]

/-- **Charge conjugation of the zeroth-order part** of the gauge-fixed linearization. -/
theorem gaugeFixedPotentialSection_chargeConj
    (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (σ : Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S⁺, Λ¹B ×ᵇ s.halfSpinorBundle o hQ b ρ hρ 1⟯) :
    s.chargeConj.gaugeFixedPotentialSection (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _) ψ)
        (s.variationChargeConjEquiv j hj σ) =
      s.gaugeFixedTargetChargeConjEquiv j hj (s.gaugeFixedPotentialSection hs ψ σ) := by
  ext x : 1
  have hc (v : TangentSpace IB x) :=
    cliffordMul_halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) s
      (δ := -1) (δ' := -1) rfl rfl v (ψ x)
  rw [gaugeFixedPotentialSection_apply, gaugeFixedTargetChargeConjEquiv_apply,
    gaugeFixedPotentialSection_apply, variationChargeConjEquiv_apply,
    halfSpinorSectionChargeConjEquiv_apply]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · have h : Complex.I • s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) x (ψ x) =
        -s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) x (Complex.I • ψ x) := by
      simp [map_smulₛₗ]
    dsimp only
    rw [h, inner_neg_left, Complex.neg_re]
    exact congrArg _ (LinearIsometryEquiv.re_inner_map_map (𝕜 := ℂ) (𝕜₂ := ℂ) _ _ _)
  · simp
  · simp [map_smulₛₗ, neg_div, Complex.conj_ofNat, hc]

variable [SigmaCompactSpace B]
  {A : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

/-- **Charge conjugation of the gauge-fixed linearization.** The gauge-fixed linearization of the
Seiberg–Witten equations of the charge conjugate at `(Ā, Θ ψ)`, applied to `(-θ, Θ φ)`, is
`(-f, -κ ω, Θ χ)`, where `(f, ω, χ)` is the gauge-fixed linearization of those of `s` at `(A, ψ)`,
applied to `(θ, φ)`. -/
theorem gaugeFixedLinearizationSection_chargeConj (hA : IsConnectionForm A)
    (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (σ : Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S⁺, Λ¹B ×ᵇ s.halfSpinorBundle o hQ b ρ hρ 1⟯) :
    s.chargeConj.gaugeFixedLinearizationSection (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (s.isConnectionForm_conjDetConnection hA)
        (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _) ψ)
        (s.variationChargeConjEquiv j hj σ) =
      s.gaugeFixedTargetChargeConjEquiv j hj (s.gaugeFixedLinearizationSection hs hA ψ σ) := by
  rw [gaugeFixedLinearizationSection_def, gaugeFixedLinearizationSection_def, LinearMap.add_apply,
    LinearMap.add_apply, map_add, s.gaugeFixedPotentialSection_chargeConj j hj hs]
  congr 1
  refine ContMDiffSection.prod_ext (𝕜' := ℝ) ?_ ?_
  · simp [variationChargeConjEquiv, gaugeFixedTargetChargeConjEquiv,
      s.abelianDeformationSection_chargeConj hs]
  · simp only [variationChargeConjEquiv, gaugeFixedTargetChargeConjEquiv,
      ContMDiffSection.sndLinearMap_blockLinearMap, ContMDiffSection.sndLinearMap_prodCongr,
      LinearMap.zero_apply, zero_add, halfSpinorSectionChargeConjLinearEquiv_apply]
    exact s.halfSpinorDiracSection_chargeConj_conjDetConnection hs _ (map_one _) rfl rfl _ hA _

end TauCeti.SpinCStructure
