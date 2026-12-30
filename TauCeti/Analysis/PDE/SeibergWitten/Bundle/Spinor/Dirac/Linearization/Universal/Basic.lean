/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Elliptic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Universal.Annihilator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothHalfSpinor.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Surjective
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.Stabilization
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# The universal linearization of the Seiberg–Witten equations

On a closed Riemannian four-manifold with a `Spinᶜ` structure let `A` be a connection on the
determinant circle bundle and `ψ` a smooth positive spinor. The perturbed equations
`D_A⁺ ψ = 0`, `F_A⁺ - q(ψ) = h` depend on a self-dual two-form `h`. Letting `h` vary as well gives
the universal linearization

`((θ, φ), h) ↦ (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ) - h, D_A⁺ φ + (i / 2) c(θ♯) ψ)`,

which is the elliptic gauge-fixed linearization `ℒ` with the additional directions `(0, -h, 0)`. The
question is whether these directions eliminate the cokernel of `ℒ`.

At an irreducible solution, that is, for `D_A⁺ ψ = 0` and `ψ` not identically zero on a connected
manifold, the operator is onto on smooth sections exactly when no nonzero smooth solution `χ` of
`D_A⁻ χ = 0` vanishes wherever `ψ` does not
(`TauCeti.SpinCStructure.surjective_universalLinearizationSection_iff`). This holds if `ψ` is
nonzero on a dense set. Both conditions follow from unique continuation for the Dirac operator,
which this file neither proves nor assumes.

When the operator is onto, finitely many smooth perturbations suffice, and the same ones serve for
every Sobolev order. As an operator `H^(t + 1) × H^q → H^t`, for `t ≤ q`, it has a bounded right
inverse, and the projection from its kernel to the perturbations is Fredholm with the index of `ℒ`.
This is the linear input of the Sard–Smale argument for generic perturbations.

## Main definitions

* `TauCeti.SpinCStructure.perturbationSection`: the operator `h ↦ (0, -h, 0)`.
* `TauCeti.SpinCStructure.universalLinearizationSection`: the universal linearization on smooth
  sections.

## Main results

* `TauCeti.SpinCStructure.forall_integral_inner_universalLinearizationSection_eq_zero_iff`: the
  smooth `L²`-annihilator at an irreducible solution.
* `TauCeti.SpinCStructure.surjective_universalLinearizationSection_iff` and
  `TauCeti.SpinCStructure.surjective_universalLinearizationSection_of_dense`: surjectivity on smooth
  sections.
* `TauCeti.SpinCStructure.exists_forall_isCompl_range_sobolev_gaugeFixedLinearizationSection`:
  finitely many smooth perturbations eliminate the cokernel in every Sobolev order.
* `TauCeti.SpinCStructure.surjective_sobolev_universalLinearizationSection_iff` and
  `TauCeti.SpinCStructure.hasRightInverse_sobolev_universalLinearizationSection`: surjectivity and
  the bounded right inverse on Sobolev spaces.
* `TauCeti.SpinCStructure.isFredholm_and_index_parameterProj_universalLinearizationSection`: the
  projection to the perturbations is Fredholm of the index of `ℒ`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6
  (transversality for generic perturbations of the curvature equation).
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832, Proposition 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup MeasureTheory
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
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
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_universalLinearizationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S⁻" => o.HalfSpinModel hQ b ρ hρ (-1)
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; S⁺, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth variations `(θ, φ)`, as sections of `Λ¹ T*X ⊕ W⁺`. -/
local notation "Γ(Λ¹⊕W⁺)" => Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × S⁺,
  (fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×ᵇ
    SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The one-form of a variation. -/
local notation "θ[" σ "]" => SmoothBundleForm.ofContMDiffSection
  (ContMDiffSection.fstLinearMap ℝ I₀ (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
    (fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x)
    (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ)

/-- The smooth sections of `W⁻`. -/
local notation "Γ(W⁻)" => Cₛ^∞⟮I₀; S⁻, SpinCStructure.halfSpinorBundle o hQ b ρ hρ (-1) s⟯

/-- The smooth self-dual two-forms, as sections of `Λ⁺_s`. -/
local notation "Γ(Λ⁺)" => Cₛ^∞⟮I₀; Λ⁺, SpinCStructure.selfDualTwoFormBundle o hQ b s⟯

/-- The smooth sections of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. -/
local notation "Γ(ℝ⊕Λ⁺⊕W⁻)" => Cₛ^∞⟮I₀; (ℝ × Λ⁺) × S⁻,
  SpinCStructure.gaugeFixedTargetBundle o hQ b ρ hρ s⟯

/-! ### The derivative in the perturbation -/

variable (o hQ b ρ hρ) in
/-- **The derivative of the Seiberg–Witten equations in the perturbation**: the operator
`h ↦ (0, -h, 0)` from the smooth self-dual two-forms to the smooth sections of
`(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. -/
def perturbationSection : Γ(Λ⁺) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  -(ContMDiffSection.inlLinearMap ℝ I₀ (ℝ × Λ⁺) S⁻ ∞
      (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1)) ∘ₗ
    ContMDiffSection.inrLinearMap ℝ I₀ ℝ Λ⁺ ∞ (Trivial X ℝ) (s.selfDualTwoFormBundle o hQ b))

@[simp]
theorem perturbationSection_apply (h : Γ(Λ⁺)) (x : X) :
    s.perturbationSection o hQ b ρ hρ h x = ((0, -h x), 0) := by
  rw [perturbationSection, LinearMap.neg_apply, LinearMap.comp_apply, ContMDiffSection.coe_neg,
    Pi.neg_apply, ContMDiffSection.inlLinearMap_apply, ContMDiffSection.inrLinearMap_apply]
  exact Prod.ext (Prod.ext neg_zero rfl) neg_zero

/-- The derivative in the perturbation is linear over the smooth functions. -/
theorem perturbationSection_mem_differentialOperators_zero :
    s.perturbationSection o hQ b ρ hρ ∈
      differentialOperators ℝ C^∞⟮I₀, X; ℝ⟯ Γ(Λ⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 :=
  neg_mem (comp_mem_differentialOperators (m := 0) (k := 0)
    ContMDiffSection.inlLinearMap_mem_differentialOperators_zero
    ContMDiffSection.inrLinearMap_mem_differentialOperators_zero)

variable [T2Space X] [CompactSpace X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceUniversalLinearization :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceUniversalLinearization :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceUniversalLinearization (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

/-- The chiral Dirac operator `D_A⁺ : Γ(W⁺) → Γ(W⁻)`, over the Levi-Civita connection. -/
local notation "D⁺" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A'
  (leviCivitaConnection I₀ X) (Eq.refl (-(1 : ℂ))) (isMetricCompatible_leviCivitaConnection I₀)

/-- The chiral Dirac operator `D_A⁻ : Γ(W⁻) → Γ(W⁺)`, over the Levi-Civita connection. -/
local notation "D⁻" => SpinCStructure.halfSpinorDiracOperator o hQ b ρ hρ s hs A'
  (leviCivitaConnection I₀ X) (Eq.symm (neg_neg (1 : ℂ)))
    (isMetricCompatible_leviCivitaConnection I₀)

/-! ### The universal linearization -/

/-- **The universal linearization of the Seiberg–Witten equations on smooth sections**, at a
connection `A` on the determinant circle bundle and a smooth positive spinor `ψ`: the operator

`((θ, φ), h) ↦ (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ) - h, D_A⁺ φ + (i / 2) c(θ♯) ψ)`,

in which the perturbation of the curvature equation varies as well, by a smooth self-dual two-form
`h`. -/
def universalLinearizationSection (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) :
    Γ(Λ¹⊕W⁺) × Γ(Λ⁺) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  (s.gaugeFixedLinearizationSection hs hA' ψ).coprod (s.perturbationSection o hQ b ρ hρ)

theorem universalLinearizationSection_def (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) :
    s.universalLinearizationSection hs hA' ψ =
      (s.gaugeFixedLinearizationSection hs hA' ψ).coprod (s.perturbationSection o hQ b ρ hρ) :=
  (rfl)

@[simp]
theorem universalLinearizationSection_apply (hA' : IsConnectionForm A') (ψ : Γ(W⁺))
    (p : Γ(Λ¹⊕W⁺) × Γ(Λ⁺)) :
    s.universalLinearizationSection hs hA' ψ p =
      s.gaugeFixedLinearizationSection hs hA' ψ p.1 + s.perturbationSection o hQ b ρ hρ p.2 :=
  (rfl)

/-! ### The annihilator -/

section Annihilator

variable [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The pairing of the universal linearization with a section whose two-form component vanishes at
`x` involves only the gauge row and the Dirac row. -/
private theorem pairing_universalLinearizationSection_of_eq_zero (hA' : IsConnectionForm A')
    (ψ : Γ(W⁺)) {w : Γ(ℝ⊕Λ⁺⊕W⁻)} {x : X} (hw : (w x).1.2 = 0) (σ : Γ(Λ¹⊕W⁺)) (h : Γ(Λ⁺)) :
    (w x).1.1 * (s.universalLinearizationSection hs hA' ψ (σ, h) x).1.1 +
        ⟪(w x).1.2, (s.universalLinearizationSection hs hA' ψ (σ, h) x).1.2⟫_ℝ +
          (⟪(w x).2, (s.universalLinearizationSection hs hA' ψ (σ, h) x).2⟫_ℂ).re =
      (w x).1.1 *
          SeibergWitten.gaugeAdjoint I₀ ψ (RoughForm.metricDual θ[σ].val, fun y ↦ (σ y).2) x +
        (⟪(w x).2, s.diracRow hs A' ψ (θ[σ], fun y ↦ (σ y).2) x⟫_ℂ).re := by
  have hrow := s.gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization hs hA' ψ σ x
  simp only [gaugeFixedLinearization_apply, Prod.mk.injEq] at hrow
  simp only [universalLinearizationSection_apply, ContMDiffSection.coe_add, Pi.add_apply,
    perturbationSection_apply, ← hrow.1, ← hrow.2.2, Prod.fst_add, Prod.snd_add, add_zero,
    hw, inner_zero_left]

/-- The two-form component of an annihilator vanishes: test on the perturbations. -/
private theorem snd_fst_eq_zero_of_forall_integral_eq_zero (hA' : IsConnectionForm A') (ψ : Γ(W⁺))
    (w : Γ(ℝ⊕Λ⁺⊕W⁻))
    (H : ∀ p, ∫ x, ((w x).1.1 * (s.universalLinearizationSection hs hA' ψ p x).1.1 +
      ⟪(w x).1.2, (s.universalLinearizationSection hs hA' ψ p x).1.2⟫_ℝ +
        (⟪(w x).2, (s.universalLinearizationSection hs hA' ψ p x).2⟫_ℂ).re)
          ∂riemannianVolume I₀ X = 0) (x : X) : (w x).1.2 = 0 := by
  let β := ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _
    (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ w)
  have hβ (x : X) : β x = (w x).1.2 := by
    simp only [β, ContMDiffSection.fstLinearMap_apply, ContMDiffSection.sndLinearMap_apply]
  have hp (x : X) : s.universalLinearizationSection hs hA' ψ (0, -β) x = ((0, β x), 0) := by
    have h : s.universalLinearizationSection hs hA' ψ (0, -β) =
        s.perturbationSection o hQ b ρ hρ (-β) := by
      rw [universalLinearizationSection_def]
      exact LinearMap.congr_fun (LinearMap.coprod_inr
        (s.gaugeFixedLinearizationSection hs hA' ψ) (s.perturbationSection o hQ b ρ hρ)) (-β)
    rw [h, perturbationSection_apply, ContMDiffSection.coe_neg, Pi.neg_apply, neg_neg]
  have h0 : ∫ x, ⟪β x, β x⟫_ℝ ∂riemannianVolume I₀ X = 0 := by
    rw [← H (0, -β)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    simp only [hp, hβ, mul_zero, inner_zero_right, Complex.zero_re, zero_add, add_zero]
  have : IsContinuousRiemannianBundle Λ⁺ (s.selfDualTwoFormBundle o hQ b) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)
  have := isOpenPosMeasure_riemannianVolume (I := I₀) (M := X)
  rw [← hβ, ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero
    (F := Λ⁺) (V := s.selfDualTwoFormBundle o hQ b) (s := β) β.isClosed_tsupport.isCompact h0,
    ContMDiffSection.coe_zero, Pi.zero_apply]

/-- **The smooth annihilator of the universal linearization at an irreducible solution.** On a
closed connected four-manifold let `ψ` be a smooth positive spinor with `D_A⁺ ψ = 0` which does not
vanish identically. A smooth section `(f, β, χ)` of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻` is `L²`-orthogonal to the
range of the universal linearization at `(A, ψ)` exactly when `f = 0`, `β = 0`, `D_A⁻ χ = 0` and
`χ` vanishes at every point where `ψ` does not. -/
theorem forall_integral_inner_universalLinearizationSection_eq_zero_iff [PreconnectedSpace X]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A') {ψ : Γ(W⁺)}
    (hψ₀ : ψ ≠ 0) (hDψ : ∀ x, (D⁺) ψ x = 0) (w : Γ(ℝ⊕Λ⁺⊕W⁻)) :
    (∀ p, ∫ x, ((w x).1.1 * (s.universalLinearizationSection hs hA' ψ p x).1.1 +
      ⟪(w x).1.2, (s.universalLinearizationSection hs hA' ψ p x).1.2⟫_ℝ +
        (⟪(w x).2, (s.universalLinearizationSection hs hA' ψ p x).2⟫_ℂ).re)
          ∂riemannianVolume I₀ X = 0) ↔
      (∀ x, (w x).1 = 0) ∧ (∀ x, (D⁻) (fun y ↦ (w y).2) x = 0) ∧ ∀ x, ψ x ≠ 0 → (w x).2 = 0 := by
  let f := ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
    (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ w)
  have hf : ⇑f = fun x ↦ (w x).1.1 := funext fun x ↦ by
    simp only [f, ContMDiffSection.fstLinearMap_apply]
  have hf' : ContMDiff I₀ 𝓘(ℝ) ∞ fun x ↦ (w x).1.1 :=
    hf ▸ (Bundle.Trivial.contMDiff_mk_iff.1 f.contMDiff).2
  have key := s.forall_integral_gaugeRow_add_diracRow_eq_zero_iff hs h₂ hA' ψ.contMDiff
    (by simpa [ContMDiffSection.ext_iff] using hψ₀) hDψ hf'
    (χ := fun x ↦ (w x).2) (Bundle.Prod.contMDiff_snd.comp w.contMDiff)
  constructor
  · intro H
    have hβ := s.snd_fst_eq_zero_of_forall_integral_eq_zero hs hA' ψ w H
    obtain ⟨hf₀, hχ⟩ := key.1 fun θ φ hφ ↦ by
      obtain ⟨σ, hθ, hσ⟩ := s.exists_variation_eq (ρ := ρ) (hρ := hρ) θ ⟨φ, hφ⟩
      rw [← H (σ, 0)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have h := s.pairing_universalLinearizationSection_of_eq_zero hs hA' ψ (hβ x) σ 0
      rw [hθ, show (fun y ↦ (σ y).2) = φ from hσ] at h
      exact h.symm
    exact ⟨fun x ↦ Prod.ext (congrFun hf₀ x) (hβ x), hχ⟩
  · rintro ⟨hw, hχ⟩ ⟨σ, h⟩
    rw [← key.2 ⟨funext fun x ↦ congrArg Prod.fst (hw x), hχ⟩ θ[σ] (fun y ↦ (σ y).2)
      (Bundle.Prod.contMDiff_snd.comp σ.contMDiff)]
    exact integral_congr_ae (.of_forall fun x ↦
      s.pairing_universalLinearizationSection_of_eq_zero hs hA' ψ (congrArg Prod.snd (hw x)) σ h)

end Annihilator

/-! ### Surjectivity on smooth sections -/

/-- **Surjectivity of the universal linearization on smooth sections.** On a closed connected
four-manifold let `ψ` be a smooth positive spinor with `D_A⁺ ψ = 0` which does not vanish
identically. The universal linearization at `(A, ψ)` is onto exactly when the only smooth solution
`χ` of `D_A⁻ χ = 0` which vanishes at every point where `ψ` does not is `χ = 0`. -/
theorem surjective_universalLinearizationSection_iff [PreconnectedSpace X]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A') {ψ : Γ(W⁺)}
    (hψ₀ : ψ ≠ 0) (hDψ : ∀ x, (D⁺) ψ x = 0) :
    Function.Surjective (s.universalLinearizationSection hs hA' ψ) ↔
      ∀ χ : Γ(W⁻), (∀ x, (D⁻) χ x = 0) → (∀ x, ψ x ≠ 0 → χ x = 0) → χ = 0 := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let : InnerProductSpace ℝ S⁻ := InnerProductSpace.complexToReal
  let g := ((Bundle.Trivial.contMDiffRiemannianMetric I₀ ∞ X ℝ).prod
    (ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ Λ⁺ (s.selfDualTwoFormBundle o hQ b))).prod
      (ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ S⁻ (s.halfSpinorBundle o hQ b ρ hρ (-1)))
  have hg (u w : Γ(ℝ⊕Λ⁺⊕W⁻)) (x : X) : g.inner x (u x) (w x) =
      (w x).1.1 * (u x).1.1 + ⟪(w x).1.2, (u x).1.2⟫_ℝ + (⟪(w x).2, (u x).2⟫_ℂ).re := by
    simp only [g, ContMDiffRiemannianMetric.prod_inner,
      Bundle.Trivial.contMDiffRiemannianMetric_inner_apply,
      ContMDiffRiemannianMetric.ofInnerProductSpace_inner]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (real_inner_comm _ _))
      ((inner_real_eq_re_inner ℂ _ _).trans (inner_re_symm (𝕜 := ℂ) _ _))
  have hrange : LinearMap.range (s.gaugeFixedLinearizationSection hs hA' ψ) ≤
      LinearMap.range (s.universalLinearizationSection hs hA' ψ) := by
    rw [universalLinearizationSection_def, LinearMap.range_coprod]
    exact le_sup_left
  rw [← LinearMap.range_eq_top, (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).eq_top_iff_forall_integral_inner_eq_zero hasSmoothPositiveDensity_riemannianVolume _ g hrange]
  have hann (w : Γ(ℝ⊕Λ⁺⊕W⁻)) :
      (∀ u ∈ LinearMap.range (s.universalLinearizationSection hs hA' ψ),
        ∫ x, g.inner x (u x) (w x) ∂riemannianVolume I₀ X = 0) ↔
      (∀ x, (w x).1 = 0) ∧ (∀ x, (D⁻) (fun y ↦ (w y).2) x = 0) ∧ ∀ x, ψ x ≠ 0 → (w x).2 = 0 := by
    rw [← s.forall_integral_inner_universalLinearizationSection_eq_zero_iff hs h₂ hA' hψ₀ hDψ]
    simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff, hg]
  refine ⟨fun H χ hχ hχψ ↦ ?_, fun H w hw ↦ ?_⟩
  · let w := ContMDiffSection.inrLinearMap ℝ I₀ (ℝ × Λ⁺) S⁻ ∞
      (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1)) χ
    have hw (x : X) : w x = (0, χ x) := ContMDiffSection.inrLinearMap_apply ..
    have h := H w ((hann w).2 (by simpa only [hw, implies_true, true_and] using ⟨hχ, hχψ⟩))
    exact ContMDiffSection.ext fun x ↦ congrArg Prod.snd
      ((hw x).symm.trans (congrArg (fun u : Γ(ℝ⊕Λ⁺⊕W⁻) ↦ u x) h))
  · obtain ⟨hw₁, hχ⟩ := (hann w).1 hw
    let χ := ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ w
    have hχw : ⇑χ = fun x ↦ (w x).2 := funext fun x ↦ ContMDiffSection.sndLinearMap_apply ..
    have h : χ = 0 := H χ (by rw [hχw]; exact hχ.1) (by rw [hχw]; exact hχ.2)
    exact ContMDiffSection.ext fun x ↦ Prod.ext (hw₁ x)
      ((congrFun hχw x).symm.trans (congrArg (fun u : Γ(W⁻) ↦ u x) h))

/-- **Surjectivity of the universal linearization at a solution whose zeros have no interior.** On a
closed connected four-manifold let `ψ` be a smooth positive spinor with `D_A⁺ ψ = 0` which is
nonzero on a dense set. Then the universal linearization at `(A, ψ)` is onto on smooth sections. -/
theorem surjective_universalLinearizationSection_of_dense [PreconnectedSpace X]
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A') {ψ : Γ(W⁺)}
    (hψ : Dense {x | ψ x ≠ 0}) (hDψ : ∀ x, (D⁺) ψ x = 0) :
    Function.Surjective (s.universalLinearizationSection hs hA' ψ) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact fun w ↦ ⟨0, ContMDiffSection.ext isEmptyElim⟩
  obtain ⟨x₀, hx₀⟩ := hψ.nonempty
  refine (s.surjective_universalLinearizationSection_iff hs h₂ hA'
    (fun h ↦ hx₀ (by rw [h, ContMDiffSection.coe_zero, Pi.zero_apply])) hDψ).2
      fun χ _ hχψ ↦ ContMDiffSection.ext fun x ↦ ?_
  have h := (s.continuous_norm_sq_halfSpinorBundle χ.contMDiff).ext_on hψ continuous_const
    fun y hy ↦ show ‖χ y‖ ^ 2 = 0 by rw [hχψ y hy, norm_zero, zero_pow two_ne_zero]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h x))

/-! ### Sobolev spaces -/

section Sobolev

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P'' : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-- **Finitely many smooth perturbations eliminate the cokernel, in every Sobolev order.** If the
universal linearization at `(A, ψ)` is onto on smooth sections, there is a space `N` of smooth
self-dual two-forms, of the dimension of the cokernel of the gauge-fixed linearization `ℒ`, such
that for every real `t` the sections `(0, -h, 0)` with `h` in `N` form a complement of the range of
`ℒ : H^(t + 1) → H^t`. -/
theorem exists_forall_isCompl_range_sobolev_gaugeFixedLinearizationSection
    (hA' : IsConnectionForm A') {ψ : Γ(W⁺)}
    (hU : Function.Surjective (s.universalLinearizationSection hs hA' ψ)) :
    ∃ N : Submodule ℝ Γ(Λ⁺), FiniteDimensional ℝ N ∧
      finrank ℝ N = finrank ℝ
        (Γ(ℝ⊕Λ⁺⊕W⁻) ⧸ LinearMap.range (s.gaugeFixedLinearizationSection hs hA' ψ)) ∧
      ∀ {t k : ℝ} (hk : t + (1 : ℕ) = k), IsCompl
        (P.sobolevDifferentialOperatorCLM P'
          (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).range
        ((N.map (s.perturbationSection o hQ b ρ hρ)).map (P'.ofContMDiffSection t)) := by
  have hℒ := s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
  have := IsSectionElliptic.finiteDimensional_coker _ hℒ
  rw [universalLinearizationSection_def] at hU
  obtain ⟨N, hN, hd, -, hc⟩ := LinearMap.exists_isCompl_range_map_of_surjective_coprod _ _ hU
  exact ⟨N, hN, hd, fun hk ↦ hℒ.isCompl_range_sobolevDifferentialOperatorCLM_map P P' hk hc⟩

/-- **Surjectivity of the universal linearization on Sobolev spaces is surjectivity on smooth
sections**, for variations in `H^(t + 1)`, perturbations in `H^q` with `t ≤ q`, and values in
`H^t`. -/
theorem surjective_sobolev_universalLinearizationSection_iff (hA' : IsConnectionForm A')
    (ψ : Γ(W⁺)) {q t k : ℝ} (hk : t + (1 : ℕ) = k) (hq : t ≤ q) :
    Function.Surjective ((P.sobolevDifferentialOperatorCLM P'
        (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).coprod
      (P''.sobolevDifferentialOperatorCLM (s := q) P'
        s.perturbationSection_mem_differentialOperators_zero (by simpa using hq))) ↔
      Function.Surjective (s.universalLinearizationSection hs hA' ψ) :=
  (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).surjective_coprod_sobolevDifferentialOperatorCLM_iff P P' P'' _ hk (by simpa using hq)

/-- **The universal linearization has a bounded right inverse on Sobolev spaces** when it is onto on
smooth sections. -/
theorem hasRightInverse_sobolev_universalLinearizationSection (hA' : IsConnectionForm A')
    {ψ : Γ(W⁺)} (hU : Function.Surjective (s.universalLinearizationSection hs hA' ψ)) {q t k : ℝ}
    (hk : t + (1 : ℕ) = k) (hq : t ≤ q) :
    ((P.sobolevDifferentialOperatorCLM P'
        (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).coprod
      (P''.sobolevDifferentialOperatorCLM (s := q) P'
        s.perturbationSection_mem_differentialOperators_zero (by simpa using hq))
      ).HasRightInverse :=
  (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).hasRightInverse_coprod_sobolevDifferentialOperatorCLM P P' P'' _ hk (by simpa using hq) hU

/-- **The projection to the perturbations is Fredholm, with the index of the gauge-fixed
linearization.** If the universal linearization at `(A, ψ)` is onto on smooth sections, the
projection `((θ, φ), h) ↦ h` from its kernel in `H^(t + 1) × H^q` to `H^q` is a Fredholm operator,
and its index is that of `ℒ : H^(t + 1) → H^t`. -/
theorem isFredholm_and_index_parameterProj_universalLinearizationSection
    (hA' : IsConnectionForm A') {ψ : Γ(W⁺)}
    (hU : Function.Surjective (s.universalLinearizationSection hs hA' ψ)) {q t k : ℝ}
    (hk : t + (1 : ℕ) = k) (hq : t ≤ q) :
    let ℒ := P.sobolevDifferentialOperatorCLM P'
      (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le
    let R := P''.sobolevDifferentialOperatorCLM (s := q) P'
      s.perturbationSection_mem_differentialOperators_zero (by simpa using hq)
    (ContinuousLinearMap.parameterProj ℒ R).IsFredholm ∧
      (ContinuousLinearMap.parameterProj ℒ R).index = ℒ.index := by
  intro ℒ R
  exact ⟨ContinuousLinearMap.isFredholm_parameterProj ℒ R
      ((s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
        ).isFredholm_sobolevDifferentialOperatorCLM P P' hk),
    ContinuousLinearMap.index_parameterProj ℒ R
      ((s.surjective_sobolev_universalLinearizationSection_iff hs P P' P'' hA' ψ hk hq).2 hU)⟩

end Sobolev

end TauCeti.SpinCStructure
