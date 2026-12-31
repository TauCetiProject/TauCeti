/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.DetLine
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Basic
-- Imported last: the order of the imports is the order in which instances are tried, and with this
-- module first the search for `FiniteDimensional ℝ (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)` fails.
public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity

/-!
# The determinant line of the abelian deformation operator in de Rham cohomology

Let `X` be a closed oriented Riemannian four-manifold, and let `s` be a smooth `Spinᶜ` structure on
`X` inducing the orientation. The abelian deformation operator `T θ = (2 div θ♯, d⁺θ)` acts on
spaces of distributional sections, `T : H^(t + 1)(Λ¹) → H^t(ℝ ⊕ Λ⁺_s)`
(`TauCeti.SpinCStructure.sobolevAbelianDeformationL`), and an element `x ≠ 0` of its determinant
line orients the gauge-fixed linearized Seiberg–Witten equations
(`TauCeti.SpinCStructure.gaugeFixedLinearizationOrientation`). This file identifies that line with
`det H¹(X) ⊗ (det (H⁰(X) × H⁺))^*`, so that `x` is a homology orientation of `X`.

The inclusions of smooth forms in the Sobolev spaces carry `T` on smooth forms to `T` on Sobolev
spaces, and by elliptic regularity they identify the kernels and the cokernels. The kernel and
cokernel of `T` on smooth forms are given by Hodge theory
(`TauCeti.SeibergWitten.abelianDeformationDeRhamDetLineEquiv`).

## Main definitions

* `TauCeti.SeibergWitten.oneFormToSobolev`,
  `TauCeti.SpinCStructure.deformationTargetFormToSobolev`: the inclusions of smooth one-forms, and
  of pairs of a smooth function and a smooth self-dual two-form, in the Sobolev spaces.
* `TauCeti.SpinCStructure.sobolevAbelianDeformationDetLineEquiv`: the determinant line of `T` on
  smooth forms is that of `T : H^(t + 1) → H^t`.
* `TauCeti.SpinCStructure.sobolevAbelianDeformationDeRhamDetLineEquiv`: the determinant line of
  `T : H^(t + 1) → H^t` is `det H¹(X) ⊗ (det (H⁰(X) × H⁺))^*`.

## Main results

* `TauCeti.SpinCStructure.sobolevAbelianDeformationL_oneFormToSobolev`,
  `TauCeti.SpinCStructure.exists_oneFormToSobolev_eq`: the inclusions and the two operators `T` form
  a commuting square with the regularity property.
* `TauCeti.SpinCStructure.`
  `sobolevAbelianDeformationDeRhamDetLineEquiv_sobolevAbelianDeformationDetLineEquiv`: on smooth
  forms the identification with de Rham cohomology is that of Hodge theory.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace TensorProduct

namespace TauCeti

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  {κ₁ : Type*} [Fintype κ₁]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### Smooth forms in the Sobolev spaces -/

namespace SeibergWitten

variable
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-- The inclusion of the smooth one-forms in the Sobolev space `H^r(Λ¹)` of distributional
sections. -/
def oneFormToSobolev (r : ℝ) :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 1 →ₗ[ℝ] P₁.sobolevSpace r :=
  P₁.ofContMDiffSection r ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial X ℝ) 1).toLinearMap

/-- A smooth one-form is included in `H^r(Λ¹)` as a smooth section of `Λ¹ T*X`. -/
theorem oneFormToSobolev_apply (r : ℝ) (θ : SmoothForm I₀ X ℝ 1) :
    oneFormToSobolev P₁ r θ =
      P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ) := by
  simp [oneFormToSobolev]

/-- The inclusion of the smooth one-forms in `H^r(Λ¹)` is injective. -/
theorem oneFormToSobolev_injective (r : ℝ) : Function.Injective (oneFormToSobolev P₁ r) :=
  (P₁.ofContMDiffSection_injective r).comp (LinearEquiv.injective _)

end SeibergWitten

open SeibergWitten (abelianDeformationOperator oneFormToSobolev oneFormToSobolev_apply
  oneFormToSobolev_injective)

namespace SpinCStructure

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
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  (s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_sobolevDetLineModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceSobolevDetLine (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

variable {κ₃ : Type*} [Fintype κ₃]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r t : ℝ}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)

/-- The pairs of a smooth function and a smooth self-dual two-form. -/
local notation "Ω⁰⁺" =>
  SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 0 × SmoothForm.selfDualForms oX

/-- The harmonic self-dual two-forms `H⁺`. -/
local notation "H⁺" => Submodule.comap (Submodule.subtype (SmoothForm.selfDualForms oX))
  (harmonicForms (k := 2) (l := 2) oX rfl)

/-- The inclusion of the pairs of a smooth function and a smooth self-dual two-form in the Sobolev
space `H^t(ℝ ⊕ Λ⁺_s)` of distributional sections. -/
def deformationTargetFormToSobolev (t : ℝ) : Ω⁰⁺ →ₗ[ℝ] P₃.sobolevSpace t :=
  P₃.ofContMDiffSection t ∘ₗ (s.deformationTargetEquivSection o hQ b hs hso).toLinearMap

/-- A pair of forms is included in `H^t(ℝ ⊕ Λ⁺_s)` as the smooth section
`TauCeti.SpinCStructure.deformationTargetEquivSection` of `ℝ ⊕ Λ⁺_s`. -/
theorem deformationTargetFormToSobolev_apply (t : ℝ) (p : Ω⁰⁺) :
    s.deformationTargetFormToSobolev hs P₃ hso t p =
      P₃.ofContMDiffSection t (s.deformationTargetEquivSection o hQ b hs hso p) := by
  simp [deformationTargetFormToSobolev]

/-- The inclusion of the pairs of forms in `H^t(ℝ ⊕ Λ⁺_s)` is injective. -/
theorem deformationTargetFormToSobolev_injective (t : ℝ) :
    Function.Injective (s.deformationTargetFormToSobolev hs P₃ hso t) :=
  (P₃.ofContMDiffSection_injective t).comp (LinearEquiv.injective _)

/-- The pairs of forms are dense in `H^t(ℝ ⊕ Λ⁺_s)`. -/
theorem denseRange_deformationTargetFormToSobolev (t : ℝ) :
    DenseRange (s.deformationTargetFormToSobolev hs P₃ hso t) := by
  refine (P₃.denseRange_ofContMDiffSection t).mono ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨(s.deformationTargetEquivSection o hQ b hs hso).symm u, by
    rw [deformationTargetFormToSobolev_apply, LinearEquiv.apply_symm_apply]⟩

/-- `T` on Sobolev spaces and `T` on smooth forms form a commuting square. -/
theorem sobolevAbelianDeformationL_oneFormToSobolev (h : t + (1 : ℕ) ≤ r)
    (θ : SmoothForm I₀ X ℝ 1) :
    s.sobolevAbelianDeformationL hs P₁ P₃ h (oneFormToSobolev P₁ r θ) =
      s.deformationTargetFormToSobolev hs P₃ hso t (abelianDeformationOperator oX θ) := by
  rw [oneFormToSobolev_apply, deformationTargetFormToSobolev_apply,
    sobolevAbelianDeformationL_ofContMDiffSection,
    abelianDeformationSection_toContMDiffSection hs hso]

/-- Elliptic regularity for `T`, on smooth forms. -/
theorem exists_oneFormToSobolev_eq (h : t + (1 : ℕ) ≤ r) (x : P₁.sobolevSpace r) (p : Ω⁰⁺)
    (hx : s.sobolevAbelianDeformationL hs P₁ P₃ h x =
      s.deformationTargetFormToSobolev hs P₃ hso t p) :
    ∃ θ, oneFormToSobolev P₁ r θ = x := by
  rw [deformationTargetFormToSobolev_apply, sobolevAbelianDeformationL_def] at hx
  obtain ⟨v, hv, -⟩ :=
    (s.isSectionElliptic_abelianDeformationSection hs).exists_ofContMDiffSection_eq P₁ P₃ h hx
  refine ⟨SmoothBundleForm.ofContMDiffSection v, ?_⟩
  rw [oneFormToSobolev_apply, SmoothBundleForm.toContMDiffSection_ofContMDiffSection, hv]

/-! ### The determinant line -/

/-- **The determinant line of `T` on Sobolev spaces is that of `T` on smooth forms.** By elliptic
regularity the inclusion of the smooth one-forms identifies the kernels of the two operators, and
that of the smooth pairs identifies their cokernels. -/
def sobolevAbelianDeformationDetLineEquiv (h : t + (1 : ℕ) = r) :
    (abelianDeformationOperator oX).detLine ≃ₗ[ℝ]
      (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine :=
  (s.isFredholm_sobolevAbelianDeformationL hs P₁ P₃ h).detLineEquivOfRegularity
    (T' := abelianDeformationOperator oX) (i := oneFormToSobolev P₁ r)
    (j := s.deformationTargetFormToSobolev hs P₃ hso t)
    (s.sobolevAbelianDeformationL_oneFormToSobolev hs P₁ P₃ hso h.le)
    (oneFormToSobolev_injective P₁ r) (s.deformationTargetFormToSobolev_injective hs P₃ hso t)
    (s.denseRange_deformationTargetFormToSobolev hs P₃ hso t)
    (s.exists_oneFormToSobolev_eq hs P₁ P₃ hso h.le)

/-- The identification of the determinant lines of `T` is that of the regularity square of the
inclusions of smooth forms (`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`), for any
proofs of its hypotheses (taken as binders, so that the statement carries no proof term). -/
theorem sobolevAbelianDeformationDetLineEquiv_def (h : t + (1 : ℕ) = r) (hcomm : _) (hi : _)
    (hj : _) (hjd : _) (hreg : _) :
    @Eq ((abelianDeformationOperator oX).detLine ≃ₗ[ℝ]
        (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine)
      (s.sobolevAbelianDeformationDetLineEquiv hs P₁ P₃ hso h)
      ((s.isFredholm_sobolevAbelianDeformationL hs P₁ P₃ h).detLineEquivOfRegularity
        (T' := abelianDeformationOperator oX) (i := oneFormToSobolev P₁ r)
        (j := s.deformationTargetFormToSobolev hs P₃ hso t) hcomm hi hj hjd hreg) :=
  (rfl)

/-- **The determinant line of `T : H^(t + 1) → H^t` in de Rham cohomology** is
`det H¹(X) ⊗ (det (H⁰(X) × H⁺))^*`: it is that of `T` on smooth forms, whose kernel and cokernel are
given by Hodge theory. An element `x ≠ 0` of `det T` is therefore a homology orientation of `X`. -/
def sobolevAbelianDeformationDeRhamDetLineEquiv (h : t + (1 : ℕ) = r) :
    (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine ≃ₗ[ℝ]
      TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) ⊗[ℝ]
        Dual ℝ (TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0 × H⁺)) :=
  (s.sobolevAbelianDeformationDetLineEquiv hs P₁ P₃ hso h).symm.trans
    (SeibergWitten.abelianDeformationDeRhamDetLineEquiv oX)

/-- On the determinant line of `T` on smooth forms the identification with de Rham cohomology is
that of Hodge theory. -/
@[simp]
theorem sobolevAbelianDeformationDeRhamDetLineEquiv_sobolevAbelianDeformationDetLineEquiv
    (h : t + (1 : ℕ) = r) (z : (abelianDeformationOperator oX).detLine) :
    s.sobolevAbelianDeformationDeRhamDetLineEquiv hs P₁ P₃ hso h
        (s.sobolevAbelianDeformationDetLineEquiv hs P₁ P₃ hso h z) =
      SeibergWitten.abelianDeformationDeRhamDetLineEquiv oX z := by
  delta sobolevAbelianDeformationDeRhamDetLineEquiv
  exact congrArg (SeibergWitten.abelianDeformationDeRhamDetLineEquiv oX)
    (LinearEquiv.symm_apply_apply (s.sobolevAbelianDeformationDetLineEquiv hs P₁ P₃ hso h) z)

end SpinCStructure

end TauCeti
