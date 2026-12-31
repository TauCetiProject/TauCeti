/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.CanonicalOrientation.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.HomologyOrientation
import TauCeti.Analysis.Fredholm.DeterminantLine.CanonicalOrientation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.CanonicalOrientation.ChartSobolev

/-!
# The canonical orientation of the Seiberg–Witten linearization and Taubes's homology orientation

Let `X` be a closed almost Hermitian four-manifold with almost complex structure `j`, and let `s` be
a smooth `Spinᶜ` structure on `X` inducing the orientation of `j`. The almost complex structure
gives two orientations, both by transporting the orientation of a complex-linear operator.

* `TauCeti.SpinCStructure.abelianDeformationCanonicalOrientation` orients the determinant line of
  the operator `T θ = (2 div θ♯, d⁺θ)` on spaces of distributional sections. It is the orientation
  which enters the signs of the gauge-fixed linearized Seiberg–Witten equations.
* Taubes's canonical homology orientation `h_can`
  (`TauCeti.SeibergWitten.canonicalHomologyOrientation`) orients
  `det H¹(X) ⊗ (det (H⁰(X) × H⁺))^*`. It is built from `δ₀ = (-d*, √2 d⁺)` on chart Sobolev spaces,
  and depends on neither the `Spinᶜ` structure nor the Sobolev index.

This file proves that they are the same: **the Hodge identification of `det T` with
`det H¹(X) ⊗ (det (H⁰(X) × H⁺))^*` carries the first to `h_can`**
(`TauCeti.SpinCStructure.`
`map_abelianDeformationCanonicalOrientation_eq_canonicalHomologyOrientation`). So the canonical sign
of a Seiberg–Witten configuration, defined through the complex-linear operator `T₁ ⊕ D_A⁺`, is its
sign for the homology orientation `h_can`, the convention in which Taubes compares the
Seiberg–Witten and Gromov invariants
(`TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign_eq_of_canonicalHomologyOrientation`).

**The proof.** Both orientations are read on the determinant line of `T` on smooth forms. By
elliptic regularity this line is that of `T` on Sobolev spaces
(`TauCeti.SpinCStructure.sobolevAbelianDeformationDetLineEquiv`), and it is that of `δ₀`, since the
two operators differ by a rescaling of the target. The isomorphisms of
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.CanonicalOrientation.`
`ChartSobolev` carry the realization of Taubes's homotopy at both of its ends from one scale of
Sobolev spaces to the other and are complex linear, so they carry one canonical orientation to the
other.

## Main definitions

* `TauCeti.SpinCStructure.sobolevAbelianDeformationDetLineEquiv`: the determinant line of `T` on
  smooth forms is that of `T : H^(t + 1) → H^t`.
* `TauCeti.SpinCStructure.sobolevAbelianDeformationDeRhamDetLineEquiv`: the determinant line of
  `T : H^(t + 1) → H^t` is `det H¹(X) ⊗ (det (H⁰(X) × H⁺))^*`.

## Main results

* `TauCeti.SpinCStructure.abelianDeformationCanonicalOrientation_eq_map`: the canonical orientation
  of `det T` is the canonical orientation of `det δ₀`, read on smooth forms.
* `TauCeti.SpinCStructure.`
  `map_abelianDeformationCanonicalOrientation_eq_canonicalHomologyOrientation`: in de Rham
  cohomology it is `h_can`.
* `TauCeti.SpinCStructure.`
  `detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_of_canonicalHomologyOrientation` and
  `TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign_eq_of_canonicalHomologyOrientation`:
  the canonical signs of the linearization and of a configuration are their signs for `h_can`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup MeasureTheory
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.SeibergWitten (abelianDeformationOperator canonicalHomologyOrientation)
open scoped ContDiff Manifold InnerProductSpace TensorProduct Distributions TauCeti.Complexification

namespace TauCeti

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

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
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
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
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceSobolevHomologyOrientation :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevHomologyOrientation :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_sobolevHomologyOrientationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceSobolevHomologyOrientation (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The bundle of one-forms `Λ¹ T*X`. -/
local notation "Λ¹X" => fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1,
  SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The topology on the dual of the negative half-spinor bundle. It is found here, but not when the
type of `P₄` below is elaborated. -/
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualSobolevHomologyOrientation :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

variable {κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r t : ℝ}

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hjo : j.IsCompatibleOrientation oX) (hA' : IsConnectionForm A')

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph X (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ X)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (τ : ι → Trivialization (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
    (π (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x)))
  [∀ i, MemTrivializationAtlas (τ i)] (ζ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), X; ℝ⟯)
  (hζ : ∀ i, tsupport (ζ i) ⊆ (τ i).complexification.baseSet)
  (β : Module.Basis κ ℂ (Complexification (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)))
  (hβ : ∀ k, Complexification.conj _ (β k) = β k)
  {e' : ι' → OpenPartialHomeomorph X (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ X)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (τ' : ι' → Trivialization ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
    (π ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
      ((fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial X ℝ x) ×ᵇ
        (fun x ↦ selfDualSubspace oX x))))
  [∀ j, MemTrivializationAtlas (τ' j)] (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), X; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (τ' j).complexification.baseSet)
  (β' : Module.Basis κ' ℂ (Complexification ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))))
  (hβ' : ∀ k, Complexification.conj _ (β' k) = β' k)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hζψ : ∀ i, ∀ y ∈ tsupport (ψ i), ζ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

/-! ### The determinant line of the abelian deformation operator in de Rham cohomology -/

/-- The pairs of a smooth function and a smooth self-dual two-form. -/
local notation "Ω⁰⁺" =>
  SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 0 × SmoothForm.selfDualForms oX

/-- The smooth one-forms in `H^r(Λ¹)`. -/
private def oneFormToSobolev (r : ℝ) :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 1 →ₗ[ℝ] P₁.sobolevSpace r :=
  P₁.ofContMDiffSection r ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial X ℝ) 1).toLinearMap

/-- The pairs of a smooth function and a smooth self-dual two-form in `H^t(ℝ ⊕ Λ⁺)`. -/
private def deformationTargetFormToSobolev (t : ℝ) : Ω⁰⁺ →ₗ[ℝ] P₃.sobolevSpace t :=
  P₃.ofContMDiffSection t ∘ₗ (s.deformationTargetEquivSection o hQ b hs hso).toLinearMap

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n) (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
private theorem oneFormToSobolev_apply (r : ℝ) (θ : SmoothForm I₀ X ℝ 1) :
    oneFormToSobolev P₁ r θ =
      P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ) := by
  simp [oneFormToSobolev]

private theorem deformationTargetFormToSobolev_apply (t : ℝ) (p : Ω⁰⁺) :
    s.deformationTargetFormToSobolev hs P₃ hso t p =
      P₃.ofContMDiffSection t (s.deformationTargetEquivSection o hQ b hs hso p) := by
  simp [deformationTargetFormToSobolev]

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n) (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
private theorem oneFormToSobolev_injective (r : ℝ) : Function.Injective (oneFormToSobolev P₁ r) :=
  (P₁.ofContMDiffSection_injective r).comp (LinearEquiv.injective _)

private theorem deformationTargetFormToSobolev_injective (t : ℝ) :
    Function.Injective (s.deformationTargetFormToSobolev hs P₃ hso t) :=
  (P₃.ofContMDiffSection_injective t).comp (LinearEquiv.injective _)

private theorem denseRange_deformationTargetFormToSobolev (t : ℝ) :
    DenseRange (s.deformationTargetFormToSobolev hs P₃ hso t) := by
  refine (P₃.denseRange_ofContMDiffSection t).mono ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨(s.deformationTargetEquivSection o hQ b hs hso).symm u, by
    rw [deformationTargetFormToSobolev_apply, LinearEquiv.apply_symm_apply]⟩

/-- `T` on Sobolev spaces and `T` on smooth forms form a commuting square. -/
private theorem sobolevAbelianDeformationL_oneFormToSobolev (h : t + (1 : ℕ) ≤ r)
    (θ : SmoothForm I₀ X ℝ 1) :
    s.sobolevAbelianDeformationL hs P₁ P₃ h (oneFormToSobolev P₁ r θ) =
      s.deformationTargetFormToSobolev hs P₃ hso t (abelianDeformationOperator oX θ) := by
  rw [oneFormToSobolev_apply, deformationTargetFormToSobolev_apply,
    sobolevAbelianDeformationL_ofContMDiffSection,
    abelianDeformationSection_toContMDiffSection hs hso]

/-- Elliptic regularity for `T`, on smooth forms. -/
private theorem exists_oneFormToSobolev_eq (h : t + (1 : ℕ) ≤ r) (x : P₁.sobolevSpace r) (p : Ω⁰⁺)
    (hx : s.sobolevAbelianDeformationL hs P₁ P₃ h x =
      s.deformationTargetFormToSobolev hs P₃ hso t p) :
    ∃ θ, oneFormToSobolev P₁ r θ = x := by
  rw [deformationTargetFormToSobolev_apply, sobolevAbelianDeformationL_def] at hx
  obtain ⟨v, hv, -⟩ :=
    (s.isSectionElliptic_abelianDeformationSection hs).exists_ofContMDiffSection_eq P₁ P₃ h hx
  refine ⟨SmoothBundleForm.ofContMDiffSection v, ?_⟩
  rw [oneFormToSobolev_apply, SmoothBundleForm.toContMDiffSection_ofContMDiffSection, hv]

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

/-! ### The canonical orientation as an orientation on smooth forms -/

/-- The case `t = r - 1` of
`TauCeti.SpinCStructure.abelianDeformationCanonicalOrientation_eq_map`, in which the Sobolev orders
are those of the realization of Taubes's homotopy. -/
private theorem abelianDeformationCanonicalOrientation_eq_map_of_sub_one
    (h : r - 1 + (1 : ℕ) = r) :
    s.abelianDeformationCanonicalOrientation hs P₁ P₃ hso hjo h =
      Module.Ray.map (s.sobolevAbelianDeformationDetLineEquiv hs P₁ P₃ hso h)
        (Module.Ray.map (SeibergWitten.asdDeformationDetLineEquiv oX)
          (SeibergWitten.asdDeformationFormCanonicalOrientation oX j hjo he ψ τ ζ hζ β hβ he' φ τ' χ
            hχ β' hβ' hψ hζψ hφ hχφ r)) := by
  rw [abelianDeformationCanonicalOrientation_def,
    SeibergWitten.asdDeformationFormCanonicalOrientation_def,
    SeibergWitten.asdDeformationSmoothOrientation_def,
    SeibergWitten.asdDeformationDetLineEquiv_def,
    SeibergWitten.asdDeformationCoordSectionDetLineEquiv_def]
  exact
    (IsComplexLinearMap.map_detLineEquivOfRegularity_map_detLineCongr_eq_canonicalDetLineOrientation
    (E := P₁.sobolevSpace r) (F := P₃.sobolevSpace (r - 1))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (s.isFredholm_sobolevAbelianDeformationL hs P₁ P₃ h)
    (s.sobolevAbelianDeformationL_oneFormToSobolev hs P₁ P₃ hso h.le)
    (oneFormToSobolev_injective P₁ r) (s.deformationTargetFormToSobolev_injective hs P₃ hso (r - 1))
    (s.denseRange_deformationTargetFormToSobolev hs P₃ hso (r - 1))
    (s.exists_oneFormToSobolev_eq hs P₁ P₃ hso h.le)
    (SeibergWitten.oneFormSobolevEquiv P₁ he ψ τ ζ hζ β hβ hψ hζψ r)
    (s.deformationTargetSobolevEquiv hs hso P₃ he' φ τ' χ hχ β' hβ' hφ hχφ (r - 1))
    (s.sobolevDifferentialOperatorCLM_oneFormSobolevEquiv P₁ he ψ τ ζ hζ β hβ hψ hζψ hs hso hjo P₃
      he' φ τ' χ hχ β' hβ' hφ hχφ 1 h.le)
    (s.sobolevAbelianDeformationL_oneFormSobolevEquiv P₁ he ψ τ ζ hζ β hβ hψ hζψ hs hso hjo P₃
      he' φ τ' χ hχ β' hβ' hφ hχφ h.le)
    (SeibergWitten.oneFormSobolevEquiv_covectorRealSobolevComplexStructure P₁ he ψ τ ζ hζ β hβ hψ
      hζψ)
    (s.deformationTargetSobolevEquiv_deformationTargetRealSobolevComplexStructure hs hso hjo P₃ he'
      φ τ' χ hχ β' hβ' hφ hχφ (r - 1))
    (fun θ ↦ by
      rw [oneFormToSobolev_apply, SmoothBundleForm.toContMDiffSectionEquiv_apply,
        SeibergWitten.oneFormSobolevEquiv_toSectionChartRealSobolevSpace])
    (fun p ↦ by
      rw [deformationTargetFormToSobolev_apply,
        deformationTargetSobolevEquiv_toSectionChartRealSobolevSpace,
        rescaledDeformationTargetEquiv_deformationTargetSectionEquiv])).symm

/-- **The canonical orientation of `det T` is Taubes's canonical orientation of `det δ₀`.** The
orientation of the determinant line of `T : H^(t + 1) → H^t` given by `j` is the canonical
orientation of the determinant line of `δ₀ = (-d*, √2 d⁺)` on smooth forms, carried to `det T` on
smooth forms by the target rescaling and then to the Sobolev spaces. The Sobolev index `σ` and the
chart data used to build the orientation of `det δ₀` are arbitrary. -/
theorem abelianDeformationCanonicalOrientation_eq_map (h : t + (1 : ℕ) = r) (σ : ℝ) :
    s.abelianDeformationCanonicalOrientation hs P₁ P₃ hso hjo h =
      Module.Ray.map (s.sobolevAbelianDeformationDetLineEquiv hs P₁ P₃ hso h)
        (Module.Ray.map (SeibergWitten.asdDeformationDetLineEquiv oX)
          (SeibergWitten.asdDeformationFormCanonicalOrientation oX j hjo he ψ τ ζ hζ β hβ he' φ τ' χ
            hχ β' hβ' hψ hζψ hφ hχφ σ)) := by
  obtain rfl : t = r - 1 := by push_cast at h; linarith
  rw [s.abelianDeformationCanonicalOrientation_eq_map_of_sub_one hs P₁ P₃ hso hjo he ψ τ ζ hζ β hβ
      he' φ τ' χ hχ β' hβ' hψ hζψ hφ hχφ h,
    SeibergWitten.asdDeformationFormCanonicalOrientation_eq_asdDeformationFormCanonicalOrientation
      oX j hjo he ψ τ ζ hζ β hβ he' φ τ' χ hχ β' hβ' hψ hζψ hφ hχφ he ψ τ ζ hζ β hβ he' φ τ' χ hχ β'
      hβ' hψ hζψ hφ hχφ r σ]

/-! ### The canonical homology orientation -/

/-- The harmonic self-dual two-forms `H⁺`. -/
local notation "H⁺" => Submodule.comap (Submodule.subtype (SmoothForm.selfDualForms oX))
  (harmonicForms (k := 2) (l := 2) oX rfl)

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
      SeibergWitten.abelianDeformationDeRhamDetLineEquiv oX z :=
  congrArg (SeibergWitten.abelianDeformationDeRhamDetLineEquiv oX)
    (LinearEquiv.symm_apply_apply (s.sobolevAbelianDeformationDetLineEquiv hs P₁ P₃ hso h) z)

/-- **The canonical orientation of `det T` is the canonical homology orientation `h_can`.** The
orientation of the determinant line of `T : H^(t + 1) → H^t` given by `j`, which is defined on the
Sobolev spaces of the Seiberg–Witten equations of `s`, is carried to Taubes's orientation of
`det H¹(X) ⊗ (det (H⁰(X) × H⁺))^*`. In particular it depends on neither `s` nor `t`. -/
theorem map_abelianDeformationCanonicalOrientation_eq_canonicalHomologyOrientation
    (h : t + (1 : ℕ) = r) (σ : ℝ) :
    Module.Ray.map (s.sobolevAbelianDeformationDeRhamDetLineEquiv hs P₁ P₃ hso h)
        (s.abelianDeformationCanonicalOrientation hs P₁ P₃ hso hjo h) =
      canonicalHomologyOrientation oX j hjo he ψ τ ζ hζ β hβ he' φ τ' χ hχ β' hβ' hψ hζψ hφ hχφ
        σ := by
  rw [s.abelianDeformationCanonicalOrientation_eq_map hs P₁ P₃ hso hjo he ψ τ ζ hζ β hβ he' φ τ' χ
      hχ β' hβ' hψ hζψ hφ hχφ h σ,
    SeibergWitten.canonicalHomologyOrientation_eq_map_abelianDeformationDeRhamDetLineEquiv,
    ← Module.Ray.map_trans]
  exact congrArg (fun L ↦ Module.Ray.map L _) (LinearEquiv.ext fun z ↦
    s.sobolevAbelianDeformationDeRhamDetLineEquiv_sobolevAbelianDeformationDetLineEquiv hs P₁ P₃ hso
      h z)

/-! ### Signs of the gauge-fixed linearization -/

/-- **The canonical orientation of the linearization has the sign of `h_can`.** Let `x ≠ 0`
in `det T` represent the homology orientation `h_can`. The orientation of the gauge-fixed
linearization given by `j` and the one given by the homology orientation `x` have the same
determinant sign, at every connection and every positive spinor. -/
theorem detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_of_canonicalHomologyOrientation
    {ν μ : Type*} [Fintype ν] [Fintype μ]
    (P : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
      fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
        s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
    (P' : SquareChartPartition μ 𝓘(ℝ, CoordinateSpace n)
      ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
    (u : Γ(W⁺)) (h : t + (1 : ℕ) = r) {x : (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine}
    (hx : x ≠ 0) {σ : ℝ}
    (hox : Module.Ray.map (s.sobolevAbelianDeformationDeRhamDetLineEquiv hs P₁ P₃ hso h)
        (rayOfNeZero ℝ x hx) =
      canonicalHomologyOrientation oX j hjo he ψ τ ζ hζ β hβ he' φ τ' χ hχ β' hβ' hψ hζψ hφ hχφ
        σ) :
    (s.gaugeFixedLinearizationCanonicalOrientation hs hso hjo hA' P P' u h).detLineSign =
      (s.gaugeFixedLinearizationOrientation hs P₁ P₂ P₃ P₄ hA' u h hx).detLineSign := by
  refine
    s.detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_gaugeFixedLinearizationOrientation
      hs P₁ P₂ P₃ P₄ hso hjo hA' P P' u h hx ?_
  apply (Module.Ray.map (s.sobolevAbelianDeformationDeRhamDetLineEquiv hs P₁ P₃ hso h)).injective
  rw [hox, s.map_abelianDeformationCanonicalOrientation_eq_canonicalHomologyOrientation hs P₁ P₃ hso
    hjo he ψ τ ζ hζ β hβ he' φ τ' χ hχ β' hβ' hψ hζψ hφ hχφ h σ]

/-- **The canonical sign of a configuration is its sign for `h_can`.** For `x ≠ 0` in `det T`
representing the homology orientation `h_can`, the canonical sign of `c` is the determinant sign of
the gauge-fixed linearization at `c` in the orientation given by the homology orientation `x`. -/
theorem MonopoleConfiguration.canonicalSign_eq_of_canonicalHomologyOrientation
    (c : s.MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, CoordinateSpace n)) (h : t + (1 : ℕ) = r)
    {x : (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine} (hx : x ≠ 0) {σ : ℝ}
    (hox : Module.Ray.map (s.sobolevAbelianDeformationDeRhamDetLineEquiv hs P₁ P₃ hso h)
        (rayOfNeZero ℝ x hx) =
      canonicalHomologyOrientation oX j hjo he ψ τ ζ hζ β hβ he' φ τ' χ hχ β' hβ' hψ hζψ hφ hχφ
        σ) :
    c.canonicalSign hs hso hjo =
      (s.gaugeFixedLinearizationOrientation hs P₁ P₂ P₃ P₄ c.connection.isConnectionForm c.spinor h
        hx).detLineSign := by
  obtain ⟨_, ⟨P⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (M := X)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  obtain ⟨_, ⟨P'⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n)) (M := X)
    (F := (ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  rw [← MonopoleConfiguration.detLineSign_gaugeFixedLinearizationCanonicalOrientation hs hso hjo P
    P' c h]
  exact s.detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_of_canonicalHomologyOrientation
    hs P₁ P₂ P₃ P₄ hso hjo c.connection.isConnectionForm he ψ τ ζ hζ β hβ he' φ τ' χ hχ β' hβ' hψ
    hζψ hφ hχφ P P' c.spinor h hx hox

end SpinCStructure

end TauCeti
