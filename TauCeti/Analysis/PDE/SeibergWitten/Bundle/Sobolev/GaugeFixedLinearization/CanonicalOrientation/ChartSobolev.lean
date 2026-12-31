/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.ComplexLinear
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.CanonicalOrientation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real.BesselPotential

/-!
# The deformation operators `δ_c` and `T_c` on their two scales of Sobolev spaces

Let `X` be a closed almost Hermitian four-manifold with almost complex structure `j` and orientation
`o`, and let `s` be a smooth `Spinᶜ` structure on `X` inducing `o`. Taubes's homotopy of deformation
operators, from the operator of the anti-self-dual equations to a complex-linear operator, occurs in
two forms.

* The operator `δ_c`, with `δ₀ = (-d*, √2 d⁺)`, takes values in the sections of `Λ⁰ T*X ⊕ Λ⁺`. It is
  realized on the real chart Sobolev spaces `H^r(X; Λ¹ T*X) → H^(r - 1)(X; Λ⁰ T*X ⊕ Λ⁺)`
  (`TauCeti.SeibergWitten.deformationHomotopyRealSobolev`), on which the canonical homology
  orientation of `X` is built.
* The operator `T_c`, with `T₀ θ = T θ = (2 div θ♯, d⁺θ)`, takes values in the sections of the
  bundle `ℝ ⊕ Λ⁺_s` of the `Spinᶜ` structure. It is realized on spaces of distributional sections
  (`TauCeti.SpinCStructure.sobolevAbelianDeformationL` for `c = 0`), on which the gauge-fixed
  linearized Seiberg–Witten equations act.

On smooth sections, `T_c` is `δ_c` followed by a rescaling of the two summands of the target and by
the identification of `Λ⁰ T*X ⊕ Λ⁺` with `ℝ ⊕ Λ⁺_s`. This file extends this identity to the Sobolev
spaces: isomorphisms of the domains and of the targets of the two realizations carry `δ_c` to `T_c`
for every `c`, and are complex linear for the complex structures given by `j`.

## Main definitions

* `TauCeti.SeibergWitten.oneFormSobolevEquiv`: the isomorphism of the Sobolev spaces of one-forms.
* `TauCeti.SpinCStructure.rescaledDeformationTargetEquiv`: the isomorphism of the smooth sections of
  `Λ⁰ T*X ⊕ Λ⁺` with those of `ℝ ⊕ Λ⁺_s` which carries `δ_c` to `T_c`.
* `TauCeti.SpinCStructure.deformationTargetSobolevEquiv`: its extension to the Sobolev spaces.

## Main results

* `TauCeti.SpinCStructure.sobolevDifferentialOperatorCLM_oneFormSobolevEquiv` and
  `TauCeti.SpinCStructure.sobolevAbelianDeformationL_oneFormSobolevEquiv`: the isomorphisms carry
  the realization of `δ_c` to that of `T_c`, and that of `δ₀` to that of `T`.
* `TauCeti.SeibergWitten.oneFormSobolevEquiv_covectorRealSobolevComplexStructure` and
  `TauCeti.SpinCStructure.`
  `deformationTargetSobolevEquiv_deformationTargetRealSobolevComplexStructure`: the isomorphisms are
  complex linear.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.SeibergWitten (deformationHomotopyRealSobolev deformationHomotopyCoordSection
  deformationTargetRescaleSection deformationTargetSectionEquiv DeformationTargetSection)
open scoped ContDiff Manifold InnerProductSpace TensorProduct Distributions TauCeti.Complexification

namespace TauCeti

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The bundle of one-forms `Λ¹ T*X`. -/
local notation "Λ¹X" => fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x

variable {κ₁ : Type*} [Fintype κ₁]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {ι κ : Type*} [Fintype ι] [Fintype κ]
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
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hζψ : ∀ i, ∀ y ∈ tsupport (ψ i), ζ i ((e i).symm y) = 1)
  {r : ℝ}

/-! ### The Sobolev spaces of one-forms -/

namespace SeibergWitten

/-- The isomorphism from the real chart Sobolev space `H^r(X; Λ¹ T*X)` of one-forms to the space
`H^r(Λ¹)` of distributional sections. It is the identity on smooth forms
(`TauCeti.SeibergWitten.oneFormSobolevEquiv_toSectionChartRealSobolevSpace`). -/
def oneFormSobolevEquiv (r : ℝ) :
    sectionChartRealSobolevSpace he ψ τ ζ hζ β hβ r ≃L[ℝ] P₁.sobolevSpace r :=
  P₁.sectionChartRealSobolevSpaceMapEquiv he ψ τ ζ hζ β hβ hψ hζψ (.refl _ _) r

/-- The isomorphism of the Sobolev spaces of one-forms is the identity on smooth forms. -/
@[simp]
theorem oneFormSobolevEquiv_toSectionChartRealSobolevSpace (r : ℝ)
    (θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) :
    oneFormSobolevEquiv P₁ he ψ τ ζ hζ β hβ hψ hζψ r
        (toSectionChartRealSobolevSpace he ψ τ ζ hζ β hβ r θ) = P₁.ofContMDiffSection r θ :=
  P₁.sectionChartRealSobolevSpaceMapEquiv_toSectionChartRealSobolevSpace he ψ τ ζ hζ β hβ hψ hζψ
    (.refl _ _) r θ

/-- The isomorphism of the Sobolev spaces of one-forms intertwines the complex structures of `j`. -/
theorem oneFormSobolevEquiv_covectorRealSobolevComplexStructure
    (x : sectionChartRealSobolevSpace he ψ τ ζ hζ β hβ r) :
    oneFormSobolevEquiv P₁ he ψ τ ζ hζ β hβ hψ hζψ r
        (SeibergWitten.covectorRealSobolevComplexStructure j he ψ τ ζ hζ β hβ hψ hζψ r x) =
      P₁.sobolevSpaceComplexStructure
        j.covectorSectionComplexStructure_mem_differentialOperators_zero r
        (oneFormSobolevEquiv P₁ he ψ τ ζ hζ β hβ hψ hζψ r x) :=
  P₁.sectionChartRealSobolevSpaceMapEquiv_sectionChartRealSobolevComplexStructure he ψ τ ζ hζ β hβ
    hψ hζψ (.refl _ _) _ _ _ (fun _ ↦ rfl) r x

end SeibergWitten

open SeibergWitten (oneFormSobolevEquiv oneFormSobolevEquiv_toSectionChartRealSobolevSpace)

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
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hjo : j.IsCompatibleOrientation oX)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_sobolevHomotopyModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceSobolevHomotopy (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-! ### The two models of the target on smooth sections -/

/-- The smooth sections of `ℝ ⊕ Λ⁺_s`. -/
local notation "Γ(ℝ⊕Λ⁺)" => Cₛ^∞⟮I₀; ℝ × Λ⁺, Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯

/-- The isomorphism of the smooth sections of `Λ⁰ T*X ⊕ Λ⁺` with those of `ℝ ⊕ Λ⁺_s` which carries
`δ_c` to `T_c`: the target rescaling followed by the identification of the two models of the target
bundle. It is linear over the smooth functions. -/
def rescaledDeformationTargetEquiv : DeformationTargetSection oX ≃ₗ[C^∞⟮I₀, X; ℝ⟯] Γ(ℝ⊕Λ⁺) :=
  { deformationTargetRescaleSection oX with
    map_smul' := mem_differentialOperators_zero_iff.1
      (SeibergWitten.deformationTargetRescaleSection_mem_differentialOperators_zero oX) }
    ≪≫ₗ s.deformationTargetEquiv o hQ b hs hso

omit [CompactSpace X] in
/-- The isomorphism of the targets is the rescaling followed by the identification of bundles. -/
theorem rescaledDeformationTargetEquiv_apply (q : DeformationTargetSection oX) :
    s.rescaledDeformationTargetEquiv hs hso q =
      s.deformationTargetEquiv o hQ b hs hso (deformationTargetRescaleSection oX q) :=
  (rfl)

omit [CompactSpace X] in
/-- On pairs of forms the identification of the targets is the rescaling. -/
theorem rescaledDeformationTargetEquiv_deformationTargetSectionEquiv
    (p : SmoothForm I₀ X ℝ 0 × SmoothForm.selfDualForms oX) :
    s.rescaledDeformationTargetEquiv hs hso (deformationTargetSectionEquiv oX p) =
      s.deformationTargetEquivSection o hQ b hs hso
        (SeibergWitten.deformationTargetRescale oX p) := by
  rw [rescaledDeformationTargetEquiv_apply,
    ← s.deformationTargetEquiv_deformationTargetSectionEquiv hs hso]
  congr 1
  refine ContMDiffSection.ext fun x ↦ Prod.ext ?_ (Subtype.ext ?_) <;> simp

omit [CompactSpace X] in
/-- `T_t` on sections is `δ_t` followed by the identification of the targets. -/
theorem abelianDeformationHomotopySection_eq_rescaledDeformationTargetEquiv (c : ℝ)
    (θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) :
    s.abelianDeformationHomotopySection o hQ b hs hso hjo c θ =
      s.rescaledDeformationTargetEquiv hs hso (deformationHomotopyCoordSection oX j hjo c θ) := by
  rw [SeibergWitten.deformationHomotopyCoordSection_apply,
    SeibergWitten.deformationHomotopySection_apply,
    rescaledDeformationTargetEquiv_deformationTargetSectionEquiv,
    abelianDeformationHomotopySection_eq_arrowCongr, LinearEquiv.arrowCongr_apply,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply,
    SeibergWitten.abelianDeformationHomotopy_apply]

/-! ### The Sobolev spaces of the targets and the operators -/

variable {κ₃ : Type*} [Fintype κ₃]
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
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
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

/-- The isomorphism from the real chart Sobolev space `H^q(X; Λ⁰ T*X ⊕ Λ⁺)` to the space
`H^q(ℝ ⊕ Λ⁺_s)` of distributional sections which extends
`TauCeti.SpinCStructure.rescaledDeformationTargetEquiv`. -/
def deformationTargetSobolevEquiv (q : ℝ) :
    sectionChartRealSobolevSpace he' φ τ' χ hχ β' hβ' q ≃L[ℝ] P₃.sobolevSpace q :=
  P₃.sectionChartRealSobolevSpaceMapEquiv he' φ τ' χ hχ β' hβ' hφ hχφ
    (s.rescaledDeformationTargetEquiv hs hso) q

/-- On smooth sections the isomorphism of the Sobolev spaces of the targets is
`TauCeti.SpinCStructure.rescaledDeformationTargetEquiv`. -/
@[simp]
theorem deformationTargetSobolevEquiv_toSectionChartRealSobolevSpace (q : ℝ)
    (w : DeformationTargetSection oX) :
    s.deformationTargetSobolevEquiv hs hso P₃ he' φ τ' χ hχ β' hβ' hφ hχφ q
        (toSectionChartRealSobolevSpace he' φ τ' χ hχ β' hβ' q w) =
      P₃.ofContMDiffSection q (s.rescaledDeformationTargetEquiv hs hso w) :=
  P₃.sectionChartRealSobolevSpaceMapEquiv_toSectionChartRealSobolevSpace he' φ τ' χ hχ β' hβ' hφ
    hχφ (s.rescaledDeformationTargetEquiv hs hso) q w

/-- The isomorphisms of the two Sobolev scales intertwine the realizations of `T_c` and `δ_c`. -/
theorem sobolevDifferentialOperatorCLM_oneFormSobolevEquiv
    (c : ℝ) (h : r - 1 + (1 : ℕ) ≤ r) (x : sectionChartRealSobolevSpace he ψ τ ζ hζ β hβ r) :
    P₁.sobolevDifferentialOperatorCLM P₃
        (s.abelianDeformationHomotopySection_mem_differentialOperators_one hs hso hjo c) h
        (oneFormSobolevEquiv P₁ he ψ τ ζ hζ β hβ hψ hζψ r x) =
      s.deformationTargetSobolevEquiv hs hso P₃ he' φ τ' χ hχ β' hβ' hφ hχφ (r - 1)
        (deformationHomotopyRealSobolev oX j hjo he ψ τ ζ hζ β hβ he' φ τ' χ hχ β' hβ' hψ hζψ c r
          x) := by
  refine (denseRange_toSectionChartRealSobolevSpace he ψ τ ζ hζ β hβ r).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [oneFormSobolevEquiv_toSectionChartRealSobolevSpace,
    SeibergWitten.deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace,
    deformationTargetSobolevEquiv_toSectionChartRealSobolevSpace,
    SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection,
    abelianDeformationHomotopySection_eq_rescaledDeformationTargetEquiv]

/-- The isomorphisms of the two Sobolev scales intertwine the realizations of `T` and `δ₀`. -/
theorem sobolevAbelianDeformationL_oneFormSobolevEquiv
    (h : r - 1 + (1 : ℕ) ≤ r) (x : sectionChartRealSobolevSpace he ψ τ ζ hζ β hβ r) :
    s.sobolevAbelianDeformationL hs P₁ P₃ h (oneFormSobolevEquiv P₁ he ψ τ ζ hζ β hβ hψ hζψ r x) =
      s.deformationTargetSobolevEquiv hs hso P₃ he' φ τ' χ hχ β' hβ' hφ hχφ (r - 1)
        (deformationHomotopyRealSobolev oX j hjo he ψ τ ζ hζ β hβ he' φ τ' χ hχ β' hβ' hψ hζψ 0 r
          x) := by
  rw [← s.sobolevDifferentialOperatorCLM_oneFormSobolevEquiv P₁ he ψ τ ζ hζ β hβ hψ hζψ hs hso hjo
    P₃ he' φ τ' χ hχ β' hβ' hφ hχφ 0 h x, sobolevAbelianDeformationL_def]
  congr 2
  exact (s.abelianDeformationHomotopySection_zero hs hso hjo).symm

/-- The isomorphism of the Sobolev spaces of the targets intertwines the complex structures
given by `j`. -/
theorem deformationTargetSobolevEquiv_deformationTargetRealSobolevComplexStructure (q : ℝ)
    (y : sectionChartRealSobolevSpace he' φ τ' χ hχ β' hβ' q) :
    s.deformationTargetSobolevEquiv hs hso P₃ he' φ τ' χ hχ β' hβ' hφ hχφ q
        (SeibergWitten.deformationTargetRealSobolevComplexStructure oX j hjo he' φ τ' χ hχ β' hβ' hφ
          hχφ q y) =
      P₃.sobolevSpaceComplexStructure
        (s.abelianDeformationTargetComplexStructure_mem_differentialOperators_zero hs hso hjo) q
        (s.deformationTargetSobolevEquiv hs hso P₃ he' φ τ' χ hχ β' hβ' hφ hχφ q y) :=
  P₃.sectionChartRealSobolevSpaceMapEquiv_sectionChartRealSobolevComplexStructure he' φ τ' χ hχ β'
    hβ' hφ hχφ (s.rescaledDeformationTargetEquiv hs hso) _ _ _
    (fun u ↦ (s.abelianDeformationTargetComplexStructure_deformationTargetEquiv hs hso hjo u).symm)
    q y

end SpinCStructure

end TauCeti
