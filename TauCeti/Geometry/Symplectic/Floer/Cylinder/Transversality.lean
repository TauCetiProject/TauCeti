/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cylinder.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Strip
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.Topology.Algebra.Order.Floor

/-!
# Hamiltonian variations make the operator of a Floer cylinder in a manifold onto

Let `M` be a manifold with a nondegenerate two-form `σ`, for example a symplectic manifold, and let
`u` be a map of the cylinder `ℝ × S¹` into `M` which converges at the ends to nondegenerate
one-periodic orbits, not necessarily contractible. The almost complex structures and the
Hamiltonian perturbation on the cylinder may depend on both coordinates, as they do for the
cylinders which define continuation maps. Read in a unitary frame, the linearized Floer operator
along `u` is a Fredholm operator `D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` for `2 ≤ p < ∞`
(`TauCeti.Floer.IsUnitaryCylinderFrame.isFredholm_jetOperator_floerFrameConformalJetCoeff`). It need
not be onto. For data depending on `s`, transversality is achieved by varying the perturbation on a
compact part of the cylinder.

This file proves that finitely many such variations suffice for a given `u`. The cylinder is
represented by its fundamental domain `ℝ × [0, 1]`, and the variations are supported near the graph
of `u` over a nonempty open subset `O` of the open strip `ℝ × (0, 1)`.

## Main results

* `exists_surjective_coprod_frameHamiltonianVariationsOn_cylinder`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: when the range of `D_u` on `W^{1,p}(ℝ × S¹, F)` has
  finite codimension, for instance when `D_u` is Fredholm, and `1 < p < ∞`, there are Hamiltonian
  variations `y₁, …, y_N` for which `(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ` maps `W^{1,p}(ℝ × S¹, F) × ℝᴺ`
  onto `Lᵖ(ℝ × S¹, F)`.
* `TauCeti.Floer.IsUnitaryCylinderFrame.exists_surjective_coprod_frameHamiltonianVariationsOn`: this
  holds for cylinders between nondegenerate orbits, for `2 ≤ p < ∞`.

The map `(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ` is the linearization at `(u, 0)` of the Floer operator of the
family of perturbations `K_s + ∑ cᵢ δKᵢ`. The map `u` may be constant on `O`.

For a symplectic vector space in place of `M` see
`TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective`, and for planes and pairs of pants in
a manifold `TauCeti.Geometry.Symplectic.Floer.Plane.Transversality.Manifold` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality`.

## Method

On the strip, a closed subspace of finite codimension in `Lᵖ(ℝ × [0, 1], F)` which contains `D_u ξ`
for all `ξ` with compact support in the open strip spans the whole space together with the
Hamiltonian variations
(`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Strip`). A map with compact
support in the open strip extends periodically to a section over the cylinder, so the range of `D_u`
on `W^{1,p}(ℝ × S¹, F)` is such a subspace.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Section 8.1.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Filter MeasureTheory TauCeti.Manifold
open TauCeti.StripSobolev (stripMeasure)
open scoped Topology Manifold ENNReal

namespace TauCeti

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-! ### The cylinder -/

namespace SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)}
  (hM : MemLp (ω.floerFrameConformalJetCoeff cov (fun _ ↦ 1) J Ks Kt u Φ) ∞ stripMeasure)
  {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
  (hΦ : ∀ v, ContinuousOn (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) O)
  (hΦi : ∀ z ∈ O, (Φ z).IsInvertible) {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z))

include hω hM hO hOne hOS hΦ hΦi hW

/-- **Finitely many Hamiltonian variations make the linearized operator on the cylinder onto.** Let
`1 < p < ∞`, let `u` be a map into a manifold with a nondegenerate two-form and `Φ` a frame along
`u`, and let `D_u` be the operator on jets with the coefficient field
`TauCeti.SmoothTwoForm.floerFrameConformalJetCoeff` for the weight `1`, assumed essentially bounded.
It is the linearized Floer operator along `u` read in the frame when `Φ` is invertible,
differentiable and carries `i` to `J` along `u`
(`TauCeti.SmoothTwoForm.apply_floerFrameConformalJetCoeff_jet`), as the unitary frames of
`TauCeti.Floer.IsUnitaryCylinderFrame` do. Suppose that the range of `D_u` on `W^{1,p}(ℝ × S¹, F)`
has finite codimension, as it does when `D_u` is Fredholm; its kernel may be infinite-dimensional.
Let the frame be continuous and invertible over a nonempty open subset `O` of the open strip
`ℝ × (0, 1)`, and let `W` be a neighbourhood of the graph of `u` over `O`. Then there are finitely
many Hamiltonian variations `y₁, …, y_N` supported in `W` such that `(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ` maps
`W^{1,p}(ℝ × S¹, F) × ℝᴺ` onto `Lᵖ(ℝ × S¹, F)`. -/
theorem exists_surjective_coprod_frameHamiltonianVariationsOn_cylinder (hp : 1 < p) (hpt : p ≠ ∞)
    (hD : ((jetOperator p stripMeasure
      (ω.floerFrameConformalJetCoeff cov (fun _ ↦ 1) J Ks Kt u Φ)).comp
        (CylinderSobolev.W1p F p).subtypeL).range.CoFG) :
    ∃ (N : ℕ) (y : Fin N → Lp F p stripMeasure),
      (∀ i, y i ∈ ω.frameHamiltonianVariationsOn (univ ×ˢ Icc (0 : ℝ) 1) p Φ W) ∧
      Surjective (((jetOperator p stripMeasure
        (ω.floerFrameConformalJetCoeff cov (fun _ ↦ 1) J Ks Kt u Φ)).comp
          (CylinderSobolev.W1p F p).subtypeL).coprod
            (Fintype.linearCombination ℝ y).toContinuousLinearMap) := by
  have hspan := hω.sup_span_frameHamiltonianVariationsOn_strip_eq_top hM hO hOne hOS hΦ hΦi hW hp
    hpt (ContinuousLinearMap.isClosed_range_of_finite_coker _) hD fun ξ f hξ hξc hξS hf ↦ ?_
  · obtain ⟨N, y, hy, hsurj⟩ := LinearMap.exists_surjective_coprod_fintypeLinearCombination hspan
    refine ⟨N, y, hy, ?_⟩
    rwa [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coprod,
      LinearMap.coe_toContinuousLinearMap]
  -- The periodization of `ξ` is a test section of the cylinder, agreeing with `ξ` near every point
  -- of the open strip, which carries the strip measure.
  let ξp : CylinderSobolev.testSection F :=
    ⟨_, CylinderSobolev.comp_fract_mem_testSection hξ hξc hξS⟩
  refine ⟨⟨StripSobolev.jetLp p (CylinderSobolev.testSection F) ξp,
    StripSobolev.jetLp_mem_jetClosure ξp⟩, congrArg _ (Lp.ext ?_)⟩
  filter_upwards [hf, StripSobolev.coeFn_jetLp p ξp, StripSobolev.ae_mem_openStrip]
    with z h₁ h₂ hz
  have h : (ξp : ℝ × ℝ → F) =ᶠ[𝓝 z] ξ := apply_fract_snd_eventuallyEq_self hz.2
  rw [ContinuousLinearMap.coe_coe, Submodule.subtypeL_apply, h₁, h₂, StripSobolev.jet_apply,
    StripSobolev.jet_apply, h.fderiv_eq, h.eq_of_nhds]

end SmoothTwoForm.IsNondegenerate

/-! ### Cylinders between nondegenerate orbits -/

namespace Floer.IsUnitaryCylinderFrame

open SmoothTwoForm

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M}
  {J : ℝ × ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} {Ks Kt : ℝ × ℝ → M → ℝ}
  {u : ℝ × ℝ → M} {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
  {Θ₀ Θ₁ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ₀ Ψ₁ : ℝ → F →L[ℝ] E}
  {x₀ : periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 1}
  {x₁ : periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 1}

/-- **Finitely many Hamiltonian variations make the linearized operator of a Floer cylinder in a
manifold onto.** Let `σ` be a nondegenerate two-form on `M`, let the almost complex structures `J`
and the perturbation `Ks ds + Kt dt` on the cylinder be one-periodic in `t`, with `J` of class `C¹`
and `Ks`, `Kt` of class `C²` near the graph of a map `u`, and let `χ` be a unitary frame along `u`.
Suppose that `u`, with this frame, converges at the ends `s → -∞` and `s → ∞` to one-periodic
orbits `x₀` and `x₁`, not necessarily contractible, of `C³` Hamiltonians, nondegenerate as fixed
points of the time-one maps (`TauCeti.Floer.IsUnitaryOrbitEnd`). The data may depend on `s`, as for
continuation maps.

Let `2 ≤ p < ∞`, and let `D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` be the linearized Floer operator
along `u` for a torsion-free connection, read in the frame `χ`. Then for every nonempty open subset
`O` of the open strip `ℝ × (0, 1)` and every neighbourhood `W` of the graph of `u` over `O` there
are finitely many Hamiltonian variations `y₁, …, y_N` supported in `W`, the classes of the fields
`-X_{δKᵢ}(u)` read in the frame for smooth `δKᵢ` with compact support in `W`, such that
`(ξ, c) ↦ D_u ξ + ∑ cᵢ yᵢ` maps `W^{1,p}(ℝ × S¹, F) × ℝᴺ` onto `Lᵖ(ℝ × S¹, F)`. If `W` lies over the
open strip, the `δKᵢ` extend periodically to variations of the perturbation on the cylinder. -/
theorem exists_surjective_coprod_frameHamiltonianVariationsOn
    (hχ : IsUnitaryCylinderFrame σ J u χ) (hσ : σ.IsNondegenerate)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)] (htor : cov.IsTorsionFree)
    (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry Kt) (z, u z))
    (hJp : ∀ z, J (z + (0, 1)) = J z) (hKsp : ∀ z, Ks (z + (0, 1)) = Ks z)
    (hKtp : ∀ z, Kt (z + (0, 1)) = Kt z)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H₁))
    (hx₀ : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₀ t)) 0 1) (x₀.val 0))
    (hx₁ : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H₁ t)) 0 1) (x₁.val 0))
    (h₀ : IsUnitaryOrbitEnd σ J Ks Kt u χ atBot H₀ J₀ x₀.val Θ₀ Ψ₀)
    (h₁ : IsUnitaryOrbitEnd σ J Ks Kt u χ atTop H₁ J₁ x₁.val Θ₁ Ψ₁)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hpt : p ≠ ∞)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × M)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (N : ℕ) (y : Fin N → Lp F p stripMeasure),
      (∀ i, y i ∈ σ.frameHamiltonianVariationsOn (univ ×ˢ Icc (0 : ℝ) 1) p
        (fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z))) W) ∧
      Surjective (((jetOperator p stripMeasure (σ.floerFrameConformalJetCoeff cov (fun _ ↦ 1)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        fun z ↦ (χ z : F →L[ℝ] TangentSpace I (u z)))).comp
          (CylinderSobolev.W1p F p).subtypeL).coprod
            (Fintype.linearCombination ℝ y).toContinuousLinearMap) :=
  hσ.exists_surjective_coprod_frameHamiltonianVariationsOn_cylinder
    (hχ.memLp_top_floerFrameConformalJetCoeff hσ cov htor hJ hKs hKt hJp hKsp hKtp hH₀ hH₁ h₀ h₁)
    hO hOne hOS (fun v ↦ (hχ.contMDiff v).continuous.continuousOn)
    (fun _ _ ↦ ContinuousLinearMap.isInvertible_equiv) hW (ENNReal.one_lt_two.trans_le hp2) hpt
    (hχ.isFredholm_jetOperator_floerFrameConformalJetCoeff hσ cov htor hJ hKs hKt hJp hKsp hKtp hH₀
      hH₁ hx₀ hx₁ h₀ h₁ hp2 hpt).finite_coker

end Floer.IsUnitaryCylinderFrame

end TauCeti
