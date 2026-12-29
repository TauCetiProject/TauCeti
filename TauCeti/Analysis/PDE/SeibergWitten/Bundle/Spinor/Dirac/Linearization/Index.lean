/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.Index
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Fredholm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Invertible

/-!
# The index of the gauge-fixed linearized Seiberg–Witten equations

Let `X` be a closed Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, let `A` be a
connection on its determinant circle bundle and `ψ` a smooth positive spinor. The gauge-fixed
linearization of the Seiberg–Witten equations at `(A, ψ)`,

`ℒ(θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`), is Fredholm from `H^(t + 1)` to `H^t`.
This file computes its index.

The index does not depend on the spinor
(`TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection_eq`), and at `ψ = 0` the
operator is the diagonal operator `T ⊕ D_A⁺`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection_zero`), for the abelian deformation
operator `T θ = (2 div θ♯, d⁺θ)` and the Dirac operator `D_A⁺ : Γ(W⁺) → Γ(W⁻)`. The index on
Sobolev spaces is the index on smooth sections
(`TauCeti.IsSectionElliptic.index_sobolevDifferentialOperatorCLM_eq_index`), which is additive on
diagonal operators (`ContMDiffSection.index_blockLinearMap_zero₁₂_zero₂₁`). So

`ind ℒ = ind T + ind D_A⁺`

(`TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection_eq_add`). When `s` induces
the orientation of `X`, the index of `T` is `b₁ - b₀ - b₂⁺`
(`TauCeti.SpinCStructure.index_abelianDeformationSection`), and the real index of `D_A⁺` is
`dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻` (`TauCeti.SpinCStructure.index_halfSpinorDiracSection`). So

`ind ℒ = (b₁ - b₀ - b₂⁺) + (dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻)`

(`TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection`), and for connected `X`,
where `b₀ = 1`,

`ind ℒ = (b₁ - 1 - b₂⁺) + (dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻)`

(`TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection_of_connectedSpace`). By the
Atiyah–Singer index theorem the second term is `2 ind_ℂ D_A⁺ = (c₁(L)² - σ(X)) / 4`, which is not
proved here; with it, for connected `X`, the index is the expected dimension
`(c₁(L)² - 2 χ(X) - 3 σ(X)) / 4` of the moduli space.

## Main results

* `TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection_eq_add`: the index of `ℒ`
  is the index of `T` plus that of `D_A⁺`, both on smooth sections.
* `TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection`: the index of `ℒ` is
  `(b₁ - b₀ - b₂⁺) + (dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻)`.
* `TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection_of_connectedSpace`: on a
  connected manifold, the index of `ℒ` is `(b₁ - 1 - b₂⁺) + (dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻)`.

## References

* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold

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
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceLinearizationIndex :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceLinearizationIndex :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The orientation of `T_x X` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1,
  SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- **The index of the gauge-fixed linearization is `ind T + ind D_A⁺`.** At every connection `A`
and every smooth positive spinor `ψ`, the index of the gauge-fixed linearization
`ℒ : H^(t + 1) → H^t` is the sum of the indices on smooth sections (`LinearMap.index`) of the
abelian deformation operator `T` and of the Dirac operator `D_A⁺`. -/
theorem index_sobolev_gaugeFixedLinearizationSection_eq_add (hA' : IsConnectionForm A')
    (ψ : Γ(W⁺)) {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    (P.sobolevDifferentialOperatorCLM P'
      (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).index =
      (s.abelianDeformationSection o hQ b hs).index +
        (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection I₀ X)
          (rfl : (-1 : ℂ) = -1) (isMetricCompatible_leviCivitaConnection I₀) hA').index := by
  -- `X` is compact, being covered by the compact supports of the finitely many cutoffs of `P`.
  have := P.compactSpace
  have hT := s.isSectionElliptic_abelianDeformationSection (o := o) (hQ := hQ) (b := b) hs
  have hD := s.isSectionElliptic_halfSpinorDiracSection (o := o) (hQ := hQ) (b := b) (ρ := ρ)
    (hρ := hρ) hs (leviCivitaConnection I₀ X) (rfl : (-1 : ℂ) = -1)
    (isMetricCompatible_leviCivitaConnection I₀) hA'
  have := hT.finiteDimensional_ker
  have := hT.finiteDimensional_coker
  have := hD.finiteDimensional_ker
  have := hD.finiteDimensional_coker
  -- The index does not depend on the spinor, and at `ψ = 0` the operator is `T ⊕ D_A⁺`.
  rw [s.index_sobolev_gaugeFixedLinearizationSection_eq hs P P' hA' hA' 0 ψ hk,
    (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' 0
      ).index_sobolevDifferentialOperatorCLM_eq_index P P' hk,
    gaugeFixedLinearizationSection_zero]
  exact ContMDiffSection.index_blockLinearMap_zero₁₂_zero₂₁ _ _

/-- **The index of the gauge-fixed linearized Seiberg–Witten equations.** Suppose that `s` induces
the orientation `om` of `X`. At every connection `A` and every smooth positive spinor `ψ`, the
gauge-fixed linearization `ℒ : H^(t + 1) → H^t` has index

`(b₁ - b₀ - b₂⁺) + (dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻)`,

for the Betti numbers of de Rham cohomology, the dimension `b₂⁺` of the harmonic self-dual two-forms
and the kernels on smooth sections of the Dirac operators of the Levi-Civita connection. -/
theorem index_sobolev_gaugeFixedLinearizationSection
    {om : Manifold.Orientation I₀ X (Fin (2 + 2))} (hso : ∀ x, o[s, x] = om.orientationAt x)
    (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    (P.sobolevDifferentialOperatorCLM P'
      (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).index =
      (finrank ℝ (deRhamCohomology I₀ X 1) - finrank ℝ (deRhamCohomology I₀ X 0) -
          finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms om).subtype) : ℤ) +
        ((finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
            (leviCivitaConnection I₀ X) (rfl : (-1 : ℂ) = -1)
            (isMetricCompatible_leviCivitaConnection I₀) hA')) : ℤ) -
          finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
            (leviCivitaConnection I₀ X) (neg_neg (1 : ℂ)).symm
            (isMetricCompatible_leviCivitaConnection I₀) hA'))) := by
  have := P.compactSpace
  rw [index_sobolev_gaugeFixedLinearizationSection_eq_add hs P P' hA' ψ hk,
    index_abelianDeformationSection hs hso,
    index_halfSpinorDiracSection hs (rfl : (-1 : ℂ) = -1) hA']

/-- **The index of the gauge-fixed linearized Seiberg–Witten equations on a connected manifold.**
Suppose that `X` is connected and that `s` induces the orientation `om` of `X`. At every connection
`A` and every smooth positive spinor `ψ`, the gauge-fixed linearization `ℒ : H^(t + 1) → H^t` has
index

`(b₁ - 1 - b₂⁺) + (dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻)`,

for the first Betti number of de Rham cohomology, the dimension `b₂⁺` of the harmonic self-dual
two-forms and the kernels on smooth sections of the Dirac operators of the Levi-Civita
connection. -/
theorem index_sobolev_gaugeFixedLinearizationSection_of_connectedSpace [ConnectedSpace X]
    {om : Manifold.Orientation I₀ X (Fin (2 + 2))} (hso : ∀ x, o[s, x] = om.orientationAt x)
    (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    (P.sobolevDifferentialOperatorCLM P'
      (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).index =
      (finrank ℝ (deRhamCohomology I₀ X 1) - 1 -
          finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms om).subtype) : ℤ) +
        ((finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
            (leviCivitaConnection I₀ X) (rfl : (-1 : ℂ) = -1)
            (isMetricCompatible_leviCivitaConnection I₀) hA')) : ℤ) -
          finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
            (leviCivitaConnection I₀ X) (neg_neg (1 : ℂ)).symm
            (isMetricCompatible_leviCivitaConnection I₀) hA'))) := by
  rw [index_sobolev_gaugeFixedLinearizationSection hs P P' hso hA' ψ hk,
    finrank_deRhamCohomology_zero, Nat.cast_one]

end TauCeti.SpinCStructure
