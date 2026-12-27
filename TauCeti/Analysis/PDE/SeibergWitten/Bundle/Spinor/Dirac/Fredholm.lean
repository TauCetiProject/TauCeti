/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Adjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# The `Spinᶜ` Dirac operator on Sobolev spaces is Fredholm

Let `X` be a closed Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, half-spinor
bundles `W^ε` and `W^{ε'}`, `ε' = -ε`, a smooth metric connection on `TX` and a connection `A` on
the determinant circle bundle. The chiral Dirac operator `D_A : Γ(W^ε) → Γ(W^{ε'})` is elliptic
(`TauCeti.SpinCStructure.isSectionElliptic_halfSpinorDiracSection`), so the elliptic theory of
differential operators on the Sobolev spaces of distributional sections applies to its
realizations `D_A : H^r(W^ε) → H^t(W^{ε'})`, `t + 1 ≤ r`
(`TauCeti.SpinCStructure.sobolevDiracL`). This file records the results.

* **Regularity.** A Sobolev solution of `D_A ψ = φ` with `φ` smooth is smooth, and a solution with
  `φ ∈ H^(t')` lies in `H^(t' + 1)`. The kernel of `D_A` on `H^r` is its kernel on smooth sections.
* **The Fredholm property.** `D_A : H^(t + 1)(W^ε) → H^t(W^{ε'})` is Fredholm for every real `t`.
* **Changing the connection.** Translating `A` by a smooth imaginary one-form `i θ` changes `D_A`
  by the bundle map `(i / 2) c(θ♯)`, of order zero. On `H^r → H^t` with `t + 1 ≤ r` the change is
  a compact operator, by Rellich's theorem, so it does not change the index.
* **The index.** For the Levi-Civita connection the operators `D_A^ε` and `D_A^{ε'}` are formal
  `L²` adjoints of each other for the real parts of the Hermitian metrics
  (`TauCeti.SpinCStructure.integral_re_inner_halfSpinorDiracOperator_left_eq_right`). So the
  real index of `D_A : H^(t + 1)(W^ε) → H^t(W^{ε'})` is `dim_ℝ ker D_A^ε - dim_ℝ ker D_A^{ε'}`,
  for the kernels on smooth sections; in particular it does not depend on `t`. For `ε = 1` this
  is `dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻`. The operators and their kernels are complex, so this real
  index is twice the complex index `ind_ℂ D_A^ε` (compare
  `ContinuousLinearMap.index_restrictScalars_real`); it is `2 ind_ℂ D_A⁺`, not `ind_ℂ D_A⁺`.

## Main results

* `TauCeti.SpinCStructure.exists_ofContMDiffSection_eq_of_sobolevDiracL_eq`: smooth data give
  smooth solutions.
* `TauCeti.SpinCStructure.exists_inclusion_eq_and_sobolevDiracL_eq`: elliptic regularity on the
  Sobolev scale.
* `TauCeti.SpinCStructure.ker_sobolevDiracL`: the kernel consists of smooth sections.
* `TauCeti.SpinCStructure.isFredholm_sobolevDiracL`: `D_A : H^(t + 1) → H^t` is Fredholm.
* `TauCeti.SpinCStructure.isCompactOperator_sobolevDiracL_sub`: `D_{A + iθ} - D_A` is compact.
* `TauCeti.SpinCStructure.index_sobolevDiracL_add_mpullback_proj_mapCoeff`: the index does not
  depend on the connection `A`.
* `TauCeti.SpinCStructure.index_sobolevDiracL`: its real index is
  `dim_ℝ ker D_A^ε - dim_ℝ ker D_A^{ε'}`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup MeasureTheory
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

open SquareChartPartition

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
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {κ₂ κ₄ : Type*} [Fintype κ₂] [Fintype κ₄] {ε ε' : ℂ} (hε : ε' = -ε)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ ε' →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε' x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r t : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceDiracFredholm :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceDiracFredholm :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

section Connection

variable (cov : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  -- Elaborating `cov` last keeps the norm of the model from being chosen for the fibres.
  (hcov : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ, CoordinateSpace n))
    (F := CoordinateSpace n) (V := fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
    (by exact cov))
  (hA' : IsConnectionForm A')

/-! ### Regularity -/

/-- **Smoothness of solutions of the Dirac equation.** An `H^r` section `ψ` of `W^ε` whose image
`D_A ψ` is a smooth section `φ` of `W^{ε'}` is a smooth section solving `D_A ψ = φ`. -/
theorem exists_ofContMDiffSection_eq_of_sobolevDiracL_eq (ht : t + 1 ≤ r)
    {ψ : P₂.sobolevSpace r}
    {φ : Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ ε', s.halfSpinorBundle o hQ b ρ hρ ε'⟯}
    (h : sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ ψ = P₄.ofContMDiffSection t φ) :
    ∃ ψ₀, P₂.ofContMDiffSection r ψ₀ = ψ ∧
      s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ₀ = φ := by
  rw [sobolevDiracL_def hs ht cov hcov hA' hε P₂ P₄ (by exact_mod_cast ht)] at h
  exact (s.isSectionElliptic_halfSpinorDiracSection hs cov hε hcov hA'
    ).exists_ofContMDiffSection_eq P₂ P₄ _ h

/-- **Elliptic regularity for the Dirac operator on the Sobolev scale.** If `ψ ∈ H^r(W^ε)` and
`D_A ψ` lies in `H^(t')(W^{ε'})`, then `ψ` lies in `H^(t' + 1)(W^ε)`. -/
theorem exists_inclusion_eq_and_sobolevDiracL_eq {t' : ℝ} (ht : t + 1 ≤ r) (htt' : t ≤ t')
    (hrt' : r ≤ t' + 1) {ψ : P₂.sobolevSpace r} {φ : P₄.sobolevSpace t'}
    (h : sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ ψ = P₄.inclusion htt' φ) :
    ∃ ψ' : P₂.sobolevSpace (t' + 1), P₂.inclusion hrt' ψ' = ψ ∧
      sobolevDiracL hs le_rfl cov hcov hA' hε P₂ P₄ ψ' = φ := by
  rw [sobolevDiracL_def hs ht cov hcov hA' hε P₂ P₄ (by exact_mod_cast ht)] at h
  rw [sobolevDiracL_def hs le_rfl cov hcov hA' hε P₂ P₄ (by norm_num)]
  exact (s.isSectionElliptic_halfSpinorDiracSection hs cov hε hcov hA'
    ).exists_inclusion_eq_and_sobolevDifferentialOperatorCLM_eq P₂ P₄ _ htt' (by norm_num) hrt' h

/-- **The kernel of the Dirac operator on Sobolev spaces consists of smooth sections**: it is the
image of the kernel of `D_A` on smooth sections. -/
theorem ker_sobolevDiracL (ht : t + 1 ≤ r) :
    (sobolevDiracL hs ht cov hcov hA' hε P₂ P₄).ker =
      (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA')).map
        (P₂.ofContMDiffSection r) := by
  rw [sobolevDiracL_def hs ht cov hcov hA' hε P₂ P₄ (by exact_mod_cast ht)]
  exact (s.isSectionElliptic_halfSpinorDiracSection hs cov hε hcov hA'
    ).ker_sobolevDifferentialOperatorCLM P₂ P₄ _

/-! ### The Fredholm property -/

/-- **The Dirac operator is Fredholm on Sobolev spaces**: on a closed four-manifold,
`D_A : H^(t + 1)(W^ε) → H^t(W^{ε'})` is Fredholm for every real `t`. -/
theorem isFredholm_sobolevDiracL (ht : t + 1 = r) :
    (sobolevDiracL hs ht.le cov hcov hA' hε P₂ P₄).IsFredholm := by
  rw [sobolevDiracL_def hs ht.le cov hcov hA' hε P₂ P₄ (by exact_mod_cast ht.le)]
  exact (s.isSectionElliptic_halfSpinorDiracSection hs cov hε hcov hA'
    ).isFredholm_sobolevDifferentialOperatorCLM P₂ P₄ (by exact_mod_cast ht)

/-! ### Changing the connection -/

/-- **Changing the determinant connection is a compact perturbation**: for a smooth real
one-form `θ` and `t + 1 ≤ r`, the difference `D_(A + i θ) - D_A : H^r(W^ε) → H^t(W^{ε'})` is a
compact operator. It is the bundle map `(i / 2) c(θ♯)`, bounded on `H^r`, followed by the
inclusion `H^r ⊆ H^t`, which is compact by Rellich's theorem. -/
theorem isCompactOperator_sobolevDiracL_sub (ht : t + 1 ≤ r) (θ : SmoothForm I₀ X ℝ 1)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ))) :
    IsCompactOperator (sobolevDiracL hs ht cov hcov hA'' hε P₂ P₄ -
      sobolevDiracL hs ht cov hcov hA' hε P₂ P₄) := by
  have hK := s.halfSpinorDiracSection_sub_mem_differentialOperators_zero (o := o) (hQ := hQ)
    (b := b) (ρ := ρ) (hρ := hρ) hs cov hε hcov hA' θ hA''
  have htr : t < r := by linarith
  -- The difference is the order-zero operator `K = D_(A + i θ) - D_A` on `H^r`, followed by the
  -- inclusion `H^r ⊆ H^t`; the two agree on the dense subspace of smooth sections.
  have h : sobolevDiracL hs ht cov hcov hA'' hε P₂ P₄ - sobolevDiracL hs ht cov hcov hA' hε P₂ P₄ =
      P₄.inclusion htr.le ∘L P₂.sobolevDifferentialOperatorCLM P₄ hK (by simp) := by
    refine DFunLike.coe_injective
      ((P₂.denseRange_ofContMDiffSection r).equalizer (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) (funext fun ψ ↦ ?_))
    simp only [Function.comp_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
      sobolevDiracL_ofContMDiffSection, sobolevDifferentialOperatorCLM_ofContMDiffSection,
      inclusion_ofContMDiffSection, LinearMap.sub_apply, map_sub]
  rw [h]
  exact (P₄.isCompactOperator_inclusion htr).comp_clm _

/-- **The index of the Dirac operator does not depend on the connection**: changing the
determinant connection `A` by a smooth imaginary one-form `i θ` does not change the index of
`D_A : H^(t + 1)(W^ε) → H^t(W^{ε'})`. -/
theorem index_sobolevDiracL_add_mpullback_proj_mapCoeff (ht : t + 1 = r)
    (θ : SmoothForm I₀ X ℝ 1)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ))) :
    (sobolevDiracL hs ht.le cov hcov hA'' hε P₂ P₄).index =
      (sobolevDiracL hs ht.le cov hcov hA' hε P₂ P₄).index := by
  have h := ContinuousLinearMap.index_add_of_isCompactOperator
    (isFredholm_sobolevDiracL hs hε P₂ P₄ cov hcov hA' ht)
    (isCompactOperator_sobolevDiracL_sub hs hε P₂ P₄ cov hcov hA' ht.le θ hA'')
  rwa [add_sub_cancel] at h

end Connection

/-! ### The index -/

/-- **The index of the Dirac operator on Sobolev spaces.** For the Levi-Civita connection, the
real index of `D_A : H^(t + 1)(W^ε) → H^t(W^{ε'})` is `dim_ℝ ker D_A^ε - dim_ℝ ker D_A^{ε'}`, for
the kernels on smooth sections. In particular it does not depend on `t`. Since `D_A` is complex
linear, this real index is twice its complex index `ind_ℂ D_A^ε`. -/
theorem index_sobolevDiracL (hA' : IsConnectionForm A') (ht : t + 1 = r) :
    (sobolevDiracL hs ht.le (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀)
        hA' hε P₂ P₄).index =
      (finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
          (leviCivitaConnection I₀ X) hε (isMetricCompatible_leviCivitaConnection I₀) hA')) : ℤ) -
        finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
          (leviCivitaConnection I₀ X) (neg_eq_iff_eq_neg.mp hε.symm)
          (isMetricCompatible_leviCivitaConnection I₀) hA')) := by
  -- The Riemannian volume is a measure for the Borel σ-algebra, with a smooth positive density.
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hμ : HasSmoothPositiveDensity (CoordinateSpace n) (riemannianVolume I₀ X) :=
    hasSmoothPositiveDensity_riemannianVolume
  -- The real inner products of the half-spinors are the real parts of their Hermitian ones.
  let (δ : ℂ) : InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ δ) :=
    InnerProductSpace.complexToReal
  have hre {δ : ℂ} {x : X} (u v : s.halfSpinorBundle o hQ b ρ hρ δ x) :
      ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := inner_real_eq_re_inner ℂ u v
  have hadj : (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection I₀ X) hε
      (isMetricCompatible_leviCivitaConnection I₀) hA').IsFormalAdjoint
      (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection I₀ X)
        (neg_eq_iff_eq_neg.mp hε.symm) (isMetricCompatible_leviCivitaConnection I₀) hA')
      (riemannianVolume I₀ X) := LinearMap.isFormalAdjoint_iff.2 fun ψ φ _ ↦ by
    simp only [halfSpinorDiracSection_apply, hre]
    exact integral_re_inner_halfSpinorDiracOperator_left_eq_right_of_isCompact_left s hs A' hε hA'
      ψ.contMDiff φ.contMDiff isClosed_closure.isCompact
  rw [sobolevDiracL_def hs ht.le _ _ hA' hε P₂ P₄ (by exact_mod_cast ht.le)]
  exact (s.isSectionElliptic_halfSpinorDiracSection hs _ hε _ hA'
    ).index_sobolevDifferentialOperatorCLM P₂ P₄ hμ hadj (by exact_mod_cast ht)

end TauCeti.SpinCStructure
