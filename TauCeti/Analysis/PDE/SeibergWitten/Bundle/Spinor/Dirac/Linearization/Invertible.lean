/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Cokernel
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Surjective
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Trivial

/-!
# Invertibility of the gauge-fixed linearized Seiberg–Witten equations at a large spinor

Let `X` be a closed Riemannian four-manifold with a smooth `Spinᶜ` structure, let `A` be a
connection on its determinant circle bundle, `ψ` a smooth positive spinor, and

`ℒ(θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

the gauge-fixed linearization of the Seiberg–Witten equations at `(A, ψ)`, as an elliptic operator
of order one from the sections of `Λ¹ T*X ⊕ W⁺` to those of `(ℝ ⊕ Λ⁺) ⊕ W⁻`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`).

Suppose that `|ψ|² ≥ m` and `|∇_A ψ| ≤ κ` with `12 κ < m`. Then `ℒ` is bijective on smooth
sections. Injectivity is
`TauCeti.SpinCStructure.eq_zero_of_gaugeFixedLinearization_eq_zero`. Surjectivity follows from
`TauCeti.SpinCStructure.eq_zero_of_forall_integral_inner_gaugeFixedLinearization_eq_zero`, that no
nonzero smooth section is `L²`-orthogonal to the image of `ℒ`, since the image of an elliptic
operator on a closed manifold is the orthogonal complement of the smooth sections orthogonal to it
(`TauCeti.IsSectionElliptic.surjective_iff_forall_integral_inner_eq_zero`).

For a nowhere-vanishing smooth spinor `u`, the hypothesis holds at `ψ = √r u` for all large `r`,
since `|√r u|²` grows like `r` and `|∇_A (√r u)|` like `√r`. By elliptic regularity `ℒ` is then
bijective from `H^(t + 1)` to `H^t` for every real `t`. Finally, the index of
`ℒ : H^(t + 1) → H^t` does not depend on the connection and the spinor, so it is zero at every
connection and every spinor as soon as `W⁺` has a nowhere-vanishing smooth section.

## Main results

* `TauCeti.SpinCStructure.bijective_gaugeFixedLinearizationSection`: `ℒ` is bijective on smooth
  sections when `|ψ|²` is large compared with `|∇_A ψ|`.
* `TauCeti.SpinCStructure.exists_forall_bijective_gaugeFixedLinearizationSection_sqrt_smul`: `ℒ`
  is bijective on smooth sections at `√r u` for large `r`.
* `TauCeti.SpinCStructure.exists_forall_bijective_sobolev_gaugeFixedLinearizationSection_sqrt_smul`:
  it is bijective from `H^(t + 1)` to `H^t`.
* `TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection_eq`: the index does not
  depend on the connection and the spinor.
* `TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection_eq_zero`: the index is zero
  when `W⁺` has a nowhere-vanishing smooth section.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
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
local instance instIsContinuousRiemannianBundleTangentSpaceLinearizationInvertible :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceLinearizationInvertible :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_linearizationInvertibleModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearizationInvertible (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S⁻" => o.HalfSpinModel hQ b ρ hρ (-1)
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; S⁺, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The `Spinᶜ` connection `∇_A` on `W⁺`, over the Levi-Civita connection. -/
local notation "∇⁺" => AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ 1)
  (SpinCStructure.connectionForm s hs (CovariantDerivative.orthonormalFrameConnectionForm
    (EuclideanSpace ℝ (Fin 4)) (leviCivitaConnection I₀ X)
      (isMetricCompatible_leviCivitaConnection I₀)) A')

/-- The smooth variations `(θ, φ)`, as sections of `Λ¹ T*X ⊕ W⁺`. -/
local notation "Γ(Λ¹⊕W⁺)" => Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × S⁺,
  (fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×ᵇ
    SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The one-form of a variation. -/
local notation "θ[" σ "]" => SmoothBundleForm.ofContMDiffSection
  (ContMDiffSection.fstLinearMap ℝ I₀ (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
    (fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x)
    (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ)

omit [T2Space X] [CompactSpace X] [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace I₀ x)] [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace I₀ x)] [ContMDiffFiberBundle ∞ SpinC s.P I₀ IC]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- Every smooth one-form and smooth positive spinor are the components of a smooth variation. -/
private theorem exists_variation_eq (θ : SmoothForm I₀ X ℝ 1) (φ : Γ(W⁺)) :
    ∃ σ : Γ(Λ¹⊕W⁺), θ[σ] = θ ∧ (fun x ↦ (σ x).2) = φ := by
  obtain ⟨σ, hσ⟩ := (ContMDiffSection.prodLinearEquiv ℝ I₀ _ _ ∞ _ _).surjective
    (SmoothBundleForm.toContMDiffSection θ, φ)
  rw [ContMDiffSection.prodLinearEquiv_apply, Prod.mk.injEq] at hσ
  refine ⟨σ, ?_, funext fun x ↦ ?_⟩
  · rw [hσ.1, SmoothBundleForm.ofContMDiffSection_toContMDiffSection]
  · rw [← hσ.2, ContMDiffSection.sndLinearMap_apply]

omit [T2Space X] [CompactSpace X] [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace I₀ x)] [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace I₀ x)] [ContMDiffFiberBundle ∞ SpinC s.P I₀ IC]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- A smooth variation `σ = (θ, φ)` is zero when its one-form `θ` and its spinor `φ` are. -/
theorem eq_zero_of_ofContMDiffSection_eq_zero_of_snd_eq_zero {σ : Γ(Λ¹⊕W⁺)}
    (hθ : θ[σ] = 0) (hφ : (fun x ↦ (σ x).2) = 0) : σ = 0 := by
  have hθ' := congrArg SmoothBundleForm.toContMDiffSection hθ
  rw [SmoothBundleForm.toContMDiffSection_ofContMDiffSection,
    SmoothBundleForm.zero_toContMDiffSection] at hθ'
  refine ContMDiffSection.prod_ext (𝕜' := ℝ) (by rw [hθ', map_zero])
    (ContMDiffSection.ext fun x ↦ ?_)
  rw [ContMDiffSection.sndLinearMap_apply, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply]
  exact congrFun hφ x

/-- **The gauge-fixed linearization is injective on smooth sections at a large spinor**: when
`|ψ|² ≥ m` and `|∇_(A, v) ψ| ≤ κ |v|` with `12 κ < m`. -/
theorem injective_gaugeFixedLinearizationSection (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) {m κ : ℝ} (hm : ∀ x, m ≤ ‖ψ x‖ ^ 2)
    (hκ : ∀ x v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) (hκm : 12 * κ < m) :
    Function.Injective (s.gaugeFixedLinearizationSection hs hA' ψ) := by
  refine (injective_iff_map_eq_zero _).2 fun σ hσ ↦ ?_
  obtain ⟨hθ, hφ⟩ := s.eq_zero_of_gaugeFixedLinearization_eq_zero hs h₂ hA' (θ := θ[σ])
    (φ := fun x ↦ (σ x).2) ψ.contMDiff (Bundle.Prod.contMDiff_snd.comp σ.contMDiff)
    hm hκ hκm fun x ↦ by
      rw [← s.gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization hs hA', hσ,
        ContMDiffSection.coe_zero, Pi.zero_apply]
      exact Prod.ext rfl (Prod.ext (map_zero (s.selfDualTwoVector o hQ b x)) rfl)
  exact s.eq_zero_of_ofContMDiffSection_eq_zero_of_snd_eq_zero hθ hφ

/-- **The gauge-fixed linearization is surjective on smooth sections at a large spinor**: when
`|ψ|² ≥ m` and `|∇_(A, v) ψ| ≤ κ |v|` with `6 κ < m`, every smooth section of `(ℝ ⊕ Λ⁺) ⊕ W⁻` is
the linearization of a smooth variation `(θ, φ)`. -/
theorem surjective_gaugeFixedLinearizationSection (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) {m κ : ℝ} (hm : ∀ x, m ≤ ‖ψ x‖ ^ 2)
    (hκ : ∀ x v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) (hκm : 6 * κ < m) :
    Function.Surjective (s.gaugeFixedLinearizationSection hs hA' ψ) := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hμ : HasSmoothPositiveDensity (CoordinateSpace n) (riemannianVolume I₀ X) :=
    hasSmoothPositiveDensity_riemannianVolume
  let : InnerProductSpace ℝ S⁻ := InnerProductSpace.complexToReal
  have hre {x : X} (u v : s.halfSpinorBundle o hQ b ρ hρ (-1) x) :
      ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := inner_real_eq_re_inner ℂ u v
  let g := ((Bundle.Trivial.contMDiffRiemannianMetric I₀ ∞ X ℝ).prod
    (ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ Λ⁺ (s.selfDualTwoFormBundle o hQ b))).prod
      (ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ S⁻ (s.halfSpinorBundle o hQ b ρ hρ (-1)))
  refine ((s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).surjective_iff_forall_integral_inner_eq_zero hμ _ g).2 fun w hw ↦ ?_
  let v := ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ w
  let f := ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ v
  have hf (x : X) : f x = (w x).1.1 := by simp only [f, v, ContMDiffSection.fstLinearMap_apply]
  obtain ⟨β, hβ⟩ := s.exists_smoothForm_eq_selfDualTwoVector hs
    (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ v)
  simp only [v, ContMDiffSection.fstLinearMap_apply, ContMDiffSection.sndLinearMap_apply] at hβ
  obtain ⟨hf₀, hβ₀, hχ₀⟩ := s.eq_zero_of_forall_integral_inner_gaugeFixedLinearization_eq_zero hs h₂
    hA' ψ.contMDiff hm hκ hκm (Bundle.Trivial.contMDiff_mk_iff.1 f.contMDiff).2 (β := β)
    (χ := fun x ↦ (w x).2) (fun x ↦ by rw [hβ]; exact s.selfDualTwoVector_mem_selfDualForms _)
    (Bundle.Prod.contMDiff_snd.comp w.contMDiff) fun θ φ hφ ↦ by
      obtain ⟨σ, hθ, hσ⟩ := s.exists_variation_eq (ρ := ρ) (hρ := hρ) θ ⟨φ, hφ⟩
      rw [← hw σ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have h := s.gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization hs hA' ψ σ x
      rw [hθ, hσ] at h
      simp only [ContMDiffSection.coeFn_mk] at h
      dsimp only
      rw [← h, hβ, hf, LinearIsometry.inner_map_map]
      simp only [g, ContMDiffRiemannianMetric.prod_inner,
        Bundle.Trivial.contMDiffRiemannianMetric_inner_apply,
        ContMDiffRiemannianMetric.ofInnerProductSpace_inner, hre]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (real_inner_comm _ _))
        (inner_re_symm (𝕜 := ℂ) _ _)
  refine ContMDiffSection.ext fun x ↦ Prod.ext (Prod.ext ?_ ?_) (congrFun hχ₀ x)
  · exact (hf x).symm.trans (congrFun hf₀ x)
  · refine (s.selfDualTwoVector o hQ b x).injective ?_
    rw [← hβ, hβ₀]
    exact ((alternatingFormEquiv (TangentSpace I₀ x) 2).symm.map_zero).trans
      (s.selfDualTwoVector o hQ b x).map_zero.symm

/-- **The gauge-fixed linearization is bijective on smooth sections at a large spinor**: when
`|ψ|² ≥ m` and `|∇_(A, v) ψ| ≤ κ |v|` with `12 κ < m`. -/
theorem bijective_gaugeFixedLinearizationSection (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) {m κ : ℝ} (hm : ∀ x, m ≤ ‖ψ x‖ ^ 2)
    (hκ : ∀ x v, ‖(∇⁺) ψ x v‖ ≤ κ * ‖v‖) (hκm : 12 * κ < m) :
    Function.Bijective (s.gaugeFixedLinearizationSection hs hA' ψ) := by
  refine ⟨s.injective_gaugeFixedLinearizationSection hs h₂ hA' ψ hm hκ hκm, ?_⟩
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
  · exact fun w ↦ ⟨0, ContMDiffSection.ext isEmptyElim⟩
  have hκ₀ := s.nonneg_of_forall_norm_covariantDerivative_le hs (hκ x)
  exact s.surjective_gaugeFixedLinearizationSection hs h₂ hA' ψ hm hκ (by linarith)

/-- **The gauge-fixed linearization at `√r u` is bijective for large `r`.** Let `u` be a
nowhere-vanishing smooth positive spinor on a closed four-manifold. For every sufficiently large `r`
the gauge-fixed linearization at `(A, √r u)` is bijective on smooth sections. -/
theorem exists_forall_bijective_gaugeFixedLinearizationSection_sqrt_smul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A') (u : Γ(W⁺))
    (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, Function.Bijective (s.gaugeFixedLinearizationSection hs hA' (√r • u)) := by
  obtain ⟨R, hR⟩ :=
    s.exists_forall_exists_le_norm_sqrt_smul_sq_and_norm_covariantDerivative_sqrt_smul_le_and_mul_lt
      hs hA' u.contMDiff hu₀ 12
  refine ⟨R, fun r hr ↦ ?_⟩
  obtain ⟨m, -, κ, hm, hκ, hκm⟩ := hR r hr
  exact s.bijective_gaugeFixedLinearizationSection hs h₂ hA' (√r • u) hm hκ hκm

/-! ### Sobolev spaces -/

section Sobolev

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-- **The gauge-fixed linearization at `√r u` is invertible on Sobolev spaces for large `r`.** Let
`u` be a nowhere-vanishing smooth positive spinor on a closed four-manifold. There is a threshold
`R` such that for every `r ≥ R` and every real `t` the gauge-fixed linearization at `(A, √r u)` is
bijective from `H^(t + 1)` to `H^t`. -/
theorem exists_forall_bijective_sobolev_gaugeFixedLinearizationSection_sqrt_smul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A') (u : Γ(W⁺))
    (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, ∀ {t k : ℝ} (hk : t + (1 : ℕ) = k), Function.Bijective
      (P.sobolevDifferentialOperatorCLM P'
        (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' (√r • u))
          hk.le) := by
  obtain ⟨R, hR⟩ :=
    s.exists_forall_bijective_gaugeFixedLinearizationSection_sqrt_smul hs h₂ hA' u hu₀
  exact ⟨R, fun r hr _ _ hk ↦ ((s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' _
    ).bijective_sobolevDifferentialOperatorCLM_iff P P' hk).2 (hR r hr)⟩

/-- **The index of the gauge-fixed linearization does not depend on the configuration**: the
operators `H^(t + 1) → H^t` at `(A, ψ)` and `(A', ψ')`, for two connections on the determinant
circle bundle and two smooth positive spinors, have the same index. -/
theorem index_sobolev_gaugeFixedLinearizationSection_eq
    (hA' : IsConnectionForm A') {A'' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA'' : IsConnectionForm A'') (ψ ψ' : Γ(W⁺)) {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    (P.sobolevDifferentialOperatorCLM P'
      (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA'' ψ') hk.le).index =
    (P.sobolevDifferentialOperatorCLM P'
      (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).index :=
  -- Changing the connection and the spinor changes the operator in order zero.
  (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).index_sobolevDifferentialOperatorCLM_eq_of_sub_mem P P' _
    (s.gaugeFixedLinearizationSection_sub_mem_differentialOperators_zero hs hA' hA'' ψ ψ')
      one_pos hk

/-- **The gauge-fixed linearization has index zero** when `W⁺` has a nowhere-vanishing smooth
section `u`: the index of `H^(t + 1) → H^t` is then zero at every connection `A` and every smooth
positive spinor `ψ`. -/
theorem index_sobolev_gaugeFixedLinearizationSection_eq_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A') {u : Γ(W⁺)}
    (hu₀ : ∀ x, u x ≠ 0) (ψ : Γ(W⁺)) {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    (P.sobolevDifferentialOperatorCLM P'
      (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).index =
        0 := by
  obtain ⟨R, hR⟩ :=
    s.exists_forall_bijective_sobolev_gaugeFixedLinearizationSection_sqrt_smul hs P P' h₂ hA' u
      hu₀
  have hb := hR R le_rfl hk
  rw [s.index_sobolev_gaugeFixedLinearizationSection_eq hs P P' hA' hA' (√R • u) ψ hk]
  exact ContinuousLinearMap.index_eq_zero_of_bijective _ hb

end Sobolev

end TauCeti.SpinCStructure
