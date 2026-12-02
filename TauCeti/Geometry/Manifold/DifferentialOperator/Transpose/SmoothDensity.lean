/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Existence
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Riemannian
import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Comparison
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Formal transposes for a smooth positive density

Let `M` be a σ-compact Hausdorff manifold without boundary, modelled on a finite-dimensional real
normed space `E`, and let `μ` be a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`) that is finite on compact sets. The formal transpose of an
operator `D` on `C^∞(M)` with respect to `μ` is an operator `Dᵗ` with
`∫ (D f) g dμ = ∫ f (Dᵗ g) dμ` whenever `f` or `g` has compact support
(`LinearMap.IsFormalTranspose`). This file proves that every differential operator of order at most
`m`, in Grothendieck's sense (`TauCeti.differentialOperators`), has a formal transpose with respect
to `μ`, again of order at most `m`
(`LinearMap.isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity`,
`LinearMap.formalTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity`), and that on
differential operators transposition with respect to `μ` is an additive involution reversing
composition, `(D₁ ∘ D₂)ᵗ = D₂ᵗ ∘ D₁ᵗ`.

No metric enters the statements. In the proof, choose a smooth Riemannian metric on `M`
(`TauCeti.nonempty_contMDiffRiemannianMetric`); its volume `dV` has a smooth positive density
(`TauCeti.hasSmoothPositiveDensity_riemannianVolume`), so `μ = e^φ dV` for a smooth function `φ`
(`TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`). With respect to `e^φ dV`
differentiation along a smooth vector field `X` has the transpose `-X - (div X + X φ)`
(`LinearMap.isFormalTranspose_vectorFieldDerivation_withDensity_exp`), of order at most one, and
every differential operator of order at most `m` has a transpose of order at most `m` as soon as
vector fields have transposes of order at most one
(`LinearMap.exists_isFormalTranspose_of_forall_vectorFieldDerivation`).

## Main results

* `LinearMap.exists_isFormalTranspose_of_hasSmoothPositiveDensity`: a differential operator of order
  at most `m` has a formal transpose of order at most `m` with respect to `μ`.
* `LinearMap.isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity`,
  `LinearMap.formalTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity`: the same for
  the chosen transpose `LinearMap.formalTranspose D μ`.
* `LinearMap.formalTranspose_formalTranspose_of_hasSmoothPositiveDensity`,
  `LinearMap.formalTranspose_add_of_hasSmoothPositiveDensity`,
  `LinearMap.formalTranspose_sub_of_hasSmoothPositiveDensity`,
  `LinearMap.formalTranspose_comp_of_hasSmoothPositiveDensity`: the algebra of transposes.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and differential operators on manifolds, transposes with
  respect to a smooth positive density).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (densities and the divergence theorem).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] {D D₁ D₂ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {m k : ℕ}

/-- With respect to a measure with a smooth positive density, differentiation along a smooth
vector field has a formal transpose of order at most one. -/
private theorem exists_isFormalTranspose_vectorFieldDerivation_of_hasSmoothPositiveDensity
    (hμ : HasSmoothPositiveDensity E μ)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯) :
    ∃ D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
        C^∞⟮𝓘(ℝ, E), M; ℝ⟯ 1,
      (vectorFieldDerivation X : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯).IsFormalTranspose
        D' μ := by
  -- An auxiliary smooth Riemannian metric on `M`.
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  -- Write `μ = e^φ dV` for its Riemannian volume `dV` and a smooth function `φ`.
  obtain ⟨ρ, hρ, hρpos, rfl⟩ := hasSmoothPositiveDensity_riemannianVolume.exists_eq_withDensity hμ
  let φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x ↦ Real.log (ρ x), hρ.log fun x ↦ (hρpos x).ne'⟩
  have hφ : (fun x ↦ ENNReal.ofReal (ρ x)) = fun x ↦ ENNReal.ofReal (Real.exp (φ x)) := by
    ext x
    simp only [φ, ContMDiffMap.coeFn_mk, Real.exp_log (hρpos x)]
  rw [hφ]
  exact ⟨_, sub_mem (neg_mem (Derivation.mem_differentialOperators_one _))
    (differentialOperators_le_succ 0 (mulLeft_mem_differentialOperators_zero _)),
    isFormalTranspose_vectorFieldDerivation_withDensity_exp X φ⟩

/-- **Transposes for a smooth positive density.** With respect to a measure with a smooth positive
density, every differential operator of order at most `m` on `C^∞(M)` has a formal transpose of
order at most `m`. -/
theorem exists_isFormalTranspose_of_hasSmoothPositiveDensity (hμ : HasSmoothPositiveDensity E μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m) :
    ∃ D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m,
      D.IsFormalTranspose D' μ :=
  exists_isFormalTranspose_of_forall_vectorFieldDerivation
    (exists_isFormalTranspose_vectorFieldDerivation_of_hasSmoothPositiveDensity hμ) hD

/-- With respect to a measure with a smooth positive density, `LinearMap.formalTranspose D μ` is a
formal transpose of a differential operator `D`. -/
theorem isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity
    (hμ : HasSmoothPositiveDensity E μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m) :
    D.IsFormalTranspose (D.formalTranspose μ) μ :=
  let ⟨_, _, h⟩ := exists_isFormalTranspose_of_hasSmoothPositiveDensity hμ hD
  h.isFormalTranspose_formalTranspose

/-- With respect to a measure with a smooth positive density, the formal transpose of a
differential operator of order at most `m` has order at most `m`. -/
theorem formalTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity
    (hμ : HasSmoothPositiveDensity E μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m) :
    D.formalTranspose μ ∈
      differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨D', hD', h⟩ := exists_isFormalTranspose_of_hasSmoothPositiveDensity hμ hD
  rwa [h.formalTranspose_eq]

/-! ### The algebra of transposes -/

/-- With respect to a measure with a smooth positive density, transposing a differential operator
twice gives it back. -/
theorem formalTranspose_formalTranspose_of_hasSmoothPositiveDensity
    (hμ : HasSmoothPositiveDensity E μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m) :
    (D.formalTranspose μ).formalTranspose μ = D := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact (isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ
    hD).formalTranspose_formalTranspose

/-- With respect to a measure with a smooth positive density, the formal transpose of a sum of
differential operators is the sum of their formal transposes. -/
theorem formalTranspose_add_of_hasSmoothPositiveDensity (hμ : HasSmoothPositiveDensity E μ)
    (hD₁ : D₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m)
    (hD₂ : D₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ k) :
    (D₁ + D₂).formalTranspose μ = D₁.formalTranspose μ + D₂.formalTranspose μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact ((isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hD₁).add
    (isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hD₂)
    (tsupport_differentialOperators_apply_subset hD₁)
    (tsupport_differentialOperators_apply_subset hD₂)
    (tsupport_differentialOperators_apply_subset
      (formalTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity hμ hD₁))
    (tsupport_differentialOperators_apply_subset
      (formalTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity hμ
        hD₂))).formalTranspose_eq

/-- With respect to a measure with a smooth positive density, the formal transpose of a
difference of differential operators is the difference of their formal transposes. -/
theorem formalTranspose_sub_of_hasSmoothPositiveDensity (hμ : HasSmoothPositiveDensity E μ)
    (hD₁ : D₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m)
    (hD₂ : D₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ k) :
    (D₁ - D₂).formalTranspose μ = D₁.formalTranspose μ - D₂.formalTranspose μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact ((isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hD₁).sub
    (isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hD₂)
    (tsupport_differentialOperators_apply_subset hD₁)
    (tsupport_differentialOperators_apply_subset hD₂)
    (tsupport_differentialOperators_apply_subset
      (formalTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity hμ hD₁))
    (tsupport_differentialOperators_apply_subset
      (formalTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity hμ
        hD₂))).formalTranspose_eq

/-- **Transposition reverses composition.** With respect to a measure with a smooth positive
density, the formal transpose of a composition of differential operators is the composition of
their formal transposes in the reverse order. -/
theorem formalTranspose_comp_of_hasSmoothPositiveDensity (hμ : HasSmoothPositiveDensity E μ)
    (hD₁ : D₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m)
    (hD₂ : D₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      C^∞⟮𝓘(ℝ, E), M; ℝ⟯ k) :
    (D₁ ∘ₗ D₂).formalTranspose μ = D₂.formalTranspose μ ∘ₗ D₁.formalTranspose μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact ((isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hD₁).comp
    (isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hD₂)
    (tsupport_differentialOperators_apply_subset hD₂)
    (tsupport_differentialOperators_apply_subset
      (formalTranspose_mem_differentialOperators_of_hasSmoothPositiveDensity hμ
        hD₁))).formalTranspose_eq

end LinearMap
