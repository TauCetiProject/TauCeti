/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional.CompletelyAdditive
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Orthomodular
public import TauCeti.Order.Orthomodular.Probability
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Questions in the Hilbert-space quantum model

For a bounded self-adjoint operator `Q` on a complex Hilbert space `H`, pushing its spectral
projection-valued measure forward along `Complex.re` yields a real projection-valued measure
`TauCeti.realSpectralPVM Q hQ`. Pairing it with a unit vector `ξ` gives the vector outcome law
`TauCeti.vectorOutcomeLaw Q hQ ξ`, and pairing it with a normal state `ω : TauCeti.NormalState H`
gives the normal outcome law `TauCeti.normalOutcomeLaw Q hQ ω`.

The main results characterize orthogonal projections as precisely those self-adjoint operators
whose outcome law is supported on `{0, 1}` in every unit-vector state
(`TauCeti.isStarProjection_iff_forall_vectorOutcomeLaw_pair_zero_one`), or equivalently in every
normal state (`TauCeti.isStarProjection_iff_forall_normalOutcomeLaw_pair_zero_one`).

We also record the two counterexamples showing that the stronger predicate "every Borel set has
probability `0` or `1` in every normal state" is not the projection criterion:

* on `ℂ²`, a coordinate rank-one projection assigns probability `1 / 2` to `{1}` in the
  maximally mixed normal state `TauCeti.NormalState.maximallyMixed`
  (`TauCeti.normalOutcomeLaw_starProjection_span_single_fin2_maximallyMixed`,
  giving `TauCeti.exists_isStarProjection_normalOutcomeLaw_not_mem_zero_one`);
* on any nontrivial Hilbert space, `2 • 1` is not a projection yet assigns probability `0` or `1`
  to every Borel set in every normal state (`TauCeti.normalOutcomeLaw_two_smul_one_mem_zero_one`).

## References

* G. W. Mackey, *Mathematical Foundations of Quantum Mechanics*, W. A. Benjamin, 1963.
* V. S. Varadarajan, *Geometry of Quantum Theory*, 2nd ed., Springer, 1985.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexOrder

universe u

namespace TauCeti

section NormalState

/-- A normal state on the bounded operators `B(H)`: a positive, normalized, normal complex-linear
functional on `(⊤ : VonNeumannAlgebra H).toStarSubalgebra`. -/
structure NormalState (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying linear functional on `B(H)`. -/
  toLinearMap : (⊤ : VonNeumannAlgebra H).toStarSubalgebra →ₗ[ℂ] ℂ
  /-- Nonnegative operators have nonnegative real expectation. -/
  map_nonneg : ∀ x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra,
    0 ≤ (x : H →L[ℂ] H) → 0 ≤ (toLinearMap x).re ∧ (toLinearMap x).im = 0
  /-- Normalization: the identity operator has expectation `1`. -/
  map_one' : toLinearMap 1 = 1
  /-- Normality: preserves limits of strongly convergent monotone nets. -/
  isNormal : (⊤ : VonNeumannAlgebra H).IsNormalFunctional toLinearMap

namespace NormalState

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance : FunLike (NormalState H) (⊤ : VonNeumannAlgebra H).toStarSubalgebra ℂ where
  coe ω := ω.toLinearMap
  coe_injective ω₁ ω₂ h := by
    cases ω₁
    cases ω₂
    congr
    exact LinearMap.ext (congrFun h)

@[ext]
theorem ext {ω₁ ω₂ : NormalState H}
    (h : ∀ x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra, ω₁ x = ω₂ x) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

@[simp]
theorem map_one (ω : NormalState H) : ω 1 = 1 :=
  ω.map_one'

@[simp]
theorem map_zero (ω : NormalState H) : ω 0 = 0 :=
  ω.toLinearMap.map_zero

theorem map_re_nonneg (ω : NormalState H) {x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra}
    (hx : 0 ≤ (x : H →L[ℂ] H)) : 0 ≤ (ω x).re :=
  (ω.map_nonneg x hx).1

theorem map_im_eq_zero (ω : NormalState H) {x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra}
    (hx : 0 ≤ (x : H →L[ℂ] H)) : (ω x).im = 0 :=
  (ω.map_nonneg x hx).2

/-- The vector normal state `x ↦ ⟪ξ, x ξ⟫_ℂ` associated with a unit vector `ξ`. -/
noncomputable def ofUnitVector (ξ : H) (hξ : ‖ξ‖ = 1) : NormalState H where
  toLinearMap := (⊤ : VonNeumannAlgebra H).innerLinearMap ξ ξ
  map_nonneg x hx := by
    rw [VonNeumannAlgebra.innerLinearMap_apply]
    have hnn : (0 : ℂ) ≤ ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.1 hx).inner_nonneg_right ξ
    exact ⟨(Complex.le_def.1 hnn).1, (Complex.le_def.1 hnn).2.symm⟩
  map_one' := by
    rw [VonNeumannAlgebra.innerLinearMap_apply]
    change ⟪ξ, (1 : H →L[ℂ] H) ξ⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hξ]
  isNormal := VonNeumannAlgebra.isNormalFunctional_innerLinearMap ⊤ ξ ξ

@[simp]
theorem ofUnitVector_apply (ξ : H) (hξ : ‖ξ‖ = 1)
    (x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra) :
    ofUnitVector ξ hξ x = ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ := by
  exact VonNeumannAlgebra.innerLinearMap_apply ⊤ ξ ξ x

/-- Bundle evaluation of a normal state `ω` on projections of `B(H)` as a countably additive
probability on `(⊤ : VonNeumannAlgebra H).Projection`. -/
noncomputable def toOrthomodularProbability (ω : NormalState H) :
    OrthomodularProbability (⊤ : VonNeumannAlgebra H).Projection where
  toFun p := ENNReal.ofReal (ω ⟨p, p.coe_mem⟩).re
  map_bot' := by
    have h0 : (⟨(⊥ : (⊤ : VonNeumannAlgebra H).Projection),
        (⊥ : (⊤ : VonNeumannAlgebra H).Projection).coe_mem⟩ :
        (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 0 :=
      Subtype.ext VonNeumannAlgebra.Projection.coe_bot
    rw [h0, ω.map_zero]
    simp
  map_top' := by
    have h1 : (⟨(⊤ : (⊤ : VonNeumannAlgebra H).Projection),
        (⊤ : (⊤ : VonNeumannAlgebra H).Projection).coe_mem⟩ :
        (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 1 :=
      Subtype.ext VonNeumannAlgebra.Projection.coe_top
    rw [h1, ω.map_one]
    simp
  hasSum_of_pairwise_isOrtho' q hq s hs := by
    have hortho : Pairwise fun i j ↦ ((q i : H →L[ℂ] H) * q j) = 0 := fun _ _ hij ↦
      VonNeumannAlgebra.Projection.le_compl_iff_mul_eq_zero.1 (hq hij)
    have hs_eq : s = ⨆ n, q n := hs.unique isLUB_iSup
    subst hs_eq
    have hre : HasSum (fun n ↦ (ω ⟨q n, (q n).coe_mem⟩).re)
        (ω ⟨(⨆ n, q n : (⊤ : VonNeumannAlgebra H).Projection),
          (⨆ n, q n).coe_mem⟩).re :=
      Complex.hasSum_re (ω.isNormal.hasSum_iSup hortho)
    have hnn (n : ℕ) : 0 ≤ (ω ⟨q n, (q n).coe_mem⟩).re :=
      ω.map_re_nonneg (by
        simpa only [VonNeumannAlgebra.Projection.coe_bot] using
          VonNeumannAlgebra.Projection.coe_le_coe.2 (bot_le : ⊥ ≤ q n))
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    rw [← hre.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hre.summable]

@[simp]
theorem toOrthomodularProbability_apply (ω : NormalState H)
    (p : (⊤ : VonNeumannAlgebra H).Projection) :
    ω.toOrthomodularProbability p = ENNReal.ofReal (ω ⟨p, p.coe_mem⟩).re :=
  (rfl)

end NormalState

end NormalState

namespace NormalState

/-- The maximally mixed normal state `(card ι)⁻¹ ∑ i, ⟪eᵢ, · eᵢ⟫_ℂ` on `EuclideanSpace ℂ ι`. -/
noncomputable def maximallyMixed {ι : Type*} [Fintype ι] [Nonempty ι] :
    NormalState (EuclideanSpace ℂ ι) where
  toLinearMap :=
    letI := Classical.decEq ι
    (Fintype.card ι : ℂ)⁻¹ •
      ∑ i : ι, (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι)).innerLinearMap
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  map_nonneg x hx := by
    let := Classical.decEq ι
    have hterm (i : ι) :
        0 ≤ (⟪EuclideanSpace.single i (1 : ℂ),
          (x : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (EuclideanSpace.single i 1)⟫_ℂ).re ∧
        (⟪EuclideanSpace.single i (1 : ℂ),
          (x : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (EuclideanSpace.single i 1)⟫_ℂ).im =
          0 := by
      have hnn : (0 : ℂ) ≤ ⟪EuclideanSpace.single i (1 : ℂ),
          (x : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (EuclideanSpace.single i 1)⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.1 hx).inner_nonneg_right _
      exact ⟨(Complex.le_def.1 hnn).1, (Complex.le_def.1 hnn).2.symm⟩
    have hcast : (Fintype.card ι : ℂ)⁻¹ = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, hcast,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
    simp only [VonNeumannAlgebra.innerLinearMap_apply]
    exact ⟨mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ (hterm i).1),
      by rw [Finset.sum_eq_zero fun i _ ↦ (hterm i).2, mul_zero]⟩
  map_one' := by
    let := Classical.decEq ι
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, VonNeumannAlgebra.innerLinearMap_apply,
      smul_eq_mul]
    have hsum :
        (∑ i : ι, ⟪EuclideanSpace.single i (1 : ℂ),
          ((1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι)).toStarSubalgebra) :
            EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
            (EuclideanSpace.single i 1)⟫_ℂ) = (Fintype.card ι : ℂ) := by
      simp
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  isNormal := by
    let := Classical.decEq ι
    rw [VonNeumannAlgebra.isNormalFunctional_def]
    intro κ _ _ _ x y hmono hlim
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
      (VonNeumannAlgebra.isNormalFunctional_innerLinearMap
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι))
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)).tendsto hmono hlim
    simpa only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] using
      hsum.const_mul (Fintype.card ι : ℂ)⁻¹

@[simp]
theorem maximallyMixed_apply {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι)).toStarSubalgebra) :
    maximallyMixed x =
      (Fintype.card ι : ℂ)⁻¹ *
        ∑ i : ι, ⟪EuclideanSpace.single i (1 : ℂ),
          (x : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
            (EuclideanSpace.single i 1)⟫_ℂ := by
  have hsingle (i : ι) :
      @EuclideanSpace.single ι ℂ _ (Classical.decEq ι) i 1 = EuclideanSpace.single i 1 :=
    congrArg (fun d ↦ @EuclideanSpace.single ι ℂ _ d i 1) (Subsingleton.elim _ _)
  change ((Fintype.card ι : ℂ)⁻¹ •
      ∑ i : ι, (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι)).innerLinearMap
        (@EuclideanSpace.single ι ℂ _ (Classical.decEq ι) i 1)
        (@EuclideanSpace.single ι ℂ _ (Classical.decEq ι) i 1)) x = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, VonNeumannAlgebra.innerLinearMap_apply,
    smul_eq_mul]
  simp_rw [hsingle]

end NormalState

section SpectralOutcomeLaws

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real spectral projection-valued measure of a bounded self-adjoint operator `Q`, obtained
by pushing `Q.spectralPVM` forward along `Complex.re`. -/
noncomputable def realSpectralPVM (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    ProjValMeasure ℝ H :=
  letI := hQ.isStarNormal
  Q.spectralPVM.map (fun z : spectrum ℂ Q ↦ (z : ℂ).re)
    (Complex.continuous_re.comp continuous_subtypeVal).measurable

/-- The spectral outcome law of a bounded self-adjoint operator `Q` in a vector `ξ`. -/
noncomputable def vectorOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H) : Measure ℝ :=
  (realSpectralPVM Q hQ).diag ξ

theorem vectorOutcomeLaw_apply (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H)
    {E : Set ℝ} (hE : MeasurableSet E) :
    vectorOutcomeLaw Q hQ ξ E =
      ENNReal.ofReal (⟪ξ, (realSpectralPVM Q hQ).proj E hE ξ⟫_ℂ).re := by
  have hinner := (realSpectralPVM Q hQ).inner_proj E hE ξ
  have hre := congrArg Complex.re hinner
  simp only [Complex.ofReal_re] at hre
  rw [vectorOutcomeLaw, hre, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem isProbabilityMeasure_vectorOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    {ξ : H} (hξ : ‖ξ‖ = 1) : IsProbabilityMeasure (vectorOutcomeLaw Q hQ ξ) :=
  ⟨by
    rw [vectorOutcomeLaw, (realSpectralPVM Q hQ).diag_univ ξ]
    have h : ‖ξ‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm]
      exact_mod_cast (NNReal.eq (by simpa using hξ : (‖ξ‖₊ : ℝ) = (1 : NNReal)))
    simp [h]⟩

private noncomputable def projOfMeasurable (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (E : Set ℝ) (hE : MeasurableSet E) : (⊤ : VonNeumannAlgebra H).Projection :=
  ⟨(realSpectralPVM Q hQ).proj E hE, (realSpectralPVM Q hQ).isStarProjection_proj E hE,
    VonNeumannAlgebra.mem_top⟩

private theorem projOfMeasurable_iUnion (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (E : ℕ → Set ℝ) (hE : ∀ n, MeasurableSet (E n))
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    projOfMeasurable Q hQ (⋃ n, E n) (MeasurableSet.iUnion hE) =
      ⨆ n, projOfMeasurable Q hQ (E n) (hE n) := by
  have hortho : Pairwise fun i j ↦
      ((projOfMeasurable Q hQ (E i) (hE i) : H →L[ℂ] H) *
        projOfMeasurable Q hQ (E j) (hE j)) = 0 := fun i j hij ↦
    (realSpectralPVM Q hQ).proj_mul_eq_zero_of_disjoint (hE i) (hE j) (hdisj hij)
  refine VonNeumannAlgebra.Projection.ext (ContinuousLinearMap.ext fun ξ ↦
    ext_inner_left ℂ fun η ↦ ?_)
  have h1 := ((realSpectralPVM Q hQ).hasSum_proj_of_pairwise_disjoint hE hdisj ξ).mapL
    (innerSL ℂ η)
  have h2 := (VonNeumannAlgebra.isNormalFunctional_innerLinearMap ⊤ η ξ).hasSum_iSup hortho
  simp only [innerSL_apply_apply] at h1
  simp only [VonNeumannAlgebra.innerLinearMap_apply] at h2
  exact h1.unique h2

private noncomputable def realSpectralBorelMeasure (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    OrthomodularBorelMeasure (⊤ : VonNeumannAlgebra H).Projection where
  apply := projOfMeasurable Q hQ
  apply_empty' := VonNeumannAlgebra.Projection.ext
    ((realSpectralPVM Q hQ).proj_empty.trans VonNeumannAlgebra.Projection.coe_bot.symm)
  apply_univ' := VonNeumannAlgebra.Projection.ext
    ((realSpectralPVM Q hQ).proj_univ.trans VonNeumannAlgebra.Projection.coe_top.symm)
  isOrtho_of_disjoint' hE hF hEF :=
    VonNeumannAlgebra.Projection.le_compl_iff_mul_eq_zero.2
      ((realSpectralPVM Q hQ).proj_mul_eq_zero_of_disjoint hE hF hEF)
  isLUB_iUnion' E hE hdisj := by
    rw [projOfMeasurable_iUnion Q hQ E hE hdisj]
    exact isLUB_iSup

/-- The spectral outcome law of a bounded self-adjoint operator `Q` in a normal state `ω`. -/
noncomputable def normalOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : NormalState H) : Measure ℝ :=
  ω.toOrthomodularProbability.toMeasure (realSpectralBorelMeasure Q hQ)

theorem normalOutcomeLaw_apply (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ω : NormalState H)
    {E : Set ℝ} (hE : MeasurableSet E) :
    normalOutcomeLaw Q hQ ω E =
      ENNReal.ofReal (ω ⟨(realSpectralPVM Q hQ).proj E hE, VonNeumannAlgebra.mem_top⟩).re :=
  ω.toOrthomodularProbability.toMeasure_apply (realSpectralBorelMeasure Q hQ) hE

instance isProbabilityMeasure_normalOutcomeLaw (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ω : NormalState H) : IsProbabilityMeasure (normalOutcomeLaw Q hQ ω) :=
  inferInstanceAs (IsProbabilityMeasure
    (ω.toOrthomodularProbability.toMeasure (realSpectralBorelMeasure Q hQ)))

theorem normalOutcomeLaw_ofUnitVector (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    normalOutcomeLaw Q hQ (NormalState.ofUnitVector ξ hξ) = vectorOutcomeLaw Q hQ ξ := by
  ext E hE
  rw [normalOutcomeLaw_apply Q hQ _ hE, NormalState.ofUnitVector_apply,
    vectorOutcomeLaw_apply Q hQ ξ hE]

/-! ### The projection criterion -/

private theorem mul_self_apply_eq_of_vectorOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (h : ∀ ξ : H, ‖ξ‖ = 1 → vectorOutcomeLaw Q hQ ξ {0, 1} = 1) (ξ : H) :
    (Q * Q) ξ = Q ξ := by
  let := hQ.isStarNormal
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  let u : H := ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
  have h1 : vectorOutcomeLaw Q hQ u {0, 1} = 1 := h u hu
  have hprob : IsProbabilityMeasure (vectorOutcomeLaw Q hQ u) :=
    isProbabilityMeasure_vectorOutcomeLaw Q hQ hu
  have hnull : (Q.diagMeasure u) ((fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' {0, 1})ᶜ = 0 := by
    have hmap := Measure.map_apply
      (μ := Q.diagMeasure u) (f := fun z : spectrum ℂ Q ↦ (z : ℂ).re)
      (Complex.continuous_re.comp continuous_subtypeVal).measurable hm.compl
    rw [← Set.preimage_compl, ← hmap, ← Q.spectralPVM_diag, ← ProjValMeasure.map_diag]
    exact (prob_compl_eq_zero_iff (μ := vectorOutcomeLaw Q hQ u) hm).2 h1
  have hae : ∀ᵐ z : spectrum ℂ Q ∂(Q.diagMeasure u), (z : ℂ) * (z : ℂ) - (z : ℂ) = 0 := by
    have hae' : ∀ᵐ z : spectrum ℂ Q ∂(Q.diagMeasure u),
        z ∉ ((fun w : spectrum ℂ Q ↦ (w : ℂ).re) ⁻¹' {0, 1})ᶜ :=
      measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [hae'] with z hz
    simp only [mem_compl_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_not] at hz
    rw [hQ.mem_spectrum_eq_re z.property]
    rcases hz with h0 | h0 <;> simp [h0]
  let f : BoundedBorelFunction (spectrum ℂ Q) := Q.spectrumId * Q.spectrumId - Q.spectrumId
  have hf0 : Q.borelCalculus f u = 0 := by
    rw [← Q.integral_spectralPVM, ProjValMeasure.integral_apply_eq_zero_iff, Q.spectralPVM_diag]
    filter_upwards [hae] with z hz
    simp [f, ContinuousLinearMap.spectrumId_apply, hz]
  have hsub : (Q * Q) u = Q u := sub_eq_zero.1 (by
    simpa [f, map_sub, map_mul, Q.borelCalculus_spectrumId] using hf0)
  have hscale : ξ = (‖ξ‖ : ℝ) • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hξ)]
  calc (Q * Q) ξ
      = (Q * Q) ((‖ξ‖ : ℝ) • u) := by conv_lhs => rw [hscale]
    _ = (‖ξ‖ : ℝ) • (Q * Q) u := ContinuousLinearMap.map_smul_of_tower (Q * Q) _ _
    _ = (‖ξ‖ : ℝ) • Q u := by rw [hsub]
    _ = Q ((‖ξ‖ : ℝ) • u) := (ContinuousLinearMap.map_smul_of_tower Q _ _).symm
    _ = Q ξ := by conv_rhs => rw [hscale]

private theorem normalOutcomeLaw_pair_zero_one_of_isStarProjection
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (hproj : IsStarProjection Q)
    (ω : NormalState H) : normalOutcomeLaw Q hQ ω {0, 1} = 1 := by
  let := hQ.isStarNormal
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have hsub : spectrum ℂ Q ⊆ {0, 1} := hproj.isIdempotentElem.spectrum_subset ℂ
  have hpre : (fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' {0, 1} = Set.univ := by
    ext z
    simp only [mem_preimage, mem_univ, iff_true, mem_insert_iff, mem_singleton_iff]
    rcases hsub z.property with h0 | h1
    · exact .inl (by simp [h0])
    · exact .inr (by simp [Set.mem_singleton_iff.1 h1])
  rw [normalOutcomeLaw_apply Q hQ ω hm]
  have hproj1 : (realSpectralPVM Q hQ).proj {0, 1} hm = 1 := by
    rw [realSpectralPVM, ProjValMeasure.map_proj]
    exact (Q.spectralPVM.proj_congr hpre _ MeasurableSet.univ).trans Q.spectralPVM.proj_univ
  have hone : (⟨(realSpectralPVM Q hQ).proj {0, 1} hm, VonNeumannAlgebra.mem_top⟩ :
      (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 1 := Subtype.ext hproj1
  rw [hone, ω.map_one]
  simp

/-- A bounded self-adjoint operator is an orthogonal projection if and only if its outcome law
is supported on `{0, 1}` in every unit-vector state. -/
theorem isStarProjection_iff_forall_vectorOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    IsStarProjection Q ↔ ∀ ξ : H, ‖ξ‖ = 1 → vectorOutcomeLaw Q hQ ξ {0, 1} = 1 := by
  constructor
  · intro hproj ξ hξ
    rw [← normalOutcomeLaw_ofUnitVector Q hQ ξ hξ]
    exact normalOutcomeLaw_pair_zero_one_of_isStarProjection Q hQ hproj
      (NormalState.ofUnitVector ξ hξ)
  · intro h
    exact ⟨ContinuousLinearMap.ext (mul_self_apply_eq_of_vectorOutcomeLaw_pair_zero_one Q hQ h),
      hQ⟩

/-- A bounded self-adjoint operator is an orthogonal projection if and only if its outcome law
is supported on `{0, 1}` in every normal state. -/
theorem isStarProjection_iff_forall_normalOutcomeLaw_pair_zero_one
    (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    IsStarProjection Q ↔ ∀ ω : NormalState H, normalOutcomeLaw Q hQ ω {0, 1} = 1 := by
  constructor
  · exact normalOutcomeLaw_pair_zero_one_of_isStarProjection Q hQ
  · intro h
    refine (isStarProjection_iff_forall_vectorOutcomeLaw_pair_zero_one Q hQ).2 fun ξ hξ ↦ ?_
    rw [← normalOutcomeLaw_ofUnitVector Q hQ ξ hξ]
    exact h (NormalState.ofUnitVector ξ hξ)

/-- For an orthogonal projection `Q`, the spectral projection of
`realSpectralPVM Q hQ.isSelfAdjoint` at the singleton `{1}` is `Q` itself. -/
theorem realSpectralPVM_proj_singleton_one (Q : H →L[ℂ] H) (hQ : IsStarProjection Q) :
    (realSpectralPVM Q hQ.isSelfAdjoint).proj {1} (measurableSet_singleton 1) = Q := by
  let := hQ.isSelfAdjoint.isStarNormal
  rw [realSpectralPVM, ProjValMeasure.map_proj, ← Q.borelCalculus_indicator]
  have hfun : BoundedBorelFunction.indicator ((fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' {1})
      ((Complex.continuous_re.comp continuous_subtypeVal).measurable (measurableSet_singleton 1))
      1 = Q.spectrumId := by
    ext z
    rw [BoundedBorelFunction.indicator_apply, ContinuousLinearMap.spectrumId_apply]
    rcases hQ.isIdempotentElem.spectrum_subset ℂ z.property with h0 | h1
    · simp [h0]
    · simp [Set.mem_singleton_iff.1 h1]
  rw [hfun, Q.borelCalculus_spectrumId]

/-- For an orthogonal projection `Q` and a normal state `ω`, the probability of outcome `{1}` is
the expectation `(ω Q).re`. -/
theorem normalOutcomeLaw_singleton_one_of_isStarProjection (Q : H →L[ℂ] H) (hQ : IsStarProjection Q)
    (ω : NormalState H) :
    normalOutcomeLaw Q hQ.isSelfAdjoint ω {1} =
      ENNReal.ofReal (ω ⟨Q, VonNeumannAlgebra.mem_top⟩).re := by
  rw [normalOutcomeLaw_apply Q hQ.isSelfAdjoint ω (measurableSet_singleton 1),
    realSpectralPVM_proj_singleton_one Q hQ]

/-! ### Counterexamples to the all-events `{0, 1}` predicate -/

/-- On `EuclideanSpace ℂ ι`, the coordinate rank-one projection onto `span {eᵢ}` assigns
probability `(Fintype.card ι)⁻¹` to `{1}` in the maximally mixed normal state. -/
theorem normalOutcomeLaw_starProjection_span_single_maximallyMixed
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (i : ι) :
    normalOutcomeLaw
      (Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)}).starProjection
      isStarProjection_starProjection.isSelfAdjoint
      NormalState.maximallyMixed {1} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  let U : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)}
  let Q : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := U.starProjection
  have hQ_apply (j : ι) : Q (EuclideanSpace.single j (1 : ℂ)) =
      ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ •
        EuclideanSpace.single i (1 : ℂ) :=
    Submodule.starProjection_unit_singleton ℂ (EuclideanSpace.orthonormal_single.1 i) _
  rw [normalOutcomeLaw_singleton_one_of_isStarProjection Q isStarProjection_starProjection
    NormalState.maximallyMixed, NormalState.maximallyMixed_apply]
  have hsum :
      (∑ j : ι, ⟪EuclideanSpace.single j (1 : ℂ), Q (EuclideanSpace.single j (1 : ℂ))⟫_ℂ) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [hQ_apply]
    · intro j _ hji
      simp [hQ_apply, EuclideanSpace.inner_single_left, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]

/-- On `ℂ²`, the coordinate rank-one projection onto `span {eᵢ}` assigns probability `1 / 2` to
`{1}` in the maximally mixed normal state. -/
theorem normalOutcomeLaw_starProjection_span_single_fin2_maximallyMixed (i : Fin 2) :
    normalOutcomeLaw
      (Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)}).starProjection
      isStarProjection_starProjection.isSelfAdjoint
      NormalState.maximallyMixed {1} = 1 / 2 := by
  simpa [one_div] using normalOutcomeLaw_starProjection_span_single_maximallyMixed i

/-- On `ℂ²`, there exist an orthogonal projection `Q` and a normal state `ω` for which the
probability of `{1}` is not in `{0, 1}`, obtained from the coordinate projection and
`NormalState.maximallyMixed` (probability `1 / 2`). -/
theorem exists_isStarProjection_normalOutcomeLaw_not_mem_zero_one :
    ∃ (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hQ : IsSelfAdjoint Q)
      (ω : NormalState (EuclideanSpace ℂ (Fin 2))),
      IsStarProjection Q ∧ normalOutcomeLaw Q hQ ω {1} ∉ ({0, 1} : Set ℝ≥0∞) := by
  refine ⟨(Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)}).starProjection,
    isStarProjection_starProjection.isSelfAdjoint, NormalState.maximallyMixed,
    isStarProjection_starProjection, ?_⟩
  rw [normalOutcomeLaw_starProjection_span_single_fin2_maximallyMixed 0]
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨fun h ↦ by have := congrArg ENNReal.toReal h; norm_num at this,
    fun h ↦ by have := congrArg ENNReal.toReal h; norm_num at this⟩

/-- On any nontrivial complex Hilbert space `H`, the self-adjoint operator `Q = 2 • 1` is not a
projection, yet its outcome law takes values only in `{0, 1}` on every Borel set in every normal
state. -/
theorem normalOutcomeLaw_two_smul_one_mem_zero_one [Nontrivial H] :
    ∃ hQ : IsSelfAdjoint ((2 : ℂ) • (1 : H →L[ℂ] H)),
      ¬ IsStarProjection ((2 : ℂ) • (1 : H →L[ℂ] H)) ∧
      ∀ (ω : NormalState H) {E : Set ℝ}, MeasurableSet E →
        normalOutcomeLaw ((2 : ℂ) • (1 : H →L[ℂ] H)) hQ ω E ∈ ({0, 1} : Set ℝ≥0∞) := by
  have hQ : IsSelfAdjoint ((2 : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [IsSelfAdjoint, star_smul, star_one]; norm_num
  have hspec : spectrum ℂ ((2 : ℂ) • (1 : H →L[ℂ] H)) = {2} := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact spectrum.scalar_eq (A := H →L[ℂ] H) 2
  refine ⟨hQ, ?_, ?_⟩
  · intro hproj
    have hmem : (2 : ℂ) ∈ spectrum ℂ ((2 : ℂ) • (1 : H →L[ℂ] H)) := by simp [hspec]
    have h01 := hproj.isIdempotentElem.spectrum_subset ℂ hmem
    norm_num at h01
  · intro ω E hE
    let := hQ.isStarNormal
    rw [normalOutcomeLaw_apply _ hQ ω hE]
    by_cases h2 : (2 : ℝ) ∈ E
    · have hpre : (fun z : spectrum ℂ ((2 : ℂ) • (1 : H →L[ℂ] H)) ↦ (z : ℂ).re) ⁻¹' E =
          Set.univ := by
        ext z
        have hz : (z : ℂ) = 2 := by simpa [hspec] using z.property
        simp [hz, h2]
      have h1 : (⟨(realSpectralPVM _ hQ).proj E hE, VonNeumannAlgebra.mem_top⟩ :
          (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 1 :=
        Subtype.ext (by
          rw [realSpectralPVM, ProjValMeasure.map_proj]
          exact (((2 : ℂ) • (1 : H →L[ℂ] H)).spectralPVM.proj_congr hpre _
            MeasurableSet.univ).trans ((2 : ℂ) • (1 : H →L[ℂ] H)).spectralPVM.proj_univ)
      rw [h1, ω.map_one]; simp
    · have hpre : (fun z : spectrum ℂ ((2 : ℂ) • (1 : H →L[ℂ] H)) ↦ (z : ℂ).re) ⁻¹' E =
          ∅ := by
        ext z
        have hz : (z : ℂ) = 2 := by simpa [hspec] using z.property
        simp [hz, h2]
      have h0 : (⟨(realSpectralPVM _ hQ).proj E hE, VonNeumannAlgebra.mem_top⟩ :
          (⊤ : VonNeumannAlgebra H).toStarSubalgebra) = 0 :=
        Subtype.ext (by
          rw [realSpectralPVM, ProjValMeasure.map_proj]
          exact (((2 : ℂ) • (1 : H →L[ℂ] H)).spectralPVM.proj_congr hpre _
            MeasurableSet.empty).trans ((2 : ℂ) • (1 : H →L[ℂ] H)).spectralPVM.proj_empty)
      rw [h0, ω.map_zero]; simp

end SpectralOutcomeLaws

end TauCeti
