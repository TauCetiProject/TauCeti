/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
public import TauCeti.MeasureTheory.Measure.HermitianPlace.NormFiber
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Disintegration
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.HermitianPlace.OrthogonalSum
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# The top quadric by the last entry of its vectors

Over a place `A`, let `X₀ ⊕ A z` be the middle block of the split space: `X₀` has an orthonormal
basis `x_i` indexed by `κ`, and `z` is orthogonal to `X₀` of norm `-N`, where `N = π * star π`. A
vector `y = ω - N⁻¹ t z` with `ω ∈ X₀` has last entry `⟨z, y⟩ = t` and norm
`⟨ω, ω⟩ - N⁻¹ t * star t`. So the vectors of norm `-N` with last entry `t` form a sphere in `X₀`, on
which the norm fibre measure lives. This file writes the measure of the whole quadric as the
integral of these measures over `t`.

The space `X₀ ⊕ A z` has any Gram matrix `T`, in any basis. The vectors `x_i` and `π⁻¹ z` enter as
the columns of a matrix `E` with `Eᴴ * T * E = fromBlocks 1 0 0 (-1)`.

The integral formula assumes that `det T` is a unit of modulus `1`, that `T` has a hyperbolic basis,
and that some s-finite kernel disintegrates the Haar measure of `A^κ` along the standard form. Such
a kernel exists if the standard form on `X₀` has a hyperbolic basis
(`TauCeti.HyperbolicBasis.exists_kernel_isDisintegration_one`). At the complex place that form is
positive definite and has none, but the kernel exists when `#κ ≥ 2`
(`TauCeti.HermitianPlace.exists_isDisintegration_complex_one`).

## Main definitions

* `TauCeti.lastEntryVector`: the vector `ω - N⁻¹ t z`, extended by zero to the split space.

## Main results

* `TauCeti.isClosedEmbedding_lastEntryVector`: for fixed `t` it is a closed embedding in `ω`;
  `TauCeti.continuous_lastEntryVector_uncurry`: it is continuous in `t` and `ω`, and additive
  (`TauCeti.lastEntryVector_add`).
* `TauCeti.star_extend_dotProduct_splitGram_mulVec_lastEntryVector`: its last entry `⟨z, y⟩` is `t`.
* `TauCeti.HermitianPlace.ae_star_lastEntryVector_dotProduct_splitGram_mulVec`: it has norm `-N` for
  almost every `ω` on the sphere `⟨ω, ω⟩ = N⁻¹ t * star t - N`, so it lies on the quadric of the
  top floor with norm `-N` (`TauCeti.HermitianPlace.ae_lastEntryVector_mem_floorQuadric`).
* `TauCeti.HyperbolicBasis.lintegral_floorQuadricMeasure_top`,
  `TauCeti.HyperbolicBasis.integrable_and_integral_floorQuadricMeasure_top`: the integral over a
  quadric of the top floor, as an iterated integral over the last entry `t` and the sphere of `t`,
  under the assumptions above; for an integrable function the integrals over the spheres are
  integrable in `t`.

## Attribution

Adapted from the riemann-hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0),
file `src/New/Spanning/Frames/StandardLevel.lean`, declaration `New.Floors.vectorOfLastEntry` (here
`TauCeti.lastEntryVector`), and file `src/New/Spanning/Frames/FiberMeasures.lean`, declarations
`New.Floors.isClosedEmbedding_vectorOfLastEntry`,
`New.Floors.IntegralPlace.ae_vectorOfLastEntry_mem_lastVectorQuadric` and
`New.Floors.HyperbolicBasis.integral_floorQuadricMeasure_top`, which descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The source works in
one lattice basis of `X₀ ⊕ A z` and compares charts of the quadrics. Here the basis is arbitrary,
and the formula follows from the uniqueness of the disintegration.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113 (1965).
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open Function (Injective)
open scoped ENNReal NNReal

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) [ContinuousStar A]
  [T2Space A] [SecondCountableTopology A] [BorelSpace A]
  {μ κ : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

section Vector

variable (ϱ : ℕ) (E : Matrix μ (κ ⊕ Unit) A) (π : Aˣ)

/-- The vector `ω - N⁻¹ t z` of the middle block, for `N = π * star π`, extended by zero to the
split space. The columns of `E` are a basis `x_i` of `X₀`, followed by `π⁻¹ z`. -/
noncomputable def lastEntryVector (t : A) (ω : κ → A) : SplitIndex ϱ μ → A :=
  Function.extend (Sum.inr ∘ Sum.inl) (E *ᵥ Sum.elim ω fun _ ↦ ↑(-(star π)⁻¹ : Aˣ) * t) 0

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] [Fintype μ]
  [DecidableEq μ] [DecidableEq κ] in
theorem lastEntryVector_def (t : A) (ω : κ → A) : lastEntryVector ϱ E π t ω =
    Function.extend (Sum.inr ∘ Sum.inl) (E *ᵥ Sum.elim ω fun _ ↦ ↑(-(star π)⁻¹ : Aˣ) * t) 0 :=
  (rfl)

omit [LocallyCompactSpace A] [ContinuousStar A] [T2Space A] [Fintype μ] [DecidableEq μ]
  [DecidableEq κ] in
/-- The vector with last entry `t` is a measurable function of `t` and `ω`. -/
theorem measurable_lastEntryVector_uncurry :
    Measurable fun p : A × (κ → A) ↦ lastEntryVector ϱ E π p.1 p.2 := by
  simp only [lastEntryVector_def]
  refine (TauCeti.MeasureTheory.measurable_extend _ _).comp (measurable_pi_iff.2 fun i ↦ ?_)
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  fun_prop

end Vector

omit [Fintype μ] [DecidableEq μ] in
private theorem injective_inr_comp_inl (ϱ : ℕ) :
    Injective (Sum.inr ∘ Sum.inl : μ → SplitIndex ϱ μ) :=
  Sum.inr_injective.comp Sum.inl_injective

omit [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [MeasureSpace A] [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]
  [DecidableEq κ] in
/-- The matrix of the middle block with columns `E`, extended by zero rows to the split space. -/
private theorem submatrix_mul_mulVec (ϱ : ℕ) (E : Matrix μ (κ ⊕ Unit) A) (x : κ ⊕ Unit → A) :
    ((1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A).submatrix id (Sum.inr ∘ Sum.inl) * E) *ᵥ x =
      Function.extend (Sum.inr ∘ Sum.inl) (E *ᵥ x) 0 := by
  rw [← mulVec_mulVec, ← mulVec_extend_zero (injective_inr_comp_inl ϱ), one_mulVec]

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] [Fintype κ]
  [DecidableEq κ] in
private theorem submatrix_mul_gram (ϱ : ℕ) (T : Matrix μ μ A) (E : Matrix μ (κ ⊕ Unit) A) :
    ((1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A).submatrix id (Sum.inr ∘ Sum.inl) * E)ᴴ *
      splitGram ϱ T * ((1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A).submatrix id
        (Sum.inr ∘ Sum.inl) * E) = Eᴴ * T * E := by
  let I := (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A).submatrix id (Sum.inr ∘ Sum.inl)
  have h : Iᴴ * splitGram ϱ T * I = T := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_one_mul_mul_submatrix_one]
    ext i j
    simp
  calc (I * E)ᴴ * splitGram ϱ T * (I * E) = Eᴴ * (Iᴴ * splitGram ϱ T * I) * E := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Eᴴ * T * E := by rw [h]

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] [Fintype μ]
  [DecidableEq μ] [DecidableEq κ] in
/-- The vectors with a given last entry add up: `y(t, ω) + y(s, ω') = y(t + s, ω + ω')`. -/
theorem lastEntryVector_add (ϱ : ℕ) (E : Matrix μ (κ ⊕ Unit) A) (π : Aˣ) (t s : A)
    (ω ω' : κ → A) :
    lastEntryVector ϱ E π t ω + lastEntryVector ϱ E π s ω' =
      lastEntryVector ϱ E π (t + s) (ω + ω') := by
  have h_inj := injective_inr_comp_inl (μ := μ) ϱ
  ext i
  simp only [lastEntryVector_def, Pi.add_apply]
  by_cases hi : ∃ a, (Sum.inr ∘ Sum.inl : μ → SplitIndex ϱ μ) a = i
  · obtain ⟨a, rfl⟩ := hi
    rw [h_inj.extend_apply, h_inj.extend_apply, h_inj.extend_apply, ← Pi.add_apply,
      ← mulVec_add]
    congr 2
    funext b
    rcases b with b | b <;> simp [mul_add]
  · simp [Function.extend_apply' _ _ _ hi]

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] [Fintype μ]
  [DecidableEq μ] [DecidableEq κ] in
/-- The vector with last entry `0` and `ω = 0` is `0`. -/
@[simp]
theorem lastEntryVector_zero (ϱ : ℕ) (E : Matrix μ (κ ⊕ Unit) A) (π : Aˣ) :
    lastEntryVector ϱ E π 0 (0 : κ → A) = 0 := by
  have h := lastEntryVector_add ϱ E π (0 : A) 0 (0 : κ → A) 0
  rw [add_zero, add_zero] at h
  exact add_eq_left.1 h

omit [LocallyCompactSpace A] [MeasureSpace A] [ContinuousStar A] [T2Space A]
  [SecondCountableTopology A] [BorelSpace A] [Fintype μ] [DecidableEq μ] [DecidableEq κ] in
/-- The vector with last entry `t` is a continuous function of `t` and `ω`. -/
theorem continuous_lastEntryVector_uncurry (ϱ : ℕ) (E : Matrix μ (κ ⊕ Unit) A) (π : Aˣ) :
    Continuous fun p : A × (κ → A) ↦ lastEntryVector ϱ E π p.1 p.2 := by
  have h_inj := injective_inr_comp_inl (μ := μ) ϱ
  refine continuous_pi fun i ↦ ?_
  simp only [lastEntryVector_def]
  by_cases hi : ∃ a, (Sum.inr ∘ Sum.inl : μ → SplitIndex ϱ μ) a = i
  · obtain ⟨a, rfl⟩ := hi
    simp only [h_inj.extend_apply, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    fun_prop
  · simp only [Function.extend_apply' _ _ _ hi]
    exact continuous_const

namespace HyperbolicBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix μ μ A} {m ϱ : ℕ}

/-- The quadric measures of the top floor, with the coordinate `z` along the last vector running
over the volume. -/
private theorem floorQuadricMeasure_top_eq (F : HyperbolicBasis T ι m)
    {u : Aˣ} (hu : T.det = u) (h_mod : distribHaarChar A u = 1)
    {E : Matrix μ (κ ⊕ Unit) A} (hE : Eᴴ * T * E = fromBlocks 1 0 0 (-1))
    (h_card : Fintype.card μ = Fintype.card (κ ⊕ Unit))
    {l : Kernel (skewAdjoint A) (κ → A)} [IsSFiniteKernel l]
    (hl : P.IsDisintegration (1 : Matrix κ κ A) volume l) (β : skewAdjoint A) :
    F.floorQuadricMeasure P ϱ ϱ β =
      ((volume ⊗ₘ l.comap (fun z : Unit → A ↦
          β - P.quadricIndex (star z ⬝ᵥ (-1 : Matrix Unit Unit A) *ᵥ z)) (by fun_prop)).map
        fun p ↦ Sum.elim p.2 p.1).map fun x ↦ Function.extend (Sum.inr ∘ Sum.inl) (E *ᵥ x) 0 := by
  have := polishSpace_of_weaklyLocallyCompactSpace A
  have h_inj := injective_inr_comp_inl (μ := μ) ϱ
  let G : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A := fromBlocks 1 0 0 (-1)
  have hG : G * G = 1 := by simp [G, fromBlocks_multiply]
  let I := (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A).submatrix id (Sum.inr ∘ Sum.inl)
  let M := I * E
  have hM : M.mulVec = fun x ↦ Function.extend (Sum.inr ∘ Sum.inl) (E *ᵥ x) 0 :=
    funext (submatrix_mul_mulVec ϱ E)
  have h_gram : Mᴴ * splitGram ϱ T * M = G := (submatrix_mul_gram ϱ T E).trans hE
  have h_left : G * (Mᴴ * splitGram ϱ T) * M = 1 := by rw [Matrix.mul_assoc, h_gram, hG]
  have h_vol : volume.map M.mulVec = floorVolume A ϱ μ ϱ := by
    have h_ext : (fun x : μ → A ↦ Function.extend (Sum.inr ∘ Sum.inl) x 0) = (I *ᵥ ·) := by
      funext x
      rw [← mulVec_extend_zero h_inj, one_mulVec]
    have hE_vol := P.measurePreserving_mulVec_of_gram_mul_self_eq_one hu h_mod h_card hE hG
    have h_comp : M.mulVec = (I *ᵥ ·) ∘ (E *ᵥ ·) := by
      funext x
      simp [M]
    rw [h_comp, ← Measure.map_map (by fun_prop) (by fun_prop), hE_vol.map_eq, ← h_ext]
    refine map_extend_zero_eq_floorVolume _ h_inj ?_
    rintro (a | i | a) <;> simp
  have h := (hl.fromBlocks_volume P isHermitian_one (J' := (-1 : Matrix Unit Unit A))
    isHermitian_one.neg).map P h_gram h_left
  rw [h_vol, hM] at h
  exact congrFun ((F.isDisintegration_floorQuadricMeasure P le_rfl hu h_mod).unique P h) β

/-- **The top quadric fibred by the last entry.** Integrating over the quadric of index `β` of the
top floor is integrating over the last entry `t`, and for each `t` over the sphere of the `ω ∈ X₀`
for which `ω - N⁻¹ t z` lies on that quadric. The factor `|π|⁻¹` is the modulus of the change of
variable from the coordinate along `π⁻¹ z` to `t`. For the vectors of norm `-N` take
`β = P.quadricIndex (-N)`.

This holds when `T` has a hyperbolic basis `F`, `det T` is a unit of modulus `1`, and some s-finite
kernel `l` disintegrates the Haar measure of `A^κ` along the standard form. The norm fibre measures
are then `l`. If the standard form has a hyperbolic basis, `l` is given by
`TauCeti.HyperbolicBasis.exists_kernel_isDisintegration_one`. -/
theorem lintegral_floorQuadricMeasure_top (F : HyperbolicBasis T ι m)
    {l : Kernel (skewAdjoint A) (κ → A)} [IsSFiniteKernel l]
    (hl : P.IsDisintegration (1 : Matrix κ κ A) volume l)
    {u : Aˣ} (hu : T.det = u) (h_mod : distribHaarChar A u = 1)
    {E : Matrix μ (κ ⊕ Unit) A} (hE : Eᴴ * T * E = fromBlocks 1 0 0 (-1))
    (h_card : Fintype.card μ = Fintype.card κ + 1) (π : Aˣ) (β : skewAdjoint A)
    {f : (SplitIndex ϱ μ → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂F.floorQuadricMeasure P ϱ ϱ β =
      (distribHaarChar A π : ℝ≥0∞)⁻¹ * ∫⁻ t, ∫⁻ ω, f (lastEntryVector ϱ E π t ω)
        ∂P.normFiberMeasure κ (β + P.quadricIndex (↑(π * star π)⁻¹ * (t * star t))) := by
  have := polishSpace_of_weaklyLocallyCompactSpace A
  have := P.isAddHaarMeasure_volume
  have := P.sigmaFinite_volume
  obtain ⟨w, hw⟩ : ∃ w : Aˣ, w = -(star π)⁻¹ := ⟨_, rfl⟩
  have h_emb : Measurable fun x : κ ⊕ Unit → A ↦
      (Function.extend (Sum.inr ∘ Sum.inl) (E *ᵥ x) 0 : SplitIndex ϱ μ → A) :=
    (TauCeti.MeasureTheory.measurable_extend _ _).comp (by fun_prop)
  -- the integrand as a function of the coordinate `a` along the last vector
  let g (p : A × (κ → A)) : ℝ≥0∞ :=
    f (Function.extend (Sum.inr ∘ Sum.inl) (E *ᵥ Sum.elim p.2 fun _ ↦ p.1) 0)
  have hg : Measurable g := by
    refine hf.comp (h_emb.comp (measurable_pi_iff.2 ?_))
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  let Φ (a : A) : ℝ≥0∞ := ∫⁻ ω, g (a, ω) ∂l (β + P.quadricIndex (star a * a))
  have hΦ : Measurable Φ :=
    hg.lintegral_kernel_prod_right' (κ := l.comap (fun a ↦ β + P.quadricIndex (star a * a))
      (by fun_prop))
  have h_index (z : Unit → A) : β - P.quadricIndex (star z ⬝ᵥ (-1 : Matrix Unit Unit A) *ᵥ z) =
      β + P.quadricIndex (star (z ()) * z ()) := by
    simp [dotProduct, neg_mulVec]
  have hw_mod : (distribHaarChar A w : ℝ≥0∞)⁻¹ = distribHaarChar A π := by
    rw [hw, distribHaarChar_neg, map_inv, distribHaarChar_star,
      ENNReal.coe_inv distribHaarChar_pos.ne', inv_inv]
  have h_norm (t : A) : star (w • t) * w • t = ↑(π * star π)⁻¹ * (t * star t) := by
    simp only [hw, Units.smul_def, smul_eq_mul, star_mul', mul_inv, Units.val_mul, Units.val_neg,
      star_neg, ← Units.coe_star, star_inv, star_star]
    ring
  rw [F.floorQuadricMeasure_top_eq P hu h_mod hE (by simpa using h_card) hl β,
    lintegral_map hf h_emb]
  refine (Measure.lintegral_map_sumElim_compProd (hf.comp h_emb)).trans ?_
  calc _ = ∫⁻ z : Unit → A, Φ (z ()) := by
        simp only [Kernel.comap_apply, h_index, Φ, g]
        -- a vector `z` indexed by `Unit` is the constant function `z ()`
        rfl
    _ = ∫⁻ a, Φ a := (volume_preserving_funUnique Unit A).lintegral_comp hΦ
    -- from the coordinate along `π⁻¹ z` to the last entry `t`
    _ = (distribHaarChar A π : ℝ≥0∞)⁻¹ * ∫⁻ t, Φ (w • t) := by
        rw [lintegral_comp_smul_eq_inv_distribHaarChar_mul, hw_mod, ENNReal.inv_mul_cancel_left
          (ENNReal.coe_ne_zero.2 distribHaarChar_pos.ne') ENNReal.coe_ne_top]
    _ = _ := by
        rw [hl.normFiberMeasure_eq]
        simp only [Φ, g, h_norm]
        simp only [← hw, lastEntryVector_def, Units.smul_def, smul_eq_mul]

/-- **The top quadric fibred by the last entry, for integrable functions**, for example continuous
functions of compact support: the integrals over the spheres are integrable in the last entry `t`,
and `|π|⁻¹` times their integral is the integral over the quadric. The hypotheses on `T` and on the
kernel `l` are those of `TauCeti.HyperbolicBasis.lintegral_floorQuadricMeasure_top`: `T` has a
hyperbolic basis `F`, `det T` is a unit of modulus `1`, and `l` is s-finite and disintegrates the
Haar measure of `A^κ` along the standard form. -/
theorem integrable_and_integral_floorQuadricMeasure_top (F : HyperbolicBasis T ι m)
    {l : Kernel (skewAdjoint A) (κ → A)} [IsSFiniteKernel l]
    (hl : P.IsDisintegration (1 : Matrix κ κ A) volume l)
    {u : Aˣ} (hu : T.det = u) (h_mod : distribHaarChar A u = 1)
    {E : Matrix μ (κ ⊕ Unit) A} (hE : Eᴴ * T * E = fromBlocks 1 0 0 (-1))
    (h_card : Fintype.card μ = Fintype.card κ + 1) (π : Aˣ) (β : skewAdjoint A)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (SplitIndex ϱ μ → A) → V}
    (hf : Integrable f (F.floorQuadricMeasure P ϱ ϱ β)) :
    Integrable (fun t ↦ ∫ ω, f (lastEntryVector ϱ E π t ω)
        ∂P.normFiberMeasure κ (β + P.quadricIndex (↑(π * star π)⁻¹ * (t * star t)))) ∧
      ∫ y, f y ∂F.floorQuadricMeasure P ϱ ϱ β =
        (distribHaarChar A π : ℝ)⁻¹ • ∫ t, ∫ ω, f (lastEntryVector ϱ E π t ω)
          ∂P.normFiberMeasure κ (β + P.quadricIndex (↑(π * star π)⁻¹ * (t * star t))) := by
  have := P.sigmaFinite_volume
  let l' : Kernel A (κ → A) :=
    l.comap (fun t ↦ β + P.quadricIndex (↑(π * star π)⁻¹ * (t * star t))) (by fun_prop)
  have h_meas := measurable_lastEntryVector_uncurry ϱ E π
  have h_eq : F.floorQuadricMeasure P ϱ ϱ β = (distribHaarChar A π)⁻¹ •
      (volume ⊗ₘ l').map fun p ↦ lastEntryVector ϱ E π p.1 p.2 := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    rw [F.lintegral_floorQuadricMeasure_top P hl hu h_mod hE h_card π β hg, hl.normFiberMeasure_eq,
      lintegral_smul_measure, lintegral_map hg h_meas,
      ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv distribHaarChar_pos.ne']
    exact congrArg _ (Measure.lintegral_compProd (μ := volume) (κ := l') (hg.comp h_meas)).symm
  rw [h_eq] at hf ⊢
  have hf' : Integrable f ((volume ⊗ₘ l').map fun p ↦ lastEntryVector ϱ E π p.1 p.2) :=
    (integrable_smul_measure
      (ENNReal.coe_ne_zero.2 (inv_ne_zero distribHaarChar_pos.ne')) ENNReal.coe_ne_top).1 hf
  have h_int := (integrable_map_measure hf'.1 h_meas.aemeasurable).1 hf'
  rw [hl.normFiberMeasure_eq]
  refine ⟨h_int.integral_measure_compProd, ?_⟩
  rw [integral_smul_nnreal_measure, integral_map h_meas.aemeasurable hf'.1,
    NNReal.smul_def, NNReal.coe_inv]
  exact congrArg _ (Measure.integral_compProd (μ := volume) (κ := l') h_int)

end HyperbolicBasis

omit [LocallyCompactSpace A] [MeasureSpace A] [ContinuousStar A] [SecondCountableTopology A]
  [BorelSpace A] in
omit [DecidableEq μ] in
/-- For a fixed last entry `t`, the vectors `ω - N⁻¹ t z` run over a closed subset of the space, in
the coordinates `ω`. -/
theorem isClosedEmbedding_lastEntryVector (ϱ : ℕ) {T : Matrix μ μ A}
    {E : Matrix μ (κ ⊕ Unit) A} (hE : Eᴴ * T * E = fromBlocks 1 0 0 (-1)) (π : Aˣ) (t : A) :
    Topology.IsClosedEmbedding (lastEntryVector ϱ E π t) := by
  classical
  let G : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A := fromBlocks 1 0 0 (-1)
  have h_left : G * (Eᴴ * T) * E = 1 := by
    rw [Matrix.mul_assoc, hE]
    simp [G, fromBlocks_multiply]
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun y i ↦ ((G * (Eᴴ * T)) *ᵥ (y ∘ Sum.inr ∘ Sum.inl)) (Sum.inl i))
    (fun ω ↦ ?_) (by fun_prop) ?_
  · have h : lastEntryVector ϱ E π t ω ∘ Sum.inr ∘ Sum.inl =
        E *ᵥ Sum.elim ω fun _ ↦ ↑(-(star π)⁻¹ : Aˣ) * t :=
      funext ((injective_inr_comp_inl ϱ).extend_apply _ _)
    ext i
    simp only [h, mulVec_mulVec, h_left, one_mulVec, Sum.elim_inl]
  · change Continuous fun ω ↦ lastEntryVector ϱ E π t ω -- eta-expand for `simp`
    simp only [lastEntryVector_def, ← submatrix_mul_mulVec]
    refine continuous_const.matrix_mulVec (continuous_pi ?_)
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] in
omit [DecidableEq μ] in
/-- The last entry `⟨z, y⟩` of the vector `y = ω - N⁻¹ t z` is `t`. The vector `z` is `π` times the
last column of `E`, extended by zero to the split space. -/
@[simp]
theorem star_extend_dotProduct_splitGram_mulVec_lastEntryVector (ϱ : ℕ) {T : Matrix μ μ A}
    {E : Matrix μ (κ ⊕ Unit) A} (hE : Eᴴ * T * E = fromBlocks 1 0 0 (-1)) (π : Aˣ) (t : A)
    (ω : κ → A) :
    star (Function.extend (Sum.inr ∘ Sum.inl) (fun i ↦ ↑π * E i (Sum.inr ())) 0) ⬝ᵥ
      splitGram ϱ T *ᵥ lastEntryVector ϱ E π t ω = t := by
  classical
  have hz : (fun i ↦ ↑π * E i (Sum.inr ())) = E *ᵥ Sum.elim 0 fun _ ↦ ↑π := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  rw [hz, lastEntryVector_def, ← submatrix_mul_mulVec, ← submatrix_mul_mulVec,
    ← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, submatrix_mul_gram, hE]
  simp only [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
  have hπ : star (π : A) * star (↑π⁻¹ : A) = 1 := by rw [← star_mul, Units.inv_mul, star_one]
  simp [dotProduct, neg_mulVec, ← mul_assoc, hπ]

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] in
omit [DecidableEq μ] in
/-- The norm of `ω - N⁻¹ t z` is `⟨ω, ω⟩ - N⁻¹ t * star t`. -/
theorem star_lastEntryVector_dotProduct_splitGram_mulVec (ϱ : ℕ) {T : Matrix μ μ A}
    {E : Matrix μ (κ ⊕ Unit) A} (hE : Eᴴ * T * E = fromBlocks 1 0 0 (-1)) (π : Aˣ) (t : A)
    (ω : κ → A) :
    star (lastEntryVector ϱ E π t ω) ⬝ᵥ splitGram ϱ T *ᵥ lastEntryVector ϱ E π t ω =
      star ω ⬝ᵥ ω - ↑(π * star π)⁻¹ * (t * star t) := by
  classical
  rw [lastEntryVector_def, ← submatrix_mul_mulVec,
    ← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, submatrix_mul_gram, hE]
  simp only [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
  simp [dotProduct, neg_mulVec]
  ring

omit [DecidableEq μ] in
/-- For almost every `ω` on the sphere `⟨ω, ω⟩ = N⁻¹ t * star t - N`, the vector `ω - N⁻¹ t z`
lies on the quadric of the vectors of norm `-N`. -/
theorem HermitianPlace.ae_star_lastEntryVector_dotProduct_splitGram_mulVec (ϱ : ℕ)
    {T : Matrix μ μ A} {E : Matrix μ (κ ⊕ Unit) A} (hE : Eᴴ * T * E = fromBlocks 1 0 0 (-1))
    (π : Aˣ) (t : A) :
    ∀ᵐ ω ∂P.normFiberMeasure κ
        (P.quadricIndex (↑(π * star π)⁻¹ * (t * star t) - ↑(π * star π))),
      star (lastEntryVector ϱ E π t ω) ⬝ᵥ splitGram ϱ T *ᵥ lastEntryVector ϱ E π t ω =
        -↑(π * star π) := by
  have hN : IsSelfAdjoint (π * star π) := .mul_star_self π
  have h_coe {v : Aˣ} (hv : IsSelfAdjoint v) : IsSelfAdjoint (v : A) := by
    rw [isSelfAdjoint_iff, ← Units.coe_star, hv.star_eq]
  have hr : IsSelfAdjoint (↑(π * star π)⁻¹ * (t * star t) - ↑(π * star π) : A) :=
    ((h_coe hN.inv).mul (.mul_star_self t)).sub (h_coe hN)
  filter_upwards [P.ae_normFiberMeasure_quadricIndex κ hr] with ω hω
  rw [star_lastEntryVector_dotProduct_splitGram_mulVec ϱ hE, hω]
  ring

omit [DecidableEq μ] in
/-- For almost every `ω` on the sphere `⟨ω, ω⟩ = N⁻¹ t * star t - N`, the vector `ω - N⁻¹ t z`
lies on the quadric of the top floor `ϱ` with norm `-N`. -/
theorem HermitianPlace.ae_lastEntryVector_mem_floorQuadric (ϱ : ℕ) {T : Matrix μ μ A}
    {E : Matrix μ (κ ⊕ Unit) A} (hE : Eᴴ * T * E = fromBlocks 1 0 0 (-1)) (π : Aˣ) (t : A) :
    ∀ᵐ ω ∂P.normFiberMeasure κ
        (P.quadricIndex (↑(π * star π)⁻¹ * (t * star t) - ↑(π * star π))),
      lastEntryVector ϱ E π t ω ∈ floorQuadric ϱ ϱ T (-↑(π * star π)) := by
  filter_upwards [P.ae_star_lastEntryVector_dotProduct_splitGram_mulVec ϱ hE π t] with ω hω
  refine mem_floorQuadric.2 ⟨fun i hi ↦ ?_, hω⟩
  rw [lastEntryVector_def, Function.extend_apply']
  · rfl
  rintro ⟨a, rfl⟩
  simp at hi

end TauCeti
