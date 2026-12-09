/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Fourier.HaagerupZsido.Fourier
import TauCeti.Analysis.Fourier.HaagerupZsido.Mass
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# A finite unitary representation of the inverse Sylvester operator

For symmetric operators on finite-dimensional complex inner product spaces with spectra
separated by `δ > 0`, the map sending a right-hand side `C` to `δ` times the solution of
`A X - X B = C` is a finite linear combination of actions `C ↦ U C V` by pairs of
unitaries. The sum of the absolute values of the coefficients is at most `π / 2`.
The same coefficients and operators work for every right-hand side.

The integral representation is the bounded case of Albeverio, Makarov and Motovilov,
*Graph subspaces and the spectral shift function*, Theorem 2.7, formula (2.12)
(<https://arxiv.org/abs/math/0105142v3>). Its identification on rank-one operators uses
`TauCeti.HaagerupZsido.integral_exp_mul_I_mul_reciprocalKernel`, and the compactness of
the convex hull of the unitary actions gives the finite representation.
-/

open Complex (I norm_real ofReal_ne_zero conj_I conj_ofReal)
open Filter InnerProductSpace MeasureTheory Module.End NormedSpace Set
open TauCeti.HaagerupZsido
open scoped ComplexInnerProductSpace ENNReal NNReal

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "Operators" => (F →L[ℂ] E)

-- The normed group instance for this iterated operator space is needed to elaborate
-- integrability without a deep instance search through the two operator space topologies.
noncomputable local instance : NormedAddCommGroup (Operators →L[ℂ] Operators) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The two-sided action on operators used in the kernel integral. -/
private noncomputable abbrev unitaryAction (U : E →L[ℂ] E) (V : F →L[ℂ] F) :
    Operators →L[ℂ] Operators :=
  (compL ℂ F E E U).comp ((compL ℂ F F E).flip V)

private theorem norm_unitaryAction_le [CompleteSpace E] [CompleteSpace F]
    (U : unitary (E →L[ℂ] E)) (V : unitary (F →L[ℂ] F)) :
    ‖unitaryAction (U : E →L[ℂ] E) (V : F →L[ℂ] F)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro X
  simp only [unitaryAction, comp_apply, compL_apply, flip_apply, one_mul]
  exact (opNorm_comp_le _ _).trans <| by
    calc
      ‖(U : E →L[ℂ] E)‖ * ‖X ∘L (V : F →L[ℂ] F)‖ ≤ ‖X ∘L (V : F →L[ℂ] F)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary U.property)
      _ ≤ ‖X‖ := (opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary V.property))

/-- Average the phase-corrected integrand against the absolute mass of the kernel. -/
private theorem normalized_integral_reciprocalKernel_smul_mem
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G] [CompleteSpace G] {s : Set G}
    (hs : Convex ℝ s) (hclosed : IsClosed s) {f : ℝ → G}
    (hf : Integrable fun t ↦ reciprocalKernel t • f t)
    (hmem : ∀ t, (reciprocalKernel t / (‖reciprocalKernel t‖ : ℂ)) • f t ∈ s) :
    (Real.pi / 2)⁻¹ • (∫ t, reciprocalKernel t • f t) ∈ s := by
  let w : ℝ → ℝ≥0 := fun t ↦ ‖reciprocalKernel t‖₊
  let μ : Measure ℝ := volume.withDensity (fun t ↦ ↑(w t))
  let g (t : ℝ) : G := (reciprocalKernel t / (‖reciprocalKernel t‖ : ℂ)) • f t
  have hw : Measurable w := measurable_reciprocalKernel.nnNorm
  have hg (t : ℝ) : (w t : ℝ) • g t = reciprocalKernel t • f t := by
    simp only [g, w, coe_nnNorm, ← smul_assoc, Complex.real_smul]
    by_cases ht : reciprocalKernel t = 0
    · simp [ht]
    · rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht))]
  have hmass : μ.real univ = Real.pi / 2 := by
    rw [withDensity_real_apply_eq_integral (μ := volume) hw.coe_nnreal_ennreal.aemeasurable
      (Eventually.of_forall fun _ _ ↦ ENNReal.coe_lt_top) MeasurableSet.univ.nullMeasurableSet,
      Measure.restrict_univ]
    exact integral_norm_reciprocalKernel
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity (ne_of_lt integrable_reciprocalKernel.hasFiniteIntegral)
  let : NeZero μ := ⟨fun h ↦ (by positivity : 0 < Real.pi / 2).ne
    (by simpa [h] using hmass)⟩
  have hint : Integrable g μ := (integrable_withDensity_iff_integrable_coe_smul hw).2
    (hf.congr (Eventually.of_forall fun t ↦ (hg t).symm))
  have havg := hs.average_mem hclosed (Eventually.of_forall hmem) hint
  have heq : (∫ t, g t ∂μ) = ∫ t, reciprocalKernel t • f t :=
    (integral_withDensity_eq_integral_smul (μ := volume) hw g).trans
      (integral_congr_ae (Eventually.of_forall hg))
  rwa [average_eq, hmass, heq] at havg

private noncomputable abbrev unitaryAtoms [CompleteSpace E] [CompleteSpace F] :
    Metric.closedBall (0 : ℂ) 1 × (unitary (E →L[ℂ] E) × unitary (F →L[ℂ] F)) →
      Operators →L[ℂ] Operators :=
  fun p ↦ (p.1 : ℂ) • unitaryAction (p.2.1 : E →L[ℂ] E) (p.2.2 : F →L[ℂ] F)

private theorem isClosed_convexHull_range_unitaryAtoms
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    IsClosed (convexHull ℝ (range (unitaryAtoms (E := E) (F := F)))) := by
  let : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper ℂ _
  let : ProperSpace (F →L[ℂ] F) := FiniteDimensional.proper ℂ _
  have hcompact : IsCompact (range (unitaryAtoms (E := E) (F := F))) :=
    isCompact_range (by unfold unitaryAtoms; fun_prop)
  let : IsBoundedSMul ℝ (Operators →L[ℂ] Operators) :=
    (ContinuousLinearMap.toNormedSpace : NormedSpace ℝ _).toIsBoundedSMul
  let : ContinuousSMul ℝ (Operators →L[ℂ] Operators) := IsBoundedSMul.continuousSMul
  let : FiniteDimensional ℝ (Operators →L[ℂ] Operators) :=
    FiniteDimensional.trans ℝ ℂ (Operators →L[ℂ] Operators)
  exact (hcompact.convexHull (𝕜 := ℝ)).isClosed

private theorem phase_smul_unitaryAction_mem_range
    [CompleteSpace E] [CompleteSpace F]
    (U : unitary (E →L[ℂ] E)) (V : unitary (F →L[ℂ] F)) (z : ℂ) :
    (z / (‖z‖ : ℂ)) • unitaryAction (U : E →L[ℂ] E) (V : F →L[ℂ] F) ∈
      range (unitaryAtoms (E := E) (F := F)) := by
  have hz : z / (‖z‖ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  exact ⟨(⟨_, hz⟩, U, V), rfl⟩

private theorem integral_reciprocalKernel_smul_mem_convexHull
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (U : ℝ → unitary (E →L[ℂ] E)) (V : ℝ → unitary (F →L[ℂ] F))
    (hint : Integrable fun t ↦ reciprocalKernel t •
      unitaryAction (U t : E →L[ℂ] E) (V t : F →L[ℂ] F)) :
    (Real.pi / 2)⁻¹ • (∫ t, reciprocalKernel t •
      unitaryAction (U t : E →L[ℂ] E) (V t : F →L[ℂ] F)) ∈
      convexHull ℝ (range (unitaryAtoms (E := E) (F := F))) := by
  let : CompleteSpace (Operators →L[ℂ] Operators) := FiniteDimensional.completeSpace ℂ _
  let : NormedSpace ℂ (Operators →L[ℂ] Operators) := ContinuousLinearMap.toNormedSpace
  let : NormedSpace ℝ (Operators →L[ℂ] Operators) := ContinuousLinearMap.toNormedSpace
  let : IsScalarTower ℝ ℂ (Operators →L[ℂ] Operators) := ContinuousLinearMap.isScalarTower
  let orbit := range (unitaryAtoms (E := E) (F := F))
  exact normalized_integral_reciprocalKernel_smul_mem (G := Operators →L[ℂ] Operators)
    (convex_convexHull ℝ orbit) (isClosed_convexHull_range_unitaryAtoms (E := E) (F := F))
    hint (fun t ↦ subset_convexHull ℝ orbit (phase_smul_unitaryAction_mem_range (U t) (V t) _))

private theorem exists_sum_unitary_comp_integral
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (U : ℝ → unitary (E →L[ℂ] E)) (V : ℝ → unitary (F →L[ℂ] F))
    (hint : Integrable fun t ↦ reciprocalKernel t •
      unitaryAction (U t : E →L[ℂ] E) (V t : F →L[ℂ] F)) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (L : Fin n → unitary (E →L[ℂ] E))
      (R : Fin n → unitary (F →L[ℂ] F)), ∑ i, ‖c i‖ ≤ Real.pi / 2 ∧
      ∀ C : Operators, ∑ i, c i • ((L i : E →L[ℂ] E) ∘L C ∘L (R i : F →L[ℂ] F)) =
        (∫ t, reciprocalKernel t • unitaryAction (U t : E →L[ℂ] E) (V t : F →L[ℂ] F)) C := by
  classical
  obtain ⟨ι, _, w, z, hw, hsum, hz, hcomb⟩ :=
    mem_convexHull_iff_exists_fintype.mp (integral_reciprocalKernel_smul_mem_convexHull U V hint)
  choose q hq using hz
  have hz' (i : ι) : z i = ((q i).1 : ℂ) •
      unitaryAction ((q i).2.1 : E →L[ℂ] E) ((q i).2.2 : F →L[ℂ] F) := (hq i).symm
  let e := (Fintype.equivFin ι).symm
  let c (i : ι) : ℂ := (↑((Real.pi / 2) * w i) : ℂ) * (q i).1
  refine ⟨Fintype.card ι, c ∘ e, (fun i ↦ (q i).2.1) ∘ e, (fun i ↦ (q i).2.2) ∘ e, ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [e.sum_comp (fun i ↦ ‖c i‖)]
    calc
      ∑ i, ‖c i‖ ≤ ∑ i, (Real.pi / 2) * w i := Finset.sum_le_sum fun i _ ↦ by
        dsimp only [c]
        have hn : 0 ≤ (Real.pi / 2) * w i := mul_nonneg (by positivity) (hw i)
        rw [norm_mul, norm_real, Real.norm_of_nonneg hn]
        exact mul_le_of_le_one_right hn (by
          simpa only [Metric.mem_closedBall, dist_zero_right] using (q i).1.property)
      _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
  · intro C
    simp only [Function.comp_apply]
    rw [e.sum_comp (fun i ↦ c i • ((q i).2.1 : E →L[ℂ] E) ∘L
      (C ∘L ((q i).2.2 : F →L[ℂ] F)))]
    have heval := congrArg (fun L : Operators →L[ℂ] Operators ↦
      ((Real.pi / 2) • L) C) hcomb
    rw [smul_inv_smul₀ (by positivity : Real.pi / 2 ≠ 0)] at heval
    rw [← heval, Finset.smul_sum, sum_apply]
    simp only [hz', c, unitaryAction, comp_apply, compL_apply, flip_apply, smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.ofReal_mul, smul_smul, mul_assoc]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem integral_unitaryAction_rankOne [CompleteSpace E] [CompleteSpace F]
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} (hB : IsSelfAdjoint B) {u : E} {v : F} {a b δ : ℝ}
    (hu : A u = (a : ℂ) • u) (hv : B v = (b : ℂ) • v)
    (hab : 1 ≤ |(a - b) / δ|) :
    (∫ t : ℝ, reciprocalKernel t • unitaryAction
      (exp ((((t / δ : ℝ) : ℂ) * I) • A))
      (exp (-(↑(t / δ : ℝ) * I) • B)) (rankOne ℂ u v)) =
      (((a - b) / δ : ℝ) : ℂ)⁻¹ • rankOne ℂ u v := by
  have hstar (t : ℝ) :
      star (exp ((-((↑(t / δ) : ℂ) * I)) • B)) =
        exp ((((t / δ : ℝ) : ℂ) * I) • B) := by
    rw [star_exp, star_smul, hB.star_eq]
    simp [mul_neg]
  trans (∫ t : ℝ, (Complex.exp ((((a - b) / δ : ℝ) : ℂ) * t * I) * reciprocalKernel t) •
    rankOne ℂ u v)
  · refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hu' := ((((t / δ : ℝ) : ℂ) * I) • A).exp_apply_of_apply_eq_smul
      (by rw [smul_apply, hu, smul_smul])
    have hv' := ((((t / δ : ℝ) : ℂ) * I) • B).exp_apply_of_apply_eq_smul
      (by rw [smul_apply, hv, smul_smul])
    simp only [unitaryAction, comp_apply, flip_apply, compL_apply, rankOne_comp, comp_rankOne,
      ← star_eq_adjoint, hstar, hu', hv', ← Complex.exp_eq_exp_ℂ]
    ext x
    simp only [smul_apply, rankOne_apply, inner_smul_left, smul_smul, map_mul, conj_I,
      conj_ofReal, ← Complex.exp_conj]
    congr 1
    have hexp : Complex.exp (↑(t / δ : ℝ) * -I * ↑b) *
        Complex.exp (↑(t / δ : ℝ) * I * ↑a) =
        Complex.exp (↑((a - b) / δ : ℝ) * ↑t * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hexp]
    ring
  · rw [integral_smul_const, integral_exp_mul_I_mul_reciprocalKernel hab]

private theorem integral_unitaryAction_sylvester_apply
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric) (hB : (B : F →ₗ[ℂ] F).IsSymmetric)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : PointSpectraSeparated (A : E →ₗ[ℂ] E) ⊤ (B : F →ₗ[ℂ] F) ⊤ δ)
    (U : ℝ → unitary (E →L[ℂ] E)) (V : ℝ → unitary (F →L[ℂ] F))
    (hU : ∀ t, (U t : E →L[ℂ] E) = exp ((((t / δ : ℝ) : ℂ) * I) • A))
    (hV : ∀ t, (V t : F →L[ℂ] F) = exp ((-((↑(t / δ) : ℂ) * I)) • B))
    (hint : Integrable fun t ↦ reciprocalKernel t •
      unitaryAction (U t : E →L[ℂ] E) (V t : F →L[ℂ] F)) (X : Operators) :
    (∫ t, reciprocalKernel t • unitaryAction (U t : E →L[ℂ] E) (V t : F →L[ℂ] F))
      (A.sylvester B X) = (δ : ℂ) • X := by
  let L : Operators →L[ℂ] Operators := ∫ t, reciprocalKernel t •
    unitaryAction (U t : E →L[ℂ] E) (V t : F →L[ℂ] F)
  let u := hA.eigenvectorBasis rfl
  let v := hB.eigenvectorBasis rfl
  -- Each rank-one map from the two eigenbases is an eigenvector for the Sylvester action.
  have hL (i j) : L (A.sylvester B (rankOne ℂ (u i) (v j))) =
      (δ : ℂ) • rankOne ℂ (u i) (v j) := by
    have hi := hA.apply_eigenvectorBasis rfl i
    have hj := hB.apply_eigenvectorBasis rfl j
    have hij : δ ≤ |hA.eigenvalues rfl i - hB.eigenvalues rfl j| :=
      hgap.le_abs_sub (by simpa using hA.hasEigenvalue_eigenvalues rfl i)
        (by simpa using hB.hasEigenvalue_eigenvalues rfl j)
    have hne := abs_pos.mp (hδ.trans_le hij)
    have hscaled : 1 ≤ |(hA.eigenvalues rfl i - hB.eigenvalues rfl j) / δ| := by
      rwa [abs_div, abs_of_pos hδ, one_le_div hδ]
    rw [sylvester_rankOne_of_apply_eq_smul hB hi hj, map_smul]
    dsimp only [L]
    rw [integral_apply hint]
    simp only [smul_apply, hU, hV]
    rw [integral_unitaryAction_rankOne hB.isSelfAdjoint hi hj hscaled, smul_smul]
    have hscale (r : ℝ) (hr : r ≠ 0) :
        (r : ℂ) * (((r / δ : ℝ) : ℂ))⁻¹ = (δ : ℂ) := by
      exact_mod_cast (by rw [inv_div, mul_div_cancel₀ _ hr] : r * (r / δ)⁻¹ = δ)
    simp only [← RCLike.ofReal_sub, Algebra.algebraMap_self_apply]
    exact congrArg (fun z : ℂ ↦ z • rankOne ℂ (u i) (v j)) (hscale _ hne)
  calc
    L (A.sylvester B X) = L (A.sylvester B
        (∑ i, ∑ j, ⟪u i, X (v j)⟫_ℂ • rankOne ℂ (u i) (v j))) :=
      congrArg (L ∘ A.sylvester B) (u.sum_inner_smul_rankOne v X).symm
    _ = (δ : ℂ) • X := by
      simp only [map_sum, map_smul, hL, smul_comm (⟪_, _⟫_ℂ) (δ : ℂ), ← Finset.smul_sum]
      rw [u.sum_inner_smul_rankOne v X]

/-- If the real point spectra of two symmetric operators on finite-dimensional complex inner
product spaces are separated by `δ ≥ 0`, there is a single finite combination of two-sided
unitary actions, with total coefficient mass at most `π / 2`, sending `A X - X B` to `δ • X`
for every `X`. For `δ > 0`, the Sylvester operator is bijective, so the combination applies
to every right-hand side. -/
public theorem exists_sum_unitary_comp_sylvester_apply_eq_smul
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric) (hB : (B : F →ₗ[ℂ] F).IsSymmetric)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : PointSpectraSeparated (A : E →ₗ[ℂ] E) ⊤ (B : F →ₗ[ℂ] F) ⊤ δ) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (U : Fin n → unitary (E →L[ℂ] E))
      (V : Fin n → unitary (F →L[ℂ] F)), ∑ i, ‖c i‖ ≤ Real.pi / 2 ∧
      ∀ X : F →L[ℂ] E, ∑ i, c i • ((U i : E →L[ℂ] E) ∘L A.sylvester B X ∘L
        (V i : F →L[ℂ] F)) = (δ : ℂ) • X := by
  classical
  rcases hδ.eq_or_lt with rfl | hδ
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, by simp⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ _
  let p (t : ℝ) : ℂ := (↑(t / δ) : ℂ) * I
  have hu (t : ℝ) : exp (p t • A) ∈ unitary (E →L[ℂ] E) :=
    exp_mem_unitary_of_mem_skewAdjoint
      (hA.isSelfAdjoint.smul_mem_skewAdjoint (by simp [p, skewAdjoint.mem_iff, mul_neg]))
  have hv (t : ℝ) : exp (-p t • B) ∈ unitary (F →L[ℂ] F) :=
    exp_mem_unitary_of_mem_skewAdjoint
      (hB.isSelfAdjoint.smul_mem_skewAdjoint (by simp [p, skewAdjoint.mem_iff, mul_neg]))
  let U (t : ℝ) : unitary (E →L[ℂ] E) := ⟨exp (p t • A), hu t⟩
  let V (t : ℝ) : unitary (F →L[ℂ] F) := ⟨exp (-p t • B), hv t⟩
  have hU : Continuous U := Continuous.subtype_mk (by fun_prop) hu
  have hV : Continuous V := Continuous.subtype_mk (by fun_prop) hv
  have hcont : Continuous fun t ↦ unitaryAction (U t : E →L[ℂ] E) (V t : F →L[ℂ] F) := by
    fun_prop
  have hint := integrable_reciprocalKernel_smul (C := 1) hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ norm_unitaryAction_le (U t) (V t))
  obtain ⟨n, c, L, R, hmass, hsum⟩ := exists_sum_unitary_comp_integral U V hint
  refine ⟨n, c, L, R, hmass, fun X ↦ (hsum (A.sylvester B X)).trans ?_⟩
  exact integral_unitaryAction_sylvester_apply hA hB hδ hgap U V
    (fun _ ↦ rfl) (fun _ ↦ rfl) hint X

end ContinuousLinearMap
