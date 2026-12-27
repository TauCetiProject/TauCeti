/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.StoneVonNeumann
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.HeisenbergModel.Unitary
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Fourier

/-!
# Hilbert multiplicities for Heisenberg representations

For a translation-invariant measure positive on nonempty open sets, the integrated vacuum
operator of a Heisenberg representation is an orthogonal projection.
Its range is the multiplicity space of the reproducing model. Indeed, conjugating the
projection by the Heisenberg operators tests a matrix coefficient against the commutator
characters. When these include all plane waves in real Hilbert coordinates, Fourier
uniqueness implies that the translates of the range span a dense subspace.

Each unit vector of this range gives the embedding constructed in
`TauCeti.Analysis.HeisenbergModel.StoneVonNeumann`. Orthogonal vectors give orthogonal
copies, so a Hilbert basis of the range gives a unitary decomposition, without a
separability hypothesis on the representation space.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§10.
* P. Garrett, *Stone–von Neumann theorem* (2020), Claims 0.1–0.7.
-/

public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.HeisenbergDatum.Representation

open ReproducingModel
open ContinuousLinearMap (denseRange_toHilbertCompletion)

universe u

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}
  [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {μ : Measure W} {e : W → ℂ} [he : β.IsVacuum μ e]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ϱ : β.Representation H)

/-- Diagonal coefficients of the conjugates of the integrated vacuum operator are
Fourier integrals for the commutator characters. -/
theorem inner_apply_integrated_vacuum_apply (x : W) (v : H) :
    ⟪ϱ x v, ϱ.integrated μ e vacuum (ϱ x v)⟫_ℂ =
      ∫ y, e y * ⟪v, ϱ y v⟫_ℂ * β y x ^ 2 ∂μ := by
  rw [← innerSL_apply_apply ℂ, map_integrated]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  rw [innerSL_apply_apply, vacuum_apply, ϱ.apply_apply_comm y x, inner_smul_right,
    ϱ.inner_apply_apply, smul_eq_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
  (p : W ≃ᵐ E)
  (hβ : ∀ t : E, ∃ x : W, ∀ y, β y x ^ 2 = Complex.exp (⟪p y, t⟫_ℝ * Complex.I))

include hβ in
/-- If the commutator characters include all plane waves, the integrated vacuum
operator detects every nonzero vector on some translate. -/
theorem eq_zero_of_forall_integrated_vacuum_apply_eq_zero [μ.IsOpenPosMeasure] {v : H}
    (hv : ∀ x, ϱ.integrated μ e vacuum (ϱ x v) = 0) : v = 0 := by
  let f := fun y ↦ e y * ⟪v, ϱ y v⟫_ℂ
  have hc : Continuous fun y ↦ ⟪v, ϱ y v⟫_ℂ :=
    continuous_const.inner (ϱ.continuous_apply_apply continuous_id continuous_const)
  have hf : Continuous f := he.continuous.mul hc
  have hi : Integrable f μ := he.integrable.mul_bdd hc.aestronglyMeasurable
    (.of_forall fun y ↦ (norm_inner_le_norm v (ϱ y v)).trans_eq (by rw [ϱ.norm_apply]))
  have hi' : Integrable (fun z ↦ f (p.symm z)) (μ.map p) := by
    rw [p.measurableEmbedding.integrable_map_iff]
    simpa [Function.comp_def] using hi
  have hz : (fun z ↦ f (p.symm z)) =ᵐ[μ.map p] 0 := by
    refine hi'.ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I fun t ↦ ?_
    obtain ⟨x, hx⟩ := hβ t
    rw [p.measurableEmbedding.integral_map]
    simp only [p.symm_apply_apply, ← hx, f, ← ϱ.inner_apply_integrated_vacuum_apply,
      hv, inner_zero_right]
  have hzero : f = 0 := Measure.eq_of_ae_eq (μ := μ) (by
    simpa [Filter.EventuallyEq] using (p.measurableEmbedding.ae_map_iff.mp hz)) hf continuous_const
  simpa [f, he.apply_zero] using congrFun hzero 0

variable [μ.IsAddLeftInvariant]

/-- Orthogonal vacuum vectors give mutually orthogonal copies of the entire model. -/
theorem inner_vacuumIsometry_eq_zero {a b : H}
    (ha : ∀ y, ⟪a, ϱ y a⟫_ℂ = e y) (hb : ∀ y, ⟪b, ϱ y b⟫_ℂ = e y)
    (hab : ⟪a, b⟫_ℂ = 0) (v w : HilbertCompletion β μ e) :
    ⟪ϱ.vacuumIsometry μ ha v, ϱ.vacuumIsometry μ hb w⟫_ℂ = 0 := by
  have h (x y : W) : ⟪ϱ x a, ϱ y b⟫_ℂ = 0 := by
    rw [← ϱ.inner_apply_apply (-x)]
    simp [apply_apply, inner_smul_right, ϱ.inner_apply_eq_mul_inner
      (ϱ.integrated_vacuum_apply_of_inner_apply (μ := μ) ha)
      (ϱ.integrated_vacuum_apply_of_inner_apply (μ := μ) hb), hab]
  refine denseRange_toHilbertCompletion.induction_on v
    (isClosed_eq (by fun_prop) continuous_const) fun v ↦ ?_
  refine denseRange_toHilbertCompletion.induction_on w
    (isClosed_eq (by fun_prop) continuous_const) fun w ↦ ?_
  rw [vacuumIsometry_toHilbertCompletion, vacuumIsometry_toHilbertCompletion,
    inner_integrated_left]
  have h' (x : W) : ⟪ϱ x a, ϱ.integrated μ e w b⟫_ℂ = 0 := by
    rw [← innerSL_apply_apply ℂ, map_integrated]
    simp [h]
  simp [h']

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  (U : M ≃ₗᵢ[ℂ] HilbertCompletion β μ e)

include hβ in
/-- A Hilbert basis of the fixed space of the vacuum projection yields a Hilbert sum
of copies of any model unitarily identified with the completed reproducing model. -/
theorem exists_isHilbertSum_vacuumIsometry [μ.IsOpenPosMeasure] {I : Type*}
    (b : HilbertBasis I ℂ (ϱ.integrated μ e vacuum - 1).ker) :
    ∃ hb : ∀ i y, ⟪(b i : H), ϱ y (b i : H)⟫_ℂ = e y,
      IsHilbertSum ℂ (fun _ : I ↦ M)
        (fun i ↦ (ϱ.vacuumIsometry μ (hb i)).comp U.toLinearIsometry) := by
  have : CompleteSpace M := (U.isometry.isUniformInducing.completeSpace_congr U.surjective).2
    inferInstance
  have hb (i : I) : ∀ y, ⟪(b i : H), ϱ y (b i : H)⟫_ℂ = e y := by
    refine (ϱ.inner_apply_eq_iff (μ := μ)).2 ⟨b.orthonormal.1 i, ?_⟩
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (b i).property)
  refine ⟨hb, ?_⟩
  refine IsHilbertSum.mk (fun i j hij f g ↦
    ϱ.inner_vacuumIsometry_eq_zero (hb i) (hb j) (b.orthonormal.2 hij) (U f) (U g)) ?_
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot ℂ).mpr ?_
  refine ϱ.eq_zero_of_forall_integrated_vacuum_apply_eq_zero p hβ (μ := μ) (e := e) fun x ↦ ?_
  have horth (i : I) : ⟪ϱ (-x) (b i : H), v⟫_ℂ = 0 := by
    apply Submodule.inner_right_of_mem_orthogonal _ hv
    refine Submodule.mem_iSup_of_mem i ⟨U.symm (hilbertHeisenbergRep β μ e (-x)
      (toHilbertCompletion vacuum)), ?_⟩
    simpa using congrArg (ϱ (-x)) (ϱ.integrated_vacuum_apply_of_inner_apply (μ := μ) (hb i))
  let P := ϱ.integrated μ e vacuum
  have hfix : P (ϱ x v) ∈ (P - 1).ker := by
    simp [P, he.apply_zero]
  let w : (P - 1).ker := ⟨_, hfix⟩
  suffices w = 0 from congrArg Subtype.val this
  apply b.repr.injective
  rw [map_zero]
  refine lp.ext (funext fun i ↦ ?_)
  rw [b.repr_apply_apply, Submodule.coe_inner, FunLike.coe_zero, Pi.zero_apply]
  have := he.isNegInvariant
  have hs := (ϱ.isSelfAdjoint_integrated_vacuum (μ := μ) (e := e)).isSymmetric (b i) (ϱ x v)
  rw [ContinuousLinearMap.coe_coe, ϱ.integrated_vacuum_apply_of_inner_apply (hb i)] at hs
  specialize horth i
  rw [← ϱ.adjoint_apply, ContinuousLinearMap.adjoint_inner_left] at horth
  exact hs.symm.trans horth

include hβ in
/-- **Hilbert multiplicities for Heisenberg representations.** Suppose the commutator
characters include all plane waves in the given coordinates. If a model `σ` is unitarily
identified with the completed reproducing model, every representation is a Hilbert sum
of copies of `σ`. The index type can be taken in the universe of the representation space. -/
theorem exists_equiv_lp [μ.IsOpenPosMeasure] (σ : β.Representation M)
    (hU : ∀ y f, hilbertHeisenbergRep β μ e y (U f) = U (σ y f)) :
    ∃ (I : Type u) (T : H ≃ₗᵢ[ℂ] lp (fun _ : I ↦ M) 2),
      ∀ y v i, T (ϱ y v) i = σ y (T v i) := by
  classical
  have : CompleteSpace M := (U.isometry.isUniformInducing.completeSpace_congr U.surjective).2
    inferInstance
  let P := ϱ.integrated μ e vacuum
  have : CompleteSpace (P - 1).ker :=
    (P - 1).isClosed_ker.completeSpace_coe
  obtain ⟨I, b, -⟩ := exists_hilbertBasis ℂ (P - 1).ker
  obtain ⟨hb, hV⟩ := ϱ.exists_isHilbertSum_vacuumIsometry p hβ U b
  let V := fun i ↦ (ϱ.vacuumIsometry μ (hb i)).comp U.toLinearIsometry
  let T := hV.linearIsometryEquiv
  have hT (i : I) (f : M) (v : H) : ⟪f, T v i⟫_ℂ = ⟪V i f, v⟫_ℂ := by
    rw [← lp.inner_single_left (𝕜 := ℂ) i f (T v), ← T.symm.inner_map_map, T.symm_apply_apply,
      hV.linearIsometryEquiv_symm_apply_single]
  refine ⟨I, T, fun y v i ↦ ext_inner_left ℂ fun f ↦ ?_⟩
  rw [hT, ← ContinuousLinearMap.adjoint_inner_left, ϱ.adjoint_apply,
    ← ContinuousLinearMap.adjoint_inner_left, σ.adjoint_apply, hT]
  simp [V, ← hU]

include hβ in
/-- Every nonzero representation admits a vacuum vector if the commutator characters
include all plane waves. -/
theorem exists_inner_apply_eq [Nontrivial H] (μ : Measure W)
    (e : W → ℂ) [he : β.IsVacuum μ e] [μ.IsAddLeftInvariant] [μ.IsOpenPosMeasure] :
    ∃ a : H, ∀ y, ⟪a, ϱ y a⟫_ℂ = e y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨x, hx⟩ := not_forall.mp (mt
    (ϱ.eq_zero_of_forall_integrated_vacuum_apply_eq_zero p hβ (μ := μ) (e := e)) hv)
  let a := ϱ.integrated μ e vacuum (ϱ x v)
  refine ⟨(‖a‖ : ℂ)⁻¹ • a, (ϱ.inner_apply_eq_iff (μ := μ)).2 ⟨?_, ?_⟩⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · simp [a, he.apply_zero]

include hβ in
/-- **Unitary uniqueness.** Under the same plane wave hypothesis, any nonzero
representation with no proper nonzero closed invariant subspace is equivalent to `σ`. -/
theorem exists_equiv_of_irreducible [μ.IsOpenPosMeasure] [Nontrivial H]
    (σ : β.Representation M)
    (hU : ∀ y f, hilbertHeisenbergRep β μ e y (U f) = U (σ y f))
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
      (∀ y v, v ∈ S → ϱ y v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ T : H ≃ₗᵢ[ℂ] M, ∀ y v, T (ϱ y v) = σ y (T v) := by
  obtain ⟨a, ha⟩ := ϱ.exists_inner_apply_eq p hβ μ e
  let V := ϱ.vacuumIsometry μ ha
  have hV : Function.Surjective V := by
    have hinv : ∀ y v, v ∈ V.toLinearMap.range → ϱ y v ∈ V.toLinearMap.range := by
      rintro y _ ⟨f, rfl⟩
      exact ⟨_, ϱ.vacuumIsometry_hilbertHeisenbergRep ha y f⟩
    refine LinearMap.range_eq_top.mp ((hirr _ V.isometry.isClosedEmbedding.isClosed_range
      hinv).resolve_left fun h ↦ ?_)
    have ha' : a ∈ V.toLinearMap.range := ⟨_, ϱ.vacuumIsometry_vacuum ha⟩
    rw [h, Submodule.mem_bot] at ha'
    simpa [ha', he.apply_zero] using ha 0
  let T := LinearIsometryEquiv.ofSurjective V hV
  refine ⟨(U.trans T).symm, fun y v ↦ ?_⟩
  obtain ⟨f, rfl⟩ := (U.trans T).surjective v
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_eq]
  simp [T, V, ← hU]

end TauCeti.HeisenbergDatum.Representation
