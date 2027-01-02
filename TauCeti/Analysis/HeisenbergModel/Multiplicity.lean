/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.StoneVonNeumann
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.HeisenbergModel.Unitary
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Separating
import TauCeti.MeasureTheory.Measure.Support

/-!
# Hilbert multiplicities for Heisenberg representations

For a translation-invariant measure carrying a vacuum, the integrated vacuum operator
of a Heisenberg representation is an orthogonal projection.
Its range is the multiplicity space of the reproducing model. Indeed, conjugating the
projection by the Heisenberg operators tests a matrix coefficient against the commutator
characters. When these separate points of the Polish group, uniqueness of integrable
densities implies that the translates of the range span a dense subspace.

Each unit vector of this range gives the embedding constructed in
`TauCeti.Analysis.HeisenbergModel.StoneVonNeumann`. Orthogonal vectors give orthogonal
copies, so a Hilbert basis of the range gives a unitary decomposition, without a
separability hypothesis on the representation space.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§10.
* P. Garrett, *Stone–von Neumann theorem* (2020), Claims 0.1–0.7.
-/

public noncomputable section

open MeasureTheory BoundedContinuousFunction
open scoped InnerProductSpace

namespace TauCeti.HeisenbergDatum.Representation

open ReproducingModel

universe u

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}
  [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [PolishSpace W]
  {μ : Measure W} {e : W → ℂ} [he : β.IsVacuum μ e]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ϱ : β.Representation H)

variable (hβ : ∀ y ≠ 0, ∃ x, β y x ^ 2 ≠ 1)

include hβ in
/-- If the commutator characters separate points, the integrated vacuum operator detects
every nonzero vector on some translate. -/
theorem eq_zero_of_forall_integrated_vacuum_apply_eq_zero {v : H}
    (hv : ∀ x, ϱ.integrated μ e vacuum (ϱ x v) = 0) : v = 0 := by
  obtain ⟨y₀, hy, hs⟩ := ((frequently_ae_ne_zero_of_integral_ne_zero
    (he.integral_norm_sq_eq_one.trans_ne one_ne_zero)).and_eventually
      (Measure.support_mem_ae (μ := μ))).exists
  have he₀ : e y₀ ≠ 0 := by simpa using hy
  let w := ϱ y₀ v
  let f := fun y ↦ e y * ⟪w, ϱ y v⟫_ℂ
  have hc : Continuous fun y ↦ ⟪w, ϱ y v⟫_ℂ :=
    continuous_const.inner (ϱ.continuous_apply_apply continuous_id continuous_const)
  have hf : Continuous f := he.continuous.mul hc
  have hi : Integrable f μ := he.integrable.mul_bdd hc.aestronglyMeasurable
    (.of_forall fun y ↦ (norm_inner_le_norm w (ϱ y v)).trans_eq (by rw [ϱ.norm_apply y]))
  let χ (x : W) : W →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ β y x ^ 2) ((β.continuous_apply_apply continuous_id continuous_const).pow 2)
    1 fun y ↦ by simp
  have hχ (x y : W) : χ x y = β y x ^ 2 := rfl
  let S : Submonoid (W →ᵇ ℂ) :=
    { carrier := Set.range χ
      one_mem' := ⟨0, by ext y; simp [hχ]⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨z, rfl⟩
        exact ⟨x + z, by ext y; simp [hχ, β.map_add_right, mul_pow]⟩ }
  have hzero : f =ᵐ[μ] 0 := by
    refine hi.ae_eq_zero_of_forall_mem_submonoid_integral_smul_eq_zero S ?_ ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨-x, by ext y; simp [hχ, RCLike.star_def]⟩
    · intro y z hyz
      obtain ⟨x, hx⟩ := hβ (y - z) (sub_ne_zero.mpr hyz)
      refine ⟨χ x, ⟨x, rfl⟩, fun heq ↦ hx ?_⟩
      simp only [hχ] at heq
      rw [β.map_sub_left, mul_pow, heq, ← mul_pow]
      simp
    · rintro _ ⟨x, rfl⟩
      simpa only [smul_eq_mul, hχ, f, vacuum_apply, hv, inner_zero_right, mul_comm] using
        (ϱ.inner_apply_integrated_apply (μ := μ) (e := e) vacuum x w v).symm
  have hf₀ : f y₀ = 0 := Measure.eqOn_support_of_ae_eq hf continuous_const hzero hs
  simpa [f, w, he₀, ϱ.inner_apply_apply] using hf₀

variable [μ.IsAddLeftInvariant]

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  (U : M ≃ₗᵢ[ℂ] HilbertCompletion β μ e)

include hβ in
/-- A Hilbert basis of the fixed space of the vacuum projection yields a Hilbert sum
of copies of any model unitarily identified with the completed reproducing model. -/
theorem exists_isHilbertSum_vacuumIsometry {I : Type*}
    (b : HilbertBasis I ℂ (ϱ.integrated μ e vacuum - 1).ker) :
    ∃ hb : ∀ i y, ⟪(b i : H), ϱ y (b i : H)⟫_ℂ = e y,
      IsHilbertSum ℂ (fun _ : I ↦ M)
        (fun i ↦ (ϱ.vacuumIsometry μ (hb i)).comp U.toLinearIsometry) := by
  have : CompleteSpace M := U.toIsometryEquiv.completeSpace
  have hb (i : I) : ∀ y, ⟪(b i : H), ϱ y (b i : H)⟫_ℂ = e y := by
    refine (ϱ.inner_apply_eq_iff (μ := μ)).2 ⟨b.orthonormal.1 i, ?_⟩
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (b i).property)
  refine ⟨hb, ?_⟩
  refine IsHilbertSum.mk (fun i j hij f g ↦ ?_) ?_
  · exact (ϱ.inner_vacuumIsometry (hb i) (hb j) (U f) (U g)).trans
      (mul_eq_zero_of_left (b.orthonormal.2 hij) _)
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot ℂ).mpr ?_
  refine ϱ.eq_zero_of_forall_integrated_vacuum_apply_eq_zero hβ (μ := μ) (e := e)
    fun x ↦ ?_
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
  refine b.eq_zero_of_forall_inner_eq_zero fun i ↦ inner_eq_zero_symm.mp ?_
  have := he.isNegInvariant
  have hs := (ϱ.isSelfAdjoint_integrated_vacuum (μ := μ) (e := e)).isSymmetric (b i) (ϱ x v)
  rw [ContinuousLinearMap.coe_coe, ϱ.integrated_vacuum_apply_of_inner_apply (hb i)] at hs
  specialize horth i
  rw [← ϱ.adjoint_apply, ContinuousLinearMap.adjoint_inner_left] at horth
  exact hs.symm.trans horth

include hβ in
/-- **Hilbert multiplicities for Heisenberg representations.** Suppose the commutator
characters separate points. If a model `σ` is unitarily identified with the completed
reproducing model, every representation is a Hilbert sum of copies of `σ`. The index type
can be taken in the universe of the representation space. -/
theorem exists_equiv_lp (σ : β.Representation M)
    (hU : ∀ y f, hilbertHeisenbergRep β μ e y (U f) = U (σ y f)) :
    ∃ (I : Type u) (T : H ≃ₗᵢ[ℂ] lp (fun _ : I ↦ M) 2),
      ∀ y v i, T (ϱ y v) i = σ y (T v i) := by
  classical
  have : CompleteSpace M := U.toIsometryEquiv.completeSpace
  let P := ϱ.integrated μ e vacuum
  have : CompleteSpace (P - 1).ker :=
    (P - 1).isClosed_ker.completeSpace_coe
  obtain ⟨I, b, -⟩ := exists_hilbertBasis ℂ (P - 1).ker
  obtain ⟨hb, hV⟩ := ϱ.exists_isHilbertSum_vacuumIsometry hβ U b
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
separate points. -/
theorem exists_inner_apply_eq [Nontrivial H] (μ : Measure W)
    (e : W → ℂ) [he : β.IsVacuum μ e] [μ.IsAddLeftInvariant] :
    ∃ a : H, ∀ y, ⟪a, ϱ y a⟫_ℂ = e y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨x, hx⟩ := not_forall.mp (mt
    (ϱ.eq_zero_of_forall_integrated_vacuum_apply_eq_zero hβ (μ := μ) (e := e)) hv)
  let a := ϱ.integrated μ e vacuum (ϱ x v)
  refine ⟨(‖a‖ : ℂ)⁻¹ • a, (ϱ.inner_apply_eq_iff (μ := μ)).2 ⟨?_, ?_⟩⟩
  · exact norm_smul_inv_norm (𝕜 := ℂ) hx
  · simp [a, he.apply_zero]

include hβ in
/-- **Unitary uniqueness.** If the commutator characters separate points, any nonzero
representation with no proper nonzero closed invariant subspace is equivalent to `σ`. -/
theorem exists_equiv_of_irreducible [Nontrivial H]
    (σ : β.Representation M)
    (hU : ∀ y f, hilbertHeisenbergRep β μ e y (U f) = U (σ y f))
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
      (∀ y v, v ∈ S → ϱ y v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ T : H ≃ₗᵢ[ℂ] M, ∀ y v, T (ϱ y v) = σ y (T v) := by
  obtain ⟨a, ha⟩ := ϱ.exists_inner_apply_eq hβ μ e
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
