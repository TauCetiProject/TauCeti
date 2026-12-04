/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Bases
import Mathlib.Tactic.LinearCombination
import TauCeti.Topology.Algebra.Module.Span

/-!
# Pairwise distance, countability, and elementary constructions for orthonormal families

Two distinct vectors of an orthonormal family in an inner product space sit at squared distance `2`,
hence at distance `√2` (`Orthonormal.norm_sub_sq`, `Orthonormal.norm_sub_eq_sqrt_two`,
`Orthonormal.dist_eq_sqrt_two`). Consequently the range of an orthonormal family carries the
discrete subspace topology (`Orthonormal.discreteTopology_range`), and the open balls of radius
`√2 / 2` around its members are pairwise disjoint, so in a separable inner product space every
orthonormal family is countable (`Orthonormal.countable_of_separableSpace`), and more generally
any orthonormal family has lifted index cardinality at most that of any dense-range map
(`Orthonormal.lift_mk_le_of_denseRange`), or at most `max (#ι) ℵ₀` under a continuous dense-range
map from a topological module densely spanned by `ι`
(`Orthonormal.lift_mk_le_max_aleph0_of_denseRange`).

Independently of separability, Bessel's inequality `Orthonormal.inner_products_summable` implies
that any vector pairs nontrivially with at most countably many members of an orthonormal family
(`Orthonormal.countable_support_inner_left`, `Orthonormal.countable_support_inner_right`). Together,
these two countability properties characterize separability of inner product spaces carrying a
Hilbert basis and bound basis-overlap supports in arbitrary Hilbert spaces to prove invariance of
Hilbert-basis cardinality.

The file also records elementary constructions: nonemptiness of `{f : ι → E | Orthonormal 𝕜 f}`
in finite dimension (`TauCeti.nonempty_setOfPred_orthonormal_iff`), completing a unit vector to an
orthonormal pair in the plane of a second unit vector
(`TauCeti.exists_orthonormal_pair_eq_inner_smul_add_sqrt_smul`), extracting orthonormal pairs
(`Orthonormal.pair`), rotating an orthonormal pair in the plane (`Orthonormal.rotate_pair`,
`LinearMap.sum_inner_rotate_eq`), normalized orthogonal sums from a real orthonormal four-tuple
(`Orthonormal.inv_sqrt_two_add_pair`), and orthonormal bases from orthonormal families of `dim E`
vectors (`Orthonormal.exists_orthonormalBasis_coe_eq`).

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Chapter I, §4.
* P. R. Halmos, *A Hilbert Space Problem Book*, 2nd ed., Problem 7.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, §II.3.
-/

public section

open scoped Cardinal InnerProductSpace

universe u v

namespace TauCeti

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On a finite-dimensional inner product space, an orthonormal `ι`-tuple exists iff
`Fintype.card ι ≤ Module.finrank 𝕜 E`. -/
theorem nonempty_setOfPred_orthonormal_iff [Fintype ι] [FiniteDimensional 𝕜 E] :
    {f : ι → E | Orthonormal 𝕜 f}.Nonempty ↔ Fintype.card ι ≤ Module.finrank 𝕜 E := by
  refine ⟨fun ⟨f, hf⟩ ↦ hf.linearIndependent.fintype_card_le_finrank, fun h ↦ ?_⟩
  let emb : ι ↪ Fin (Module.finrank 𝕜 E) := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb h)
  exact ⟨fun i ↦ stdOrthonormalBasis 𝕜 E (emb i),
    (stdOrthonormalBasis 𝕜 E).orthonormal.comp emb emb.injective⟩

/-- A unit vector `u` completes to an orthonormal pair `u, w` spanning the plane of a second unit
vector `v ≠ ±u`, with `v = ⟪u, v⟫ • u + √(1 - ⟪u, v⟫ ^ 2) • w`: take
`w = (v - ⟪u, v⟫ • u) / √(1 - ⟪u, v⟫ ^ 2)`. -/
theorem exists_orthonormal_pair_eq_inner_smul_add_sqrt_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h₁ : ⟪u, v⟫_ℝ ≠ 1)
    (h₂ : ⟪u, v⟫_ℝ ≠ -1) :
    ∃ w : F, Orthonormal ℝ ![u, w] ∧ v = ⟪u, v⟫_ℝ • u + √(1 - ⟪u, v⟫_ℝ ^ 2) • w := by
  set c := ⟪u, v⟫_ℝ with hc_def
  set s := √(1 - c ^ 2)
  have hc₁ : -1 < c := (neg_one_le_real_inner_of_norm_eq_one hu hv).lt_of_ne' h₂
  have hc₂ : c < 1 := (real_inner_le_one_of_norm_eq_one hu hv).lt_of_ne h₁
  have hs : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  set w := s⁻¹ • (v - c • u)
  have huw : ⟪u, w⟫_ℝ = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, ← hc_def, hu]
  have hw : ‖w‖ = 1 := by
    have hnorm : ‖v - c • u‖ ^ 2 = s ^ 2 := by
      rw [norm_sub_sq_real, Real.sq_sqrt (by nlinarith)]
      simp [norm_smul, real_inner_smul_right, hu, hv, real_inner_comm u v, ← hc_def]
      ring
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
      (sq_eq_sq₀ (norm_nonneg _) hs.le).1 hnorm, inv_mul_cancel₀ hs.ne']
  refine ⟨w, orthonormal_iff_ite.2 fun i j ↦ ?_, by simp [w, smul_smul, hs.ne']⟩
  fin_cases i <;> fin_cases j <;> simp [hu, hw, huw, real_inner_comm u w]

end TauCeti

/-- Rotating a pair `(ω₁, ω₂)` by `(c₁, c₂)` with `c₁ ^ 2 + c₂ ^ 2 = 1` preserves the sum of the
diagonal pairings `⟪T ω₁, ω₁⟫ + ⟪T ω₂, ω₂⟫` for any linear endomorphism `T`. -/
theorem LinearMap.sum_inner_rotate_eq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E) {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 = 1)
    (ω₁ ω₂ : E) :
    ⟪T (c₁ • ω₁ + c₂ • ω₂), c₁ • ω₁ + c₂ • ω₂⟫_ℝ +
        ⟪T ((-c₂) • ω₁ + c₁ • ω₂), (-c₂) • ω₁ + c₁ • ω₂⟫_ℝ =
      ⟪T ω₁, ω₁⟫_ℝ + ⟪T ω₂, ω₂⟫_ℝ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination (⟪T ω₁, ω₁⟫_ℝ + ⟪T ω₂, ω₂⟫_ℝ) * hc

namespace Orthonormal

variable {𝕜 : Type*} {E : Type*} {ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] {v : ι → E}

/-- Two distinct vectors of an orthonormal family have `‖v i - v j‖ ^ 2 = 2`. -/
theorem norm_sub_sq (hv : Orthonormal 𝕜 v) {i j : ι} (hij : i ≠ j) :
    ‖v i - v j‖ ^ 2 = 2 := by
  rw [@_root_.norm_sub_sq 𝕜, hv.norm_eq_one i, hv.norm_eq_one j, hv.inner_eq_zero hij]
  norm_num

/-- Two distinct vectors of an orthonormal family satisfy `‖v i - v j‖ = √2`. -/
theorem norm_sub_eq_sqrt_two (hv : Orthonormal 𝕜 v) {i j : ι} (hij : i ≠ j) :
    ‖v i - v j‖ = √2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), hv.norm_sub_sq hij]

/-- Two distinct vectors of an orthonormal family sit at distance `√2`. -/
theorem dist_eq_sqrt_two (hv : Orthonormal 𝕜 v) {i j : ι} (hij : i ≠ j) :
    dist (v i) (v j) = √2 := by
  rw [dist_eq_norm, hv.norm_sub_eq_sqrt_two hij]

/-- The range of an orthonormal family carries the discrete subspace topology. -/
theorem discreteTopology_range (hv : Orthonormal 𝕜 v) : DiscreteTopology (Set.range v) :=
  DiscreteTopology.of_forall_le_dist (Real.sqrt_pos.2 zero_lt_two)
    fun ⟨_, i, hi⟩ ⟨_, j, hj⟩ hne ↦ by
      subst hi hj
      exact (hv.dist_eq_sqrt_two fun hij ↦ hne (Subtype.ext (congrArg v hij))).symm.le

/-- **Countable Fourier support.** Every vector has nonzero inner product with at most countably
many members of an orthonormal family. -/
theorem countable_support_inner_left (hv : Orthonormal 𝕜 v) (x : E) :
    (Function.support fun i ↦ ⟪v i, x⟫_𝕜).Countable := by
  refine (hv.inner_products_summable x).countable_support.mono fun i hi ↦ ?_
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hi)

/-- Right-hand inner-product form of `Orthonormal.countable_support_inner_left`. -/
theorem countable_support_inner_right (hv : Orthonormal 𝕜 v) (x : E) :
    (Function.support fun i ↦ ⟪x, v i⟫_𝕜).Countable := by
  refine (hv.countable_support_inner_left x).mono fun i (hi : ⟪x, v i⟫_𝕜 ≠ 0) ↦ ?_
  intro (h0 : ⟪v i, x⟫_𝕜 = 0)
  apply hi
  rw [← inner_conj_symm, h0, map_zero]

private theorem pairwise_disjoint_ball (hv : Orthonormal 𝕜 v) :
    Pairwise (Function.onFun Disjoint fun i ↦ Metric.ball (v i) (√2 / 2)) :=
  fun _ _ hij ↦ Metric.ball_disjoint_ball (by rw [add_halves, hv.dist_eq_sqrt_two hij])

/-- If `ψ : α → E` has dense range, then any orthonormal family `v : ι → E` has lifted index
cardinality at most `#α`. -/
theorem lift_mk_le_of_denseRange {𝕜 E : Type*} {ι : Type u} {α : Type v}
    [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {v : ι → E} (hv : Orthonormal 𝕜 v) {ψ : α → E} (hψ : DenseRange ψ) :
    Cardinal.lift.{v} #ι ≤ Cardinal.lift.{u} #α :=
  hv.pairwise_disjoint_ball.lift_mk_le_of_isOpen_disjoint_of_denseRange
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨v i, Metric.mem_ball_self (by positivity)⟩) hψ

/-- **Density-character bound.** If `E` is a topological `𝕜`-module densely spanned by `w : ι → E`
and `f : E → F` is continuous with dense range, then any orthonormal family `v : κ → F` has index
cardinality at most `max (#ι) ℵ₀`. -/
theorem lift_mk_le_max_aleph0_of_denseRange {𝕜 E F : Type*} {ι : Type u} {κ : Type v}
    [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul 𝕜 E] [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {v : κ → F} (hv : Orthonormal 𝕜 v) {w : ι → E}
    (hw : Dense (Submodule.span 𝕜 (Set.range w) : Set E)) {f : E → F}
    (hf : Continuous f) (hd : DenseRange f) :
    Cardinal.lift.{u} #κ ≤ max (Cardinal.lift.{v} #ι) ℵ₀ := by
  classical
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hφ_dense := (TopologicalSpace.denseRange_denseSeq 𝕜).finset_sum_smul hw
  have hfφ_dense : DenseRange (f ∘ fun t : Finset (ι × ℕ) ↦
      ∑ p ∈ t, TopologicalSpace.denseSeq 𝕜 p.2 • w p.1) :=
    hd.comp hφ_dense hf
  refine (hv.lift_mk_le_of_denseRange hfφ_dense).trans ?_
  calc Cardinal.lift.{v} #(Finset (ι × ℕ))
      ≤ Cardinal.lift.{v} #(List (ι × ℕ)) :=
        Cardinal.lift_le.2 (Cardinal.mk_le_of_surjective List.toFinset_surjective)
    _ ≤ Cardinal.lift.{v} (max ℵ₀ #(ι × ℕ)) :=
        Cardinal.lift_le.2 (Cardinal.mk_list_le_max _)
    _ = max ℵ₀ (Cardinal.lift.{v} #ι * ℵ₀) := by
        simp [Cardinal.mk_prod]
    _ ≤ max (Cardinal.lift.{v} #ι) ℵ₀ :=
        max_le (le_max_right _ _)
          ((Cardinal.mul_le_max (Cardinal.lift.{v} #ι) ℵ₀).trans (by simp))

/-- Every orthonormal family in a separable inner product space is countable. -/
theorem countable_of_separableSpace (hv : Orthonormal 𝕜 v)
    [TopologicalSpace.SeparableSpace E] : Countable ι :=
  hv.pairwise_disjoint_ball.countable_of_isOpen_disjoint
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨v i, Metric.mem_ball_self (by positivity)⟩)

/-- Two distinct entries of an orthonormal family form an orthonormal pair. -/
theorem pair {f : ι → E} (hf : Orthonormal 𝕜 f) {i j : ι} (hij : i ≠ j) :
    Orthonormal 𝕜 ![f i, f j] := by
  simp [hf.norm_eq_one i, hf.norm_eq_one j, hf.inner_eq_zero hij]

/-- For an orthonormal four-tuple `![x₁, x₂, y₁, y₂]` in a real inner product space, the
normalized sums `(√2)⁻¹ • (x₁ + x₂)` and `(√2)⁻¹ • (y₁ + y₂)` form an orthonormal pair. -/
theorem inv_sqrt_two_add_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x₁ x₂ y₁ y₂ : V} (h : Orthonormal ℝ ![x₁, x₂, y₁, y₂]) :
    Orthonormal ℝ ![(√2)⁻¹ • (x₁ + x₂), (√2)⁻¹ • (y₁ + y₂)] := by
  have hnorm {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
      ‖(√2)⁻¹ • (a + b)‖ = 1 := by
    have hsq : ‖a + b‖ ^ 2 = 2 := by rw [norm_add_sq_real, ha, hb, hab]; ring
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.sqrt_sq (norm_nonneg _), hsq,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 two_pos)]
  simp only [orthonormal_vecCons_iff, orthonormal_subsingleton_iff, Fin.forall_fin_succ,
    Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, and_true] at h
  rcases h with ⟨h1, ⟨h12, h13, h14⟩, h2, ⟨h23, h24⟩, h3, h34, h4⟩
  simp [-smul_add, hnorm h1 h2 h12, hnorm h3 h4 h34, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h13, h14, h23, h24]

/-- Rotating an orthonormal pair `(ω₁, ω₂)` by `(c₁, c₂)` with `c₁ ^ 2 + c₂ ^ 2 = 1` yields an
orthonormal pair `(c₁ • ω₁ + c₂ • ω₂, (-c₂) • ω₁ + c₁ • ω₂)`. -/
theorem rotate_pair {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ω₁ ω₂ : E} (hω : Orthonormal ℝ ![ω₁, ω₂]) {c₁ c₂ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 = 1) :
    Orthonormal ℝ ![c₁ • ω₁ + c₂ • ω₂, (-c₂) • ω₁ + c₁ • ω₂] := by
  have h00 : ⟪ω₁, ω₁⟫_ℝ = 1 := by
    have h0 : ‖ω₁‖ = 1 := by simpa using hω.1 0
    rw [real_inner_self_eq_norm_sq, h0, one_pow]
  have h11 : ⟪ω₂, ω₂⟫_ℝ = 1 := by
    have h1 : ‖ω₂‖ = 1 := by simpa using hω.1 1
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h01 : ⟪ω₁, ω₂⟫_ℝ = 0 := hω.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪ω₂, ω₁⟫_ℝ = 0 := hω.2 (by decide : (1 : Fin 2) ≠ 0)
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
  · linear_combination hc
  · ring
  · ring
  · linear_combination hc

/-- In a finite-dimensional inner product space, an orthonormal family with as many vectors as the
dimension is an orthonormal basis. -/
theorem exists_orthonormalBasis_coe_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] [Fintype ι] (card_ι : Module.finrank 𝕜 F = Fintype.card ι)
    {b : ι → F} (hb : Orthonormal 𝕜 b) : ∃ w : OrthonormalBasis ι 𝕜 F, ⇑w = b := by
  obtain ⟨w, hw⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (s := Set.univ)
    card_ι (hb.comp _ Subtype.val_injective)
  exact ⟨w, funext fun i ↦ hw i (Set.mem_univ i)⟩

end Orthonormal
