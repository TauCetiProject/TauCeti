/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.AddCircle
import TauCeti.Data.Set.Card

/-!
# Orbits and fixed points of the weight model

This file continues `TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic`, which defines the
weight model of a torus action at a fixed point: the rotation `TauCeti.weightRotation`, its
generator `TauCeti.weightGenerator`, and the moment map
`μ(q, p) = -½ Σ_i (q_i² + p_i²) α_i` of the weights `α : ι → StrongDual ℝ 𝔱`.

The image of the derivative of `μ` at `z` is the span of the weights `α_i` with `z_i ≠ 0`, and the
orbit through `z` has dimension the rank of these weights.

Globally, the rotation by `θ` is the identity exactly when every `θ_i` lies in `2πℤ`, the full
torus `(ℝ / 2πℤ)^ι` moves `z` to `w` exactly when `|z_i| = |w_i|` for every `i`, and a point is
fixed by all of `𝔱` exactly when it vanishes along the nonzero weights. When the weights are
linearly independent:

* the moment map determines the moduli `|z_i|`, so every fibre of `μ` is a single orbit of `𝔱`;
* the only fixed point is the origin, the only point mapped to the apex `0` of the moment cone;
* the apex is an extreme point of the moment image, and, when there is at least one weight, it is
  not an interior point of it.

Some such hypothesis is needed for the apex to be a vertex: finitely many dependent weights can
span a cone containing a line, so that `0` is not an extreme point of the image, or even all of
`𝔱*`, so that `0` is an interior point. This happens for the effective circle action on `ℂ²` with
the weights `1` and `-1`, whose moment image is the whole line
(`TauCeti.range_weightMomentMap_id_neg_id`). So the image of a fixed point of an effective torus
action may be interior to the moment image when there are more weights than the dimension of the
torus.

## Main definitions

* `TauCeti.torusRotation θ`: the rotation `z_i ↦ exp(-i θ_i) z_i` by angles `θ ∈ (ℝ / 2πℤ)^ι`,
  the weight-model rotation by `-t` for any representative `t` of `θ`.
* `TauCeti.weightModelCoords`: the real coordinates `(q_i)_i ⊔ (p_i)_i` of `ℂ^ι`, indexed by
  `ι ⊕ ι`.
* `TauCeti.weightInfinitesimalAction α z`: the infinitesimal action `ξ ↦ ξ_M(z)` at `z`.

## Main results

* `TauCeti.weightRotation_arg_mul`: rotations by the arguments of unit complex numbers compose by
  multiplication.
* `TauCeti.finrank_ker_weightGenerator`: the kernel of the generator of `θ` has dimension twice
  the number of `i` with `θ_i = 0`.
* `TauCeti.range_fderiv_weightMomentMap`: the image of `dμ_z` is the span of the weights `α_i`
  with `z_i ≠ 0`.
* `TauCeti.finrank_range_weightInfinitesimalAction`: the orbit through `z` has dimension the rank
  of the weights `α_i` with `z_i ≠ 0`.
* `TauCeti.weightRotation_eq_id_iff`: the kernel of the rotation action; in particular the
  rotation by the arguments of `e^{i θ_j}` is the rotation by `θ`
  (`TauCeti.weightRotation_arg_circleExp`).
* `TauCeti.exists_weightRotation_apply_eq_iff`: the orbits of the full rotation torus, which
  preserve the squared radius `‖q‖² + ‖p‖²` (`TauCeti.norm_fst_sq_add_norm_snd_sq_weightRotation`).
* `TauCeti.torusRotation_add`, `TauCeti.torusRotation_apply_eq_self_iff`,
  `TauCeti.continuous_torusRotation`: `(ℝ / 2πℤ)^ι` acts continuously on `ℂ^ι` by rotations, and
  `θ` fixes `z` exactly when `θ_i = 0` for every `i` with `z_i ≠ 0`; coordinatewise,
  `TauCeti.torusRotation_apply_eq_self_iff_apply`.
* `TauCeti.stdSymplecticForm_torusRotation`: these rotations are symplectic.
* `TauCeti.weightMomentMap_torusRotation`: `μ` is invariant under these rotations.
* `TauCeti.forall_weightRotation_apply_eq_self_iff`: the fixed points of the action of `𝔱`.
* `TauCeti.weightMomentMap_eq_weightMomentMap_iff_exists_weightRotation`: for linearly independent
  weights, the fibres of the moment map are orbits of `𝔱`.
* `TauCeti.forall_weightRotation_apply_eq_self_iff_weightMomentMap_eq_zero`,
  `TauCeti.zero_mem_extremePoints_range_weightMomentMap`: for linearly independent weights, the
  fixed points are the preimage of the apex, which is an extreme point of the image.
* `TauCeti.zero_notMem_interior_range_weightMomentMap`: for a nonempty family of linearly
  independent weights, the apex is not an interior point of the image.
* `TauCeti.weightMomentMap_eq_zero_iff_of_pos`: if one `ξ` makes every weight positive, the zero
  level is the origin; for instance for the weights `1` and `1`
  (`TauCeti.weightMomentMap_id_id_eq_zero_iff`).
* `TauCeti.weightRotation_id_neg_id_eq_id_iff`, `TauCeti.range_weightMomentMap_id_neg_id`,
  `TauCeti.zero_mem_interior_range_weightMomentMap_id_neg_id`: the effective circle action on
  `ℂ²` with weights `1` and `-1` has the whole line as moment image, with the apex in its
  interior.

## References

* Victor Guillemin and Shlomo Sternberg, *Convexity properties of the moment mapping*, Invent.
  Math. 67 (1982), Section 2.
* Ana Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Math. 1764, Springer
  (2001), Sections 22 and 27–29.
-/

public section

noncomputable section

namespace TauCeti

open Real

variable {ι : Type*}

/-- The real coordinates `(q, p) ↦ (q_i)_i ⊔ (p_i)_i` of `ℂ^ι`, indexed by `ι ⊕ ι`. -/
def weightModelCoords :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) :=
  ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).prodCongr (WithLp.linearEquiv 2 ℝ (ι → ℝ))).trans
    (LinearEquiv.sumArrowLequivProdArrow ι ι ℝ ℝ).symm

@[simp]
theorem weightModelCoords_apply_inl (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    weightModelCoords v (Sum.inl i) = v.1 i :=
  (rfl)

@[simp]
theorem weightModelCoords_apply_inr (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    weightModelCoords v (Sum.inr i) = v.2 i :=
  (rfl)

@[simp]
theorem weightModelCoords_symm_apply_fst (u : ι ⊕ ι → ℝ) (i : ι) :
    (weightModelCoords.symm u).1 i = u (Sum.inl i) :=
  (rfl)

@[simp]
theorem weightModelCoords_symm_apply_snd (u : ι ⊕ ι → ℝ) (i : ι) :
    (weightModelCoords.symm u).2 i = u (Sum.inr i) :=
  (rfl)

/-- In the real coordinates `(q_i)_i ⊔ (p_i)_i`, a subspace `W` of `ℂ^ι` cut out by `z_i = 0` for
every `i ∉ s` is spanned by the coordinates of the indices in `s`. -/
theorem map_weightModelCoords_eq_spanSubset [Finite ι]
    {W : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (s : Set ι)
    (hW : ∀ x, x ∈ W ↔ ∀ i ∉ s, x.1 i = 0 ∧ x.2 i = 0) :
    W.map weightModelCoords.toLinearMap = Pi.spanSubset ℝ (Sum.elim id id ⁻¹' s) := by
  ext u
  obtain ⟨v, rfl⟩ := weightModelCoords.surjective u
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, hW, Pi.mem_spanSubset_iff]
  simp only [Sum.forall, Set.mem_preimage, Sum.elim_inl, Sum.elim_inr, id_eq,
    weightModelCoords_apply_inl, weightModelCoords_apply_inr]
  exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
    fun h i hi ↦ ⟨h.1 i hi, h.2 i hi⟩⟩

/-- A subspace `W` of `ℂ^ι` cut out by `z_i = 0` for every `i ∉ s` has real dimension twice the
number of elements of `s`. -/
theorem finrank_eq_two_mul_ncard_of_mem_iff [Finite ι]
    {W : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (s : Set ι)
    (hW : ∀ x, x ∈ W ↔ ∀ i ∉ s, x.1 i = 0 ∧ x.2 i = 0) :
    Module.finrank ℝ W = 2 * s.ncard := by
  rw [← weightModelCoords.finrank_map_eq, map_weightModelCoords_eq_spanSubset s hW,
    Pi.dim_spanSubset, Set.preimage, Set.ncard_setOf_sumElim id (· ∈ s)]
  simp only [id_eq, Set.ofPred_mem_eq]

section InfinitesimalAction

variable [Fintype ι] {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]

/-- In the real coordinates `(q_i)_i ⊔ (p_i)_i`, the kernel of the generator of the rotation by the
angles `θ` is spanned by the coordinates whose angle vanishes. -/
theorem map_weightModelCoords_ker_weightGenerator (θ : ι → ℝ) :
    (LinearMap.ker (weightGenerator θ).toLinearMap).map weightModelCoords.toLinearMap =
      Pi.spanSubset ℝ {j | Sum.elim θ θ j = 0} := by
  rw [map_weightModelCoords_eq_spanSubset {i | θ i = 0} fun x ↦ by
    simpa only [Set.mem_ofPred_eq, ne_eq] using mem_ker_weightGenerator_iff θ x]
  congr 1
  ext (i | i) <;> simp

/-- **Fixed tangent directions in the weight model.** The kernel of the generator of the rotation
by the angles `θ` has dimension twice the number of `i` with `θ_i = 0`. -/
theorem finrank_ker_weightGenerator (θ : ι → ℝ) :
    Module.finrank ℝ (LinearMap.ker (weightGenerator θ).toLinearMap) =
      2 * {i | θ i = 0}.ncard :=
  finrank_eq_two_mul_ncard_of_mem_iff {i | θ i = 0} fun x ↦ by
    simpa only [Set.mem_ofPred_eq, ne_eq] using mem_ker_weightGenerator_iff θ x

/-- **The image of the derivative of the moment map.** At `z`, the derivative of `μ` has image the
span of the weights `α_i` for which the coordinate `z_i = q_i + i p_i` is nonzero. -/
theorem range_fderiv_weightMomentMap (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    LinearMap.range (fderiv ℝ (weightMomentMap α) x).toLinearMap =
      Submodule.span ℝ (α '' {i | x.1 i ≠ 0 ∨ x.2 i ≠ 0}) := by
  rw [(hasFDerivAt_weightMomentMap α x).fderiv]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : x.1 i ≠ 0 ∨ x.2 i ≠ 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · obtain ⟨h1, h2⟩ : x.1 i = 0 ∧ x.2 i = 0 := by tauto
      simp [h1, h2]
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    classical
    have hpos : 0 < x.1 i ^ 2 + x.2 i ^ 2 := by
      rcases hi with hi | hi
      · have := sq_pos_of_ne_zero hi; positivity
      · have := sq_pos_of_ne_zero hi; positivity
    refine ⟨-(x.1 i ^ 2 + x.2 i ^ 2)⁻¹ • (EuclideanSpace.single i (x.1 i),
      EuclideanSpace.single i (x.2 i)), ?_⟩
    simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp only [neg_add_rev, neg_smul, Prod.smul_mk, Prod.neg_mk, add_apply, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply,
      PiLp.neg_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_neg, neg_neg,
      ContinuousLinearMap.coe_fst']
    convert one_smul ℝ (α i) using 2
    field_simp
    ring

/-- The infinitesimal action `ξ ↦ ξ_M(z)` of `𝔱` at the point `z` of the weight model: the
generator of the rotation by the angles `α_i(ξ)`, evaluated at `z`. Its range is the tangent space
at `z` of the orbit through `z`. -/
def weightInfinitesimalAction (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    𝔱 →ₗ[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι where
  toFun ξ := weightGenerator (fun i ↦ α i ξ) x
  map_add' ξ η := by ext i <;> simp <;> ring
  map_smul' c ξ := by ext i <;> simp <;> ring

@[simp]
theorem weightInfinitesimalAction_apply (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (ξ : 𝔱) :
    weightInfinitesimalAction α x ξ = weightGenerator (fun i ↦ α i ξ) x :=
  (rfl)

/-- The isotropy Lie algebra of `z`: `ξ` generates a vector field vanishing at `z` exactly when
`α_i(ξ) = 0` for every coordinate `z_i = q_i + i p_i` that is nonzero. -/
theorem mem_ker_weightInfinitesimalAction_iff (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (ξ : 𝔱) :
    ξ ∈ LinearMap.ker (weightInfinitesimalAction α x) ↔
      ∀ i, (x.1 i ≠ 0 ∨ x.2 i ≠ 0) → α i ξ = 0 := by
  rw [LinearMap.mem_ker, weightInfinitesimalAction_apply, weightGenerator_apply_eq_zero_iff]

/-- The moment map equation `ω(ξ_M(z), v) = dμ_z(v)(ξ)` of the weight model. -/
theorem stdSymplecticForm_weightInfinitesimalAction (α : ι → StrongDual ℝ 𝔱)
    (x v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (ξ : 𝔱) :
    stdSymplecticForm (weightInfinitesimalAction α x ξ) v =
      fderiv ℝ (weightMomentMap α) x v ξ := by
  rw [weightInfinitesimalAction_apply, ← hamiltonianVectorField_weightMomentMap,
    SymplecticForm.apply_hamiltonianVectorField,
    (hasFDerivAt_weightMomentMap_apply α ξ x).fderiv, (hasFDerivAt_weightMomentMap α x).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, coe_innerSL_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, mul_neg, neg_add_rev, sum_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst']
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Orbit rank in the weight model.** The orbit through `z` has dimension the rank of the
weights `α_i` for which the coordinate `z_i = q_i + i p_i` is nonzero. -/
theorem finrank_range_weightInfinitesimalAction (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Module.finrank ℝ (LinearMap.range (weightInfinitesimalAction α x)) =
      Module.finrank ℝ (Submodule.span ℝ (α '' {i | x.1 i ≠ 0 ∨ x.2 i ≠ 0})) := by
  let J : StrongDual ℝ 𝔱 →ₗ[ℝ] Module.Dual ℝ 𝔱 := ContinuousLinearMap.coeLM ℝ
  have hJ : Function.Injective J := ContinuousLinearMap.coe_injective
  let D := (stdSymplecticForm (V := EuclideanSpace ℝ ι)).toBilinForm.toDual
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).nondegenerate
  -- By the moment map equation and antisymmetry of `ω`, `dμ_z` is `-(A^* ∘ ω♭)` up to the
  -- inclusion `J` of the continuous dual, where `A` is the infinitesimal action at `z`.
  have key : J ∘ₗ (fderiv ℝ (weightMomentMap α) x).toLinearMap =
      -((weightInfinitesimalAction α x).dualMap ∘ₗ D.toLinearMap) := by
    refine LinearMap.ext fun v ↦ LinearMap.ext fun ξ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.dualMap_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.BilinForm.toDual_def, ContinuousLinearMap.coeLM_apply,
      ContinuousLinearMap.coe_coe, D, J]
    rw [← stdSymplecticForm_weightInfinitesimalAction, ← SymplecticForm.neg_eq]
  rw [← range_fderiv_weightMomentMap, (Submodule.equivMapOfInjective J hJ _).finrank_eq,
    ← LinearMap.range_comp, key, LinearMap.range_neg,
    LinearMap.range_comp_of_range_eq_top _ D.range,
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-! ### Orbits of the rotation torus -/

/-- **The kernel of the rotation action.** The rotation by the angles `θ` is the identity of
`ℂ^ι` exactly when every `θ_j` lies in `2πℤ`. -/
theorem weightRotation_eq_id_iff (θ : ι → ℝ) :
    weightRotation θ = ContinuousLinearMap.id ℝ _ ↔ ∀ j, ∃ k : ℤ, k * (2 * π) = θ j := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun x ↦
    (weightRotation_apply_eq_self_iff θ x).2 fun j _ ↦ h j⟩
  have hx : weightRotation θ (WithLp.toLp 2 fun _ ↦ (1 : ℝ), 0) = (WithLp.toLp 2 fun _ ↦ 1, 0) := by
    rw [h, ContinuousLinearMap.id_apply]
  exact (weightRotation_apply_eq_self_iff θ _).1 hx j (Or.inl (by simp))

/-- The rotation by the arguments of the unit complex numbers `e^{i θ_j}` is the rotation by the
angles `θ`: rotations only depend on their angles modulo `2π`. -/
theorem weightRotation_arg_circleExp (θ : ι → ℝ) :
    weightRotation (fun j ↦ Complex.arg (Circle.exp (θ j))) = weightRotation θ := by
  have h (j : ι) : ∃ k : ℤ, k * (2 * π) = Complex.arg (Circle.exp (θ j)) - θ j := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (θ j)))
    exact ⟨k, by linarith⟩
  rw [← sub_add_cancel (fun j ↦ Complex.arg (Circle.exp (θ j))) θ, weightRotation_add,
    (weightRotation_eq_id_iff (_ - θ)).2 h, ContinuousLinearMap.id_comp]

/-- **Stabilizers of the rotation by unit complex numbers.** The rotation `z_j ↦ u_j z_j` by unit
complex numbers `u_j` fixes `z` exactly when `u_j = 1` for every coordinate `z_j = q_j + i p_j`
that is nonzero. -/
theorem weightRotation_arg_apply_eq_self_iff (u : ι → Circle)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (fun j ↦ Complex.arg (u j : ℂ)) x = x ↔
      ∀ j, (x.1 j ≠ 0 ∨ x.2 j ≠ 0) → u j = 1 := by
  rw [weightRotation_apply_eq_self_iff]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  conv_rhs => rw [← Circle.exp_arg (u j), Circle.exp_eq_one]
  exact exists_congr fun k ↦ eq_comm

/-- The rotation by the arguments of unit complex numbers `u_j` multiplies the coordinate
`z_j = q_j + i p_j` by `u_j`: in real coordinates it sends `(q, p)` to
`(Re u_j q_j - Im u_j p_j, Im u_j q_j + Re u_j p_j)_j`. -/
theorem weightRotation_arg_apply (u : ι → Circle) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (fun j ↦ Complex.arg (u j : ℂ)) x =
      (WithLp.toLp 2 fun j ↦ (u j : ℂ).re * x.1 j - (u j : ℂ).im * x.2 j,
        WithLp.toLp 2 fun j ↦ (u j : ℂ).im * x.1 j + (u j : ℂ).re * x.2 j) := by
  ext j <;> simp [Complex.cos_arg (u j).coe_ne_zero, Complex.sin_arg]

/-- **Rotations by unit complex numbers compose by multiplication**: multiplying the coordinates by
`u_j v_j` is multiplying them by `v_j`, then by `u_j`. -/
theorem weightRotation_arg_mul (u v : ι → Circle) :
    weightRotation (fun j ↦ Complex.arg ((u j * v j : Circle) : ℂ)) =
      (weightRotation fun j ↦ Complex.arg (u j : ℂ)).comp
        (weightRotation fun j ↦ Complex.arg (v j : ℂ)) := by
  have h := weightRotation_arg_apply (u * v)
  simp only [Pi.mul_apply] at h
  ext x j <;>
  · simp only [ContinuousLinearMap.comp_apply, h, weightRotation_arg_apply]
    simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    ring

/-- **Orbits of the rotation torus.** Some rotation of `ℂ^ι` carries `z` to `w` exactly when
`|z_j| = |w_j|` for every `j`. -/
theorem exists_weightRotation_apply_eq_iff (x y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (∃ θ, weightRotation θ x = y) ↔ ∀ j, x.1 j ^ 2 + x.2 j ^ 2 = y.1 j ^ 2 + y.2 j ^ 2 := by
  constructor
  · rintro ⟨θ, rfl⟩ j
    simp only [weightRotation_apply_fst, weightRotation_apply_snd]
    linear_combination -(x.1 j ^ 2 + x.2 j ^ 2) * sin_sq_add_cos_sq (θ j)
  · -- Two complex numbers of equal modulus differ by the rotation by the difference of their
    -- arguments.
    have hrotC (z w : ℂ) (hzw : ‖z‖ = ‖w‖) : ∃ θ : ℝ, cos θ * z.re - sin θ * z.im = w.re ∧
        sin θ * z.re + cos θ * z.im = w.im := by
      have hc := cos_add (w.arg - z.arg) z.arg
      have hs := sin_add (w.arg - z.arg) z.arg
      rw [sub_add_cancel] at hc hs
      refine ⟨w.arg - z.arg, ?_, ?_⟩
      · rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
          ← Complex.norm_mul_cos_arg w, ← hzw, hc]
        ring
      · rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
          ← Complex.norm_mul_sin_arg w, ← hzw, hs]
        ring
    intro h
    -- Apply this to the coordinates `q_j + i p_j` of the two points.
    have hrot (j : ι) : ∃ θ : ℝ, cos θ * x.1 j - sin θ * x.2 j = y.1 j ∧
        sin θ * x.1 j + cos θ * x.2 j = y.2 j := by
      refine hrotC ⟨x.1 j, x.2 j⟩ ⟨y.1 j, y.2 j⟩ ?_
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_mk, Complex.normSq_mk]
      linear_combination h j
    choose θ hθ using hrot
    exact ⟨θ, by ext j <;> simp [hθ]⟩

/-- Rotations preserve the squared radius `‖q‖² + ‖p‖²` of `ℂ^ι`. -/
@[simp]
theorem norm_fst_sq_add_norm_snd_sq_weightRotation (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖(weightRotation θ x).1‖ ^ 2 + ‖(weightRotation θ x).2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  have h := (exists_weightRotation_apply_eq_iff x (weightRotation θ x)).1 ⟨θ, rfl⟩
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_add_distrib]

/-- **Fixed points of the weight action.** A point of `ℂ^ι` is fixed by the action of every
`ξ ∈ 𝔱` exactly when its coordinates `z_j` vanish along the nonzero weights `α_j`. -/
theorem forall_weightRotation_apply_eq_self_iff (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (∀ ξ, weightRotation (fun j ↦ α j ξ) x = x) ↔ ∀ j, α j ≠ 0 → x.1 j = 0 ∧ x.2 j = 0 := by
  simp only [weightRotation_apply_eq_self_iff]
  constructor
  · intro h j hj
    by_contra hx
    obtain ⟨η, hη⟩ : ∃ η, α j η ≠ 0 := by
      by_contra! H
      exact hj (ContinuousLinearMap.ext H)
    -- The element `ξ = (π / α_j(η)) η` rotates the `j`-th coordinate by the angle `π`.
    obtain ⟨k, hk⟩ := h ((π / α j η) • η) j (by tauto)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hη] at hk
    have h2k : ((2 * k : ℤ) : ℝ) = (1 : ℤ) :=
      mul_right_cancel₀ pi_ne_zero (by push_cast; linear_combination hk)
    have := Int.cast_injective h2k
    omega
  · intro h ξ j hj
    by_cases hα : α j = 0
    · exact ⟨0, by simp [hα]⟩
    · exact absurd (h j hα) (by tauto)

/-! ### Linearly independent weights -/

/-- For linearly independent weights, the moment map determines the moduli `|z_j|`: two points of
`ℂ^ι` have the same moment image exactly when `|z_j| = |w_j|` for every `j`. -/
theorem weightMomentMap_eq_weightMomentMap_iff {α : ι → StrongDual ℝ 𝔱}
    (hα : LinearIndependent ℝ α) (x y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap α x = weightMomentMap α y ↔
      ∀ j, x.1 j ^ 2 + x.2 j ^ 2 = y.1 j ^ 2 + y.2 j ^ 2 := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hsum : ∑ j, ((-(1 / 2) * (x.1 j ^ 2 + x.2 j ^ 2)) - (-(1 / 2) * (y.1 j ^ 2 + y.2 j ^ 2)))
        • α j = 0 := by
      rw [Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ (α j), Finset.sum_sub_distrib,
        ← weightMomentMap_def, ← weightMomentMap_def, h, sub_self]
    linarith [Fintype.linearIndependent_iff.1 hα _ hsum j]
  · simp only [weightMomentMap_def, h]

/-- **Fibres of the moment map are orbits.** For linearly independent weights, two points of
`ℂ^ι` have the same moment image exactly when the action of some `ξ ∈ 𝔱` carries one to the
other. -/
theorem weightMomentMap_eq_weightMomentMap_iff_exists_weightRotation {α : ι → StrongDual ℝ 𝔱}
    (hα : LinearIndependent ℝ α) (x y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap α x = weightMomentMap α y ↔ ∃ ξ, weightRotation (fun j ↦ α j ξ) x = y := by
  refine ⟨fun h ↦ ?_, fun ⟨ξ, hξ⟩ ↦ hξ ▸ (weightMomentMap_weightRotation α _ x).symm⟩
  obtain ⟨θ, rfl⟩ := (exists_weightRotation_apply_eq_iff x y).2
    ((weightMomentMap_eq_weightMomentMap_iff hα x y).1 h)
  -- Linearly independent functionals take every family of values `θ` simultaneously.
  have hli : LinearIndependent ℝ fun j ↦ ⇑(α j) :=
    Fintype.linearIndependent_iff.2 fun g hg ↦ Fintype.linearIndependent_iff.1 hα g
      (ContinuousLinearMap.ext fun ξ ↦ by simpa using congrFun hg ξ)
  have hθ : θ ∈ Submodule.span ℝ (Set.range (flip fun j ↦ ⇑(α j))) := by
    rw [span_flip_eq_top_iff_linearIndependent.2 hli]
    trivial
  let A : 𝔱 →ₗ[ℝ] ι → ℝ := LinearMap.pi fun j ↦ (α j : 𝔱 →ₗ[ℝ] ℝ)
  have hA : Set.range (flip fun j ↦ ⇑(α j)) = (LinearMap.range A : Set (ι → ℝ)) := by
    ext v
    simp [A, flip, funext_iff]
  rw [hA, Submodule.span_eq] at hθ
  obtain ⟨ξ, hξ⟩ := hθ
  exact ⟨ξ, by rw [← hξ]; rfl⟩

/-- For linearly independent weights, the origin is the only point of `ℂ^ι` mapped to the apex
`0` of the moment cone. -/
@[simp]
theorem weightMomentMap_eq_zero_iff {α : ι → StrongDual ℝ 𝔱} (hα : LinearIndependent ℝ α)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : weightMomentMap α x = 0 ↔ x = 0 := by
  rw [← weightMomentMap_zero α, weightMomentMap_eq_weightMomentMap_iff hα]
  simp only [Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Prod.ext_iff, PiLp.ext_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun h j ↦ by simp [h.1 j, h.2 j]⟩ <;>
    nlinarith [h j, sq_nonneg (x.1 j), sq_nonneg (x.2 j)]

/-- If some `ξ ∈ 𝔱` makes every weight positive, the origin is the only point of `ℂ^ι` mapped
to `0`: evaluated at `ξ`, the moment map is `-½ Σ_j α_j(ξ) |z_j|²`, a negatively weighted sum of
the `|z_j|²`. -/
theorem weightMomentMap_eq_zero_iff_of_pos {α : ι → StrongDual ℝ 𝔱} {ξ : 𝔱}
    (hξ : ∀ j, 0 < α j ξ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap α x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightMomentMap_zero α⟩
  have hsum : ∑ j, α j ξ * (x.1 j ^ 2 + x.2 j ^ 2) = 0 := by
    have hξx := congrArg (· ξ) h
    simp only [weightMomentMap_apply, zero_apply] at hξx
    linarith
  have hx (j : ι) : x.1 j ^ 2 + x.2 j ^ 2 = 0 :=
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hξ j).le (by positivity)).1 hsum j (Finset.mem_univ j))).resolve_left
      (hξ j).ne'
  ext j
  · exact pow_eq_zero_iff two_ne_zero |>.1
      ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 (hx j)).1
  · exact pow_eq_zero_iff two_ne_zero |>.1
      ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 (hx j)).2

/-- **Fixed points lie over the apex.** For linearly independent weights, a point of `ℂ^ι` is
fixed by the whole action of `𝔱` exactly when its moment image is the apex `0` of the moment
cone, and then it is the origin. -/
theorem forall_weightRotation_apply_eq_self_iff_weightMomentMap_eq_zero
    {α : ι → StrongDual ℝ 𝔱} (hα : LinearIndependent ℝ α)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (∀ ξ, weightRotation (fun j ↦ α j ξ) x = x) ↔ weightMomentMap α x = 0 := by
  rw [forall_weightRotation_apply_eq_self_iff, weightMomentMap_eq_zero_iff hα]
  simp only [fun j ↦ hα.ne_zero j, ne_eq, not_false_eq_true, forall_const, Prod.ext_iff,
    PiLp.ext_iff, Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply]
  exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩

/-- **The apex is a vertex.** For linearly independent weights, the apex `0` of the moment cone
is an extreme point of the image of the moment map. -/
theorem zero_mem_extremePoints_range_weightMomentMap {α : ι → StrongDual ℝ 𝔱}
    (hα : LinearIndependent ℝ α) :
    (0 : StrongDual ℝ 𝔱) ∈ Set.extremePoints ℝ (Set.range (weightMomentMap α)) := by
  refine mem_extremePoints_iff_left.2 ⟨⟨0, weightMomentMap_zero α⟩, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨s, t, hs, ht, -, hst⟩
  -- The coefficients of `s μ(x) + t μ(y)` in the independent weights all vanish.
  have hsum : ∑ j, (s * (-(1 / 2) * (x.1 j ^ 2 + x.2 j ^ 2)) +
      t * (-(1 / 2) * (y.1 j ^ 2 + y.2 j ^ 2))) • α j = 0 := by
    rw [Finset.sum_congr rfl fun j _ ↦ (add_smul _ _ (α j)).trans
        (congrArg₂ (· + ·) (mul_smul _ _ _) (mul_smul _ _ _)), Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum, ← weightMomentMap_def, ← weightMomentMap_def, hst]
  have hx (j : ι) : x.1 j ^ 2 + x.2 j ^ 2 = 0 := by
    have hc := Fintype.linearIndependent_iff.1 hα _ hsum j
    have hx : 0 ≤ s * (x.1 j ^ 2 + x.2 j ^ 2) := by positivity
    have hy : 0 ≤ t * (y.1 j ^ 2 + y.2 j ^ 2) := by positivity
    exact (mul_eq_zero.1 (by linarith : s * (x.1 j ^ 2 + x.2 j ^ 2) = 0)).resolve_left hs.ne'
  rw [← weightMomentMap_zero α, weightMomentMap_eq_weightMomentMap_iff hα]
  simpa using hx

/-- **The apex is not an interior point.** For a nonempty family of linearly independent weights,
the apex `0` of the moment cone is not an interior point of the image of the moment map. So the
image of the fixed point lies on the boundary of the moment image; this fails for dependent
weights (`TauCeti.zero_mem_interior_range_weightMomentMap_id_neg_id`). -/
theorem zero_notMem_interior_range_weightMomentMap [Nonempty ι] {α : ι → StrongDual ℝ 𝔱}
    (hα : LinearIndependent ℝ α) :
    (0 : StrongDual ℝ 𝔱) ∉ interior (Set.range (weightMomentMap α)) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have : Nontrivial (StrongDual ℝ 𝔱) := ⟨⟨α j₀, 0, hα.ne_zero j₀⟩⟩
  exact fun h0 ↦ Set.disjoint_left.1 (disjoint_interior_extremePoints _) h0
    (zero_mem_extremePoints_range_weightMomentMap hα)

/-! ### An apex in the interior of the moment image -/

/-- The circle `ℝ / 2πℤ` acts on `ℂ²` with the weights `1` and `-1`, that is by
`(z₁, z₂) ↦ (e^{iξ} z₁, e^{-iξ} z₂)`, and this action is effective: `ξ ∈ ℝ` acts trivially
exactly when `ξ ∈ 2πℤ`. -/
theorem weightRotation_id_neg_id_eq_id_iff (ξ : ℝ) :
    weightRotation (fun j ↦ ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ] j ξ) =
      ContinuousLinearMap.id ℝ _ ↔ ∃ k : ℤ, k * (2 * π) = ξ := by
  rw [weightRotation_eq_id_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.id_apply, neg_apply]
  refine ⟨fun h ↦ h.1, fun ⟨k, hk⟩ ↦ ⟨⟨k, hk⟩, ⟨-k, by push_cast; linear_combination -hk⟩⟩⟩

/-- The moment map of the circle action with the weights `1` and `-1` is
`ξ ↦ -½ ξ (|z₀|² - |z₁|²)`. -/
theorem weightMomentMap_id_neg_id_apply (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (ξ : ℝ) :
    weightMomentMap ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ] x ξ =
      -(1 / 2) * ξ * ((x.1 0 ^ 2 + x.2 0 ^ 2) - (x.1 1 ^ 2 + x.2 1 ^ 2)) := by
  simp only [weightMomentMap_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ContinuousLinearMap.id_apply, neg_apply]
  ring

/-- **The apex can be interior beyond complexity zero.** For the effective circle action on `ℂ²`
with the weights `1` and `-1` (`TauCeti.weightRotation_id_neg_id_eq_id_iff`), the image of the
moment map is the whole dual line. -/
theorem range_weightMomentMap_id_neg_id :
    Set.range (weightMomentMap ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ]) =
      Set.univ := by
  refine Set.eq_univ_of_forall fun ν ↦ ?_
  -- A covector on `ℝ` is determined by its value `c` at `1`. Realize `c` by the coordinates
  -- `√(max (-2c) 0)` and `√(max (2c) 0)`, one of which vanishes.
  refine ⟨(WithLp.toLp 2 ![√(-(2 * ν 1)), √(2 * ν 1)], 0), ContinuousLinearMap.ext_ring ?_⟩
  simp only [weightMomentMap_id_neg_id_apply, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, PiLp.zero_apply, Real.sq_sqrt']
  linear_combination (1 / 2) * max_zero_sub_max_neg_zero_eq_self (2 * ν 1)

/-- **The apex can be interior beyond complexity zero.** For the effective circle action on `ℂ²`
with the weights `1` and `-1`, the image `0` of the fixed point `0` is an interior point of the
moment image. So the linear independence of the weights in
`TauCeti.zero_notMem_interior_range_weightMomentMap` cannot be replaced by effectiveness of the
action. -/
theorem zero_mem_interior_range_weightMomentMap_id_neg_id :
    (0 : StrongDual ℝ ℝ) ∈ interior
      (Set.range (weightMomentMap ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ])) := by
  rw [range_weightMomentMap_id_neg_id, interior_univ]
  exact Set.mem_univ _

/-- For the circle action on `ℂ²` with the weights `1` and `1`, the zero level of the moment map is
the origin: `|z₀|² + |z₁|²` vanishes only at the fixed point, so `0` is the maximum of
`μ = -½ (|z₀|² + |z₁|²)`, attained only there. -/
theorem weightMomentMap_id_id_eq_zero_iff
    {x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    weightMomentMap ![ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ] x = 0 ↔ x = 0 :=
  weightMomentMap_eq_zero_iff_of_pos (ξ := 1) (fun j ↦ by fin_cases j <;> simp) x

/-! ### Rotations by multiples of `2π` -/

/-- The action of `2π v` fixes `z` exactly when the weights along the nonzero coordinates of `z`
take integer values at `v`. -/
theorem weightRotation_two_pi_smul_apply_eq_self_iff (α : ι → StrongDual ℝ 𝔱) (v : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (fun j ↦ α j ((2 * π) • v)) x = x ↔
      ∀ j, (x.1 j ≠ 0 ∨ x.2 j ≠ 0) → ∃ k : ℤ, α j v = k := by
  rw [weightRotation_apply_eq_self_iff]
  refine forall₂_congr fun j _ ↦ exists_congr fun k ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm (2 * π), mul_left_inj' two_pi_pos.ne', eq_comm]

end InfinitesimalAction

/-! ### The rotation torus `(ℝ / 2πℤ)^ι` -/

section TorusRotation

variable [Fintype ι] {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]

/-- The rotation `z_j ↦ exp(-i θ_j) z_j` of `ℂ^ι` by angles `θ ∈ (ℝ / 2πℤ)^ι`, in the real
coordinates `z_j = q_j + i p_j`. On representatives it is `TauCeti.weightRotation (-θ)`
(`TauCeti.torusRotation_coe`). -/
def torusRotation (θ : ι → AddCircle (2 * π)) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        (WithLp.toLp 2 fun j ↦ cos_periodic.lift (θ j) * x.1 j + sin_periodic.lift (θ j) * x.2 j,
          WithLp.toLp 2 fun j ↦
            -(sin_periodic.lift (θ j) * x.1 j) + cos_periodic.lift (θ j) * x.2 j)
      map_add' := fun x y ↦ by ext j <;> simp <;> ring
      map_smul' := fun a x ↦ by ext j <;> simp <;> ring }

/-- The first coordinates of the rotation by `θ ∈ (ℝ / 2πℤ)^ι`. This is not a simp lemma, so that
simp keeps `TauCeti.torusRotation_apply_normSq` available. -/
theorem torusRotation_apply_fst (θ : ι → AddCircle (2 * π))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : ι) :
    (torusRotation θ x).1 j = cos_periodic.lift (θ j) * x.1 j + sin_periodic.lift (θ j) * x.2 j :=
  (rfl)

/-- The second coordinates of the rotation by `θ ∈ (ℝ / 2πℤ)^ι`. This is not a simp lemma, so that
simp keeps `TauCeti.torusRotation_apply_normSq` available. -/
theorem torusRotation_apply_snd (θ : ι → AddCircle (2 * π))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : ι) :
    (torusRotation θ x).2 j =
      -(sin_periodic.lift (θ j) * x.1 j) + cos_periodic.lift (θ j) * x.2 j :=
  (rfl)

/-- On representatives `t : ι → ℝ` of the angles, the rotation of `ℂ^ι` by `t` modulo `2π` is
`z_j ↦ exp(-i t_j) z_j`, the weight-model rotation by `-t`. -/
@[simp]
theorem torusRotation_coe (t : ι → ℝ) :
    torusRotation (fun j ↦ (t j : AddCircle (2 * π))) = weightRotation (-t) := by
  ext x j <;> simp [torusRotation, cos_neg, sin_neg]

@[simp]
theorem torusRotation_zero :
    torusRotation (0 : ι → AddCircle (2 * π)) = ContinuousLinearMap.id ℝ _ := by
  simpa [← Pi.zero_def] using torusRotation_coe (0 : ι → ℝ)

/-- Rotations compose by adding angles. -/
theorem torusRotation_add (θ θ' : ι → AddCircle (2 * π)) :
    torusRotation (θ + θ') = (torusRotation θ).comp (torusRotation θ') := by
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq θ
  obtain ⟨t', rfl⟩ := AddCircle.exists_pi_coe_eq θ'
  rw [torusRotation_coe, torusRotation_coe, ← weightRotation_add, ← neg_add, ← torusRotation_coe]
  simp only [Pi.add_def, Pi.add_apply, QuotientAddGroup.mk_add]

/-- Rotations by angles in `(ℝ / 2πℤ)^ι` preserve the standard symplectic form. -/
theorem stdSymplecticForm_torusRotation (θ : ι → AddCircle (2 * π))
    (x y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm (torusRotation θ x) (torusRotation θ y) = stdSymplecticForm x y := by
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq θ
  rw [torusRotation_coe, stdSymplecticForm_weightRotation]

/-- The rotation `z_j ↦ exp(-i θ_j) z_j` preserves each modulus `|z_j|`. -/
@[simp]
theorem torusRotation_apply_normSq (θ : ι → AddCircle (2 * π))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : ι) :
    (torusRotation θ x).1 j ^ 2 + (torusRotation θ x).2 j ^ 2 = x.1 j ^ 2 + x.2 j ^ 2 := by
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq θ
  rw [torusRotation_coe]
  exact ((exists_weightRotation_apply_eq_iff x _).1 ⟨-t, rfl⟩ j).symm

/-- The rotation `z_j ↦ exp(-i θ_j) z_j` preserves the moment map of the weight model. -/
@[simp]
theorem weightMomentMap_torusRotation (α : ι → StrongDual ℝ 𝔱) (θ : ι → AddCircle (2 * π))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap α (torusRotation θ x) = weightMomentMap α x := by
  simp only [weightMomentMap_def, torusRotation_apply_normSq]

/-- **Stabilizers of the rotation torus, coordinatewise.** The rotation by `θ ∈ (ℝ / 2πℤ)^ι` fixes
the coordinate `z_j` of `z ∈ ℂ^ι` exactly when `z_j = 0` or `θ_j = 0`. -/
theorem torusRotation_apply_eq_self_iff_apply (θ : ι → AddCircle (2 * π))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : ι) :
    (torusRotation θ x).1 j = x.1 j ∧ (torusRotation θ x).2 j = x.2 j ↔
      (x.1 j ≠ 0 ∨ x.2 j ≠ 0) → θ j = 0 := by
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq θ
  rw [torusRotation_coe, weightRotation_apply_eq_self_iff_apply, AddCircle.coe_eq_zero_iff]
  refine imp_congr_right fun _ ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩⟩
  · rw [zsmul_eq_mul]
    simp only [Pi.neg_apply] at hk
    push_cast
    linarith
  · rw [zsmul_eq_mul] at hk
    simp only [Pi.neg_apply]
    push_cast
    linarith

/-- **Stabilizers of the rotation torus.** The rotation by `θ ∈ (ℝ / 2πℤ)^ι` fixes `z ∈ ℂ^ι`
exactly when `θ_j = 0` for every coordinate `z_j` that is nonzero. -/
theorem torusRotation_apply_eq_self_iff (θ : ι → AddCircle (2 * π))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    torusRotation θ x = x ↔ ∀ j, (x.1 j ≠ 0 ∨ x.2 j ≠ 0) → θ j = 0 := by
  simp only [Prod.ext_iff, PiLp.ext_iff, ← forall_and]
  exact forall_congr' (torusRotation_apply_eq_self_iff_apply θ x)

/-- The action of the rotation torus is jointly continuous. -/
theorem continuous_torusRotation :
    Continuous fun p : (ι → AddCircle (2 * π)) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
      torusRotation p.1 p.2 := by
  have hcos : Continuous (cos_periodic.lift : AddCircle (2 * π) → ℝ) :=
    continuous_quot_lift _ continuous_cos
  have hsin : Continuous (sin_periodic.lift : AddCircle (2 * π) → ℝ) :=
    continuous_quot_lift _ continuous_sin
  have hθ (j : ι) : Continuous fun p : (ι → AddCircle (2 * π)) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ p.1 j :=
    (continuous_apply j).comp continuous_fst
  have h1 (j : ι) : Continuous fun p : (ι → AddCircle (2 * π)) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ p.2.1 j :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)
  have h2 (j : ι) : Continuous fun p : (ι → AddCircle (2 * π)) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ p.2.2 j :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_snd)
  refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_))
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_))
  · exact ((hcos.comp (hθ j)).mul (h1 j)).add ((hsin.comp (hθ j)).mul (h2 j))
  · exact (((hsin.comp (hθ j)).mul (h1 j)).neg).add ((hcos.comp (hθ j)).mul (h2 j))

end TorusRotation

end TauCeti
