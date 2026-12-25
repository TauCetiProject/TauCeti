/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# The Euclidean tangent space of the probability simplex

For a finite index type `ι`, the tangent space of the probability simplex on `ι` is the kernel
of the coordinate sum, with the Euclidean structure induced from the coordinate space. Its
vectors are those of `TauCeti.singleParityCheckCode ℝ ι`. A permutation `σ` of `ι` permutes the
coordinates of this space by a linear isometry equivalence (`TauCeti.permSimplexTangent σ`).

The open simplex, read in the tangent space by subtracting a vector `c`, is an intersection of open
half-spaces, so it is convex (`TauCeti.simplexTangent.convex_setOf_forall_add_pos`). It contains a
neighbourhood of `0` if `c` lies in the open simplex
(`TauCeti.simplexTangent.eventually_forall_add_pos_and_sum_eq_one`).
-/

public noncomputable section

open Module Topology

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- The sum-zero hyperplane with the Euclidean structure of the coordinate space. -/
def simplexTangent : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (singleParityCheckCode ℝ ι).comap (EuclideanSpace.equiv ι ℝ).toLinearMap

variable {ι} in
@[simp]
theorem mem_simplexTangent {z : EuclideanSpace ℝ ι} :
    z ∈ simplexTangent ι ↔ ∑ i, z i = 0 :=
  mem_singleParityCheckCode ℝ ι

variable {ι} in
/-- Two sum-zero vectors with the same coordinate differences are equal. -/
theorem simplexTangent.ext_of_sub {z w : simplexTangent ι}
    (h : ∀ i j, z.val j - z.val i = w.val j - w.val i) : z = w := by
  have hz := mem_simplexTangent.1 z.property
  have hw := mem_simplexTangent.1 w.property
  ext k
  have : Nonempty ι := ⟨k⟩
  have hsum : ∑ l, (z.val l - w.val l) = 0 := by
    rw [Finset.sum_sub_distrib, hz, hw, sub_zero]
  have hconst (l : ι) : z.val l - w.val l = z.val k - w.val k := by
    linarith [h k l]
  rw [Finset.sum_congr rfl fun l _ => hconst l, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  linarith [(mul_eq_zero.1 hsum).resolve_left hcard]

/-- The simplex tangent hyperplane has dimension one less than the number of coordinates. -/
theorem finrank_simplexTangent :
    finrank ℝ (simplexTangent ι) = Fintype.card ι - 1 := by
  rw [simplexTangent, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    finrank_singleParityCheckCode]

variable {ι} in
/-- With at most one coordinate, the simplex tangent space is trivial. -/
theorem subsingleton_simplexTangent (h : Fintype.card ι ≤ 1) : Subsingleton (simplexTangent ι) :=
  finrank_zero_iff.1 (by rw [finrank_simplexTangent]; omega)

variable {ι} in
/-- With at least three coordinates, the simplex tangent hyperplane has dimension at least two. -/
theorem two_le_finrank_simplexTangent (h : 3 ≤ Fintype.card ι) :
    2 ≤ finrank ℝ (simplexTangent ι) := by
  rw [finrank_simplexTangent]
  omega

variable {ι}

/-- The vectors of the simplex tangent space whose translate by `c` has positive coordinates form a
convex set. -/
theorem simplexTangent.convex_setOf_forall_add_pos (c : EuclideanSpace ℝ ι) :
    Convex ℝ {t : simplexTangent ι | ∀ i, 0 < (t.val + c) i} := by
  -- The set is an intersection of open half-spaces.
  let f (i : ι) : simplexTangent ι →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).toLinearMap ∘ₗ (simplexTangent ι).subtype
  have h : {t : simplexTangent ι | ∀ i, 0 < (t.val + c) i} = ⋂ i, {t | -c i < f i t} := by
    ext t
    simp [f, neg_lt_iff_pos_add]
  rw [h]
  exact convex_iInter fun i => convex_halfSpace_gt (f i).isLinear (-c i)

/-- Near a point `v` of the open simplex, the points `v + w` with `w` in the simplex tangent space
lie in the open simplex. -/
theorem simplexTangent.eventually_forall_add_pos_and_sum_eq_one {v : EuclideanSpace ℝ ι}
    (hv : ∀ i, 0 < v i) (hv1 : ∑ i, v i = 1) :
    ∀ᶠ w : simplexTangent ι in 𝓝 0, (∀ i, 0 < (v + w.val) i) ∧ ∑ i, (v + w.val) i = 1 := by
  have hpos : ∀ᶠ w : simplexTangent ι in 𝓝 0, ∀ i, 0 < (v + w.val) i :=
    Filter.eventually_all.2 fun i => (show Continuous fun w : simplexTangent ι =>
      (v + w.val) i by fun_prop).continuousAt.eventually_const_lt (by simpa using hv i)
  filter_upwards [hpos] with w hw
  exact ⟨hw, by simp [Finset.sum_add_distrib, hv1, mem_simplexTangent.1 w.property]⟩

/-- The permutation of coordinates `z ↦ z ∘ σ⁻¹` by a permutation `σ` of the labels, as a linear
isometry equivalence of the simplex tangent space `simplexTangent ι`: Mathlib's coordinate
permutation `LinearIsometryEquiv.piLpCongrLeft` restricted to the sum-zero hyperplane, which it
maps onto itself. -/
def permSimplexTangent (σ : Equiv.Perm ι) : simplexTangent ι ≃ₗᵢ[ℝ] simplexTangent ι :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).submoduleMap (simplexTangent ι)).trans
    (LinearIsometryEquiv.ofEq _ _ <| by
      ext z
      simp [Submodule.mem_map_equiv, Equiv.sum_comp])

/-- As a vector of the coordinate space, the permuted vector is the image of `z` under Mathlib's
coordinate permutation `LinearIsometryEquiv.piLpCongrLeft`. Not `@[simp]`: the coordinate form
`permSimplexTangent_apply` is the simp normal form. -/
theorem coe_permSimplexTangent (σ : Equiv.Perm ι) (z : simplexTangent ι) :
    (permSimplexTangent σ z : EuclideanSpace ℝ ι) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ (z : EuclideanSpace ℝ ι) := by
  -- The body of `permSimplexTangent` is not exposed, so this unfolds it inside the module
  -- rather than as a term-mode `rfl` lemma that importers would have to check.
  rfl

/-- The coordinates of the permuted vector: `(σ · z)_k = z_{σ⁻¹ k}`. -/
@[simp]
theorem permSimplexTangent_apply (σ : Equiv.Perm ι) (z : simplexTangent ι) (k : ι) :
    (permSimplexTangent σ z).val k = z.val (σ.symm k) := by
  rw [coe_permSimplexTangent, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- The inverse of the permutation isometry of `σ` is the permutation isometry of `σ⁻¹`. -/
@[simp]
theorem permSimplexTangent_symm (σ : Equiv.Perm ι) :
    (permSimplexTangent σ).symm = permSimplexTangent σ.symm :=
  LinearIsometryEquiv.ext fun z => (permSimplexTangent σ).injective <| by
    ext k
    simp

/-- The identity permutation acts as the identity isometry. -/
@[simp]
theorem permSimplexTangent_refl :
    permSimplexTangent (Equiv.refl ι) = LinearIsometryEquiv.refl ℝ (simplexTangent ι) :=
  LinearIsometryEquiv.ext fun z => by
    ext k
    simp

/-- Permuting by `σ` and then by `τ` is permuting by the composite `σ.trans τ`. -/
theorem permSimplexTangent_trans (σ τ : Equiv.Perm ι) :
    permSimplexTangent (σ.trans τ) = (permSimplexTangent σ).trans (permSimplexTangent τ) :=
  LinearIsometryEquiv.ext fun z => by
    ext k
    simp

/-- A nonzero tangent vector of the simplex has a coordinate strictly below its maximal
coordinate: its coordinates sum to zero, so they are not all equal. -/
theorem simplexTangent.exists_val_lt_of_ne_zero {d : simplexTangent ι} (hd : d ≠ 0) {i : ι}
    (hi : ∀ j, d.val j ≤ d.val i) : ∃ j, d.val j < d.val i := by
  by_contra! h
  have hc : ∀ k, d.val k = d.val i := fun k => le_antisymm (hi k) (h k)
  have hsum := mem_simplexTangent.1 d.property
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have hdi : d.val i = 0 := (mul_eq_zero.1 hsum).resolve_left hcard
  exact hd (Subtype.ext (PiLp.ext fun k => by simp [hc k, hdi]))

end TauCeti
