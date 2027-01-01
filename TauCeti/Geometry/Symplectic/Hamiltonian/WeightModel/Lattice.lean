/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Orbit
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.Geometry.Toric.Delzant.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Countable

/-!
# Integral weights of the weight model

Let `α : ι → StrongDual ℝ 𝔱` be weights on the Lie algebra `𝔱` of a torus, acting on
`ℂ^ι = EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` by `ξ • z = (exp(i α_j(ξ)) z_j)_j`
(`TauCeti.weightRotation`), with moment map `μ(z) = -½ Σ_j |z_j|² α_j`
(`TauCeti.weightMomentMap`). The orbits and fixed points of this local model are described in
`TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Orbit`; this file relates the model to the
period lattice of the torus.

**Integral weights.** Let `i : N →+ 𝔱` be an integral lattice (`TauCeti.Toric.IsIntegralLattice`),
so that `2π i(N)` is the period lattice of the torus `𝔱 / 2π i(N)`. The action of `𝔱` on `ℂ^ι`
descends to this torus exactly when every weight takes integer values on `i(N)`, that is, when
every weight is the real extension of an integral character of `N`.

**Weights forming a lattice basis.** Suppose finally that the weights are dual to a `ℤ`-basis `b`
of `N`: `α_j(i n)` is the `j`-th coordinate of `n` in `b`. This is the local model of a symplectic
toric manifold at a fixed point. Then:

* `μ(z)` paired with `i(b_k)` is `-½ |z_k|²`, and the image of `μ` is the simplicial cone
  `{ν | ν(i(b_k)) ≤ 0 for all k}`, the facet polyhedron with inward normals `-b_k` and support
  constants `0`;
* the stabilizer of `z` in `𝔱` is `2π i(N) + span{i(b_k) | z_k = 0}`, the preimage of the subtorus
  spanned by the normals `i(b_k)` of the facets `ν(i(b_k)) = 0` containing `μ(z)`;
* the torus acts effectively, and it acts freely at `z` exactly when `μ(z)` lies in the open cone
  `{ν | ν(i(b_k)) < 0 for all k}`.

**Effective models of complexity zero.** Conversely, let there be at most `dim 𝔱` weights, and
suppose the action of `𝔱` descends to an effective action of the torus: `ξ` acts trivially
exactly when `ξ ∈ 2π i(N)`. Then the weights are dual to a `ℤ`-basis of `N`, so all of the above
applies. The weights take integer values on `i(N)`, since `2π i(N)` acts trivially; they are
linearly independent, since a line of trivially acting elements cannot lie in the countable set
`2π i(N)`; so they identify `𝔱` with `ℝ^ι`, and effectiveness says that this identification
carries `i(N)` onto `ℤ^ι`. This is the step from the weight normal form of an effective toric
action at a fixed point to the smoothness of the moment polytope at the image of that point.

**Recognizing a weight basis.** Weights forming a basis of `𝔱*` are dual to a basis of the
lattice of elements acting trivially, divided by `2π`, and their moment image is the simplicial
cone cut out by that basis. A simplicial cone determines the lattice basis cutting it out, so such
weights are determined, up to relabelling, by their kernel and their moment image together.

## Main results

* `TauCeti.forall_weightRotation_two_pi_smul_eq_id_iff`: the action descends to the torus
  `𝔱 / 2π i(N)` exactly when the weights are integral.
* `TauCeti.weightRotation_apply_eq_self_iff_of_basis`: stabilizers for weights dual to a lattice
  basis.
* `TauCeti.weightRotation_apply_eq_self_iff_of_basis_weightMomentMap`: the stabilizer of `z` is
  determined by the facets of the moment cone through `μ(z)`.
* `TauCeti.range_weightMomentMap_of_basis`,
  `TauCeti.range_weightMomentMap_eq_facetPolyhedron_of_basis`: the image is the simplicial cone of
  the basis.
* `TauCeti.linearIndependent_of_forall_apply_eq_coord`: such weights are linearly independent, so
  the results of the basic weight model for independent weights apply to them.
* `TauCeti.weightRotation_eq_id_iff_of_basis`,
  `TauCeti.forall_weightRotation_apply_eq_self_imp_iff_of_basis`: the torus acts effectively, and
  freely exactly over the open cone.
* `TauCeti.eq_zero_of_forall_apply_eq_zero_of_weightRotation`: when only the elements of
  `2π i(N)` act trivially, the weights have no common zero but `0`.
* `TauCeti.exists_basis_iff_forall_weightRotation_eq_id_iff`: at most `dim 𝔱` weights are dual to
  a lattice basis exactly when the torus `𝔱 / 2π i(N)` acts effectively.
* `TauCeti.exists_equiv_apply_eq_of_range_weightMomentMap_eq`: weights forming a basis of `𝔱*` are
  determined up to relabelling by the elements of `𝔱` acting trivially and by the moment image;
  for faithful characters of a group read through a common exponential, the moment image alone
  determines the characters
  (`TauCeti.exists_equiv_apply_eq_of_faithful_of_range_weightMomentMap_eq`).

## References

* Victor Guillemin and Shlomo Sternberg, *Convexity properties of the moment mapping*, Invent.
  Math. 67 (1982), Section 2.
* Thomas Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull.
  Soc. Math. France 116 (1988), 315–339.
* Ana Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Math. 1764, Springer
  (2001), Sections 27–29.
-/

public section

noncomputable section

namespace TauCeti

open Real

variable {ι : Type*} [Fintype ι]
variable {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]

/-! ### Integral weights -/

section Integral

variable {N : Type*} [AddCommGroup N] {i : N →+ 𝔱}

/-- **Integral weights.** For an integral lattice `i : N →+ 𝔱`, the action of `𝔱` on `ℂ^ι`
descends to the torus `𝔱 / 2π i(N)`, that is, `2π i(n)` acts trivially for every `n : N`, exactly
when every weight is the real extension of an integral character of `N`. -/
theorem forall_weightRotation_two_pi_smul_eq_id_iff (h : Toric.IsIntegralLattice i)
    (α : ι → StrongDual ℝ 𝔱) :
    (∀ n, weightRotation (fun j ↦ α j ((2 * π) • i n)) = ContinuousLinearMap.id ℝ _) ↔
      ∀ j, ∃ m : N →+ ℤ, h.realCharacter m = (α j : 𝔱 →ₗ[ℝ] ℝ) := by
  simp only [h.exists_realCharacter_eq_iff, ContinuousLinearMap.coe_coe]
  constructor
  · intro hn j n
    refine (weightRotation_two_pi_smul_apply_eq_self_iff α (i n) (WithLp.toLp 2 fun _ ↦ 1, 0)).1
      ?_ j (Or.inl (by simp))
    rw [hn, ContinuousLinearMap.id_apply]
  · exact fun hα n ↦ ContinuousLinearMap.ext fun x ↦
      (weightRotation_two_pi_smul_apply_eq_self_iff α (i n) x).2 fun j _ ↦ hα j n

/-! ### Weights dual to a lattice basis -/

variable (h : Toric.IsIntegralLattice i) (b : Module.Basis ι ℤ N) {α : ι → StrongDual ℝ 𝔱}
  (hα : ∀ j n, α j (i n) = b.coord j n)
include hα

omit [Fintype ι] in
/-- The weight `α_j` dual to a lattice basis `b` pairs with `i(b_j)` to `1`. -/
private theorem apply_basis_self_of_basis (j : ι) : α j (i (b j)) = 1 := by
  rw [hα, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, Int.cast_one]

omit [Fintype ι] in
/-- The weight `α_j` dual to a lattice basis `b` vanishes on `i(b_k)` for `k ≠ j`. -/
private theorem apply_basis_of_basis_of_ne {j k : ι} (hjk : j ≠ k) : α j (i (b k)) = 0 := by
  rw [hα, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hjk,
    Int.cast_zero]

/-- For weights dual to a lattice basis `b`, the moment image of `z` pairs with `i(b_k)` to
`-½ |z_k|²`. -/
theorem weightMomentMap_apply_basis (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : ι) :
    weightMomentMap α x (i (b k)) = -(1 / 2) * (x.1 k ^ 2 + x.2 k ^ 2) := by
  rw [weightMomentMap_apply, Finset.sum_eq_single k
    (fun j _ hj ↦ by rw [apply_basis_of_basis_of_ne b hα hj, zero_mul]) (by simp),
    apply_basis_self_of_basis b hα, one_mul]

/-- For weights dual to a lattice basis `b`, the moment image of `z` lies on the facet
`ν(i(b_k)) = 0` of the moment cone exactly when the coordinate `z_k` vanishes. -/
theorem weightMomentMap_apply_basis_eq_zero_iff (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (k : ι) : weightMomentMap α x (i (b k)) = 0 ↔ x.1 k = 0 ∧ x.2 k = 0 := by
  rw [weightMomentMap_apply_basis b hα]
  constructor
  · intro hk
    constructor <;> nlinarith [sq_nonneg (x.1 k), sq_nonneg (x.2 k)]
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

include h in
/-- For weights dual to a lattice basis `b`, every `ξ ∈ 𝔱` expands in the real basis `i(b_k)`
with coefficients `α_k(ξ)`. -/
theorem sum_apply_smul_of_basis (ξ : 𝔱) : ∑ k, α k ξ • i (b k) = ξ := by
  let B := h.isBaseChange.basis b
  have hB (k : ι) : B k = i (b k) := by simpa using h.isBaseChange.basis_apply b k
  have hcoord (k : ι) : (α k : 𝔱 →ₗ[ℝ] ℝ) = B.coord k :=
    B.ext fun j ↦ by
      rw [ContinuousLinearMap.coe_coe, Module.Basis.coord_apply, Module.Basis.repr_self, hB]
      by_cases hkj : k = j
      · rw [hkj, apply_basis_self_of_basis b hα, Finsupp.single_eq_same]
      · rw [apply_basis_of_basis_of_ne b hα hkj, Finsupp.single_eq_of_ne hkj]
  conv_rhs => rw [← B.sum_repr ξ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hB, ← B.coord_apply, ← hcoord, ContinuousLinearMap.coe_coe]

omit [Fintype ι] in
/-- Weights dual to a lattice basis are linearly independent. -/
theorem linearIndependent_of_forall_apply_eq_coord : LinearIndependent ℝ α :=
  .of_pairwise_dual_eq_zero_one α (fun k ↦ (ContinuousLinearMap.apply ℝ ℝ (i (b k))).toLinearMap)
    (fun _ _ hkj ↦ apply_basis_of_basis_of_ne b hα hkj.symm) (apply_basis_self_of_basis b hα)

include h in
/-- **Stabilizers for weights dual to a lattice basis.** The element `ξ ∈ 𝔱` fixes `z` exactly
when, modulo the period lattice `2π i(N)`, it lies in the span of the vectors `i(b_k)` for which
the coordinate `z_k` vanishes. -/
theorem weightRotation_apply_eq_self_iff_of_basis (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (fun j ↦ α j ξ) x = x ↔ ∃ n : N, ξ - (2 * π) • i n ∈
      Submodule.span ℝ ((fun k ↦ i (b k)) '' {k | x.1 k = 0 ∧ x.2 k = 0}) := by
  rw [weightRotation_apply_eq_self_iff]
  constructor
  · intro hfix
    choose! c hc using hfix
    -- Subtract `2π` times the lattice vector with coordinates `c` in the basis `b`.
    have hn (j : ι) : α j (i (b.equivFun.symm c)) = c j := by
      rw [hα, Module.Basis.coord_apply, ← Module.Basis.equivFun_apply,
        LinearEquiv.apply_symm_apply]
    refine ⟨b.equivFun.symm c, ?_⟩
    rw [← sum_apply_smul_of_basis h b hα (ξ - _)]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : x.1 k = 0 ∧ x.2 k = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · rw [map_sub, map_smul, hn, smul_eq_mul, ← hc k (by tauto)]
      simp [mul_comm]
  · rintro ⟨n, hξ⟩ j hj
    -- `α_j` kills the span, since it kills every `i(b_k)` with `k ≠ j`.
    have hker : Submodule.span ℝ ((fun k ↦ i (b k)) '' {k | x.1 k = 0 ∧ x.2 k = 0}) ≤
        LinearMap.ker (α j : 𝔱 →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      have hjk : j ≠ k := by
        rintro rfl
        rcases hk with ⟨h1, h2⟩
        tauto
      simp [apply_basis_of_basis_of_ne b hα hjk]
    have h0 := hker hξ
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      map_smul, hα, smul_eq_mul] at h0
    exact ⟨b.coord j n, by linear_combination -h0⟩

include h in
/-- For weights dual to a lattice basis, the stabilizer of `z` in `𝔱` depends only on the face of
the moment cone containing `μ(z)`: it is the period lattice `2π i(N)` plus the span of the
`i(b_k)` for the facets `ν(i(b_k)) = 0` through `μ(z)`. -/
theorem weightRotation_apply_eq_self_iff_of_basis_weightMomentMap (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (fun j ↦ α j ξ) x = x ↔ ∃ n : N, ξ - (2 * π) • i n ∈
      Submodule.span ℝ ((fun k ↦ i (b k)) '' {k | weightMomentMap α x (i (b k)) = 0}) := by
  simp only [weightMomentMap_apply_basis_eq_zero_iff b hα]
  exact weightRotation_apply_eq_self_iff_of_basis h b hα ξ x

include h in
/-- **The torus acts freely on the open orthant.** For weights dual to a lattice basis, at a point
of `ℂ^ι` all of whose coordinates are nonzero, the stabilizer in `𝔱` is the period lattice
`2π i(N)`. -/
theorem weightRotation_apply_eq_self_iff_of_basis_of_forall_ne_zero
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : ∀ k, x.1 k ≠ 0 ∨ x.2 k ≠ 0) (ξ : 𝔱) :
    weightRotation (fun j ↦ α j ξ) x = x ↔ ∃ n : N, ξ = (2 * π) • i n := by
  have hempty : {k | x.1 k = 0 ∧ x.2 k = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k ⟨h1, h2⟩ ↦ (hx k).elim (· h1) (· h2)
  simp only [weightRotation_apply_eq_self_iff_of_basis h b hα, hempty, Set.image_empty,
    Submodule.span_empty, Submodule.mem_bot, sub_eq_zero]

include h in
/-- **The torus acts effectively.** For weights dual to a lattice basis, `ξ ∈ 𝔱` acts trivially on
`ℂ^ι` exactly when it lies in the period lattice `2π i(N)`. -/
theorem weightRotation_eq_id_iff_of_basis (ξ : 𝔱) :
    weightRotation (fun j ↦ α j ξ) = ContinuousLinearMap.id ℝ _ ↔ ∃ n : N, ξ = (2 * π) • i n := by
  refine ⟨fun hid ↦ ?_, fun ⟨n, hn⟩ ↦ ContinuousLinearMap.ext fun x ↦
    (weightRotation_apply_eq_self_iff_of_basis h b hα ξ x).2 ⟨n, by simp [hn]⟩⟩
  refine (weightRotation_apply_eq_self_iff_of_basis_of_forall_ne_zero h b hα
    (x := (WithLp.toLp 2 fun _ ↦ 1, 0)) (fun k ↦ Or.inl (by simp)) ξ).1 ?_
  rw [hid, ContinuousLinearMap.id_apply]

include h in
/-- **The torus acts freely exactly over the open cone.** For weights dual to a lattice basis, the
stabilizer of `z` in `𝔱` is the period lattice `2π i(N)` exactly when `μ(z)` lies in the open cone
`{ν | ν(i(b_k)) < 0 for all k}`, that is, when every coordinate `z_k` is nonzero. -/
theorem forall_weightRotation_apply_eq_self_imp_iff_of_basis
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (∀ ξ, weightRotation (fun j ↦ α j ξ) x = x → ∃ n : N, ξ = (2 * π) • i n) ↔
      ∀ k, weightMomentMap α x (i (b k)) < 0 := by
  have hlt (k : ι) : weightMomentMap α x (i (b k)) < 0 ↔ x.1 k ≠ 0 ∨ x.2 k ≠ 0 := by
    rw [← not_and_or, ← weightMomentMap_apply_basis_eq_zero_iff b hα,
      weightMomentMap_apply_basis b hα]
    constructor
    · intro hk; linarith
    · intro hk; exact lt_of_le_of_ne (by nlinarith [sq_nonneg (x.1 k), sq_nonneg (x.2 k)]) hk
  simp only [hlt]
  refine ⟨fun hfree k ↦ ?_, fun hx ξ ↦
    (weightRotation_apply_eq_self_iff_of_basis_of_forall_ne_zero h b hα hx ξ).1⟩
  by_contra! hk
  -- The element `π i(b_k)` fixes `z`, but is not in the period lattice.
  have hmem : i (b k) ∈ Submodule.span ℝ ((fun k ↦ i (b k)) '' {k | x.1 k = 0 ∧ x.2 k = 0}) :=
    Submodule.subset_span ⟨k, hk, rfl⟩
  obtain ⟨n, hn⟩ := hfree (π • i (b k)) <|
    (weightRotation_apply_eq_self_iff_of_basis h b hα _ x).2
      ⟨0, by simpa using Submodule.smul_mem _ π hmem⟩
  have hk' := congrArg (α k) hn
  simp only [map_smul, apply_basis_self_of_basis b hα, smul_eq_mul, mul_one, hα] at hk'
  have h2 : (((2 * b.coord k n : ℤ)) : ℝ) = (1 : ℤ) :=
    mul_right_cancel₀ pi_ne_zero (by push_cast; linear_combination -hk')
  have := Int.cast_injective h2
  omega

include h in
/-- **The moment image is a simplicial cone.** For weights dual to a lattice basis `b`, the image
of the moment map is the cone `{ν | ν(i(b_k)) ≤ 0 for all k}` cut out by the facets
`ν(i(b_k)) = 0`. -/
theorem range_weightMomentMap_of_basis :
    Set.range (weightMomentMap α) = {ν | ∀ k, ν (i (b k)) ≤ 0} := by
  have hb (k : ι) : h.isBaseChange.basis b k = i (b k) := by simp [IsBaseChange.basis_apply]
  have hcoord (k : ι) : (h.isBaseChange.basis b).coord k = (α k).toLinearMap :=
    (h.realCharacter_coord b k).symm.trans (h.eq_realCharacter (hα k)).symm
  simpa only [hb] using (h.isBaseChange.basis b).range_weightMomentMap_of_repr fun ξ k ↦
    LinearMap.congr_fun (hcoord k) ξ

include h in
/-- **The moment cone as a facet polyhedron.** For weights dual to a lattice basis `b`, the image
of the moment map is the facet polyhedron with inward normals `-b_k` and support constants `0`.
Its apex `0` is a smooth vertex of this presentation
(`TauCeti.isSmoothVertex_zero_of_basis`). -/
theorem range_weightMomentMap_eq_facetPolyhedron_of_basis :
    Set.range (weightMomentMap α) = Toric.facetPolyhedron i (fun k ↦ -b k) 0 := by
  rw [range_weightMomentMap_of_basis h b hα]
  ext ν
  simp

omit [Fintype ι] hα in
/-- **The apex is a smooth vertex.** The apex `0` is a smooth vertex of the facet presentation of
the moment cone in `TauCeti.range_weightMomentMap_eq_facetPolyhedron_of_basis`: every constraint
is active at `0`, and the normals `-b_k` form the lattice basis `b.map (LinearEquiv.neg ℤ)`. -/
theorem isSmoothVertex_zero_of_basis : Toric.IsSmoothVertex i (fun k ↦ -b k) 0 0 :=
  Toric.isSmoothVertex_of_forall_apply_eq (b.map (LinearEquiv.neg ℤ)) (fun _ ↦ by simp)
    fun _ ↦ by simp

end Integral

/-! ### Effective weight models of complexity zero -/

section Effective

variable {N : Type*} [AddCommGroup N] {i : N →+ 𝔱}

/-- **The weights of an effective action separate points.** If only the elements of the countable
set `2π i(N)` act trivially on `ℂ^ι`, then the only `ξ ∈ 𝔱` on which every weight vanishes is `0`:
the whole line through such a `ξ` acts trivially. -/
theorem eq_zero_of_forall_apply_eq_zero_of_weightRotation [Countable N] {α : ι → StrongDual ℝ 𝔱}
    (heff : ∀ ξ, weightRotation (fun j ↦ α j ξ) = ContinuousLinearMap.id ℝ _ →
      ∃ n : N, ξ = (2 * π) • i n)
    {ξ : 𝔱} (hξ : ∀ j, α j ξ = 0) : ξ = 0 := by
  by_contra hξ0
  have ht (t : ℝ) : ∃ n : N, t • ξ = (2 * π) • i n :=
    heff _ <| (weightRotation_eq_id_iff _).2 fun j ↦ ⟨0, by simp [hξ]⟩
  choose n hn using ht
  have hninj : Function.Injective n := fun s t hst ↦
    smul_left_injective ℝ hξ0 (by simp only [hn, hst])
  exact not_countable hninj.countable

/-- **Effective weight models of complexity zero.** Let `i : N →+ 𝔱` be an integral lattice and
let `α` be at most `dim 𝔱` weights. The action of `𝔱` on `ℂ^ι` descends to an effective action of
the torus `𝔱 / 2π i(N)`, that is, `ξ ∈ 𝔱` acts trivially exactly when `ξ ∈ 2π i(N)`, exactly when
the weights are dual to a `ℤ`-basis `b` of `N`: `α_j(i n)` is the `j`-th coordinate of `n` in `b`.
In particular there are then exactly `dim 𝔱` weights.

The bound on the number of weights is needed: the circle acting on `ℂ²` with weights `1` and `1`
acts effectively, but two weights are never dual to a basis of `ℤ`. The reverse implication is
`TauCeti.weightRotation_eq_id_iff_of_basis`, which needs no bound. -/
theorem exists_basis_iff_forall_weightRotation_eq_id_iff (h : Toric.IsIntegralLattice i)
    {α : ι → StrongDual ℝ 𝔱} (hcard : Fintype.card ι ≤ Module.finrank ℝ 𝔱) :
    (∃ b : Module.Basis ι ℤ N, ∀ j n, α j (i n) = b.coord j n) ↔
      ∀ ξ, weightRotation (fun j ↦ α j ξ) = ContinuousLinearMap.id ℝ _ ↔
        ∃ n : N, ξ = (2 * π) • i n := by
  refine ⟨fun ⟨b, hα⟩ ↦ weightRotation_eq_id_iff_of_basis h b hα, fun heff ↦ ?_⟩
  have := h.finiteDimensional
  have := h.finite
  have : Countable N := Countable.of_moduleFinite (R := ℤ)
  -- Read the weights as one linear map `A : 𝔱 → ℝ^ι`, injective since the action is effective.
  let A : 𝔱 →ₗ[ℝ] ι → ℝ := LinearMap.pi fun j ↦ (α j : 𝔱 →ₗ[ℝ] ℝ)
  have hA (ξ : 𝔱) (j : ι) : A ξ j = α j ξ := by simp [A]
  have hAinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun ξ hξ ↦
    eq_zero_of_forall_apply_eq_zero_of_weightRotation (fun ξ ↦ (heff ξ).1) fun j ↦ congrFun hξ j
  -- The weights are real extensions of integral characters `m j`, since `2π i(N)` acts trivially.
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice <|
    (forall_weightRotation_two_pi_smul_eq_id_iff h α).1 fun n ↦ (heff _).2 ⟨n, rfl⟩
  simp only [weightRotation_eq_id_iff] at heff
  have hAsurj : Function.Surjective A := by
    have hle := LinearMap.finrank_le_finrank_of_injective hAinj
    rw [Module.finrank_fintype_fun_eq_card] at hle
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card]; omega)).1 hAinj
  -- These characters form a `ℤ`-linear map `N → ℤ^ι`.
  let e : N →ₗ[ℤ] ι → ℤ := (AddMonoidHom.pi m).toIntLinearMap
  have he (n : N) (j : ι) : α j (i n) = e n j := by
    rw [← ContinuousLinearMap.coe_coe, ← hm, h.realCharacter_apply]
    simp [e]
  -- It is injective because `A` and `i` are, and surjective because `A` is.
  have heinj : Function.Injective e := fun n m hnm ↦ h.injective <| hAinj <| funext fun j ↦ by
    rw [hA, hA, he, he, hnm]
  have hesurj : Function.Surjective e := fun c ↦ by
    obtain ⟨ξ, hξ⟩ := hAsurj fun j ↦ 2 * π * c j
    obtain ⟨n, rfl⟩ := (heff ξ).1 fun j ↦ ⟨c j, by rw [← hA, hξ]; ring⟩
    refine ⟨n, funext fun j ↦ Int.cast_injective (α := ℝ) ?_⟩
    have hj := congrFun hξ j
    rw [hA, map_smul, smul_eq_mul, he] at hj
    exact mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) hj
  refine ⟨.ofEquivFun (.ofBijective e ⟨heinj, hesurj⟩), fun j n ↦ ?_⟩
  rw [Module.Basis.coord_apply, Module.Basis.ofEquivFun_repr_apply, he]
  exact congrArg _ (congrFun (LinearEquiv.ofBijective_apply e n).symm j)

/-- **Weight models with the same kernel and the same moment image.** Let `α` be weights forming
a basis of `𝔱*`, and let `α'` be at most `dim 𝔱` weights. Suppose that the same elements of `𝔱`
act trivially on `ℂ^ι` through `α` and on `ℂ^ι'` through `α'`, and that the two moment maps have
the same image. Then `α'` is `α` up to relabelling: `α' (e k) = α k` for an equivalence `e`.

Through `α`, the elements acting trivially are `2π` times a lattice, of which `α` is the dual
basis; so `α'` is dual to another basis of the same lattice, and the moment images are the
simplicial cones cut out by the two bases. A simplicial cone determines the lattice basis
cutting it out. Neither the kernel nor the moment image alone determines the weights: `α` and
`2 α` have the same moment image, and `α` and `-α` the same kernel. -/
theorem exists_equiv_apply_eq_of_range_weightMomentMap_eq {ι' : Type*} [Fintype ι']
    {α : ι → StrongDual ℝ 𝔱} {α' : ι' → StrongDual ℝ 𝔱}
    (hα : Function.Bijective (LinearMap.pi fun k ↦ (α k : 𝔱 →ₗ[ℝ] ℝ)))
    (hcard : Fintype.card ι' ≤ Module.finrank ℝ 𝔱)
    (hker : ∀ ξ, weightRotation (fun k ↦ α k ξ) = ContinuousLinearMap.id ℝ _ ↔
      weightRotation (fun k ↦ α' k ξ) = ContinuousLinearMap.id ℝ _)
    (hrange : Set.range (weightMomentMap α) = Set.range (weightMomentMap α')) :
    ∃ e : ι ≃ ι', ∀ k, α' (e k) = α k := by
  classical
  -- The weights `α` identify `𝔱` with `ℝ^ι`; the preimage of `ℤ^ι` is a lattice `i`, with `α`
  -- dual to its standard basis `b`.
  set A := LinearEquiv.ofBijective _ hα
  let i : (ι → ℤ) →+ 𝔱 :=
    (A.symm.toLinearMap.toAddMonoidHom).comp ((Int.castAddHom ℝ).compLeft ι)
  have hiA (n : ι → ℤ) (k : ι) : α k (i n) = n k := by
    have h1 : A (i n) = fun k ↦ (n k : ℝ) := A.apply_symm_apply _
    have := congrFun h1 k
    rwa [LinearEquiv.ofBijective_apply, LinearMap.pi_apply, ContinuousLinearMap.coe_coe] at this
  set b := Pi.basisFun ℤ ι
  have hα' (k : ι) (n : ι → ℤ) : α k (i n) = b.coord k n := by simp [b, hiA]
  have hij (j : ι) : i (b j) = ((Pi.basisFun ℝ ι).map A.symm) j := by
    refine A.injective (funext fun l ↦ ?_)
    simp [A, LinearEquiv.ofBijective_apply, hiA, b, Pi.single_apply]
  have h : Toric.IsIntegralLattice i :=
    Toric.isIntegralLattice_of_basis b ((Pi.basisFun ℝ ι).map A.symm) hij
  -- The weights `α'` have the same kernel, so they are dual to a basis `b'` of the same lattice.
  obtain ⟨b', hb'⟩ := (exists_basis_iff_forall_weightRotation_eq_id_iff h hcard).2 fun ξ ↦
    (hker ξ).symm.trans (weightRotation_eq_id_iff_of_basis h b hα' ξ)
  -- The moment images are the simplicial cones of `b` and `b'`, so `b` and `b'` agree.
  obtain ⟨e, he⟩ := h.exists_equiv_apply_eq_of_eventually_forall_le_iff b b' (v := 0)
    (Filter.Eventually.of_forall fun y ↦ by
      have hy := Set.ext_iff.1 ((range_weightMomentMap_of_basis h b hα').symm.trans
        (hrange.trans (range_weightMomentMap_of_basis h b' hb'))) y
      simpa using hy)
  refine ⟨e, fun k ↦ ContinuousLinearMap.coe_injective ?_⟩
  -- Both weights take the same values on the real basis `i (b j)` of `𝔱`.
  refine ((Pi.basisFun ℝ ι).map A.symm).ext fun j ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ← hij, hα', hb']
  conv_lhs => rw [← he j]
  simp [Finsupp.single_apply, e.injective.eq_iff]

/-- **Faithful characters are determined by the cone of their weights.** Let two families of
characters `χ` and `χ'` of a group `S` separate its elements, and let them be read on `𝔱` through
the same surjective map `exp : 𝔱 → S` with weights `α` and `α'`: `χₖ (exp ξ) = e^{i αₖ(ξ)}`. If the
weights `α` are a basis of `𝔱*`, there are at most `dim 𝔱` weights `α'`, and the two moment images
agree, then the characters agree up to relabelling. For a torus `S`, `exp` is its exponential. -/
theorem exists_equiv_apply_eq_of_faithful_of_range_weightMomentMap_eq {ι' S : Type*}
    [Fintype ι'] [Group S] {χ : ι → S →* Circle} {χ' : ι' → S →* Circle}
    {α : ι → StrongDual ℝ 𝔱} {α' : ι' → StrongDual ℝ 𝔱} {exp : 𝔱 → S}
    (hexp : Function.Surjective exp) (hχ : ∀ k ξ, χ k (exp ξ) = Circle.exp (α k ξ))
    (hχ' : ∀ k ξ, χ' k (exp ξ) = Circle.exp (α' k ξ))
    (hfaith : ∀ g, (∀ k, χ k g = 1) → g = 1) (hfaith' : ∀ g, (∀ k, χ' k g = 1) → g = 1)
    (hα : Function.Bijective (LinearMap.pi fun k ↦ (α k : 𝔱 →ₗ[ℝ] ℝ)))
    (hcard : Fintype.card ι' ≤ Module.finrank ℝ 𝔱)
    (hrange : Set.range (weightMomentMap α) = Set.range (weightMomentMap α')) :
    ∃ e : ι ≃ ι', ∀ k g, χ' (e k) g = χ k g := by
  obtain ⟨e, he⟩ := exists_equiv_apply_eq_of_range_weightMomentMap_eq hα hcard
    (fun ξ ↦ (weightRotation_eq_id_iff_of_faithful hχ hfaith ξ).trans
      (weightRotation_eq_id_iff_of_faithful hχ' hfaith' ξ).symm) hrange
  refine ⟨e, fun k g ↦ ?_⟩
  obtain ⟨ξ, rfl⟩ := hexp g
  rw [hχ, hχ', he]

end Effective

end TauCeti
