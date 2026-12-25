/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.AlgebraicTopology.FermatFiber.PhamSkeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Complex.Order
import TauCeti.Data.Finsupp.Sigma
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Complex.Polar
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# The Pham skeleton of a Fermat fibre is a finite join

For a family of positive exponents `k : Fin n → ℕ`, the Pham skeleton `S` of the Fermat fibre
`{z ∈ ℂⁿ | ∑ᵢ zᵢ ^ kᵢ = 1}` consists of the points all of whose powers `zᵢ ^ kᵢ` are real and
nonnegative. Pham observed that `S` is the join of the finite groups `μ_{kᵢ}` of roots of unity.
We realize this join as the geometric realization of the indexed simplicial join
`TauCeti.indexedJoin fun i => rootsOfUnity (k i) ℂ`, whose vertices are pairs `⟨i, ζ⟩` of an index
and a `kᵢ`-th root of unity and whose faces carry at most one vertex over each index. For finite
discrete sets this simplicial complex is the usual model of their topological join.

The identification is explicit. A point of `S` has powers `wᵢ = zᵢ ^ kᵢ ≥ 0` summing to `1`, and
each nonzero coordinate is `zᵢ = wᵢ ^ (1 / kᵢ) ζᵢ` for a unique `kᵢ`-th root of unity `ζᵢ`. The
point of the join with barycentric weight `wᵢ` at the vertex `⟨i, ζᵢ⟩` corresponds to it; at a zero
coordinate the weight is zero, so the phase is forgotten, which is exactly how the join identifies
points. Multiplying coordinates by roots of unity corresponds to relabelling the vertices.

The statement holds for every `n`: for `n = 0` both spaces are empty, and for `n = 1` both are the
discrete set `μ_{k₀}`. Combined with the equivariant strong deformation retraction
`TauCeti.phamStrongRetraction` of the Fermat fibre onto its skeleton, it gives a homotopy
equivalence of the Fermat fibre itself with the join of the `μ_{kᵢ}`, again compatible with the
root-of-unity actions. Through it, homotopy groups and connectivity of the join transfer to the
Fermat fibre (`HomotopyGroup.mulEquivOfHomotopyEquiv`). For `n ≥ 2` the join is a bouquet of
`∏ᵢ (kᵢ - 1)` spheres of dimension `n - 1`; that bouquet theorem is not part of this file.

## Main definitions

* `TauCeti.fermatFiberHomotopyEquivPhamSkeleton k hk`: the homotopy equivalence of the Fermat fibre
  with its Pham skeleton given by Pham's retraction, with the inclusion as homotopy inverse.
* `TauCeti.phamSkeletonHomeomorphJoin k hk`: the homeomorphism of the Pham skeleton with the
  realization of the join of the groups `μ_{kᵢ}`.
* `TauCeti.fermatFiberHomotopyEquivJoin k hk`: the homotopy equivalence of the Fermat fibre with
  the realization of the same join, restricting to `TauCeti.phamSkeletonHomeomorphJoin` on the
  skeleton.

## Main results

* `TauCeti.phamSkeletonHomeomorphJoin_apply_val`: the barycentric coordinate of a skeleton point
  at the vertex `⟨i, ζ⟩` is `‖zᵢ‖ ^ kᵢ` when `zᵢ = ‖zᵢ‖ ζ`, and `0` otherwise.
* `TauCeti.phamSkeletonHomeomorphJoin_symm_apply_pow`: the `kᵢ`-th power of a coordinate of the
  skeleton point of a join point is its total barycentric weight over the index `i`.
* `TauCeti.phamSkeletonHomeomorphJoin_symm_apply_of_forall_ne`: the coordinates of the skeleton
  point of a join point are `wᵢ ^ (1 / kᵢ) ζᵢ`.
* `TauCeti.phamSkeletonHomeomorphJoin_symm_vertex`: the vertex `⟨i, ζ⟩` of the join is the point
  of the skeleton with coordinate `ζ` at `i` and `0` elsewhere.
* `TauCeti.phamSkeletonHomeomorphJoin_mulRoots_apply_val`: the homeomorphism intertwines
  multiplication of the coordinates by roots of unity with the corresponding relabelling of the
  join.
* `TauCeti.fermatFiberHomotopyEquivJoin_apply`, `TauCeti.fermatFiberHomotopyEquivJoin_symm_apply`:
  the homotopy equivalence is Pham's retraction followed by the homeomorphism, and its homotopy
  inverse is the inverse homeomorphism followed by the inclusion of the skeleton.
* `TauCeti.fermatFiberHomotopyEquivJoin_mulRoots_apply_val`: the homotopy equivalence intertwines
  multiplication of the coordinates by roots of unity with the relabelling of the join.

## References

* F. Pham, *Formules de Picard–Lefschetz généralisées et ramification des intégrales*,
  Bull. Soc. Math. France **93** (1965), 333–367, Part I, §2.
-/

public section

noncomputable section

open Complex AbstractSimplicialComplex ContinuousMap
open scoped ComplexOrder

namespace TauCeti

variable {n : ℕ} {k : Fin n → ℕ}

/-- The exponents are nonzero, in the form of the instances that make the groups `μ_{kᵢ}` finite
and the realization of their join compact. -/
private theorem neZero_of_ne_zero (hk : ∀ i, k i ≠ 0) (i : Fin n) : NeZero (k i) :=
  ⟨hk i⟩

/-! ### Phases of skeleton coordinates -/

/-- The skeleton condition on a power, stated with the order of `ℂ`. -/
private theorem zero_le_pow_of_phamSkeleton (s : phamSkeleton k) (i : Fin n) :
    0 ≤ s.val.val i ^ k i :=
  nonneg_iff.2 ⟨(s.property i).2, (s.property i).1.symm⟩

/-- Each coordinate of a point of the Pham skeleton is its norm times a `kᵢ`-th root of unity,
since its `kᵢ`-th power is real and nonnegative. -/
private theorem exists_eq_norm_mul_of_phamSkeleton (s : phamSkeleton k) (i : Fin n) :
    ∃ ζ : rootsOfUnity (k i) ℂ, s.val.val i = ‖s.val.val i‖ * ((ζ : ℂˣ) : ℂ) :=
  exists_rootsOfUnity_eq_norm_mul_of_pow_nonneg (zero_le_pow_of_phamSkeleton s i)

/-! ### From the join to the skeleton -/

/-- A zero barycentric weight contributes nothing to a coordinate of the skeleton point. -/
private theorem zero_rpow_inv_mul {m : ℕ} (hm : m ≠ 0) (ζ : ℂ) :
    (((0 : ℝ) ^ (m : ℝ)⁻¹ : ℝ) : ℂ) * ζ = 0 := by
  rw [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hm)), ofReal_zero, zero_mul]

/-- The `i`-th coordinate of the skeleton point of a join point: the sum of `w ^ (1 / kᵢ) ζ` over
the barycentric weights `w` at the vertices `⟨i, ζ⟩`, of which at most one is nonzero. -/
private def joinCoord (x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization)
    (i : Fin n) : ℂ :=
  (x.val.split i).sum fun ζ r => ((r ^ (k i : ℝ)⁻¹ : ℝ) : ℂ) * ((ζ : ℂˣ) : ℂ)

private theorem joinCoord_eq (hk : ∀ i, k i ≠ 0)
    {x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization} {i : Fin n}
    {ζ₀ : rootsOfUnity (k i) ℂ} (h : ∀ ζ, ζ ≠ ζ₀ → x.val ⟨i, ζ⟩ = 0) :
    joinCoord x i = ((x.val ⟨i, ζ₀⟩ ^ (k i : ℝ)⁻¹ : ℝ) : ℂ) * ((ζ₀ : ℂˣ) : ℂ) := by
  rw [joinCoord, Finsupp.split_eq_single h, Finsupp.sum_single_index
    (by exact zero_rpow_inv_mul (hk i) _)]

private theorem joinCoord_pow (hk : ∀ i, k i ≠ 0)
    (x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization) (i : Fin n) :
    joinCoord x i ^ k i = (((x.val.split i).sum fun _ r => r : ℝ) : ℂ) := by
  obtain ⟨ζ₀, h⟩ := realization_exists_forall_ne_apply_eq_zero x i
  rw [joinCoord_eq hk h, Finsupp.split_eq_single h, Finsupp.sum_single_index rfl, mul_pow,
    ← ofReal_pow, Real.rpow_inv_natCast_pow (Realization.nonneg _ x _) (hk i),
    (mem_rootsOfUnity' _ _).1 ζ₀.property, mul_one]

/-- The point of the Pham skeleton corresponding to a point of the join. -/
private def joinToSkeleton (hk : ∀ i, k i ≠ 0)
    (x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization) : phamSkeleton k :=
  ⟨⟨joinCoord x, by
      simp_rw [joinCoord_pow hk x]
      rw [← ofReal_sum, ← ofReal_one, ← Realization.sum_eq_one _ x, Finsupp.sigma_sum_univ]⟩,
    fun i => by
      rw [joinCoord_pow hk x i, ofReal_im, ofReal_re]
      exact ⟨rfl, Finsupp.sum_nonneg fun _ _ => Realization.nonneg _ x _⟩⟩

private theorem joinToSkeleton_val_val (hk : ∀ i, k i ≠ 0)
    (x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization) :
    (joinToSkeleton hk x).val.val = joinCoord x :=
  (rfl)

private theorem continuous_joinToSkeleton (hk : ∀ i, k i ≠ 0) :
    Continuous (joinToSkeleton (k := k) hk) := by
  have := neZero_of_ne_zero hk
  let : ∀ i, Fintype (rootsOfUnity (k i) ℂ) := fun _ => Fintype.ofFinite _
  refine ((continuous_pi fun i => ?_).subtype_mk _).subtype_mk _
  have hsum : (fun x => joinCoord x i) = fun x => ∑ ζ : rootsOfUnity (k i) ℂ,
      ((x.val ⟨i, ζ⟩ ^ (k i : ℝ)⁻¹ : ℝ) : ℂ) * ((ζ : ℂˣ) : ℂ) := by
    funext x
    rw [joinCoord, Finsupp.sum_fintype _ _ fun _ => by exact zero_rpow_inv_mul (hk i) _]
    simp only [Finsupp.split_apply]
  rw [hsum]
  refine continuous_finsetSum _ fun ζ _ => Continuous.mul ?_ continuous_const
  exact continuous_ofReal.comp <|
    ((continuous_apply _).comp (continuous_realization_coe _)).rpow_const
      fun _ => Or.inr (inv_nonneg.2 (Nat.cast_nonneg _))

/-! ### From the skeleton to the join -/

/-- The barycentric weight of a skeleton point at the vertex `⟨i, ζ⟩`: `‖zᵢ‖ ^ kᵢ` when
`zᵢ = ‖zᵢ‖ ζ`, and `0` otherwise. -/
private def skeletonWeight (s : phamSkeleton k) (v : Σ i : Fin n, rootsOfUnity (k i) ℂ) : ℝ :=
  if s.val.val v.1 = ‖s.val.val v.1‖ * ((v.2 : ℂˣ) : ℂ) then ‖s.val.val v.1‖ ^ k v.1 else 0

/-- The weight of a skeleton point at the phase of its `i`-th coordinate is `‖zᵢ‖ ^ kᵢ`. -/
private theorem skeletonWeight_of_eq {s : phamSkeleton k} {i : Fin n}
    {ζ : rootsOfUnity (k i) ℂ} (h : s.val.val i = ‖s.val.val i‖ * ((ζ : ℂˣ) : ℂ)) :
    skeletonWeight s ⟨i, ζ⟩ = ‖s.val.val i‖ ^ k i := by
  rw [skeletonWeight, ite_eq_left h]

/-- The norm of a skeleton coordinate, raised to its exponent, is the real power. -/
private theorem norm_pow_eq_re_pow (s : phamSkeleton k) (i : Fin n) :
    ‖s.val.val i‖ ^ k i = (s.val.val i ^ k i).re := by
  rw [← norm_pow]
  exact (re_eq_norm.2 (zero_le_pow_of_phamSkeleton s i)).symm

/-- Over each index, the weights of a skeleton point vanish away from the phase of its
coordinate. -/
private theorem skeletonWeight_eq_zero_of_ne (hk : ∀ i, k i ≠ 0) (s : phamSkeleton k)
    {i : Fin n} {ζ₀ ζ : rootsOfUnity (k i) ℂ} (h₀ : s.val.val i = ‖s.val.val i‖ * ((ζ₀ : ℂˣ) : ℂ))
    (hζ : ζ ≠ ζ₀) : skeletonWeight s ⟨i, ζ⟩ = 0 := by
  unfold skeletonWeight
  split_ifs with h
  · rcases eq_or_ne (s.val.val i) 0 with hz | hz
    · rw [hz, norm_zero, zero_pow (hk i)]
    · exact absurd (rootsOfUnity.eq_of_mul_eq_mul_left (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))
        (h.symm.trans h₀)) hζ
  · rfl

/-- The weights of a skeleton point are the barycentric coordinates of a point of the join: they
are nonnegative, sum to `1`, and over each index vanish away from the phase of the coordinate. -/
private theorem skeletonWeight_mem_realization (hk : ∀ i, k i ≠ 0) (s : phamSkeleton k)
    (hfin : (Function.support (skeletonWeight s)).Finite) :
    Finsupp.ofSupportFinite (skeletonWeight s) hfin ∈
      (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).standardGeometricComplex.space := by
  choose ζ₀ h₀ using exists_eq_norm_mul_of_phamSkeleton s
  have hzero (i : Fin n) (ζ : rootsOfUnity (k i) ℂ) (hζ : ζ ≠ ζ₀ i) :
      Finsupp.ofSupportFinite (skeletonWeight s) hfin ⟨i, ζ⟩ = 0 :=
    skeletonWeight_eq_zero_of_ne hk s (h₀ i) hζ
  rw [mem_indexedJoin_realization_iff]
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [Finsupp.ofSupportFinite_coe, skeletonWeight]
    split_ifs <;> positivity
  · rw [Finsupp.sigma_sum_univ, Finset.sum_congr rfl fun i _ => by
      rw [Finsupp.split_eq_single (hzero i), Finsupp.sum_single_index rfl]]
    simp only [Finsupp.ofSupportFinite_coe, skeletonWeight_of_eq (h₀ _), norm_pow_eq_re_pow]
    rw [← re_sum, s.val.property, one_re]
  · rintro ⟨i, ζ⟩ ⟨j, ζ'⟩ hv hw (rfl : i = j)
    by_cases hζ : ζ = ζ₀ i
    · by_cases hζ' : ζ' = ζ₀ i
      · rw [hζ, hζ']
      · exact absurd (hzero i ζ' hζ') hw
    · exact absurd (hzero i ζ hζ) hv

/-- The point of the join corresponding to a point of the Pham skeleton. -/
private def skeletonToJoin (hk : ∀ i, k i ≠ 0) (s : phamSkeleton k) :
    (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization :=
  haveI := neZero_of_ne_zero hk
  ⟨Finsupp.ofSupportFinite (skeletonWeight s) (Set.toFinite _),
    skeletonWeight_mem_realization hk s _⟩

private theorem skeletonToJoin_val_apply (hk : ∀ i, k i ≠ 0) (s : phamSkeleton k)
    (v : Σ i : Fin n, rootsOfUnity (k i) ℂ) :
    (skeletonToJoin hk s).val v = skeletonWeight s v := by
  simp only [skeletonToJoin, Finsupp.ofSupportFinite_coe]

private theorem joinToSkeleton_skeletonToJoin (hk : ∀ i, k i ≠ 0) (s : phamSkeleton k) :
    joinToSkeleton hk (skeletonToJoin hk s) = s := by
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  obtain ⟨ζ₀, h₀⟩ := exists_eq_norm_mul_of_phamSkeleton s i
  rw [joinToSkeleton_val_val, joinCoord_eq hk (ζ₀ := ζ₀) fun ζ hζ => by
    rw [skeletonToJoin_val_apply, skeletonWeight_eq_zero_of_ne hk s h₀ hζ],
    skeletonToJoin_val_apply, skeletonWeight_of_eq h₀,
    Real.pow_rpow_inv_natCast (norm_nonneg _) (hk i), ← h₀]

private theorem skeletonToJoin_joinToSkeleton (hk : ∀ i, k i ≠ 0)
    (x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization) :
    skeletonToJoin hk (joinToSkeleton hk x) = x := by
  have := neZero_of_ne_zero hk
  refine Subtype.ext (Finsupp.ext fun ⟨i, ζ⟩ => ?_)
  obtain ⟨ζ₀, h⟩ := realization_exists_forall_ne_apply_eq_zero x i
  have hw : 0 ≤ x.val ⟨i, ζ₀⟩ ^ (k i : ℝ)⁻¹ := Real.rpow_nonneg (Realization.nonneg _ x _) _
  have hz := joinCoord_eq hk h
  rw [← joinToSkeleton_val_val hk] at hz
  have hnorm : ‖(joinToSkeleton hk x).val.val i‖ = x.val ⟨i, ζ₀⟩ ^ (k i : ℝ)⁻¹ := by
    rw [hz, norm_mul, Complex.norm_of_nonneg hw,
      Complex.norm_eq_one_of_mem_rootsOfUnity ζ₀.property, mul_one]
  have h₀ : (joinToSkeleton hk x).val.val i =
      ‖(joinToSkeleton hk x).val.val i‖ * ((ζ₀ : ℂˣ) : ℂ) := by
    rw [hnorm, ← hz]
  rw [skeletonToJoin_val_apply]
  rcases eq_or_ne ζ ζ₀ with rfl | hζ
  · rw [skeletonWeight_of_eq h₀, hnorm, Real.rpow_inv_natCast_pow (Realization.nonneg _ x _) (hk i)]
  · rw [skeletonWeight_eq_zero_of_ne hk _ h₀ hζ, h ζ hζ]

/-! ### The homeomorphism -/

/-- The bijection between the join and the Pham skeleton. -/
private def joinEquivSkeleton (hk : ∀ i, k i ≠ 0) :
    (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization ≃ phamSkeleton k where
  toFun := joinToSkeleton hk
  invFun := skeletonToJoin hk
  left_inv := skeletonToJoin_joinToSkeleton hk
  right_inv := joinToSkeleton_skeletonToJoin hk

/-- The bijection is continuous. Stating this for the bijection itself, rather than for
`joinToSkeleton`, lets `Continuous.toEquiv_homeoOfEquivCompactToT2` rewrite the homeomorphism. -/
private theorem continuous_joinEquivSkeleton (hk : ∀ i, k i ≠ 0) :
    Continuous (joinEquivSkeleton (k := k) hk) :=
  continuous_joinToSkeleton hk

variable (k)

/-- **Pham's skeleton is a finite join.** For positive exponents `kᵢ`, the Pham skeleton of the
Fermat fibre `∑ᵢ zᵢ ^ kᵢ = 1` is homeomorphic to the join of the groups `μ_{kᵢ}` of roots of
unity, realized as the indexed simplicial join with vertices `⟨i, ζ⟩`, `ζ ^ kᵢ = 1`. A skeleton
point `z` has barycentric weight `zᵢ ^ kᵢ = ‖zᵢ‖ ^ kᵢ` at the vertex `⟨i, ζ⟩` with
`zᵢ = ‖zᵢ‖ ζ`. -/
def phamSkeletonHomeomorphJoin (hk : ∀ i, k i ≠ 0) :
    phamSkeleton k ≃ₜ (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization :=
  haveI := neZero_of_ne_zero hk
  (Continuous.homeoOfEquivCompactToT2 (f := joinEquivSkeleton hk)
    (continuous_joinEquivSkeleton hk)).symm

/-- The homeomorphism sends a skeleton point to `skeletonToJoin`: the underlying equivalence of
`Continuous.homeoOfEquivCompactToT2` is `joinEquivSkeleton`, whose inverse is `skeletonToJoin`. -/
private theorem phamSkeletonHomeomorphJoin_apply_eq (hk : ∀ i, k i ≠ 0) (s : phamSkeleton k) :
    phamSkeletonHomeomorphJoin k hk s = skeletonToJoin hk s := by
  have := neZero_of_ne_zero hk
  rw [phamSkeletonHomeomorphJoin, ← Homeomorph.coe_symm_toEquiv,
    Continuous.toEquiv_homeoOfEquivCompactToT2, joinEquivSkeleton, Equiv.coe_fn_symm_mk]

/-- The inverse of the homeomorphism sends a join point to `joinToSkeleton`: the underlying
equivalence of `Continuous.homeoOfEquivCompactToT2` is `joinEquivSkeleton`, whose function is
`joinToSkeleton`. -/
private theorem phamSkeletonHomeomorphJoin_symm_apply_eq (hk : ∀ i, k i ≠ 0)
    (x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization) :
    (phamSkeletonHomeomorphJoin k hk).symm x = joinToSkeleton hk x := by
  have := neZero_of_ne_zero hk
  rw [phamSkeletonHomeomorphJoin, Homeomorph.symm_symm, ← Homeomorph.coe_toEquiv,
    Continuous.toEquiv_homeoOfEquivCompactToT2, joinEquivSkeleton, Equiv.coe_fn_mk]

/-- The barycentric coordinate of a point `z` of the Pham skeleton at the vertex `⟨i, ζ⟩` of the
join is `‖zᵢ‖ ^ kᵢ` when `zᵢ = ‖zᵢ‖ ζ`, and `0` otherwise. -/
@[simp]
theorem phamSkeletonHomeomorphJoin_apply_val (hk : ∀ i, k i ≠ 0) (s : phamSkeleton k)
    (v : Σ i : Fin n, rootsOfUnity (k i) ℂ) :
    (phamSkeletonHomeomorphJoin k hk s).val v =
      if s.val.val v.1 = ‖s.val.val v.1‖ * ((v.2 : ℂˣ) : ℂ) then ‖s.val.val v.1‖ ^ k v.1
      else 0 := by
  rw [phamSkeletonHomeomorphJoin_apply_eq, skeletonToJoin_val_apply, skeletonWeight]

/-- The `kᵢ`-th power of the `i`-th coordinate of the skeleton point of a join point is the total
barycentric weight of the join point over the index `i`. -/
theorem phamSkeletonHomeomorphJoin_symm_apply_pow (hk : ∀ i, k i ≠ 0)
    (x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization) (i : Fin n) :
    ((phamSkeletonHomeomorphJoin k hk).symm x).val.val i ^ k i =
      (((x.val.split i).sum fun _ r => r : ℝ) : ℂ) := by
  rw [phamSkeletonHomeomorphJoin_symm_apply_eq, joinToSkeleton_val_val, joinCoord_pow hk x i]

/-- If the barycentric coordinates of a join point over the index `i` vanish away from the vertex
`⟨i, ζ⟩`, the `i`-th coordinate of its skeleton point is `w ^ (1 / kᵢ) ζ`, where `w` is the
coordinate at `⟨i, ζ⟩`. -/
theorem phamSkeletonHomeomorphJoin_symm_apply_of_forall_ne (hk : ∀ i, k i ≠ 0)
    (x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization) {i : Fin n}
    {ζ : rootsOfUnity (k i) ℂ} (h : ∀ ζ', ζ' ≠ ζ → x.val ⟨i, ζ'⟩ = 0) :
    ((phamSkeletonHomeomorphJoin k hk).symm x).val.val i =
      ((x.val ⟨i, ζ⟩ ^ (k i : ℝ)⁻¹ : ℝ) : ℂ) * ((ζ : ℂˣ) : ℂ) := by
  rw [phamSkeletonHomeomorphJoin_symm_apply_eq, joinToSkeleton_val_val, joinCoord_eq hk h]

/-- The vertex `⟨i, ζ⟩` of the join is the point of the Pham skeleton with `i`-th coordinate `ζ`
and all other coordinates `0`. -/
@[simp]
theorem phamSkeletonHomeomorphJoin_symm_vertex (hk : ∀ i, k i ≠ 0)
    (v : Σ i : Fin n, rootsOfUnity (k i) ℂ) :
    ((phamSkeletonHomeomorphJoin k hk).symm (vertex _ v)).val.val =
      Pi.single v.1 ((v.2 : ℂˣ) : ℂ) := by
  obtain ⟨i, ζ⟩ := v
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [phamSkeletonHomeomorphJoin_symm_apply_of_forall_ne k hk _ (ζ := ζ) fun ζ' hζ' => by
      simp [vertex_val, hζ']]
    simp [vertex_val]
  · rw [phamSkeletonHomeomorphJoin_symm_apply_of_forall_ne k hk _ (ζ := 1) fun ζ' _ => by
      simp [vertex_val, hj]]
    rw [show (vertex (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ) ⟨i, ζ⟩).val ⟨j, 1⟩ = 0 by
      simp [vertex_val, hj], zero_rpow_inv_mul (hk j)]
    simp [hj]

/-- The homeomorphism of the Pham skeleton with the join is equivariant: multiplying the
coordinates by roots of unity `uᵢ` corresponds to the relabelling `⟨i, ζ⟩ ↦ ⟨i, uᵢ ζ⟩` of the
vertices of the join. -/
theorem phamSkeletonHomeomorphJoin_mulRoots_apply_val (hk : ∀ i, k i ≠ 0)
    (u : ∀ i, rootsOfUnity (k i) ℂ) (s : phamSkeleton k) (v : Σ i : Fin n, rootsOfUnity (k i) ℂ) :
    (phamSkeletonHomeomorphJoin k hk
        (s.mulRoots (fun i => ((u i : ℂˣ) : ℂ)) fun i =>
          (mem_rootsOfUnity' _ _).1 (u i).property)).val v =
      (phamSkeletonHomeomorphJoin k hk s).val ⟨v.1, (u v.1)⁻¹ * v.2⟩ := by
  have := neZero_of_ne_zero hk
  obtain ⟨i, ζ⟩ := v
  have hu : ((u i : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hnorm : ‖((u i : ℂˣ) : ℂ) * s.val.val i‖ = ‖s.val.val i‖ := by
    rw [norm_mul, Complex.norm_eq_one_of_mem_rootsOfUnity (u i).property, one_mul]
  simp only [phamSkeletonHomeomorphJoin_apply_val, phamSkeleton.mulRoots_val,
    fermatFiber.mulRoots_val, hnorm, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
    Units.val_inv_eq_inv_val]
  have hcond : ((u i : ℂˣ) : ℂ) * s.val.val i = ‖s.val.val i‖ * ((ζ : ℂˣ) : ℂ) ↔
      s.val.val i = ‖s.val.val i‖ * (((u i : ℂˣ) : ℂ)⁻¹ * ((ζ : ℂˣ) : ℂ)) := by
    rw [mul_left_comm (‖s.val.val i‖ : ℂ), eq_inv_mul_iff_mul_eq₀ hu]
  rw [if_congr hcond rfl rfl]

/-! ### The homotopy type of the Fermat fibre -/

/-- **The Fermat fibre is homotopy equivalent to its Pham skeleton.** The homotopy equivalence is
Pham's retraction `TauCeti.phamRetraction` of the fibre `{z ∈ ℂⁿ | ∑ᵢ zᵢ ^ kᵢ = 1}` onto its Pham
skeleton; its homotopy inverse is the inclusion `TauCeti.phamInclusion` of the skeleton. -/
noncomputable def fermatFiberHomotopyEquivPhamSkeleton (hk : ∀ i, k i ≠ 0) :
    fermatFiber k ≃ₕ phamSkeleton k :=
  (ContinuousMap.HomotopyEquiv.ofDeformationRetraction (phamInclusion k) (phamRetraction k hk)
      (fun s => by simp) (HomotopicRel.homotopic ⟨phamHomotopy k hk⟩).symm).symm

/-- The homotopy equivalence of the Fermat fibre with its Pham skeleton is Pham's retraction. -/
@[simp]
theorem fermatFiberHomotopyEquivPhamSkeleton_apply (hk : ∀ i, k i ≠ 0) (z : fermatFiber k) :
    fermatFiberHomotopyEquivPhamSkeleton k hk z = phamRetraction k hk z := by
  rw [fermatFiberHomotopyEquivPhamSkeleton, HomotopyEquiv.ofDeformationRetraction_symm_apply]

/-- The homotopy inverse of the homotopy equivalence of the Fermat fibre with its Pham skeleton is
the inclusion of the skeleton. -/
@[simp]
theorem fermatFiberHomotopyEquivPhamSkeleton_symm_apply (hk : ∀ i, k i ≠ 0)
    (s : phamSkeleton k) :
    (fermatFiberHomotopyEquivPhamSkeleton k hk).symm s = phamInclusion k s := by
  rw [fermatFiberHomotopyEquivPhamSkeleton]
  exact HomotopyEquiv.ofDeformationRetraction_apply _ _ _ _ _

/-- **The Fermat fibre is homotopy equivalent to the join of the groups `μ_{kᵢ}`.** The homotopy
equivalence is Pham's retraction `TauCeti.phamRetraction` of the fibre
`{z ∈ ℂⁿ | ∑ᵢ zᵢ ^ kᵢ = 1}` onto its Pham skeleton, followed by the homeomorphism
`TauCeti.phamSkeletonHomeomorphJoin` of the skeleton with the realization of the indexed join of
the groups of roots of unity; its homotopy inverse is the inverse homeomorphism followed by the
inclusion of the skeleton. -/
noncomputable def fermatFiberHomotopyEquivJoin (hk : ∀ i, k i ≠ 0) :
    fermatFiber k ≃ₕ (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization :=
  (fermatFiberHomotopyEquivPhamSkeleton k hk).trans
    (phamSkeletonHomeomorphJoin k hk).toHomotopyEquiv

/-- The homotopy equivalence of the Fermat fibre with the join retracts a point onto the Pham
skeleton and then applies `TauCeti.phamSkeletonHomeomorphJoin`. -/
@[simp]
theorem fermatFiberHomotopyEquivJoin_apply (hk : ∀ i, k i ≠ 0) (z : fermatFiber k) :
    fermatFiberHomotopyEquivJoin k hk z =
      phamSkeletonHomeomorphJoin k hk (phamRetraction k hk z) := by
  rw [fermatFiberHomotopyEquivJoin, HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
    fermatFiberHomotopyEquivPhamSkeleton_apply]

/-- The homotopy inverse of the homotopy equivalence of the Fermat fibre with the join sends a
join point to its point of the Pham skeleton, read in the Fermat fibre. -/
@[simp]
theorem fermatFiberHomotopyEquivJoin_symm_apply (hk : ∀ i, k i ≠ 0)
    (x : (indexedJoin fun i : Fin n => rootsOfUnity (k i) ℂ).Realization) :
    (fermatFiberHomotopyEquivJoin k hk).symm x =
      phamInclusion k ((phamSkeletonHomeomorphJoin k hk).symm x) := by
  rw [fermatFiberHomotopyEquivJoin, HomotopyEquiv.symm_trans, HomotopyEquiv.trans_apply,
    ← Homeomorph.symm_toHomotopyEquiv, Homeomorph.coe_toHomotopyEquiv,
    fermatFiberHomotopyEquivPhamSkeleton_symm_apply]

/-- The homotopy equivalence of the Fermat fibre with the join is equivariant: multiplying the
coordinates by roots of unity `uᵢ` corresponds to the relabelling `⟨i, ζ⟩ ↦ ⟨i, uᵢ ζ⟩` of the
vertices of the join. -/
theorem fermatFiberHomotopyEquivJoin_mulRoots_apply_val (hk : ∀ i, k i ≠ 0)
    (u : ∀ i, rootsOfUnity (k i) ℂ) (z : fermatFiber k) (v : Σ i : Fin n, rootsOfUnity (k i) ℂ) :
    (fermatFiberHomotopyEquivJoin k hk
        (z.mulRoots (fun i => ((u i : ℂˣ) : ℂ)) fun i =>
          (mem_rootsOfUnity' _ _).1 (u i).property)).val v =
      (fermatFiberHomotopyEquivJoin k hk z).val ⟨v.1, (u v.1)⁻¹ * v.2⟩ := by
  rw [fermatFiberHomotopyEquivJoin_apply, fermatFiberHomotopyEquivJoin_apply,
    phamRetraction_mulRoots]
  exact phamSkeletonHomeomorphJoin_mulRoots_apply_val k hk u _ v

end TauCeti
