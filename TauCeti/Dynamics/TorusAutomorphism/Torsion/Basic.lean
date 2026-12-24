/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Topology.Instances.AddCircle.Torus
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Ring.Commute
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Torsion labels of the periodic points of a linear map of a torus

Let `A` be a square integer matrix acting on the torus `ι → AddCircle p`, for `p ≠ 0` in a
topological field `K` of characteristic zero (for instance `K = ℝ`), and let `n ≥ 1` with
`det (1 - Aⁿ) ≠ 0`. The points of period `n` of `x ↦ A x` are the kernel of the map of the torus
induced by `1 - Aⁿ`, a finite group identified with `ℤⁱ / (1 - Aⁿ) ℤⁱ`
(`Matrix.quotientRangeEquivKerSmulVecHom`): the point `[t]` with `(1 - Aⁿ) t = p v` corresponds to
the class of the integer vector `v`.

Since `1 - Aⁿ = (1 - A) (1 + A + ⋯ + Aⁿ⁻¹)`, the lattice `(1 - Aⁿ) ℤⁱ` lies in `(1 - A) ℤⁱ`
(`Matrix.range_mulVecLin_one_sub_pow_le`), so `v` has a well-defined class in the finite group
`T = ℤⁱ / (1 - A) ℤⁱ`. This class is the **torsion label** of the periodic point
(`Matrix.torsionLabel`), characterized by `τₙ [t] = [v]` whenever `(1 - Aⁿ) t = p v`
(`Matrix.torsionLabel_coe_pi`). For the mapping torus `Y_A` of a linear automorphism `A` of the
torus, `T` is the cokernel of `1 - A_*` on `H₁` of the fibre, which is the torsion subgroup of
`H₁(Y_A; ℤ)` (`TauCeti.MappingTorus.wangCokernelEquiv`,
`TauCeti.MappingTorus.torsion_homology_eq_range_homologyMap_fibreInclusionChainMap`). Lifting the
closed orbit through `[t]` to the universal cover of the fibre, it closes up after `n` turns at the
translate of `t` by the integer vector `(Aⁿ - 1) t / p = -v`, so up to sign `τₙ [t]` is the torsion
part of its homology class relative to the orbit through `0`. That identification of homology
classes is `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero`,
and in the coordinates `H₁(Y_A; ℤ) ≃ T × ℤ` the class of the closed orbit is `(τₙ [t], n)`
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`); this file
records the algebra of the labels.

* **Labels are constant along orbits.** The map `x ↦ A x` preserves the points of period `n`, and
  `τₙ (A x) = τₙ x` (`Matrix.torsionLabel_smulVecHom`): the class of `A v` is that of `v`, since
  `A v - v = -(1 - A) v` (`Matrix.mk_mulVec_quotient_range_one_sub`). So every periodic orbit
  carries a single label.
* **Covers multiply labels.** A point of period `n` has period `k n`, and its label there is `k`
  times its label at period `n` (`Matrix.torsionLabel_mul`), because
  `1 - Aⁿᵏ = (1 + Aⁿ + ⋯ + Aⁿ⁽ᵏ⁻¹⁾) (1 - Aⁿ)` and each power of `A` acts trivially on `T`. This
  matches the class of a closed orbit traversed `k` times.
* **Labels are equidistributed.** `τₙ` is a surjective homomorphism
  (`Matrix.torsionLabel_surjective`), so all its fibres have the same number of points as its
  kernel. Since `|det (1 - Aⁿ)| = |det (1 + A + ⋯ + Aⁿ⁻¹)| |det (1 - A)|`, the kernel has
  `|det (1 + A + ⋯ + Aⁿ⁻¹)|` points (`Matrix.natCard_ker_torsionLabel`), so every torsion class is
  the label of exactly that many points of period `n` (`Matrix.natCard_preimage_torsionLabel`),
  and any function of the labels sums to this number times its sum over `T`
  (`Matrix.finsum_comp_torsionLabel`).

For `A ∈ GL(ι, ℤ)` all points of period `n` have the same Lefschetz sign `sgn det (1 - Aⁿ)`
(`AddCircle.det_id_sub_fixedPointDerivative_generalLinearGroup_smul`), so the signed count of the
points of period `n` with a given torsion label is `sgn det (1 - Aⁿ) |det (1 + A + ⋯ + Aⁿ⁻¹)|`,
the same for every label. Keeping the torsion labels separate thus refines the signed count
`det (1 - Aⁿ)` (`AddCircle.`
`finsum_sign_det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul`) by the uniform
distribution over `T`. For Arnold's cat map, `det (1 - A) = -1` and `T` is trivial.

## Main definitions

* `Matrix.torsionLabel`: the class in `ℤⁱ / (1 - A) ℤⁱ` of a point of period `n`.

## Main results

* `Matrix.torsionLabel_coe_pi`: `τₙ [t] = [v]` when `(1 - Aⁿ) t = p v`.
* `Matrix.torsionLabel_smulVecHom`, `Matrix.torsionLabel_iterate_smulVecHom`: the label is
  constant along orbits.
* `Matrix.torsionLabel_mul`: the label at period `k n` is `k` times the label at period `n`.
* `Matrix.torsionLabel_surjective`: every torsion class is a label.
* `Matrix.natCard_ker_torsionLabel`: the label `0` is carried by `|det (1 + A + ⋯ + Aⁿ⁻¹)|`
  points of period `n`.
* `Matrix.natCard_preimage_torsionLabel`: every torsion class labels `|det (1 + A + ⋯ + Aⁿ⁻¹)|`
  points of period `n`.
* `Matrix.finsum_comp_torsionLabel`: sums over the points of period `n` of functions of their
  labels.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158.
* A. Hatcher, *Algebraic Topology*, Example 2.48 (the Wang sequence of a mapping torus).
-/

public section

noncomputable section

open Function Finset

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The torsion label -/

variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalAddGroup K] (p : K)

/-- **The torsion label of a periodic point.** For `p ≠ 0` and `det (1 - Aⁿ) ≠ 0`, the class in
`ℤⁱ / (1 - A) ℤⁱ` of the integer vector `v` with `(1 - Aⁿ) t = p v`, for a point `[t]` of period
`n` of the map of the torus `ι → AddCircle p` induced by `A`, that is, a point of the kernel of the
map induced by `1 - Aⁿ` (`Matrix.torsionLabel_coe_pi`). It is an additive homomorphism. -/
def torsionLabel (A : Matrix ι ι ℤ) (n : ℕ) (hn : (1 - A ^ n).det ≠ 0) (hp : p ≠ 0) :
    ((1 - A ^ n).smulVecHom (AddCircle p) : (ι → AddCircle p) →+ (ι → AddCircle p)).ker →+
      (ι → ℤ) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup :=
  (QuotientAddGroup.map _ _ (AddMonoidHom.id _)
      fun _ hv ↦ range_mulVecLin_one_sub_pow_le A n hv).comp
    (quotientRangeEquivKerSmulVecHom p (1 - A ^ n) hn hp).symm.toAddMonoidHom

variable {p}

/-- The torsion label of the point corresponding to the class of `v` in `ℤⁱ / (1 - Aⁿ) ℤⁱ` is the
class of `v` in `ℤⁱ / (1 - A) ℤⁱ`. -/
@[simp]
theorem torsionLabel_quotientRangeEquivKerSmulVecHom (A : Matrix ι ι ℤ) (n : ℕ)
    (hn : (1 - A ^ n).det ≠ 0) (hp : p ≠ 0) (v : ι → ℤ) :
    torsionLabel p A n hn hp (quotientRangeEquivKerSmulVecHom p (1 - A ^ n) hn hp v) =
      QuotientAddGroup.mk v := by
  rw [torsionLabel, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  exact QuotientAddGroup.map_mk _ _ _ _ v

/-- **The torsion label through the covering map.** If `(1 - Aⁿ) t = p v` for an integer vector
`v`, then the torsion label of the point `[t]` is the class of `v`. -/
theorem torsionLabel_coe_pi (A : Matrix ι ι ℤ) (n : ℕ) (hn : (1 - A ^ n).det ≠ 0) (hp : p ≠ 0)
    {t : ι → K} {v : ι → ℤ} (ht : (1 - A ^ n).map ((↑) : ℤ → K) *ᵥ t = fun i ↦ (v i : K) * p) :
    torsionLabel p A n hn hp
        ⟨fun i ↦ (t i : AddCircle p), (coe_mem_ker_smulVecHom_iff _ p t).2 ⟨v, ht⟩⟩ =
      QuotientAddGroup.mk v := by
  rw [← torsionLabel_quotientRangeEquivKerSmulVecHom A n hn hp v]
  congr 1
  refine Subtype.ext ?_
  -- `[t]` is the point `[(1 - Aⁿ)⁻¹ (p v)]` of the identification `ℤⁱ / (1 - Aⁿ) ℤⁱ ≃ ker`.
  have hv : p • (v · : ι → K) = fun i ↦ (v i : K) * p := funext fun _ ↦ mul_comm _ _
  rw [coe_quotientRangeEquivKerSmulVecHom_mk, hv, ← ht, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_det_map_intCast hn), one_mulVec]

/-- **Every torsion class is a label.** The torsion label of the points of period `n` is
surjective. -/
theorem torsionLabel_surjective (A : Matrix ι ι ℤ) (n : ℕ) (hn : (1 - A ^ n).det ≠ 0)
    (hp : p ≠ 0) : Surjective (torsionLabel p A n hn hp) := by
  rintro ⟨v⟩
  exact ⟨_, torsionLabel_quotientRangeEquivKerSmulVecHom A n hn hp v⟩

/-- **Torsion labels are constant along orbits.** The point `A x` has the same torsion label as
the point `x` of period `n`. -/
theorem torsionLabel_smulVecHom (A : Matrix ι ι ℤ) (n : ℕ) (hn : (1 - A ^ n).det ≠ 0)
    (hp : p ≠ 0)
    (x : ((1 - A ^ n).smulVecHom (AddCircle p) : (ι → AddCircle p) →+ (ι → AddCircle p)).ker) :
    torsionLabel p A n hn hp ⟨_, smulVecHom_mem_ker_one_sub_pow A n x.property⟩ =
      torsionLabel p A n hn hp x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq x
  obtain ⟨v, hv⟩ := (coe_mem_ker_smulVecHom_iff _ p t).1 hx
  -- `(1 - Aⁿ) (A t) = A ((1 - Aⁿ) t) = p (A v)`.
  have hAv : (1 - A ^ n).map ((↑) : ℤ → K) *ᵥ (A.map ((↑) : ℤ → K) *ᵥ t) =
      fun i ↦ ((A *ᵥ v) i : K) * p := by
    rw [mulVec_mulVec, ← map_mul_intCast,
      ((Commute.refl A).one_sub_pow_left n).eq, map_mul_intCast,
      ← mulVec_mulVec, hv, map_intCast_mulVec_mul_const]
  simp only [smulVecHom_coe_pi A p t]
  rw [torsionLabel_coe_pi A n hn hp hAv, torsionLabel_coe_pi A n hn hp hv,
    mk_mulVec_quotient_range_one_sub]

/-- **Torsion labels are constant along whole orbits.** The point `Aʲ y` has the same torsion
label as the point `y` of period `n`. -/
theorem torsionLabel_iterate_smulVecHom (A : Matrix ι ι ℤ) (n : ℕ) (hn : (1 - A ^ n).det ≠ 0)
    (hp : p ≠ 0) (j : ℕ) {y : ι → AddCircle p}
    (hy : y ∈ ((1 - A ^ n).smulVecHom (AddCircle p) : (ι → AddCircle p) →+ (ι → AddCircle p)).ker)
    (hy' : (A.smulVecHom (AddCircle p))^[j] y ∈
      ((1 - A ^ n).smulVecHom (AddCircle p) : (ι → AddCircle p) →+ (ι → AddCircle p)).ker) :
    torsionLabel p A n hn hp ⟨_, hy'⟩ = torsionLabel p A n hn hp ⟨y, hy⟩ := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [← torsionLabel_smulVecHom A n hn hp ⟨y, hy⟩]
    refine Eq.trans ?_
      (ih (smulVecHom_mem_ker_one_sub_pow A n hy) (by rwa [Function.iterate_succ_apply] at hy'))
    congr 2
    exact Function.iterate_succ_apply _ _ _

/-- **Covers multiply torsion labels.** The torsion label of a point of period `n`, regarded as a
point of period `n k`, is `k` times its torsion label at period `n`. Here `det (1 - Aⁿ) ≠ 0`
follows from `det (1 - Aⁿᵏ) ≠ 0`, since `det (1 - Aⁿ)` divides `det (1 - Aⁿᵏ)`. -/
theorem torsionLabel_mul (A : Matrix ι ι ℤ) (n k : ℕ) (hnk : (1 - A ^ (n * k)).det ≠ 0)
    (hp : p ≠ 0)
    (x : ((1 - A ^ n).smulVecHom (AddCircle p) : (ι → AddCircle p) →+ (ι → AddCircle p)).ker) :
    torsionLabel p A (n * k) hnk hp ⟨x, ker_smulVecHom_one_sub_pow_le_mul A n k x.property⟩ =
      k • torsionLabel p A n (det_one_sub_pow_ne_zero_of_mul hnk) hp x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq x
  obtain ⟨v, hv⟩ := (coe_mem_ker_smulVecHom_iff _ p t).1 hx
  set S := ∑ i ∈ range k, (A ^ n) ^ i
  -- `(1 - Aⁿᵏ) t = S ((1 - Aⁿ) t) = p (S v)` with `S = 1 + Aⁿ + ⋯ + Aⁿ⁽ᵏ⁻¹⁾`.
  have hSv : (1 - A ^ (n * k)).map ((↑) : ℤ → K) *ᵥ t = fun i ↦ ((S *ᵥ v) i : K) * p := by
    rw [pow_mul, ← geom_sum_mul_neg, map_mul_intCast, ← mulVec_mulVec, hv,
      map_intCast_mulVec_mul_const]
  rw [torsionLabel_coe_pi A (n * k) hnk hp hSv,
    torsionLabel_coe_pi A n (det_one_sub_pow_ne_zero_of_mul hnk) hp hv, sum_mulVec,
    QuotientAddGroup.mk_sum]
  simp_rw [← pow_mul, mk_pow_mulVec_quotient_range_one_sub]
  rw [sum_const, card_range]

/-! ### Equidistribution of the labels -/

/-- The torsion label of the points of period `n` has `|det (1 + A + ⋯ + Aⁿ⁻¹)|` points in its
kernel. -/
theorem natCard_ker_torsionLabel (A : Matrix ι ι ℤ) (n : ℕ) (hn : (1 - A ^ n).det ≠ 0)
    (hp : p ≠ 0) :
    Nat.card (torsionLabel p A n hn hp).ker = (∑ i ∈ range n, A ^ i).det.natAbs := by
  set τ := torsionLabel p A n hn hp
  -- The kernel and the image of the surjective `τ` have `|det (1 - Aⁿ)|` points together.
  have hker : Nat.card τ.ker * (1 - A).det.natAbs = (1 - A ^ n).det.natAbs := by
    have h := AddSubgroup.card_ker_mul_card_range τ
    rw [AddMonoidHom.range_eq_top.2 (torsionLabel_surjective A n hn hp), AddSubgroup.card_top,
      natCard_ker_smulVecHom p _ hp] at h
    rw [← h]
    -- The quotient group by `(range (1 - A)).toAddSubgroup` is the quotient module by the range.
    exact congrArg _ (1 - A).natCard_quotient_range_mulVecLin_eq_natAbs_det.symm
  have hA : (1 - A).det.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (det_one_sub_ne_zero_of_pow hn)
  rw [det_one_sub_pow, Int.natAbs_mul] at hker
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hA) hker

/-- **Torsion labels are equidistributed.** Every class of `ℤⁱ / (1 - A) ℤⁱ` is the torsion label
of exactly `|det (1 + A + ⋯ + Aⁿ⁻¹)|` points of period `n`. -/
theorem natCard_preimage_torsionLabel (A : Matrix ι ι ℤ) (n : ℕ) (hn : (1 - A ^ n).det ≠ 0)
    (hp : p ≠ 0) (c : (ι → ℤ) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup) :
    Nat.card (torsionLabel p A n hn hp ⁻¹' {c}) = (∑ i ∈ range n, A ^ i).det.natAbs := by
  -- Every fibre of the surjective torsion label is a translate of its kernel.
  rw [← natCard_ker_torsionLabel A n hn hp]
  exact Nat.card_congr
    ((torsionLabel p A n hn hp).fiberEquivKerOfSurjective (torsionLabel_surjective A n hn hp) c)

/-- **Sums over the labels.** A function `f` of the torsion labels, summed over the points of
period `n`, is `|det (1 + A + ⋯ + Aⁿ⁻¹)|` times its sum over `ℤⁱ / (1 - A) ℤⁱ`. For a nontrivial
character `f` of `ℤⁱ / (1 - A) ℤⁱ` both sides vanish. -/
theorem finsum_comp_torsionLabel {M : Type*} [AddCommMonoid M] (A : Matrix ι ι ℤ) (n : ℕ)
    (hn : (1 - A ^ n).det ≠ 0) (hp : p ≠ 0)
    (f : (ι → ℤ) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup → M) :
    ∑ᶠ x, f (torsionLabel p A n hn hp x) = (∑ i ∈ range n, A ^ i).det.natAbs • ∑ᶠ c, f c := by
  have : Finite ((1 - A ^ n).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker := (finite_ker_smulVecHom_iff p _).2 hn
  have : Finite ((ι → ℤ) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup) :=
    .of_surjective _ (torsionLabel_surjective A n hn hp)
  have := Fintype.ofFinite ((1 - A ^ n).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker
  have := Fintype.ofFinite ((ι → ℤ) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup)
  -- Every fibre of the surjective torsion label is a copy of its kernel.
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    AddMonoidHom.sum_comp_of_surjective _ (torsionLabel_surjective A n hn hp),
    natCard_ker_torsionLabel]

end Matrix
