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
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.MulVec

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
classes is not proved here; this file records the algebra of the labels.

* **Labels are constant along orbits.** The map `x ↦ A x` preserves the points of period `n`, and
  `τₙ (A x) = τₙ x` (`Matrix.torsionLabel_smulVecHom`): the class of `A v` is that of `v`, since
  `A v - v = -(1 - A) v` (`Matrix.mk_mulVec`). So every periodic orbit carries a single label.
* **Covers multiply labels.** A point of period `n` has period `k n`, and its label there is `k`
  times its label at period `n` (`Matrix.torsionLabel_mul`), because
  `1 - Aⁿᵏ = (1 + Aⁿ + ⋯ + Aⁿ⁽ᵏ⁻¹⁾) (1 - Aⁿ)` and each power of `A` acts trivially on `T`. This
  matches the class of a closed orbit traversed `k` times.
* **Labels are equidistributed.** `τₙ` is a surjective homomorphism
  (`Matrix.torsionLabel_surjective`), so all its fibres have the same number of points. Since
  `|det (1 - Aⁿ)| = |det (1 + A + ⋯ + Aⁿ⁻¹)| |det (1 - A)|`, every torsion class is the label of
  exactly `|det (1 + A + ⋯ + Aⁿ⁻¹)|` points of period `n` (`Matrix.natCard_preimage_torsionLabel`),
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
* `Matrix.torsionLabel_smulVecHom`: the label is constant along orbits.
* `Matrix.torsionLabel_mul`: the label at period `k n` is `k` times the label at period `n`.
* `Matrix.torsionLabel_surjective`: every torsion class is a label.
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

/-! ### The lattices `(1 - Aⁿ) ℤⁱ` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Since `1 - Aⁿ = (1 - A) (1 + A + ⋯ + Aⁿ⁻¹)`, the submodule `(1 - Aⁿ) Rⁱ` lies in
`(1 - A) Rⁱ`. -/
theorem range_mulVecLin_one_sub_pow_le (A : Matrix ι ι R) (n : ℕ) :
    LinearMap.range (1 - A ^ n).mulVecLin ≤ LinearMap.range (1 - A).mulVecLin := by
  rw [← mul_neg_geom_sum, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- The powers of `A` act trivially on `Rⁱ / (1 - A) Rⁱ`: `Aʲ v - v ∈ (1 - A) Rⁱ`. -/
@[simp]
theorem mk_pow_mulVec (A : Matrix ι ι R) (j : ℕ) (v : ι → R) :
    (QuotientAddGroup.mk (A ^ j *ᵥ v) :
        (ι → R) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup) = QuotientAddGroup.mk v := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub, Submodule.mem_toAddSubgroup]
  -- `v - Aʲ v = (1 - Aʲ) v` lies in `(1 - Aʲ) Rⁱ ⊆ (1 - A) Rⁱ`.
  refine range_mulVecLin_one_sub_pow_le A j ⟨v, ?_⟩
  rw [mulVecLin_apply, sub_mulVec, one_mulVec]

/-- `A` acts trivially on `Rⁱ / (1 - A) Rⁱ`: `A v - v ∈ (1 - A) Rⁱ`. -/
@[simp]
theorem mk_mulVec (A : Matrix ι ι R) (v : ι → R) :
    (QuotientAddGroup.mk (A *ᵥ v) :
        (ι → R) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup) = QuotientAddGroup.mk v := by
  simpa using mk_pow_mulVec A 1 v

end CommRing

/-! ### Orbits and covers of points of period `n` -/

section Ring

variable {K : Type*} [Ring K] [TopologicalSpace K] [IsTopologicalAddGroup K] {p : K}

/-- The map of the torus induced by `A` preserves the points of period `n`. -/
theorem smulVecHom_mem_ker_one_sub_pow (A : Matrix ι ι ℤ) (n : ℕ) {x : ι → AddCircle p}
    (hx : x ∈ ((1 - A ^ n).smulVecHom (AddCircle p) :
      (ι → AddCircle p) →+ (ι → AddCircle p)).ker) :
    A.smulVecHom (AddCircle p) x ∈
      ((1 - A ^ n).smulVecHom (AddCircle p) : (ι → AddCircle p) →+ (ι → AddCircle p)).ker := by
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass] at hx ⊢
  -- `1 - Aⁿ` commutes with `A`, so `(1 - Aⁿ) (A x) = A ((1 - Aⁿ) x) = 0`.
  have h := smulVecHom_mul A (AddCircle p) (1 - A ^ n)
  rw [((Commute.one_left A).sub_left (Commute.pow_self A n)).eq, smulVecHom_mul] at h
  have hx' := congrArg (· x) h
  simp only [ContinuousAddMonoidHom.coe_comp, Function.comp_apply] at hx'
  rw [← hx', hx, map_zero]

/-- A point of period `n` has period `n k`. -/
theorem ker_smulVecHom_one_sub_pow_le_mul (A : Matrix ι ι ℤ) (n k : ℕ) :
    ((1 - A ^ n).smulVecHom (AddCircle p) : (ι → AddCircle p) →+ (ι → AddCircle p)).ker ≤
      ((1 - A ^ (n * k)).smulVecHom (AddCircle p) :
        (ι → AddCircle p) →+ (ι → AddCircle p)).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass] at hx ⊢
  -- `1 - Aⁿᵏ = (1 + Aⁿ + ⋯ + Aⁿ⁽ᵏ⁻¹⁾) (1 - Aⁿ)`.
  rw [pow_mul, ← geom_sum_mul_neg, smulVecHom_mul, ContinuousAddMonoidHom.coe_comp,
    Function.comp_apply, hx, map_zero]

end Ring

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
  rw [coe_quotientRangeEquivKerSmulVecHom_mk, smul_intCast_eq, ← ht, mulVec_mulVec,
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
      ((Commute.one_left A).sub_left (Commute.pow_self A n)).eq, map_mul_intCast,
      ← mulVec_mulVec, hv, map_intCast_mulVec_mul_const]
  simp only [smulVecHom_coe_pi A p t]
  rw [torsionLabel_coe_pi A n hn hp hAv, torsionLabel_coe_pi A n hn hp hv, mk_mulVec]

/-- **Covers multiply torsion labels.** The torsion label of a point of period `n`, regarded as a
point of period `n k`, is `k` times its torsion label at period `n`. Here `det (1 - Aⁿ) ≠ 0`
follows from `det (1 - Aⁿᵏ) ≠ 0`, since `det (1 - Aⁿ)` divides `det (1 - Aⁿᵏ)`. -/
theorem torsionLabel_mul (A : Matrix ι ι ℤ) (n k : ℕ) (hnk : (1 - A ^ (n * k)).det ≠ 0)
    (hp : p ≠ 0)
    (x : ((1 - A ^ n).smulVecHom (AddCircle p) : (ι → AddCircle p) →+ (ι → AddCircle p)).ker) :
    torsionLabel p A (n * k) hnk hp ⟨x, ker_smulVecHom_one_sub_pow_le_mul A n k x.property⟩ =
      k • torsionLabel p A n
        (ne_zero_of_dvd_ne_zero hnk (pow_mul A n k ▸ det_one_sub_dvd_det_one_sub_pow (A ^ n) k))
        hp x := by
  have hn : (1 - A ^ n).det ≠ 0 :=
    ne_zero_of_dvd_ne_zero hnk (pow_mul A n k ▸ det_one_sub_dvd_det_one_sub_pow (A ^ n) k)
  obtain ⟨x, hx⟩ := x
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq x
  obtain ⟨v, hv⟩ := (coe_mem_ker_smulVecHom_iff _ p t).1 hx
  set S := ∑ i ∈ range k, (A ^ n) ^ i
  -- `(1 - Aⁿᵏ) t = S ((1 - Aⁿ) t) = p (S v)` with `S = 1 + Aⁿ + ⋯ + Aⁿ⁽ᵏ⁻¹⁾`.
  have hSv : (1 - A ^ (n * k)).map ((↑) : ℤ → K) *ᵥ t = fun i ↦ ((S *ᵥ v) i : K) * p := by
    rw [pow_mul, ← geom_sum_mul_neg, map_mul_intCast, ← mulVec_mulVec, hv,
      map_intCast_mulVec_mul_const]
  rw [torsionLabel_coe_pi A (n * k) hnk hp hSv, torsionLabel_coe_pi A n hn hp hv, sum_mulVec,
    QuotientAddGroup.mk_sum]
  simp_rw [← pow_mul, mk_pow_mulVec]
  rw [sum_const, card_range]

/-! ### Equidistribution of the labels -/

/-- **Torsion labels are equidistributed.** Every class of `ℤⁱ / (1 - A) ℤⁱ` is the torsion label
of exactly `|det (1 + A + ⋯ + Aⁿ⁻¹)|` points of period `n`. -/
theorem natCard_preimage_torsionLabel (A : Matrix ι ι ℤ) (n : ℕ) (hn : (1 - A ^ n).det ≠ 0)
    (hp : p ≠ 0) (c : (ι → ℤ) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup) :
    Nat.card (torsionLabel p A n hn hp ⁻¹' {c}) = (∑ i ∈ range n, A ^ i).det.natAbs := by
  set τ := torsionLabel p A n hn hp
  -- Every fibre of the surjective `τ` is a translate of its kernel.
  have hfib : Nat.card (τ ⁻¹' {c}) = Nat.card τ.ker :=
    Nat.card_congr (τ.fiberEquivKerOfSurjective (torsionLabel_surjective A n hn hp) c)
  -- The kernel and the image of the surjective `τ` have `|det (1 - Aⁿ)|` points together.
  have hker : Nat.card τ.ker * (1 - A).det.natAbs = (1 - A ^ n).det.natAbs := by
    have h := AddSubgroup.card_ker_mul_card_range τ
    rw [AddMonoidHom.range_eq_top.2 (torsionLabel_surjective A n hn hp), AddSubgroup.card_top,
      natCard_ker_smulVecHom p _ hp] at h
    rw [← h]
    -- The quotient group by `(range (1 - A)).toAddSubgroup` is the quotient module by the range.
    exact congrArg _ (1 - A).natCard_quotient_range_mulVecLin_eq_natAbs_det.symm
  have hA : (1 - A).det.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (ne_zero_of_dvd_ne_zero hn (det_one_sub_dvd_det_one_sub_pow A n))
  rw [hfib]
  rw [det_one_sub_pow, Int.natAbs_mul] at hker
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hA) hker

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
  classical
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, smul_sum,
    ← sum_fiberwise univ (torsionLabel p A n hn hp)]
  refine sum_congr rfl fun c _ ↦ ?_
  -- Each fibre contributes its number of points times `f c`.
  rw [sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2], sum_const,
    ← natCard_preimage_torsionLabel A n hn hp c, Nat.card_eq_card_toFinset]
  congr 2
  ext x
  simp

end Matrix
