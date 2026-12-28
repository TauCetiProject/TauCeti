/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Cycle.Product
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.GroupTheory.Perm.Semiconj
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Cycle products in a wreath product

Let `w = (f, v)` be an element of the wreath product `D ≀ Sym(ι)`. The **cycle product** of `w` at
`i` is the base coordinate at `i` of `w ^ ℓ`, for `ℓ` the length of the cycle of `v` through `i`.
It is the ordered product `f i * f (v⁻¹ i) * ⋯ * f (v^(1 - ℓ) i)` of the base coordinates of `w`
along that cycle, and `w ^ ℓ` acts on the fibre `{i} × Λ` of the imprimitive action by the cycle
product at `i`.

Up to conjugacy the cycle product only depends on the cycle, and the conjugacy classes of the
cycle products, together with the lengths of the cycles, determine the cycle type of the
permutation of `ι × Λ` that `w` induces: a cycle of `v` of length `ℓ` with cycle product `g`
contributes the parts `a * ℓ`, for `a` running over the cycle lengths of `g` on `Λ`.

For `D` and `ι` finite and `v` fixed, the cycle products at one point of each cycle of `v` take
every tuple of values in `D` for equally many `f : ι → D`. This turns a sum over the base group of a
product of functions of the cycle products into a product of sums over `D`.

`Equiv.Perm.cycleProduct` is the product of a family along a cycle of a permutation `σ` read in the
direction `i, σ i, σ² i, …`. The cycle product of `w = (f, v)` is that of the family `f` along
`v⁻¹` (`TauCeti.WreathProduct.cycleProduct_eq_cycleProduct_inv`).

## Main definitions

* `TauCeti.WreathProduct.cycleProduct`: the cycle product of `w` at `i`.

## Main results

* `TauCeti.WreathProduct.cycleProduct_eq_prod`: the cycle product as an ordered product.
* `TauCeti.WreathProduct.pow_minimalPeriod_smul`: `w ^ ℓ` sends `(i, b)` to
  `(i, cycleProduct w i • b)`.
* `TauCeti.WreathProduct.cycleProduct_conj`: the cycle products of conjugate elements are
  conjugate.
* `TauCeti.WreathProduct.isConj_cycleProduct_of_sameCycle`: the cycle products at two points of
  one cycle are conjugate.
* `TauCeti.WreathProduct.exists_pow_eq_inl_const`: for commutative `D` and a top permutation with a
  single cycle, a power of `w` with trivial top permutation is a constant element of the base group.
* `TauCeti.WreathProduct.sum_prod_cycleProduct`: the sum over the base group of a product of
  functions of the cycle products.
* `TauCeti.WreathProduct.fullCycleType_imprimitiveToPerm` and
  `TauCeti.WreathProduct.parts_partition_imprimitiveToPerm`: the cycle type of a block permutation.

## References

* G. James, A. Kerber, *The Representation Theory of the Symmetric Group*, Chapter 4.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter I, Appendix B.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Chapter 7, Appendix 2, p. 449.
* `TauCeti.WreathProduct.sum_prod_cycleProduct` follows the statement of
  `sum_prod_wreathCycleProduct` in
  `EnumerativeCombinatorics/SymmetricGroupCharacter/WreathCycles.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) by
  Colin Defant (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, where `D` is a
  symmetric group and the cycles are indexed by a set of representatives.
-/

public section

open Equiv Equiv.Perm Function MulAction

namespace TauCeti

namespace WreathProduct

variable {D ι : Type*} [Group D]

/-- The **cycle product** of `w = (f, v)` at `i`: the base coordinate at `i` of `w ^ ℓ`, where `ℓ`
is the length of the cycle of `v` through `i`. If that cycle is infinite, then `ℓ = 0` and the
cycle product is `1`. -/
noncomputable def cycleProduct (w : WreathProduct D ι) (i : ι) : D :=
  (w ^ minimalPeriod w.right i).left i

theorem cycleProduct_def (w : WreathProduct D ι) (i : ι) :
    cycleProduct w i = (w ^ minimalPeriod w.right i).left i :=
  (rfl)

/-- The cycle product at `i` is the ordered product `f i * f (v⁻¹ i) * ⋯` of the base coordinates of
`w = (f, v)` along the cycle of `v` through `i`. -/
theorem cycleProduct_eq_prod (w : WreathProduct D ι) (i : ι) :
    cycleProduct w i = (List.ofFn fun t : Fin (minimalPeriod w.right i) ↦
      w.left ((w.right⁻¹ ^ (t : ℕ)) i)).prod := by
  simp only [cycleProduct_def, PermutationWreathProduct.pow_left, Perm.smul_def]

/-- The cycle product of `w = (f, v)` at `i` is the product of the family `f` along the cycle of
`v⁻¹` through `i`. -/
theorem cycleProduct_eq_cycleProduct_inv (w : WreathProduct D ι) (i : ι) :
    cycleProduct w i = w.right⁻¹.cycleProduct w.left i := by
  have hper : minimalPeriod ⇑w.right⁻¹ i = minimalPeriod w.right i := by
    rw [coe_inv, minimalPeriod_symm]
  rw [cycleProduct_eq_prod, Perm.cycleProduct_def, List.ofFn_congr hper]
  simp only [Fin.val_cast]

/-- At a point fixed by the top permutation the cycle product is the base coordinate. -/
theorem cycleProduct_of_isFixedPt {w : WreathProduct D ι} {i : ι} (hi : IsFixedPt w.right i) :
    cycleProduct w i = w.left i := by
  rw [cycleProduct_def, minimalPeriod_eq_one_iff_isFixedPt.mpr hi, pow_one]

/-- The cycle products of an element of the base group are its coordinates. -/
@[simp]
theorem cycleProduct_inl (f : ι → D) (i : ι) :
    cycleProduct (SemidirectProduct.inl f : WreathProduct D ι) i = f i := by
  rw [cycleProduct_of_isFixedPt (by simp [IsFixedPt]), SemidirectProduct.left_inl]

/-- The cycle products of an element of the top group are trivial. -/
@[simp]
theorem cycleProduct_inr (v : Perm ι) (i : ι) :
    cycleProduct (SemidirectProduct.inr v : WreathProduct D ι) i = 1 := by
  rw [cycleProduct_def, ← map_pow, SemidirectProduct.left_inr, Pi.one_apply]

/-- The cycle products of the identity are trivial. -/
@[simp]
theorem cycleProduct_one (i : ι) : cycleProduct (1 : WreathProduct D ι) i = 1 := by
  simpa only [map_one] using cycleProduct_inr (D := D) 1 i

/-- A homomorphism of base groups maps cycle products to cycle products. -/
@[simp]
theorem cycleProduct_map {D' : Type*} [Group D'] (φ : D →* D') (w : WreathProduct D ι) (i : ι) :
    cycleProduct (map φ w) i = φ (cycleProduct w i) := by
  rw [cycleProduct_def, cycleProduct_def, map_right, ← map_pow, map_left]

/-- Relabelling the index type relabels the cycle products. -/
@[simp]
theorem cycleProduct_congr {κ : Type*} (e : ι ≃ κ) (w : WreathProduct D ι) (k : κ) :
    cycleProduct (congr e w) k = cycleProduct w (e.symm k) := by
  have h : Semiconj e.symm (congr e w).right w.right := fun x ↦ by simp
  rw [cycleProduct_def, cycleProduct_def, ← h.minimalPeriod_eq_of_injective e.symm.injective,
    ← map_pow, congr_left]

/-- The top permutation of `w ^ ℓ` fixes `i`, for `ℓ` the length of its cycle through `i`. -/
private theorem right_pow_minimalPeriod_apply (w : WreathProduct D ι) (i : ι) :
    (w ^ minimalPeriod w.right i).right i = i := by
  rw [SemidirectProduct.pow_right, coe_pow, iterate_minimalPeriod]

/-- The cycle products of `z * w * z⁻¹` are conjugate to those of `w`: at the image `z.right i` of
`i`, the conjugating element is the base coordinate of `z` there. -/
theorem cycleProduct_conj (z w : WreathProduct D ι) (i : ι) :
    cycleProduct (z * w * z⁻¹) (z.right i) =
      z.left (z.right i) * cycleProduct w i * (z.left (z.right i))⁻¹ := by
  have hsemi : Semiconj z.right w.right (z * w * z⁻¹).right := fun x ↦ by simp
  have hfix : (w ^ minimalPeriod w.right i).right.symm i = i :=
    (Equiv.symm_apply_eq _).mpr (right_pow_minimalPeriod_apply w i).symm
  rw [cycleProduct_def, hsemi.minimalPeriod_eq_of_injective z.right.injective, conj_pow,
    cycleProduct_def]
  simp [hfix, -SemidirectProduct.pow_right]

/-- Inversion inverts the cycle products. -/
@[simp]
theorem cycleProduct_inv (w : WreathProduct D ι) (i : ι) :
    cycleProduct w⁻¹ i = (cycleProduct w i)⁻¹ := by
  have hper : minimalPeriod w⁻¹.right i = minimalPeriod w.right i := by
    rw [SemidirectProduct.inv_right, coe_inv, minimalPeriod_symm]
  rw [cycleProduct_def, hper, inv_pow]
  simp only [PermutationWreathProduct.inv_left, Perm.smul_def, right_pow_minimalPeriod_apply,
    cycleProduct_def]

/-- The cycle products of `w` at two points of one cycle of its top permutation are conjugate. -/
theorem isConj_cycleProduct_of_sameCycle {w : WreathProduct D ι} {i j : ι}
    (h : w.right.SameCycle i j) : IsConj (cycleProduct w i) (cycleProduct w j) := by
  obtain ⟨k, rfl⟩ := h
  have hright : (w ^ k).right = w.right ^ k := by
    simpa only [SemidirectProduct.rightHom_eq_right] using map_zpow SemidirectProduct.rightHom w k
  have hconj := cycleProduct_conj (w ^ k) w i
  rw [((Commute.refl w).zpow_left k).eq, mul_inv_cancel_right, hright] at hconj
  exact isConj_iff.mpr ⟨_, hconj.symm⟩

/-- If the top permutation of `w` has a single cycle and its `m`-th power is trivial, then `w ^ m`
is a constant element of the base group, for a commutative group `D`. -/
theorem exists_pow_eq_inl_const {C : Type*} [CommGroup C] {w : WreathProduct C ι}
    (hw : ∀ i j, w.right.SameCycle i j) {m : ℕ} (hm : w.right ^ m = 1) :
    ∃ d : C, w ^ m = SemidirectProduct.inl fun _ ↦ d := by
  have hright : (w ^ m).right = 1 := by rw [SemidirectProduct.pow_right, hm]
  have hcomm := pow_mul_comm' w m
  generalize w ^ m = y at hright hcomm ⊢
  -- `w` commutes with `y`, so the top permutation of `w` fixes the base coordinates of `y`.
  have hfix (i : ι) : y.left (w.right⁻¹ i) = y.left i := by
    have h := congrFun (congrArg SemidirectProduct.left hcomm) i
    simpa [hright, mul_comm] using h.symm
  have hfix' (i : ι) : y.left (w.right i) = y.left i := by simpa using (hfix (w.right i)).symm
  have hzpow (z : ℤ) (i : ι) : y.left ((w.right ^ z) i) = y.left i := by
    induction z generalizing i with
    | zero => simp
    | succ z ih => rw [zpow_add_one, Perm.mul_apply, ih, hfix']
    | pred z ih => rw [zpow_sub_one, Perm.mul_apply, ih, hfix]
  obtain hι | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨1, SemidirectProduct.ext (funext hι.elim) hright⟩
  refine ⟨y.left i₀, SemidirectProduct.ext (funext fun i ↦ ?_) hright⟩
  obtain ⟨z, rfl⟩ := hw i₀ i
  rw [SemidirectProduct.left_inl, hzpow]

/-- **The sum over the base group.** Let `v` be a permutation of a finite set `ι` and let `D` be a
finite group. For functions `F q` on `D` indexed by the cycles `q` of `v`, fixed points included,
take the product over `q` of the values of `F q` at the cycle product of `(f, v)` at the
representative `q.out`. Its sum over all `f : ι → D` is the product of the sums of the `F q` over
`D`, multiplied by `|D| ^ (|ι| - c)` for `c` the number of cycles of `v`. -/
theorem sum_prod_cycleProduct [Fintype ι] [DecidableEq ι] [Fintype D] {S : Type*} [CommSemiring S]
    (v : Perm ι) [Fintype (orbitRel.Quotient (Subgroup.zpowers v) ι)]
    (F : orbitRel.Quotient (Subgroup.zpowers v) ι → D → S) :
    ∑ f : ι → D, ∏ q, F q (cycleProduct (⟨f, v⟩ : WreathProduct D ι) q.out) =
      (Fintype.card D : S) ^
          (Fintype.card ι - Fintype.card (orbitRel.Quotient (Subgroup.zpowers v) ι)) *
        ∏ q, ∑ g, F q g := by
  classical
  have hr : Pairwise fun q q' : orbitRel.Quotient (Subgroup.zpowers v) ι ↦
      ¬v⁻¹.SameCycle q.out q'.out := fun q q' hne h ↦
    hne ((v.existsUnique_sameCycle_orbitRel_out q'.out).unique (sameCycle_inv.mp h) (.refl v _))
  simp only [cycleProduct_eq_cycleProduct_inv, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comp_cycleProduct v⁻¹ hr fun g ↦ ∏ q, F q (g q), nsmul_eq_mul, Nat.cast_pow]

section Imprimitive

variable {Λ : Type*} [MulAction D Λ]

/-- For `ℓ` the length of the cycle of the top permutation of `w` through `i`, the power `w ^ ℓ`
acts on the fibre `{i} × Λ` of the imprimitive action by the cycle product of `w` at `i`. -/
theorem pow_minimalPeriod_smul (w : WreathProduct D ι) (i : ι) (b : Λ) :
    w ^ minimalPeriod w.right i • (i, b) = (i, cycleProduct w i • b) := by
  rw [imprimitive_smul, right_pow_minimalPeriod_apply, cycleProduct_def]

/-- The permutation form of `TauCeti.WreathProduct.pow_minimalPeriod_smul`. -/
theorem imprimitiveToPerm_pow_minimalPeriod_apply (w : WreathProduct D ι) (i : ι) (b : Λ) :
    (imprimitiveToPerm D ι Λ w ^ minimalPeriod w.right i) (i, b) = (i, cycleProduct w i • b) := by
  rw [← map_pow, imprimitiveToPerm_apply, ← imprimitive_smul, pow_minimalPeriod_smul]

variable [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- **The cycle type of a block permutation.** Under the imprimitive action on `ι × Λ`, each cycle
of length `ℓ` of the top permutation of `w` with cycle product `g` contributes the parts `a * ℓ`,
for `a` running over the cycle lengths of `g` on `Λ`, fixed points included. -/
theorem fullCycleType_imprimitiveToPerm (w : WreathProduct D ι)
    [Fintype (orbitRel.Quotient (Subgroup.zpowers w.right) ι)] :
    (imprimitiveToPerm D ι Λ w).fullCycleType =
      ∑ q : orbitRel.Quotient (Subgroup.zpowers w.right) ι,
        (toPerm (cycleProduct w q.out) : Perm Λ).fullCycleType.map
          (· * minimalPeriod w.right q.out) := by
  have h : Semiconj Prod.fst (imprimitiveToPerm D ι Λ w) w.right := fun x ↦ by
    rw [imprimitiveToPerm_apply]
  rw [h.fullCycleType_eq_sum]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg (Multiset.map _) ?_
  let e : {x : ι × Λ // x.1 = q.out} ≃ Λ :=
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· = q.out))).trans (Equiv.uniqueProd Λ _)
  rw [← fullCycleType_permCongr e]
  congr 1
  ext b
  -- `e` forgets the first coordinate; the `rfl`s evaluate the two equivalences composing it.
  have hsymm : (e.symm b).val = (q.out, b) := Prod.ext (e.symm b).property rfl
  have he (x : {x : ι × Λ // x.1 = q.out}) : e x = x.val.2 := rfl
  rw [permCongr_apply, he, subtypePerm_apply]
  simp only [hsymm, imprimitiveToPerm_pow_minimalPeriod_apply, toPerm_apply]

/-- **The cycle type of a block permutation**, for the wreath product `Sym(κ) ≀ Sym(ι)` and in terms
of `Equiv.Perm.partition`: each cycle of length `ℓ` of the top permutation of `w` with cycle
product `g` contributes the parts `a * ℓ`, for `a` running over the parts of the partition of
`g`. -/
theorem parts_partition_imprimitiveToPerm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : WreathProduct (Perm κ) ι) [Fintype (orbitRel.Quotient (Subgroup.zpowers w.right) ι)] :
    (imprimitiveToPerm (Perm κ) ι κ w).partition.parts =
      ∑ q : orbitRel.Quotient (Subgroup.zpowers w.right) ι,
        (cycleProduct w q.out).partition.parts.map (· * minimalPeriod w.right q.out) := by
  have htoPerm (g : Perm κ) : toPerm g = g := Equiv.ext fun b ↦ by
    rw [toPerm_apply, Perm.smul_def]
  simp only [← fullCycleType_def, fullCycleType_imprimitiveToPerm, htoPerm]

end Imprimitive

end WreathProduct

end TauCeti
