/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Basic
import Mathlib.Data.Finset.Prod

/-!
# Number operators on exterior powers

For a finite basis `b`, let `εᵢ` be exterior multiplication by `b i` and `ιᵢ` contraction
by its coordinate functional. On degree `p`, the number operator `∑ i, εᵢ ιᵢ` is
`p • Id`; in the exterior algebra this reads `∑ i, bᵢ ∧ ιᵢ x = p • x` for `x` of degree `p`.
The increasing-pair operator `∑ i < j, εⱼ εᵢ ιᵢ ιⱼ` is
`p.choose 2 • Id`. These identities count occupied coordinates, with no division by
two, and hold over any commutative ring. Moreover, an element of positive degree killed by all
the contractions `ιᵢ` is zero (`Module.Basis.eq_zero_of_contractLeft_coord_eq_zero`); this holds
for a basis indexed by an arbitrary type.

For an orthonormal basis the contractions are adjoints of exterior multiplication.
The identities then give the one- and two-contraction norm sums used in curvature
estimates on differential forms.

The proof uses `TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis` and
`TauCeti.ExteriorAlgebra.ι_mul_ι_mul_contractLeft_contractLeft_coord_basis`, the single and pair
occupation projections on the exterior-algebra basis, and Mathlib's
`Finset.card_product_filter_lt` to count increasing pairs.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, §6.1.
-/

public section

noncomputable section

open TauCeti CliffordAlgebra

namespace Module.Basis

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [LinearOrder ι] (b : Basis ι R M)

omit [LinearOrder ι] in
/-- The sum of creation after coordinate contraction is multiplication by the degree. -/
theorem sum_wedgeLeft_comp_koszulDifferential_coord (n : ℕ) :
    ∑ i, ExteriorAlgebra.wedgeLeft (b i) n ∘ₗ koszulDifferential (b.coord i) n =
      (n + 1) • LinearMap.id := by
  classical
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  apply (b.exteriorPower (n + 1)).ext
  intro s
  apply Subtype.ext
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_sum,
    ExteriorAlgebra.coe_wedgeLeft_apply, coe_koszulDifferential_apply,
    ← _root_.ExteriorAlgebra.basis_eq_coe_basis,
    ExteriorAlgebra.ι_mul_contractLeft_coord_basis, LinearMap.smul_apply,
    LinearMap.id_apply, Submodule.coe_smul_of_tower]
  simp only [← Finset.sum_filter, Finset.sum_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Set.powersetCard.card_eq]

omit [LinearOrder ι] in
/-- The number operator in the exterior algebra: on an element `x` of the `n`-th exterior power,
creation after coordinate contraction, summed over the basis, is `n • x`. -/
theorem sum_ι_mul_contractLeft_coord {n : ℕ} {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) :
    ∑ i, _root_.ExteriorAlgebra.ι R (b i) *
      contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) x = n • x := by
  cases n with
  | zero => simp [ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ hx]
  | succ n =>
    simpa [add_mul] using congrArg Subtype.val
      (LinearMap.congr_fun (b.sum_wedgeLeft_comp_koszulDifferential_coord n) ⟨x, hx⟩)

omit [Fintype ι] [LinearOrder ι] in
/-- **An element of positive degree killed by every coordinate contraction is zero.** No torsion
hypothesis is needed, although the number operator only shows that a multiple of it vanishes: the
coefficient at a basis wedge containing `b i` is seen by creation after contraction at `i`. -/
theorem eq_zero_of_contractLeft_coord_eq_zero {n : ℕ} {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^(n + 1) M)
    (h : ∀ i, contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) x = 0) : x = 0 := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  suffices hx0 : (⟨x, hx⟩ : ⋀[R]^(n + 1) M) = 0 from congrArg Subtype.val hx0
  refine (b.exteriorPower (n + 1)).ext_elem fun s ↦ ?_
  obtain ⟨i, hi⟩ : s.val.Nonempty :=
    Finset.card_pos.1 (by rw [Set.powersetCard.card_eq s]; exact n.succ_pos)
  -- Creation after contraction at `i` does not change the coordinate at `s`.
  have key : (b.exteriorPower (n + 1)).coord s ∘ₗ
      (ExteriorAlgebra.wedgeLeft (b i) n ∘ₗ koszulDifferential (b.coord i) n) =
        (b.exteriorPower (n + 1)).coord s := by
    refine (b.exteriorPower (n + 1)).ext fun t ↦ ?_
    have ht : ExteriorAlgebra.wedgeLeft (b i) n (koszulDifferential (b.coord i) n
        (b.exteriorPower (n + 1) t)) = if i ∈ t.val then b.exteriorPower (n + 1) t else 0 := by
      apply Subtype.ext
      rw [ExteriorAlgebra.coe_wedgeLeft_apply, coe_koszulDifferential_apply,
        ← _root_.ExteriorAlgebra.basis_eq_coe_basis, ExteriorAlgebra.ι_mul_contractLeft_coord_basis]
      split_ifs
      exacts [_root_.ExteriorAlgebra.basis_eq_coe_basis .., rfl]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ht]
    split_ifs with hit
    · rfl
    · have hts : t ≠ s := fun hts ↦ hit (hts ▸ hi)
      rw [map_zero, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne' hts]
  have hzero : koszulDifferential (b.coord i) n ⟨x, hx⟩ = 0 :=
    Subtype.ext ((coe_koszulDifferential_apply ..).trans (h i))
  simpa [hzero] using (LinearMap.congr_fun key ⟨x, hx⟩).symm

/-- The increasing-pair creation/contraction sum is multiplication by the binomial
coefficient of the degree. The ordering counts each unordered pair exactly once. -/
theorem sum_wedgeLeft_comp_wedgeLeft_comp_koszulDifferential_comp_koszulDifferential_coord
    (n : ℕ) :
    ∑ ij ∈ Finset.univ.filter (fun ij : ι × ι ↦ ij.1 < ij.2),
      ExteriorAlgebra.wedgeLeft (b ij.2) (n + 1) ∘ₗ
        ExteriorAlgebra.wedgeLeft (b ij.1) n ∘ₗ
          koszulDifferential (b.coord ij.1) n ∘ₗ
            koszulDifferential (b.coord ij.2) (n + 1) =
      (n + 2).choose 2 • LinearMap.id := by
  classical
  apply (b.exteriorPower (n + 2)).ext
  intro s
  apply Subtype.ext
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_sum,
    ExteriorAlgebra.coe_wedgeLeft_apply, coe_koszulDifferential_apply,
    ← _root_.ExteriorAlgebra.basis_eq_coe_basis, LinearMap.smul_apply,
    LinearMap.id_apply, Submodule.coe_smul_of_tower]
  rw [Finset.sum_congr rfl fun ij hij ↦
    ExteriorAlgebra.ι_mul_ι_mul_contractLeft_contractLeft_coord_basis b
      (Finset.mem_filter.mp hij).2.ne s.val]
  have hfilter : (Finset.univ.filter
      (fun ij : ι × ι ↦ ij.1 < ij.2)).filter (fun ij ↦ ij.1 ∈ s.val ∧ ij.2 ∈ s.val) =
      (s.val ×ˢ s.val).filter (fun ij ↦ ij.1 < ij.2) := by
    ext ij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, Finset.card_product_filter_lt,
    Set.powersetCard.card_eq]

end Module.Basis
