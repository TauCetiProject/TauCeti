/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.TriangularCoordinates
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection

/-!
# Reduction of upper-unitriangular matrices

Suppose a subgroup of upper-unitriangular matrices has entries above the diagonal in an additive
submonoid `L` and contains all transvections with parameters in `L`. A choice of additive residue
representatives for `L` then reduces each matrix by a unique right multiplier in the subgroup.
For a group mapping into the upper-unitriangular group, this gives one right coset of the kernel
of the map as the set of inverse multipliers that reduce the matrix.

The reduction is the case of `Subgroup.existsUnique_mul_mem_pi` for the entries strictly above the
diagonal, graded by decreasing row index: right multiplication of `y` by a matrix `g` whose strict
upper entries in the rows below row `i` vanish adds the strict upper entries of `g` in row `i` to
those of `y`. Reduction by left multipliers is the case for the opposite group, graded by increasing
column index.

The reduction is the one used for triangular frame coordinates in lsernau/grh-lean
(revision `72fead1`, `New.Filling.existsUnique_mul_unitriangular_mem` and
`New.Filling.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset` in
`grh/src/New/Spanning/Unfolding/ReducedPoints.lean`).
-/

public section

open Matrix

namespace TauCeti.UpperUnitriangularGroup

variable {R m : Type*} [Ring R] [Fintype m] [LinearOrder m]

private theorem upperUnitriangularEntries_one (p : {p : m × m // p.1 < p.2}) :
    upperUnitriangularEntries (1 : upperUnitriangularGroup m R) p = 0 := by
  rw [upperUnitriangularEntries_apply, Subgroup.coe_one, Units.val_one, one_apply_ne p.property.ne]

private theorem upperUnitriangularEntries_transvection_of_ne (p : {p : m × m // p.1 < p.2}) (l : R)
    {q : {p : m × m // p.1 < p.2}} (hq : q ≠ p) :
    upperUnitriangularEntries (transvection p.property l) q = upperUnitriangularEntries 1 q := by
  rw [upperUnitriangularEntries_apply, upperUnitriangularEntries_apply,
    coe_transvection_apply_of_ne _ _ fun h ↦ hq (Subtype.ext (Prod.ext h.1.symm h.2.symm)),
    Subgroup.coe_one, Units.val_one]

/-- If each additive translate by `L` has exactly one representative in `D`, each
upper-unitriangular matrix has a unique right multiplier in `Γ` whose product has every strict
upper entry in `D`. The subgroup `Γ` must have strict upper entries in `L` and contain every
transvection over `L`. -/
theorem existsUnique_forall_upperUnitriangularEntries_mul_mem
    (Γ : Subgroup (upperUnitriangularGroup m R)) (L : AddSubmonoid R) {D : Set R}
    (hD : ∀ r : R, ∃! l : L, r + l ∈ D)
    (htrans : ∀ ⦃i j : m⦄ (hij : i < j) ⦃l : R⦄, l ∈ L → transvection hij l ∈ Γ)
    (hΓ : ∀ (g : Γ) (p : {p : m × m // p.1 < p.2}), upperUnitriangularEntries g.val p ∈ L)
    (x : upperUnitriangularGroup m R) :
    ∃! g : Γ, ∀ p, upperUnitriangularEntries (x * g.val) p ∈ D := by
  let : LocallyFiniteOrder m := Fintype.toLocallyFiniteOrder
  -- Right multiplication by `g` with zero entries below row `i` adds its entries in row `i`.
  have h_transl (g : upperUnitriangularGroup m R) (p : {p : m × m // p.1 < p.2})
      (h_low : ∀ q : {p : m × m // p.1 < p.2}, OrderDual.toDual q.val.1 < OrderDual.toDual p.val.1 →
        upperUnitriangularEntries g q = upperUnitriangularEntries 1 q)
      (y : upperUnitriangularGroup m R) :
      upperUnitriangularEntries (y * g) p =
        upperUnitriangularEntries g p + upperUnitriangularEntries y p := by
    rw [upperUnitriangularEntries_apply, upperUnitriangularEntries_apply,
      upperUnitriangularEntries_apply, mul_apply_of_lt y g p.property, Finset.sum_eq_zero, add_zero,
      add_comm]
    intro k hk
    obtain ⟨hik, hkj⟩ := Finset.mem_Ioo.1 hk
    have h := h_low ⟨(k, p.val.2), hkj⟩ (OrderDual.toDual_lt_toDual.2 hik)
    rw [upperUnitriangularEntries_one, upperUnitriangularEntries_apply] at h
    rw [h, mul_zero]
  simpa only [Set.mem_univ_pi] using Subgroup.existsUnique_mul_mem_pi
    (fun p : {p : m × m // p.1 < p.2} ↦ OrderDual.toDual p.val.1)
    (fun g p ↦ upperUnitriangularEntries g p) Γ
    (fun γ _ hγ ↦ UpperUnitriangularGroup.ext fun i j hij ↦ by
      simpa only [upperUnitriangularEntries_apply] using congrFun hγ ⟨(i, j), hij⟩)
    (fun _ ↦ L) (fun _ ↦ D) (fun _ r ↦ by simpa only [add_comm] using hD r)
    (fun p l hl ↦ ⟨transvection p.property l, htrans p.property hl,
      by rw [upperUnitriangularEntries_apply, coe_transvection_apply_same],
      fun q hq _ ↦ upperUnitriangularEntries_transvection_of_ne p l hq⟩)
    (fun γ hγ p _ ↦ hΓ ⟨γ, hγ⟩ p) (fun γ _ p h_low y ↦ h_transl γ p h_low y) x

/-- If each additive translate by `L` has exactly one representative in `D`, each
upper-unitriangular matrix has a unique left multiplier in `Γ` whose product has every strict
upper entry in `D`. The subgroup `Γ` must have strict upper entries in `L` and contain every
transvection over `L`. -/
theorem existsUnique_forall_upperUnitriangularEntries_coe_mul_mem
    (Γ : Subgroup (upperUnitriangularGroup m R)) (L : AddSubmonoid R) {D : Set R}
    (hD : ∀ r : R, ∃! l : L, r + l ∈ D)
    (htrans : ∀ ⦃i j : m⦄ (hij : i < j) ⦃l : R⦄, l ∈ L → transvection hij l ∈ Γ)
    (hΓ : ∀ (g : Γ) (p : {p : m × m // p.1 < p.2}), upperUnitriangularEntries g.val p ∈ L)
    (x : upperUnitriangularGroup m R) :
    ∃! g : Γ, ∀ p, upperUnitriangularEntries (g.val * x) p ∈ D := by
  let : LocallyFiniteOrder m := Fintype.toLocallyFiniteOrder
  -- Left multiplication by `g` with zero entries before column `j` adds its entries in column `j`.
  have h_transl (g : upperUnitriangularGroup m R) (p : {p : m × m // p.1 < p.2})
      (h_low : ∀ q : {p : m × m // p.1 < p.2}, q.val.2 < p.val.2 →
        upperUnitriangularEntries g q = upperUnitriangularEntries 1 q)
      (y : upperUnitriangularGroup m R) :
      upperUnitriangularEntries (g * y) p =
        upperUnitriangularEntries g p + upperUnitriangularEntries y p := by
    rw [upperUnitriangularEntries_apply, upperUnitriangularEntries_apply,
      upperUnitriangularEntries_apply, mul_apply_of_lt g y p.property, Finset.sum_eq_zero, add_zero]
    intro k hk
    obtain ⟨hik, hkj⟩ := Finset.mem_Ioo.1 hk
    have h := h_low ⟨(p.val.1, k), hik⟩ hkj
    rw [upperUnitriangularEntries_one, upperUnitriangularEntries_apply] at h
    rw [h, zero_mul]
  obtain ⟨g, hg, hgu⟩ := Subgroup.existsUnique_mul_mem_pi
    (fun p : {p : m × m // p.1 < p.2} ↦ p.val.2)
    (fun g p ↦ upperUnitriangularEntries g.unop p) Γ.op
    (fun γ _ hγ ↦ MulOpposite.unop_injective <| UpperUnitriangularGroup.ext fun i j hij ↦ by
      simpa only [upperUnitriangularEntries_apply] using congrFun hγ ⟨(i, j), hij⟩)
    (fun _ ↦ L) (fun _ ↦ D) (fun _ r ↦ by simpa only [add_comm] using hD r)
    (fun p l hl ↦ ⟨.op (transvection p.property l), htrans p.property hl,
      by rw [MulOpposite.unop_op, upperUnitriangularEntries_apply, coe_transvection_apply_same],
      fun q hq _ ↦ upperUnitriangularEntries_transvection_of_ne p l hq⟩)
    (fun γ hγ p _ ↦ hΓ ⟨γ.unop, hγ⟩ p) (fun γ _ p h_low y ↦ h_transl γ.unop p h_low y.unop) (.op x)
  refine ⟨⟨g.val.unop, Subgroup.mem_op.1 g.property⟩, fun p ↦ ?_, fun g' hg' ↦ Subtype.ext ?_⟩
  · simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using hg p (Set.mem_univ p)
  · refine congrArg (fun γ : Γ.op ↦ γ.val.unop) (hgu ⟨.op g', Subgroup.mem_op.2 g'.property⟩ ?_)
    simpa only [Set.mem_univ_pi, MulOpposite.unop_mul, MulOpposite.unop_op] using hg'

/-- Suppose the range of `φ` has strict upper entries in `L` and contains every transvection
with parameter in `L`, and each translate `r + L` has exactly one point in `D`. The multipliers
`g` for which `x * (φ g)⁻¹` has every strict upper entry in `D` form one right coset of the
kernel of `φ`. -/
theorem exists_forall_upperUnitriangularEntries_mul_inv_mem_iff_mul_inv_mem_ker
    {G : Type*} [Group G]
    (φ : G →* upperUnitriangularGroup m R) (L : AddSubmonoid R) {D : Set R}
    (hD : ∀ r : R, ∃! l : L, r + l ∈ D)
    (htrans : ∀ ⦃i j : m⦄ (hij : i < j) ⦃l : R⦄, l ∈ L → transvection hij l ∈ φ.range)
    (hφ : ∀ (g : G) (p : {p : m × m // p.1 < p.2}), upperUnitriangularEntries (φ g) p ∈ L)
    (x : upperUnitriangularGroup m R) :
    ∃ g₀ : G, ∀ g : G, (∀ p, upperUnitriangularEntries (x * (φ g)⁻¹) p ∈ D) ↔
      g * g₀⁻¹ ∈ φ.ker := by
  have hrange (h : φ.range) (p : {p : m × m // p.1 < p.2}) :
      upperUnitriangularEntries h.val p ∈ L := by
    obtain ⟨g, hg⟩ := h.property
    exact hg ▸ hφ g p
  obtain ⟨h, hh, huniq⟩ :=
    existsUnique_forall_upperUnitriangularEntries_mul_mem φ.range L hD htrans hrange x
  obtain ⟨a, ha⟩ := h.property
  refine ⟨a⁻¹, fun g ↦ ?_⟩
  let b : φ.range := ⟨(φ g)⁻¹, ⟨g⁻¹, map_inv φ g⟩⟩
  have he : (∀ p, upperUnitriangularEntries (x * b.val) p ∈ D) ↔ b = h :=
    ⟨huniq b, fun hbh ↦ hbh.symm ▸ hh⟩
  rw [MonoidHom.mem_ker, inv_inv, map_mul, mul_eq_one_iff_inv_eq, ha]
  exact he.trans Subtype.ext_iff

end TauCeti.UpperUnitriangularGroup
