/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection

/-!
# Reduction of upper-unitriangular matrices

Suppose a subgroup of upper-unitriangular matrices has entries above the diagonal in an additive
submonoid `L` and contains all transvections with parameters in `L`. A choice of additive residue
representatives for `L` then reduces each matrix by a unique right multiplier in the subgroup.
For a group mapping into the upper-unitriangular group, this gives one right coset of the kernel
of the map as the set of inverse multipliers that reduce the matrix.

The reduction is the one used for triangular frame coordinates in lsernau/grh-lean
(revision `72fead1`, `New.Filling.existsUnique_mul_unitriangular_mem` and
`New.Filling.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset` in
`grh/src/New/Spanning/Unfolding/ReducedPoints.lean`).
-/

public section

open Matrix

namespace TauCeti.UpperUnitriangularGroup

variable {R m : Type*} [Ring R] [Fintype m] [LinearOrder m]

/-- Some element `g` of `Γ` puts the given strict upper entries of `x * g` in `D`. -/
private theorem exists_mul_entries_mem (Γ : Subgroup (upperUnitriangularGroup m R))
    (L : AddSubmonoid R) {D : Set R}
    (hD : ∀ r : R, ∃ l : L, r + l ∈ D)
    (htrans : ∀ ⦃i j : m⦄ (hij : i < j) ⦃l : R⦄, l ∈ L → transvection hij l ∈ Γ)
    (x : upperUnitriangularGroup m R) (s : Finset {p : m × m // p.1 < p.2}) :
    ∃ g : Γ, ∀ p ∈ s, upperUnitriangularEntries (x * g.val) p ∈ D := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun q ↦ q.val.1) hs
      obtain ⟨g, hg⟩ := ih (s.erase p) (Finset.erase_ssubset hp)
      obtain ⟨l, hl⟩ := hD (upperUnitriangularEntries (x * g.val) p)
      let t := transvection p.property (l : R)
      refine ⟨⟨g.val * t, Γ.mul_mem g.property (htrans p.property l.property)⟩, ?_⟩
      intro q hq
      -- The correction only affects the chosen column, and only on or above the chosen row.
      rw [← mul_assoc, upperUnitriangularEntries_apply, coe_mul_transvection_apply]
      by_cases he : q = p
      · subst q
        simpa only [upperUnitriangularEntries_apply, ite_true, apply_diag, one_mul] using hl
      · have hq' := hg q (Finset.mem_erase.mpr ⟨he, hq⟩)
        rw [upperUnitriangularEntries_apply] at hq'
        split_ifs with hj
        · have hi : p.val.1 < q.val.1 := lt_of_le_of_ne (hmin q hq) fun hi ↦
            he (Subtype.ext (Prod.ext hi.symm hj))
          simpa only [(isUpperTriangular (x * g.val)) hi, zero_mul, add_zero] using hq'
        · simpa only [add_zero] using hq'
    · exact ⟨1, fun p hp ↦ (hs ⟨p, hp⟩).elim⟩

/-- A multiplier in `Γ` taking one reduced matrix to another is the identity. -/
private theorem eq_one_of_mul_entries_mem
    (Γ : Subgroup (upperUnitriangularGroup m R)) (L : AddSubmonoid R) {D : Set R}
    (hD : ∀ r : R, ∃! l : L, r + l ∈ D)
    (hΓ : ∀ (g : Γ) (p : {p : m × m // p.1 < p.2}), upperUnitriangularEntries g.val p ∈ L)
    {x : upperUnitriangularGroup m R} {g : Γ}
    (hx : ∀ p, upperUnitriangularEntries x p ∈ D)
    (hxg : ∀ p, upperUnitriangularEntries (x * g.val) p ∈ D) : g.val = 1 := by
  let : LocallyFiniteOrder m := Fintype.toLocallyFiniteOrder
  apply UpperUnitriangularGroup.ext
  intro i j hij
  rw [Subgroup.coe_one, Units.val_one, one_apply_ne hij.ne]
  refine (wellFounded_gt (α := m)).induction
    (C := fun i ↦ i < j → (g.val : GL m R) i j = 0) i ?_ hij
  intro i ih hij
  have hsum : ∑ k ∈ Finset.Ioo i j, (x : GL m R) i k * (g.val : GL m R) k j = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨hik, hkj⟩ := Finset.mem_Ioo.mp hk
    rw [ih k hik hkj, mul_zero]
  let p : {p : m × m // p.1 < p.2} := ⟨(i, j), hij⟩
  have hmul := mul_apply_of_lt x g.val hij
  rw [hsum, add_zero] at hmul
  have htranslate : upperUnitriangularEntries x p + upperUnitriangularEntries g.val p ∈ D := by
    simpa only [upperUnitriangularEntries_apply, p, ← hmul] using hxg p
  have hzero : upperUnitriangularEntries x p + ((0 : L) : R) ∈ D := by simpa using hx p
  simpa only [upperUnitriangularEntries_apply, p, AddSubmonoid.coe_zero] using
    congrArg Subtype.val ((hD (upperUnitriangularEntries x p)).unique
      (y₁ := ⟨upperUnitriangularEntries g.val p, hΓ g p⟩) (y₂ := 0) htranslate hzero)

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
  obtain ⟨g, hg⟩ := exists_mul_entries_mem Γ L (fun r ↦ (hD r).exists) htrans x Finset.univ
  refine ⟨g, fun p ↦ hg p (Finset.mem_univ p), ?_⟩
  intro h hh
  have hmul : (x * g.val) * (g⁻¹ * h : Γ).val = x * h.val := by
    simp [mul_assoc]
  have he := eq_one_of_mul_entries_mem Γ L hD hΓ (g := g⁻¹ * h)
    (fun p ↦ hg p (Finset.mem_univ p)) (by rwa [← hmul] at hh)
  exact (inv_mul_eq_one.mp (Subtype.ext he)).symm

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
