/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.OrbitalSum
import Mathlib.Combinatorics.Hall.Basic
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Weyl invariance of the constant terms of a kernel on `GL_m(K) ⧸ GL_m(O)`

Let `O` be a valuation subring of a field `K` that is a discrete valuation ring with finite residue
field, let `κ` be a `GL_m(K)`-invariant kernel on `GL_m(K) ⧸ GL_m(O)` with values in `ℝ≥0∞`, and let
`x₀` be the base point and `N` the upper unitriangular group. This file proves that the *constant
term* `S(t) = ∑ κ(x₀, t x)`, the sum over `x ∈ N x₀`, satisfies

`∏_{i < j} |t_{σ i}| · S(t ∘ σ) = ∏_{i < j} |t_i| · S(t)`

for all diagonal matrices `t` and all permutations `σ`.

The proof has three steps. Suppose first that the entries of `t` are distinct.

* By `HeckeRing.GLn.tsum_kernel_upperUnitriangularGroup`, the right-hand side is
  `∏_{i < j} |t_i - t_j|` times the orbital sum `∑ κ(x, t x)` over `x ∈ N x₀`.
* The first factor is symmetric in the entries of `t`. The orbital sum is symmetric too: by the
  Iwasawa decomposition `N x₀` meets every orbit of the group of diagonal matrices, in an orbit of
  the diagonal matrices over `O`, and the permutation matrices normalize both groups.
* The constant term depends only on `t` modulo the diagonal matrices over `O`, and `t` can be
  changed by such a matrix to have distinct entries.

## Main results

* `HeckeRing.GLn.tsum_kernel_self_diagonal_comp_perm`: the orbital sum is symmetric.
* `HeckeRing.GLn.prod_ennAbs_mul_tsum_kernel_comp_perm`: the twisted symmetry of the constant term.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*,
  Publ. Math. IHÉS 18 (1963).
* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §4.2.
-/

public section

open Matrix MulAction TauCeti IsLocalRing
open scoped ENNReal

namespace HeckeRing.GLn

variable {m K : Type*} [Fintype m] [LinearOrder m] [Field K] {O : ValuationSubring K}
  [IsDiscreteValuationRing O]

local notation "x₀" => (QuotientGroup.mk (1 : GL m K) : GL m K ⧸ integralGL O K m)

omit [IsDiscreteValuationRing O] in
/-- Diagonal matrices with entries in `Oˣ` lie in `GL_m(O)`. -/
private theorem diagonal_unitsMap_mem_integralGL (u : m → Oˣ) :
    GeneralLinearGroup.diagonal (fun i ↦ Units.map (algebraMap O K : O →* K) (u i)) ∈
      integralGL O K m :=
  ⟨GeneralLinearGroup.diagonal u, map_diagGL _ u⟩

omit [IsDiscreteValuationRing O] in
/-- By the Iwasawa decomposition, every point can be moved into the `N`-orbit of the base point by a
diagonal matrix. -/
private theorem exists_diagonal_smul_mem_orbit (x : GL m K ⧸ integralGL O K m) :
    ∃ t : m → Kˣ, GeneralLinearGroup.diagonal t • x ∈
      orbit (upperUnitriangularGroup m K) x₀ := by
  induction x using QuotientGroup.induction_on with | _ g
  obtain ⟨u, hu, t, σ, k, hk, rfl⟩ := exists_eq_mul_diagGL_mul_permutationGL_mul O g
  refine ⟨t⁻¹, ⟨_, (Subgroup.mem_normalizer_iff''.1
    (UpperTriangularGroup.le_normalizer_upperUnitriangularGroup m K
      (diagGL_mem_upperTriangularGroup t)) u).1 hu⟩, ?_⟩
  rw [map_inv]
  simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  refine QuotientGroup.eq.2 ?_
  simpa [mul_assoc] using
    mul_mem (permutationGL_mem_integralGL (R := O) σ) (Subgroup.map_le_range _ _ hk)

omit [IsDiscreteValuationRing O] in
/-- A diagonal matrix maps a point of the `N`-orbit of the base point into this orbit exactly when
it is in `GL_m(O)`. -/
private theorem diagonal_smul_mem_orbit_iff {x : GL m K ⧸ integralGL O K m}
    (hx : x ∈ orbit (upperUnitriangularGroup m K) x₀) (t : m → Kˣ) :
    GeneralLinearGroup.diagonal t • x ∈ orbit (upperUnitriangularGroup m K) x₀ ↔
      GeneralLinearGroup.diagonal t ∈ integralGL O K m := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := hx
  have hd := diagGL_mem_upperTriangularGroup t
  constructor
  · rintro ⟨⟨v, hv⟩, hvu⟩
    have hle := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup (m := m)
      (R := K)
    -- `g` is an integral upper triangular matrix with diagonal `t`
    let g : upperTriangularGroup m K := ⟨v, hle hv⟩⁻¹ * ⟨_, hd⟩ * ⟨u, hle hu⟩
    have hg : (g : GL m K) ∈ integralGL O K m := by
      simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at hvu
      simpa [g, mul_assoc] using QuotientGroup.eq.1 hvu
    have hdiag : UpperTriangularGroup.diag g = t := by
      rw [map_mul, map_mul, map_inv,
        (UpperTriangularGroup.diag_eq_one_iff (g := ⟨v, hle hv⟩)).2 hv,
        (UpperTriangularGroup.diag_eq_one_iff (g := ⟨u, hle hu⟩)).2 hu, inv_one, one_mul, mul_one]
      refine Eq.trans (congrArg _ (Subtype.ext ?_)) (UpperTriangularGroup.diag_diagonalHom _)
      exact (UpperTriangularGroup.coe_diagonalHom _).symm
    rw [integralGL, O.map_algebraMap_eq_map_subtype] at hg ⊢
    have hg' := (GeneralLinearGroup.mem_range_map_subtype_iff O.toSubring).1 hg
    have hentry (s : m → Kˣ) (hs : ∀ i, (s i : K) ∈ O.toSubring) (i j : m) :
        (GeneralLinearGroup.diagonal s : Matrix m m K) i j ∈ O.toSubring := by
      rw [GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply]
      split_ifs
      exacts [hs i, zero_mem _]
    refine (GeneralLinearGroup.mem_range_map_subtype_iff O.toSubring).2
      ⟨hentry t fun i ↦ ?_, map_inv GeneralLinearGroup.diagonal t ▸ hentry t⁻¹ fun i ↦ ?_⟩
    · rw [← hdiag, UpperTriangularGroup.diag_apply_val]
      exact hg'.1 i i
    · rw [← hdiag, ← map_inv, UpperTriangularGroup.diag_apply_val, Subgroup.coe_inv]
      exact hg'.2 i i
  · intro ht
    refine ⟨⟨_, (Subgroup.mem_normalizer_iff.1
      (UpperTriangularGroup.le_normalizer_upperUnitriangularGroup m K hd) u).1 hu⟩, ?_⟩
    simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    refine QuotientGroup.eq.2 ?_
    simpa [mul_assoc] using ht

variable {κ : (GL m K ⧸ integralGL O K m) → (GL m K ⧸ integralGL O K m) → ℝ≥0∞}

omit [IsDiscreteValuationRing O] in
/-- **The orbital sum is symmetric.** For an invariant kernel `κ`, the sum of `κ x (t • x)` over the
orbit of the base point under the upper unitriangular group does not change when the entries of the
diagonal matrix `t` are permuted. -/
theorem tsum_kernel_self_diagonal_comp_perm
    (hκ : ∀ (g : GL m K) x y, κ (g • x) (g • y) = κ x y) (t : m → Kˣ) (σ : Equiv.Perm m) :
    ∑' x : orbit (upperUnitriangularGroup m K) x₀,
        κ x (GeneralLinearGroup.diagonal (t ∘ σ) • (x : _ ⧸ _)) =
      ∑' x : orbit (upperUnitriangularGroup m K) x₀,
        κ x (GeneralLinearGroup.diagonal t • (x : _ ⧸ _)) := by
  have key := tsum_smul_of_smul_mem_iff (T := (GeneralLinearGroup.diagonal (R := K)).range)
    (T₀ := integralGL O K m) (s := orbit (upperUnitriangularGroup m K) x₀) (w := permutationGL σ)
    (φ := fun x ↦ κ x (GeneralLinearGroup.diagonal t • x)) ?_ (fun x ↦ ?_) ?_
    (MonoidHom.mem_normalizer_range_of_surjective _ (σ⁻¹).injective.surjective_comp_right
      fun s ↦ by rw [permutationGL_mul_diagGL, mul_inv_cancel_right, Function.comp_def])
    (Subgroup.le_normalizer (permutationGL_mem_integralGL σ)) ?_
  · refine Eq.trans (tsum_congr fun x ↦ ?_) key
    rw [smul_smul, diagGL_mul_permutationGL, mul_smul, hκ, Function.comp_def]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  · obtain ⟨a, ha⟩ := exists_diagonal_smul_mem_orbit x
    exact ⟨_, ⟨a, rfl⟩, ha⟩
  · rintro x hx _ ⟨a, rfl⟩
    exact diagonal_smul_mem_orbit_iff hx a
  · rintro _ ⟨a, rfl⟩ x
    rw [smul_smul, ← map_mul, mul_comm, map_mul, mul_smul, hκ]

variable [Finite (ResidueField O)]

/-- The twisted symmetry of the constant term at a diagonal matrix with distinct entries. -/
private theorem prod_ennAbs_mul_tsum_kernel_comp_perm_of_injective
    (hκ : ∀ (g : GL m K) x y, κ (g • x) (g • y) = κ x y) {t : m → Kˣ}
    (ht : Function.Injective t) (σ : Equiv.Perm m) :
    (∏ p : m × m with p.1 < p.2, O.ennAbs (t (σ p.1))) *
        ∑' x : orbit (upperUnitriangularGroup m K) x₀,
          κ x₀ (GeneralLinearGroup.diagonal (t ∘ σ) • (x : _ ⧸ _)) =
      (∏ p : m × m with p.1 < p.2, O.ennAbs (t p.1)) *
        ∑' x : orbit (upperUnitriangularGroup m K) x₀,
          κ x₀ (GeneralLinearGroup.diagonal t • (x : _ ⧸ _)) := by
  have h {t : m → Kˣ} (ht : Function.Injective t) :
      (∏ p : m × m with p.1 < p.2, O.ennAbs (t p.1)) *
        ∑' x : orbit (upperUnitriangularGroup m K) x₀,
          κ x₀ (GeneralLinearGroup.diagonal t • (x : _ ⧸ _)) =
      (∏ p : m × m with p.1 < p.2, O.ennAbs (t p.1 - t p.2)) *
        ∑' x : orbit (upperUnitriangularGroup m K) x₀,
          κ x (GeneralLinearGroup.diagonal t • (x : _ ⧸ _)) := by
    have h := tsum_kernel_upperUnitriangularGroup hκ ht (UpperTriangularGroup.diagonalHom t)
      (UpperTriangularGroup.diag_diagonalHom t)
    rw [UpperTriangularGroup.coe_diagonalHom] at h
    rw [h, ← mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (· * _) (Finset.prod_congr rfl fun p _ ↦ ?_)
    rw [← map_mul]
    congr 1
    push_cast
    field_simp
  rw [h ht]
  refine (h (ht.comp σ.injective)).trans ?_
  rw [tsum_kernel_self_diagonal_comp_perm hκ]
  let _ : LocallyFiniteOrderTop m :=
    .ofIci m (fun a ↦ Finset.univ.filter (a ≤ ·)) fun _ _ ↦ by simp
  have hpairs (F : m → m → ℝ≥0∞) :
      ∏ p : m × m with p.1 < p.2, F p.1 p.2 = ∏ i, ∏ j ∈ Finset.Ioi i, F i j :=
    Finset.prod_finset_product' _ _ _ fun p ↦ by simp
  refine congrArg (· * _) ((hpairs fun i j ↦ O.ennAbs (t (σ i) - t (σ j))).trans (Eq.trans ?_
    (hpairs fun i j ↦ O.ennAbs (t i - t j)).symm))
  exact prod_prod_Ioi_comp_perm (fun i j ↦ O.ennAbs (t i - t j)) σ
    fun i j ↦ by simpa using O.ennAbs_neg (t j - t i)

omit [Fintype m] [LinearOrder m] [Finite (ResidueField O)] in
/-- Finitely many elements of `Kˣ` become distinct after multiplying them by suitable units of `O`.
-/
private theorem exists_injective_mul_unitsMap [Finite m] (t : m → Kˣ) :
    ∃ u : m → Oˣ, Function.Injective fun i ↦ Units.map (algebraMap O K : O →* K) (u i) * t i := by
  classical
  have := Fintype.ofFinite m
  have : Infinite Oˣ := by
    have := (IsLocalRing.infinite_maximalIdeal (IsDiscreteValuationRing.not_isField O)).to_subtype
    refine Infinite.of_injective (fun x : IsLocalRing.maximalIdeal O ↦
      (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (x : O) x.property).unit) fun x y h ↦ ?_
    simpa [Units.ext_iff] using h
  -- by Hall's theorem it is enough to choose `u i` in a set with as many elements as `m`
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq Oˣ (Fintype.card m)
  let T' (i : m) : Finset Kˣ := T.map ⟨fun v ↦ Units.map (algebraMap O K : O →* K) v * t i,
    (mul_left_injective _).comp (Units.map_injective Subtype.val_injective)⟩
  obtain ⟨g, hg, hgT⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T').1 fun s ↦ by
    obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
    · simp
    · calc
        s.card ≤ (T' i).card := by simpa [T', hT] using s.card_le_univ
        _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem T' hi)
  choose u hu using fun i ↦ Finset.mem_map.1 (hgT i)
  refine ⟨u, ?_⟩
  convert hg with i
  exact (hu i).2

/-- **Twisted Weyl invariance of constant terms.** Let `κ` be an invariant kernel on
`GL_m(K) ⧸ GL_m(O)` and `S(t)` the sum of `κ x₀ (t • x)` over the orbit of the base point `x₀` under
the upper unitriangular group. Then `∏_{i < j} |t i| * S(t)` does not change when the entries of the
diagonal matrix `t` are permuted. -/
theorem prod_ennAbs_mul_tsum_kernel_comp_perm
    (hκ : ∀ (g : GL m K) x y, κ (g • x) (g • y) = κ x y) (t : m → Kˣ) (σ : Equiv.Perm m) :
    (∏ p : m × m with p.1 < p.2, O.ennAbs (t (σ p.1))) *
        ∑' x : orbit (upperUnitriangularGroup m K) x₀,
          κ x₀ (GeneralLinearGroup.diagonal (t ∘ σ) • (x : _ ⧸ _)) =
      (∏ p : m × m with p.1 < p.2, O.ennAbs (t p.1)) *
        ∑' x : orbit (upperUnitriangularGroup m K) x₀,
          κ x₀ (GeneralLinearGroup.diagonal t • (x : _ ⧸ _)) := by
  obtain ⟨u, hu⟩ := exists_injective_mul_unitsMap (O := O) t
  have habs (i : m) : O.ennAbs ((Units.map (algebraMap O K : O →* K) (u i) * t i : Kˣ) : K) =
      O.ennAbs (t i) := by
    rw [Units.val_mul, map_mul]
    exact (congrArg (· * _) (O.ennAbs_eq_one_of_isUnit (u i).isUnit)).trans (one_mul _)
  have hsum (s : m → Kˣ) (v : m → Oˣ) : ∑' x : orbit (upperUnitriangularGroup m K) x₀,
        κ x₀ (GeneralLinearGroup.diagonal
          (fun i ↦ Units.map (algebraMap O K : O →* K) (v i) * s i) • (x : _ ⧸ _)) =
      ∑' x : orbit (upperUnitriangularGroup m K) x₀,
        κ x₀ (GeneralLinearGroup.diagonal s • (x : _ ⧸ _)) := by
    refine (tsum_congr fun x ↦ ?_).symm
    have hfix : GeneralLinearGroup.diagonal
        (fun i ↦ Units.map (algebraMap O K : O →* K) (v i)) • x₀ = x₀ := by
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa only [smul_eq_mul, mul_one] using inv_mem (diagonal_unitsMap_mem_integralGL v)
    rw [← hκ (GeneralLinearGroup.diagonal
      (fun i ↦ Units.map (algebraMap O K : O →* K) (v i))) x₀, hfix, smul_smul, ← map_mul]
    rfl
  have := prod_ennAbs_mul_tsum_kernel_comp_perm_of_injective hκ hu σ
  simp only [habs, Function.comp_def] at this
  rwa [hsum t u, hsum (fun i ↦ t (σ i)) fun i ↦ u (σ i)] at this

end HeckeRing.GLn
