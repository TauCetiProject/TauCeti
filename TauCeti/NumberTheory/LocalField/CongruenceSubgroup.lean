/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.SubringCongruence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Principal congruence subgroups of `GL_m` over a valued field

Let `F` be a field with a valuation `v`, for instance a nonarchimedean local field, with ring of
integers `𝒪`. For `a ≠ 0` in `𝒪`, the matrices `g ∈ GL_m(F)` such that `g` and `g⁻¹` are
congruent to `1` modulo `a 𝒪` form the subgroup `TauCeti.subringCongruenceSubgroup m 𝒪 a⁻¹`. For
`a` in the maximal ideal this subgroup `C` has an *Iwahori factorization* `C = (C ∩ N) (C ∩ B⁻)`,
with `N` the upper unitriangular and `B⁻` the lower triangular matrices. The second factor is
contracted by `l ↦ t⁻¹ l t` for `t = diag(t₁, …, t_m)` with `|t₁| ≤ ⋯ ≤ |t_m|`. If `F` has
the topology of a valuative relation, every neighbourhood of `1` contains these subgroups for small
`a`.

`TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Topology` treats the points
of a smooth affine group scheme and one cocharacter. The results here are about matrices.

## Main results

* `TauCeti.mem_subringCongruenceSubgroup_inv_iff`: membership in terms of the valuation of the
  entries.
* `TauCeti.exists_eq_mul_of_mem_subringCongruenceSubgroup`: the Iwahori factorization.
* `TauCeti.inv_diagGL_mul_mul_diagGL_mem_subringCongruenceSubgroup`: the contraction of the
  lower triangular factor.
* `TauCeti.eventually_subringCongruenceSubgroup_subset`: the subgroups are arbitrarily small.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (1995), §1.4.
-/

public section

open Matrix ValuativeRel Topology

namespace TauCeti

section Valuation

variable {m F : Type*} [Fintype m] [Field F] {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀}

/-- For `a ≠ 0` in the ring of integers of a valuation, the congruence subgroup of level `a⁻¹`
consists of the `g` such that `g` and `g⁻¹` are congruent to `1` modulo `a`. -/
theorem mem_subringCongruenceSubgroup_inv_iff [DecidableEq m] {a : F} (ha : a ≠ 0)
    (ha1 : v a ≤ 1) {g : GL m F} :
    g ∈ subringCongruenceSubgroup m v.integer a⁻¹ ↔
      (∀ i j, v ((g : Matrix m m F) i j - (1 : Matrix m m F) i j) ≤ v a) ∧
        ∀ i j, v ((g⁻¹ : GL m F) i j - (1 : Matrix m m F) i j) ≤ v a := by
  have hsmul (x : GL m F) : a⁻¹ • ((x : Matrix m m F) - 1) ∈ v.integer.matrix ↔
      ∀ i j, v ((x : Matrix m m F) i j - (1 : Matrix m m F) i j) ≤ v a := by
    simp only [Subring.mem_matrix, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Valuation.mem_integer_iff, map_mul, map_inv₀]
    exact forall₂_congr fun i j ↦
      inv_mul_le_one₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 ha))
  have hint (x : GL m F) (hx : ∀ i j, v ((x : Matrix m m F) i j - (1 : Matrix m m F) i j)
      ≤ v a) : (x : Matrix m m F) ∈ v.integer.matrix := fun i j ↦ by
    have h1 : (1 : Matrix m m F) i j ∈ v.integer := one_mem (v.integer.matrix (n := m)) i j
    simpa using add_mem ((Valuation.mem_integer_iff ..).2 ((hx i j).trans ha1)) h1
  refine ⟨fun h ↦ ⟨(hsmul g).1 (mem_subringCongruenceSubgroup.1 h).2.2,
    (hsmul g⁻¹).1 (mem_subringCongruenceSubgroup.1 (inv_mem h)).2.2⟩, fun h ↦ ?_⟩
  exact mem_subringCongruenceSubgroup.2 ⟨hint g h.1, hint g⁻¹ h.2, (hsmul g).2 h.1⟩

/-- **The Iwahori factorization.** For `a ≠ 0` in the maximal ideal, every element of the
congruence subgroup of level `a⁻¹` is `u * l` with `u` upper unitriangular and `l` lower triangular,
both in the subgroup. -/
theorem exists_eq_mul_of_mem_subringCongruenceSubgroup [LinearOrder m] {a : F} (ha : a ≠ 0)
    (ha1 : v a < 1) {g : GL m F} (hg : g ∈ subringCongruenceSubgroup m v.integer a⁻¹) :
    ∃ u ∈ upperUnitriangularGroup m F, u ∈ subringCongruenceSubgroup m v.integer a⁻¹ ∧
      ∃ l ∈ subringCongruenceSubgroup m v.integer a⁻¹, (l : Matrix m m F).IsLowerTriangular ∧
        g = u * l := by
  let b : v.integer := ⟨a, ha1.le⟩
  have hb (x : v.integer) : x ∈ Ideal.span {b} ↔ v (x : F) ≤ v a := by
    rw [Ideal.mem_span_singleton]
    exact (Valuation.integer.integers v).dvd_iff_le
  have hI : Ideal.span {b} ≤ Ring.jacobson v.integer := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem]
    exact v.mem_maximalIdeal_iff.2 ha1
  have hmem (x : GL m v.integer) : GeneralLinearGroup.map (algebraMap v.integer F) x ∈
      subringCongruenceSubgroup m v.integer a⁻¹ ↔
        x ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (Ideal.span {b}))).ker := by
    have hent (y : GL m v.integer) (i j : m) :
        ((GeneralLinearGroup.map (algebraMap v.integer F) y : GL m F) : Matrix m m F) i j -
          (1 : Matrix m m F) i j = ((y i j - (1 : Matrix m m v.integer) i j : v.integer) : F) := by
      rw [GeneralLinearGroup.map_apply, Algebra.algebraMap_ofSubsemiring_apply]
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    rw [mem_subringCongruenceSubgroup_inv_iff ha ha1.le, ← map_inv]
    simp only [hent, ← hb]
    rw [← GeneralLinearGroup.mem_ker_map_quotientMk_iff,
      ← GeneralLinearGroup.mem_ker_map_quotientMk_iff, inv_mem_iff, and_self]
  obtain ⟨g', rfl⟩ : g ∈ HeckeRing.GLn.integralGL v.integer F m :=
    have h := mem_subringCongruenceSubgroup.1 hg
    HeckeRing.GLn.mem_integralGL_integer_iff.2
      ⟨Subring.mem_matrix.1 h.1, Subring.mem_matrix.1 h.2.1⟩
  obtain ⟨u, hu, huI, hl⟩ :=
    exists_mem_ker_map_quotientMk_isLowerTriangular_inv_mul hI ((hmem g').1 hg)
  refine ⟨GeneralLinearGroup.map (algebraMap v.integer F) u, ?_, (hmem u).2 huI,
    GeneralLinearGroup.map (algebraMap v.integer F) (u⁻¹ * g'),
    (hmem _).2 (mul_mem (inv_mem huI) ((hmem g').1 hg)), ?_, ?_⟩
  · simpa only [UpperUnitriangularGroup.coe_map] using
      (UpperUnitriangularGroup.map (algebraMap v.integer F) ⟨u, hu⟩).property
  · exact Matrix.BlockTriangular.map (algebraMap v.integer F) hl
  · rw [← map_mul, mul_inv_cancel_left]

/-- Conjugation by `t⁻¹`, for `t = diag(t₁, …, t_m)` with `|t₁| ≤ ⋯ ≤ |t_m|`, maps the lower
triangular matrices in a congruence subgroup into this subgroup. -/
theorem inv_diagGL_mul_mul_diagGL_mem_subringCongruenceSubgroup [LinearOrder m] {c : F}
    {l : GL m F} (hl : l ∈ subringCongruenceSubgroup m v.integer c)
    (hlow : (l : Matrix m m F).IsLowerTriangular) {t : m → Fˣ}
    (ht : Monotone fun i ↦ v (t i : F)) :
    (GeneralLinearGroup.diagonal t)⁻¹ * l * GeneralLinearGroup.diagonal t ∈
      subringCongruenceSubgroup m v.integer c := by
  -- Conjugation by `t⁻¹` maps lower triangular matrices over `v.integer` to such matrices.
  have key {M : Matrix m m F} (hM : M.IsLowerTriangular) (h : M ∈ v.integer.matrix) :
      ((GeneralLinearGroup.diagonal t)⁻¹ : GL m F) * M * GeneralLinearGroup.diagonal t ∈
        v.integer.matrix := fun i j ↦ by
    rw [← map_inv, GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.coe_diagonal_apply,
      mul_diagonal, diagonal_mul]
    rcases lt_or_ge i j with hij | hji
    · rw [hM hij, mul_zero, zero_mul]
      exact zero_mem v.integer
    · refine (Valuation.mem_integer_iff ..).2 ?_
      rw [mul_right_comm, map_mul]
      refine mul_le_one ?_ ((Valuation.mem_integer_iff ..).1 (h i j))
      rw [Pi.inv_apply, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      exact inv_mul_le_one₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 (t i).ne_zero)) |>.2
        (ht hji)
  rw [mem_subringCongruenceSubgroup] at hl ⊢
  refine ⟨by simpa only [Units.val_mul] using key hlow hl.1, ?_, ?_⟩
  · have hinv : ((GeneralLinearGroup.diagonal t)⁻¹ * l * GeneralLinearGroup.diagonal t)⁻¹ =
        (GeneralLinearGroup.diagonal t)⁻¹ * l⁻¹ * GeneralLinearGroup.diagonal t := by group
    rw [hinv]
    simpa only [Units.val_mul] using key (M := (l⁻¹ : GL m F)) (by simpa using hlow.inv) hl.2.1
  · have hsub : c • ((((GeneralLinearGroup.diagonal t)⁻¹ * l * GeneralLinearGroup.diagonal t :
        GL m F) : Matrix m m F) - 1) = ((GeneralLinearGroup.diagonal t)⁻¹ : GL m F) *
          (c • ((l : Matrix m m F) - 1)) * GeneralLinearGroup.diagonal t := by
      simp only [Units.val_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one,
        Units.inv_mul]
    rw [hsub]
    refine key (fun i j hij ↦ ?_) hl.2.2
    rw [Matrix.smul_apply, (hlow.sub blockTriangular_one) hij, smul_zero]

end Valuation

/-- Every neighbourhood of `1` in `GL_m(F)`, for a field `F` with a valuative topology, for instance
a nonarchimedean local field, contains the congruence subgroups of level `a⁻¹` for all sufficiently
small `a ≠ 0`. -/
theorem eventually_subringCongruenceSubgroup_subset {m F : Type*} [Fintype m] [DecidableEq m]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsValuativeTopology F]
    {U : Set (GL m F)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ a in 𝓝[≠] (0 : F), (subringCongruenceSubgroup m 𝒪[F] a⁻¹ : Set (GL m F)) ⊆ U := by
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  obtain ⟨γ, hγ⟩ := exists_forall_valuation_sub_one_lt_mem_of_mem_nhds_one hU
  have h : ∀ᶠ a : F in 𝓝[≠] 0, valuation F a < min (γ : ValueGroupWithZero F) 1 :=
    mem_nhdsWithin_of_mem_nhds <| (IsValuativeTopology.mem_nhds_zero_iff _).2
      ⟨Units.mk0 _ (lt_min γ.zero_lt one_pos).ne', fun _ h ↦ h⟩
  filter_upwards [h, self_mem_nhdsWithin] with a ha ha0 g hg
  obtain ⟨haγ, ha1⟩ := lt_min_iff.1 ha
  obtain ⟨h₁, h₂⟩ := (mem_subringCongruenceSubgroup_inv_iff ha0 ha1.le).1 hg
  exact hγ g (fun i j ↦ (h₁ i j).trans_lt haγ) fun i j ↦ (h₂ i j).trans_lt haγ

end TauCeti
