/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.OrbitalSum
import TauCeti.Algebra.BigOperators.Finset.Pairs.Perm
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.NumberTheory.HeckeRing.GLn.Iwasawa
import TauCeti.Data.Set.Infinite
import TauCeti.RingTheory.LocalRing.Card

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

variable {κ : (GL m K ⧸ integralGL O K m) → (GL m K ⧸ integralGL O K m) → ℝ≥0∞}

omit [IsDiscreteValuationRing O] in
/-- **The orbital sum is symmetric.** Let `κ` be a kernel that is invariant under the normalizer of
the group of diagonal matrices. The sum of `κ x (t • x)` over the orbit of the base point under the
upper unitriangular group does not change when the entries of the diagonal matrix `t` are permuted.
The values of `κ` can be in any topological commutative monoid. -/
theorem tsum_kernel_self_diagonal_comp_perm {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {κ : (GL m K ⧸ integralGL O K m) → (GL m K ⧸ integralGL O K m) → M}
    (hκ : ∀ g ∈ Subgroup.normalizer
        ((GeneralLinearGroup.diagonal (n := m) (R := K)).range : Set (GL m K)),
      ∀ x y, κ (g • x) (g • y) = κ x y) (t : m → Kˣ) (σ : Equiv.Perm m) :
    ∑' x : orbit (upperUnitriangularGroup m K) x₀,
        κ x (GeneralLinearGroup.diagonal (t ∘ σ) • (x : _ ⧸ _)) =
      ∑' x : orbit (upperUnitriangularGroup m K) x₀,
        κ x (GeneralLinearGroup.diagonal t • (x : _ ⧸ _)) := by
  have hσ : permutationGL σ ∈ Subgroup.normalizer
      ((GeneralLinearGroup.diagonal (n := m) (R := K)).range : Set (GL m K)) :=
    MonoidHom.mem_normalizer_range_of_surjective _ (σ⁻¹).injective.surjective_comp_right
      fun s ↦ by rw [permutationGL_mul_diagGL, mul_inv_cancel_right, Function.comp_def]
  have key := tsum_smul_of_smul_mem_iff (T := (GeneralLinearGroup.diagonal (R := K)).range)
    (T₀ := integralGL O K m) (s := orbit (upperUnitriangularGroup m K) x₀) (w := permutationGL σ)
    (φ := fun x ↦ κ x (GeneralLinearGroup.diagonal t • x)) (fun x ↦ ?_) ?_ hσ
    (Subgroup.le_normalizer (permutationGL_mem_integralGL σ)) ?_
  · refine Eq.trans (tsum_congr fun x ↦ ?_) key
    rw [smul_smul, diagGL_mul_permutationGL, mul_smul, hκ _ hσ, Function.comp_def]
  · obtain ⟨a, ha⟩ := exists_diagonal_smul_mem_orbit x
    exact ⟨_, ⟨a, rfl⟩, ha⟩
  · rintro x hx _ ⟨a, rfl⟩
    exact diagonal_smul_mem_orbit_iff hx a
  · rintro _ ⟨a, rfl⟩ x
    rw [smul_smul, ← map_mul, mul_comm, map_mul, mul_smul,
      hκ _ (Subgroup.le_normalizer ⟨a, rfl⟩)]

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
    have h := tsum_kernel_upperUnitriangularGroup (fun g _ ↦ hκ g) ht
      (UpperTriangularGroup.diagonalHom t) (UpperTriangularGroup.diag_diagonalHom t)
    rw [UpperTriangularGroup.coe_diagonalHom] at h
    rw [h, ← mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (· * _) (Finset.prod_congr rfl fun p _ ↦ ?_)
    rw [← map_mul]
    congr 1
    push_cast
    field_simp
  rw [h ht]
  refine (h (ht.comp σ.injective)).trans ?_
  rw [tsum_kernel_self_diagonal_comp_perm fun g _ ↦ hκ g]
  exact congrArg (· * _) (prod_filter_lt_comp_perm (fun i j ↦ O.ennAbs (t i - t j)) σ
    fun i j ↦ by simpa using O.ennAbs_neg (t j - t i))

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
  -- `O` has infinitely many units, so multiplying by some of them makes the entries distinct
  have := TauCeti.IsLocalRing.infinite_units (IsDiscreteValuationRing.not_isField O)
  obtain ⟨t', ht', hu⟩ := Set.exists_injective_forall_mem_of_forall_infinite fun i ↦
    Set.infinite_range_of_injective <| (mul_left_injective (t i)).comp <|
      Units.map_injective (f := (algebraMap O K : O →* K)) (FaithfulSMul.algebraMap_injective O K)
  choose u hu using hu
  obtain rfl : (fun i ↦ Units.map (algebraMap O K : O →* K) (u i) * t i) = t' := funext hu
  have habs (i : m) : O.ennAbs ((Units.map (algebraMap O K : O →* K) (u i) * t i : Kˣ) : K) =
      O.ennAbs (t i) := by
    rw [Units.val_mul, map_mul, Units.coe_map, MonoidHom.coe_ofClass, O.algebraMap_apply,
      O.ennAbs_eq_one_iff.2 (u i).isUnit, one_mul]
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
      (fun i ↦ Units.map (algebraMap O K : O →* K) (v i))) x₀, hfix, smul_smul, ← map_mul,
      Pi.mul_def]
  have := prod_ennAbs_mul_tsum_kernel_comp_perm_of_injective hκ ht' σ
  simp only [habs, Function.comp_def] at this
  rwa [hsum t u, hsum (fun i ↦ t (σ i)) fun i ↦ u (σ i)] at this

end HeckeRing.GLn
