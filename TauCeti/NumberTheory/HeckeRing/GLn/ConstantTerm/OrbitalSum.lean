/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Orbit.OrbitalSum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RootIdeal
public import TauCeti.RingTheory.DiscreteValuationRing.CosetSum
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Constant terms and orbital sums on `GL_m(K) ⧸ GL_m(O)`

Let `O` be a valuation subring of a field `K` that is a discrete valuation ring with finite residue
field. Let `N` be the upper unitriangular group, let `κ` be an `N`-invariant kernel on
`GL_m(K) ⧸ GL_m(O)` with values in `ℝ≥0∞`, and write `x₀` for the base point. For an upper
triangular matrix `b` whose diagonal entries `t i` are distinct, this file proves

`∑ κ(x₀, b x) = ∏_{i < j} |1 - t_i⁻¹ t_j| · ∑ κ(x, b x)`, both sums over `x ∈ N x₀`.

This is the discrete form of the change of variables `n ↦ b⁻¹ n⁻¹ b n` on `N`, whose Jacobian is the
product. The proof removes one positive root at a time, and only uses the scaling of sums over
`K ⧸ O`. So no measure or topology on the group is needed.

## Main results

* `HeckeRing.GLn.tsum_kernel_rootIdealGroup`: the comparison for the subgroup of `N` attached to an
  ideal of positive roots.
* `HeckeRing.GLn.tsum_kernel_upperUnitriangularGroup`: the comparison for `N`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*,
  Publ. Math. IHÉS 18 (1963).
* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §4.2.
-/

public section
open Matrix HeckeRing.GLn MulAction TauCeti IsLocalRing TauCeti.IsDiscreteValuationRing
open scoped ENNReal

namespace HeckeRing.GLn

variable {m K : Type*} [Fintype m] [LinearOrder m] [Field K] {O : ValuationSubring K}
  [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  {κ : (GL m K ⧸ integralGL O K m) → (GL m K ⧸ integralGL O K m) → ℝ≥0∞}

local notation "x₀" => (QuotientGroup.mk (1 : GL m K) : GL m K ⧸ integralGL O K m)

omit [IsDiscreteValuationRing O] [Finite (ResidueField O)] in
/-- For a minimal element `p` of a set `S` of positive roots, the transvection `1 + c E_p` keeps the
base point in its orbit under `rootIdealGroup K (S \ {p})` exactly when `c ∈ O`. -/
private theorem transvectionUnit_smul_mem_orbit_iff {S : Set (m × m)} {p : m × m} (hlt : p.1 < p.2)
    (hp : ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → q = p) {c : K} :
    transvectionUnit hlt.ne c • x₀ ∈ orbit (rootIdealGroup K (S \ {p})) x₀ ↔
      c ∈ O.toSubring.toAddSubgroup := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨⟨v, hv⟩, hvc⟩
    simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at hvc
    have hmem : v⁻¹ * transvectionUnit hlt.ne c ∈ integralGL O K m := QuotientGroup.eq.1 hvc
    have hv' := apply_eq_zero_of_mem_rootIdealGroup_sdiff_singleton hlt hp (inv_mem hv)
    have hvN := UpperUnitriangularGroup.mem_iff.1
      (rootIdealGroup_le_upperUnitriangularGroup (inv_mem hv))
    have := (O.mem_range_map_algebraMap_iff_forall_apply_mem.1 hmem).1 p.1 p.2
    rwa [coe_mul_transvectionUnit_apply, ite_eq_left rfl, hv', hvN.apply_diag, zero_add,
      one_mul] at this
  · have hfix : transvectionUnit hlt.ne c • x₀ = x₀ := by
      rw [← mem_stabilizer_iff, stabilizer_quotient]
      simpa only [O.algebraMap_apply] using
        transvectionUnit_algebraMap_mem_integralGL (K := K) hlt.ne (⟨c, hc⟩ : O)
    exact hfix.symm ▸ mem_orbit_self _

/-- **Constant terms and orbital sums over a root subgroup.** Let `S` be an ideal of positive roots
and `b` an upper triangular matrix with diagonal `t`, such that `t₁ ≠ t₂` for each `p ∈ S`, where
`t₁` and `t₂` are the entries of `t` at the row and the column of `p`. If `κ` is invariant under
`rootIdealGroup K S`, then the sum of `κ x₀ (b • x)` over the orbit of the base point under this
group is `∏_{p ∈ S} |1 - t₁⁻¹ t₂|` times the sum of `κ x (b • x)`. -/
theorem tsum_kernel_rootIdealGroup {t : m → Kˣ} (S : Finset (m × m))
    (hκ : ∀ g ∈ rootIdealGroup K (S : Set (m × m)), ∀ x y, κ (g • x) (g • y) = κ x y)
    (ht : ∀ p ∈ S, t p.1 ≠ t p.2)
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S) (b : upperTriangularGroup m K)
    (hb : UpperTriangularGroup.diag b = t) :
    ∑' x : orbit (rootIdealGroup K (S : Set (m × m))) x₀, κ x₀ ((b : GL m K) • (x : _ ⧸ _)) =
      (∏ p ∈ S, ennAbs O K (1 - ((t p.1)⁻¹ * t p.2 : Kˣ))) *
        ∑' x : orbit (rootIdealGroup K (S : Set (m × m))) x₀, κ x ((b : GL m K) • (x : _ ⧸ _)) := by
  classical
  induction S using Finset.strongInduction generalizing b with | _ S ih
  obtain rfl | hne := S.eq_empty_or_nonempty
  · rw [Finset.coe_empty, rootIdealGroup_empty, Finset.prod_empty, one_mul]
    refine tsum_congr fun ⟨x, hx⟩ ↦ ?_
    obtain ⟨⟨g, hg⟩, rfl⟩ := hx
    obtain rfl := Subgroup.mem_bot.1 hg
    simp
  -- choose a minimal pair of `S`
  obtain ⟨p, hpS, hpmin⟩ : ∃ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → q = p := by
    obtain ⟨p, hp⟩ := S.exists_minimalFor (fun p ↦ (OrderDual.toDual p.1, p.2)) hne
    exact ⟨p, hp.1, fun q hq h1 h2 ↦ by
      have := hp.2 hq (Prod.mk_le_mk.2 ⟨OrderDual.toDual_le_toDual.2 h1, h2⟩)
      simp only [Prod.mk_le_mk, OrderDual.toDual_le_toDual] at this
      exact Prod.ext (le_antisymm this.1 h1) (le_antisymm h2 this.2)⟩
  -- `p` is above the diagonal, since otherwise `S` would contain a diagonal position
  have hpl : p.1 < p.2 := lt_of_not_ge fun h ↦ ht _ (hS p hpS p.1 p.1 le_rfl h) rfl
  have ha : (1 - ((t p.1)⁻¹ * t p.2 : Kˣ) : K) ≠ 0 := by
    rw [sub_ne_zero, ← Units.val_one, Units.val_injective.ne_iff, ne_comm, Ne, inv_mul_eq_one]
    exact ht p hpS
  rw [← Finset.mul_prod_erase S _ hpS]
  have hB (c : K) : transvectionUnit hpl.ne c ∈ upperTriangularGroup m K :=
    transvectionUnit_mem_upperTriangularGroup hpl c
  refine tsum_kernel_smul_eq_mul_tsum_kernel_self_smul_of_mem_normalizer
    (V := rootIdealGroup K ((S : Set (m × m)) \ {p})) (s := transvectionHom hpl.ne)
    (Q₀ := O.toSubring.toAddSubgroup) (φ := fun c ↦ (1 - ((t p.1)⁻¹ * t p.2 : Kˣ)) * c)
    ?_ ?_ ?_ ?_ ?_ (fun f hf hf' ↦ O.tsum_quotient_out_eq_ennAbs_mul ha hf hf') ?_ <;>
    simp only [transvectionHom_apply, toAdd_ofAdd]
  · exact fun c ↦ hκ _ (transvectionUnit_mem_rootIdealGroup hpl hpS c)
  · exact fun g ↦ mem_rootIdealGroup_iff_exists_eq_transvectionUnit_mul hpl hpS hS
  · exact fun c ↦ upperTriangularGroup_le_normalizer_rootIdealGroup (hB c)
  · exact fun c ↦ transvectionUnit_smul_mem_orbit_iff hpl hpmin
  · intro c
    subst hb
    exact exists_transvectionUnit_inv_mul_mul_eq hpl hpS hS b c
  · intro c
    rw [← Finset.coe_erase]
    have := ih (S.erase p) (Finset.erase_ssubset hpS)
      (fun g hg ↦ hκ g (rootIdealGroup_mono (Finset.coe_subset.2 (S.erase_subset p)) hg))
      (fun q hq ↦ ht q (Finset.mem_of_mem_erase hq)) (fun q hq i j hi hj ↦ ?_)
      ((⟨_, hB c⟩ : upperTriangularGroup m K)⁻¹ * b * ⟨_, hB c⟩) ?_
    · simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using this
    · refine Finset.mem_erase.2 ⟨?_, hS q (Finset.mem_of_mem_erase hq) i j hi hj⟩
      rintro rfl
      exact (Finset.mem_erase.1 hq).1 (hpmin q (Finset.mem_of_mem_erase hq) hi hj)
    · rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left, hb]

/-- **Constant terms and orbital sums on `GL_m(K) ⧸ GL_m(O)`.** For `b` upper triangular with
distinct diagonal entries `t i` and `κ` invariant under the upper unitriangular group, the sum of
`κ x₀ (b • x)` over the orbit of the base point under this group is `∏_{i < j} |1 - t_i⁻¹ t_j|`
times the sum of `κ x (b • x)`. -/
theorem tsum_kernel_upperUnitriangularGroup
    (hκ : ∀ g ∈ upperUnitriangularGroup m K, ∀ x y, κ (g • x) (g • y) = κ x y)
    {t : m → Kˣ} (ht : Function.Injective t) (b : upperTriangularGroup m K)
    (hb : UpperTriangularGroup.diag b = t) :
    ∑' x : orbit (upperUnitriangularGroup m K) x₀, κ x₀ ((b : GL m K) • (x : _ ⧸ _)) =
      (∏ p : m × m with p.1 < p.2, ennAbs O K (1 - ((t p.1)⁻¹ * t p.2 : Kˣ))) *
        ∑' x : orbit (upperUnitriangularGroup m K) x₀, κ x ((b : GL m K) • (x : _ ⧸ _)) := by
  have h := tsum_kernel_rootIdealGroup (Finset.univ.filter fun p : m × m ↦ p.1 < p.2)
    (fun g hg ↦ hκ g (rootIdealGroup_le_upperUnitriangularGroup hg))
    (fun p hp ↦ ht.ne (Finset.mem_filter.1 hp).2.ne)
    (fun q hq i j hi hj ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ _, hi.trans_lt ((Finset.mem_filter.1 hq).2.trans_le hj)⟩) b hb
  rwa [Finset.coe_filter_univ, rootIdealGroup_setOf_lt] at h

end HeckeRing.GLn
