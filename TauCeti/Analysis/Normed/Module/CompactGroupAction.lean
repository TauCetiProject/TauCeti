/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Instances.NNReal
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Fixed vectors of linear actions of compact groups

Let a compact group `K` act continuously on a real normed space `V` by additive maps, which are
then linear (`ContinuousConstSMul.smulCommClass_real`). Every orbit is bounded, and this constrains
the vectors that `K` fixes.

* **An element fixing `k • e - e` fixes `e`.** If `k • (k • e - e) = k • e - e`, then `k • e = e`
  (`TauCeti.smul_eq_of_smul_sub_eq`): otherwise the translates `kⁿ • e = e + n • (k • e - e)`
  would be unbounded. Only the boundedness of these translates is used
  (`TauCeti.smul_eq_of_smul_sub_eq_of_isBounded`), so this holds for every element whose powers
  have bounded orbits, such as a linear map whose powers lie in a compact group.
* **A fixed hyperplane is flipped.** If the fixed vectors are exactly the kernel of a linear form
  `ℓ`, some element of `K` negates `ℓ` (`TauCeti.exists_forall_apply_smul_eq_neg`). The form is
  continuous, as its kernel, the set of fixed vectors, is closed. So `ℓ (k • v) = c k * ℓ v` for a
  continuous homomorphism `c` from `K` to the multiplicative monoid of `ℝ`, whose values have
  absolute value one because `K` is compact (`MonoidHom.eq_one_of_mem_of_isCompact`). If `c` were
  trivial, `k • e - e` would be fixed by every `k` for a vector `e` with `ℓ e = 1`, so `e` would be
  fixed by the first item.

The second item is the codimension-one case of the linear model in the principal orbit type
theorem: if the fixed vectors of a compact group acting linearly have codimension one, the
non-fixed vectors form two open half-spaces, which an element of the group exchanges.

## Main results

* `TauCeti.smul_eq_of_smul_sub_eq_of_isBounded`: an element with bounded translates `k ^ n • e`
  fixing `k • e - e` fixes `e`.
* `TauCeti.smul_eq_of_smul_sub_eq`: an element of a compact monoid fixing `k • e - e` fixes `e`.
* `TauCeti.exists_forall_apply_smul_eq_neg`: if the fixed vectors of a compact group form the
  kernel of a linear form, some element of the group negates the form.
-/

public section

open Set

namespace TauCeti

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

omit [TopologicalSpace K] [CompactSpace K] in
/-- If an element `k` of a monoid acting by additive maps fixes `k • e - e` and the translates
`k ^ n • e` are bounded, then `k` fixes `e`: otherwise the translates
`k ^ n • e = e + n • (k • e - e)` would be unbounded. -/
theorem smul_eq_of_smul_sub_eq_of_isBounded [Monoid K] [DistribMulAction K V] {k : K} {e : V}
    (hb : Bornology.IsBounded (range fun n : ℕ ↦ k ^ n • e)) (hd : k • (k • e - e) = k • e - e) :
    k • e = e := by
  have hpow (n : ℕ) : k ^ n • e = e + n • (k • e - e) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, smul_add, smul_comm k n, hd, succ_nsmul]
      abel
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_gt ((B + ‖e‖) / ‖k • e - e‖)
  rw [div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))] at hn
  have h₁ : ‖n • (k • e - e)‖ ≤ B + ‖e‖ := by
    rw [← add_sub_cancel_left e (n • (k • e - e)), ← hpow]
    exact (norm_sub_le _ _).trans (by gcongr; exact hB _ (mem_range_self n))
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h₁
  exact h₁.not_gt hn

/-- If an element `k` of a compact monoid acting continuously by additive maps fixes `k • e - e`,
then it fixes `e`: otherwise the translates `k ^ n • e = e + n • (k • e - e)` would be
unbounded. -/
theorem smul_eq_of_smul_sub_eq [Monoid K] [DistribMulAction K V] [ContinuousSMul K V] {k : K}
    {e : V} (hd : k • (k • e - e) = k • e - e) : k • e = e :=
  smul_eq_of_smul_sub_eq_of_isBounded ((isCompact_range (continuous_id.smul continuous_const :
    Continuous fun k : K ↦ k • e)).isBounded.subset
      (range_subset_iff.2 fun n ↦ mem_range_self (k ^ n))) hd

/-- **A compact group flips a fixed hyperplane.** If the vectors fixed by a compact group `K`
acting continuously by additive maps on `V` are the kernel of a linear form `ℓ`, some element of
`K` negates `ℓ`. Indeed `ℓ` is continuous, and `ℓ (k • v) = c k * ℓ v` for a continuous
homomorphism `c` with values `±1`; if it were trivial, `k • e - e` would be fixed by every `k` for
a vector `e` with `ℓ e = 1`, so `e` would be fixed. -/
theorem exists_forall_apply_smul_eq_neg [Group K] [DistribMulAction K V] [ContinuousSMul K V]
    (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ v, ℓ v = 0 ↔ ∀ k : K, k • v = v) :
    ∃ k : K, ∀ v, ℓ (k • v) = -ℓ v := by
  have := ContinuousConstSMul.smulCommClass_real K V
  by_cases hℓ0 : ℓ = 0
  · exact ⟨1, fun v ↦ by simp [hℓ0]⟩
  obtain ⟨e, he⟩ : ∃ e, ℓ e = 1 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hℓ0
    exact ⟨(ℓ v)⁻¹ • v, by simpa using inv_mul_cancel₀ hv⟩
  -- `ℓ` is continuous, as its kernel, the set of fixed vectors, is closed.
  have hker : (LinearMap.ker ℓ : Set V) = ⋂ k : K, {v | k • v = v} := by
    ext v
    simp [hℓ]
  have hℓc : Continuous ℓ := ℓ.continuous_of_isClosed_ker (hker ▸ isClosed_iInter fun k ↦
    isClosed_eq (continuous_const_smul k) continuous_id)
  set c : K → ℝ := fun k ↦ ℓ (k • e)
  have hc (k : K) (v : V) : ℓ (k • v) = c k * ℓ v := by
    have hfix : k • (v - ℓ v • e) = v - ℓ v • e := (hℓ _).1 (by simp [he]) k
    calc ℓ (k • v) = ℓ (k • (v - ℓ v • e)) + ℓ (k • (ℓ v • e)) := by
          rw [← map_add, ← smul_add, sub_add_cancel]
      _ = c k * ℓ v := by
          rw [hfix, smul_comm, map_smul, map_sub, map_smul, he, smul_eq_mul, smul_eq_mul]
          ring
  -- `c` is a continuous homomorphism, so its norm is trivial on the compact group `K`.
  let cHom : K →* ℝ :=
    { toFun := c
      map_one' := by simp [c, he]
      map_mul' := fun k k' ↦ by simp only [c, mul_smul]; exact hc k _ }
  have hcont : Continuous c := hℓc.comp (continuous_id.smul continuous_const)
  have habs (k : K) : |c k| = 1 := by
    have := (nnNormHom.toMonoidHom.comp cHom).eq_one_of_mem_of_isCompact
      (continuous_nnNorm.comp hcont) (K := ⊤) (by simpa using isCompact_univ) (Subgroup.mem_top k)
    rw [← Real.norm_eq_abs, ← coe_nnNorm]
    simpa [cHom] using congrArg NNReal.toReal this
  by_cases hneg : ∃ k : K, c k = -1
  · obtain ⟨k, hk⟩ := hneg
    exact ⟨k, fun v ↦ by rw [hc, hk, neg_one_mul]⟩
  push Not at hneg
  have hfix (k : K) : k • e = e := by
    refine smul_eq_of_smul_sub_eq ((hℓ _).1 ?_ k)
    rw [map_sub, hc, ((abs_eq zero_le_one).1 (habs k)).resolve_right (hneg k), he, one_mul,
      sub_self]
  exact absurd ((hℓ e).2 hfix) (by rw [he]; exact one_ne_zero)

end TauCeti
