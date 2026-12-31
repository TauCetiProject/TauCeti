/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Topology.Separation.Basic

/-!
# Compatible additive group norms

Two additive group norms bounded by constant multiples of one another induce the same
uniformity. More generally, an additive group seminorm on a uniform additive group whose open
balls about zero form a neighbourhood basis of zero induces the given uniformity
(`AddGroupSeminorm.uniformity_eq_of_hasBasis_nhds_zero`, and its norm version
`AddGroupNorm.uniformity_eq_of_hasBasis_nhds_zero`).
`AddGroupNorm.toNormedAddCommGroupOfUniformity` installs a new norm on a uniform additive group
while retaining the original uniformity and topology definitionally. In particular, existing
completeness and continuity proofs remain usable. This construction is shared by adapted and
rounded norms. `AddGroupSeminorm.toSeminormedAddCommGroupOfUniformity` is the analogous
construction for an additive group seminorm whose uniformity agrees with a given uniform
structure.

A power-multiplicative nonarchimedean function on a ring whose sublevel sets form a neighbourhood
basis of zero for a `T₁` topology is an additive group norm (`IsPowMul.exists_addGroupNorm_coe_eq`).
-/

public section

open scoped NNReal Topology Uniformity

namespace AddGroupSeminorm

variable {M : Type*} [AddCommGroup M] [UniformSpace M]

/-- An additive group seminorm on a uniform additive group whose open balls about zero form a
neighbourhood basis of zero induces the given uniformity. -/
theorem uniformity_eq_of_hasBasis_nhds_zero [IsUniformAddGroup M] (N : AddGroupSeminorm M)
    (h : (𝓝 (0 : M)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {x | N x < ε}) :
    𝓤 M = @uniformity M N.toSeminormedAddCommGroup.toUniformSpace := by
  let n := N.toSeminormedAddCommGroup
  -- The pseudometric of `toSeminormedAddCommGroup` is defined by the seminorm of the
  -- difference. Use its explicit instance here, so the original and the new uniformities can
  -- be compared.
  have hd (x y : M) : @dist M n.toDist x y = N (-x + y) := rfl
  refine h.uniformity_of_nhds_zero.eq_of_same_basis
    ((@Metric.uniformity_basis_dist M n.toPseudoMetricSpace).congr (fun _ ↦ Iff.rfl) ?_)
  intro ε _
  ext q
  simp only [Set.mem_ofPred_eq, hd, sub_eq_neg_add]

/-- Install an additive group seminorm whose uniformity agrees with the given uniform structure,
retaining that uniform structure and its topology definitionally. Thus completeness and
continuity are unchanged. -/
noncomputable abbrev toSeminormedAddCommGroupOfUniformity (N : AddGroupSeminorm M)
    (h : 𝓤 M = @uniformity M N.toSeminormedAddCommGroup.toUniformSpace) :
    SeminormedAddCommGroup M :=
  { N.toSeminormedAddCommGroup with
    toPseudoMetricSpace := N.toSeminormedAddCommGroup.toPseudoMetricSpace.replaceUniformity h }

/-- The compatible structure has the specified additive group seminorm. -/
theorem norm_toSeminormedAddCommGroupOfUniformity (N : AddGroupSeminorm M)
    (h : 𝓤 M = @uniformity M N.toSeminormedAddCommGroup.toUniformSpace) (x : M) :
    @norm M (N.toSeminormedAddCommGroupOfUniformity h).toNorm x = N x := (rfl)

end AddGroupSeminorm

namespace AddGroupNorm

section Normed

variable {M : Type*} [NormedAddCommGroup M]

/-- An additive group norm bounded-equivalent to the original norm induces its uniformity. -/
theorem uniformity_eq_of_le (N : AddGroupNorm M) {C D : ℝ≥0}
    (h₁ : ∀ x, N x ≤ C * ‖x‖) (h₂ : ∀ x, ‖x‖ ≤ D * N x) :
    𝓤 M = @uniformity M N.toNormedAddCommGroup.toUniformSpace := by
  let g := ‹NormedAddCommGroup M›
  let n := N.toNormedAddCommGroup
  -- Keep the original norm implicit and name the second metric explicitly.
  let := g
  have hd (x y : M) : @dist M n.toDist x y = N (-x + y) := rfl
  have hf : @UniformContinuous M M g.toUniformSpace n.toUniformSpace id := by
    apply @LipschitzWith.uniformContinuous M M g.toPseudoEMetricSpace n.toPseudoEMetricSpace C id
    apply @LipschitzWith.of_dist_le_mul M M g.toPseudoMetricSpace n.toPseudoMetricSpace C id
    intro x y
    simpa only [id_eq, hd, dist_eq_norm_neg_add] using h₁ (-x + y)
  have hg : @UniformContinuous M M n.toUniformSpace g.toUniformSpace id := by
    apply @LipschitzWith.uniformContinuous M M n.toPseudoEMetricSpace g.toPseudoEMetricSpace D id
    apply @LipschitzWith.of_dist_le_mul M M n.toPseudoMetricSpace g.toPseudoMetricSpace D id
    intro x y
    simpa only [id_eq, hd, dist_eq_norm_neg_add] using h₂ (-x + y)
  apply le_antisymm
  · intro s hs
    exact @uniformContinuous_def M M g.toUniformSpace n.toUniformSpace id |>.mp hf s hs
  · intro s hs
    exact @uniformContinuous_def M M n.toUniformSpace g.toUniformSpace id |>.mp hg s hs

end Normed

section Uniform

variable {M : Type*} [AddCommGroup M] [UniformSpace M]

/-- Install an additive group norm with the original uniformity and topology retained
definitionally. Thus completeness and continuity are unchanged. -/
noncomputable abbrev toNormedAddCommGroupOfUniformity (N : AddGroupNorm M)
    (h : 𝓤 M = @uniformity M N.toNormedAddCommGroup.toUniformSpace) : NormedAddCommGroup M :=
  { N.toNormedAddCommGroup with
    toMetricSpace := N.toNormedAddCommGroup.toMetricSpace.replaceUniformity h }

/-- The compatible structure has the specified additive group norm. -/
theorem norm_toNormedAddCommGroupOfUniformity (N : AddGroupNorm M)
    (h : 𝓤 M = @uniformity M N.toNormedAddCommGroup.toUniformSpace) (x : M) :
    @norm M (N.toNormedAddCommGroupOfUniformity h).toNorm x = N x := (rfl)

/-- An additive group norm on a uniform additive group whose open balls about zero form a
neighbourhood basis of zero induces the given uniformity. -/
theorem uniformity_eq_of_hasBasis_nhds_zero [IsUniformAddGroup M] (N : AddGroupNorm M)
    (h : (𝓝 (0 : M)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {x | N x < ε}) :
    𝓤 M = @uniformity M N.toNormedAddCommGroup.toUniformSpace :=
  N.toAddGroupSeminorm.uniformity_eq_of_hasBasis_nhds_zero h

end Uniform

end AddGroupNorm

/-- A power-multiplicative nonarchimedean function on a ring is a norm of the additive group if its
sublevel sets are a neighbourhood basis of `0` for a `T₁` topology. -/
theorem IsPowMul.exists_addGroupNorm_coe_eq {R : Type*} [Ring R] [TopologicalSpace R]
    [T1Space R] {f : R → ℝ} (hpow : IsPowMul f) (hna : IsNonarchimedean f)
    (hf : (𝓝 (0 : R)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) :
    ∃ N : AddGroupNorm R, ⇑N = f := by
  have h0 : f 0 = 0 := le_antisymm
    (le_of_forall_gt fun ε hε ↦ mem_of_mem_nhds (hf.mem_of_mem hε))
    (by simpa using (sq_nonneg (f 0)).trans_eq (hpow 0 one_le_two).symm)
  have hnn (x : R) : 0 ≤ f x := by
    by_contra! hx
    exact hx.ne (by rw [hf.eq_of_apply_nonpos hx.le, h0])
  have hneg (x : R) : f (-x) = f x := (pow_left_inj₀ (hnn _) (hnn _) two_ne_zero).1 <| by
    rw [← hpow _ one_le_two, ← hpow _ one_le_two, neg_sq]
  exact ⟨{ toFun := f
           map_zero' := h0
           add_le' := fun _ _ ↦ hna.add_le hnn
           neg' := hneg
           eq_zero_of_map_eq_zero' := fun _ hx ↦ hf.eq_of_apply_nonpos hx.le }, rfl⟩
