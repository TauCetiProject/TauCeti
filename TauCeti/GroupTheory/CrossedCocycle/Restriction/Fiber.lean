/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.End
public import TauCeti.GroupTheory.CrossedCocycle.Inflation
public import TauCeti.GroupTheory.CrossedCocycle.Twist

/-!
# Crossed cocycles with a given restriction to a normal subgroup

Let `N` be a normal subgroup of `Γ`, let `Γ` act on a group `H`, and let `c` be a crossed cocycle of
`Γ` with values in `H`. This file describes all crossed cocycles of `Γ` that have the same
restriction to `N` as `c`.

Let `C` be the subgroup of the elements of `H` that are fixed by `N` for the action twisted by `c`.
It is the stabilizer of the restriction of `c` to `N` for the gauge action. The twisted action of
`Γ` preserves `C`, and it factors through `Γ ⧸ N` there. Multiplication by `c` is a bijection from
the crossed cocycles of `Γ ⧸ N` with values in `C` onto the crossed cocycles of `Γ` with the same
restriction to `N` as `c`. This bijection respects gauge equivalence.

For Langlands parameters, `N` is wild inertia. The bijection reduces the parameters with a fixed
wild part to tame parameters with values in the centralizer of the wild part.

## Main definitions and results

* `TauCeti.CrossedCocycle.restrictionCentralizer`: the centralizer `C` of the restriction of `c`.
* `TauCeti.CrossedCocycle.centralizerAction`: the action of `Γ ⧸ N` on `C`.
* `TauCeti.CrossedCocycle.restrictionFiberEquiv`: the crossed cocycles of `Γ ⧸ N` with values in `C`
  are the crossed cocycles of `Γ` with the same restriction to `N` as `c`.
* `TauCeti.CrossedCocycle.exists_smul_restrictionFiberEquiv_iff`: two such crossed cocycles of `Γ`
  are gauge equivalent by `H` exactly when the crossed cocycles of `Γ ⧸ N` are gauge equivalent
  by `C`.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Finiteness for Hecke algebras of p-adic groups*,
  proof of Theorem 2.3, Step 1.
* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.8.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Group Γ] [Group H] {α : Γ →* MulAut H}

/-- The centralizer of the restriction of the crossed cocycle `c` to the subgroup `N`: the
stabilizer of this restriction for the gauge action. By `mem_restrictionCentralizer`, its elements
are the elements of `H` that are fixed by `N` for the action twisted by `c`. -/
def restrictionCentralizer (c : CrossedCocycle α) (N : Subgroup Γ) : Subgroup H :=
  MulAction.stabilizer H (c.comap N.subtype)

theorem mem_restrictionCentralizer {c : CrossedCocycle α} {N : Subgroup Γ} {h : H} :
    h ∈ c.restrictionCentralizer N ↔ ∀ n ∈ N, c.twistAction n h = h := by
  simp only [restrictionCentralizer, MulAction.mem_stabilizer_iff, CrossedCocycle.ext_iff,
    Subtype.forall, smul_apply, comap_apply, twistAction_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, mul_inv_eq_iff_eq_mul]
  exact forall₂_congr fun _ _ ↦ eq_comm

section Normal

variable (c : CrossedCocycle α) (N : Subgroup Γ) [N.Normal]

/-- The twisted action of `Γ` preserves the centralizer of the restriction to a normal subgroup. -/
theorem twistAction_mem_restrictionCentralizer (γ : Γ) {h : H}
    (hh : h ∈ c.restrictionCentralizer N) : c.twistAction γ h ∈ c.restrictionCentralizer N := by
  refine mem_restrictionCentralizer.mpr fun n hn ↦ ?_
  have h' := mem_restrictionCentralizer.mp hh _ (Subgroup.Normal.conj_mem' ‹_› n hn γ)
  rw [← MulAut.mul_apply, ← map_mul, show n * γ = γ * (γ⁻¹ * n * γ) by simp [mul_assoc], map_mul,
    MulAut.mul_apply, h']

/-- The action of `Γ` on the centralizer of the restriction of `c` to `N`, by restriction of the
twisted action. -/
private def stableAction : Γ →* MulAut (c.restrictionCentralizer N) :=
  c.twistAction.restrictMulAut (c.restrictionCentralizer N) fun γ _ hx ↦
    c.twistAction_mem_restrictionCentralizer N γ hx

private theorem coe_stableAction_apply (γ : Γ) (h : c.restrictionCentralizer N) :
    (c.stableAction N γ h : H) = c.twistAction γ h :=
  c.twistAction.restrictMulAut_apply_coe _ _ γ h

/-- The action of `Γ ⧸ N` on the centralizer of the restriction of `c` to `N`. It is induced by the
action of `Γ` twisted by `c`. -/
def centralizerAction : Γ ⧸ N →* MulAut (c.restrictionCentralizer N) :=
  QuotientGroup.lift N (c.stableAction N) fun n hn ↦ by
    ext h
    rw [coe_stableAction_apply, MulAut.one_apply]
    exact mem_restrictionCentralizer.mp h.property n hn

private theorem centralizerAction_mk (γ : Γ) : c.centralizerAction N γ = c.stableAction N γ :=
  QuotientGroup.lift_mk' _ _ γ

@[simp]
theorem coe_centralizerAction_apply (γ : Γ) (h : c.restrictionCentralizer N) :
    (c.centralizerAction N γ h : H) = c.twistAction γ h := by
  rw [centralizerAction_mk, coe_stableAction_apply]

/-- A crossed cocycle of `Γ ⧸ N` with values in the centralizer, as a crossed cocycle of `Γ` with
values in `H` for the twisted action. -/
private def inflateToTwist (d : CrossedCocycle (c.centralizerAction N)) :
    CrossedCocycle c.twistAction :=
  (d.inflate (c.centralizerAction_mk N)).map (c.restrictionCentralizer N).subtype
    fun γ h ↦ by rw [Subgroup.subtype_apply, Subgroup.subtype_apply, coe_stableAction_apply]

private theorem inflateToTwist_apply (d : CrossedCocycle (c.centralizerAction N)) (γ : Γ) :
    c.inflateToTwist N d γ = d γ := by
  rw [inflateToTwist, map_apply, inflate_apply, Subgroup.subtype_apply]

/-- The quotient of two crossed cocycles with the same restriction to `N` has values in the
centralizer of this restriction. -/
theorem mul_inv_mem_restrictionCentralizer {N : Subgroup Γ} [N.Normal] {c c' : CrossedCocycle α}
    (h : ∀ n ∈ N, c' n = c n) (γ : Γ) : c' γ * (c γ)⁻¹ ∈ c.restrictionCentralizer N := by
  refine mem_restrictionCentralizer.mpr fun n hn ↦ ?_
  have hconj : γ⁻¹ * n * γ ∈ N := Subgroup.Normal.conj_mem' ‹_› n hn γ
  have key (d : CrossedCocycle α) : d n * α n (d γ) = d γ * α γ (d (γ⁻¹ * n * γ)) := by
    rw [← d.apply_mul, ← d.apply_mul]
    simp [mul_assoc]
  have h1 := key c
  have h2 := key c'
  rw [h n hn, h _ hconj] at h2
  rw [twistAction_apply, map_mul, map_inv, ← mul_assoc, h2, mul_assoc, ← mul_inv_rev, h1]
  simp [mul_assoc]

/-- The quotient `γ ↦ c' γ * (c γ)⁻¹` of two crossed cocycles with the same restriction to `N`, as a
crossed cocycle with values in the centralizer of this restriction. -/
private def toStable (c' : {c' : CrossedCocycle α // ∀ n ∈ N, c' n = c n}) :
    CrossedCocycle (c.stableAction N) where
  toFun γ := ⟨c'.val γ * (c γ)⁻¹, mul_inv_mem_restrictionCentralizer c'.property γ⟩
  map_mul' γ δ := Subtype.ext <| by
    rw [Subgroup.coe_mul, coe_stableAction_apply]
    simp [apply_mul, mul_assoc]

private theorem coe_toStable_apply (c' : {c' : CrossedCocycle α // ∀ n ∈ N, c' n = c n}) (γ : Γ) :
    (c.toStable N c' γ : H) = c'.val γ * (c γ)⁻¹ := by
  rw [toStable, coe_mk]

/-- **Crossed cocycles with a given restriction to a normal subgroup.** The crossed cocycles `d` of
`Γ ⧸ N` with values in the centralizer of the restriction of `c` correspond to the crossed cocycles
of `Γ` with the same restriction to `N` as `c`. The bijection sends `d` to `γ ↦ d γ * c γ`. -/
def restrictionFiberEquiv :
    CrossedCocycle (c.centralizerAction N) ≃ {c' : CrossedCocycle α // ∀ n ∈ N, c' n = c n} where
  toFun d :=
    ⟨c.twistEquiv (c.inflateToTwist N d), fun n hn ↦ by
      rw [twistEquiv_apply, inflateToTwist_apply, (QuotientGroup.eq_one_iff n).mpr hn,
        d.apply_one, Subgroup.coe_one, one_mul]⟩
  invFun c' := descend (c.centralizerAction_mk N) (c.toStable N c') fun n hn ↦ Subtype.ext <| by
    rw [coe_toStable_apply, c'.property n hn, mul_inv_cancel, Subgroup.coe_one]
  left_inv d := by
    ext q
    induction q using QuotientGroup.induction_on with | H γ =>
    simp only [descend_apply, coe_toStable_apply, twistEquiv_apply, inflateToTwist_apply,
      mul_inv_cancel_right]
  right_inv c' := by
    ext γ
    simp only [twistEquiv_apply, inflateToTwist_apply, descend_apply, coe_toStable_apply,
      inv_mul_cancel_right]

@[simp]
theorem coe_restrictionFiberEquiv_apply (d : CrossedCocycle (c.centralizerAction N)) (γ : Γ) :
    (c.restrictionFiberEquiv N d : CrossedCocycle α) γ = d γ * c γ :=
  (c.twistEquiv_apply _ γ).trans (congrArg (· * c γ) (c.inflateToTwist_apply N d γ))

@[simp]
theorem coe_restrictionFiberEquiv_symm_apply
    (c' : {c' : CrossedCocycle α // ∀ n ∈ N, c' n = c n}) (γ : Γ) :
    ((c.restrictionFiberEquiv N).symm c' γ : H) = c'.val γ * (c γ)⁻¹ :=
  (congrArg Subtype.val (descend_apply (c.centralizerAction_mk N) (c.toStable N c') _ γ)).trans
    (c.coe_toStable_apply N c' γ)

/-- The unit crossed cocycle of `Γ ⧸ N` corresponds to `c`. -/
@[simp]
theorem coe_restrictionFiberEquiv_one :
    (c.restrictionFiberEquiv N (1 : CrossedCocycle (c.centralizerAction N)) :
      CrossedCocycle α) = c :=
  ext fun γ ↦ by simp

/-- The bijection commutes with the gauge action of the centralizer. -/
@[simp]
theorem coe_restrictionFiberEquiv_smul (h : c.restrictionCentralizer N)
    (d : CrossedCocycle (c.centralizerAction N)) :
    (c.restrictionFiberEquiv N (h • d) : CrossedCocycle α) =
      (h : H) • (c.restrictionFiberEquiv N d : CrossedCocycle α) :=
  ext fun γ ↦ by simp [mul_assoc]

/-- Two crossed cocycles of `Γ` with the same restriction to `N` as `c` are gauge equivalent by `H`
exactly when the corresponding crossed cocycles of `Γ ⧸ N` are gauge equivalent by the
centralizer. -/
theorem exists_smul_restrictionFiberEquiv_iff {d d' : CrossedCocycle (c.centralizerAction N)} :
    (∃ h : H, h • (c.restrictionFiberEquiv N d : CrossedCocycle α) = c.restrictionFiberEquiv N d') ↔
      ∃ h : c.restrictionCentralizer N, h • d = d' := by
  constructor
  · rintro ⟨h, hd⟩
    have hmem : h ∈ c.restrictionCentralizer N := by
      refine MulAction.mem_stabilizer_iff.mpr ?_
      ext n
      have := congr($hd n)
      rw [smul_apply, (c.restrictionFiberEquiv N d).property n n.property,
        (c.restrictionFiberEquiv N d').property n n.property] at this
      simpa using this
    refine ⟨⟨h, hmem⟩, (c.restrictionFiberEquiv N).injective (Subtype.ext ?_)⟩
    rw [coe_restrictionFiberEquiv_smul, hd]
  · rintro ⟨h, rfl⟩
    exact ⟨h, (c.coe_restrictionFiberEquiv_smul N h d).symm⟩

end Normal

end TauCeti.CrossedCocycle
