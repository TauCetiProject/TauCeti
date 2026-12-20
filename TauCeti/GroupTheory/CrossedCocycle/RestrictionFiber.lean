/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

/-- The centralizer of the restriction of the crossed cocycle `c` to the subgroup `N`: the elements
of `H` that are fixed by `N` for the action twisted by `c`. -/
def restrictionCentralizer (c : CrossedCocycle α) (N : Subgroup Γ) : Subgroup H where
  carrier := {h | ∀ n ∈ N, c.twistAction n h = h}
  one_mem' n _ := _root_.map_one _
  mul_mem' ha hb n hn := by rw [map_mul, ha n hn, hb n hn]
  inv_mem' ha n hn := by rw [map_inv, ha n hn]

theorem mem_restrictionCentralizer {c : CrossedCocycle α} {N : Subgroup Γ} {h : H} :
    h ∈ c.restrictionCentralizer N ↔ ∀ n ∈ N, c.twistAction n h = h :=
  Iff.rfl

/-- The centralizer is the stabilizer of the restriction to `N` for the gauge action. -/
theorem restrictionCentralizer_eq_stabilizer (c : CrossedCocycle α) (N : Subgroup Γ) :
    c.restrictionCentralizer N = MulAction.stabilizer H (c.comap N.subtype) := by
  ext h
  simp only [mem_restrictionCentralizer, MulAction.mem_stabilizer_iff, CrossedCocycle.ext_iff,
    Subtype.forall, smul_apply, comap_apply, twistAction_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, mul_inv_eq_iff_eq_mul]
  exact forall₂_congr fun _ _ ↦ eq_comm

section Normal

variable (c : CrossedCocycle α) (N : Subgroup Γ) [N.Normal]

/-- The twisted action of `Γ` preserves the centralizer of the restriction to a normal subgroup. -/
theorem twistAction_mem_restrictionCentralizer (γ : Γ) {h : H}
    (hh : h ∈ c.restrictionCentralizer N) : c.twistAction γ h ∈ c.restrictionCentralizer N := by
  intro n hn
  have h' := hh _ (Subgroup.Normal.conj_mem' ‹_› n hn γ)
  rw [← MulAut.mul_apply, ← map_mul, show n * γ = γ * (γ⁻¹ * n * γ) by simp [mul_assoc], map_mul,
    MulAut.mul_apply, h']

/-- The action of `Γ ⧸ N` on the centralizer of the restriction of `c` to `N`. It is induced by the
action of `Γ` twisted by `c`. -/
def centralizerAction : Γ ⧸ N →* MulAut (c.restrictionCentralizer N) :=
  QuotientGroup.lift N
    { toFun γ :=
        { toFun h := ⟨c.twistAction γ h, c.twistAction_mem_restrictionCentralizer N γ h.property⟩
          invFun h :=
            ⟨c.twistAction γ⁻¹ h, c.twistAction_mem_restrictionCentralizer N γ⁻¹ h.property⟩
          left_inv h := Subtype.ext <| by
            dsimp only
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, _root_.map_one, MulAut.one_apply]
          right_inv h := Subtype.ext <| by
            dsimp only
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, _root_.map_one, MulAut.one_apply]
          map_mul' a b := Subtype.ext (map_mul _ _ _) }
      map_one' := by ext; simp
      map_mul' a b := by ext; simp [mul_assoc] }
    fun n hn ↦ by
      ext h
      exact h.property n hn

@[simp]
theorem coe_centralizerAction_apply (γ : Γ) (h : c.restrictionCentralizer N) :
    (c.centralizerAction N γ h : H) = c.twistAction γ h :=
  (rfl)

variable {N}

/-- The quotient of two crossed cocycles with the same restriction to `N` has values in the
centralizer of this restriction. -/
theorem mul_inv_mem_restrictionCentralizer {c c' : CrossedCocycle α}
    (h : ∀ n ∈ N, c' n = c n) (γ : Γ) : c' γ * (c γ)⁻¹ ∈ c.restrictionCentralizer N := by
  intro n hn
  have hconj : γ⁻¹ * n * γ ∈ N := Subgroup.Normal.conj_mem' ‹_› n hn γ
  have key (d : CrossedCocycle α) : d n * α n (d γ) = d γ * α γ (d (γ⁻¹ * n * γ)) := by
    rw [← d.apply_mul, ← d.apply_mul]
    simp [mul_assoc]
  have h1 := key c
  have h2 := key c'
  rw [h n hn, h _ hconj] at h2
  rw [twistAction_apply, map_mul, map_inv, ← mul_assoc, h2, mul_assoc, ← mul_inv_rev, h1]
  simp [mul_assoc]

/-- **Crossed cocycles with a given restriction to a normal subgroup.** The crossed cocycles `d` of
`Γ ⧸ N` with values in the centralizer of the restriction of `c` correspond to the crossed cocycles
of `Γ` with the same restriction to `N` as `c`. The bijection sends `d` to `γ ↦ d γ * c γ`. -/
def restrictionFiberEquiv :
    CrossedCocycle (c.centralizerAction N) ≃ {c' : CrossedCocycle α // ∀ n ∈ N, c' n = c n} where
  toFun d :=
    ⟨{  toFun γ := d γ * c γ
        map_mul' γ δ := by
          rw [QuotientGroup.mk_mul, d.apply_mul, c.apply_mul]
          simp [mul_assoc] },
      fun n hn ↦ by
        change (d (n : Γ ⧸ N) : H) * c n = c n
        rw [(QuotientGroup.eq_one_iff n).mpr hn, d.apply_one, Subgroup.coe_one, one_mul]⟩
  invFun c' := descend (α := (c.centralizerAction N).comp (QuotientGroup.mk' N)) (fun _ ↦ rfl)
    { toFun γ := ⟨c'.val γ * (c γ)⁻¹, mul_inv_mem_restrictionCentralizer c'.property γ⟩
      map_mul' γ δ := Subtype.ext (by simp [apply_mul, mul_assoc]) }
    fun n hn ↦ Subtype.ext (by simp [c'.property n hn])
  left_inv d := ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H γ =>
    exact (descend_apply _ _ _ γ).trans (Subtype.ext (mul_inv_cancel_right _ _))
  right_inv c' := Subtype.ext <| ext fun γ ↦
    (congrArg (fun x : c.restrictionCentralizer N ↦ (x : H) * c γ)
      (descend_apply _ _ _ γ)).trans (inv_mul_cancel_right _ _)

@[simp]
theorem coe_restrictionFiberEquiv_apply (d : CrossedCocycle (c.centralizerAction N)) (γ : Γ) :
    (c.restrictionFiberEquiv d : CrossedCocycle α) γ = d γ * c γ :=
  (rfl)

@[simp]
theorem coe_restrictionFiberEquiv_symm_apply
    (c' : {c' : CrossedCocycle α // ∀ n ∈ N, c' n = c n}) (γ : Γ) :
    (c.restrictionFiberEquiv.symm c' γ : H) = c'.val γ * (c γ)⁻¹ :=
  congrArg Subtype.val (descend_apply _ _ _ γ)

/-- The unit crossed cocycle of `Γ ⧸ N` corresponds to `c`. -/
@[simp]
theorem coe_restrictionFiberEquiv_one :
    (c.restrictionFiberEquiv (1 : CrossedCocycle (c.centralizerAction N)) : CrossedCocycle α) = c :=
  ext fun γ ↦ by simp

/-- The bijection commutes with the gauge action of the centralizer. -/
@[simp]
theorem coe_restrictionFiberEquiv_smul (h : c.restrictionCentralizer N)
    (d : CrossedCocycle (c.centralizerAction N)) :
    (c.restrictionFiberEquiv (h • d) : CrossedCocycle α) =
      (h : H) • (c.restrictionFiberEquiv d : CrossedCocycle α) :=
  ext fun γ ↦ by simp [mul_assoc]

/-- Two crossed cocycles of `Γ` with the same restriction to `N` as `c` are gauge equivalent by `H`
exactly when the corresponding crossed cocycles of `Γ ⧸ N` are gauge equivalent by the
centralizer. -/
theorem exists_smul_restrictionFiberEquiv_iff {d d' : CrossedCocycle (c.centralizerAction N)} :
    (∃ h : H, h • (c.restrictionFiberEquiv d : CrossedCocycle α) = c.restrictionFiberEquiv d') ↔
      ∃ h : c.restrictionCentralizer N, h • d = d' := by
  constructor
  · rintro ⟨h, hd⟩
    have hmem : h ∈ c.restrictionCentralizer N := by
      rw [restrictionCentralizer_eq_stabilizer, MulAction.mem_stabilizer_iff]
      ext n
      have := congr($hd n)
      rw [smul_apply, (c.restrictionFiberEquiv d).property n n.property,
        (c.restrictionFiberEquiv d').property n n.property] at this
      simpa using this
    refine ⟨⟨h, hmem⟩, c.restrictionFiberEquiv.injective (Subtype.ext ?_)⟩
    rw [coe_restrictionFiberEquiv_smul, hd]
  · rintro ⟨h, rfl⟩
    exact ⟨h, (c.coe_restrictionFiberEquiv_smul h d).symm⟩

end Normal

end TauCeti.CrossedCocycle
