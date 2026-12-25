/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.Conway.Aut
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.Griess.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Representation
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Commutant

/-!
# The action of `2^24.Co₁` on the even part of the Griess algebra

Conway's construction of the Monster realizes the centralizer `G_x0` of an involution, of shape
`2^{1+24}.Co₁`, on the Griess algebra `300_x ⊕ 98280_x ⊕ 98304_x`. Its central involution
`x_{-1}` acts trivially on the even part `300_x ⊕ 98280_x` (`TauCeti.BinaryGolay.GriessEven`),
and the group induced on the even part has shape `2^24.Co₁`: it is the group
`TauCeti.BinaryGolay.conwayAut` of the automorphisms of Conway's extraspecial group `Q_x` that
induce an element of the first Conway group `Co₁` on the Leech lattice modulo two, the quotient
of `Q_x` by its centre. This file constructs the action of that group on the even part and proves
that it is an action by automorphisms of the algebra preserving its form. The group `G_x0` and
the summand `98304_x` are not constructed in this file.

An automorphism `α` of `Q_x` above the element `g` of `Co₁` acts on `300_x`, the self-adjoint
endomorphisms of the rational space of the Leech lattice, by conjugation with an isometry of the
Leech lattice representing `g`, and on `98280_x`, the module of the odd functions on the short
elements of `Q_x`, by translation of functions along `α` (`TauCeti.BinaryGolay.shortRep`): it
carries Conway's vector `X_r` of a short element `r` to `X_{α r}`. The two actions are tied by
the operators `λ_r ⊗ λ_r` of the short elements, which the action on `300_x` permutes as `α`
permutes the short elements (`TauCeti.BinaryGolay.shortOperator_conwayAut_apply`).

The inner automorphisms of `Q_x` are above the identity of `Co₁`
(`TauCeti.BinaryGolay.conwayAutHom_conj`), so they fix `300_x` pointwise. The vectors fixed by
the whole group are the multiples of the identity of the algebra: an endomorphism commuting with
every isometry of the Leech lattice is a scalar (`TauCeti.Sporadic.Co0.forall_apply_comm_iff`),
and no nonzero vector of `98280_x` is fixed.

The action permutes the axes of the Griess algebra: `α` carries the axis of the short element
`r` to the axis of `α r`. So the `196560` axes of the short elements form one orbit, and the
automorphisms fixing the axis of `r` are the automorphisms fixing `r`, which form a subgroup of
order `2 ^ 23 * |Co₂|`.

## Main definitions

* `TauCeti.BinaryGolay.griessEvenRep`: the representation of `2^24.Co₁` on `300_x ⊕ 98280_x`.

## Main results

* `TauCeti.BinaryGolay.griessEvenMul_griessEvenRep`: the group acts by automorphisms of the
  algebra.
* `TauCeti.BinaryGolay.isInvariantForm_griessEvenRep`: the form of the algebra is invariant.
* `TauCeti.BinaryGolay.forall_griessEvenRep_apply_eq_iff`: the vectors fixed by the group are
  the multiples of the identity of the algebra.
* `TauCeti.BinaryGolay.griessEvenRep_griessAxis`: the automorphism `α` carries the axis of `r`
  to the axis of `α r`.
* `TauCeti.BinaryGolay.range_griessEvenRep_griessAxis`: the axes of the short elements form one
  orbit.
* `TauCeti.BinaryGolay.griessEvenRep_griessAxis_eq_self_iff`,
  `TauCeti.BinaryGolay.ncard_setOf_griessEvenRep_griessAxis_eq_self`: the automorphisms fixing
  the axis of `r` are the automorphisms fixing `r`, and there are `354883595661213696000` of
  them.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic IntegralLattice

variable {θ : LoopFactorSet code}

/-! ### The representation -/

variable (θ) in
/-- **The action of the group `2^24.Co₁` on the even part `300_x ⊕ 98280_x` of the Griess
algebra.** An automorphism `α` of Conway's group `Q_x` above the element `g` of `Co₁` acts on
`300_x` as `g` acts on the self-adjoint endomorphisms of the rational space of the Leech lattice
by conjugation, and on `98280_x` by translation of functions along `α`, so that it carries
Conway's vector `X_r` to `X_{α r}`. -/
def griessEvenRep : Representation ℚ (conwayAut θ) (GriessEven θ) :=
  Representation.prod ((Isometry.selfAdjointRepresentation leechLattice).comp (conwayAutHom θ))
    ((shortRep ℚ θ).comp (Subgroup.inclusion (conwayAut_le_shortAut θ)))

/-- An automorphism `α` of `Q_x` above the element `g` of `Co₁` carries the vector `(A, f)` of
the even part of the Griess algebra to `(g • A, α • f)`. -/
theorem griessEvenRep_apply (α : conwayAut θ) (a : GriessEven θ) :
    griessEvenRep θ α a =
      (Isometry.selfAdjointRepresentation leechLattice (conwayAutHom θ α) a.1,
        shortRep ℚ θ (Subgroup.inclusion (conwayAut_le_shortAut θ) α) a.2) := by
  simp [griessEvenRep]

/-- An automorphism of `Q_x` above the element `g` of `Co₁` acts on the component in `300_x` of
a vector of the even part of the Griess algebra as `g` does. -/
@[simp]
theorem fst_griessEvenRep_apply (α : conwayAut θ) (a : GriessEven θ) :
    (griessEvenRep θ α a).1 =
      Isometry.selfAdjointRepresentation leechLattice (conwayAutHom θ α) a.1 := by
  rw [griessEvenRep_apply]

/-- An automorphism `α` of `Q_x` above `Co₁` acts on the component in `98280_x` of a vector of
the even part of the Griess algebra by translation of functions along `α`. -/
@[simp]
theorem snd_griessEvenRep_apply (α : conwayAut θ) (a : GriessEven θ) :
    (griessEvenRep θ α a).2 =
      shortRep ℚ θ (Subgroup.inclusion (conwayAut_le_shortAut θ) α) a.2 := by
  rw [griessEvenRep_apply]

/-- An automorphism `α` of `Q_x` above the class in `Co₁` of an isometry `e` of the Leech
lattice carries the component `A` in `300_x` of a vector of the even part of the Griess algebra
to `e ∘ A ∘ e⁻¹`. -/
theorem coe_fst_griessEvenRep_apply {α : conwayAut θ} {e : Co0} (he : conwayAutHom θ α = e)
    (a : GriessEven θ) :
    ((griessEvenRep θ α a).1 : Module.End ℚ (Fin 24 → ℚ)) =
      (e : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj a.1 := by
  rw [fst_griessEvenRep_apply, he, Isometry.coe_selfAdjointRepresentation_mk_apply]

/-- The action of `α` on a function `f` of `98280_x` is the function `x ↦ f (α⁻¹ x)`. -/
theorem snd_griessEvenRep_apply_apply (α : conwayAut θ) (a : GriessEven θ)
    (x : DiagonalExtension θ) :
    ((griessEvenRep θ α a).2 : DiagonalExtension θ → ℚ) x =
      (a.2 : DiagonalExtension θ → ℚ) ((α : MulAut (DiagonalExtension θ))⁻¹ x) := by
  simp

/-- **The group `2^24.Co₁` acts on the even part of the Griess algebra by automorphisms of the
algebra.** -/
theorem griessEvenMul_griessEvenRep (α : conwayAut θ) (a b : GriessEven θ) :
    griessEvenMul θ (griessEvenRep θ α a) (griessEvenRep θ α b) =
      griessEvenRep θ α (griessEvenMul θ a b) := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  obtain ⟨e, he⟩ := QuotientGroup.mk_surjective (conwayAutHom θ α)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · -- Conjugation by `e` is multiplicative and carries the operator of `s` to that of `α s`.
    simp only [coe_fst_griessEvenRep_apply he.symm, coe_fst_griessEvenMul,
      snd_griessEvenRep_apply_apply, Module.End.mul_eq_comp, map_add, map_smul, map_sum,
      LinearEquiv.conj_comp, ← coe_shortOperator_conwayAut_apply he.symm]
    congr 2
    exact Fintype.sum_equiv (α : MulAut (DiagonalExtension θ))⁻¹.toEquiv _ _ fun s ↦ by simp
  · -- The traces are invariant under conjugation by `e`, and `α` preserves the short elements.
    have ht (A : Module.End ℚ (Fin 24 → ℚ)) :
        LinearMap.trace ℚ (Fin 24 → ℚ)
            ((e : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj A * shortOperator θ t) =
          LinearMap.trace ℚ (Fin 24 → ℚ)
            (A * shortOperator θ ((α : MulAut (DiagonalExtension θ))⁻¹ t)) := by
      simp only [Module.End.mul_eq_comp]
      rw [← LinearMap.trace_conj' (A ∘ₗ _) (e : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)),
        LinearEquiv.conj_comp, ← coe_shortOperator_conwayAut_apply he.symm,
        MulAut.apply_inv_self]
    have hs : (α : MulAut (DiagonalExtension θ))⁻¹ t ∈ shortElements θ ↔ t ∈ shortElements θ :=
      mem_shortAut_iff.mp (inv_mem (conwayAut_le_shortAut θ α.property)) t
    simp only [snd_griessEvenRep_apply_apply, snd_griessEvenMul_apply,
      coe_fst_griessEvenRep_apply he.symm, ht]
    congr 2
    by_cases h : t ∈ shortElements θ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hs.mpr h)]
      exact Fintype.sum_equiv (α : MulAut (DiagonalExtension θ))⁻¹.toEquiv _ _ fun s ↦ by simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (hs.not.mpr h)]

/-- **The form of the even part of the Griess algebra is invariant under the group
`2^24.Co₁`.** -/
theorem isInvariantForm_griessEvenRep :
    Representation.IsInvariantForm (griessEvenRep θ) (griessEvenForm θ) := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  refine Representation.isInvariantForm_iff.mpr fun α a b ↦ ?_
  obtain ⟨e, he⟩ := QuotientGroup.mk_surjective (conwayAutHom θ α)
  simp only [griessEvenForm_apply, coe_fst_griessEvenRep_apply he.symm,
    snd_griessEvenRep_apply_apply, Module.End.mul_eq_comp]
  rw [← LinearEquiv.conj_comp, LinearMap.trace_conj']
  congr 2
  exact Fintype.sum_equiv (α : MulAut (DiagonalExtension θ))⁻¹.toEquiv _ _ fun s ↦ by simp

/-- The group `2^24.Co₁` fixes the identity of the Griess algebra. -/
@[simp]
theorem griessEvenRep_griessEvenOne (α : conwayAut θ) :
    griessEvenRep θ α (griessEvenOne θ) = griessEvenOne θ := by
  obtain ⟨e, he⟩ := QuotientGroup.mk_surjective (conwayAutHom θ α)
  refine Prod.ext (Subtype.ext ?_) (by simp)
  rw [coe_fst_griessEvenRep_apply he.symm, coe_fst_griessEvenOne, map_smul,
    Module.End.one_eq_id, LinearEquiv.conj_id]

/-! ### The fixed vectors -/

/-- **The vectors of the even part of the Griess algebra fixed by the group `2^24.Co₁` are the
multiples of the identity of the algebra.** -/
theorem forall_griessEvenRep_apply_eq_iff {a : GriessEven θ} :
    (∀ α : conwayAut θ, griessEvenRep θ α a = a) ↔ ∃ c : ℚ, a = c • griessEvenOne θ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The component in `300_x` commutes with every isometry of the Leech lattice.
    obtain ⟨c, hc⟩ := (Co0.forall_apply_comm_iff
        (A := (a.1 : Module.End ℚ (Fin 24 → ℚ)))).mp fun e x ↦ by
      obtain ⟨α, hα⟩ := conwayAutHom_surjective θ (e : Co1)
      have he := coe_fst_griessEvenRep_apply hα a
      rw [h α] at he
      exact (LinearMap.congr_fun he (e x)).trans (by
        rw [LinearEquiv.conj_apply_apply, ← Isometry.coe_symm, Isometry.symm_apply_apply,
          Isometry.coe_toLinearEquiv])
    refine ⟨c * 4, Prod.ext (Subtype.ext (LinearMap.ext fun x ↦ ?_))
      (Subtype.ext (funext fun x ↦ ?_))⟩
    · simp [hc, coe_fst_griessEvenOne, smul_smul]
    · -- The component in `98280_x` is an odd function with the same value at `x` and at
      -- `x_{-1} * x`, because some automorphism above `Co₁` carries `x` to `x_{-1} * x`.
      suffices hx : (a.2 : DiagonalExtension θ → ℚ) x = 0 by simpa using hx
      by_cases hs : x ∈ shortElements θ
      · obtain ⟨α, hα⟩ := exists_conwayAut_apply_eq_of_mem_shortElements hs
          (ofLoop_neg_one_mul_mem_shortElements_iff.mpr hs)
        have hx := snd_griessEvenRep_apply_apply α a (DiagonalExtension.ofLoop (-1) * x)
        rw [h α, ← hα, MulAut.inv_apply_self, hα] at hx
        exact apply_eq_zero_of_mem_oddSupported_of_apply_map_eq a.2.property
          ((isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℚ))).isSMulRegular ℚ) hx
      · exact apply_eq_zero_of_mem_oddSupported a.2.property hs
  · rintro ⟨c, rfl⟩ α
    rw [map_smul, griessEvenRep_griessEvenOne]

/-! ### The action on the axes -/

/-- **An automorphism `α` of `Q_x` above `Co₁` carries the axis of a short element `r` to the
axis of `α r`.** -/
@[simp]
theorem griessEvenRep_griessAxis (α : conwayAut θ) (r : shortElements θ) :
    griessEvenRep θ α (griessAxis θ r) =
      griessAxis θ ⟨(α : MulAut (DiagonalExtension θ)) r,
        (mem_shortAut_iff.mp (conwayAut_le_shortAut θ α.property) r).mpr r.property⟩ :=
  Prod.ext (by simp [shortOperator_conwayAut_apply]) (by simp)

/-- **The automorphisms of `Q_x` above `Co₁` fixing the axis of a short element `r` are the
automorphisms fixing `r`.** -/
theorem griessEvenRep_griessAxis_eq_self_iff {α : conwayAut θ} {r : shortElements θ} :
    griessEvenRep θ α (griessAxis θ r) = griessAxis θ r ↔
      (α : MulAut (DiagonalExtension θ)) r = r := by
  rw [griessEvenRep_griessAxis, griessAxis_inj, Subtype.ext_iff]

/-- **The axes of the short elements of `Q_x` form one orbit of the group `2^24.Co₁`.** -/
theorem range_griessEvenRep_griessAxis (r : shortElements θ) :
    Set.range (fun α ↦ griessEvenRep θ α (griessAxis θ r)) = Set.range (griessAxis θ) := by
  refine Set.ext fun v ↦ ⟨?_, ?_⟩
  · rintro ⟨α, rfl⟩
    exact ⟨_, (griessEvenRep_griessAxis α r).symm⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨α, hα⟩ := exists_conwayAut_apply_eq_of_mem_shortElements r.property s.property
    exact ⟨α, (griessEvenRep_griessAxis α r).trans (congrArg (griessAxis θ) (Subtype.ext hα))⟩

/-- **There are `2 ^ 23 * |Co₂|` automorphisms of `Q_x` above `Co₁` fixing an axis of a short
element**, which is `354883595661213696000`. -/
theorem ncard_setOf_griessEvenRep_griessAxis_eq_self (r : shortElements θ) :
    {α : conwayAut θ | griessEvenRep θ α (griessAxis θ r) = griessAxis θ r}.ncard =
      354883595661213696000 := by
  have h : {α : conwayAut θ | griessEvenRep θ α (griessAxis θ r) = griessAxis θ r} =
      MulAction.stabilizer (conwayAut θ) (r : DiagonalExtension θ) :=
    Set.ext fun α ↦ by
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAut.smul_def]
      exact griessEvenRep_griessAxis_eq_self_iff
  rw [h, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
    natCard_stabilizer_conwayAut_of_mem_shortElements r.property]

end TauCeti.BinaryGolay
