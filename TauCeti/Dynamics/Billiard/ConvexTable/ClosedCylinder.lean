/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# The billiard ball map of a convex table on the closed cylinder

Let `γ` be a convex table of perimeter `ℓ`, with billiard lift `F(s, δ) = (s₁, δ₁)`
(`TauCeti.ConvexTable.billiardLift`). As `δ → 0` the ball leaves almost along the tangent and
lands almost at once, and as `δ → π` it lands just short of `γ(s + ℓ)`. So the restriction of `F`
to the open strip `ℝ × (0, π)` extends to a homeomorphism `F'` of the closed strip `ℝ × [0, π]`
(`TauCeti.ConvexTable.closedBilliardLift`), equal to the identity on `δ = 0`
(`TauCeti.ConvexTable.closedBilliardLift_zero`) and to `(s, π) ↦ (s + ℓ, π)` on `δ = π`
(`TauCeti.ConvexTable.closedBilliardLift_pi`), whose first coordinate `s₁(s, ·)` is strictly
increasing on `[0, π]` (`TauCeti.ConvexTable.strictMono_closedBilliardLift_fst`). It agrees with
the billiard lift on the open strip (`TauCeti.ConvexTable.closedBilliardLift_of_mem_Ioo`) and on
`δ = 0` (`TauCeti.ConvexTable.billiardLift_zero`); on `δ = π` the billiard lift carries no
meaning.

Hence the billiard ball map `T` extends to a homeomorphism `T'` of the closed cylinder
`AddCircle ℓ × [0, π]` (`TauCeti.ConvexTable.closedBilliardHomeomorph`) fixing both boundary
circles pointwise (`TauCeti.ConvexTable.closedBilliardHomeomorph_zero`,
`TauCeti.ConvexTable.closedBilliardHomeomorph_pi`) and restricting to `T` on the phase cylinder
`AddCircle ℓ × (0, π)`, which is dense in it
(`TauCeti.ConvexTable.closedBilliardHomeomorph_phaseCylinderInclusion`,
`TauCeti.denseRange_phaseCylinderInclusion`).

The extension is `F' = Ψ'⁻¹ ∘ B' ∘ Ψ'`, where `B'` is the next-collision map of the underlying
strictly convex billiard table extended to the closed strip `ℝ × [-1, 1]`
(`TauCeti.StrictConvexBilliardTable.closedNextCollisionHomeomorph`) and `Ψ'(s, δ) = (s, cos δ)`
(`TauCeti.cosIccHomeomorph`): the statement is topological, and holds for every table of class
`C¹`.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Function Set Complex
open scoped ComplexConjugate

namespace TauCeti

/-- The cosine as a homeomorphism from `[0, π]` onto `[-1, 1]`, with inverse the arccosine. -/
def cosIccHomeomorph : Icc 0 Real.pi ≃ₜ Icc (-1 : ℝ) 1 where
  toFun δ := ⟨Real.cos δ, Real.neg_one_le_cos _, Real.cos_le_one _⟩
  invFun v := ⟨Real.arccos v, Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  left_inv δ := Subtype.ext (Real.arccos_cos δ.property.1 δ.property.2)
  right_inv v := Subtype.ext (Real.cos_arccos v.property.1 v.property.2)
  continuous_toFun := (Real.continuous_cos.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (Real.continuous_arccos.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_cosIccHomeomorph_apply (δ : Icc 0 Real.pi) :
    (cosIccHomeomorph δ : ℝ) = Real.cos δ :=
  (rfl)

@[simp]
theorem coe_cosIccHomeomorph_symm_apply (v : Icc (-1 : ℝ) 1) :
    (cosIccHomeomorph.symm v : ℝ) = Real.arccos v :=
  (rfl)

/-- The inclusion of the phase cylinder `AddCircle ℓ × (0, π)` in the closed cylinder
`AddCircle ℓ × [0, π]`. -/
def phaseCylinderInclusion (ℓ : ℝ) : AddCircle ℓ × Ioo 0 Real.pi → AddCircle ℓ × Icc 0 Real.pi :=
  Prod.map id (inclusion Ioo_subset_Icc_self)

@[simp]
theorem phaseCylinderInclusion_apply (ℓ : ℝ) (x : AddCircle ℓ × Ioo 0 Real.pi) :
    phaseCylinderInclusion ℓ x = (x.1, inclusion Ioo_subset_Icc_self x.2) :=
  (rfl)

theorem phaseCylinderInclusion_injective (ℓ : ℝ) : Injective (phaseCylinderInclusion ℓ) :=
  injective_id.prodMap (inclusion_injective _)

theorem continuous_phaseCylinderInclusion (ℓ : ℝ) : Continuous (phaseCylinderInclusion ℓ) :=
  continuous_id.prodMap (continuous_inclusion Ioo_subset_Icc_self)

/-- The phase cylinder is dense in the closed cylinder. -/
theorem denseRange_phaseCylinderInclusion (ℓ : ℝ) : DenseRange (phaseCylinderInclusion ℓ) :=
  denseRange_id.prodMap
    ((denseRange_inclusion_iff _).2 (closure_Ioo Real.pi_pos.ne).symm.subset)

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-! ### The billiard lift on the line `δ = 0` -/

/-- **The billiard lift on the line `δ = 0`** is the identity: every point of the curve lies to
the left of the tangent line, so `s₁ = s`, and `δ₁ = arccos 1 = 0`. -/
theorem billiardLift_zero (s : ℝ) : T.billiardLift (s, 0) = (s, 0) := by
  have hset : {t | t ∈ Ioo s (s + ℓ) ∧
      0 ≤ (conj (exp ((0 : ℝ) * I) * deriv T s) * (T t - T s)).im} = Ioo s (s + ℓ) := by
    refine Set.ext fun t => and_iff_left_of_imp fun ht => ?_
    have hne : (s : AddCircle ℓ) ≠ t := fun h =>
      ht.1.ne (T.injOn_Ico s ⟨le_rfl, lt_add_of_pos_right s Fact.out⟩ ⟨ht.1.le, ht.2⟩
        ((T.apply_eq_apply_iff).2 h))
    simpa using (T.im_conj_deriv_mul_sub_pos hne).le
  have hpos : s < s + ℓ := lt_add_of_pos_right s Fact.out
  rw [billiardLift_def]
  simp only
  rw [hset, csInf_Ioo hpos]
  refine Prod.ext rfl ?_
  simp only [ofReal_zero, zero_mul, exp_zero, one_mul]
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_deriv]
  simp

/-! ### The closed strip -/

/-- **The billiard lift on the closed strip** `ℝ × [0, π]`: the homeomorphism `F' = Ψ'⁻¹ ∘ B' ∘ Ψ'`,
where `B'` is the extended next-collision map of the underlying strictly convex billiard table
and `Ψ'(s, δ) = (s, cos δ)`. It agrees with the billiard lift on the open strip
(`TauCeti.ConvexTable.closedBilliardLift_of_mem_Ioo`), is the identity on `δ = 0` and the deck
translation `(s, π) ↦ (s + ℓ, π)` on `δ = π`. -/
def closedBilliardLift : ℝ × Icc 0 Real.pi ≃ₜ ℝ × Icc 0 Real.pi :=
  ((Homeomorph.refl ℝ).prodCongr cosIccHomeomorph).trans
    (T.toStrictConvexBilliardTable.closedNextCollisionHomeomorph.trans
      ((Homeomorph.refl ℝ).prodCongr cosIccHomeomorph).symm)

/-- The first coordinate of the extended lift is the exit parameter. -/
@[simp]
theorem closedBilliardLift_apply_fst (x : ℝ × Icc 0 Real.pi) :
    (T.closedBilliardLift x).1 = T.exitParam x.1 x.2 := by
  simp [closedBilliardLift, exitParam_def,
    StrictConvexBilliardTable.closedNextCollisionEquiv_apply]

/-- The second coordinate of the extended lift is the arccosine of the extended next tangential
component. -/
@[simp]
theorem coe_closedBilliardLift_apply_snd (x : ℝ × Icc 0 Real.pi) :
    ((T.closedBilliardLift x).2 : ℝ) =
      Real.arccos (T.toStrictConvexBilliardTable.closedNextTangential x.1 (Real.cos x.2)) := by
  simp [closedBilliardLift, StrictConvexBilliardTable.closedNextCollisionEquiv_apply]

/-- **The extended lift agrees with the billiard lift on the open strip.** -/
theorem closedBilliardLift_of_mem_Ioo (s : ℝ) {δ : Icc 0 Real.pi} (hδ : (δ : ℝ) ∈ Ioo 0 Real.pi) :
    ((T.closedBilliardLift (s, δ)).1, ((T.closedBilliardLift (s, δ)).2 : ℝ)) =
      T.billiardLift (s, δ) := by
  refine Prod.ext ?_ ?_
  · rw [closedBilliardLift_apply_fst, T.billiardLift_fst hδ]
  · have h := T.billiardLift_snd_mem_Ioo (s := s) hδ
    rw [coe_closedBilliardLift_apply_snd,
      StrictConvexBilliardTable.closedNextTangential_of_mem_Ioo _ (Real.mapsTo_cos_Ioo hδ),
      ← T.cos_billiardLift_snd hδ, Real.arccos_cos h.1.le h.2.le]

/-- The extended lift is the identity on the line `δ = 0`. -/
@[simp]
theorem closedBilliardLift_zero (s : ℝ) :
    T.closedBilliardLift (s, ⟨0, le_rfl, Real.pi_pos.le⟩) = (s, ⟨0, le_rfl, Real.pi_pos.le⟩) := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  simp [StrictConvexBilliardTable.closedNextTangential_one]

/-- The extended lift is the deck translation `(s, π) ↦ (s + ℓ, π)` on the line `δ = π`. -/
@[simp]
theorem closedBilliardLift_pi (s : ℝ) :
    T.closedBilliardLift (s, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) =
      (s + ℓ, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  simp [StrictConvexBilliardTable.closedNextTangential_neg_one]

/-- On the line `δ = 0` the billiard lift is the extended lift. -/
theorem closedBilliardLift_zero_eq_billiardLift (s : ℝ) :
    ((T.closedBilliardLift (s, ⟨0, le_rfl, Real.pi_pos.le⟩)).1,
        ((T.closedBilliardLift (s, ⟨0, le_rfl, Real.pi_pos.le⟩)).2 : ℝ)) =
      T.billiardLift (s, 0) := by
  rw [closedBilliardLift_zero, billiardLift_zero]

/-- The extended lift commutes with the deck translation `s ↦ s + ℓ`. -/
theorem closedBilliardLift_add_period (s : ℝ) (δ : Icc 0 Real.pi) :
    T.closedBilliardLift (s + ℓ, δ) =
      ((T.closedBilliardLift (s, δ)).1 + ℓ, (T.closedBilliardLift (s, δ)).2) := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  have h := T.toStrictConvexBilliardTable.closedNextTangential_add_period s (Real.cos δ)
  rw [toStrictConvexBilliardTable_period] at h
  simp only [coe_closedBilliardLift_apply_snd, h]

/-- **The extended exit parameter `s₁(s, ·)` is strictly increasing on `[0, π]`.** -/
theorem strictMono_closedBilliardLift_fst (s : ℝ) :
    StrictMono fun δ : Icc 0 Real.pi => (T.closedBilliardLift (s, δ)).1 := fun a b hab => by
  simpa using T.strictMonoOn_exitParam s a.property b.property hab

/-! ### The closed cylinder -/

/-- **The closed cylinder.** The billiard ball map extends to a homeomorphism `T'` of the closed
cylinder `AddCircle ℓ × [0, π]`, induced by the extended lift. It fixes both boundary circles
pointwise (`TauCeti.ConvexTable.closedBilliardHomeomorph_zero`,
`TauCeti.ConvexTable.closedBilliardHomeomorph_pi`) and restricts to the billiard ball map on the
phase cylinder (`TauCeti.ConvexTable.closedBilliardHomeomorph_phaseCylinderInclusion`). -/
def closedBilliardHomeomorph : AddCircle ℓ × Icc 0 Real.pi ≃ₜ AddCircle ℓ × Icc 0 Real.pi where
  toEquiv := AddCircle.prodEquivOfLift T.closedBilliardLift.toEquiv T.closedBilliardLift_add_period
  continuous_toFun := AddCircle.continuous_prod_of_lift T.closedBilliardLift.continuous
    fun _ _ => AddCircle.prodEquivOfLift_coe _ _ _ _
  continuous_invFun := AddCircle.continuous_prod_of_lift T.closedBilliardLift.symm.continuous
    fun _ _ => AddCircle.prodEquivOfLift_symm_coe _ _ _ _

/-- The extended billiard map sends the class of `(s, δ)` to the class of its extended lift. -/
@[simp]
theorem closedBilliardHomeomorph_coe (s : ℝ) (δ : Icc 0 Real.pi) :
    T.closedBilliardHomeomorph ((s : AddCircle ℓ), δ) =
      (((T.closedBilliardLift (s, δ)).1 : AddCircle ℓ), (T.closedBilliardLift (s, δ)).2) :=
  AddCircle.prodEquivOfLift_coe _ _ _ _

/-- The extended billiard map fixes the boundary circle `δ = 0` pointwise. -/
@[simp]
theorem closedBilliardHomeomorph_zero (θ : AddCircle ℓ) :
    T.closedBilliardHomeomorph (θ, ⟨0, le_rfl, Real.pi_pos.le⟩) =
      (θ, ⟨0, le_rfl, Real.pi_pos.le⟩) := by
  induction θ using QuotientAddGroup.induction_on with | H s => ?_
  rw [closedBilliardHomeomorph_coe, closedBilliardLift_zero]

/-- The extended billiard map fixes the boundary circle `δ = π` pointwise. -/
@[simp]
theorem closedBilliardHomeomorph_pi (θ : AddCircle ℓ) :
    T.closedBilliardHomeomorph (θ, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) =
      (θ, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) := by
  induction θ using QuotientAddGroup.induction_on with | H s => ?_
  rw [closedBilliardHomeomorph_coe, closedBilliardLift_pi, AddCircle.coe_add_period]

/-- **On the phase cylinder the extended billiard map is the billiard ball map.** -/
theorem closedBilliardHomeomorph_phaseCylinderInclusion (x : AddCircle ℓ × Ioo 0 Real.pi) :
    T.closedBilliardHomeomorph (phaseCylinderInclusion ℓ x) =
      phaseCylinderInclusion ℓ (T.billiardHomeomorph x) := by
  obtain ⟨θ, δ⟩ := x
  induction θ using QuotientAddGroup.induction_on with | H s => ?_
  set δ' : Icc 0 Real.pi := inclusion Ioo_subset_Icc_self δ
  have h := T.closedBilliardLift_of_mem_Ioo s (δ := δ') δ.property
  have h₁ : (T.closedBilliardLift (s, δ')).1 = (T.billiardLift (s, δ)).1 := congrArg Prod.fst h
  have h₂ : ((T.closedBilliardLift (s, δ')).2 : ℝ) = (T.billiardLift (s, δ)).2 :=
    congrArg Prod.snd h
  rw [phaseCylinderInclusion_apply, closedBilliardHomeomorph_coe, billiardHomeomorph_apply_mk,
    phaseCylinderInclusion_apply]
  exact Prod.ext (congrArg ((↑) : ℝ → AddCircle ℓ) h₁) (Subtype.ext h₂)

/-- The inclusion of the phase cylinder semiconjugates the billiard ball map to its extension. -/
theorem semiconj_phaseCylinderInclusion :
    Semiconj (phaseCylinderInclusion ℓ) T.billiardHomeomorph T.closedBilliardHomeomorph :=
  fun x => (T.closedBilliardHomeomorph_phaseCylinderInclusion x).symm

end ConvexTable

end TauCeti
