/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Topology.Order.CylinderInclusion
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.Topology.Instances.AddCircle.Annulus

/-!
# The billiard ball map of a convex table on the closed cylinder

Let `γ` be a convex table of perimeter `ℓ`, with billiard lift `F(s, δ) = (s₁, δ₁)`
(`TauCeti.ConvexTable.billiardLift`). As `δ → 0` the ball leaves almost along the tangent and
lands almost at once, and as `δ → π` it lands just short of `γ(s + ℓ)`. So the restriction of `F`
to the open strip `ℝ × (0, π)` extends to a homeomorphism `F'` of the closed strip `ℝ × [0, π]`
(`TauCeti.ConvexTable.closedBilliardLift`), equal to the identity on `δ = 0`
(`TauCeti.ConvexTable.closedBilliardLift_zero`) and to `(s, π) ↦ (s + ℓ, π)` on `δ = π`
(`TauCeti.ConvexTable.closedBilliardLift_pi`), whose first coordinate `s₁(s, ·)` is strictly
increasing on `[0, π]` (`TauCeti.ConvexTable.strictMono_closedBilliardLift_fst`), and which
commutes with the deck translation `(s, δ) ↦ (s + ℓ, δ)`
(`TauCeti.ConvexTable.closedBilliardLift_add_period`). It agrees with
the billiard lift on the open strip (`TauCeti.ConvexTable.closedBilliardLift_of_mem_Ioo`) and on
`δ = 0` (`TauCeti.ConvexTable.billiardLift_zero`); on `δ = π` the billiard lift carries no
meaning.

Hence the billiard ball map `T` extends to a homeomorphism `T'` of the closed cylinder
`AddCircle ℓ × [0, π]` (`TauCeti.ConvexTable.closedBilliardHomeomorph`) fixing both boundary
circles pointwise (`TauCeti.ConvexTable.closedBilliardHomeomorph_zero`,
`TauCeti.ConvexTable.closedBilliardHomeomorph_pi`) and restricting to `T` on the phase cylinder
`AddCircle ℓ × (0, π)`, which is dense in it
(`TauCeti.ConvexTable.closedBilliardHomeomorph_cylinderInclusion`, in the coordinates
`AddCircle ℓ × ℝ` `TauCeti.ConvexTable.billiardMap_eq_closedBilliardHomeomorph`, and
`TauCeti.denseRange_cylinderInclusion`).

Both extensions are read off the underlying strictly convex billiard table through
`Ψ'(s, δ) = (s, cos δ)` (`TauCeti.cosIccHomeomorph`): `F' = Ψ'⁻¹ ∘ B' ∘ Ψ'`, where `B'` is its
next-collision map extended to the closed strip `ℝ × [-1, 1]`
(`TauCeti.StrictConvexBilliardTable.closedNextCollisionHomeomorph`), and `T'` is likewise its
billiard map extended to the closed cylinder `AddCircle ℓ × [-1, 1]`
(`TauCeti.StrictConvexBilliardTable.closedBilliardHomeomorph`) read through `Ψ'`. The statement is
topological, and holds for every table of class `C¹`.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Function Set Complex
open scoped ComplexConjugate

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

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

/-- The first coordinate of the inverse of the extended lift: the state `(s, δ)` comes from the
parameter `t - ℓ`, where `t` is the extended exit parameter of `(s, π - δ)`. -/
@[simp]
theorem closedBilliardLift_symm_apply_fst (x : ℝ × Icc 0 Real.pi) :
    (T.closedBilliardLift.symm x).1 = T.exitParam x.1 (Real.pi - x.2) - ℓ := by
  simp [closedBilliardLift, exitParam_def]

/-- The second coordinate of the inverse of the extended lift is the arccosine of minus the
extended next tangential component of `(s, -cos δ)`. -/
@[simp]
theorem coe_closedBilliardLift_symm_apply_snd (x : ℝ × Icc 0 Real.pi) :
    ((T.closedBilliardLift.symm x).2 : ℝ) =
      Real.arccos (-T.toStrictConvexBilliardTable.closedNextTangential x.1 (-Real.cos x.2)) := by
  simp [closedBilliardLift]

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

/-- The extended lift commutes with the deck translation `(s, δ) ↦ (s + ℓ, δ)`. -/
theorem closedBilliardLift_add_period (x : ℝ × Icc 0 Real.pi) :
    T.closedBilliardLift (x.1 + ℓ, x.2) =
      ((T.closedBilliardLift x).1 + ℓ, (T.closedBilliardLift x).2) := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  simpa using congrArg Real.arccos
    (T.toStrictConvexBilliardTable.closedNextTangential_add_period x.1 (Real.cos x.2))

/-- The inverse of the extended lift commutes with the deck translation `(s, δ) ↦ (s + ℓ, δ)`. -/
theorem closedBilliardLift_symm_add_period (x : ℝ × Icc 0 Real.pi) :
    T.closedBilliardLift.symm (x.1 + ℓ, x.2) =
      ((T.closedBilliardLift.symm x).1 + ℓ, (T.closedBilliardLift.symm x).2) := by
  refine T.closedBilliardLift.injective ?_
  rw [Homeomorph.apply_symm_apply]
  have h := T.closedBilliardLift_add_period (T.closedBilliardLift.symm x)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

/-- **The extended exit parameter `s₁(s, ·)` is strictly increasing on `[0, π]`.** -/
theorem strictMono_closedBilliardLift_fst (s : ℝ) :
    StrictMono fun δ : Icc 0 Real.pi => (T.closedBilliardLift (s, δ)).1 := fun a b hab => by
  simpa using T.strictMonoOn_exitParam s a.property b.property hab

/-! ### The closed cylinder -/

/-- **The closed cylinder.** The billiard ball map extends to a homeomorphism `T'` of the closed
cylinder `AddCircle ℓ × [0, π]`: the extended billiard map of the underlying strictly convex
billiard table read through `(θ, δ) ↦ (θ, cos δ)`. It fixes both boundary circles pointwise
(`TauCeti.ConvexTable.closedBilliardHomeomorph_zero`,
`TauCeti.ConvexTable.closedBilliardHomeomorph_pi`) and restricts to the billiard ball map on the
phase cylinder (`TauCeti.ConvexTable.closedBilliardHomeomorph_cylinderInclusion`). -/
def closedBilliardHomeomorph : AddCircle ℓ × Icc 0 Real.pi ≃ₜ AddCircle ℓ × Icc 0 Real.pi :=
  ((Homeomorph.refl (AddCircle ℓ)).prodCongr cosIccHomeomorph).trans
    (T.toStrictConvexBilliardTable.closedBilliardHomeomorph.trans
      ((Homeomorph.refl (AddCircle ℓ)).prodCongr cosIccHomeomorph).symm)

/-- The extended billiard map sends the class of `(s, δ)` to the class of its extended lift. -/
@[simp]
theorem closedBilliardHomeomorph_coe (s : ℝ) (δ : Icc 0 Real.pi) :
    T.closedBilliardHomeomorph ((s : AddCircle ℓ), δ) =
      (((T.closedBilliardLift (s, δ)).1 : AddCircle ℓ), (T.closedBilliardLift (s, δ)).2) := by
  -- The middle factor acts on `AddCircle T.toStrictConvexBilliardTable.period`, which is `ℓ` only
  -- up to unfolding the table, so `simp` cannot split the composite; `change` exposes it instead.
  -- For the same reason `simp` cannot project out of the outer `Prod.map`, whose argument lives in
  -- `AddCircle` of that period, so both coordinates close by unfolding the period to `ℓ`: `rfl` for
  -- the class of the exit parameter and `coe_cosIccHomeomorph_symm_apply` for the angle.
  change ((Homeomorph.refl (AddCircle ℓ)).prodCongr cosIccHomeomorph).symm
    (T.toStrictConvexBilliardTable.closedBilliardHomeomorph (s, cosIccHomeomorph δ)) = _
  rw [StrictConvexBilliardTable.coe_closedBilliardHomeomorph,
    StrictConvexBilliardTable.closedBilliardMap_coe]
  simp only [Homeomorph.prodCongr_symm, Homeomorph.refl_symm, Homeomorph.coe_prodCongr,
    Homeomorph.refl_apply, coe_cosIccHomeomorph_apply]
  ext
  · simp only [closedBilliardLift_apply_fst, exitParam_def]
    rfl
  · simp only [coe_closedBilliardLift_apply_snd]
    exact coe_cosIccHomeomorph_symm_apply _

/-- The inverse of the extended billiard map sends the class of `(s, δ)` to the class of the
inverse of its extended lift. -/
@[simp]
theorem closedBilliardHomeomorph_symm_coe (s : ℝ) (δ : Icc 0 Real.pi) :
    T.closedBilliardHomeomorph.symm ((s : AddCircle ℓ), δ) =
      (((T.closedBilliardLift.symm (s, δ)).1 : AddCircle ℓ),
        (T.closedBilliardLift.symm (s, δ)).2) := by
  -- As in `closedBilliardHomeomorph_coe`, the middle factor acts on `AddCircle` of the table's
  -- period, which is `ℓ` only up to unfolding the table: `change` exposes the composite, and both
  -- coordinates close by unfolding the period to `ℓ`, the first through `AddCircle.coe_period ℓ`.
  change ((Homeomorph.refl (AddCircle ℓ)).prodCongr cosIccHomeomorph).symm
    (T.toStrictConvexBilliardTable.closedBilliardHomeomorph.symm (s, cosIccHomeomorph δ)) = _
  rw [StrictConvexBilliardTable.coe_closedBilliardHomeomorph_symm,
    StrictConvexBilliardTable.closedBilliardMap_symm_coe]
  simp only [Homeomorph.prodCongr_symm, Homeomorph.refl_symm, Homeomorph.coe_prodCongr,
    Homeomorph.refl_apply, coe_cosIccHomeomorph_apply]
  ext
  · simp only [closedBilliardLift_symm_apply_fst, exitParam_def, Real.cos_pi_sub,
      QuotientAddGroup.mk_sub]
    exact (sub_eq_self.2 (AddCircle.coe_period ℓ)).symm
  · simp only [coe_closedBilliardLift_symm_apply_snd]
    exact coe_cosIccHomeomorph_symm_apply _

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
theorem closedBilliardHomeomorph_cylinderInclusion (x : AddCircle ℓ × Ioo 0 Real.pi) :
    T.closedBilliardHomeomorph (cylinderInclusion x) =
      cylinderInclusion (T.billiardHomeomorph x) := by
  obtain ⟨θ, δ⟩ := x
  induction θ using QuotientAddGroup.induction_on with | H s => ?_
  set δ' : Icc 0 Real.pi := inclusion Ioo_subset_Icc_self δ
  have h := T.closedBilliardLift_of_mem_Ioo s (δ := δ') δ.property
  have h₁ : (T.closedBilliardLift (s, δ')).1 = (T.billiardLift (s, δ)).1 := congrArg Prod.fst h
  have h₂ : ((T.closedBilliardLift (s, δ')).2 : ℝ) = (T.billiardLift (s, δ)).2 :=
    congrArg Prod.snd h
  rw [cylinderInclusion_apply, closedBilliardHomeomorph_coe, billiardHomeomorph_apply_mk,
    cylinderInclusion_apply]
  exact Prod.ext (congrArg ((↑) : ℝ → AddCircle ℓ) h₁) (Subtype.ext h₂)

/-- The inclusion of the phase cylinder semiconjugates the billiard ball map to its extension. -/
theorem semiconj_cylinderInclusion :
    Semiconj cylinderInclusion T.billiardHomeomorph T.closedBilliardHomeomorph :=
  fun x => (T.closedBilliardHomeomorph_cylinderInclusion x).symm

/-- If the extension of the billiard ball map fixes the circle `δ = c` pointwise, it preserves that
circle and its complement. -/
private theorem closedBilliardHomeomorph_snd_eq_iff {c : Icc 0 Real.pi}
    (hc : ∀ θ, T.closedBilliardHomeomorph (θ, c) = (θ, c)) (z : AddCircle ℓ × Icc 0 Real.pi) :
    (T.closedBilliardHomeomorph z).2 = c ↔ z.2 = c := by
  constructor <;> intro hz
  · have h1 : T.closedBilliardHomeomorph z =
        T.closedBilliardHomeomorph ((T.closedBilliardHomeomorph z).1, c) := by
      rw [hc]
      exact Prod.ext rfl hz
    exact congrArg Prod.snd (T.closedBilliardHomeomorph.injective h1)
  · have h1 : z = (z.1, c) := Prod.ext rfl hz
    rw [h1, hc]

/-- The extension of the billiard ball map to the closed cylinder preserves the circle `δ = 0` and
its complement. -/
@[simp]
theorem coe_closedBilliardHomeomorph_snd_eq_zero_iff (z : AddCircle ℓ × Icc 0 Real.pi) :
    ((T.closedBilliardHomeomorph z).2 : ℝ) = 0 ↔ (z.2 : ℝ) = 0 := by
  simpa only [Subtype.ext_iff] using
    T.closedBilliardHomeomorph_snd_eq_iff T.closedBilliardHomeomorph_zero z

/-- The extension of the billiard ball map to the closed cylinder preserves the circle `δ = π` and
its complement. -/
@[simp]
theorem coe_closedBilliardHomeomorph_snd_eq_pi_iff (z : AddCircle ℓ × Icc 0 Real.pi) :
    ((T.closedBilliardHomeomorph z).2 : ℝ) = Real.pi ↔ (z.2 : ℝ) = Real.pi := by
  simpa only [Subtype.ext_iff] using
    T.closedBilliardHomeomorph_snd_eq_iff T.closedBilliardHomeomorph_pi z

/-- On the phase cylinder the billiard ball map agrees with its extension to the closed
cylinder. -/
theorem billiardMap_eq_closedBilliardHomeomorph {z : AddCircle ℓ × Icc 0 Real.pi}
    (hz : (z.2 : ℝ) ∈ Ioo 0 Real.pi) : T.billiardMap (z.1, z.2) =
      ((T.closedBilliardHomeomorph z).1, ((T.closedBilliardHomeomorph z).2 : ℝ)) := by
  obtain ⟨θ, δ⟩ := z
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (prodMap_apply_coe_eq_of_lift (T.closedBilliardHomeomorph_coe s δ) (T.billiardMap_mk s hz)
    (T.closedBilliardLift_of_mem_Ioo s hz)).symm

end ConvexTable

end TauCeti
