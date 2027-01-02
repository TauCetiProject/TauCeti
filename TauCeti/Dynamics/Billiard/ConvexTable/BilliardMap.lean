/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.OrientedLine.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Dynamics.Billiard.GeneratingFunction
import TauCeti.Dynamics.Billiard.Inverse
import TauCeti.Topology.Instances.AddCircle.Annulus

/-!
# The billiard ball map of a convex table in the coordinates `(s, δ)`

Let `γ` be a convex table with unit tangent `τ` and perimeter `ℓ`. A state `(s, δ)` with
`δ ∈ (0, π)` is the unit vector `e = exp(iδ) τ(s)` based at `γ(s)`. The ball leaves `γ(s)` along
`e`, hits the curve again at `γ(s₁)`, and is reflected there; the next state is `(s₁, δ₁)`, where
`δ₁` is the angle from `τ(s₁)` to the reflected direction.

This file defines

* `TauCeti.ConvexTable.billiardLift`, a self-map of `ℝ × ℝ`: `s₁` is the infimum of the
  parameters `t ∈ (s, s + ℓ)` whose point `γ(t)` lies on or to the left of the oriented line
  through `γ(s)` in the direction `e`, and `δ₁ = arccos ⟨e, τ(s₁)⟩`;
* `TauCeti.ConvexTable.billiardMap`, the induced self-map of `AddCircle ℓ × ℝ`, computed through
  the representative of `s` in `[0, ℓ)`;
* `TauCeti.ConvexTable.billiardHomeomorph`, the billiard ball map `T` as a homeomorphism of the
  phase cylinder `A = AddCircle ℓ × (0, π)`, and `TauCeti.phaseReversal`, the time reversal
  `I(s, δ) = (s, π − δ)`.

Off the strip `0 < δ < π` the values of the lift and of the map carry no meaning, but they are
explicit: the lift is the identity on the line `δ = 0` (`TauCeti.ConvexTable.billiardLift_zero`),
depends on `δ` only through `exp(iδ)` (`TauCeti.ConvexTable.billiardLift_add_int_mul_two_pi`), and
its exit parameter is `s` when `sin δ < 0` (`TauCeti.ConvexTable.billiardLift_fst_of_sin_neg`) and
the junk value `0` when `cos δ = -1` (`TauCeti.ConvexTable.billiardLift_fst_of_cos_eq_neg_one`);
`TauCeti.ConvexTable.billiardLift_fst_eq_ite` gathers the cases. On the strip:

* `TauCeti.ConvexTable.billiardLift_fst`: `s₁` is the exit parameter
  `TauCeti.ConvexTable.exitParam` of the chord, so `s < s₁ < s + ℓ`; the parameters of the
  defining set are exactly `[s₁, s + ℓ)`
  (`TauCeti.ConvexTable.setOf_im_conj_mul_sub_nonneg_eq`);
* `TauCeti.ConvexTable.billiardLift_snd_mem_Ioo`: `δ₁ ∈ (0, π)`, and
  `TauCeti.ConvexTable.cos_billiardLift_snd`: `cos δ₁` is the next tangential component of the
  billiard table `T.toStrictConvexBilliardTable`, so the lift is the next-collision map of that
  table read through `(s, δ) ↦ (s, cos δ)`;
* the reflection law `τ(s₁) = exp(iδ₁) e` (`TauCeti.ConvexTable.deriv_billiardLift_fst`): the
  outgoing direction `exp(iδ₁) τ(s₁)` is the mirror image `τ(s₁)² conj e` of `e` in the tangent
  line at `γ(s₁)` (`TauCeti.ConvexTable.exp_mul_I_mul_deriv_billiardLift_fst`);
* `∂s₁/∂δ = L / sin δ₁ > 0` with `L = |γ(s₁) − γ(s)|` (`TauCeti.ConvexTable.hasDerivAt_exitParam`,
  `TauCeti.ConvexTable.deriv_exitParam_pos`);
* equivariance under the deck translations (`TauCeti.ConvexTable.billiardLift_add_zsmul`), so the
  billiard map is the quotient of the lift (`TauCeti.ConvexTable.billiardMap_mk`);
* naturality under `TauCeti.ConvexTable.shift`: translating the base coordinate conjugates the
  shifted lift to the original lift (`TauCeti.ConvexTable.eqOn_billiardLift_shift_comp`), with
  coordinate formula `TauCeti.ConvexTable.billiardLift_shift`;
* time reversal: `I ∘ T` reverses the oriented line of a state,
  `Λ(I(T(s, δ))) = −Λ(s, δ)` (`TauCeti.ConvexTable.orientedLine_billiardLift_fst_pi_sub`), and on
  the strip `F(I(F(s, δ))) = (s + ℓ, π − δ)`
  (`TauCeti.ConvexTable.billiardLift_billiardLift_fst_pi_sub`), so the lift is invertible on the
  strip with inverse `(s, δ) ↦ (s₁ − ℓ, π − δ₁)`, `(s₁, δ₁) = F(s, π − δ)`
  (`TauCeti.ConvexTable.billiardLiftInv`).

Since the oriented line `Λ` of a state is a homeomorphism from `A` onto the oriented lines meeting
the interior of the table (`TauCeti.ConvexTable.orientedLineHomeomorph`), and reversing the
orientation preserves those lines, `T = I ∘ Λ⁻¹ ∘ R ∘ Λ` is a homeomorphism of `A` for every table
of class `C¹`, with inverse `I ∘ T ∘ I` (`TauCeti.ConvexTable.billiardHomeomorph_symm`); no
derivative of the map enters. In the coordinates `AddCircle ℓ × ℝ`, the map `T` is injective on `A`
(`TauCeti.ConvexTable.injOn_billiardMap`), maps `A` onto itself
(`TauCeti.ConvexTable.image_billiardMap_univ_prod_Ioo`), and satisfies `T (I (T x)) = I x` on `A`
(`TauCeti.ConvexTable.billiardMap_billiardMap_fst_pi_sub`).

On the circle of radius `R`, `F(s, δ) = (s + 2Rδ, δ)` (`TauCeti.ConvexTable.billiardLift_circle`),
so `T(s, δ) = (s + 2Rδ, δ)` (`TauCeti.ConvexTable.billiardHomeomorph_circle_mk`, and
`TauCeti.ConvexTable.billiardMap_circle_mk` in the coordinates `AddCircle ℓ × ℝ`).

## References

* Serge Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American
  Mathematical Society, 2005, Chapter 3.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.2.
* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set Filter Topology Complex
open scoped ComplexConjugate

namespace TauCeti

/-! ### Time reversal of the phase cylinder -/

/-- The **time reversal** `I(s, δ) = (s, π − δ)` of the phase cylinder `AddCircle ℓ × (0, π)`. -/
def phaseReversal (ℓ : ℝ) : AddCircle ℓ × Ioo 0 Real.pi ≃ₜ AddCircle ℓ × Ioo 0 Real.pi :=
  (Homeomorph.refl _).prodCongr <| (Homeomorph.subLeft Real.pi).subtype fun _ =>
    sub_mem_Ioo_zero_iff_right.symm

@[simp]
theorem phaseReversal_apply_fst (ℓ : ℝ) (x : AddCircle ℓ × Ioo 0 Real.pi) :
    (phaseReversal ℓ x).1 = x.1 :=
  (rfl)

@[simp]
theorem coe_phaseReversal_apply_snd (ℓ : ℝ) (x : AddCircle ℓ × Ioo 0 Real.pi) :
    ((phaseReversal ℓ x).2 : ℝ) = Real.pi - x.2 :=
  (rfl)

@[simp]
theorem phaseReversal_phaseReversal (ℓ : ℝ) (x : AddCircle ℓ × Ioo 0 Real.pi) :
    phaseReversal ℓ (phaseReversal ℓ x) = x :=
  Prod.ext rfl (Subtype.ext (by simp))

@[simp]
theorem phaseReversal_symm (ℓ : ℝ) : (phaseReversal ℓ).symm = phaseReversal ℓ :=
  Homeomorph.ext fun x => (phaseReversal ℓ).symm_apply_eq.2 (phaseReversal_phaseReversal ℓ x).symm

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-! ### The lift and the map -/

/-- The **billiard lift** of a convex table, a self-map of `ℝ × ℝ` in the coordinates `(s, δ)`.
For the unit vector `e = exp(iδ) τ(s)` at `γ(s)`, the parameter `s₁` is the infimum of the
`t ∈ (s, s + ℓ)` such that `γ(t)` lies on or to the left of the oriented line through `γ(s)` in
the direction `e`, that is `e × (γ(t) − γ(s)) ≥ 0`, and the angle is `δ₁ = arccos ⟨e, τ(s₁)⟩`.
On the strip `0 < δ < π` this is the billiard map `(s, δ) ↦ (s₁, δ₁)` normalised by
`s < s₁ < s + ℓ` (`TauCeti.ConvexTable.billiardLift_fst`); off the strip its values carry no
meaning. -/
def billiardLift (p : ℝ × ℝ) : ℝ × ℝ :=
  let e : ℂ := exp (p.2 * I) * deriv T p.1
  let s₁ : ℝ := sInf {t | t ∈ Ioo p.1 (p.1 + ℓ) ∧ 0 ≤ (conj e * (T t - T p.1)).im}
  (s₁, Real.arccos (conj e * deriv T s₁).re)

/-- The **billiard map** of a convex table, the self-map of `AddCircle ℓ × ℝ` induced by
`TauCeti.ConvexTable.billiardLift` through the representative of the first coordinate in
`[0, ℓ)`. Its restriction to the phase cylinder `AddCircle ℓ × (0, π)` is the billiard ball map
(`TauCeti.ConvexTable.billiardMap_mk`, `TauCeti.ConvexTable.coe_billiardHomeomorph_apply`); its
values off the phase cylinder carry no meaning. -/
def billiardMap (x : AddCircle ℓ × ℝ) : AddCircle ℓ × ℝ :=
  let q := T.billiardLift ((AddCircle.equivIco ℓ 0 x.1 : ℝ), x.2)
  ((q.1 : AddCircle ℓ), q.2)

theorem billiardLift_def (p : ℝ × ℝ) :
    T.billiardLift p =
      (sInf {t | t ∈ Ioo p.1 (p.1 + ℓ) ∧
          0 ≤ (conj (exp (p.2 * I) * deriv T p.1) * (T t - T p.1)).im},
        Real.arccos (conj (exp (p.2 * I) * deriv T p.1) * deriv T (sInf {t | t ∈ Ioo p.1 (p.1 + ℓ) ∧
          0 ≤ (conj (exp (p.2 * I) * deriv T p.1) * (T t - T p.1)).im})).re) :=
  (rfl)

theorem billiardMap_def (x : AddCircle ℓ × ℝ) :
    T.billiardMap x =
      (((T.billiardLift ((AddCircle.equivIco ℓ 0 x.1 : ℝ), x.2)).1 : AddCircle ℓ),
        (T.billiardLift ((AddCircle.equivIco ℓ 0 x.1 : ℝ), x.2)).2) :=
  (rfl)

/-- The first coordinate of the billiard lift is the infimum of the `t ∈ (s, s + ℓ)` with `γ(t)`
on or to the left of the oriented line through `γ(s)` in the direction `e = exp(iδ) τ(s)`. -/
theorem billiardLift_fst_eq_sInf (s δ : ℝ) :
    (T.billiardLift (s, δ)).1 =
      sInf {t | t ∈ Ioo s (s + ℓ) ∧ 0 ≤ (conj (exp (δ * I) * deriv T s) * (T t - T s)).im} :=
  (rfl)

/-- The second coordinate of the billiard lift is `arccos ⟨e, τ(s₁)⟩`, with `e = exp(iδ) τ(s)` and
`s₁` the first coordinate. -/
theorem billiardLift_snd_eq_arccos (s δ : ℝ) :
    (T.billiardLift (s, δ)).2 =
      Real.arccos (conj (exp (δ * I) * deriv T s) * deriv T (T.billiardLift (s, δ)).1).re :=
  (rfl)

/-- **The billiard lift on the line `δ = 0`** is the identity: every point of the curve lies to
the left of the tangent line, so `s₁ = s`, and `δ₁ = arccos 1 = 0`. -/
@[simp]
theorem billiardLift_zero (s : ℝ) : T.billiardLift (s, 0) = (s, 0) := by
  have h₁ : (T.billiardLift (s, 0)).1 = s := by
    rw [billiardLift_fst_eq_sInf]
    refine (congrArg sInf (Set.ext fun t => and_iff_left_of_imp fun ht => ?_)).trans
      (csInf_Ioo (lt_add_of_pos_right s (Fact.out : 0 < ℓ)))
    simpa using (T.im_conj_deriv_mul_sub_pos_of_mem_Ioo ht).le
  refine Prod.ext h₁ ?_
  rw [billiardLift_snd_eq_arccos, h₁]
  simp [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]

/-! ### The exit parameter as an infimum -/

/-- The unit vector `e = exp(iδ) τ(s)` satisfies `conj e * e = 1`. -/
theorem conj_exp_mul_deriv_mul_self (s δ : ℝ) :
    conj (exp (δ * I) * deriv T s) * (exp (δ * I) * deriv T s) = 1 := by
  rw [← coe_orientedLine_fst, Circle.conj_coe_mul_self]

/-- The exit point `γ(s₁)` lies on the line through `γ(s)` in the direction
`e = exp(iδ) τ(s)`: on the strip, `e × (γ(s₁) − γ(s)) = 0`. -/
theorem im_conj_exp_mul_deriv_mul_apply_exitParam_sub {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (conj (exp (δ * I) * deriv T s) * (T (T.exitParam s δ) - T s)).im = 0 := by
  rw [T.apply_exitParam_sub_eq_norm_smul hδ, real_smul, mul_left_comm, im_ofReal_mul,
    T.conj_exp_mul_deriv_mul_self, one_im, mul_zero]

/-- The signed height `e × (γ(t) − γ(s))` of `γ(t)` over the line through `γ(s)` in the
direction `e` has derivative `e × τ(t)` in `t`. -/
private theorem hasDerivAt_im_conj_mul_sub (e : ℂ) (s t : ℝ) :
    HasDerivAt (fun t => (conj e * (T t - T s)).im) (conj e * deriv T t).im t := by
  simpa only [comp_def, imCLM_apply] using imCLM.hasFDerivAt.comp_hasDerivAt t
    (((T.hasDerivAt t).sub_const (T s)).const_mul (conj e))

/-- The chord leaves the table transversally: at the exit point `γ(s₁)` of the state `(s, δ)`,
`e × τ(s₁) > 0`. -/
private theorem im_conj_mul_deriv_exitParam_pos {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    0 < (conj (exp (δ * I) * deriv T s) * deriv T (T.exitParam s δ)).im := by
  have h := T.toStrictConvexBilliardTable.areaForm_deriv_nextParam_outgoingDir_neg
    (s := s) (Real.mapsTo_cos_Ioo hδ)
  rw [Complex.areaForm, T.toStrictConvexBilliardTable_outgoingDir_cos (Ioo_subset_Icc_self hδ),
    ← exitParam_eq_nextParam T hδ, coe_toStrictConvexBilliardTable] at h
  have h' : conj (exp (δ * I) * deriv T s) * deriv T (T.exitParam s δ) =
      conj (conj (deriv T (T.exitParam s δ)) * (exp (δ * I) * deriv T s)) := by
    simp only [map_mul, conj_conj]
    ring
  rw [h', conj_im]
  linarith

/-- For a state `(s, δ)` of the strip, a parameter `t ∈ (s, s + ℓ)` has `γ(t)` on or to the left
of the oriented line through `γ(s)` in the direction `e = exp(iδ) τ(s)` exactly when it is at
least the exit parameter `s₁`. -/
theorem im_conj_mul_sub_nonneg_iff {s δ t : ℝ} (hδ : δ ∈ Ioo 0 Real.pi)
    (ht : t ∈ Ioo s (s + ℓ)) :
    0 ≤ (conj (exp (δ * I) * deriv T s) * (T t - T s)).im ↔ T.exitParam s δ ≤ t := by
  set e := exp (δ * I) * deriv T s
  set s₁ := T.exitParam s δ
  set f : ℝ → ℝ := fun t => (conj e * (T t - T s)).im
  have hs₁ : s₁ ∈ Ioo s (s + ℓ) := T.exitParam_mem_Ioo hδ
  have hf : Continuous f := continuous_iff_continuousAt.2 fun t =>
    (T.hasDerivAt_im_conj_mul_sub e s t).continuousAt
  -- In `(s, s + ℓ)` the height vanishes only at `s₁`, where it crosses zero upwards.
  have hf₁ : f s₁ = 0 := T.im_conj_exp_mul_deriv_mul_apply_exitParam_sub hδ
  have hzero : ∀ u ∈ Ioo s (s + ℓ), f u = 0 → u = s₁ := fun u hu hfu => by
    have hmem : T u ∈ orientedLineSet (T.orientedLine s δ) := by
      rw [mem_orientedLineSet, ← mem_orientedLineSet.1 (T.apply_mem_orientedLineSet s δ),
        coe_orientedLine_fst, ← sub_eq_zero, ← sub_im, ← mul_sub]
      exact hfu
    rw [orientedLineSet_eq_range (T.apply_mem_orientedLineSet s δ)] at hmem
    obtain ⟨r, hr⟩ := hmem
    exact T.eq_exitParam hδ hu (r := r) (by rw [← hr, coe_orientedLine_fst])
  have hcross : ∀ {a b : ℝ}, Icc a b ⊆ Ioo s (s + ℓ) → ∀ u ∈ Icc a b, f u = 0 →
      HasDerivAt f (conj e * deriv T u).im u ∧ 0 < (conj e * deriv T u).im := fun hab u hu hfu => by
    obtain rfl := hzero u (hab hu) hfu
    exact ⟨T.hasDerivAt_im_conj_mul_sub e s _, T.im_conj_mul_deriv_exitParam_pos hδ⟩
  refine ⟨fun h => not_lt.1 fun hlt => ?_, fun h => ?_⟩
  · have hsub : Icc t s₁ ⊆ Ioo s (s + ℓ) := Icc_subset_Ioo ht.1 hs₁.2
    exact h.not_gt (image_lt_of_deriv_pos_boundary hf.continuousOn (hcross hsub) hf₁.le
      ⟨le_rfl, hlt⟩)
  · rcases h.eq_or_lt with rfl | hlt
    · exact hf₁.ge
    have hsub : Icc s₁ t ⊆ Ioo s (s + ℓ) := Icc_subset_Ioo hs₁.1 ht.2
    exact (lt_image_of_deriv_pos_boundary hf.continuousOn (hcross hsub) hf₁.ge
      ⟨hlt, le_rfl⟩).le

/-- For a state `(s, δ)` of the strip, the parameters `t ∈ (s, s + ℓ)` with `γ(t)` on or to the
left of the oriented line through `γ(s)` in the direction `exp(iδ) τ(s)` form the interval
`[s₁, s + ℓ)`, where `s₁` is the exit parameter. -/
theorem setOf_im_conj_mul_sub_nonneg_eq {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    {t | t ∈ Ioo s (s + ℓ) ∧ 0 ≤ (conj (exp (δ * I) * deriv T s) * (T t - T s)).im} =
      Ico (T.exitParam s δ) (s + ℓ) := by
  ext t
  refine ⟨fun ⟨ht, h⟩ => ⟨(T.im_conj_mul_sub_nonneg_iff hδ ht).1 h, ht.2⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  have ht : t ∈ Ioo s (s + ℓ) := ⟨(T.exitParam_mem_Ioo hδ).1.trans_le h₁, h₂⟩
  exact ⟨ht, (T.im_conj_mul_sub_nonneg_iff hδ ht).2 h₁⟩

/-! ### The lift on the strip -/

/-- On the strip, the billiard lift sends `(s, δ)` to the exit parameter `s₁` and the angle
`arccos ⟨e, τ(s₁)⟩`, with `e = exp(iδ) τ(s)`. -/
theorem billiardLift_of_mem_Ioo {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardLift (s, δ) = (T.exitParam s δ,
      Real.arccos (conj (exp (δ * I) * deriv T s) * deriv T (T.exitParam s δ)).re) := by
  have h : sInf {t | t ∈ Ioo s (s + ℓ) ∧ 0 ≤ (conj (exp (δ * I) * deriv T s) * (T t - T s)).im} =
      T.exitParam s δ := by
    rw [T.setOf_im_conj_mul_sub_nonneg_eq hδ, csInf_Ico (T.exitParam_mem_Ioo hδ).2]
  rw [billiardLift_def, h]

/-- On the strip, the first coordinate of the billiard lift is the exit parameter. -/
theorem billiardLift_fst {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (T.billiardLift (s, δ)).1 = T.exitParam s δ := by
  rw [T.billiardLift_of_mem_Ioo hδ]

/-- On the strip, `s < s₁ < s + ℓ`. -/
theorem billiardLift_fst_mem_Ioo {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (T.billiardLift (s, δ)).1 ∈ Ioo s (s + ℓ) := by
  rw [T.billiardLift_fst hδ]
  exact T.exitParam_mem_Ioo hδ

/-- The inner product `⟨e, τ(s₁)⟩` is the next tangential component of the state `(s, cos δ)` of
the billiard table underlying `T`. -/
private theorem re_conj_mul_deriv_exitParam {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (conj (exp (δ * I) * deriv T s) * deriv T (T.exitParam s δ)).re =
      T.toStrictConvexBilliardTable.nextTangential s (Real.cos δ) := by
  rw [StrictConvexBilliardTable.nextTangential_def, Complex.inner,
    T.toStrictConvexBilliardTable_outgoingDir_cos (Ioo_subset_Icc_self hδ),
    ← exitParam_eq_nextParam T hδ, coe_toStrictConvexBilliardTable, mul_comm]

/-- On the strip, `cos δ₁` is the next tangential component of the state `(s, cos δ)` of the
billiard table `T.toStrictConvexBilliardTable`: the billiard lift is the next-collision map of
that table read through `(s, δ) ↦ (s, cos δ)`. -/
theorem cos_billiardLift_snd {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    Real.cos (T.billiardLift (s, δ)).2 =
      T.toStrictConvexBilliardTable.nextTangential s (Real.cos δ) := by
  have h := T.toStrictConvexBilliardTable.nextTangential_mem_Ioo (s := s) (Real.mapsTo_cos_Ioo hδ)
  rw [T.billiardLift_of_mem_Ioo hδ, T.re_conj_mul_deriv_exitParam hδ,
    Real.cos_arccos h.1.le h.2.le]

/-- On the strip, the outgoing angle `δ₁` lies in `(0, π)`: the billiard lift maps the strip
`ℝ × (0, π)` to itself. -/
theorem billiardLift_snd_mem_Ioo {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (T.billiardLift (s, δ)).2 ∈ Ioo 0 Real.pi := by
  have h := T.toStrictConvexBilliardTable.nextTangential_mem_Ioo (s := s) (Real.mapsTo_cos_Ioo hδ)
  rw [T.billiardLift_of_mem_Ioo hδ, T.re_conj_mul_deriv_exitParam hδ]
  exact ⟨Real.arccos_pos.2 h.2, Real.arccos_lt_pi.2 h.1⟩

/-- The lift maps the open strip `ℝ × (0, π)` to itself. -/
theorem mapsTo_billiardLift :
    MapsTo T.billiardLift (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) :=
  fun _ hx => ⟨mem_univ _, T.billiardLift_snd_mem_Ioo hx.2⟩

/-- On the strip, the reversed outgoing angle `π − δ₁` lies in `(0, π)`. -/
theorem pi_sub_billiardLift_snd_mem_Ioo {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    Real.pi - (T.billiardLift (s, δ)).2 ∈ Ioo 0 Real.pi :=
  sub_mem_Ioo_zero_iff_right.2 (T.billiardLift_snd_mem_Ioo hδ)

/-- **The reflection law.** On the strip, the unit tangent at the exit point is
`τ(s₁) = exp(iδ₁) e` with `e = exp(iδ) τ(s)`: the angle from the incoming direction `e` to
`τ(s₁)` is `δ₁`. -/
theorem deriv_billiardLift_fst {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    deriv T (T.billiardLift (s, δ)).1 =
      exp ((T.billiardLift (s, δ)).2 * I) * (exp (δ * I) * deriv T s) := by
  set δ₁ := (T.billiardLift (s, δ)).2
  have hfst := T.billiardLift_fst (s := s) hδ
  set w := conj (exp (δ * I) * deriv T s) * deriv T (T.billiardLift (s, δ)).1
  have hre : w.re = Real.cos δ₁ := by
    rw [T.cos_billiardLift_snd hδ, ← T.re_conj_mul_deriv_exitParam hδ, ← hfst]
  have him : 0 < w.im := by
    simpa only [w, hfst] using T.im_conj_mul_deriv_exitParam_pos hδ
  have hnorm : ‖w‖ = 1 := by
    rw [norm_mul, norm_conj, norm_mul, norm_exp_ofReal_mul_I, norm_deriv, norm_deriv, one_mul,
      one_mul]
  -- `w = conj e * τ(s₁)` is the unit complex number with real part `cos δ₁` and positive
  -- imaginary part, so its argument is `δ₁` and it is `exp(iδ₁)`.
  have hw : w = exp (δ₁ * I) := by
    have h₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
    have harg : arg w = δ₁ := by
      rw [arg_of_im_pos him, hnorm, div_one, hre, Real.arccos_cos h₁.1.le h₁.2.le]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I w, hnorm, harg, ofReal_one, one_mul]
  rw [← hw]
  simp only [w]
  linear_combination (-deriv T (T.billiardLift (s, δ)).1) * T.conj_exp_mul_deriv_mul_self s δ

/-- **The outgoing direction is the reflected incoming direction.** On the strip, the outgoing
direction `exp(iδ₁) τ(s₁)` of the next state is the mirror image `τ(s₁)² conj e` of the incoming
direction `e = exp(iδ) τ(s)` in the tangent line at `γ(s₁)`. -/
theorem exp_mul_I_mul_deriv_billiardLift_fst {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    exp ((T.billiardLift (s, δ)).2 * I) * deriv T (T.billiardLift (s, δ)).1 =
      deriv T (T.billiardLift (s, δ)).1 ^ 2 * conj (exp (δ * I) * deriv T s) := by
  rw [T.deriv_billiardLift_fst hδ]
  linear_combination (-(exp ((T.billiardLift (s, δ)).2 * I) ^ 2 * (exp (δ * I) * deriv T s))) *
    T.conj_exp_mul_deriv_mul_self s δ

/-- **The derivative of the exit parameter in the angle.** On the strip,
`∂s₁/∂δ = L / sin δ₁`, where `L = |γ(s₁) − γ(s)|` is the length of the chord and `(s₁, δ₁)` the
billiard lift of `(s, δ)`: the exit parameter is the next collision parameter `t(s, cos δ)`, whose
derivative in `v = cos δ` is `−L / (sin δ sin δ₁)`. -/
theorem hasDerivAt_exitParam {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (T.exitParam s)
      (‖T (T.billiardLift (s, δ)).1 - T s‖ / Real.sin (T.billiardLift (s, δ)).2) δ := by
  have hv := Real.mapsTo_cos_Ioo hδ
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  have h := (T.toStrictConvexBilliardTable.hasDerivAt_nextParam (s := s) hv).comp δ
    (Real.hasDerivAt_cos δ)
  have he : T.exitParam s =ᶠ[𝓝 δ] T.toStrictConvexBilliardTable.nextParam s ∘ Real.cos := by
    filter_upwards [isOpen_Ioo.mem_nhds hδ] with δ' hδ'
    exact T.exitParam_eq_nextParam hδ'
  refine (h.congr_of_eventuallyEq he).congr_deriv ?_
  rw [← Real.sin_eq_sqrt_one_sub_cos_sq hδ.1.le hδ.2.le, ← T.cos_billiardLift_snd hδ,
    ← Real.sin_eq_sqrt_one_sub_cos_sq hδ₁.1.le hδ₁.2.le, coe_toStrictConvexBilliardTable,
    ← T.exitParam_eq_nextParam hδ, ← T.billiardLift_fst hδ]
  have := (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).ne'
  field_simp

/-- On the strip the exit parameter has positive derivative in the angle: `∂s₁/∂δ > 0`. -/
theorem deriv_exitParam_pos {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) : 0 < deriv (T.exitParam s) δ := by
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  rw [(T.hasDerivAt_exitParam hδ).deriv]
  refine div_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) (Real.sin_pos_of_pos_of_lt_pi hδ₁.1 hδ₁.2)
  rw [T.billiardLift_fst hδ]
  exact T.apply_exitParam_ne hδ

/-- On the strip, the billiard lift commutes with the deck translations `(s, δ) ↦ (s + mℓ, δ)`,
`m ∈ ℤ`. -/
theorem billiardLift_add_zsmul {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) (m : ℤ) :
    T.billiardLift (s + m • ℓ, δ) =
      ((T.billiardLift (s, δ)).1 + m • ℓ, (T.billiardLift (s, δ)).2) := by
  rw [T.billiardLift_of_mem_Ioo hδ, T.billiardLift_of_mem_Ioo hδ, T.exitParam_add_zsmul,
    (T.periodic_deriv.zsmul m) s, (T.periodic_deriv.zsmul m) (T.exitParam s δ)]

/-- On the strip, the billiard lift commutes with the deck translation `(s, δ) ↦ (s + ℓ, δ)`. -/
theorem billiardLift_add_period {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardLift (s + ℓ, δ) = ((T.billiardLift (s, δ)).1 + ℓ, (T.billiardLift (s, δ)).2) := by
  simpa using T.billiardLift_add_zsmul hδ 1

/-! ### Parameter shifts -/

/-- For `δ ∈ (0, π)`, the lift of the shifted table `T.shift c` at `(s, δ)` is the lift of
`T` at `(s + c, δ)` with `c` subtracted from the resulting base coordinate. -/
theorem billiardLift_shift (c : ℝ) {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (T.shift c).billiardLift (s, δ) =
      ((T.billiardLift (s + c, δ)).1 - c, (T.billiardLift (s + c, δ)).2) := by
  simp only [billiardLift_of_mem_Ioo _ hδ, exitParam_shift, deriv_shift, sub_add_cancel]

/-- On the open strip, translation by `c` in the base coordinate conjugates the billiard lift
of `T.shift c` to that of `T`. -/
theorem eqOn_billiardLift_shift_comp (c : ℝ) :
    EqOn ((Equiv.prodCongr (Equiv.addRight c) (Equiv.refl ℝ)) ∘ (T.shift c).billiardLift)
      (T.billiardLift ∘ (Equiv.prodCongr (Equiv.addRight c) (Equiv.refl ℝ)))
      (univ ×ˢ Ioo 0 Real.pi) := by
  rintro ⟨s, δ⟩ h
  have hδ : δ ∈ Ioo 0 Real.pi := h.2
  simp [T.billiardLift_shift c hδ]

/-! ### The billiard lift off the strip -/

/-- The billiard lift depends on the angle `δ` only through `exp(iδ)`. -/
theorem billiardLift_add_int_mul_two_pi (s δ : ℝ) (m : ℤ) :
    T.billiardLift (s, δ + m * (2 * Real.pi)) = T.billiardLift (s, δ) := by
  have h : exp (((δ + m * (2 * Real.pi) : ℝ) : ℂ) * I) = exp (δ * I) := by
    rw [show (((δ + m * (2 * Real.pi) : ℝ) : ℂ) * I) = δ * I + m * (2 * Real.pi * I) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [billiardLift_def, h]

/-- For `sin δ < 0` the direction `exp(iδ) τ(s)` points out of the table, every point `γ(t)`
with `t` slightly larger than `s` lies to the left of the line, and the exit parameter is `s`. -/
theorem billiardLift_fst_of_sin_neg {s δ : ℝ} (hδ : Real.sin δ < 0) :
    (T.billiardLift (s, δ)).1 = s := by
  set e : ℂ := exp (δ * I) * deriv T s
  set f : ℝ → ℝ := fun t => (conj e * (T t - T s)).im
  have hd : HasDerivAt f (conj e * deriv T s).im s := T.hasDerivAt_im_conj_mul_sub e s s
  have hf' : (conj e * deriv T s).im = -Real.sin δ := by
    simp [e, mul_assoc, T.conj_deriv_mul_deriv, ← exp_conj, exp_im]
  have hpos : 0 < deriv f s := by
    rw [hd.deriv, hf']
    linarith
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos (by simp [f])
  -- Points `γ(t)` with `t` slightly larger than `s` lie to the left of the line.
  have key : ∀ c, s < c → ∃ t, (t ∈ Ioo s (s + ℓ) ∧ 0 ≤ f t) ∧ t < c := by
    intro c hc
    obtain ⟨t, ht, hst, htc⟩ := (hsign.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (lt_min hc (lt_add_of_pos_right s (Fact.out : 0 < ℓ)))) |>.exists
    rw [sign_pos (sub_pos.2 hst)] at ht
    exact ⟨t, ⟨⟨hst, htc.trans_le (min_le_right _ _)⟩, (sign_eq_one_iff.1 ht).le⟩,
      htc.trans_le (min_le_left _ _)⟩
  rw [billiardLift_fst_eq_sInf]
  obtain ⟨t, ht, -⟩ := key (s + 1) (by linarith)
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨t, ht⟩ (fun t ht => ht.1.1.le) key

/-- For `cos δ = -1` the direction `exp(iδ) τ(s) = -τ(s)` leaves every point `γ(t)`, `t ≠ s`
modulo `ℓ`, strictly on its right; the defining set is empty and the exit parameter is the junk
value `sInf ∅ = 0`. -/
theorem billiardLift_fst_of_cos_eq_neg_one {s δ : ℝ} (hδ : Real.cos δ = -1) :
    (T.billiardLift (s, δ)).1 = 0 := by
  have hsin : Real.sin δ = 0 := Real.sin_eq_zero_iff_cos_eq.2 (Or.inr hδ)
  have he : exp (δ * I) = -1 := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, hδ, hsin]
    simp
  rw [billiardLift_fst_eq_sInf, he]
  convert Real.sInf_empty using 2
  refine eq_empty_iff_forall_notMem.2 fun t ht => ?_
  have h := T.im_conj_deriv_mul_sub_pos_of_mem_Ioo ht.1
  have h' := ht.2
  simp only [neg_mul, one_mul, map_neg, neg_im] at h'
  linarith

/-- The exit parameter of the billiard lift on all of `ℝ × ℝ`: the continuous exit parameter
`TauCeti.ConvexTable.exitParam` when `sin δ > 0` or `cos δ = 1`, the junk value `0` when
`cos δ = -1` and `s` when `sin δ < 0`. -/
theorem billiardLift_fst_eq_ite (s δ : ℝ) :
    (T.billiardLift (s, δ)).1 =
      if 0 < Real.sin δ ∨ Real.cos δ = 1 then T.exitParam s δ
      else if Real.cos δ = -1 then 0 else s := by
  -- Reduce `δ` to its representative `δ'` in `[0, 2π)`.
  set δ' := toIcoMod Real.two_pi_pos 0 δ
  have hδ' : δ' ∈ Ico 0 (2 * Real.pi) := by
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 δ
  have hδ : δ = δ' + (toIcoDiv Real.two_pi_pos 0 δ : ℝ) * (2 * Real.pi) := by
    rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  have hsin : Real.sin δ = Real.sin δ' := by
    rw [hδ, Real.sin_add_int_mul_two_pi]
  have hcos : Real.cos δ = Real.cos δ' := by
    rw [hδ, Real.cos_add_int_mul_two_pi]
  have hexit : T.exitParam s δ = T.exitParam s δ' := by
    rw [exitParam_def, exitParam_def, hcos]
  rw [hδ, billiardLift_add_int_mul_two_pi, ← hδ, hsin, hcos, hexit]
  rcases eq_or_lt_of_le hδ'.1 with h0 | h0
  · rw [← h0]
    simp [exitParam_def]
  rcases lt_trichotomy δ' Real.pi with hπ | hπ | hπ
  · simp only [Real.sin_pos_of_pos_of_lt_pi h0 hπ, true_or, ↓reduceIte,
      T.billiardLift_fst ⟨h0, hπ⟩]
  · have h1 : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hπ, T.billiardLift_fst_of_cos_eq_neg_one Real.cos_pi, h1]
  · have hneg : Real.sin δ' < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := δ' - Real.pi) (by linarith)
        (by linarith [hδ'.2])
      rw [Real.sin_sub_pi] at h
      linarith
    have hc : Real.cos δ' ≠ 1 := fun h => hneg.ne (Real.sin_eq_zero_iff_cos_eq.2 (Or.inl h))
    have hc' : Real.cos δ' ≠ -1 := fun h => hneg.ne (Real.sin_eq_zero_iff_cos_eq.2 (Or.inr h))
    simp only [hneg.not_gt, hc, hc', or_self, ↓reduceIte, T.billiardLift_fst_of_sin_neg hneg]

/-! ### The map on the phase cylinder -/

/-- **The billiard map is the quotient of the lift.** On the phase cylinder, the billiard map
sends the state `(s mod ℓ, δ)` to `(s₁ mod ℓ, δ₁)` for every representative `s`. -/
theorem billiardMap_mk (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardMap ((s : AddCircle ℓ), δ) =
      (((T.billiardLift (s, δ)).1 : AddCircle ℓ), (T.billiardLift (s, δ)).2) := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff ℓ).1
    (by rw [AddCircle.coe_sub, AddCircle.coe_equivIco, sub_self] :
      (((AddCircle.equivIco ℓ 0 (s : AddCircle ℓ) : ℝ) - s : ℝ) : AddCircle ℓ) = 0)
  have hr : (AddCircle.equivIco ℓ 0 (s : AddCircle ℓ) : ℝ) = s + m • ℓ := by
    rw [hm]
    ring
  simp only [billiardMap_def, hr, T.billiardLift_add_zsmul hδ m, AddCircle.coe_add,
    (AddCircle.coe_eq_zero_iff ℓ).2 ⟨m, rfl⟩, add_zero]

/-- The billiard map maps the phase cylinder `AddCircle ℓ × (0, π)` to itself. -/
theorem mapsTo_billiardMap :
    MapsTo T.billiardMap (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) := by
  rintro ⟨x, δ⟩ ⟨-, hδ⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [T.billiardMap_mk s hδ]
  exact ⟨mem_univ _, T.billiardLift_snd_mem_Ioo hδ⟩

/-- The billiard ball map sends the graph `{δ = ψ(s)}` into itself exactly when the billiard lift
sends every state `(s, ψ(s))` to a state of the same form. -/
theorem mapsTo_billiardMap_graph_iff {ψ : AddCircle ℓ → Ioo 0 Real.pi} :
    MapsTo T.billiardMap {z | z.2 = (ψ z.1 : ℝ)} {z | z.2 = (ψ z.1 : ℝ)} ↔
      ∀ s : ℝ, (T.billiardLift (s, ψ s)).2 = ψ (T.billiardLift (s, ψ s)).1 :=
  mapsTo_graph_iff_of_lift (ψ := fun θ ↦ (ψ θ : ℝ)) fun s ↦ T.billiardMap_mk s (ψ s).property

/-! ### Time reversal -/

/-- **`I ∘ T` reverses the oriented line of a state.** On the strip, the state `(s₁, π − δ₁)`
has the oriented line `Λ(s, δ)` with the reverse orientation: `Λ(I(T(s, δ))) = −Λ(s, δ)`. -/
theorem orientedLine_billiardLift_fst_pi_sub {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.orientedLine (T.billiardLift (s, δ)).1 (Real.pi - (T.billiardLift (s, δ)).2) =
      -T.orientedLine s δ := by
  have h := T.toStrictConvexBilliardTable.orientedLine_nextParam_neg_nextTangential
    (s := s) (Real.mapsTo_cos_Ioo hδ)
  rw [← T.exitParam_eq_nextParam hδ, ← T.billiardLift_fst hδ, ← T.cos_billiardLift_snd hδ,
    ← Real.cos_pi_sub,
    T.toStrictConvexBilliardTable_orientedLine_cos
      (Ioo_subset_Icc_self (T.pi_sub_billiardLift_snd_mem_Ioo hδ)),
    T.toStrictConvexBilliardTable_orientedLine_cos (Ioo_subset_Icc_self hδ)] at h
  exact Prod.ext (Circle.ext (by simpa using congrArg Prod.fst h))
    (by simpa using congrArg Prod.snd h)

/-- **Time reversal on the strip.** Reversing the next state `(s₁, δ₁)` to `(s₁, π − δ₁)` and
applying the billiard lift returns the ball to `γ(s + ℓ) = γ(s)` with the reversed angle:
`F(I(F(s, δ))) = (s + ℓ, π − δ)`. -/
theorem billiardLift_billiardLift_fst_pi_sub {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardLift ((T.billiardLift (s, δ)).1, Real.pi - (T.billiardLift (s, δ)).2) =
      (s + ℓ, Real.pi - δ) := by
  have hδ' := T.pi_sub_billiardLift_snd_mem_Ioo (s := s) hδ
  have hv := Real.mapsTo_cos_Ioo hδ
  have hcos : Real.cos (Real.pi - (T.billiardLift (s, δ)).2) =
      -T.toStrictConvexBilliardTable.nextTangential s (Real.cos δ) := by
    rw [Real.cos_pi_sub, T.cos_billiardLift_snd hδ]
  have hs : (T.billiardLift (s, δ)).1 = T.toStrictConvexBilliardTable.nextParam s (Real.cos δ) := by
    rw [T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  refine Prod.ext ?_ ?_
  · rw [T.billiardLift_fst hδ', T.exitParam_eq_nextParam hδ', hcos, hs,
      StrictConvexBilliardTable.nextParam_nextParam_neg_nextTangential _ hv,
      toStrictConvexBilliardTable_period]
  · have h₂ := T.billiardLift_snd_mem_Ioo (s := (T.billiardLift (s, δ)).1) hδ'
    refine Real.injOn_cos ⟨h₂.1.le, h₂.2.le⟩
      (Ioo_subset_Icc_self (sub_mem_Ioo_zero_iff_right.2 hδ)) ?_
    rw [T.cos_billiardLift_snd hδ', hcos, hs,
      StrictConvexBilliardTable.nextTangential_nextParam_neg_nextTangential _ hv, Real.cos_pi_sub]

/-- The inverse of the billiard lift on the open strip, `(s, δ) ↦ (s₁ − ℓ, π − δ₁)` with
`(s₁, δ₁) = F(s, π − δ)`: by time reversal
(`TauCeti.ConvexTable.billiardLift_billiardLift_fst_pi_sub`) it undoes the lift
(`TauCeti.ConvexTable.billiardLiftInv_billiardLift`,
`TauCeti.ConvexTable.billiardLift_billiardLiftInv`). Off the strip its values carry no
meaning. -/
def billiardLiftInv (p : ℝ × ℝ) : ℝ × ℝ :=
  ((T.billiardLift (p.1, Real.pi - p.2)).1 - ℓ, Real.pi - (T.billiardLift (p.1, Real.pi - p.2)).2)

theorem billiardLiftInv_def (p : ℝ × ℝ) :
    T.billiardLiftInv p = ((T.billiardLift (p.1, Real.pi - p.2)).1 - ℓ,
      Real.pi - (T.billiardLift (p.1, Real.pi - p.2)).2) :=
  (rfl)

/-- The inverse lift maps the open strip to itself. -/
theorem mapsTo_billiardLiftInv :
    MapsTo T.billiardLiftInv (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) :=
  fun _ hx =>
    ⟨mem_univ _, T.pi_sub_billiardLift_snd_mem_Ioo (sub_mem_Ioo_zero_iff_right.2 hx.2)⟩

/-- The inverse lift undoes the billiard lift on the open strip. -/
theorem billiardLiftInv_billiardLift {p : ℝ × ℝ} (hp : p.2 ∈ Ioo 0 Real.pi) :
    T.billiardLiftInv (T.billiardLift p) = p := by
  obtain ⟨s, δ⟩ := p
  rw [billiardLiftInv_def, T.billiardLift_billiardLift_fst_pi_sub hp]
  exact Prod.ext (add_sub_cancel_right s ℓ) (sub_sub_cancel _ _)

/-- The billiard lift undoes the inverse lift on the open strip. -/
theorem billiardLift_billiardLiftInv {p : ℝ × ℝ} (hp : p.2 ∈ Ioo 0 Real.pi) :
    T.billiardLift (T.billiardLiftInv p) = p := by
  obtain ⟨s, δ⟩ := p
  have hδ := sub_mem_Ioo_zero_iff_right.2 hp
  have hshift := T.billiardLift_add_zsmul (s := (T.billiardLift (s, Real.pi - δ)).1)
    (T.pi_sub_billiardLift_snd_mem_Ioo (s := s) hδ) (-1)
  rw [neg_one_zsmul, ← sub_eq_add_neg] at hshift
  rw [billiardLiftInv_def, hshift, T.billiardLift_billiardLift_fst_pi_sub hδ]
  exact Prod.ext (add_sub_cancel_right s ℓ) (sub_sub_cancel _ _)

/-! ### The billiard ball map as a homeomorphism of the phase cylinder -/

/-- The **billiard ball map** of a convex table as a homeomorphism of the phase cylinder
`A = AddCircle ℓ × (0, π)`: `T = I ∘ Λ⁻¹ ∘ R ∘ Λ`, where `Λ` is the oriented line of a state
(`TauCeti.ConvexTable.orientedLineHomeomorph`), `R(e, c) = (−e, −c)` reverses the orientation of
a line (`TauCeti.orientedLineReversal`), and `I(s, δ) = (s, π − δ)` (`TauCeti.phaseReversal`).
It is the restriction of `TauCeti.ConvexTable.billiardMap` to `A`
(`TauCeti.ConvexTable.coe_billiardHomeomorph_apply`). -/
def billiardHomeomorph : AddCircle ℓ × Ioo 0 Real.pi ≃ₜ AddCircle ℓ × Ioo 0 Real.pi :=
  T.orientedLineHomeomorph.trans <|
    (orientedLineReversal (interior T.region)).trans <|
      T.orientedLineHomeomorph.symm.trans (phaseReversal ℓ)

/-- The billiard ball map sends the state `(s mod ℓ, δ)` to `(s₁ mod ℓ, δ₁)`, where
`(s₁, δ₁)` is the billiard lift of `(s, δ)`. -/
@[simp]
theorem billiardHomeomorph_apply_mk (s : ℝ) (δ : Ioo 0 Real.pi) :
    T.billiardHomeomorph ((s : AddCircle ℓ), δ) =
      (((T.billiardLift (s, δ)).1 : AddCircle ℓ),
        ⟨(T.billiardLift (s, δ)).2, T.billiardLift_snd_mem_Ioo δ.property⟩) := by
  have hδ' := T.pi_sub_billiardLift_snd_mem_Ioo (s := s) δ.property
  have hΛ : T.orientedLineHomeomorph ((s : AddCircle ℓ), δ) =
      ⟨T.orientedLine s δ, T.orientedLineSet_orientedLine_inter_interior_nonempty δ.property⟩ :=
    Subtype.ext (T.coe_orientedLineHomeomorph_apply_mk s δ)
  have hR : orientedLineReversal (interior T.region) ⟨T.orientedLine s δ,
      T.orientedLineSet_orientedLine_inter_interior_nonempty δ.property⟩ =
      ⟨T.orientedLine (T.billiardLift (s, δ)).1 (⟨_, hδ'⟩ : Ioo 0 Real.pi),
        T.orientedLineSet_orientedLine_inter_interior_nonempty hδ'⟩ :=
    Subtype.ext (by
      rw [coe_orientedLineReversal_apply]
      exact (T.orientedLine_billiardLift_fst_pi_sub δ.property).symm)
  rw [billiardHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply,
    hΛ, hR, orientedLineHomeomorph_symm_apply_mk]
  exact Prod.ext (phaseReversal_apply_fst _ _)
    (Subtype.ext (by rw [coe_phaseReversal_apply_snd]; exact sub_sub_cancel _ _))

/-- **The billiard ball map is the restriction of the billiard map** to the phase cylinder. -/
theorem coe_billiardHomeomorph_apply (x : AddCircle ℓ × Ioo 0 Real.pi) :
    ((T.billiardHomeomorph x).1, ((T.billiardHomeomorph x).2 : ℝ)) =
      T.billiardMap (x.1, x.2) := by
  obtain ⟨a, δ⟩ := x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [T.billiardHomeomorph_apply_mk, T.billiardMap_mk s δ.property]

/-- **`I ∘ T` reverses oriented lines**: `Λ(I(T(x))) = −Λ(x)` on the phase cylinder. -/
theorem coe_orientedLineHomeomorph_phaseReversal_billiardHomeomorph
    (x : AddCircle ℓ × Ioo 0 Real.pi) :
    (T.orientedLineHomeomorph (phaseReversal ℓ (T.billiardHomeomorph x)) : Circle × ℝ) =
      -(T.orientedLineHomeomorph x : Circle × ℝ) := by
  simp only [billiardHomeomorph, Homeomorph.trans_apply, phaseReversal_phaseReversal,
    Homeomorph.apply_symm_apply, coe_orientedLineReversal_apply]

/-- **Time reversal**: the inverse of the billiard ball map is `T⁻¹ = I ∘ T ∘ I`. -/
theorem billiardHomeomorph_symm :
    T.billiardHomeomorph.symm = (phaseReversal ℓ).trans (T.billiardHomeomorph.trans
      (phaseReversal ℓ)) :=
  Homeomorph.ext fun x => T.billiardHomeomorph.symm_apply_eq.2 <| by
    simp only [billiardHomeomorph, Homeomorph.trans_apply, phaseReversal_phaseReversal,
      Homeomorph.apply_symm_apply, orientedLineReversal_orientedLineReversal,
      Homeomorph.symm_apply_apply]

/-- The billiard map is continuous on the phase cylinder `AddCircle ℓ × (0, π)`. -/
theorem continuousOn_billiardMap : ContinuousOn T.billiardMap (univ ×ˢ Ioo 0 Real.pi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  -- On the phase cylinder the billiard map is the homeomorphism read in the ambient coordinates.
  have h : (univ ×ˢ Ioo 0 Real.pi).domRestrict T.billiardMap = fun y =>
      ((T.billiardHomeomorph (y.val.1, ⟨y.val.2, y.property.2⟩)).1,
        ((T.billiardHomeomorph (y.val.1, ⟨y.val.2, y.property.2⟩)).2 : ℝ)) :=
    domRestrict_eq_iff.2 fun x hx => (T.coe_billiardHomeomorph_apply (x.1, ⟨x.2, hx.2⟩)).symm
  rw [h]
  fun_prop

/-- The billiard ball map is injective on the phase cylinder. -/
theorem injOn_billiardMap : InjOn T.billiardMap (univ ×ˢ Ioo 0 Real.pi) := by
  rintro ⟨a, δ⟩ ⟨-, hδ⟩ ⟨b, δ'⟩ ⟨-, hδ'⟩ h
  rw [← T.coe_billiardHomeomorph_apply (a, ⟨δ, hδ⟩),
    ← T.coe_billiardHomeomorph_apply (b, ⟨δ', hδ'⟩)] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h' := T.billiardHomeomorph.injective (Prod.ext h1 (Subtype.ext h2))
  simpa using h'

/-- The billiard ball map maps the phase cylinder onto itself. -/
theorem image_billiardMap_univ_prod_Ioo :
    T.billiardMap '' (univ ×ˢ Ioo 0 Real.pi) = univ ×ˢ Ioo 0 Real.pi := by
  refine Subset.antisymm T.mapsTo_billiardMap.image_subset fun ⟨a, δ⟩ ⟨_, hδ⟩ ↦ ?_
  obtain ⟨x, hx⟩ := T.billiardHomeomorph.surjective (a, ⟨δ, hδ⟩)
  exact ⟨(x.1, x.2), ⟨mem_univ _, x.2.property⟩, by rw [← T.coe_billiardHomeomorph_apply, hx]⟩

/-- **Time reversal** for the billiard ball map in the coordinates `AddCircle ℓ × ℝ`: on the phase
cylinder, `T (I (T x)) = I x` with `I(s, δ) = (s, π - δ)`. -/
theorem billiardMap_billiardMap_fst_pi_sub {x : AddCircle ℓ × ℝ} (hx : x.2 ∈ Ioo 0 Real.pi) :
    T.billiardMap ((T.billiardMap x).1, Real.pi - (T.billiardMap x).2) = (x.1, Real.pi - x.2) := by
  obtain ⟨θ, δ⟩ := x
  have hδ : δ ∈ Ioo 0 Real.pi := hx
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have h := T.billiardMap_mk (T.billiardLift (s, δ)).1
    (T.pi_sub_billiardLift_snd_mem_Ioo (s := s) hδ)
  rw [T.billiardLift_billiardLift_fst_pi_sub hδ, AddCircle.coe_add_period] at h
  rw [T.billiardMap_mk s hδ]
  exact h

/-! ### The circle -/

/-- On the circle of radius `R`, the billiard lift is `(s, δ) ↦ (s + 2Rδ, δ)` on the strip. -/
theorem billiardLift_circle (R : ℝ) [Fact (0 < 2 * Real.pi * R)] (s : ℝ) {δ : ℝ}
    (hδ : δ ∈ Ioo 0 Real.pi) : (circle R).billiardLift (s, δ) = (s + 2 * R * δ, δ) := by
  have h₁ := (circle R).billiardLift_snd_mem_Ioo (s := s) hδ
  refine Prod.ext ?_ (Real.injOn_cos ⟨h₁.1.le, h₁.2.le⟩ ⟨hδ.1.le, hδ.2.le⟩ ?_)
  · rw [(circle R).billiardLift_fst hδ, exitParam_circle R s (Ioo_subset_Icc_self hδ)]
  · rw [(circle R).cos_billiardLift_snd hδ, toStrictConvexBilliardTable_circle,
      StrictConvexBilliardTable.nextTangential_circle (Real.mapsTo_cos_Ioo hδ)]

/-- **The billiard ball map of the circle** of radius `R` is `T(s, δ) = (s + 2Rδ, δ)`. -/
theorem billiardHomeomorph_circle_mk (R : ℝ) [Fact (0 < 2 * Real.pi * R)] (s : ℝ)
    (δ : Ioo 0 Real.pi) :
    (circle R).billiardHomeomorph ((s : AddCircle (2 * Real.pi * R)), δ) =
      (((s + 2 * R * δ : ℝ) : AddCircle (2 * Real.pi * R)), δ) := by
  have h := billiardLift_circle R s δ.property
  rw [billiardHomeomorph_apply_mk]
  ext <;> simp [h]

/-- In the coordinates `AddCircle ℓ × ℝ`, the billiard map of the circle of radius `R` is
`T(s, δ) = (s + 2Rδ, δ)` on the phase cylinder. -/
theorem billiardMap_circle_mk (R : ℝ) [Fact (0 < 2 * Real.pi * R)] (s : ℝ) {δ : ℝ}
    (hδ : δ ∈ Ioo 0 Real.pi) :
    (circle R).billiardMap ((s : AddCircle (2 * Real.pi * R)), δ) =
      (((s + 2 * R * δ : ℝ) : AddCircle (2 * Real.pi * R)), δ) := by
  rw [billiardMap_mk _ s hδ, billiardLift_circle R s hδ]

/-- On the phase cylinder, the billiard map of the circle preserves `δ`. -/
theorem billiardMap_circle_snd (R : ℝ) [Fact (0 < 2 * Real.pi * R)]
    {x : AddCircle (2 * Real.pi * R) × ℝ} (hx : x.2 ∈ Ioo 0 Real.pi) :
    ((circle R).billiardMap x).2 = x.2 := by
  obtain ⟨θ, δ⟩ := x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [billiardMap_circle_mk R s hx]

end ConvexTable

end TauCeti
