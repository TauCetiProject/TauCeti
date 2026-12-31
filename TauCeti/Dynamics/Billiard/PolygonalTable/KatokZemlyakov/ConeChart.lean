/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Translation
public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Vertex
public import TauCeti.Geometry.Manifold.Translation.Surface
import TauCeti.Algebra.Order.Round
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Ring.Int.Parity
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.Complex.Angle
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Topology.Separation.InvFunOn

/-!
# Cone charts of the Katok–Zemlyakov surface at the vertices

Let `v` be a vertex of a polygonal table `P`, with interior angle `π m / n` in lowest terms. This
file shows that each point `[g, v]` of the Katok–Zemlyakov surface over `v` is a cone point of
multiplicity `m` for the translation atlas on the complement of the vertex points
(`TauCeti.PolygonalTable.exists_isConeChart`): it has cone angle `2π m`.

The proof builds the inverse of the cone chart. Let `u` be the bisector and `α` the angle of the
sector which `P` is near `v`. For `r ≥ 0` small and `t ∈ ℝ` let `F(r, t)` be the point at distance
`r` from the vertex reached after turning by the angle `t` around it: if `|t - j α| ≤ α / 2`, it is
the point `[w_j, v + r u e^{± i (t - j α)}]` of the `j`-th copy of the sector, where `w_j` is the
`j`-th wedge isometry (`TauCeti.Billiard.wedgeIsometry`). Then `F` has period `2n · α = 2π m`
in `t` and is otherwise injective for `r > 0`, so `ζ ↦ F(|ζ| ^ m / m, m arg ζ)` maps a disc
homeomorphically onto a neighbourhood of `[1, v]`. On the copy `k` its inverse `φ` satisfies
`u φ ^ m / m = k (x - v)`, so `φ ^ m / m` is, up to a rotation, a translation chart.

## Main results

* `TauCeti.PolygonalTable.exists_isConeChart`: over a vertex with interior angle `π m / n`, in
  lowest terms, there are cone charts of multiplicity `m`.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open Set Topology Filter Metric
open TauCeti.Billiard
open TauCeti.Complex (conjReflection)
open scoped Real

namespace TauCeti.PolygonalTable

variable {T : PolygonalTable} {v : ℂ} {u : Circle} {α ρ : ℝ}

/-! ### Turning around a vertex -/

/-- The label in the reflection group of the `j`-th copy of the table around a vertex. -/
private noncomputable def wedgeLabel (h : T.IsVertexRadius v u α ρ) (j : ℤ) : T.reflectionGroup :=
  (h.exists_mem_isotropy_eq_wedgeIsometry j).choose

private theorem wedgeLabel_mem (h : T.IsVertexRadius v u α ρ) (j : ℤ) :
    wedgeLabel h j ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩ :=
  (h.exists_mem_isotropy_eq_wedgeIsometry j).choose_spec.1

private theorem coe_wedgeLabel (h : T.IsVertexRadius v u α ρ) (j : ℤ) :
    (wedgeLabel h j : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α j :=
  (h.exists_mem_isotropy_eq_wedgeIsometry j).choose_spec.2

/-- The point of the `j`-th copy at distance `r` from the vertex and at angle `t`. -/
private noncomputable def wedgePoint (h : T.IsVertexRadius v u α ρ) (j : ℤ) (r t : ℝ) :
    T.KatokZemlyakovSurface :=
  T.mirrorStructure.point (wedgeLabel h j)
    (T.toCarrier (v + r * (u * Circle.exp ((j.negOnePow : ℤ) * (t - j * α)) : Circle)))

/-- The point at distance `r` from the vertex reached after turning by the angle `t`. -/
private noncomputable def turn (h : T.IsVertexRadius v u α ρ) (r t : ℝ) : T.KatokZemlyakovSurface :=
  wedgePoint h (round (t / α)) r t

private theorem natCast_mul_eq {m n : ℕ} (hn : n ≠ 0) (hα : α = π * m / n) :
    (n : ℝ) * α = π * m := by
  rw [hα]
  field_simp

/-- An angle on the side shared by the copies `j` and `j + δ` has the same position in both. -/
private theorem negOnePow_add_mul_sub {t : ℝ} {j δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (ht : t - j * α = δ * (α / 2)) :
    (((j + δ).negOnePow : ℤ) : ℝ) * (t - (j + δ : ℤ) * α) = (j.negOnePow : ℤ) * (t - j * α) := by
  rw [Int.negOnePow_add, Int.negOnePow_odd δ (Int.odd_of_eq_one_or_eq_neg_one hδ), mul_neg_one,
    Units.val_neg]
  push_cast
  linear_combination (-2 * ((j.negOnePow : ℤ) : ℝ)) * ht

private theorem point_eq_point_of_mem_isotropy {k k' : T.reflectionGroup} {x : T.carrier}
    (h : T.IsVertexRadius v u α ρ) (hx : (x : ℂ) = v)
    (hk : k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩)
    (hk' : k' ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩) :
    T.mirrorStructure.point k x = T.mirrorStructure.point k' x := by
  obtain rfl : x = ⟨v, h.mem_carrier⟩ := Subtype.ext hx
  exact T.mirrorStructure.point_eq_point_iff.2 ⟨rfl, mul_mem (inv_mem hk) hk'⟩

private theorem coe_toCarrier_wedge (h : T.IsVertexRadius v u α ρ) {r t : ℝ} {j : ℤ}
    (hr : r ∈ Ico 0 ρ) (ht : |t - j * α| ≤ α / 2) :
    (T.toCarrier (v + r * (u * Circle.exp ((j.negOnePow : ℤ) * (t - j * α)) : Circle)) : ℂ) =
      v + r * (u * Circle.exp ((j.negOnePow : ℤ) * (t - j * α)) : Circle) :=
  coe_toCarrier (h.add_mul_exp_mem_carrier hr (by rwa [abs_mul, abs_unit_intCast, one_mul]))

/-- **The copies at a shared side.** Let `x` be a point other than the vertex on the side shared by
the copies `j` and `j + δ`, `δ = ±1`. The elements of the isotropy group of `x` are those carrying
the label of the copy `j` to itself or to the label of the copy `j + δ`. -/
private theorem wedgeLabel_inv_mul_mem_isotropy_iff (h : T.IsVertexRadius v u α ρ) {r t : ℝ}
    {j δ : ℤ} (hδ : δ = 1 ∨ δ = -1) (hr : r ∈ Ioo 0 ρ) (ht : t - j * α = δ * (α / 2))
    {x : T.carrier}
    (hx : (x : ℂ) = v + r * (u * Circle.exp ((j.negOnePow : ℤ) * (t - j * α)) : Circle))
    {k : T.reflectionGroup} : (wedgeLabel h j)⁻¹ * k ∈ T.mirrorStructure.isotropy x ↔
      k = wedgeLabel h j ∨ (k : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α (j + δ) := by
  have hsj := Int.isUnit_iff.1 (j.negOnePow.isUnit.mul (Int.isUnit_iff.2 hδ))
  rw [ht, ← mul_assoc, ← Int.cast_mul] at hx
  have hw : wedgeIsometry u α (j + δ) =
      wedgeLabel h j * conjReflection (u ^ 2 * Circle.exp (((j.negOnePow : ℤ) * δ : ℤ) * α)) := by
    rw [coe_wedgeLabel, wedgeIsometry_mul_conjReflection u α (Int.odd_of_eq_one_or_eq_neg_one hsj),
      ← mul_assoc, Int.units_coe_mul_self, one_mul]
  rw [h.mem_isotropy_iff_eq_one_or_eq_conjReflection hsj hr hx, inv_mul_eq_one, hw,
    eq_comm (a := wedgeLabel h j)]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul]

/-- Two different copies containing the angle `t` are neighbours, and `t` is the angle of their
common side. -/
private theorem exists_eq_add_of_abs_sub_le (hα : 0 < α) {t : ℝ} {i j : ℤ} (hij : i ≠ j)
    (hi : |t - i * α| ≤ α / 2) (hj : |t - j * α| ≤ α / 2) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ i = j + δ ∧ t - j * α = δ * (α / 2) := by
  rw [abs_le] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have h₁ : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    have h₂ : (j : ℝ) = i + 1 := le_antisymm (by nlinarith) h₁
    refine ⟨-1, .inr rfl, ?_, ?_⟩
    · have : j = i + 1 := by exact_mod_cast h₂
      lia
    · push_cast
      nlinarith
  · have h₁ : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    have h₂ : (i : ℝ) = j + 1 := le_antisymm (by nlinarith) h₁
    refine ⟨1, .inl rfl, by exact_mod_cast h₂, ?_⟩
    push_cast
    nlinarith

/-- At an angle shared by two neighbouring copies the two points agree. -/
private theorem wedgePoint_eq_wedgePoint (h : T.IsVertexRadius v u α ρ) {r t : ℝ} {i j : ℤ}
    (hr : r ∈ Ico 0 ρ) (hi : |t - i * α| ≤ α / 2) (hj : |t - j * α| ≤ α / 2) :
    wedgePoint h i r t = wedgePoint h j r t := by
  obtain rfl | hij := eq_or_ne i j
  · rfl
  obtain ⟨δ, hδ, rfl, htj⟩ := exists_eq_add_of_abs_sub_le h.mem_Ioo.1 hij hi hj
  rw [wedgePoint, wedgePoint, negOnePow_add_mul_sub hδ htj]
  have hx := coe_toCarrier_wedge h hr hj
  rcases hr.1.eq_or_lt with rfl | hr0
  · exact point_eq_point_of_mem_isotropy h (by simpa using hx) (wedgeLabel_mem h _)
      (wedgeLabel_mem h _)
  · exact (T.mirrorStructure.point_eq_point_iff.2 ⟨rfl,
      (wedgeLabel_inv_mul_mem_isotropy_iff h hδ ⟨hr0, hr.2⟩ htj hx).2
        (.inr (coe_wedgeLabel h _))⟩).symm

private theorem turn_eq_wedgePoint (h : T.IsVertexRadius v u α ρ) {r t : ℝ} {j : ℤ}
    (hr : r ∈ Ico 0 ρ) (hj : |t - j * α| ≤ α / 2) : turn h r t = wedgePoint h j r t :=
  wedgePoint_eq_wedgePoint h hr (abs_sub_round_div_mul_le t h.mem_Ioo.1) hj

/-- A point at angle `t` in the copy `k` satisfies `k (x - v) = r u e^{it}`. -/
private theorem of_turn_eq_point (h : T.IsVertexRadius v u α ρ) {r t : ℝ} (hr : r ∈ Ico 0 ρ)
    {k : T.reflectionGroup} {x : T.carrier} (hx : turn h r t = T.mirrorStructure.point k x) :
    ‖(x : ℂ) - v‖ = r ∧ k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩ ∧
      (k : ℂ ≃ₗᵢ[ℝ] ℂ) (x - v) = r * (u * Circle.exp t : Circle) := by
  have ht := abs_sub_round_div_mul_le t h.mem_Ioo.1
  rw [turn] at hx
  set j := round (t / α)
  rw [wedgePoint, MirrorStructure.point_eq_point_iff] at hx
  obtain ⟨hx, hk⟩ := hx
  have hcoe := coe_toCarrier_wedge h hr ht
  rw [hx] at hk hcoe
  have hnorm : ‖(x : ℂ) - v‖ = r := by rw [hcoe, Complex.norm_add_mul_exp_sub v u hr.1]
  have hball : (x : ℂ) ∈ ball v ρ := by rw [mem_ball_iff_norm, hnorm]; exact hr.2
  refine ⟨hnorm, ?_, ?_⟩
  · have := mul_mem (wedgeLabel_mem h j) (h.isotropy_le hball hk)
    rwa [mul_inv_cancel_left] at this
  · have hfix := h.apply_sub_eq_of_mem_isotropy hball hk
    rw [Subgroup.coe_mul, Subgroup.coe_inv, LinearIsometryEquiv.coe_mul,
      Function.comp_apply] at hfix
    have hfix' := (LinearIsometryEquiv.symm_apply_eq (wedgeLabel h j : ℂ ≃ₗᵢ[ℝ] ℂ)).1 hfix
    rw [hfix', coe_wedgeLabel, hcoe, add_sub_cancel_left, wedgeIsometry_apply,
      ← mul_assoc, Int.cast_units_mul_self, one_mul, add_sub_cancel]

/-- Every point near `v` in a copy with label in the isotropy group of `v` is reached by turning. -/
private theorem exists_turn_eq_point (h : T.IsVertexRadius v u α ρ) {k : T.reflectionGroup}
    {x : T.carrier} (hk : k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩)
    (hx : (x : ℂ) ∈ ball v ρ) : ∃ t, turn h ‖(x : ℂ) - v‖ t = T.mirrorStructure.point k x := by
  obtain ⟨j, hj⟩ := h.mem_isotropy_iff_exists_wedgeIsometry.1 hk
  have hβ := (h.mem_carrier_iff x hx).1 x.property
  have hxv := Complex.eq_add_norm_mul_exp_arg v x u
  set β := (((x : ℂ) - v) / u).arg
  have hk : wedgeLabel h j = k := Subtype.ext ((coe_wedgeLabel h j).trans hj.symm)
  have ht : ((j.negOnePow : ℤ) : ℝ) * (j * α + (j.negOnePow : ℤ) * β - j * α) = β := by
    rw [add_sub_cancel_left, ← mul_assoc, Int.cast_units_mul_self, one_mul]
  refine ⟨j * α + (j.negOnePow : ℤ) * β, ?_⟩
  rw [turn_eq_wedgePoint h (j := j) ⟨norm_nonneg _, by rwa [← mem_ball_iff_norm]⟩
    (by rwa [add_sub_cancel_left, abs_mul, abs_unit_intCast, one_mul]), wedgePoint, hk, ht, ← hxv,
    toCarrier_coe]

/-- At distance `0` turning does nothing. -/
private theorem turn_zero (h : T.IsVertexRadius v u α ρ) (t t' : ℝ) : turn h 0 t = turn h 0 t' := by
  have hv := coe_toCarrier_wedge h ⟨le_rfl, h.pos⟩ (abs_sub_round_div_mul_le t h.mem_Ioo.1)
  rw [turn, turn, wedgePoint, wedgePoint]
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hv ⊢
  exact point_eq_point_of_mem_isotropy h hv (wedgeLabel_mem h _) (wedgeLabel_mem h _)

/-- Turning around the vertex has period `2n · α = 2π m`. -/
private theorem turn_add_mul_two_pi (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hn : n ≠ 0)
    (hmn : m.Coprime n) (hα : α = π * m / n) {r : ℝ} (hr : r ∈ Ico 0 ρ) (t : ℝ) (l : ℤ) :
    turn h r (t + l * (2 * π * m)) = turn h r t := by
  have ht := abs_sub_round_div_mul_le t h.mem_Ioo.1
  rw [turn.eq_def h r t]
  set i := round (t / α)
  have he : t + l * (2 * π * m) - (i + 2 * (n * l) : ℤ) * α = t - i * α := by
    push_cast
    linear_combination (-2 * (l : ℝ)) * natCast_mul_eq hn hα
  rw [turn_eq_wedgePoint h (j := i + 2 * (n * l)) hr (by rwa [he]), wedgePoint, wedgePoint, he,
    Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  congr 1
  refine Subtype.ext ?_
  rw [coe_wedgeLabel, coe_wedgeLabel, wedgeIsometry_eq_iff u hn hmn hα]
  exact ⟨l, by ring⟩

/-- Angles at the same position in copies with the same wedge isometry differ by a period. -/
private theorem exists_eq_add_of_wedgeIsometry_eq {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (hα : α = π * m / n) {i i' : ℤ} {t t' : ℝ}
    (hw : wedgeIsometry u α i = wedgeIsometry u α i')
    (hβ : ((i.negOnePow : ℤ) : ℝ) * (t - i * α) = (i'.negOnePow : ℤ) * (t' - i' * α)) :
    ∃ l : ℤ, t' = t + l * (2 * π * m) := by
  obtain ⟨l, hl⟩ := (wedgeIsometry_eq_iff u hn hmn hα).1 hw.symm
  obtain rfl : i' = i + 2 * (n * l) := by linear_combination hl
  rw [Int.negOnePow_add, Int.negOnePow_two_mul, mul_one] at hβ
  have h₃ := mul_left_cancel₀ (Int.cast_ne_zero.2 i.negOnePow.ne_zero) hβ
  refine ⟨l, ?_⟩
  push_cast at h₃
  linear_combination -h₃ + 2 * l * natCast_mul_eq hn hα

/-- Away from the vertex, angles that give the same point differ by a period. -/
private theorem exists_eq_add_of_turn_eq (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hn : n ≠ 0)
    (hmn : m.Coprime n) (hα : α = π * m / n) {r t t' : ℝ} (hr : r ∈ Ioo 0 ρ)
    (heq : turn h r t = turn h r t') : ∃ l : ℤ, t' = t + l * (2 * π * m) := by
  have ht := abs_sub_round_div_mul_le t h.mem_Ioo.1
  have ht' := abs_sub_round_div_mul_le t' h.mem_Ioo.1
  rw [turn, turn] at heq
  set i := round (t / α)
  set i' := round (t' / α)
  rw [wedgePoint, wedgePoint, MirrorStructure.point_eq_point_iff] at heq
  obtain ⟨hx, hk⟩ := heq
  have hc := coe_toCarrier_wedge h ⟨hr.1.le, hr.2⟩ ht
  -- the positions in the sector agree
  have hβ : ((i.negOnePow : ℤ) : ℝ) * (t - i * α) = (i'.negOnePow : ℤ) * (t' - i' * α) := by
    have h₁ := Complex.arg_add_mul_exp_sub_div v u hr.1
      (h.mem_Ioc_of_abs_le (β := (i.negOnePow : ℤ) * (t - i * α))
        (by rwa [abs_mul, abs_unit_intCast, one_mul]))
    have h₂ := Complex.arg_add_mul_exp_sub_div v u hr.1
      (h.mem_Ioc_of_abs_le (β := (i'.negOnePow : ℤ) * (t' - i' * α))
        (by rwa [abs_mul, abs_unit_intCast, one_mul]))
    rw [← h₁, ← h₂, ← hc, ← coe_toCarrier_wedge h ⟨hr.1.le, hr.2⟩ ht', hx]
  rcases lt_or_eq_of_le ht with hlt | hbd
  · rw [h.isotropy_eq_bot_of_abs_lt hr (by rwa [abs_mul, abs_unit_intCast, one_mul]) hc,
      Subgroup.mem_bot, inv_mul_eq_one] at hk
    exact exists_eq_add_of_wedgeIsometry_eq hn hmn hα
      (by rw [← coe_wedgeLabel h, hk, coe_wedgeLabel]) hβ
  · -- On a side, the copies are equal or neighbours.
    obtain ⟨δ, hδ, htδ⟩ := exists_eq_intCast_mul_of_abs_eq hbd
    rcases (wedgeLabel_inv_mul_mem_isotropy_iff h hδ hr htδ hc).1 hk with h₁ | h₁
    · exact exists_eq_add_of_wedgeIsometry_eq hn hmn hα
        (by rw [← coe_wedgeLabel h, ← h₁, coe_wedgeLabel]) hβ
    · rw [coe_wedgeLabel] at h₁
      exact exists_eq_add_of_wedgeIsometry_eq hn hmn hα h₁.symm
        ((negOnePow_add_mul_sub hδ htδ).trans hβ)

/-- **Turning around the vertex has period `2π m`**, and otherwise different angles give different
points. -/
private theorem turn_eq_turn_iff (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hn : n ≠ 0)
    (hmn : m.Coprime n) (hα : α = π * m / n) {r r' t t' : ℝ} (hr : r ∈ Ico 0 ρ)
    (hr' : r' ∈ Ico 0 ρ) :
    turn h r t = turn h r' t' ↔ r = r' ∧ (r = 0 ∨ ∃ l : ℤ, t' = t + l * (2 * π * m)) := by
  constructor
  · intro heq
    obtain ⟨hnorm, -, -⟩ := of_turn_eq_point h hr heq
    rw [coe_toCarrier_wedge h hr' (abs_sub_round_div_mul_le t' h.mem_Ioo.1),
      Complex.norm_add_mul_exp_sub v u hr'.1] at hnorm
    subst hnorm
    exact ⟨rfl, or_iff_not_imp_left.2 fun hr0 =>
      exists_eq_add_of_turn_eq h hn hmn hα ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), hr.2⟩ heq⟩
  · rintro ⟨rfl, rfl | ⟨l, rfl⟩⟩
    · exact turn_zero h t t'
    · exact (turn_add_mul_two_pi h hn hmn hα hr t l).symm

/-- Turning is continuous for bounded angles. -/
private theorem continuousOn_turn (h : T.IsVertexRadius v u α ρ) (n : ℕ) {R : ℝ} (hR : R < ρ) :
    ContinuousOn (fun p : ℝ × ℝ => turn h p.1 p.2) (Icc 0 R ×ˢ Icc (-(n * α)) (n * α)) := by
  have hα := h.mem_Ioo.1
  -- The rectangle is a finite union of closed sets on which the index of the copy is fixed.
  let A : Finset.Icc (-n : ℤ) n → Set (ℝ × ℝ) := fun j =>
    {p | p.1 ∈ Icc 0 R ∧ |p.2 - j * α| ≤ α / 2}
  have hA (j) : IsClosed (A j) :=
    (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ => |p.2 - j * α|) continuous_const)
  have hcont (j) : ContinuousOn (fun p : ℝ × ℝ => turn h p.1 p.2) (A j) := by
    have h₁ : ContinuousOn (fun p : ℝ × ℝ => wedgePoint h j p.1 p.2) (A j) := by
      refine (T.mirrorStructure.continuous_point _).comp_continuousOn
        (continuousOn_toCarrier.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ?_)
      exact h.add_mul_exp_mem_carrier ⟨hp.1.1, hp.1.2.trans_lt hR⟩
        (by rw [abs_mul, abs_unit_intCast, one_mul]; exact hp.2)
    exact h₁.congr fun p hp => turn_eq_wedgePoint h ⟨hp.1.1, hp.1.2.trans_lt hR⟩ hp.2
  refine ((locallyFinite_of_finite A).continuousOn_iUnion hA hcont).mono fun p hp => ?_
  have hp₂ := abs_sub_round_div_mul_le p.2 hα
  set j := round (p.2 / α)
  have hj : j ∈ Finset.Icc (-n : ℤ) n := by
    rw [abs_le] at hp₂
    have h₁ := hp.2.1
    have h₂ := hp.2.2
    rw [Finset.mem_Icc]
    constructor
    · by_contra! hlt
      have : (j : ℝ) + 1 ≤ -n := by exact_mod_cast hlt
      nlinarith
    · by_contra! hlt
      have : (n : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      nlinarith
  exact mem_iUnion.2 ⟨⟨j, hj⟩, hp.1, hp₂⟩

/-! ### The cone chart at the copy `1` -/

/-- The inverse of the cone chart: `ζ ↦ F(|ζ| ^ m / m, m arg ζ)`. -/
private noncomputable def coneInv (h : T.IsVertexRadius v u α ρ) (m : ℕ) (ζ : ℂ) :
    T.KatokZemlyakovSurface :=
  turn h (‖ζ‖ ^ m / m) (m * ζ.arg)

private theorem pow_div_mem_Icc {m : ℕ} (hm : m ≠ 0) {s : ℝ}
    (hs : s ∈ Icc 0 (min 1 (ρ / 2))) : s ^ m / m ∈ Icc 0 (ρ / 2) := by
  have h₁ : s ^ m ≤ s := pow_le_of_le_one hs.1 (hs.2.trans (min_le_left _ _)) hm
  have h₂ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have h₃ := pow_nonneg hs.1 m
  exact ⟨by positivity, (div_le_self h₃ h₂).trans (h₁.trans (hs.2.trans (min_le_right _ _)))⟩

/-- The inverse of the cone chart in polar coordinates, for all angles. -/
private theorem coneInv_mul_exp (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) (hα : α = π * m / n) {s : ℝ} (hs : s ∈ Icc 0 (min 1 (ρ / 2))) (θ : ℝ) :
    coneInv h m (s * Circle.exp θ) = turn h (s ^ m / m) (m * θ) := by
  have hr := pow_div_mem_Icc hm hs
  have hr' : s ^ m / m ∈ Ico 0 ρ := ⟨hr.1, hr.2.trans_lt (half_lt_self h.pos)⟩
  have hnorm : ‖(s : ℂ) * Circle.exp θ‖ = s := by
    rw [Circle.coe_exp, Complex.norm_ofReal_mul_exp_mul_I hs.1]
  rw [coneInv, hnorm, turn_eq_turn_iff h hn hmn hα hr' hr']
  refine ⟨rfl, ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact .inl (by simp [hm])
  · right
    rw [Complex.arg_ofReal_mul hs0]
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    refine ⟨-l, ?_⟩
    rw [hl]
    push_cast
    ring

private theorem injOn_coneInv (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) (hα : α = π * m / n) :
    InjOn (coneInv h m) (closedBall 0 (min 1 (ρ / 2))) := by
  intro ζ hζ ζ' hζ' heq
  have hs : ‖ζ‖ ∈ Icc 0 (min 1 (ρ / 2)) := ⟨norm_nonneg _, by simpa using hζ⟩
  have hs' : ‖ζ'‖ ∈ Icc 0 (min 1 (ρ / 2)) := ⟨norm_nonneg _, by simpa using hζ'⟩
  have hr := pow_div_mem_Icc hm hs
  have hr' := pow_div_mem_Icc hm hs'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  obtain ⟨h₁, h₂⟩ := (turn_eq_turn_iff h hn hmn hα ⟨hr.1, hr.2.trans_lt (half_lt_self h.pos)⟩
    ⟨hr'.1, hr'.2.trans_lt (half_lt_self h.pos)⟩).1 heq
  have hnorm : ‖ζ‖ = ‖ζ'‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm).1 ((div_left_inj₀ hm').1 h₁)
  rcases h₂ with h₂ | ⟨l, hl⟩
  · have : ‖ζ‖ = 0 := by simpa [hm] using h₂
    exact (norm_eq_zero.1 this).trans (norm_eq_zero.1 (hnorm.symm.trans this)).symm
  · rw [← Complex.norm_mul_exp_arg_mul_I ζ, ← Complex.norm_mul_exp_arg_mul_I ζ', hnorm,
      ← Circle.coe_exp, ← Circle.coe_exp]
    congr 2
    refine Circle.exp_eq_exp.2 ⟨-l, mul_left_cancel₀ hm' ?_⟩
    push_cast
    linear_combination -hl

private theorem continuousOn_coneInv (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : α = π * m / n) :
    ContinuousOn (coneInv h m) (closedBall 0 (min 1 (ρ / 2))) := by
  -- Polar coordinates map a compact rectangle onto the disc.
  set K : Set (ℝ × ℝ) := Icc 0 (min 1 (ρ / 2)) ×ˢ Icc (-π) π
  have hcont : ContinuousOn (fun p : ℝ × ℝ => turn h (p.1 ^ m / m) (m * p.2)) K := by
    refine (continuousOn_turn h n (half_lt_self h.pos)).comp
      (f := fun p : ℝ × ℝ => (p.1 ^ m / m, m * p.2)) (Continuous.continuousOn (by fun_prop))
      fun p hp => ⟨pow_div_mem_Icc hm hp.1, ?_⟩
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [natCast_mul_eq hn hα]
    exact ⟨by nlinarith [hm0, hp.2.1], by nlinarith [hm0, hp.2.2]⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let q (p : K) : closedBall (0 : ℂ) (min 1 (ρ / 2)) := ⟨p.val.1 * Circle.exp p.val.2, by
    rw [mem_closedBall_zero_iff, Circle.coe_exp,
      Complex.norm_ofReal_mul_exp_mul_I p.property.1.1]
    exact p.property.1.2⟩
  have hq : IsQuotientMap q := by
    refine .of_surjective_continuous (fun ζ => ?_) (by fun_prop)
    exact ⟨⟨(‖(ζ : ℂ)‖, (ζ : ℂ).arg), ⟨norm_nonneg _, mem_closedBall_zero_iff.1 ζ.property⟩,
      (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
      Subtype.ext (Complex.norm_mul_exp_arg_mul_I _)⟩
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  exact hcont.domRestrict.congr fun p => (coneInv_mul_exp h hm hn hmn hα p.property.1 p.val.2).symm

/-- The image of the open disc consists of the points close to `v` of the copies around it. -/
private theorem point_mem_image_coneInv (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : α = π * m / n) {k : T.reflectionGroup}
    {x : T.carrier} : T.mirrorStructure.point k x ∈ coneInv h m '' ball 0 (min 1 (ρ / 2)) ↔
      k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩ ∧
        (x : ℂ) ∈ ball v ((min 1 (ρ / 2)) ^ m / m) := by
  have hR : 0 < min 1 (ρ / 2) := lt_min one_pos (half_pos h.pos)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  constructor
  · rintro ⟨ζ, hζ, hx⟩
    have hζ' : ‖ζ‖ < min 1 (ρ / 2) := by simpa using hζ
    have hr := pow_div_mem_Icc hm ⟨norm_nonneg ζ, hζ'.le⟩
    obtain ⟨h₁, h₂, -⟩ := of_turn_eq_point h ⟨hr.1, hr.2.trans_lt (half_lt_self h.pos)⟩ hx
    refine ⟨h₂, ?_⟩
    rw [mem_ball_iff_norm, h₁]
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hζ' (norm_nonneg _) hm) hm'
  · rintro ⟨hk, hx⟩
    have hRρ := pow_div_mem_Icc hm (right_mem_Icc.2 hR.le)
    obtain ⟨t, ht⟩ := exists_turn_eq_point h hk
      (ball_subset_ball (hRρ.2.trans (half_lt_self h.pos).le) hx)
    rw [mem_ball_iff_norm, lt_div_iff₀ hm'] at hx
    set r := ‖(x : ℂ) - v‖
    have hr0 : 0 ≤ r * m := by positivity
    have hpow : ((r * m) ^ (m⁻¹ : ℝ)) ^ m = r * m := Real.rpow_inv_natCast_pow hr0 hm
    have hs0 : 0 ≤ (r * m) ^ (m⁻¹ : ℝ) := Real.rpow_nonneg hr0 _
    have hsR : (r * m) ^ (m⁻¹ : ℝ) < min 1 (ρ / 2) :=
      lt_of_pow_lt_pow_left₀ m hR.le (by rwa [hpow])
    refine ⟨((r * m) ^ (m⁻¹ : ℝ) : ℝ) * Circle.exp (t / m), ?_, ?_⟩
    · rw [mem_ball_zero_iff, Circle.coe_exp, Complex.norm_ofReal_mul_exp_mul_I hs0]
      exact hsR
    · rw [coneInv_mul_exp h hm hn hmn hα ⟨hs0, hsR.le⟩, hpow, mul_div_cancel_right₀ _ hm'.ne',
        mul_div_cancel₀ _ hm'.ne', ht]

private theorem isOpen_image_coneInv (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : α = π * m / n) :
    IsOpen (coneInv h m '' ball 0 (min 1 (ρ / 2))) := by
  refine T.mirrorStructure.isOpen_unfolding_iff.2 fun k => ?_
  have : T.mirrorStructure.point k ⁻¹' (coneInv h m '' ball 0 (min 1 (ρ / 2))) =
      {_x | k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩} ∩
        Subtype.val ⁻¹' ball v ((min 1 (ρ / 2)) ^ m / m) := by
    ext x
    exact point_mem_image_coneInv h hm hn hmn hα
  rw [this]
  exact isOpen_const.inter (isOpen_ball.preimage continuous_subtypeVal)

private theorem continuousOn_invFunOn_coneInv (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : α = π * m / n) :
    ContinuousOn (Function.invFunOn (coneInv h m) (ball 0 (min 1 (ρ / 2))))
      (coneInv h m '' ball 0 (min 1 (ρ / 2))) :=
  have hinj := injOn_coneInv h hm hn hmn hα
  (continuousOn_coneInv h hm hn hmn hα).continuousOn_invFunOn_image_of_isCompact
    (isCompact_closedBall _ _) ball_subset_closedBall (hinj.mono ball_subset_closedBall)
    (disjoint_sdiff_left.image hinj sdiff_subset ball_subset_closedBall)

/-- **The cone chart at the copy `1`**, the inverse of `coneInv` on an open disc. -/
private noncomputable def coneChart (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : α = π * m / n) :
    OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ where
  toPartialEquiv := (InjOn.toPartialEquiv (coneInv h m) (ball 0 (min 1 (ρ / 2)))
    ((injOn_coneInv h hm hn hmn hα).mono ball_subset_closedBall)).symm
  open_source := isOpen_image_coneInv h hm hn hmn hα
  open_target := isOpen_ball
  continuousOn_toFun := continuousOn_invFunOn_coneInv h hm hn hmn hα
  continuousOn_invFun := (continuousOn_coneInv h hm hn hmn hα).mono ball_subset_closedBall

private theorem source_coneChart (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : α = π * m / n) :
    (coneChart h hm hn hmn hα).source = coneInv h m '' ball 0 (min 1 (ρ / 2)) := by
  simp only [coneChart, PartialEquiv.symm_source, InjOn.toPartialEquiv,
    BijOn.toPartialEquiv_target]

private theorem target_coneChart (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : α = π * m / n) :
    (coneChart h hm hn hmn hα).target = ball 0 (min 1 (ρ / 2)) := by
  simp only [coneChart, PartialEquiv.symm_target, InjOn.toPartialEquiv,
    BijOn.toPartialEquiv_source]

/-- The cone chart is a left inverse of `coneInv` on the disc. -/
private theorem coneChart_coneInv (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : α = π * m / n) {ζ : ℂ}
    (hζ : ζ ∈ ball 0 (min 1 (ρ / 2))) : coneChart h hm hn hmn hα (coneInv h m ζ) = ζ := by
  simpa only [coneChart, OpenPartialHomeomorph.coe_mk, InjOn.toPartialEquiv,
    BijOn.toPartialEquiv_symm_apply] using
    ((injOn_coneInv h hm hn hmn hα).mono ball_subset_closedBall).leftInvOn_invFunOn hζ

/-- **The values of the cone chart at the copy `1`.** Around the point `[1, v]` there is a chart `φ`
onto a disc such that `u φ ^ m / m = k (x - v)` at the points `[k, x]`. -/
private theorem exists_chart_vertex (h : T.IsVertexRadius v u α ρ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : α = π * m / n) :
    ∃ φ : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ,
      T.mirrorStructure.point 1 ⟨v, h.mem_carrier⟩ ∈ φ.source ∧ (∃ R > 0, φ.target = ball 0 R) ∧
      ∀ k x, T.mirrorStructure.point k x ∈ φ.source →
        k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩ ∧ (x : ℂ) ∈ ball v ρ ∧
          u * (φ (T.mirrorStructure.point k x) ^ m / m) = (k : ℂ ≃ₗᵢ[ℝ] ℂ) (x - v) := by
  have hR : 0 < min 1 (ρ / 2) := lt_min one_pos (half_pos h.pos)
  refine ⟨coneChart h hm hn hmn hα, ?_, ⟨_, hR, target_coneChart h hm hn hmn hα⟩, ?_⟩
  · rw [source_coneChart, point_mem_image_coneInv h hm hn hmn hα]
    exact ⟨one_mem _,
      mem_ball_self (div_pos (pow_pos hR m) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)))⟩
  · intro k x hkx
    rw [source_coneChart] at hkx
    obtain ⟨ζ, hζ, hζx⟩ := hkx
    have hφ : coneChart h hm hn hmn hα (T.mirrorStructure.point k x) = ζ := by
      rw [← hζx, coneChart_coneInv h hm hn hmn hα hζ]
    have hr := pow_div_mem_Icc hm ⟨norm_nonneg ζ, by simpa using ball_subset_closedBall hζ⟩
    have hr' := hr.2.trans_lt (half_lt_self h.pos)
    obtain ⟨h₁, h₂, h₃⟩ := of_turn_eq_point h ⟨hr.1, hr'⟩ hζx
    refine ⟨h₂, by rwa [mem_ball_iff_norm, h₁], ?_⟩
    rw [hφ, h₃]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ζ, ← Circle.coe_exp]
    rw [mul_pow, ← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul]
    push_cast
    ring

/-! ### Cone charts at all vertex points -/

/-- A point over the centre of the disc lies in a copy whose label is a rotation. -/
private theorem exists_rotation_point_eq (h : T.IsVertexRadius v u α ρ) (g : T.reflectionGroup) :
    ∃ (g' : T.reflectionGroup) (a : Circle), (g' : ℂ ≃ₗᵢ[ℝ] ℂ) = rotation a ∧
      T.mirrorStructure.point g ⟨v, h.mem_carrier⟩ =
        T.mirrorStructure.point g' ⟨v, h.mem_carrier⟩ := by
  rcases Complex.exists_eq_rotation_or_eq_conjReflection (g : ℂ ≃ₗᵢ[ℝ] ℂ) with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact ⟨g, a, ha, rfl⟩
  · obtain ⟨k, hk, hk1⟩ := h.exists_mem_isotropy_eq_wedgeIsometry 1
    refine ⟨g * k, b * (u ^ 2 * Circle.exp ((1 : ℤ) * α))⁻¹, ?_,
      T.mirrorStructure.point_eq_point_iff.2 ⟨rfl, by rwa [inv_mul_cancel_left]⟩⟩
    rw [Subgroup.coe_mul, hb, hk1, wedgeIsometry_of_not_even _ _ (by decide),
      Complex.conjReflection_mul_conjReflection]

/-- If `ψ ^ m / m` is `k (y - x)` at the points `[k, y]` of the domain of `ψ`, and only copies
`k ∈ g' G_x` meet this domain, where the isotropy group `G_x` is finite, then `ψ ^ m / m` is
developing. -/
private theorem isDevelopingOn_pow_div {x : T.carrier} [Finite (T.mirrorStructure.isotropy x)]
    {m : ℕ} {ψ : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ} (g' : T.reflectionGroup)
    (hval : ∀ (k : T.reflectionGroup) (y : T.carrier), T.mirrorStructure.point k y ∈ ψ.source →
      ψ (T.mirrorStructure.point k y) ^ m / m = (k : ℂ ≃ₗᵢ[ℝ] ℂ) (y - x))
    (hiso : ∀ (k : T.reflectionGroup) (y : T.carrier), T.mirrorStructure.point k y ∈ ψ.source →
      g'⁻¹ * k ∈ T.mirrorStructure.isotropy x) :
    IsDevelopingOn (fun p => ψ p ^ m / m) ψ.source := by
  refine ⟨ψ.open_source, (ψ.continuousOn.pow m).div_const _,
    range fun k : T.mirrorStructure.isotropy x => -((g' * k : T.reflectionGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) x,
    finite_range _, fun k y hy => ⟨⟨_, hiso k y hy⟩, ?_⟩⟩
  rw [hval k y hy, map_sub _ (y : ℂ), sub_sub_cancel_left]
  exact congrArg (fun l : T.reflectionGroup => -(l : ℂ ≃ₗᵢ[ℝ] ℂ) x) (mul_inv_cancel_left g' k)

/-- If the label `g'` is the rotation by `a`, then `k z = a · (g'⁻¹ k) z`. -/
private theorem apply_eq_mul_inv_mul_apply {g' : T.reflectionGroup} {a : Circle}
    (ha : (g' : ℂ ≃ₗᵢ[ℝ] ℂ) = rotation a) (k : T.reflectionGroup) (z : ℂ) :
    (k : ℂ ≃ₗᵢ[ℝ] ℂ) z = a * ((g'⁻¹ * k : T.reflectionGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) z := by
  rw [← rotation_apply, ← ha]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, LinearIsometryEquiv.coe_mul,
    LinearIsometryEquiv.coe_inv, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **The vertex points are cone points.** Let `x` be a vertex of a table, or another point of its
frontier, with interior angle `π m / n` in lowest terms. Then every point `[g, x]` over `x` has a
cone chart of multiplicity `m` for the translation atlas on the complement of the vertex points: its
cone angle is `2π m`. For `m = 1` the point is a regular point of the flat structure. The reflection
group may be infinite. -/
theorem exists_isConeChart (g : T.reflectionGroup) {x : T.carrier}
    (hx : (x : ℂ) ∈ frontier T.carrier) {m n : ℕ} (hmn : m.Coprime n)
    (hα : T.interiorAngle x = π * m / n) :
    ∃ φ, IsConeChart T.vertexPoints m (T.mirrorStructure.point g x) φ := by
  obtain ⟨u, ρ, h⟩ := exists_isVertexRadius hx
  obtain ⟨hm, hn⟩ := h.ne_zero_and_ne_zero hα
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  obtain ⟨g', a, ha, hg'⟩ := exists_rotation_point_eq h g
  -- A root of the rotation that carries the chart at the copy `1` to the chart at the copy `g'`.
  obtain ⟨b, hb⟩ := (a * u).exists_pow_nat_eq hm
  obtain ⟨φ, hφv, ⟨R, hR, hφR⟩, hφ⟩ := exists_chart_vertex h hm hn hmn hα
  set ψ : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ :=
    (Homeomorph.smul g'⁻¹).transOpenPartialHomeomorph
      (φ.transHomeomorph (rotation b).toHomeomorph)
  -- The values and the domain of the composition `ψ`.
  have hψa (p) : ψ p = b * φ (g'⁻¹ • p) := by simp [ψ, rotation_apply]
  have hψs (p) : p ∈ ψ.source ↔ g'⁻¹ • p ∈ φ.source := by simp [ψ]
  have hval (k : T.reflectionGroup) (y : T.carrier) (hy : T.mirrorStructure.point k y ∈ ψ.source) :
      ψ (T.mirrorStructure.point k y) ^ m / m = (k : ℂ ≃ₗᵢ[ℝ] ℂ) (y - x) := by
    rw [hψs, MirrorStructure.smul_point] at hy
    have h₁ := (hφ _ _ hy).2.2
    have hb' : (b : ℂ) ^ m = a * u := by exact_mod_cast congrArg Circle.coeHom hb
    rw [hψa, MirrorStructure.smul_point, apply_eq_mul_inv_mul_apply ha k, ← h₁, mul_pow, hb']
    ring
  have hfin : Finite (T.mirrorStructure.isotropy x) := Nat.finite_of_card_ne_zero (by
    rw [h.natCard_isotropy hmn hα]
    lia)
  have hdev := isDevelopingOn_pow_div g' hval fun k y hy =>
    (hφ _ _ (by rwa [hψs, MirrorStructure.smul_point] at hy)).1
  have hmem : T.mirrorStructure.point g x ∈ ψ.source := by
    rw [hg', hψs, MirrorStructure.smul_point, inv_mul_cancel]
    exact hφv
  refine ⟨ψ, hmem, ?_, ⟨R, hR, ?_⟩, fun q hq hqS => ?_, fun q hq => ?_⟩
  · have h₁ := hval g x hmem
    rw [sub_self, map_zero, div_eq_zero_iff, or_iff_left hm'] at h₁
    exact eq_zero_of_pow_eq_zero h₁
  · have : ψ.target = (rotation b).toHomeomorph.symm ⁻¹' φ.target := by simp [ψ]
    rw [this, hφR]
    ext z
    rw [mem_preimage, LinearIsometryEquiv.coe_symm_toHomeomorph, mem_ball_zero_iff,
      mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  · induction q using MirrorStructure.Unfolding.induction_on with
    | point k y =>
      rw [hψs, MirrorStructure.smul_point] at hq
      obtain ⟨h₁, h₂, -⟩ := hφ _ _ hq
      obtain rfl : y = x := Subtype.ext (h.eq_of_mem_vertexSet _ h₂ (point_mem_vertexPoints.1 hqS))
      rw [hg']
      exact (T.mirrorStructure.point_eq_point_iff.2 ⟨rfl, h₁⟩).symm
  · obtain ⟨c, hc⟩ := hdev.exists_eventuallyEq_chartAt hq
    exact exists_mem_maximalAtlas_of_eventuallyEq_add_chartAt hc
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hq))

end TauCeti.PolygonalTable
