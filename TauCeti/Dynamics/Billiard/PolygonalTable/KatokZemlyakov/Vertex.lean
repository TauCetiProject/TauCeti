/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Dynamics.Billiard.PolygonalTable.InteriorAngle
public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov
import TauCeti.Dynamics.Billiard.PolygonalTable.Unfolding
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# The copies of a polygonal table around a vertex

Near a vertex `v` a polygonal table is a sector with bisector `u` and opening `α`, the interior
angle. Going around the image of `v` in the Katok–Zemlyakov surface one crosses, one after the
other, copies of this sector, each reflected in a side of the previous one. In the coordinate
`z - v` the `j`-th copy is the image of the sector under the isometry `w_j`
(`TauCeti.PolygonalTable.wedgeIsometry`): the rotation by `j α` if `j` is even, and
`z ↦ u² e^{ijα} conj z` if `j` is odd. It maps the point `r u e^{iβ}` of the sector to
`r u e^{i(jα ± β)}`, with the sign `+` for even and `-` for odd `j`.

The isometries `w_j`, `j ∈ ℤ`, are the elements of the isotropy group of `v`. If `α = π m / n` in
lowest terms, then `w_i = w_j` exactly when `2n` divides `i - j`, so `2n` copies meet at the vertex,
with total angle `2n · α = 2π m`.

## Main definitions

* `TauCeti.PolygonalTable.wedgeIsometry`: the isometry `w_j`.
* `TauCeti.PolygonalTable.IsVertexNhd`: the radii of the discs about a vertex in which the table is
  a sector and which meet only the sides through the vertex.

## Main results

* `TauCeti.PolygonalTable.wedgeIsometry_eq_iff`: `w_i = w_j` exactly when `2n ∣ i - j`.
* `TauCeti.PolygonalTable.exists_isVertexNhd`: small radii have this property.
* `TauCeti.PolygonalTable.IsVertexNhd.mem_isotropy_iff_exists_wedgeIsometry`: the isotropy group
  of a vertex consists of the `w_j`.
* `TauCeti.PolygonalTable.IsVertexNhd.natCard_isotropy`: it has order `2n`.
* `TauCeti.PolygonalTable.IsVertexNhd.isotropy_eq_bot`,
  `TauCeti.PolygonalTable.IsVertexNhd.mem_isotropy_iff`: the isotropy groups of the other points of
  such a disc.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open Set Topology Filter Metric ComplexConjugate
open TauCeti.Complex (conjReflection)
open scoped Real

namespace TauCeti.PolygonalTable

/-! ### The wedge isometries -/

/-- The sign `1` for even and `-1` for odd `j`. -/
def wedgeSign (j : ℤ) : ℤ :=
  if Even j then 1 else -1

theorem wedgeSign_of_even {j : ℤ} (hj : Even j) : wedgeSign j = 1 := ite_eq_left hj

theorem wedgeSign_of_not_even {j : ℤ} (hj : ¬ Even j) : wedgeSign j = -1 := ite_eq_right hj

/-- The sign is `1` or `-1`. -/
theorem wedgeSign_eq_or (j : ℤ) : wedgeSign j = 1 ∨ wedgeSign j = -1 := by
  by_cases h : Even j
  · exact .inl (wedgeSign_of_even h)
  · exact .inr (wedgeSign_of_not_even h)

/-- The square of the sign is `1`. -/
@[simp]
theorem wedgeSign_mul_self (j : ℤ) : wedgeSign j * wedgeSign j = 1 := by
  rcases wedgeSign_eq_or j with h | h <;> rw [h] <;> rfl

/-- The sign has period `2`. -/
theorem wedgeSign_add_of_even {i : ℤ} (j : ℤ) (hi : Even i) :
    wedgeSign (j + i) = wedgeSign j := by
  simp only [wedgeSign, Int.even_add, hi, iff_true]

/-- Neighbouring integers have opposite signs. -/
theorem wedgeSign_add_wedgeSign_mul {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ℤ) :
    wedgeSign (j + wedgeSign j * ε) = -wedgeSign j := by
  have hodd : ¬ Even (wedgeSign j * ε) := by
    rcases wedgeSign_eq_or j with h | h <;> rcases hε with rfl | rfl <;> rw [h] <;> decide
  by_cases h : Even j
  · rw [wedgeSign_of_not_even (by simp [Int.even_add, h, hodd]), wedgeSign_of_even h]
  · rw [wedgeSign_of_even (by simp [Int.even_add, h, hodd]), wedgeSign_of_not_even h, neg_neg]

/-- The **wedge isometry** `w_j` of the sector with bisector `u` and opening `α`: the rotation by
`j α` for even `j` and `z ↦ u² e^{ijα} conj z` for odd `j`. The sectors `w_j S`, `j = 0, 1, 2, …`,
are obtained from the sector `S` by successive reflection in the sides. -/
noncomputable def wedgeIsometry (u : Circle) (α : ℝ) (j : ℤ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if Even j then rotation (Circle.exp (j * α)) else conjReflection (u ^ 2 * Circle.exp (j * α))

theorem wedgeIsometry_of_even (u : Circle) (α : ℝ) {j : ℤ} (hj : Even j) :
    wedgeIsometry u α j = rotation (Circle.exp (j * α)) := ite_eq_left hj

theorem wedgeIsometry_of_not_even (u : Circle) (α : ℝ) {j : ℤ} (hj : ¬ Even j) :
    wedgeIsometry u α j = conjReflection (u ^ 2 * Circle.exp (j * α)) := ite_eq_right hj

@[simp]
theorem wedgeIsometry_zero (u : Circle) (α : ℝ) : wedgeIsometry u α 0 = 1 := by
  rw [wedgeIsometry_of_even u α Even.zero, Int.cast_zero, zero_mul, Circle.exp_zero, map_one]

/-- The wedge isometry `w_j` maps the direction at angle `β` from the bisector to the direction at
angle `jα + β` for even and `jα - β` for odd `j`. -/
theorem wedgeIsometry_apply (u : Circle) (α : ℝ) (j : ℤ) (r β : ℝ) :
    wedgeIsometry u α j (r * (u * Circle.exp β : Circle)) =
      r * (u * Circle.exp (j * α + wedgeSign j * β) : Circle) := by
  by_cases hj : Even j
  · rw [wedgeIsometry_of_even u α hj, wedgeSign_of_even hj, rotation_apply, Int.cast_one, one_mul,
      Circle.exp_add]
    push_cast
    ring
  · rw [wedgeIsometry_of_not_even u α hj, wedgeSign_of_not_even hj, Complex.conjReflection_apply,
      map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, mul_left_comm,
      ← Circle.coe_mul]
    congr 2
    rw [Circle.exp_add, Int.cast_neg, Int.cast_one, neg_one_mul, Circle.exp_neg, mul_inv, pow_two]
    calc u * u * Circle.exp (j * α) * (u⁻¹ * (Circle.exp β)⁻¹)
        = (u * u⁻¹) * (u * (Circle.exp (j * α) * (Circle.exp β)⁻¹)) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, one_mul]

/-- Reflection in the side of the sector at angle `ε α / 2`, `ε = ±1`, leads from a wedge isometry
to one of its two neighbours. -/
theorem wedgeIsometry_mul_conjReflection (u : Circle) (α : ℝ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (j : ℤ) : wedgeIsometry u α j * conjReflection (u ^ 2 * Circle.exp (ε * α)) =
      wedgeIsometry u α (j + wedgeSign j * ε) := by
  have hsign := wedgeSign_add_wedgeSign_mul hε j
  by_cases hj : Even j
  · have hj' : ¬ Even (j + wedgeSign j * ε) := fun h => by
      rw [wedgeSign_of_even h, wedgeSign_of_even hj] at hsign
      exact absurd hsign (by decide)
    rw [wedgeIsometry_of_even u α hj, wedgeIsometry_of_not_even u α hj', wedgeSign_of_even hj,
      Complex.rotation_mul_conjReflection, one_mul, Int.cast_add, add_mul, Circle.exp_add]
    congr 1
    ac_rfl
  · have hj' : Even (j + wedgeSign j * ε) := by
      by_contra h
      rw [wedgeSign_of_not_even h, wedgeSign_of_not_even hj] at hsign
      exact absurd hsign (by decide)
    rw [wedgeIsometry_of_not_even u α hj, wedgeIsometry_of_even u α hj', wedgeSign_of_not_even hj,
      Complex.conjReflection_mul_conjReflection, neg_one_mul, Int.cast_add, Int.cast_neg, add_mul,
      neg_mul, Circle.exp_add, Circle.exp_neg]
    congr 1
    rw [mul_inv]
    calc u ^ 2 * Circle.exp (j * α) * ((u ^ 2)⁻¹ * (Circle.exp (ε * α))⁻¹)
        = (u ^ 2 * (u ^ 2)⁻¹) * (Circle.exp (j * α) * (Circle.exp (ε * α))⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, one_mul]

/-- **There are `2n` wedge isometries** when the opening is `α = π m / n` in lowest terms:
`w_i = w_j` exactly when `2n` divides `i - j`. -/
theorem wedgeIsometry_eq_iff (u : Circle) {α : ℝ} {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (hα : α = π * m / n) {i j : ℤ} :
    wedgeIsometry u α i = wedgeIsometry u α j ↔ (2 * n : ℤ) ∣ i - j := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hexp : Circle.exp (i * α) = Circle.exp (j * α) ↔ (2 * n : ℤ) ∣ (i - j) * m := by
    rw [Circle.exp_eq_exp]
    refine exists_congr fun k => ?_
    rw [hα, ← Int.cast_inj (α := ℝ)]
    push_cast
    constructor <;> intro h
    · field_simp at h
      linear_combination h
    · field_simp
      linear_combination h
  constructor
  · intro h
    have hpar : Even i ↔ Even j := by
      by_cases hi : Even i <;> by_cases hj : Even j <;> simp only [hi, hj]
      · rw [wedgeIsometry_of_even u α hi, wedgeIsometry_of_not_even u α hj] at h
        exact absurd h (Complex.rotation_ne_conjReflection _ _)
      · rw [wedgeIsometry_of_not_even u α hi, wedgeIsometry_of_even u α hj] at h
        exact absurd h (Complex.conjReflection_ne_rotation _ _)
    have hdvd : (2 * n : ℤ) ∣ (i - j) * m := by
      refine hexp.1 ?_
      by_cases hi : Even i
      · rw [wedgeIsometry_of_even u α hi, wedgeIsometry_of_even u α (hpar.1 hi)] at h
        exact rotation_injective h
      · rw [wedgeIsometry_of_not_even u α hi, wedgeIsometry_of_not_even u α (hpar.not.1 hi),
          Complex.conjReflection_inj] at h
        exact mul_left_cancel h
    obtain ⟨l, hl⟩ : Even (i - j) := Int.even_sub.2 hpar
    rw [show i - j = 2 * l by lia] at hdvd ⊢
    rw [mul_assoc] at hdvd
    refine mul_dvd_mul_left 2 ((Int.isCoprime_iff_gcd_eq_one.2 ?_).dvd_of_dvd_mul_right
      ((mul_dvd_mul_iff_left two_ne_zero).1 hdvd))
    rw [Int.gcd_natCast_natCast]
    exact hmn.symm
  · intro h
    have hpar : Even i ↔ Even j := Int.even_sub.1 (even_iff_two_dvd.2 ((dvd_mul_right 2 _).trans h))
    have he := hexp.2 (h.mul_right _)
    by_cases hi : Even i
    · rw [wedgeIsometry_of_even u α hi, wedgeIsometry_of_even u α (hpar.1 hi), he]
    · rw [wedgeIsometry_of_not_even u α hi, wedgeIsometry_of_not_even u α (hpar.not.1 hi), he]

/-! ### Polar coordinates about a vertex -/

/-- A point `z ≠ v` has polar coordinates `r = |z - v| > 0` and `β = arg ((z - v) / u)` about `v`,
with respect to the direction `u`. -/
theorem eq_add_norm_mul_exp_arg (v z : ℂ) (u : Circle) :
    z = v + ‖z - v‖ * (u * Circle.exp ((z - v) / u).arg : Circle) := by
  have h : (‖(z - v) / u‖ : ℂ) * Circle.exp ((z - v) / u).arg = (z - v) / u := by
    rw [Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I _
  rw [norm_div, Circle.norm_coe, div_one] at h
  rw [Circle.coe_mul, mul_left_comm, h, mul_div_cancel₀ _ u.coe_ne_zero, add_sub_cancel]

/-- The angle of the point with polar coordinates `r > 0` and `β ∈ (-π, π]` is `β`. -/
theorem arg_add_mul_exp_sub_div (v : ℂ) (u : Circle) {r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Ioc (-π) π) :
    ((v + r * (u * Circle.exp β : Circle) - v) / u).arg = β := by
  rw [add_sub_cancel_left, Circle.coe_mul, mul_left_comm, mul_div_cancel_left₀ _ u.coe_ne_zero,
    Complex.arg_ofReal_mul hr, Circle.arg_exp hβ.1 hβ.2]

/-- The point with polar coordinates `r ≥ 0` and `β` has distance `r` from the centre. -/
theorem norm_add_mul_exp_sub (v : ℂ) (u : Circle) {r : ℝ} (hr : 0 ≤ r) (β : ℝ) :
    ‖v + r * (u * Circle.exp β : Circle) - v‖ = r := by
  rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

/-! ### Neighbourhoods of a vertex -/

variable {T : PolygonalTable}

/-- The number `ρ > 0` is a *vertex radius* at the point `v`, for the direction `u` and the angle
`α`, if in the disc of radius `ρ` about `v` the table is the sector with vertex `v`, bisector `u`
and opening `α`, and if the disc meets only sides through `v` and contains no vertex other than
`v`. -/
structure IsVertexNhd (T : PolygonalTable) (v : ℂ) (u : Circle) (α ρ : ℝ) : Prop where
  /-- A vertex radius is positive. -/
  pos : 0 < ρ
  /-- The opening of the sector lies in `(0, 2π)`. -/
  mem_Ioo : α ∈ Ioo 0 (2 * π)
  /-- In the disc the table is a closed sector. -/
  mem_carrier_iff : ∀ z ∈ ball v ρ, z ∈ T.carrier ↔ |((z - v) / u).arg| ≤ α / 2
  /-- In the disc the interior of the table is an open sector. -/
  mem_interior_iff : ∀ z ∈ ball v ρ, z ≠ v →
    (z ∈ interior T.carrier ↔ |((z - v) / u).arg| < α / 2)
  /-- A side that meets the disc passes through `v`. -/
  mem_side_of_mem_side : ∀ z ∈ ball v ρ, ∀ t : T.Side, z ∈ T.side t → v ∈ T.side t
  /-- The disc contains no vertex other than `v`. -/
  eq_of_mem_vertexSet : ∀ z ∈ ball v ρ, z ∈ T.vertexSet → z = v

/-- **Around every point of the frontier of a table there are vertex radii**, for its interior
angle. -/
theorem exists_isVertexNhd {v : ℂ} (hv : v ∈ frontier T.carrier) :
    ∃ u ρ, T.IsVertexNhd v u (T.interiorAngle v) ρ := by
  obtain ⟨u, hu⟩ := exists_isSectorAt_interiorAngle hv
  have h₁ : ∀ᶠ z in 𝓝 v, ∀ t : T.Side, z ∈ T.side t → v ∈ T.side t := by
    refine eventually_all.2 fun t => ?_
    by_cases ht : v ∈ T.side t
    · exact .of_forall fun _ _ => ht
    · filter_upwards [(T.isClosed_side t).isOpen_compl.mem_nhds ht] with z hz hzt
      exact absurd hzt hz
  have h₂ : ∀ᶠ z in 𝓝 v, z ∈ T.vertexSet → z = v := by
    filter_upwards [(T.finite_vertexSet.subset (sdiff_subset (t := {v}))).isClosed.isOpen_compl
      |>.mem_nhds fun h => h.2 rfl] with z hz hzv
    exact by_contra fun hne => hz ⟨hzv, hne⟩
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 (((hu.eventually_mem_iff.and
    (eventually_nhdsWithin_iff.1 hu.eventually_mem_interior_iff)).and h₁).and h₂)
  exact ⟨u, ρ, hρ, hu.mem_Ioo, fun z hz => (h z hz).1.1.1, fun z hz => (h z hz).1.1.2,
    fun z hz => (h z hz).1.2, fun z hz => (h z hz).2⟩

/-- The linear part of the reflection in a side through `x` and `y` fixes `x - y`. -/
private theorem sideReflection_sub_eq_self {s : T.Side} {x y : ℂ} (hx : x ∈ T.side s)
    (hy : y ∈ T.side s) : Billiard.sideReflection s.direction (x - y) = x - y := by
  have h₁ := sideLineReflection_eq_self hx
  have h₂ := sideLineReflection_eq_self hy
  rw [sideLineReflection_apply, map_sub] at h₁ h₂
  rw [map_sub]
  linear_combination h₁ - h₂

/-- A side reflection that fixes the direction at angle `ε α / 2` from `u` is determined. -/
private theorem sideReflection_eq_conjReflection {s : T.Side} {r α : ℝ} {ε : ℤ} (hr : r ≠ 0)
    {u : Circle}
    (h : Billiard.sideReflection s.direction (r * (u * Circle.exp (ε * (α / 2)) : Circle)) =
      r * (u * Circle.exp (ε * (α / 2)) : Circle)) :
    Billiard.sideReflection s.direction = conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
  rw [← Complex.real_smul, map_smul] at h
  have h' := smul_right_injective ℂ hr h
  rcases (LinearIsometryEquiv.apply_circle_eq_self_iff _ _).1 h' with h₁ | h₁
  · rw [Billiard.sideReflection_eq_conjReflection_sq, ← map_one rotation] at h₁
    exact absurd h₁ (Complex.conjReflection_ne_rotation _ _)
  · rw [h₁, mul_pow, ← Circle.exp_nsmul]
    congr 3
    rw [nsmul_eq_mul]
    push_cast
    ring

namespace IsVertexNhd

variable {v : ℂ} {u : Circle} {α ρ : ℝ}

/-- Half the opening of the sector at a vertex lies in `(0, π)`. -/
theorem half_mem_Ioo (h : T.IsVertexNhd v u α ρ) : α / 2 ∈ Ioo 0 π :=
  ⟨half_pos h.mem_Ioo.1, by linarith [h.mem_Ioo.2]⟩

/-- An angle at most `α / 2` lies in `(-π, π]`. -/
theorem mem_Ioc_of_abs_le (h : T.IsVertexNhd v u α ρ) {β : ℝ} (hβ : |β| ≤ α / 2) :
    β ∈ Ioc (-π) π :=
  have h₁ := h.half_mem_Ioo.2
  ⟨by linarith [(abs_le.1 hβ).1], by linarith [(abs_le.1 hβ).2]⟩

/-- A point with polar radius less than the vertex radius lies in the disc. -/
theorem add_mul_exp_mem_ball {r : ℝ} (hr : r ∈ Ico 0 ρ) (β : ℝ) :
    v + r * (u * Circle.exp β : Circle) ∈ ball v ρ := by
  rw [mem_ball_iff_norm, norm_add_mul_exp_sub v u hr.1]
  exact hr.2

/-- The points `v + r u e^{iβ}` with `0 ≤ r < ρ` and `|β| ≤ α / 2` lie in the table. -/
theorem add_mul_exp_mem_carrier (h : T.IsVertexNhd v u α ρ) {r β : ℝ} (hr : r ∈ Ico 0 ρ)
    (hβ : |β| ≤ α / 2) : v + r * (u * Circle.exp β : Circle) ∈ T.carrier := by
  refine (h.mem_carrier_iff _ (add_mul_exp_mem_ball hr β)).2 ?_
  rcases hr.1.eq_or_lt with rfl | hr0
  · simpa using h.half_mem_Ioo.1.le
  · rwa [arg_add_mul_exp_sub_div v u hr0 (h.mem_Ioc_of_abs_le hβ)]

/-- The centre of the disc is a point of the table. -/
theorem mem_carrier (h : T.IsVertexNhd v u α ρ) : v ∈ T.carrier := by
  simpa using h.add_mul_exp_mem_carrier (r := 0) (β := 0) ⟨le_rfl, h.pos⟩
    (by simpa using h.half_mem_Ioo.1.le)

/-- The isotropy groups in the disc are contained in that of its centre. -/
theorem isotropy_le (h : T.IsVertexNhd v u α ρ) {x : T.carrier} (hx : (x : ℂ) ∈ ball v ρ) :
    T.mirrorStructure.isotropy x ≤ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩ :=
  T.mirrorStructure.isotropy_le_iff.2 fun t ht =>
    T.mirrorStructure.reflection_mem_isotropy (mem_mirror_mirrorStructure.2
      (h.mem_side_of_mem_side x hx t (mem_mirror_mirrorStructure.1 ht)))

/-- The isotropy group of a point `x` of the disc fixes the vector `x - v`. -/
theorem apply_sub_eq_of_mem_isotropy (h : T.IsVertexNhd v u α ρ) {x : T.carrier}
    (hx : (x : ℂ) ∈ ball v ρ) {k : T.reflectionGroup} (hk : k ∈ T.mirrorStructure.isotropy x) :
    (k : ℂ ≃ₗᵢ[ℝ] ℂ) (x - v) = x - v := by
  let H : Subgroup T.reflectionGroup :=
    { carrier := {k | (k : ℂ ≃ₗᵢ[ℝ] ℂ) (x - v) = x - v}
      one_mem' := rfl
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) =>
        (congrArg (a : ℂ ≃ₗᵢ[ℝ] ℂ) hb).trans ha
      inv_mem' := fun {a} (ha : _ = _) =>
        (a : ℂ ≃ₗᵢ[ℝ] ℂ).symm_apply_eq.2 ha.symm }
  have hle : T.mirrorStructure.isotropy x ≤ H :=
    T.mirrorStructure.isotropy_le_iff.2 fun t ht =>
      have ht := mem_mirror_mirrorStructure.1 ht
      (congrArg (fun f : ℂ ≃ₗᵢ[ℝ] ℂ => f (x - v)) (coe_reflection_mirrorStructure t)).trans
        (sideReflection_sub_eq_self ht (h.mem_side_of_mem_side x hx t ht))
  exact hle hk

/-- The points of the disc inside the open sector lie in one copy of the table only. -/
theorem isotropy_eq_bot (h : T.IsVertexNhd v u α ρ) {x : T.carrier} {r β : ℝ} (hr : r ∈ Ioo 0 ρ)
    (hβ : |β| < α / 2) (hx : (x : ℂ) = v + r * (u * Circle.exp β : Circle)) :
    T.mirrorStructure.isotropy x = ⊥ := by
  refine isotropy_mirrorStructure_eq_bot_of_mem_interior ?_
  have hr' : r ∈ Ico 0 ρ := ⟨hr.1.le, hr.2⟩
  have harg := arg_add_mul_exp_sub_div v u hr.1 (h.mem_Ioc_of_abs_le hβ.le)
  rw [hx, h.mem_interior_iff _ (add_mul_exp_mem_ball hr' β), harg]
  · exact hβ
  · intro hv
    have := norm_add_mul_exp_sub v u hr.1.le β
    rw [hv, sub_self, norm_zero] at this
    exact hr.1.ne this

/-- At the points of the disc on the side of the sector at angle `ε α / 2`, `ε = ±1`, the isotropy
group consists of the identity and the reflection in this side. -/
theorem mem_isotropy_iff (h : T.IsVertexNhd v u α ρ) {x : T.carrier} {r : ℝ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hr : r ∈ Ioo 0 ρ)
    (hx : (x : ℂ) = v + r * (u * Circle.exp (ε * (α / 2)) : Circle)) {k : T.reflectionGroup} :
    k ∈ T.mirrorStructure.isotropy x ↔
      k = 1 ∨ (k : ℂ ≃ₗᵢ[ℝ] ℂ) = conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
  have hr' : r ∈ Ico 0 ρ := ⟨hr.1.le, hr.2⟩
  have hβ : |(ε : ℝ) * (α / 2)| = α / 2 := by
    rcases hε with rfl | rfl <;> simp [h.half_mem_Ioo.1.le]
  have hxb : (x : ℂ) ∈ ball v ρ := hx ▸ add_mul_exp_mem_ball hr' _
  have hxv : (x : ℂ) ≠ v := fun hv => by
    have := norm_add_mul_exp_sub v u hr.1.le (ε * (α / 2))
    rw [← hx, hv, sub_self, norm_zero] at this
    exact hr.1.ne this
  have hf : (x : ℂ) ∈ frontier T.carrier := by
    rw [T.isClosed_carrier.frontier_eq]
    refine ⟨x.property, fun hi => ?_⟩
    rw [h.mem_interior_iff _ hxb hxv, hx,
      arg_add_mul_exp_sub_div v u hr.1 (h.mem_Ioc_of_abs_le hβ.le), hβ] at hi
    exact lt_irrefl _ hi
  obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hf
    fun hv => hxv (h.eq_of_mem_vertexSet _ hxb hv)
  have hxs := T.sideInterior_subset_side s hs
  have hrefl : Billiard.sideReflection s.direction =
      conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
    refine sideReflection_eq_conjReflection hr.1.ne' ?_
    have := sideReflection_sub_eq_self hxs (h.mem_side_of_mem_side _ hxb s hxs)
    rwa [hx, add_sub_cancel_left] at this
  rw [mem_isotropy_mirrorStructure_iff_of_mem_sideInterior hs, ← hrefl,
    ← coe_reflection_mirrorStructure, Subtype.coe_inj]

/-- The reflection in the side of the sector at angle `ε α / 2` lies in the isotropy group of the
vertex. -/
private theorem exists_mem_isotropy_eq_conjReflection (h : T.IsVertexNhd v u α ρ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) : ∃ k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩,
      (k : ℂ ≃ₗᵢ[ℝ] ℂ) = conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
  have hr : ρ / 2 ∈ Ioo 0 ρ := ⟨half_pos h.pos, half_lt_self h.pos⟩
  have hβ : |(ε : ℝ) * (α / 2)| = α / 2 := by
    rcases hε with rfl | rfl <;> simp [h.half_mem_Ioo.1.le]
  have hxT := h.add_mul_exp_mem_carrier ⟨hr.1.le, hr.2⟩ hβ.le
  have hiff {k : T.reflectionGroup} := h.mem_isotropy_iff (x := ⟨_, hxT⟩) hε hr rfl (k := k)
  have hxb := add_mul_exp_mem_ball (v := v) (u := u) (ρ := ρ) ⟨hr.1.le, hr.2⟩ (ε * (α / 2))
  -- The isotropy group of a point of the side is not trivial.
  have hne : T.mirrorStructure.isotropy ⟨_, hxT⟩ ≠ ⊥ := by
    intro hbot
    have hi : v + ((ρ / 2 : ℝ) : ℂ) * (u * Circle.exp (ε * (α / 2)) : Circle) ∈
        interior T.carrier := by
      by_contra hni
      have hf : v + ((ρ / 2 : ℝ) : ℂ) * (u * Circle.exp (ε * (α / 2)) : Circle) ∈
          frontier T.carrier := by
        rw [T.isClosed_carrier.frontier_eq]
        exact ⟨hxT, hni⟩
      rw [T.frontier_eq_iUnion_side, mem_iUnion] at hf
      obtain ⟨s, hs⟩ := hf
      have h₁ : T.mirrorStructure.reflection s = 1 := by
        rw [← Subgroup.mem_bot, ← hbot]
        exact T.mirrorStructure.reflection_mem_isotropy (mem_mirror_mirrorStructure.2 hs)
      have h₂ := coe_reflection_mirrorStructure s
      rw [h₁, Subgroup.coe_one, Billiard.sideReflection_eq_conjReflection_sq,
        ← map_one rotation] at h₂
      exact Complex.rotation_ne_conjReflection _ _ h₂
    have hv : v + ((ρ / 2 : ℝ) : ℂ) * (u * Circle.exp (ε * (α / 2)) : Circle) ≠ v := fun hv => by
      have := norm_add_mul_exp_sub v u hr.1.le (ε * (α / 2))
      rw [hv, sub_self, norm_zero] at this
      exact hr.1.ne this
    rw [h.mem_interior_iff _ hxb hv, arg_add_mul_exp_sub_div v u hr.1
      (h.mem_Ioc_of_abs_le hβ.le), hβ] at hi
    exact lt_irrefl _ hi
  obtain ⟨⟨k, hk⟩, hk1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
  exact ⟨k, h.isotropy_le hxb hk, (hiff.1 hk).resolve_left fun h => hk1 (Subtype.ext h)⟩

/-- The reflection in a side through the vertex is the reflection in one of the sides of the
sector. -/
private theorem exists_sideReflection_eq (h : T.IsVertexNhd v u α ρ) {t : T.Side}
    (ht : v ∈ T.side t) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Billiard.sideReflection t.direction = conjReflection (u ^ 2 * Circle.exp (ε * α)) := by
  -- a point of the side in the disc, other than `v`
  obtain ⟨z, hz, hzb, hzv⟩ : ∃ z ∈ T.side t, z ∈ ball v ρ ∧ z ≠ v := by
    obtain ⟨e, he, hev⟩ : ∃ e ∈ T.side t, e ≠ v := by
      by_cases hs : t.start = v
      · exact ⟨t.finish, t.finish_mem_side, hs ▸ (Side.start_ne_finish T t).symm⟩
      · exact ⟨t.start, t.start_mem_side, hs⟩
    have hT := (tendsto_add_smul_nhdsGT_nhdsNE (R := ℝ) (c := v) (sub_ne_zero.2 hev))
    obtain ⟨a, hab, hav, ha⟩ := ((hT.eventually (nhdsWithin_le_nhds (ball_mem_nhds v h.pos))).and
      ((hT.eventually self_mem_nhdsWithin).and (Ioo_mem_nhdsGT one_pos))).exists
    refine ⟨_, ?_, hab, hav⟩
    rw [side_eq_segment] at ht he ⊢
    exact (convex_segment _ _).add_smul_sub_mem ht he ⟨ha.1.le, ha.2.le⟩
  have hzT := T.side_subset_carrier t hz
  have hzi : z ∉ interior T.carrier := fun hi =>
    Set.disjoint_left.1 disjoint_interior_frontier hi (T.side_subset_frontier t hz)
  have h₁ := (h.mem_carrier_iff z hzb).1 hzT
  rw [h.mem_interior_iff z hzb hzv, not_lt] at hzi
  have habs := le_antisymm h₁ hzi
  obtain ⟨ε, hε, harg⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((z - v) / u).arg = ε * (α / 2) := by
    rcases abs_eq h.half_mem_Ioo.1.le |>.1 habs with h₂ | h₂
    · exact ⟨1, .inl rfl, by rw [h₂, Int.cast_one, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h₂, Int.cast_neg, Int.cast_one, neg_one_mul]⟩
  refine ⟨ε, hε, sideReflection_eq_conjReflection (norm_ne_zero_iff.2 (sub_ne_zero.2 hzv)) ?_⟩
  have h₃ := sideReflection_sub_eq_self hz ht
  have h₄ := eq_add_norm_mul_exp_arg v z u
  rw [harg] at h₄
  rwa [← sub_eq_iff_eq_add'.2 h₄]

/-- **Every wedge isometry lies in the isotropy group of the vertex.** -/
theorem exists_mem_isotropy_eq_wedgeIsometry (h : T.IsVertexNhd v u α ρ) (j : ℤ) :
    ∃ k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩,
      (k : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α j := by
  have step {j : ℤ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
      (hj : ∃ k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩,
        (k : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α j) :
      ∃ k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩,
        (k : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α (j + wedgeSign j * ε) := by
    obtain ⟨k, hk, he⟩ := hj
    obtain ⟨k', hk', he'⟩ := h.exists_mem_isotropy_eq_conjReflection hε
    exact ⟨k * k', mul_mem hk hk', by
      rw [Subgroup.coe_mul, he, he', wedgeIsometry_mul_conjReflection u α hε]⟩
  induction j with
  | zero => exact ⟨1, one_mem _, by rw [wedgeIsometry_zero, Subgroup.coe_one]⟩
  | succ i ih => simpa using step (wedgeSign_eq_or i) ih
  | pred i ih =>
    have := step (ε := -wedgeSign (-i)) (by
      rcases wedgeSign_eq_or (-i) with h | h <;> rw [h] <;> decide) ih
    simpa [mul_neg, ← sub_eq_add_neg] using this

/-- **The isotropy group of a vertex consists of the wedge isometries.** -/
theorem mem_isotropy_iff_exists_wedgeIsometry (h : T.IsVertexNhd v u α ρ)
    {k : T.reflectionGroup} : k ∈ T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩ ↔
      ∃ j : ℤ, (k : ℂ ≃ₗᵢ[ℝ] ℂ) = wedgeIsometry u α j := by
  constructor
  · intro hk
    rw [T.mirrorStructure.isotropy_eq_closure_image (s := {t | v ∈ T.side t})
      fun t => mem_mirror_mirrorStructure] at hk
    induction hk using Subgroup.closure_induction_right with
    | one => exact ⟨0, by rw [wedgeIsometry_zero, Subgroup.coe_one]⟩
    | mul_right k hk y hy ih =>
      obtain ⟨t, ht, rfl⟩ := hy
      obtain ⟨j, hj⟩ := ih
      obtain ⟨ε, hε, he⟩ := h.exists_sideReflection_eq ht
      exact ⟨_, by rw [Subgroup.coe_mul, hj, coe_reflection_mirrorStructure, he,
        wedgeIsometry_mul_conjReflection u α hε]⟩
    | mul_inv_cancel k hk y hy ih =>
      obtain ⟨t, ht, rfl⟩ := hy
      obtain ⟨j, hj⟩ := ih
      obtain ⟨ε, hε, he⟩ := h.exists_sideReflection_eq ht
      exact ⟨_, by rw [Subgroup.coe_mul, hj, Subgroup.coe_inv, coe_reflection_mirrorStructure, he,
        Complex.conjReflection_inv, wedgeIsometry_mul_conjReflection u α hε]⟩
  · rintro ⟨j, hj⟩
    obtain ⟨k', hk', he⟩ := h.exists_mem_isotropy_eq_wedgeIsometry j
    rwa [Subtype.ext (hj.trans he.symm)]

/-- **The isotropy group of a vertex with angle `π m / n`, in lowest terms, has order `2n`**: this
is the number of copies of the table around a point of the surface over the vertex. -/
theorem natCard_isotropy (h : T.IsVertexNhd v u α ρ) {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (hα : α = π * m / n) :
    Nat.card (T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩) = 2 * n := by
  choose f hf hfw using h.exists_mem_isotropy_eq_wedgeIsometry
  have hbij : Function.Bijective fun i : Fin (2 * n) =>
      (⟨f i, hf i⟩ : T.mirrorStructure.isotropy ⟨v, h.mem_carrier⟩) := by
    constructor
    · intro i j hij
      have h₁ : f i = f j := congrArg Subtype.val hij
      have h₂ : (2 * n : ℤ) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) :=
        (wedgeIsometry_eq_iff u hn hmn hα).1 (by rw [← hfw, h₁, hfw])
      have h₃ := Int.eq_zero_of_abs_lt_dvd h₂ (by
        have := i.isLt
        have := j.isLt
        rw [abs_lt]
        lia)
      exact Fin.ext (by exact_mod_cast sub_eq_zero.1 h₃)
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := h.mem_isotropy_iff_exists_wedgeIsometry.1 hk
      have hn' : (0 : ℤ) < 2 * n := by lia
      have h₁ := Int.emod_nonneg j hn'.ne'
      have h₂ := Int.emod_lt_of_pos j hn'
      refine ⟨⟨(j % (2 * n)).toNat, by lia⟩, Subtype.ext (Subtype.ext ?_)⟩
      refine (hfw _).trans (Eq.trans ?_ hj.symm)
      rw [wedgeIsometry_eq_iff u hn hmn hα, Int.toNat_of_nonneg h₁]
      exact ⟨-(j / (2 * n)), by have := Int.emod_add_mul_ediv j (2 * n); linear_combination this⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

end IsVertexNhd

end TauCeti.PolygonalTable
