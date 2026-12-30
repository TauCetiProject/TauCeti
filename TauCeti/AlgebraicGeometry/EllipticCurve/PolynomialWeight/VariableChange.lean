/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.PolynomialWeight.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Changes of variables of bounded weight and the short form over `ℙ¹`

A Weierstrass equation over `R[t]` of weight at most `d` (`WeierstrassCurve.HasWeightAtMost`)
is Weierstrass data on `ℙ¹` with fundamental line bundle `𝒪(d)`, read in the affine chart. An
isomorphism of such data is an automorphism of `𝒪(d)`, that is a constant unit `u ∈ Rˣ`,
together with translation parameters `r`, `s`, `t` that are sections of `𝒪(2d)`, `𝒪(d)` and
`𝒪(3d)`: polynomials of degree at most `2d`, `d` and `3d`. This file calls such a change of
variables over `R[t]` one of *weight at most `d`*
(`WeierstrassCurve.VariableChange.HasWeightAtMost`) and proves:

* changes of variables of weight at most `d` contain the identity and are closed under
  composition and inversion (`WeierstrassCurve.VariableChange.HasWeightAtMost.mul`,
  `WeierstrassCurve.VariableChange.HasWeightAtMost.inv`), and they preserve the weight bound of
  a Weierstrass equation (`WeierstrassCurve.HasWeightAtMost.smul`);
* they are compatible with the gluing of the two charts of `ℙ¹`: reflecting `r`, `s`, `t` at
  their weights gives a change of variables of weight at most `d` on the chart at infinity,
  carrying the chart at infinity of `W` to that of the transformed equation
  (`WeierstrassCurve.HasWeightAtMost.reflect_smul`). So a change of variables of weight at most
  `d` is an isomorphism of Weierstrass data on `ℙ¹`, not only of the equations over the affine
  chart;
* conversely, over a domain, in every characteristic, every change of variables over `R[t]`
  between two Weierstrass equations of weight at most `d` has weight at most `d`
  (`WeierstrassCurve.VariableChange.HasWeightAtMost.of_smul`);
* **the short form**: when `2` and `3` are invertible in `R`, every Weierstrass equation of weight
  at most `d` is carried by a change of variables of weight at most `d` with `u = 1` to one with
  `a₁ = a₂ = a₃ = 0`, that is `y² = x³ + Ax + B` with `deg A ≤ 4d` and `deg B ≤ 6d`
  (`WeierstrassCurve.HasWeightAtMost.exists_variableChange_isShortNF`). Since `u = 1`, the
  invariants `c₄` and `c₆` are unchanged, so `c₄ = -48A` and `c₆ = -864B` by Mathlib's
  `WeierstrassCurve.c₄_of_isShortNF` and `WeierstrassCurve.c₆_of_isShortNF`, and
  `Δ = -16(4A³ + 27B²)` by `WeierstrassCurve.Δ_of_isShortNF`;
* **uniqueness of the short form**: over a domain in which `2` and `3` are nonzero, a change of
  variables over `R[t]` between two short forms is the scaling by a constant unit `u ∈ Rˣ`
  (`WeierstrassCurve.VariableChange.exists_eq_mk_map_C_of_isShortNF`), so `(A, B)` is
  determined up to `(A, B) ↦ (u⁻⁴A, u⁻⁶B)`.

## Main declarations

* `WeierstrassCurve.VariableChange.HasWeightAtMost V d`: the change of variables `V` over `R[t]`
  has constant `u` and `deg r ≤ 2d`, `deg s ≤ d`, `deg t ≤ 3d`.
* `WeierstrassCurve.HasWeightAtMost.smul`: such a change of variables preserves the weight bound.
* `WeierstrassCurve.VariableChange.reflect V d`: the change of variables on the chart at
  infinity.
* `WeierstrassCurve.VariableChange.HasWeightAtMost.reflect_mul`,
  `WeierstrassCurve.VariableChange.HasWeightAtMost.reflect_inv`: passing to the chart at infinity
  respects composition and inversion.
* `WeierstrassCurve.VariableChange.HasWeightAtMost.map_toLaurent_reflect`: the chart at infinity
  of a change of variables, read in the Laurent polynomials `R[T, T⁻¹]`.
* `WeierstrassCurve.HasWeightAtMost.reflect_smul`: the change of variables commutes with passing
  to the chart at infinity.
* `WeierstrassCurve.VariableChange.HasWeightAtMost.of_smul`: over a domain, a change of variables
  between equations of weight at most `d` has weight at most `d`.
* `WeierstrassCurve.HasWeightAtMost.exists_variableChange_isShortNF`: reduction to short form.
* `WeierstrassCurve.VariableChange.exists_eq_mk_map_C_of_isShortNF`: uniqueness of the short
  form up to a constant scaling.

## References

* R. Miranda, *The Basic Theory of Elliptic Surfaces*, ETS Editrice, Pisa, 1989, Lecture II.
* F. Cossec, I. Dolgachev and C. Liedtke, *Enriques Surfaces I*, §4.4, (4.4.8).
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

namespace VariableChange

/-! ### Changes of variables of bounded weight -/

/-- A change of variables `(x, y) ↦ (u²x + r, u³y + u²sx + t)` over `R[t]` has *weight at most
`d`* when `u` is a constant unit and `deg r ≤ 2d`, `deg s ≤ d`, `deg t ≤ 3d`. These are the
isomorphisms of Weierstrass data on `ℙ¹` with fundamental line bundle `𝒪(d)`, in the affine chart:
`u` is an automorphism of `𝒪(d)` and `r`, `s`, `t` are sections of `𝒪(2d)`, `𝒪(d)`, `𝒪(3d)`. -/
structure HasWeightAtMost (V : VariableChange R[X]) (d : ℕ) : Prop where
  /-- The unit `u` is a constant: the image of a unit of `R`. -/
  u_mem_range : V.u ∈ (Units.map (Polynomial.C : R →+* R[X]).toMonoidHom).range
  /-- The parameter `r` has degree at most `2d`. -/
  natDegree_r_le : V.r.natDegree ≤ 2 * d
  /-- The parameter `s` has degree at most `d`. -/
  natDegree_s_le : V.s.natDegree ≤ d
  /-- The parameter `t` has degree at most `3d`. -/
  natDegree_t_le : V.t.natDegree ≤ 3 * d

/-- The weight bound is the conjunction of the constancy of `u` and the three degree bounds on
`r`, `s` and `t`. -/
theorem hasWeightAtMost_iff {V : VariableChange R[X]} {d : ℕ} :
    V.HasWeightAtMost d ↔ V.u ∈ (Units.map (Polynomial.C : R →+* R[X]).toMonoidHom).range ∧
      V.r.natDegree ≤ 2 * d ∧ V.s.natDegree ≤ d ∧ V.t.natDegree ≤ 3 * d :=
  ⟨fun ⟨hu, hr, hs, ht⟩ ↦ ⟨hu, hr, hs, ht⟩, fun ⟨hu, hr, hs, ht⟩ ↦ ⟨hu, hr, hs, ht⟩⟩

/-- The identity change of variables has weight at most `d`. -/
@[simp]
theorem hasWeightAtMost_one {d : ℕ} : (1 : VariableChange R[X]).HasWeightAtMost d :=
  ⟨one_mem _, by simp [one_def], by simp [one_def], by simp [one_def]⟩

namespace HasWeightAtMost

variable {V V' : VariableChange R[X]} {d : ℕ}

/-- The unit `u` of a change of variables of bounded weight is a constant polynomial. -/
theorem exists_coe_u_eq_C (hV : V.HasWeightAtMost d) : ∃ a : Rˣ, (V.u : R[X]) = C (a : R) := by
  obtain ⟨a, ha⟩ := hV.u_mem_range
  exact ⟨a, by simp [← ha]⟩

/-- The inverse `u⁻¹` of a change of variables of bounded weight is a constant polynomial. -/
theorem exists_coe_u_inv_eq_C (hV : V.HasWeightAtMost d) :
    ∃ a : Rˣ, ((V.u⁻¹ : R[X]ˣ) : R[X]) = C (a : R) := by
  obtain ⟨a, ha⟩ := inv_mem hV.u_mem_range
  exact ⟨a, by simp [← ha]⟩

/-- A weight bound may be relaxed. -/
theorem mono (hV : V.HasWeightAtMost d) {e : ℕ} (hde : d ≤ e) : V.HasWeightAtMost e :=
  ⟨hV.u_mem_range, hV.natDegree_r_le.trans (by omega), hV.natDegree_s_le.trans hde,
    hV.natDegree_t_le.trans (by omega)⟩


/-- The composite of two changes of variables of weight at most `d` has weight at most `d`. -/
theorem mul (hV : V.HasWeightAtMost d) (hV' : V'.HasWeightAtMost d) :
    (V * V').HasWeightAtMost d := by
  obtain ⟨a, ha⟩ := hV'.exists_coe_u_eq_C
  have := hV.natDegree_r_le; have := hV.natDegree_s_le; have := hV.natDegree_t_le
  have := hV'.natDegree_r_le; have := hV'.natDegree_s_le; have := hV'.natDegree_t_le
  refine ⟨mul_mem hV.u_mem_range hV'.u_mem_range, ?_, ?_, ?_⟩ <;>
    · simp only [mul_def, ha]
      compute_degree
      omega

/-- The inverse of a change of variables of weight at most `d` has weight at most `d`. -/
theorem inv (hV : V.HasWeightAtMost d) : V⁻¹.HasWeightAtMost d := by
  obtain ⟨a, ha⟩ := hV.exists_coe_u_inv_eq_C
  have := hV.natDegree_r_le; have := hV.natDegree_s_le; have := hV.natDegree_t_le
  refine ⟨inv_mem hV.u_mem_range, ?_, ?_, ?_⟩ <;>
    · simp only [inv_def, ha]
      compute_degree
      omega

end HasWeightAtMost

/-! ### The chart at infinity -/

/-- The change of variables `V` over `R[t]`, viewed as an isomorphism of Weierstrass data of
weight `d` on `ℙ¹`, read in the chart with coordinate `s = 1/t`: the parameters `r`, `s`, `t` are
replaced by their reflections at the bounds `2d`, `d`, `3d`, and the constant unit `u` is
kept. -/
noncomputable def reflect (V : VariableChange R[X]) (d : ℕ) : VariableChange R[X] where
  u := V.u
  r := V.r.reflect (2 * d)
  s := V.s.reflect d
  t := V.t.reflect (3 * d)

section Reflect

variable (V : VariableChange R[X]) (d : ℕ)

/-- On the chart at infinity the unit `u` is unchanged. -/
@[simp]
theorem reflect_u : (V.reflect d).u = V.u := (rfl)

/-- On the chart at infinity, `r` is reflected at the bound `2d`. -/
@[simp]
theorem reflect_r : (V.reflect d).r = V.r.reflect (2 * d) := (rfl)

/-- On the chart at infinity, `s` is reflected at the bound `d`. -/
@[simp]
theorem reflect_s : (V.reflect d).s = V.s.reflect d := (rfl)

/-- On the chart at infinity, `t` is reflected at the bound `3d`. -/
@[simp]
theorem reflect_t : (V.reflect d).t = V.t.reflect (3 * d) := (rfl)

/-- Passing to the chart at infinity twice gives back the original change of variables. -/
@[simp]
theorem reflect_reflect : (V.reflect d).reflect d = V := by
  ext <;> simp

/-- The chart at infinity of the identity change of variables is the identity. -/
@[simp]
theorem reflect_one : (1 : VariableChange R[X]).reflect d = 1 := by
  ext <;> simp [one_def]

end Reflect

/-- The chart at infinity of a change of variables of weight at most `d` has weight at most
`d`. -/
theorem HasWeightAtMost.reflect {V : VariableChange R[X]} {d : ℕ} (hV : V.HasWeightAtMost d) :
    (V.reflect d).HasWeightAtMost d where
  u_mem_range := hV.u_mem_range
  natDegree_r_le := natDegree_reflect_le.trans (max_le le_rfl hV.natDegree_r_le)
  natDegree_s_le := natDegree_reflect_le.trans (max_le le_rfl hV.natDegree_s_le)
  natDegree_t_le := natDegree_reflect_le.trans (max_le le_rfl hV.natDegree_t_le)

/-- A change of variables has weight at most `d` exactly when its chart at infinity does. -/
@[simp]
theorem hasWeightAtMost_reflect_iff {V : VariableChange R[X]} {d : ℕ} :
    (V.reflect d).HasWeightAtMost d ↔ V.HasWeightAtMost d :=
  ⟨fun h ↦ V.reflect_reflect d ▸ h.reflect, HasWeightAtMost.reflect⟩

/-- Passing to the chart at infinity respects composition of changes of variables of weight at
most `d`. -/
theorem HasWeightAtMost.reflect_mul {V V' : VariableChange R[X]} {d : ℕ}
    (hV : V.HasWeightAtMost d) (hV' : V'.HasWeightAtMost d) :
    (V * V').reflect d = V.reflect d * V'.reflect d := by
  obtain ⟨a, ha⟩ := hV'.exists_coe_u_eq_C
  have hrs : (V.r * V'.s).reflect (3 * d) = V.r.reflect (2 * d) * V'.s.reflect d := by
    rw [show 3 * d = 2 * d + d by omega,
      Polynomial.reflect_mul _ _ hV.natDegree_r_le hV'.natDegree_s_le]
  ext <;> simp only [mul_def, reflect_u, reflect_r, reflect_s, reflect_t, ha, ← C_pow,
    reflect_add, mul_comm _ (C _), reflect_C_mul, hrs]

/-- Passing to the chart at infinity respects inversion of a change of variables of weight at
most `d`. -/
theorem HasWeightAtMost.reflect_inv {V : VariableChange R[X]} {d : ℕ}
    (hV : V.HasWeightAtMost d) : V⁻¹.reflect d = (V.reflect d)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← hV.inv.reflect_mul hV, inv_mul_cancel, reflect_one]

open LaurentPolynomial in
/-- The gluing of the two charts: in the Laurent polynomials `R[T, T⁻¹]`, the chart at infinity
of a change of variables of weight at most `d` is obtained from the affine chart by the
substitution `T ↦ T⁻¹` conjugated by the change of variables `U` with `u = T^(-d)` and the
translation parameters `r`, `s`, `t` all zero, the one that carries the affine chart of a
Weierstrass equation to its chart at infinity
(`WeierstrassCurve.HasWeightAtMost.map_toLaurent_reflect`). -/
theorem HasWeightAtMost.map_toLaurent_reflect {V : VariableChange R[X]} {d : ℕ}
    (hV : V.HasWeightAtMost d) :
    (V.reflect d).map toLaurent =
      (⟨unitOfInvertible (T (-d)), 0, 0, 0⟩ : VariableChange R[T;T⁻¹]) *
        (V.map toLaurent).map (invert (R := R) : R[T;T⁻¹] →+* R[T;T⁻¹]) *
        (⟨unitOfInvertible (T (-d)), 0, 0, 0⟩ : VariableChange R[T;T⁻¹])⁻¹ := by
  obtain ⟨a, ha⟩ := hV.exists_coe_u_eq_C
  rw [eq_mul_inv_iff_mul_eq]
  refine VariableChange.ext (Units.ext ?_) ?_ ?_ ?_
  · simp [mul_def, map, ha]
  · simp [mul_def, map, toLaurent_reflect hV.natDegree_r_le, ha, T_pow]
  · simp [mul_def, map, toLaurent_reflect hV.natDegree_s_le, ha, T_pow]
  · simp [mul_def, map, toLaurent_reflect hV.natDegree_t_le, ha, T_pow]

end VariableChange

/-! ### Action on Weierstrass equations of bounded weight -/

namespace HasWeightAtMost

variable {W : WeierstrassCurve R[X]} {V : VariableChange R[X]} {d : ℕ}

/-- A change of variables of weight at most `d` carries a Weierstrass equation of weight at most
`d` to one of weight at most `d`. -/
theorem smul (hW : W.HasWeightAtMost d) (hV : V.HasWeightAtMost d) :
    (V • W).HasWeightAtMost d := by
  obtain ⟨a, ha⟩ := hV.exists_coe_u_inv_eq_C
  have := hV.natDegree_r_le; have := hV.natDegree_s_le; have := hV.natDegree_t_le
  have := hW.natDegree_a₁_le; have := hW.natDegree_a₂_le; have := hW.natDegree_a₃_le
  have := hW.natDegree_a₄_le; have := hW.natDegree_a₆_le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
        variableChange_a₆, ha]
      compute_degree
      omega

open LaurentPolynomial in
/-- **Compatibility with the gluing of the charts.** A change of variables of weight at most `d`
commutes with passing to the chart at infinity: the chart at infinity of `V • W` is the chart at
infinity of `V` applied to the chart at infinity of `W`. -/
theorem reflect_smul (hW : W.HasWeightAtMost d) (hV : V.HasWeightAtMost d) :
    (V • W).reflect d = V.reflect d • W.reflect d := by
  refine map_injective (f := toLaurent) toLaurent_injective ?_
  beta_reduce
  rw [(hW.smul hV).map_toLaurent_reflect, ← map_variableChange, ← map_variableChange,
    ← map_variableChange, hW.map_toLaurent_reflect, ← mul_smul, ← mul_smul,
    hV.map_toLaurent_reflect, inv_mul_cancel_right]

end HasWeightAtMost

/-! ### Isomorphisms over a domain have bounded weight -/

/-- The dominant term argument: over a domain, if `c pⁿ = q` with `c ≠ 0` and `n ≠ 0`, and `q`
has degree less than `n · deg p` as soon as `deg p > k`, then `deg p ≤ k`. -/
private lemma natDegree_le_of_C_mul_pow_eq [IsDomain R] {c : R} (hc : c ≠ 0) {p q : R[X]}
    {n k : ℕ} (hn : n ≠ 0) (h : C c * p ^ n = q)
    (hq : k < p.natDegree → q.natDegree ≤ n * p.natDegree - 1) : p.natDegree ≤ k := by
  by_contra! hk
  have := hq hk
  rw [← h, natDegree_C_mul hc, natDegree_pow] at this
  have : 0 < n * p.natDegree := Nat.mul_pos (Nat.pos_of_ne_zero hn) (by omega)
  omega

/-- **A change of variables between Weierstrass equations of bounded weight has bounded weight.**
Over a domain `R`, if `W` and `V • W` both have weight at most `d`, then so does the change of
variables `V` over `R[t]`. So, in every characteristic, the isomorphisms over the affine chart
between two Weierstrass data of weight `d` on `ℙ¹` are isomorphisms of the data: they extend over
the point at infinity (`WeierstrassCurve.HasWeightAtMost.reflect_smul`). -/
theorem VariableChange.HasWeightAtMost.of_smul [IsDomain R] {W : WeierstrassCurve R[X]}
    {V : VariableChange R[X]} {d : ℕ} (hW : W.HasWeightAtMost d)
    (hVW : (V • W).HasWeightAtMost d) : V.HasWeightAtMost d := by
  -- The unit `u` is constant because `R` is a domain. The parameter `r` is a root of
  -- `4r³ + b₂r² + 2b₄r + b₆ - u⁶b₆'` and of `3r⁴ + b₂r³ + 3b₄r² + 3b₆r + b₈ - u⁸b₈'`, and one
  -- of `4` and `3` is nonzero in `R`; then `s` and `t` are roots of monic quadratics.
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.1 V.u.isUnit
  have : (V.u : R[X]).natDegree = 0 := natDegree_coe_units _
  have hu : (V.u : R[X]) * ↑V.u⁻¹ = 1 := V.u.mul_inv
  have := hW.natDegree_a₁_le; have := hW.natDegree_a₂_le; have := hW.natDegree_a₃_le
  have := hW.natDegree_a₄_le; have := hW.natDegree_a₆_le
  have := hW.natDegree_b₂_le; have := hW.natDegree_b₄_le; have := hW.natDegree_b₆_le
  have := hW.natDegree_b₈_le; have := hVW.natDegree_a₂_le; have := hVW.natDegree_a₆_le
  have := hVW.natDegree_b₆_le; have := hVW.natDegree_b₈_le
  -- The parameter `r`, through `b₆` when `4 ≠ 0` and through `b₈` when `3 ≠ 0`.
  have hr : V.r.natDegree ≤ 2 * d := by
    by_cases h4 : (4 : R) = 0
    · have h3 : (3 : R) ≠ 0 := fun h3 ↦ one_ne_zero (α := R) (by linear_combination h4 - h3)
      refine natDegree_le_of_C_mul_pow_eq h3 four_ne_zero
        (q := (V.u : R[X]) ^ 8 * (V • W).b₈ - W.b₈ - 3 * V.r * W.b₆ - 3 * V.r ^ 2 * W.b₄ -
          V.r ^ 3 * W.b₂) ?_ fun hm ↦ ?_
      · rw [map_ofNat, variableChange_b₈]
        linear_combination (-(W.b₈ + 3 * V.r * W.b₆ + 3 * V.r ^ 2 * W.b₄ + V.r ^ 3 * W.b₂ +
          3 * V.r ^ 4)) * pow_mul_pow_eq_one 8 hu
      · compute_degree
        omega
    · refine natDegree_le_of_C_mul_pow_eq h4 three_ne_zero
        (q := (V.u : R[X]) ^ 6 * (V • W).b₆ - W.b₆ - 2 * V.r * W.b₄ - V.r ^ 2 * W.b₂) ?_
        fun hm ↦ ?_
      · rw [map_ofNat, variableChange_b₆]
        linear_combination (-(W.b₆ + 2 * V.r * W.b₄ + V.r ^ 2 * W.b₂ + 4 * V.r ^ 3)) *
          pow_mul_pow_eq_one 6 hu
      · compute_degree
        omega
  -- The parameter `s`, a root of `s² + a₁s - (a₂ + 3r - u²a₂')`.
  have hs : V.s.natDegree ≤ d := by
    refine natDegree_le_of_C_mul_pow_eq one_ne_zero two_ne_zero
      (q := W.a₂ - V.s * W.a₁ + 3 * V.r - (V.u : R[X]) ^ 2 * (V • W).a₂) ?_ fun hm ↦ ?_
    · rw [C_1, one_mul, variableChange_a₂]
      linear_combination (W.a₂ - V.s * W.a₁ + 3 * V.r - V.s ^ 2) * pow_mul_pow_eq_one 2 hu
    · compute_degree
      omega
  -- The parameter `t`, a root of `t² + (a₃ + ra₁)t - (a₆ + ra₄ + r²a₂ + r³ - u⁶a₆')`.
  have ht : V.t.natDegree ≤ 3 * d := by
    refine natDegree_le_of_C_mul_pow_eq one_ne_zero two_ne_zero
      (q := W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - V.t * W.a₃ - V.r * V.t * W.a₁ -
        (V.u : R[X]) ^ 6 * (V • W).a₆) ?_ fun hm ↦ ?_
    · rw [C_1, one_mul, variableChange_a₆]
      linear_combination (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - V.t * W.a₃ - V.t ^ 2 -
        V.r * V.t * W.a₁) * pow_mul_pow_eq_one 6 hu
    · compute_degree
      omega
  exact ⟨⟨ha.unit, Units.ext (by simp [hau])⟩, hr, hs, ht⟩

/-! ### The short form -/

namespace HasWeightAtMost

variable {W : WeierstrassCurve R[X]} {d : ℕ}

/-- **The short form of Weierstrass data on `ℙ¹`.** When `2` and `3` are invertible in `R`, a
Weierstrass equation over `R[t]` of weight at most `d` is carried by a change of variables of
weight at most `d` with `u = 1` to one in short normal form `y² = x³ + Ax + B`; the result has
weight at most `d` (`WeierstrassCurve.HasWeightAtMost.smul`), so `deg A ≤ 4d` and `deg B ≤ 6d`. -/
theorem exists_variableChange_isShortNF [Invertible (2 : R)] [Invertible (3 : R)]
    (hW : W.HasWeightAtMost d) :
    ∃ V : VariableChange R[X], V.HasWeightAtMost d ∧ V.u = 1 ∧ (V • W).IsShortNF := by
  -- The change of variables is Mathlib's `WeierstrassCurve.toShortNF`.
  -- The inverses of `2` and `3` in `R[t]` are the constants `⅟2` and `⅟3`.
  have e2 : (2 : R[X]) * C ⅟2 = 1 := by rw [← map_ofNat C 2, ← C_mul, mul_invOf_self, C_1]
  have e3 : (3 : R[X]) * C ⅟3 = 1 := by rw [← map_ofNat C 3, ← C_mul, mul_invOf_self, C_1]
  let : Invertible (2 : R[X]) := invertibleOfRightInverse _ _ e2
  let : Invertible (3 : R[X]) := invertibleOfRightInverse _ _ e3
  have h₁ : W.toCharNeTwoNF.HasWeightAtMost d := by
    have := hW.natDegree_a₁_le; have := hW.natDegree_a₃_le
    refine ⟨one_mem _, by simp [toCharNeTwoNF], ?_, ?_⟩ <;>
      · simp only [toCharNeTwoNF, invOf_eq_right_inv e2]
        compute_degree
        omega
  have h₂ : (⟨1, ⅟3 * -(W.toCharNeTwoNF • W).a₂, 0, 0⟩ : VariableChange R[X]).HasWeightAtMost
      d := by
    refine ⟨one_mem _, ?_, by simp, by simp⟩
    rw [invOf_eq_right_inv e3]
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_neg _).trans_le (hW.smul h₁).natDegree_a₂_le)
  exact ⟨W.toShortNF, h₂.mul h₁, by simp [toShortNF, VariableChange.mul_def, toCharNeTwoNF],
    inferInstance⟩

end HasWeightAtMost

/-- **Uniqueness of the short form.** Over a domain `R` in which `2` and `3` are nonzero, a change
of variables over `R[t]` between two Weierstrass equations in short normal form is the scaling
`(x, y) ↦ (u²x, u³y)` by a constant unit `u ∈ Rˣ`; it acts on `(a₄, a₆)` by `(u⁻⁴a₄, u⁻⁶a₆)`
(`WeierstrassCurve.variableChange_a₄_of_isShortNF` and
`WeierstrassCurve.variableChange_a₆_of_isShortNF`). -/
theorem VariableChange.exists_eq_mk_map_C_of_isShortNF [IsDomain R] (h2 : (2 : R) ≠ 0)
    (h3 : (3 : R) ≠ 0) (W : WeierstrassCurve R[X]) [W.IsShortNF] (V : VariableChange R[X])
    [(V • W).IsShortNF] :
    ∃ a : Rˣ, V = ⟨Units.map (Polynomial.C : R →+* R[X]).toMonoidHom a, 0, 0, 0⟩ := by
  have h2' : IsRegular (2 : R[X]) :=
    IsRegular.of_ne_zero (by rw [← map_ofNat C 2]; exact C_ne_zero.2 h2)
  have h3' : IsRegular (3 : R[X]) :=
    IsRegular.of_ne_zero (by rw [← map_ofNat C 3]; exact C_ne_zero.2 h3)
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.1 V.u.isUnit
  refine ⟨ha.unit, ?_⟩
  rw [V.eq_mk_u_of_isShortNF W h2' h3']
  congr 1
  ext
  simp [hau]

end WeierstrassCurve
