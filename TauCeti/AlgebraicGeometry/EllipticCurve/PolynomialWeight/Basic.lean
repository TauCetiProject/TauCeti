/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.FieldTheory.RatFunc.Degree
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Weierstrass equations over a polynomial ring with bounded weights

Let `R` be a commutative ring. A Weierstrass equation
`y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` over `R[t]` has *weight at most `d`* when
`deg aᵢ ≤ i·d` for `i = 1, 2, 3, 4, 6` (`WeierstrassCurve.HasWeightAtMost`). These are the
Weierstrass data on `ℙ¹` with line bundle `𝒪(d)`, read in the affine chart with coordinate `t`:
the coefficient `aᵢ` is a section of `𝒪(i·d)`. When `Δ ≠ 0` (and the data are minimal) they are
the Weierstrass data of an elliptic surface over `ℙ¹` with fundamental line bundle `𝒪(d)`. In the
chart with coordinate `s = 1/t` the same data are the coefficients `aᵢ'(s) = s^(i·d) aᵢ(1/s)`, the
reflections of the `aᵢ` at the bounds `i·d` (`WeierstrassCurve.reflect`).

The derived quantities have the weights of their names: `deg b₂ ≤ 2d`, `deg b₄ ≤ 4d`,
`deg b₆ ≤ 6d`, `deg b₈ ≤ 8d`, `deg c₄ ≤ 4d`, `deg c₆ ≤ 6d` and `deg Δ ≤ 12d`. On the second chart
they are again the reflections at these bounds: `Δ'(s) = s^(12d) Δ(1/s)`
(`WeierstrassCurve.HasWeightAtMost.reflect_Δ`), and likewise for `b₂, …, c₆`. The proof embeds
`R[t]` in the Laurent polynomials `R[t, t⁻¹]`, where the passage to the second chart is the
substitution `t ↦ t⁻¹` followed by the change of variables of Weierstrass equations with
`u = t^(-d)` and the translation parameters `r`, `s`, `t` of `VariableChange` all zero, under
which a quantity of weight `i` is multiplied by `u⁻ⁱ = t^(i·d)`.

Over a field `K`, the functional `j`-invariant `c₄³ / Δ ∈ K(t)` therefore has map degree at most
`12d` (`WeierstrassCurve.HasWeightAtMost.mapDegree_c₄_pow_div_Δ_le`), whether or not `Δ`
vanishes, and so does the `j`-invariant of the generic fibre when it is an elliptic curve over
`K(t)` (`WeierstrassCurve.HasWeightAtMost.mapDegree_j_le`).

## Main declarations

* `WeierstrassCurve.HasWeightAtMost W d`: the Weierstrass equation `W` over `R[t]` has
  `deg aᵢ ≤ i·d`.
* `WeierstrassCurve.HasWeightAtMost.natDegree_Δ_le`: `deg Δ ≤ 12d`, together with the bounds
  for `b₂, b₄, b₆, b₈, c₄, c₆`.
* `WeierstrassCurve.reflect W d`: the Weierstrass equation in the chart at infinity.
* `WeierstrassCurve.reflect_reflect`, `WeierstrassCurve.hasWeightAtMost_reflect_iff`: passing to
  the chart at infinity is an involution preserving the weight bound.
* `WeierstrassCurve.HasWeightAtMost.map_toLaurent_reflect`: over `R[t, t⁻¹]` the two charts are
  glued by `t ↦ t⁻¹` and the change of variables with `u = t^(-d)`.
* `WeierstrassCurve.HasWeightAtMost.reflect_Δ`: the discriminant on the chart at infinity is the
  reflection of the discriminant at weight `12d`.
* `WeierstrassCurve.HasWeightAtMost.coeff_zero_reflect_Δ`: the value of the discriminant at `s = 0`
  on the chart at infinity is the coefficient of `t^(12d)` of `Δ`, and likewise for `c₄`.
* `WeierstrassCurve.j_baseChange_ratFunc`: the `j`-invariant over `K(t)` is `c₄³ / Δ`.
* `WeierstrassCurve.HasWeightAtMost.mapDegree_j_le`: the functional `j`-invariant has map degree
  at most `12d`.

## References

* R. Miranda, *The Basic Theory of Elliptic Surfaces*, ETS Editrice, Pisa, 1989, Lectures II
  and IV.
* F. Cossec, I. Dolgachev and C. Liedtke, *Enriques Surfaces I*, §4.4.
-/

public section

open Polynomial LaurentPolynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

/-! ### Weierstrass equations of bounded weight -/

/-- A Weierstrass equation over `R[t]` has *weight at most `d`* when its coefficient `aᵢ` has
degree at most `i·d`, for `i = 1, 2, 3, 4, 6`. These are the Weierstrass data with fundamental
line bundle `𝒪(d)` on `ℙ¹`, in the affine chart with coordinate `t`. -/
structure HasWeightAtMost (W : WeierstrassCurve R[X]) (d : ℕ) : Prop where
  /-- The coefficient `a₁` has degree at most `d`. -/
  natDegree_a₁_le : W.a₁.natDegree ≤ d
  /-- The coefficient `a₂` has degree at most `2d`. -/
  natDegree_a₂_le : W.a₂.natDegree ≤ 2 * d
  /-- The coefficient `a₃` has degree at most `3d`. -/
  natDegree_a₃_le : W.a₃.natDegree ≤ 3 * d
  /-- The coefficient `a₄` has degree at most `4d`. -/
  natDegree_a₄_le : W.a₄.natDegree ≤ 4 * d
  /-- The coefficient `a₆` has degree at most `6d`. -/
  natDegree_a₆_le : W.a₆.natDegree ≤ 6 * d

/-- The weight bound is the conjunction of the five degree bounds on the coefficients. -/
theorem hasWeightAtMost_iff {W : WeierstrassCurve R[X]} {d : ℕ} :
    W.HasWeightAtMost d ↔ W.a₁.natDegree ≤ d ∧ W.a₂.natDegree ≤ 2 * d ∧
      W.a₃.natDegree ≤ 3 * d ∧ W.a₄.natDegree ≤ 4 * d ∧ W.a₆.natDegree ≤ 6 * d :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₆⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₆⟩⟩

namespace HasWeightAtMost

variable {W : WeierstrassCurve R[X]} {d : ℕ}

/-- A weight bound may be relaxed. -/
theorem mono (hW : W.HasWeightAtMost d) {e : ℕ} (hde : d ≤ e) : W.HasWeightAtMost e :=
  ⟨hW.natDegree_a₁_le.trans hde, hW.natDegree_a₂_le.trans (by omega),
    hW.natDegree_a₃_le.trans (by omega), hW.natDegree_a₄_le.trans (by omega),
    hW.natDegree_a₆_le.trans (by omega)⟩

/-- The quantity `b₂` has degree at most `2d`. -/
theorem natDegree_b₂_le (hW : W.HasWeightAtMost d) : W.b₂.natDegree ≤ 2 * d := by
  have := hW.natDegree_a₁_le; have := hW.natDegree_a₂_le
  rw [b₂]
  compute_degree
  simp only [max_le_iff]
  omega

/-- The quantity `b₄` has degree at most `4d`. -/
theorem natDegree_b₄_le (hW : W.HasWeightAtMost d) : W.b₄.natDegree ≤ 4 * d := by
  have := hW.natDegree_a₁_le; have := hW.natDegree_a₃_le; have := hW.natDegree_a₄_le
  rw [b₄]
  compute_degree
  simp only [max_le_iff]
  omega

/-- The quantity `b₆` has degree at most `6d`. -/
theorem natDegree_b₆_le (hW : W.HasWeightAtMost d) : W.b₆.natDegree ≤ 6 * d := by
  have := hW.natDegree_a₃_le; have := hW.natDegree_a₆_le
  rw [b₆]
  compute_degree
  simp only [max_le_iff]
  omega

/-- The quantity `b₈` has degree at most `8d`. -/
theorem natDegree_b₈_le (hW : W.HasWeightAtMost d) : W.b₈.natDegree ≤ 8 * d := by
  have := hW.natDegree_a₁_le; have := hW.natDegree_a₂_le; have := hW.natDegree_a₃_le
  have := hW.natDegree_a₄_le; have := hW.natDegree_a₆_le
  rw [b₈]
  compute_degree
  simp only [max_le_iff]
  omega

/-- The quantity `c₄` has degree at most `4d`. -/
theorem natDegree_c₄_le (hW : W.HasWeightAtMost d) : W.c₄.natDegree ≤ 4 * d := by
  have := hW.natDegree_b₂_le; have := hW.natDegree_b₄_le
  rw [c₄]
  compute_degree
  simp only [max_le_iff]
  omega

/-- The quantity `c₆` has degree at most `6d`. -/
theorem natDegree_c₆_le (hW : W.HasWeightAtMost d) : W.c₆.natDegree ≤ 6 * d := by
  have := hW.natDegree_b₂_le; have := hW.natDegree_b₄_le; have := hW.natDegree_b₆_le
  rw [c₆]
  compute_degree
  simp only [max_le_iff]
  omega

/-- The discriminant of a Weierstrass equation of weight at most `d` over `R[t]` has degree at
most `12d`: it is a section of `𝒪(12d)` on `ℙ¹`. -/
theorem natDegree_Δ_le (hW : W.HasWeightAtMost d) : W.Δ.natDegree ≤ 12 * d := by
  have := hW.natDegree_b₂_le; have := hW.natDegree_b₄_le; have := hW.natDegree_b₆_le
  have := hW.natDegree_b₈_le
  rw [Δ]
  compute_degree
  simp only [max_le_iff]
  omega

end HasWeightAtMost

/-! ### The chart at infinity -/

/-- The Weierstrass equation `W` over `R[t]`, viewed as Weierstrass data of weight `d` on `ℙ¹`,
read in the chart with coordinate `s = 1/t`: its coefficient `aᵢ` is replaced by the reflection
`s^(i·d) aᵢ(1/s)` of `aᵢ` at the bound `i·d`. -/
noncomputable def reflect (W : WeierstrassCurve R[X]) (d : ℕ) : WeierstrassCurve R[X] where
  a₁ := W.a₁.reflect d
  a₂ := W.a₂.reflect (2 * d)
  a₃ := W.a₃.reflect (3 * d)
  a₄ := W.a₄.reflect (4 * d)
  a₆ := W.a₆.reflect (6 * d)

section Reflect

variable (W : WeierstrassCurve R[X]) (d : ℕ)

/-- On the chart at infinity, `a₁` is reflected at the bound `d`. -/
@[simp]
theorem reflect_a₁ : (W.reflect d).a₁ = W.a₁.reflect d := (rfl)

/-- On the chart at infinity, `a₂` is reflected at the bound `2d`. -/
@[simp]
theorem reflect_a₂ : (W.reflect d).a₂ = W.a₂.reflect (2 * d) := (rfl)

/-- On the chart at infinity, `a₃` is reflected at the bound `3d`. -/
@[simp]
theorem reflect_a₃ : (W.reflect d).a₃ = W.a₃.reflect (3 * d) := (rfl)

/-- On the chart at infinity, `a₄` is reflected at the bound `4d`. -/
@[simp]
theorem reflect_a₄ : (W.reflect d).a₄ = W.a₄.reflect (4 * d) := (rfl)

/-- On the chart at infinity, `a₆` is reflected at the bound `6d`. -/
@[simp]
theorem reflect_a₆ : (W.reflect d).a₆ = W.a₆.reflect (6 * d) := (rfl)

/-- Passing to the chart at infinity twice gives back the original equation. -/
@[simp]
theorem reflect_reflect : (W.reflect d).reflect d = W := by
  ext <;> simp

end Reflect

/-- The chart at infinity of a Weierstrass equation of weight at most `d` has weight at most
`d`. -/
theorem HasWeightAtMost.reflect {W : WeierstrassCurve R[X]} {d : ℕ} (hW : W.HasWeightAtMost d) :
    (W.reflect d).HasWeightAtMost d where
  natDegree_a₁_le := natDegree_reflect_le.trans (max_le le_rfl hW.natDegree_a₁_le)
  natDegree_a₂_le := natDegree_reflect_le.trans (max_le le_rfl hW.natDegree_a₂_le)
  natDegree_a₃_le := natDegree_reflect_le.trans (max_le le_rfl hW.natDegree_a₃_le)
  natDegree_a₄_le := natDegree_reflect_le.trans (max_le le_rfl hW.natDegree_a₄_le)
  natDegree_a₆_le := natDegree_reflect_le.trans (max_le le_rfl hW.natDegree_a₆_le)

/-- A Weierstrass equation has weight at most `d` exactly when its chart at infinity does. -/
@[simp]
theorem hasWeightAtMost_reflect_iff {W : WeierstrassCurve R[X]} {d : ℕ} :
    (W.reflect d).HasWeightAtMost d ↔ W.HasWeightAtMost d :=
  ⟨fun h ↦ W.reflect_reflect d ▸ h.reflect, HasWeightAtMost.reflect⟩

namespace HasWeightAtMost

variable {W : WeierstrassCurve R[X]} {d : ℕ}

/-- The gluing of the two charts: in the Laurent polynomials `R[T, T⁻¹]`, the chart at infinity
of a Weierstrass equation of weight at most `d` is obtained from the affine chart by the
substitution `T ↦ T⁻¹` followed by the change of variables with `u = T^(-d)` and the translation
parameters `r`, `s`, `t` of `VariableChange` all zero. The unit `u` is the one given by Mathlib's
`LaurentPolynomial.invertibleT`. -/
theorem map_toLaurent_reflect (hW : W.HasWeightAtMost d) :
    (W.reflect d).map toLaurent =
      (⟨unitOfInvertible (T (-d)), 0, 0, 0⟩ : VariableChange R[T;T⁻¹]) •
        (W.map toLaurent).map (invert (R := R) : R[T;T⁻¹] →+* R[T;T⁻¹]) := by
  rw [map_map]
  ext
  · simp [variableChange_a₁, toLaurent_reflect hW.natDegree_a₁_le]
  · simp [variableChange_a₂, toLaurent_reflect hW.natDegree_a₂_le, T_pow]
  · simp [variableChange_a₃, toLaurent_reflect hW.natDegree_a₃_le, T_pow]
  · simp [variableChange_a₄, toLaurent_reflect hW.natDegree_a₄_le, T_pow]
  · simp [variableChange_a₆, toLaurent_reflect hW.natDegree_a₆_le, T_pow]

/-- On the chart at infinity, `b₂` is the reflection of `b₂` at the bound `2d`. -/
theorem reflect_b₂ (hW : W.HasWeightAtMost d) : (W.reflect d).b₂ = W.b₂.reflect (2 * d) := by
  apply toLaurent_injective
  rw [← map_b₂, hW.map_toLaurent_reflect, variableChange_b₂, map_b₂, map_b₂,
    toLaurent_reflect hW.natDegree_b₂_le]
  simp [T_pow]

/-- On the chart at infinity, `b₄` is the reflection of `b₄` at the bound `4d`. -/
theorem reflect_b₄ (hW : W.HasWeightAtMost d) : (W.reflect d).b₄ = W.b₄.reflect (4 * d) := by
  apply toLaurent_injective
  rw [← map_b₄, hW.map_toLaurent_reflect, variableChange_b₄, map_b₄, map_b₄,
    toLaurent_reflect hW.natDegree_b₄_le]
  simp [T_pow]

/-- On the chart at infinity, `b₆` is the reflection of `b₆` at the bound `6d`. -/
theorem reflect_b₆ (hW : W.HasWeightAtMost d) : (W.reflect d).b₆ = W.b₆.reflect (6 * d) := by
  apply toLaurent_injective
  rw [← map_b₆, hW.map_toLaurent_reflect, variableChange_b₆, map_b₆, map_b₆,
    toLaurent_reflect hW.natDegree_b₆_le]
  simp [T_pow]

/-- On the chart at infinity, `b₈` is the reflection of `b₈` at the bound `8d`. -/
theorem reflect_b₈ (hW : W.HasWeightAtMost d) : (W.reflect d).b₈ = W.b₈.reflect (8 * d) := by
  apply toLaurent_injective
  rw [← map_b₈, hW.map_toLaurent_reflect, variableChange_b₈, map_b₈, map_b₈,
    toLaurent_reflect hW.natDegree_b₈_le]
  simp [T_pow]

/-- On the chart at infinity, `c₄` is the reflection of `c₄` at the bound `4d`. -/
theorem reflect_c₄ (hW : W.HasWeightAtMost d) : (W.reflect d).c₄ = W.c₄.reflect (4 * d) := by
  apply toLaurent_injective
  rw [← map_c₄, hW.map_toLaurent_reflect, variableChange_c₄, map_c₄, map_c₄,
    toLaurent_reflect hW.natDegree_c₄_le]
  simp [T_pow]

/-- On the chart at infinity, `c₆` is the reflection of `c₆` at the bound `6d`. -/
theorem reflect_c₆ (hW : W.HasWeightAtMost d) : (W.reflect d).c₆ = W.c₆.reflect (6 * d) := by
  apply toLaurent_injective
  rw [← map_c₆, hW.map_toLaurent_reflect, variableChange_c₆, map_c₆, map_c₆,
    toLaurent_reflect hW.natDegree_c₆_le]
  simp [T_pow]

/-- On the chart at infinity `s = 1/t`, the discriminant is `s^(12d) Δ(1/s)`, the reflection of
the discriminant at the bound `12d`. -/
theorem reflect_Δ (hW : W.HasWeightAtMost d) : (W.reflect d).Δ = W.Δ.reflect (12 * d) := by
  apply toLaurent_injective
  rw [← map_Δ, hW.map_toLaurent_reflect, variableChange_Δ, map_Δ, map_Δ,
    toLaurent_reflect hW.natDegree_Δ_le]
  simp [T_pow]

/-- The value of `c₄` at `s = 0` on the chart at infinity is the coefficient of `t^(4d)` of `c₄`:
it is nonzero exactly when `c₄`, as a section of `𝒪(4d)`, does not vanish at `∞`. -/
theorem coeff_zero_reflect_c₄ (hW : W.HasWeightAtMost d) :
    (W.reflect d).c₄.coeff 0 = W.c₄.coeff (4 * d) := by
  rw [hW.reflect_c₄, coeff_reflect, revAt_zero]

/-- The value of `Δ` at `s = 0` on the chart at infinity is the coefficient of `t^(12d)` of `Δ`:
it is nonzero exactly when `Δ`, as a section of `𝒪(12d)`, does not vanish at `∞`. -/
theorem coeff_zero_reflect_Δ (hW : W.HasWeightAtMost d) :
    (W.reflect d).Δ.coeff 0 = W.Δ.coeff (12 * d) := by
  rw [hW.reflect_Δ, coeff_reflect, revAt_zero]

end HasWeightAtMost

/-! ### The degree of the functional `j`-invariant -/

/-- When a Weierstrass equation over `K[t]` defines an elliptic curve over `K(t)`, its
`j`-invariant is the fraction `c₄³ / Δ` of the polynomials `c₄` and `Δ`. -/
theorem j_baseChange_ratFunc {K : Type*} [Field K] (W : WeierstrassCurve K[X])
    [(W.baseChange (RatFunc K)).IsElliptic] :
    (W.baseChange (RatFunc K)).j =
      algebraMap K[X] (RatFunc K) W.c₄ ^ 3 / algebraMap K[X] (RatFunc K) W.Δ := by
  rw [j_eq, baseChange, map_c₄, map_Δ, div_eq_inv_mul]

namespace HasWeightAtMost

variable {K : Type*} [Field K] {W : WeierstrassCurve K[X]} {d : ℕ}

/-- The functional `j`-invariant `c₄³ / Δ ∈ K(t)` of a Weierstrass equation of weight at most `d`
over `K[t]` has map degree at most `12d`. If `Δ = 0` the quotient is `0`, of map degree `0`. -/
theorem mapDegree_c₄_pow_div_Δ_le (hW : W.HasWeightAtMost d) :
    (algebraMap K[X] (RatFunc K) W.c₄ ^ 3 / algebraMap K[X] (RatFunc K) W.Δ).mapDegree ≤
      12 * d := by
  rw [← map_pow]
  refine (RatFunc.mapDegree_div_le _ _).trans (max_le ?_ hW.natDegree_Δ_le)
  have := hW.natDegree_c₄_le
  exact natDegree_pow_le.trans (by omega)

/-- If a Weierstrass equation of weight at most `d` over `K[t]` defines an elliptic curve over
`K(t)`, its `j`-invariant has map degree at most `12d`: the morphism `ℙ¹ → ℙ¹` defined by the
functional `j`-invariant has degree at most `12d`. -/
theorem mapDegree_j_le (hW : W.HasWeightAtMost d) [(W.baseChange (RatFunc K)).IsElliptic] :
    (W.baseChange (RatFunc K)).j.mapDegree ≤ 12 * d := by
  rw [W.j_baseChange_ratFunc]
  exact hW.mapDegree_c₄_pow_div_Δ_le

end HasWeightAtMost

end WeierstrassCurve
