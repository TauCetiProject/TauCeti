/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.BaseChange
public import TauCeti.Dynamics.RationalMap.CanonicalHeight
public import TauCeti.NumberTheory.Height.Projectivization
import TauCeti.NumberTheory.Height.PolynomialBound

/-!
# The canonical height of a rational map over an algebraic extension of `ℚ`

Let `F` be a field algebraic over `ℚ`, for instance a number field or an algebraic closure of `ℚ`,
and let `h = Projectivization.absLogHeight` be the absolute logarithmic height on `ℙ¹(F)`. A
rational self-map `f` of `ℙ¹` over `F` of degree `d` satisfies

`|h (f P) - d * h P| ≤ C` for all `P ∈ ℙ¹(F)`.

Here `f` is defined over some number field `K`, but the points `P` lie in number fields of unbounded
degree. What makes one constant suffice is that the height bounds for the forms of `f` over a number
field `L ⊇ K` have constants proportional to `[L : ℚ]`
(`TauCeti.RationalMap.exists_forall_abs_logHeight_toEnd_map_sub_le`), and dividing by `[L : ℚ]`
gives the absolute height.

For `d ≥ 2`, Tate's limit then gives the **canonical height** `h_f P = lim h (fⁿ P) / dⁿ` on
`ℙ¹(F)`, the unique function at bounded distance from `h` with `h_f (f P) = d * h_f P`. It is
compatible with field embeddings, and over a number field `K` it is the relative canonical height
`TauCeti.RationalMap.relCanonicalHeight` divided by `[K : ℚ]`.

## Main definitions

* `TauCeti.RationalMap.canonicalHeight f`: the canonical height of `f`, the Tate limit of
  `Projectivization.absLogHeight` along the action of `f` on `ℙ¹(F)` with factor `deg f`.

## Main results

* `TauCeti.RationalMap.exists_abs_absLogHeight_toEnd_sub_le`: `h (f P) = deg f * h P + O(1)`.
* `TauCeti.RationalMap.tendsto_canonicalHeight`: `h (fⁿ P) / dⁿ → h_f P`.
* `TauCeti.RationalMap.canonicalHeight_eq_iff`: `h_f` is the only function `g` at bounded distance
  from `h` with `g (f P) = d * g P`.
* `TauCeti.RationalMap.canonicalHeight_map_mapProjective`: compatibility with field embeddings.
* `TauCeti.RationalMap.canonicalHeight_eq_div`: comparison with the relative canonical height.
* `TauCeti.RationalMap.canonicalHeight_ofPolynomial_X_pow`: the canonical height of `z ↦ z ^ d` is
  the absolute logarithmic height.

## References

* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §4.1,
  Theorem 12, and §5.2, Theorem 17.
* J. H. Silverman, *The Arithmetic of Dynamical Systems* (2007), §3.4.
* G. S. Call and J. H. Silverman, *Canonical heights on varieties with morphisms*, Compositio
  Math. 89 (1993), Theorem 1.1.
-/

public section

open Filter Topology Height Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti.RationalMap

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **`h_L (f P) = deg f * h_L P + O([L : ℚ])`, uniformly in the number field `L`**: for a rational
map `f` over a number field `K` there is a constant `C` such that, for every number field `L`
containing `K`, the base change of `f` to `L` multiplies relative heights of points of `ℙ¹(L)` by
`deg f` up to an error of at most `[L : ℚ] * C`. -/
theorem exists_forall_abs_logHeight_toEnd_map_sub_le.{v} (f : RationalMap K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Type v) [Field L] [NumberField L] (σ : K →+* L)
      (P : ℙ L (Fin 2 → L)),
      |(toEnd (map σ f) P).logHeight - f.degree * P.logHeight| ≤ finrank ℚ L * C := by
  induction f with | mk d F =>
  obtain ⟨q, hq, hsum⟩ := F.exists_sum_mul_forms_eq_X_pow
  let A := Real.log (max (mulHeightBound F.forms) 1)
  let B := Real.log (max (mulHeightBound q) 1)
  have hA : 0 ≤ A := Real.log_nonneg (le_max_right _ _)
  have hB : 0 ≤ B := Real.log_nonneg (le_max_right _ _)
  refine ⟨A + (Real.log 2 + B), by positivity, fun L _ _ σ P ↦ ?_⟩
  let := σ.toAlgebra
  induction P using Projectivization.ind with | h x hx =>
  have hx' : (F.map σ).eval x = fun i ↦ MvPolynomial.aeval x (F.forms i) :=
    funext (F.eval_map_algebraMap x)
  rw [map_mk, toEnd_mk, Projectivization.logHeight_mk, Projectivization.logHeight_mk, degree_mk,
    hx', abs_le]
  have hup := NumberField.logHeight_aeval_le F.isHomogeneous_forms x
  have hlow := NumberField.le_logHeight_aeval hq hsum x
  rw [Nat.card_fin, Nat.cast_ofNat] at hlow
  -- `[L : K] ≤ [L : ℚ]` absorbs the constants computed over `K`.
  have hKL : (finrank K L : ℝ) ≤ finrank ℚ L := by
    rw [← finrank_mul_finrank ℚ K L]
    exact_mod_cast Nat.le_mul_of_pos_left _ finrank_pos
  have hA' : finrank K L * A ≤ finrank ℚ L * A := mul_le_mul_of_nonneg_right hKL hA
  have hB' : finrank K L * B ≤ finrank ℚ L * B := mul_le_mul_of_nonneg_right hKL hB
  have hA0 : 0 ≤ finrank ℚ L * A := by positivity
  have hB0 : 0 ≤ finrank ℚ L * (Real.log 2 + B) := by positivity
  constructor <;> linarith

end NumberField

variable {F F' : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  [Field F'] [CharZero F'] [Algebra.IsAlgebraic ℚ F'] {d : ℕ}

/-- **`h (f P) = deg f * h P + O(1)` for the absolute height**: over a field `F` algebraic over `ℚ`,
a rational map of degree `d` multiplies the absolute logarithmic height of points of `ℙ¹(F)` by `d`
up to a bounded error. The constant depends only on `f`, although the points of `ℙ¹(F)` may have
unbounded degree over `ℚ`. -/
theorem exists_abs_absLogHeight_toEnd_sub_le (f : RationalMap F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℙ F (Fin 2 → F),
      |(toEnd f P).absLogHeight - f.degree * P.absLogHeight| ≤ C := by
  obtain ⟨E, _, g, rfl⟩ := exists_finiteDimensional_map_eq (K := ℚ) f
  have : NumberField E := {}
  obtain ⟨C, hC0, hC⟩ := g.exists_forall_abs_logHeight_toEnd_map_sub_le
  refine ⟨C, hC0, fun P ↦ ?_⟩
  -- The point `P` is defined over a number field `L` containing `E`.
  obtain ⟨L, _, Q, rfl⟩ := P.exists_numberField_mapProjective_eq (K := E)
  have hg : map E.subtype g = map (algebraMap L F) (map (algebraMap E L) g) := by
    rw [map_map]
    rfl
  have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr finrank_pos
  rw [hg, toEnd_map_mapProjective, Projectivization.absLogHeight_mapProjective,
    Projectivization.absLogHeight_mapProjective, Projectivization.absLogHeight_eq_div,
    Projectivization.absLogHeight_eq_div, degree_map, degree_map, ← mul_div_assoc, ← sub_div,
    abs_div, abs_of_pos hL, div_le_iff₀' hL]
  exact hC L (algebraMap E L) Q

/-- The **canonical height** `h_f` of a rational map `f` over a field `F` algebraic over `ℚ`: Tate's
limit of the absolute logarithmic height `h` of `ℙ¹(F)` along the action of `f`, with factor
`deg f`. For `deg f ≥ 2` it is `lim h (fⁿ P) / (deg f)ⁿ`
(`TauCeti.RationalMap.tendsto_canonicalHeight`), and the unique function at bounded distance from
`h` with `h_f (f P) = deg f * h_f P` (`TauCeti.RationalMap.canonicalHeight_eq_iff`). -/
noncomputable def canonicalHeight (f : RationalMap F) : ℙ F (Fin 2 → F) → ℝ :=
  tateLimit (toEnd f) f.degree Projectivization.absLogHeight

theorem canonicalHeight_eq_tateLimit (f : RationalMap F) :
    f.canonicalHeight = tateLimit (toEnd f) f.degree Projectivization.absLogHeight :=
  (rfl)

/-- The canonical height is nonnegative. This holds in every degree. -/
theorem canonicalHeight_nonneg (f : RationalMap F) (P : ℙ F (Fin 2 → F)) :
    0 ≤ f.canonicalHeight P := by
  rw [canonicalHeight_eq_tateLimit]
  exact tateLimit_nonneg Projectivization.absLogHeight_nonneg P

/-- **The canonical height is invariant under field embeddings**: `h_{σ f} (σ P) = h_f P` for a
homomorphism `σ` between fields algebraic over `ℚ`. This holds in every degree. -/
@[simp]
theorem canonicalHeight_map_mapProjective (σ : F →+* F') (f : RationalMap F)
    (P : ℙ F (Fin 2 → F)) :
    (map σ f).canonicalHeight (σ.mapProjective P) = f.canonicalHeight P := by
  have h : Projectivization.absLogHeight ∘ σ.mapProjective =
      Projectivization.absLogHeight (F := F) (ι := Fin 2) :=
    funext (Projectivization.absLogHeight_mapProjective σ)
  rw [canonicalHeight_eq_tateLimit, canonicalHeight_eq_tateLimit, degree_map,
    ← tateLimit_comp_of_semiconj (semiconj_mapProjective σ f), h]

/-- **Absolute and relative canonical heights**: over a number field `K` the canonical height is the
relative canonical height divided by `[K : ℚ]`. This holds in every degree. -/
theorem canonicalHeight_eq_div {K : Type*} [Field K] [NumberField K] (f : RationalMap K)
    (P : ℙ K (Fin 2 → K)) :
    f.canonicalHeight P = f.relCanonicalHeight P / finrank ℚ K := by
  have h : Projectivization.absLogHeight (F := K) (ι := Fin 2) =
      (finrank ℚ K : ℝ)⁻¹ • Projectivization.logHeight :=
    funext fun P ↦ by
      rw [Projectivization.absLogHeight_eq_div, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [canonicalHeight_eq_tateLimit, relCanonicalHeight_eq_tateLimit, h, div_eq_inv_mul]
  exact congrFun (tateLimit_smul _ _ _ _) P

variable {f : RationalMap F}

/-- **The normalized heights of the iterates converge to the canonical height**:
`h (fⁿ P) / (deg f)ⁿ → h_f P` for `deg f ≥ 2`. -/
theorem tendsto_canonicalHeight (hf : 2 ≤ f.degree) (P : ℙ F (Fin 2 → F)) :
    Tendsto (fun n : ℕ ↦ (toEnd (f ^ n) P).absLogHeight / (f.degree : ℝ) ^ n) atTop
      (𝓝 (f.canonicalHeight P)) := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_absLogHeight_toEnd_sub_le
  rw [canonicalHeight_eq_tateLimit]
  simpa only [toEnd_pow] using tendsto_tateLimit (Nat.one_lt_cast.mpr hf) hC P

/-- **The canonical height is at bounded distance from the absolute height**: for `deg f ≥ 2` there
is `C` with `|h_f P - h P| ≤ C` for all `P ∈ ℙ¹(F)`. -/
theorem exists_abs_canonicalHeight_sub_le (hf : 2 ≤ f.degree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℙ F (Fin 2 → F), |f.canonicalHeight P - P.absLogHeight| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := f.exists_abs_absLogHeight_toEnd_sub_le
  have hd : (1 : ℝ) < f.degree := Nat.one_lt_cast.mpr hf
  rw [canonicalHeight_eq_tateLimit]
  exact ⟨C / (f.degree - 1), div_nonneg hC0 (by linarith), abs_tateLimit_sub_le hd hC⟩

/-- **Functional equation of the canonical height**: `h_f (f P) = deg f * h_f P` for
`deg f ≥ 2`. -/
theorem canonicalHeight_toEnd (hf : 2 ≤ f.degree) (P : ℙ F (Fin 2 → F)) :
    f.canonicalHeight (toEnd f P) = f.degree * f.canonicalHeight P := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_absLogHeight_toEnd_sub_le
  rw [canonicalHeight_eq_tateLimit]
  exact tateLimit_comp (Nat.one_lt_cast.mpr hf) hC P

/-- The functional equation along iterates: `h_f (fⁿ P) = (deg f)ⁿ * h_f P` for `deg f ≥ 2`. -/
theorem canonicalHeight_toEnd_pow (hf : 2 ≤ f.degree) (n : ℕ) (P : ℙ F (Fin 2 → F)) :
    f.canonicalHeight (toEnd (f ^ n) P) = (f.degree : ℝ) ^ n * f.canonicalHeight P := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_absLogHeight_toEnd_sub_le
  rw [canonicalHeight_eq_tateLimit, toEnd_pow]
  exact tateLimit_iterate (Nat.one_lt_cast.mpr hf) hC n P

/-- **Characterization of the canonical height**: for `deg f ≥ 2`, `h_f` is the unique function
`g` on `ℙ¹(F)` with `g (f P) = deg f * g P` that lies at bounded distance from the absolute
logarithmic height. -/
theorem canonicalHeight_eq_iff (hf : 2 ≤ f.degree) {g : ℙ F (Fin 2 → F) → ℝ} :
    f.canonicalHeight = g ↔
      (∀ P, g (toEnd f P) = f.degree * g P) ∧ ∃ C : ℝ, ∀ P, |g P - P.absLogHeight| ≤ C := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_absLogHeight_toEnd_sub_le
  rw [canonicalHeight_eq_tateLimit]
  exact tateLimit_eq_iff (Nat.one_lt_cast.mpr hf) hC

/-- **The canonical height is invariant under iteration**: `h_{fⁿ} = h_f` for `deg f ≥ 2` and
`n ≥ 1`. -/
theorem canonicalHeight_pow (hf : 2 ≤ f.degree) {n : ℕ} (hn : n ≠ 0) :
    (f ^ n).canonicalHeight = f.canonicalHeight := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_absLogHeight_toEnd_sub_le
  rw [canonicalHeight_eq_tateLimit, canonicalHeight_eq_tateLimit, toEnd_pow, degree_pow,
    Nat.cast_pow]
  exact tateLimit_iterate_pow (Nat.one_lt_cast.mpr hf) hC hn

open Polynomial in
/-- The canonical height of the power map `z ↦ z ^ d` is the absolute logarithmic height of `ℙ¹(F)`,
for every `d`. -/
@[simp]
theorem canonicalHeight_ofPolynomial_X_pow :
    (ofPolynomial (X ^ d : F[X])).canonicalHeight = Projectivization.absLogHeight := by
  rw [canonicalHeight_eq_tateLimit]
  refine tateLimit_eq_self fun P ↦ ?_
  induction P using Projectivization.ind with | h x hx =>
  rw [← mk_ofPolynomial, toEnd_mk, Projectivization.absLogHeight_mk,
    Projectivization.absLogHeight_mk, HomogeneousLift.eval_ofPolynomial_X_pow,
    absoluteProjectiveTupleHeight_pow, Real.log_pow, degree_mk, natDegree_X_pow]

end TauCeti.RationalMap
