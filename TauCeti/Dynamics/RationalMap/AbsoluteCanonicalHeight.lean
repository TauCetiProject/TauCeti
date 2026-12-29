/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.BaseChange
public import TauCeti.Dynamics.RationalMap.CanonicalHeight
public import TauCeti.NumberTheory.Height.Projectivization
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.NormalizedHeight
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.ProjectiveForms

/-!
# The canonical height of a rational map over an algebraic extension of `ℚ`

Let `F` be a field algebraic over `ℚ`, for instance a number field or an algebraic closure of `ℚ`,
and let `h = Projectivization.normalizedHeight ℚ` be the absolute logarithmic height on `ℙ¹(F)`. A
rational self-map `f` of `ℙ¹` over `F` of degree `d` satisfies

`|h (f P) - d * h P| ≤ C` for all `P ∈ ℙ¹(F)`.

Here `f` is defined over some number field `K`, but the points `P` lie in number fields of unbounded
degree. One constant suffices because the estimate for normalized heights under forms over `K`
(`Height.GeneralizedGlobalField.exists_abs_normalizedHeight_aeval_sub_le`) is uniform over all
points with coordinates in an algebraic extension of `K`. That estimate is available over every
generalized global field, so the bound for `f` is stated for normalized heights in that generality.

For `d ≥ 2`, Tate's limit then gives the **canonical height** `h_f P = lim h (fⁿ P) / dⁿ` on
`ℙ¹(F)`, the unique function at bounded distance from `h` with `h_f (f P) = d * h_f P`. It is
compatible with field embeddings, and over a number field `K` it is the relative canonical height
`TauCeti.RationalMap.relCanonicalHeight` divided by `[K : ℚ]`.

## Main definitions

* `TauCeti.RationalMap.canonicalHeight f`: the canonical height of `f`, the Tate limit of
  `Projectivization.normalizedHeight ℚ` along the action of `f` on `ℙ¹(F)` with factor `deg f`.

## Main results

* `TauCeti.RationalMap.exists_abs_normalizedHeight_toEnd_sub_le`: `h (f P) = deg f * h P + O(1)`.
* `TauCeti.RationalMap.tendsto_canonicalHeight`: `h (fⁿ P) / dⁿ → h_f P`.
* `TauCeti.RationalMap.canonicalHeight_eq_iff`: `h_f` is the only function `g` at bounded distance
  from `h` with `g (f P) = d * g P`.
* `TauCeti.RationalMap.canonicalHeight_map_mapProjective`: compatibility with field embeddings.
* `TauCeti.RationalMap.canonicalHeight_eq_relCanonicalHeight_div`: comparison with the relative
  canonical height.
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

variable {F F' : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  [Field F'] [CharZero F'] [Algebra.IsAlgebraic ℚ F'] {d : ℕ}

/-- **`h (f P) = deg f * h P + O(1)` for the normalized height**: over an algebraic extension `Ω` of
a generalized global field `K`, a rational map of degree `d` multiplies the normalized height over
`K` of points of `ℙ¹(Ω)` by `d` up to a bounded error. The constant depends only on `f`, although
the points of `ℙ¹(Ω)` may have unbounded degree over `K`. -/
theorem exists_abs_normalizedHeight_toEnd_sub_le (K : Type*) [Field K] [GeneralizedGlobalField K]
    {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (f : RationalMap Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℙ Ω (Fin 2 → Ω),
      |(toEnd f P).normalizedHeight K - f.degree * P.normalizedHeight K| ≤ C := by
  -- Descend `f` to a finite extension `E` of `K`, where the estimate for forms applies.
  obtain ⟨E, _, g, rfl⟩ := exists_finiteDimensional_map_eq (K := K) f
  induction g with | mk d G =>
  let := GeneralizedGlobalField.extend K E
  obtain ⟨C, hC0, hC⟩ := GeneralizedGlobalField.exists_abs_normalizedHeight_aeval_sub_le
    (K := E) (Ω := Ω) ∅ (by simp) G.forms G.isHomogeneous_forms
    (by simpa using fun _ ↦ G.zeroLocus_span_range_forms_subset _)
  have hE : (0 : ℝ) < finrank K E := Nat.cast_pos.mpr finrank_pos
  refine ⟨C / finrank K E, div_nonneg hC0 hE.le, fun P ↦ ?_⟩
  induction P using Projectivization.ind with | h x hx =>
  -- The inclusion of `E` is by definition the algebra map of `Ω` over `E`.
  have hE' : E.subtype = algebraMap E Ω := rfl
  have hx' : (G.map E.subtype).eval x = fun i ↦ MvPolynomial.aeval x (G.forms i) := by
    rw [hE']
    exact funext (G.eval_map_algebraMap x)
  -- Heights over `E` are `[E : K]` times heights over `K`.
  have hscale (a b : ℝ) :
      |finrank K E * a - d * (finrank K E * b)| = finrank K E * |a - d * b| := by
    rw [mul_left_comm, ← mul_sub, abs_mul, abs_of_pos hE]
  have h := hC x (by simp)
  rw [GeneralizedGlobalField.normalizedHeight_extend K E,
    GeneralizedGlobalField.normalizedHeight_extend K E, hscale] at h
  rw [map_mk, toEnd_mk, Projectivization.normalizedHeight_mk, Projectivization.normalizedHeight_mk,
    degree_mk, hx']
  exact (le_div_iff₀' hE).mpr h

/-- The **canonical height** `h_f` of a rational map `f` over a field `F` algebraic over `ℚ`: Tate's
limit of the absolute logarithmic height `h` of `ℙ¹(F)` along the action of `f`, with factor
`deg f`. For `deg f ≥ 2` it is `lim h (fⁿ P) / (deg f)ⁿ`
(`TauCeti.RationalMap.tendsto_canonicalHeight`), and the unique function at bounded distance from
`h` with `h_f (f P) = deg f * h_f P` (`TauCeti.RationalMap.canonicalHeight_eq_iff`). -/
noncomputable def canonicalHeight (f : RationalMap F) : ℙ F (Fin 2 → F) → ℝ :=
  tateLimit (toEnd f) f.degree (Projectivization.normalizedHeight ℚ)

theorem canonicalHeight_eq_tateLimit (f : RationalMap F) :
    f.canonicalHeight = tateLimit (toEnd f) f.degree (Projectivization.normalizedHeight ℚ) :=
  (rfl)

/-- The canonical height is nonnegative. This holds in every degree. -/
theorem canonicalHeight_nonneg (f : RationalMap F) (P : ℙ F (Fin 2 → F)) :
    0 ≤ f.canonicalHeight P := by
  rw [canonicalHeight_eq_tateLimit]
  exact tateLimit_nonneg (Projectivization.normalizedHeight_nonneg ℚ) P

/-- **The canonical height is invariant under field embeddings**: `h_{σ f} (σ P) = h_f P` for a
homomorphism `σ` between fields algebraic over `ℚ`. This holds in every degree. -/
@[simp]
theorem canonicalHeight_map_mapProjective (σ : F →+* F') (f : RationalMap F)
    (P : ℙ F (Fin 2 → F)) :
    (map σ f).canonicalHeight (σ.mapProjective P) = f.canonicalHeight P := by
  have h : Projectivization.normalizedHeight ℚ ∘ σ.mapProjective =
      Projectivization.normalizedHeight ℚ (Ω := F) (ι := Fin 2) :=
    funext (Projectivization.normalizedHeight_mapProjective ℚ σ.toRatAlgHom)
  rw [canonicalHeight_eq_tateLimit, canonicalHeight_eq_tateLimit, degree_map,
    ← tateLimit_comp_of_semiconj (semiconj_mapProjective σ f), h]

/-- **Absolute and relative canonical heights**: over a number field `K` the canonical height is the
relative canonical height divided by `[K : ℚ]`. This holds in every degree. -/
theorem canonicalHeight_eq_relCanonicalHeight_div {K : Type*} [Field K] [NumberField K]
    (f : RationalMap K) (P : ℙ K (Fin 2 → K)) :
    f.canonicalHeight P = f.relCanonicalHeight P / finrank ℚ K := by
  have h : Projectivization.normalizedHeight ℚ (Ω := K) (ι := Fin 2) =
      (finrank ℚ K : ℝ)⁻¹ • Projectivization.logHeight :=
    funext fun P ↦ by
      rw [Projectivization.normalizedHeight_eq_logHeight_div, Pi.smul_apply, smul_eq_mul,
        inv_mul_eq_div]
  rw [canonicalHeight_eq_tateLimit, relCanonicalHeight_eq_tateLimit, h, div_eq_inv_mul]
  exact congrFun (tateLimit_smul _ _ _ _) P

variable {f : RationalMap F}

/-- **The normalized heights of the iterates converge to the canonical height**:
`h (fⁿ P) / (deg f)ⁿ → h_f P` for `deg f ≥ 2`. -/
theorem tendsto_canonicalHeight (hf : 2 ≤ f.degree) (P : ℙ F (Fin 2 → F)) :
    Tendsto (fun n : ℕ ↦ (toEnd (f ^ n) P).normalizedHeight ℚ / (f.degree : ℝ) ^ n) atTop
      (𝓝 (f.canonicalHeight P)) := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_normalizedHeight_toEnd_sub_le ℚ
  rw [canonicalHeight_eq_tateLimit]
  simpa only [toEnd_pow] using tendsto_tateLimit (Nat.one_lt_cast.mpr hf) hC P

/-- **The canonical height is at bounded distance from the absolute height**: for `deg f ≥ 2` there
is `C` with `|h_f P - h P| ≤ C` for all `P ∈ ℙ¹(F)`. -/
theorem exists_abs_canonicalHeight_sub_le (hf : 2 ≤ f.degree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℙ F (Fin 2 → F), |f.canonicalHeight P - P.normalizedHeight ℚ| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := f.exists_abs_normalizedHeight_toEnd_sub_le ℚ
  have hd : (1 : ℝ) < f.degree := Nat.one_lt_cast.mpr hf
  rw [canonicalHeight_eq_tateLimit]
  exact ⟨C / (f.degree - 1), div_nonneg hC0 (by linarith), abs_tateLimit_sub_le hd hC⟩

/-- **Functional equation of the canonical height**: `h_f (f P) = deg f * h_f P` for
`deg f ≥ 2`. -/
theorem canonicalHeight_toEnd (hf : 2 ≤ f.degree) (P : ℙ F (Fin 2 → F)) :
    f.canonicalHeight (toEnd f P) = f.degree * f.canonicalHeight P := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_normalizedHeight_toEnd_sub_le ℚ
  rw [canonicalHeight_eq_tateLimit]
  exact tateLimit_comp (Nat.one_lt_cast.mpr hf) hC P

/-- The functional equation along iterates: `h_f (fⁿ P) = (deg f)ⁿ * h_f P` for `deg f ≥ 2`. -/
theorem canonicalHeight_toEnd_pow (hf : 2 ≤ f.degree) (n : ℕ) (P : ℙ F (Fin 2 → F)) :
    f.canonicalHeight (toEnd (f ^ n) P) = (f.degree : ℝ) ^ n * f.canonicalHeight P := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_normalizedHeight_toEnd_sub_le ℚ
  rw [canonicalHeight_eq_tateLimit, toEnd_pow]
  exact tateLimit_iterate (Nat.one_lt_cast.mpr hf) hC n P

/-- **Characterization of the canonical height**: for `deg f ≥ 2`, `h_f` is the unique function
`g` on `ℙ¹(F)` with `g (f P) = deg f * g P` that lies at bounded distance from the absolute
logarithmic height. -/
theorem canonicalHeight_eq_iff (hf : 2 ≤ f.degree) {g : ℙ F (Fin 2 → F) → ℝ} :
    f.canonicalHeight = g ↔
      (∀ P, g (toEnd f P) = f.degree * g P) ∧ ∃ C : ℝ, ∀ P, |g P - P.normalizedHeight ℚ| ≤ C := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_normalizedHeight_toEnd_sub_le ℚ
  rw [canonicalHeight_eq_tateLimit]
  exact tateLimit_eq_iff (Nat.one_lt_cast.mpr hf) hC

/-- **The canonical height is invariant under iteration**: `h_{fⁿ} = h_f` for `deg f ≥ 2` and
`n ≥ 1`. -/
theorem canonicalHeight_pow (hf : 2 ≤ f.degree) {n : ℕ} (hn : n ≠ 0) :
    (f ^ n).canonicalHeight = f.canonicalHeight := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_normalizedHeight_toEnd_sub_le ℚ
  rw [canonicalHeight_eq_tateLimit, canonicalHeight_eq_tateLimit, toEnd_pow, degree_pow,
    Nat.cast_pow]
  exact tateLimit_iterate_pow (Nat.one_lt_cast.mpr hf) hC hn

open Polynomial in
/-- The canonical height of the power map `z ↦ z ^ d` is the absolute logarithmic height of `ℙ¹(F)`,
for every `d`. -/
@[simp]
theorem canonicalHeight_ofPolynomial_X_pow :
    (ofPolynomial (X ^ d : F[X])).canonicalHeight = Projectivization.normalizedHeight ℚ := by
  rw [canonicalHeight_eq_tateLimit]
  refine tateLimit_eq_self fun P ↦ ?_
  induction P using Projectivization.ind with | h x hx =>
  rw [← mk_ofPolynomial, toEnd_mk, Projectivization.normalizedHeight_mk,
    Projectivization.normalizedHeight_mk, HomogeneousLift.eval_ofPolynomial_X_pow,
    GeneralizedGlobalField.normalizedHeight_pow, degree_mk, natDegree_X_pow]

end TauCeti.RationalMap
