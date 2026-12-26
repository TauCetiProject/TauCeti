/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.RationalMap.Height
public import TauCeti.NumberTheory.Height.TateLimit

/-!
# The relative canonical height of a rational map

Let `K` be a field with an admissible family of absolute values (`Height.AdmissibleAbsValues`),
such as a number field, so that points of `ℙ¹(K)` have a logarithmic height
`h = Projectivization.logHeight`. A rational self-map `f` of `ℙ¹` over `K` of degree `d` changes
heights by the factor `d` up to a bounded error
(`TauCeti.RationalMap.exists_abs_logHeight_toEnd_sub_le`).

For `d ≥ 2`, Tate's limit (`TauCeti.tateLimit`) then gives the **relative canonical height**

`h_f P = lim_{n → ∞} h (fⁿ P) / dⁿ`,

the unique function on `ℙ¹(K)` at bounded distance from `h` with `h_f (f P) = d * h_f P`. It is
nonnegative, unchanged when `f` is replaced by an iterate `fⁿ` with `n ≥ 1`, and it vanishes at
the preperiodic points of `f`. "Relative" refers to the height `h` of `K` itself, not normalized
by the degree of `K` over `ℚ`.

## Main definitions

* `TauCeti.RationalMap.relCanonicalHeight f`: the relative canonical height of `f`, the Tate limit
  of `Projectivization.logHeight` along the action of `f` on `ℙ¹(K)` with factor `deg f`.

## Main results

* `TauCeti.RationalMap.tendsto_relCanonicalHeight`: `h (fⁿ P) / dⁿ → h_f P`.
* `TauCeti.RationalMap.exists_abs_relCanonicalHeight_sub_le`: `h_f - h` is bounded.
* `TauCeti.RationalMap.relCanonicalHeight_toEnd`: `h_f (f P) = d * h_f P`.
* `TauCeti.RationalMap.relCanonicalHeight_eq_iff`: `h_f` is the only function with these two
  properties.
* `TauCeti.RationalMap.relCanonicalHeight_nonneg`, `TauCeti.RationalMap.relCanonicalHeight_pow`
  and `TauCeti.RationalMap.relCanonicalHeight_eq_zero_of_isPreperiodicPt`: nonnegativity,
  invariance under iteration, and vanishing at preperiodic points.
* `TauCeti.RationalMap.relCanonicalHeight_ofPolynomial_X_pow`: the canonical height of
  `z ↦ z ^ d` is the height itself.
* `TauCeti.RationalMap.relCanonicalHeight_ofPolynomial_mk_one_zero`: a polynomial map has canonical
  height zero at `∞`, in every degree.

## References

* G. S. Call and J. H. Silverman, *Canonical heights on varieties with morphisms*, Compositio
  Math. 89 (1993), Theorem 1.1 and Corollary 1.1.1.
* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §4.1,
  Theorem 12, and §5.
-/

public section

open Filter Topology Height
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {d : ℕ}

namespace RationalMap

/-- The **relative canonical height** `h_f` of a rational map `f` over a field `K` with admissible
absolute values: Tate's limit of the logarithmic height `h` of `ℙ¹(K)` along the action of `f`,
with factor `deg f`. For `deg f ≥ 2` it is `lim h (fⁿ P) / (deg f)ⁿ`
(`TauCeti.RationalMap.tendsto_relCanonicalHeight`), and the unique function at bounded distance
from `h` with `h_f (f P) = deg f * h_f P` (`TauCeti.RationalMap.relCanonicalHeight_eq_iff`). -/
noncomputable def relCanonicalHeight (f : RationalMap K) : ℙ K (Fin 2 → K) → ℝ :=
  tateLimit (toEnd f) f.degree Projectivization.logHeight

theorem relCanonicalHeight_eq_tateLimit (f : RationalMap K) :
    f.relCanonicalHeight = tateLimit (toEnd f) f.degree Projectivization.logHeight :=
  (rfl)

/-- The canonical height is nonnegative. This holds in every degree. -/
theorem relCanonicalHeight_nonneg (f : RationalMap K) (P : ℙ K (Fin 2 → K)) :
    0 ≤ f.relCanonicalHeight P := by
  rw [relCanonicalHeight_eq_tateLimit]
  exact tateLimit_nonneg Projectivization.logHeight_nonneg P

variable {f : RationalMap K}

/-- **The normalized heights of the iterates converge to the canonical height**:
`h (fⁿ P) / (deg f)ⁿ → h_f P` for `deg f ≥ 2`. -/
theorem tendsto_relCanonicalHeight (hf : 2 ≤ f.degree) (P : ℙ K (Fin 2 → K)) :
    Tendsto (fun n : ℕ ↦ (toEnd (f ^ n) P).logHeight / (f.degree : ℝ) ^ n) atTop
      (𝓝 (f.relCanonicalHeight P)) := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_logHeight_toEnd_sub_le
  rw [relCanonicalHeight_eq_tateLimit]
  simpa only [toEnd_pow] using tendsto_tateLimit (Nat.one_lt_cast.mpr hf) hC P

/-- **The canonical height is at bounded distance from the height**: for `deg f ≥ 2` there is
`C` with `|h_f P - h P| ≤ C` for all `P ∈ ℙ¹(K)`. -/
theorem exists_abs_relCanonicalHeight_sub_le (hf : 2 ≤ f.degree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℙ K (Fin 2 → K), |f.relCanonicalHeight P - P.logHeight| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := f.exists_abs_logHeight_toEnd_sub_le
  have hd : (1 : ℝ) < f.degree := Nat.one_lt_cast.mpr hf
  rw [relCanonicalHeight_eq_tateLimit]
  exact ⟨C / (f.degree - 1), div_nonneg hC0 (by linarith), abs_tateLimit_sub_le hd hC⟩

/-- **Functional equation of the canonical height**: `h_f (f P) = deg f * h_f P` for
`deg f ≥ 2`. -/
theorem relCanonicalHeight_toEnd (hf : 2 ≤ f.degree) (P : ℙ K (Fin 2 → K)) :
    f.relCanonicalHeight (toEnd f P) = f.degree * f.relCanonicalHeight P := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_logHeight_toEnd_sub_le
  rw [relCanonicalHeight_eq_tateLimit]
  exact tateLimit_comp (Nat.one_lt_cast.mpr hf) hC P

/-- The functional equation along iterates: `h_f (fⁿ P) = (deg f)ⁿ * h_f P` for `deg f ≥ 2`. -/
theorem relCanonicalHeight_toEnd_pow (hf : 2 ≤ f.degree) (n : ℕ) (P : ℙ K (Fin 2 → K)) :
    f.relCanonicalHeight (toEnd (f ^ n) P) = (f.degree : ℝ) ^ n * f.relCanonicalHeight P := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_logHeight_toEnd_sub_le
  rw [relCanonicalHeight_eq_tateLimit, toEnd_pow]
  exact tateLimit_iterate (Nat.one_lt_cast.mpr hf) hC n P

/-- **Characterization of the canonical height**: for `deg f ≥ 2`, `h_f` is the unique function
`g` on `ℙ¹(K)` with `g (f P) = deg f * g P` that lies at bounded distance from the height. -/
theorem relCanonicalHeight_eq_iff (hf : 2 ≤ f.degree) {g : ℙ K (Fin 2 → K) → ℝ} :
    f.relCanonicalHeight = g ↔
      (∀ P, g (toEnd f P) = f.degree * g P) ∧ ∃ C : ℝ, ∀ P, |g P - P.logHeight| ≤ C := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_logHeight_toEnd_sub_le
  rw [relCanonicalHeight_eq_tateLimit]
  exact tateLimit_eq_iff (Nat.one_lt_cast.mpr hf) hC

/-- **The canonical height is invariant under iteration**: `h_{fⁿ} = h_f` for `deg f ≥ 2` and
`n ≥ 1`. -/
theorem relCanonicalHeight_pow (hf : 2 ≤ f.degree) {n : ℕ} (hn : n ≠ 0) :
    (f ^ n).relCanonicalHeight = f.relCanonicalHeight := by
  obtain ⟨C, -, hC⟩ := f.exists_abs_logHeight_toEnd_sub_le
  rw [relCanonicalHeight_eq_tateLimit, relCanonicalHeight_eq_tateLimit, toEnd_pow, degree_pow,
    Nat.cast_pow]
  exact tateLimit_iterate_pow (Nat.one_lt_cast.mpr hf) hC hn

/-- **Preperiodic points have canonical height zero**: if `P` is a preperiodic point of the action
of `f` on `ℙ¹(K)` and `deg f ≥ 2`, then `h_f P = 0`. -/
theorem relCanonicalHeight_eq_zero_of_isPreperiodicPt (hf : 2 ≤ f.degree)
    {P : ℙ K (Fin 2 → K)} (hP : Function.IsPreperiodicPt (toEnd f) P) :
    f.relCanonicalHeight P = 0 := by
  rw [relCanonicalHeight_eq_tateLimit]
  exact tateLimit_eq_zero_of_isPreperiodicPt (Nat.one_lt_cast.mpr hf) hP

open Polynomial in
/-- A polynomial map has canonical height zero at `∞ = [1 : 0]`, in every degree: `∞` has height
zero and is fixed by a nonconstant polynomial, while for a constant polynomial the factor is zero
and the Tate limit is the height itself. -/
theorem relCanonicalHeight_ofPolynomial_mk_one_zero (p : K[X]) :
    (ofPolynomial p).relCanonicalHeight (Projectivization.mk K ![1, 0] (by simp)) = 0 := by
  have hinf : (Projectivization.mk K ![1, 0] (by simp) : ℙ K (Fin 2 → K)).logHeight = 0 := by
    rw [Projectivization.logHeight_mk, Height.logHeight_swap, Height.logHeight_cons_zero,
      Height.logHeight_eq_zero_of_subsingleton]
  rw [relCanonicalHeight_eq_tateLimit]
  rcases eq_or_ne p.natDegree 0 with hp | hp
  · refine (tateLimit_def _ _ _ _).trans ?_
    simp [degree_ofPolynomial, hp, hinf]
  refine (tateLimit_congr_forwardOrbit (g := 0) fun _ hQ ↦ ?_).trans
    (congrFun (tateLimit_eq_self fun _ ↦ by simp) _)
  obtain ⟨n, rfl⟩ := Function.mem_forwardOrbit.1 hQ
  rw [Function.iterate_fixed (toEnd_ofPolynomial_mk_one_zero hp) n, hinf, Pi.zero_apply]

open Polynomial in
/-- The canonical height of the power map `z ↦ z ^ d` is the height of `ℙ¹(K)`, for every `d`. -/
@[simp]
theorem relCanonicalHeight_ofPolynomial_X_pow :
    (ofPolynomial (X ^ d : K[X])).relCanonicalHeight = Projectivization.logHeight := by
  rw [relCanonicalHeight_eq_tateLimit]
  refine tateLimit_eq_self fun P ↦ ?_
  induction P using Projectivization.ind with | h x hx =>
  rw [← mk_ofPolynomial, toEnd_mk, Projectivization.logHeight_mk, Projectivization.logHeight_mk,
    HomogeneousLift.eval_ofPolynomial_X_pow, Height.logHeight_pow, degree_mk, natDegree_X_pow]

end RationalMap

end TauCeti
