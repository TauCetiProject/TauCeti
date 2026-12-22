/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.Dynamics.RationalMap.Action
public import TauCeti.NumberTheory.Height.TateLimit

/-!
# The relative canonical height of a rational map

Let `K` be a field with an admissible family of absolute values (`Height.AdmissibleAbsValues`),
such as a number field, so that points of `ℙ¹(K)` have a logarithmic height
`h = Projectivization.logHeight`. A rational self-map `f` of `ℙ¹` over `K` of degree `d` changes
heights by the factor `d` up to a bounded error:

`|h (f P) - d * h P| ≤ C` for all `P ∈ ℙ¹(K)`.

For a homogeneous lift `F` of `f` the upper bound `h (F x) ≤ d * h x + C₁` is Mathlib's
`Height.logHeight_eval_le`. The lower bound comes from the resultant: the forms of `F` generate
`X_k ^ (2 d - 1)` with coefficients `q` homogeneous of degree `d - 1`
(`TauCeti.HomogeneousLift.exists_sum_mul_forms_eq_X_pow`), and Mathlib's
`Height.logHeight_eval_ge` turns this into `d * h x - C₂ ≤ h (F x)`.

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

* `TauCeti.HomogeneousLift.exists_forall_le_logHeight_eval`: the lower height bound for the
  values of a homogeneous lift, with an explicit constant built from the resultant certificate.
* `TauCeti.HomogeneousLift.exists_abs_logHeight_eval_sub_le`: `h (F x) = d * h x + O(1)`.
* `TauCeti.RationalMap.exists_abs_logHeight_toEnd_sub_le`: `h (f P) = deg f * h P + O(1)`.
* `TauCeti.RationalMap.tendsto_relCanonicalHeight`: `h (fⁿ P) / dⁿ → h_f P`.
* `TauCeti.RationalMap.exists_abs_relCanonicalHeight_sub_le`: `h_f - h` is bounded.
* `TauCeti.RationalMap.relCanonicalHeight_toEnd`: `h_f (f P) = d * h_f P`.
* `TauCeti.RationalMap.relCanonicalHeight_eq_iff`: `h_f` is the only function with these two
  properties.
* `TauCeti.RationalMap.relCanonicalHeight_nonneg`, `TauCeti.RationalMap.relCanonicalHeight_pow`
  and `TauCeti.RationalMap.relCanonicalHeight_eq_zero_of_isPreperiodicPt`: nonnegativity,
  invariance under iteration, and vanishing at preperiodic points.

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

namespace HomogeneousLift

/-- **Lower height bound for a lift**: for a homogeneous lift `F` of degree `d` there are binary
forms `q` of degree `d - 1` (the resultant certificate divided by the resultant) such that
`d * h x - log (2 ^ totalWeight K * max (mulHeightBound q) 1) ≤ h (F x)` for every `x ∈ K²`. -/
theorem exists_forall_le_logHeight_eval (F : HomogeneousLift K d) :
    ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K, (∀ a, (q a).IsHomogeneous (d - 1)) ∧
      ∀ x : Fin 2 → K,
        -Real.log (2 ^ totalWeight K * max (mulHeightBound q) 1) + d * logHeight x ≤
          logHeight (F.eval x) := by
  obtain ⟨q, hq, hsum⟩ := F.exists_sum_mul_forms_eq_X_pow
  refine ⟨q, hq, fun x ↦ ?_⟩
  have h (k : Fin 2) :
      ∑ j, (q (k, j)).eval x * (F.forms j).eval x = x k ^ (d - 1 + d) := by
    simpa using congrArg (MvPolynomial.eval x) (hsum k)
  rw [show F.eval x = fun i ↦ (F.forms i).eval x from funext (F.eval_apply x)]
  simpa using Height.logHeight_eval_ge hq F.forms h

/-- **A homogeneous lift of degree `d` multiplies heights by `d` up to a bounded error**:
`|h (F x) - d * h x| ≤ C` for all `x ∈ K²`. The upper bound is Mathlib's
`Height.logHeight_eval_le`, with constant `log (max (mulHeightBound F) 1)`, and the lower bound
is `TauCeti.HomogeneousLift.exists_forall_le_logHeight_eval`. -/
theorem exists_abs_logHeight_eval_sub_le (F : HomogeneousLift K d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 2 → K, |logHeight (F.eval x) - d * logHeight x| ≤ C := by
  obtain ⟨q, -, hq⟩ := F.exists_forall_le_logHeight_eval
  set A := Real.log (max (mulHeightBound F.forms) 1)
  set B := Real.log (2 ^ totalWeight K * max (mulHeightBound q) 1)
  have hA : 0 ≤ A := Real.log_nonneg (le_max_right _ _)
  refine ⟨max A B, hA.trans (le_max_left _ _), fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hq x, le_max_right A B]
  · -- The upper bound is Mathlib's bound for the values of homogeneous forms.
    have hup := Height.logHeight_eval_le F.isHomogeneous_forms x
    rw [← show F.eval x = fun i ↦ (F.forms i).eval x from funext (F.eval_apply x)] at hup
    linarith [le_max_left A B]

end HomogeneousLift

namespace RationalMap

/-- **`h (f P) = deg f * h P + O(1)`**: a rational map of degree `d` multiplies the height of
points of `ℙ¹(K)` by `d` up to a uniformly bounded error. In degree zero `f` is constant and the
statement says that `h (f P)` is bounded. -/
theorem exists_abs_logHeight_toEnd_sub_le (f : RationalMap K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℙ K (Fin 2 → K),
      |(toEnd f P).logHeight - f.degree * P.logHeight| ≤ C := by
  induction f with | mk d F =>
  obtain ⟨C, hC, h⟩ := F.exists_abs_logHeight_eval_sub_le
  refine ⟨C, hC, fun P ↦ ?_⟩
  induction P using Projectivization.ind with | h x hx =>
  rw [toEnd_mk, Projectivization.logHeight_mk, Projectivization.logHeight_mk, degree_mk]
  exact h x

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

/-- The canonical height is nonnegative. This holds in every degree, since the Tate limit of a
nonnegative function is nonnegative. -/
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
  have hdn : 2 ≤ (f ^ n).degree := by
    rw [degree_pow]
    exact hf.trans (Nat.le_self_pow hn _)
  obtain ⟨C, -, hC⟩ := exists_abs_relCanonicalHeight_sub_le hf
  refine (relCanonicalHeight_eq_iff hdn).mpr ⟨fun P ↦ ?_, C, hC⟩
  rw [relCanonicalHeight_toEnd_pow hf, degree_pow, Nat.cast_pow]

/-- **Preperiodic points have canonical height zero**: if `P` is a preperiodic point of the action
of `f` on `ℙ¹(K)` and `deg f ≥ 2`, then `h_f P = 0`. -/
theorem relCanonicalHeight_eq_zero_of_isPreperiodicPt (hf : 2 ≤ f.degree)
    {P : ℙ K (Fin 2 → K)} (hP : Function.IsPreperiodicPt (toEnd f) P) :
    f.relCanonicalHeight P = 0 := by
  rw [relCanonicalHeight_eq_tateLimit]
  exact tateLimit_eq_zero_of_isPreperiodicPt (Nat.one_lt_cast.mpr hf) hP

open Polynomial in
/-- A polynomial map of degree at least two has canonical height zero at its fixed point
`∞ = [1 : 0]`. -/
theorem relCanonicalHeight_ofPolynomial_mk_one_zero {p : K[X]} (hp : 2 ≤ p.natDegree) :
    (ofPolynomial p).relCanonicalHeight (Projectivization.mk K ![1, 0] (by simp)) = 0 :=
  relCanonicalHeight_eq_zero_of_isPreperiodicPt (by rwa [degree_ofPolynomial])
    (Function.IsFixedPt.isPreperiodicPt (toEnd_ofPolynomial_mk_one_zero (by omega)))

end RationalMap

end TauCeti
