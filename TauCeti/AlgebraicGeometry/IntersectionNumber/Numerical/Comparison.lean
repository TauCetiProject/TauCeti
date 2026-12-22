/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Numerical intersection numbers on curves and surfaces

On a projective scheme of dimension at most one, the numerical intersection number of one class is
its Euler-characteristic degree `χ(a) - χ(1)`. On a projective scheme of dimension at most two, that
of two classes is the surface intersection number `a · b`, for which no regularity or integrality is
needed.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.numericalIntersection_eq_eulerDegree`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.numericalIntersection_eq_classIntersectionNumber`.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]

/-- On a projective scheme of dimension less than `n`, the Euler characteristic of a line-bundle
class is its Euler characteristic truncated at `n`. -/
theorem twistedEulerChar_trivial_eq_eulerCharBelow {n : ℕ} (hX : topologicalKrullDim X < n)
    (c : LineBundleClass X) :
    (InvertibleSheaf.trivial X).obj.twistedEulerChar k c = eulerCharBelow k c n := by
  obtain ⟨L, rfl⟩ := mk_surjective c
  rw [Scheme.Modules.twistedEulerChar_trivial_mk, eulerCharBelow_mk]
  exact Scheme.Modules.lengthEulerChar_eq_eulerCharBelow k L.obj fun i hi ↦
    Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k L.obj
      (hX.trans_le (by exact_mod_cast hi))

/-- **Degrees on curves.** On a projective scheme of dimension at most one, the numerical
intersection number of a single class is its Euler-characteristic degree. -/
theorem numericalIntersection_eq_eulerDegree {ι : Type*} [Fintype ι] [Unique ι]
    (hX : topologicalKrullDim X ≤ 1) (a : ι → LineBundleClass X) :
    numericalIntersection k a = eulerDegree k (a default) := by
  have h := twistedEulerChar_trivial_eq_eulerCharBelow k (X := X) (n := 2)
    (hX.trans_lt (by exact_mod_cast Nat.one_lt_two))
  obtain ⟨L, hL⟩ := mk_surjective (a default)
  have : a = (fun o : Option Empty ↦ o.elim (.mk L) Empty.elim) ∘
      Equiv.ofUnique ι (Option Empty) := funext fun i ↦ by
    rw [Function.comp_apply, Subsingleton.elim (Equiv.ofUnique ι (Option Empty) i) none,
      Option.elim_none, Unique.eq_default i, hL]
  conv_lhs => rw [this]
  rw [numericalIntersection_comp_equiv, numericalIntersection_option,
    Scheme.Modules.numericalIntersection_of_isEmpty, numericalIntersection_of_isEmpty,
    ← Scheme.Modules.twistedEulerChar_trivial_mk k L, ← Scheme.Modules.twistedEulerChar_one, h, h,
    hL, eulerDegree_eq_eulerCharBelow_sub]

/-- **Intersection numbers on surfaces.** On a projective scheme of dimension at most two, the
numerical intersection number of two classes is their surface intersection number. -/
theorem numericalIntersection_eq_classIntersectionNumber (hX : topologicalKrullDim X ≤ 2)
    (a b : LineBundleClass X) :
    numericalIntersection k ![a, b] = Chow.classIntersectionNumber k X a b := by
  have h := twistedEulerChar_trivial_eq_eulerCharBelow k (X := X) (n := 3)
    (hX.trans_lt (by exact_mod_cast Nat.lt_succ_self 2))
  have hX' : topologicalKrullDim X ≤ Fintype.card (Fin 2) := by simpa using hX
  -- The surface number is the mixed difference at `a⁻¹` and `b⁻¹`.
  have hinv : numericalIntersection k ![a⁻¹, b⁻¹] = Chow.classIntersectionNumber k X a b := by
    let c : Option (Option Empty) → LineBundleClass X :=
      fun o ↦ o.elim a⁻¹ fun o ↦ o.elim b⁻¹ Empty.elim
    let e : Fin 2 ≃ Option (Option Empty) :=
      (finSuccEquiv 1).trans ((Equiv.ofUnique (Fin 1) (Option Empty)).optionCongr)
    have : ![a⁻¹, b⁻¹] = c ∘ e := funext fun i ↦ by fin_cases i <;> rfl
    rw [this, numericalIntersection_comp_equiv, numericalIntersection_def,
      Scheme.Modules.numericalIntersection_eq_mixedDifference]
    simp only [c, mixedDifference_option, mixedDifference_of_isEmpty, mul_one, h,
      Chow.classIntersectionNumber_eq]
    ring
  have h₀ := numericalIntersection_update_inv k hX' ![a⁻¹, b⁻¹] 0 a⁻¹
  have h₁ := numericalIntersection_update_inv k hX' ![a, b⁻¹] 1 b⁻¹
  have e₀ (c : LineBundleClass X) : Function.update ![a⁻¹, b⁻¹] 0 c = ![c, b⁻¹] := by
    ext i
    fin_cases i <;> rfl
  have e₁ (c : LineBundleClass X) : Function.update ![a, b⁻¹] 1 c = ![a, c] := by
    ext i
    fin_cases i <;> rfl
  rw [inv_inv, e₀, e₀] at h₀
  rw [inv_inv, e₁, e₁] at h₁
  rw [← hinv]
  linarith

end TauCeti.AlgebraicGeometry.LineBundleClass
