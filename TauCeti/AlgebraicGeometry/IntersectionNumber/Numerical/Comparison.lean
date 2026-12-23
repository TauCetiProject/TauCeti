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
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Numerical intersection numbers on curves and surfaces

On a proper scheme of dimension at most one, the numerical intersection number of one class is its
Euler-characteristic degree `χ(a) - χ(1)`. On a projective scheme of dimension at most two, that of
two classes is the surface intersection number `a · b`, for which no regularity or integrality is
needed.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_eq_eulerDegree`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_eq_classIntersectionNumber`.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- If the cohomology of every line bundle on `X` vanishes in degrees at least `n`, the Euler
characteristic of a line-bundle class is its Euler characteristic truncated at `n`. -/
theorem twistedEulerChar_trivial_eq_eulerCharBelow {n : ℕ}
    (h : ∀ (L : InvertibleSheaf X) (i : ℕ), n ≤ i →
      Subsingleton (Scheme.Modules.Cohomology L.obj i))
    (c : LineBundleClass X) :
    (InvertibleSheaf.trivial X).obj.twistedEulerChar k c = eulerCharBelow k c n := by
  obtain ⟨L, rfl⟩ := mk_surjective c
  rw [Scheme.Modules.twistedEulerChar_trivial_mk, eulerCharBelow_mk]
  exact Scheme.Modules.lengthEulerChar_eq_eulerCharBelow k L.obj (h L)

/-- **Degrees on curves.** On a proper scheme of dimension at most one, the numerical intersection
number of a single class is its Euler-characteristic degree. -/
theorem eulerIntersectionNumber_eq_eulerDegree [IsProper (X ↘ Spec (.of k))] {ι : Type*} [Fintype ι]
    [Unique ι] (hX : topologicalKrullDim X ≤ 1) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k a = eulerDegree k (a default) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : X.IsSeparated := .of_isSeparated (X ↘ Spec (.of k))
  have h := twistedEulerChar_trivial_eq_eulerCharBelow k (X := X) (n := 2) fun L ↦
    Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one L.obj hX
  obtain ⟨L, hL⟩ := mk_surjective (a default)
  have : a = (fun o : Option Empty ↦ o.elim (.mk L) Empty.elim) ∘
      Equiv.ofUnique ι (Option Empty) := funext fun i ↦ by
    rw [Function.comp_apply, Subsingleton.elim (Equiv.ofUnique ι (Option Empty) i) none,
      Option.elim_none, Unique.eq_default i, hL]
  conv_lhs => rw [this]
  rw [eulerIntersectionNumber_comp_equiv, eulerIntersectionNumber_option,
    Scheme.Modules.eulerIntersectionNumber_of_isEmpty, eulerIntersectionNumber_of_isEmpty,
    ← Scheme.Modules.twistedEulerChar_trivial_mk k L, ← Scheme.Modules.twistedEulerChar_one, h, h,
    hL, eulerDegree_eq_eulerCharBelow_sub]

/-- **Intersection numbers on surfaces.** On a projective scheme of dimension at most two, the
numerical intersection number of two classes is their surface intersection number. -/
theorem eulerIntersectionNumber_eq_classIntersectionNumber [X.IsProjectiveOver k]
    (hX : topologicalKrullDim X ≤ 2) (a b : LineBundleClass X) :
    eulerIntersectionNumber k ![a, b] = Chow.classIntersectionNumber k X a b := by
  have h := twistedEulerChar_trivial_eq_eulerCharBelow k (X := X) (n := 3) fun L i hi ↦
    Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k L.obj
      (hX.trans_lt (by exact_mod_cast hi))
  have hX' : topologicalKrullDim X ≤ Fintype.card (Fin 2) := by simpa using hX
  -- The surface number is the mixed difference at `a⁻¹` and `b⁻¹`.
  have hinv : eulerIntersectionNumber k ![a⁻¹, b⁻¹] = Chow.classIntersectionNumber k X a b := by
    rw [eulerIntersectionNumber_def, Scheme.Modules.eulerIntersectionNumber_eq_mixedDifference]
    simp only [mixedDifference_vecCons, mixedDifference_of_isEmpty, mul_one, h,
      Chow.classIntersectionNumber_eq]
    ring
  have h₀ := eulerIntersectionNumber_update_inv k hX' ![a⁻¹, b⁻¹] 0 a⁻¹
  have h₁ := eulerIntersectionNumber_update_inv k hX' ![a, b⁻¹] 1 b⁻¹
  have e₀ (c : LineBundleClass X) : Function.update ![a⁻¹, b⁻¹] 0 c = ![c, b⁻¹] := by
    ext i
    fin_cases i <;> simp
  have e₁ (c : LineBundleClass X) : Function.update ![a, b⁻¹] 1 c = ![a, c] := by
    ext i
    fin_cases i <;> simp
  rw [inv_inv, e₀, e₀] at h₀
  rw [inv_inv, e₁, e₁] at h₁
  rw [← hinv]
  linarith

end TauCeti.AlgebraicGeometry.LineBundleClass
