/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.DynamicalDegree
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.Analysis.Real.Sqrt
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison

/-!
# Examples: mixed degrees and dynamical degrees

* Let `g` be a self-morphism of `ℙ¹` with `g^* 𝒪(1) = 𝒪(1)^n`, for instance `z ↦ z^n`. Then
  `deg_0(g) = 1`, `deg_1(g) = n`, and the dynamical degrees are `λ_0(g) = 1` and `λ_1(g) = n`. The
  index counts the classes pulled back from the target; the opposite convention would exchange the
  two values. The value `deg_1(g)` is the topological degree, so that is `n`.
* On a surface let `a` and `b` be classes with `(a²) = (b²) = 0` and `(a · b) = 1`, for instance the
  two rulings of `ℙ¹ × ℙ¹`. The class `a + b` has `deg_1(id) = 2` and `λ_1(id) = 1`, although
  neither summand has positive self-intersection. The class `a` alone has `deg_1(id) = 0`, and the
  dynamical degree of the identity computed with it is `0`. So `(ω^d) > 0` cannot be left out.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry LineBundleClass
  AlgebraicGeometry.Scheme

universe u

namespace TauCeti

variable (k : Type u) [Field k]

/-! ### Self-morphisms of the projective line -/

section ProjectiveLine

/-- `(𝒪(1))_{ℙ¹} = 1`. -/
theorem eulerIntersectionNumber_twistingSheafClass_one :
    eulerIntersectionNumber k (fun _ : Fin 1 ↦ projectiveLine.twistingSheafClass k 1) = 1 := by
  have := isNoetherian_of_finiteType (projectiveLine k ↘ Spec (.of k))
  have : (projectiveLine k).IsSeparated := .of_isSeparated (projectiveLine k ↘ Spec (.of k))
  rw [eulerIntersectionNumber_eq_eulerDegree k
    (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one.le,
    projectiveLine.eulerDegree_twistingSheafClass]

variable (g : projectiveLine k ⟶ projectiveLine k) {n : ℕ}
  (hg : LineBundleClass.pullback g (projectiveLine.twistingSheafClass k 1) =
    projectiveLine.twistingSheafClass k 1 ^ n)

include hg

/-- `deg_0(g) = 1` and `deg_1(g) = n` if `g^* 𝒪(1) = 𝒪(1)^n`. -/
example :
    let H := Finsupp.single (projectiveLine.twistingSheafClass k 1) (1 : ℝ)
    g.toRationalMap.mixedDegree k H H 1 0 = 1 ∧ g.toRationalMap.mixedDegree k H H 0 1 = n := by
  have hd : topologicalKrullDim (projectiveLine k) ≤ (1 : ℕ) := by
    exact_mod_cast (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one.le
  dsimp only
  constructor
  · rw [RationalMap.mixedDegree_toRationalMap_single_of_pullback_eq_pow k hd rfl g hg,
      eulerIntersectionNumber_twistingSheafClass_one]
    simp
  · rw [RationalMap.mixedDegree_toRationalMap_single_of_pullback_eq_pow k hd rfl g hg,
      eulerIntersectionNumber_twistingSheafClass_one]
    simp

/-- A dominant `g` over `k` with `g^* 𝒪(1) = 𝒪(1)^n` has topological degree `n`: both are the mixed
degree `deg_1(g)`. -/
example [IsDominant g] [g.IsOver (Spec (.of k))] : g.toRationalMap.topologicalDegree = n := by
  have hd : topologicalKrullDim (projectiveLine k) ≤ (1 : ℕ) := by
    exact_mod_cast (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one.le
  let H := Finsupp.single (projectiveLine.twistingSheafClass k 1) (1 : ℝ)
  have h := RationalMap.mixedDegree_zero_left k g.toRationalMap hd H H
  rw [RationalMap.mixedDegree_toRationalMap_single_of_pullback_eq_pow k hd rfl g hg,
    formalEulerIntersectionForm_single, eulerIntersectionNumber_twistingSheafClass_one] at h
  simpa using h.symm

/-- `λ_0(g) = 1` and `λ_1(g) = n` if `g` is dominant and `g^* 𝒪(1) = 𝒪(1)^n`. -/
example [IsDominant g] :
    let H := Finsupp.single (projectiveLine.twistingSheafClass k 1) (1 : ℝ)
    g.toRationalMap.dynamicalDegree k 1 0 H = 1 ∧ g.toRationalMap.dynamicalDegree k 1 1 H = n := by
  have hd : topologicalKrullDim (projectiveLine k) ≤ (1 : ℕ) := by
    exact_mod_cast (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one.le
  have hpos : 0 < formalEulerIntersectionForm k fun _ : Fin 1 ↦
      Finsupp.single (projectiveLine.twistingSheafClass k 1) (1 : ℝ) := by
    rw [formalEulerIntersectionForm_single, eulerIntersectionNumber_twistingSheafClass_one]
    simp
  have h {j : ℕ} (hj : j ≤ 1) :=
    RationalMap.dynamicalDegree_toRationalMap_of_baseChange_eq_smul k hd hj g
      (baseChange_formalToRealPicard_single_of_pullback_eq_pow hg) n.cast_nonneg hpos
  exact ⟨(h zero_le_one).trans (pow_zero _), (h le_rfl).trans (pow_one _)⟩

end ProjectiveLine

/-! ### Two isotropic classes meeting once -/

section Surface

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] {a b : LineBundleClass X}

/-- The self-intersection of `s a + t b` is `2 s t`. -/
theorem formalEulerIntersectionForm_eq_two_mul (haa : eulerIntersectionNumber k ![a, a] = 0)
    (hbb : eulerIntersectionNumber k ![b, b] = 0) (hab : eulerIntersectionNumber k ![a, b] = 1)
    (s t : ℝ) :
    formalEulerIntersectionForm k (fun _ : Fin 2 ↦ .single a s + .single b t) = 2 * s * t := by
  simp [formalEulerIntersectionForm_single_add_single, haa, hbb, hab]

variable [IsReduced X] [X.IsSeparated] (haa : eulerIntersectionNumber k ![a, a] = 0)
  (hbb : eulerIntersectionNumber k ![b, b] = 0) (hab : eulerIntersectionNumber k ![a, b] = 1)

include haa hbb hab

/-- `deg_1(id) = 2` for the class `a + b`. -/
example :
    (RationalMap.id X).mixedDegree k (.single a 1 + .single b 1) (.single a 1 + .single b 1) 1 1 =
      2 := by
  rw [RationalMap.mixedDegree_id_self k (d := 2) rfl,
    formalEulerIntersectionForm_eq_two_mul k haa hbb hab]
  norm_num

/-- `deg_1(id) = 2 √2` for the class `√2 a + b`: mixed degrees of real classes can be irrational. -/
example :
    (RationalMap.id X).mixedDegree k (.single a √2 + .single b 1) (.single a √2 + .single b 1) 1 1 =
      2 * √2 := by
  rw [RationalMap.mixedDegree_id_self k (d := 2) rfl,
    formalEulerIntersectionForm_eq_two_mul k haa hbb hab, mul_one]

/-- `λ_1(id) = 1`, computed with the class `a + b`. -/
example [IrreducibleSpace X] :
    (RationalMap.id X).dynamicalDegree k 2 1 (.single a 1 + .single b 1) = 1 :=
  RationalMap.dynamicalDegree_id k one_le_two <| by
    rw [formalEulerIntersectionForm_eq_two_mul k haa hbb hab]
    norm_num

omit hbb hab in
/-- The class `a`, with `(a²) = 0`, gives the value `0` instead of `1` for the identity. -/
example [IrreducibleSpace X] :
    (RationalMap.id X).dynamicalDegree k 2 1 (.single a 1) = 0 := by
  refine RationalMap.dynamicalDegree_id_eq_zero k one_le_two ?_
  have ha : (fun _ : Fin 2 ↦ a) = ![a, a] := by
    rw [Matrix.vec_single_eq_const, Matrix.vecCons_const]
  rw [formalEulerIntersectionForm_single, ha, haa]
  simp

end Surface

end TauCeti
