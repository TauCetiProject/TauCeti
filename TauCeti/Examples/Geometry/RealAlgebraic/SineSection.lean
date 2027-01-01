/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components

/-!
# A delineation with a non-semialgebraic section

The one-member family `X - sin y` over the base `ℝ` has a delineation whose single section is
the graph `t = sin y`, of multiplicity `1`. This section meets the line `t = 0` in the infinite
discrete set `y ∈ πℤ`, and a semialgebraic subset of `ℝ` has only finitely many connected
components. So the section is not semialgebraic, although the base `ℝ` is.

The cells of a delineation are semialgebraic over a semialgebraic base when the family is given
by polynomials in the base point (`TauCeti.Delineation.isSemialgebraicStack`). This example shows
that for a family whose coefficients are merely continuous in the base point, they need not be.

## Main declarations

* `TauCeti.sineExampleDelineation`: the delineation of `X - sin y` over `ℝ`, written as the subset
  `Set.univ` of `Fin 1 → ℝ`.
* `TauCeti.setOf_cons_zero_mem_image_cylinder_sectionSet_sineExampleDelineation`: its section meets
  the line `t = 0` in `y ∈ πℤ`.
* `TauCeti.not_isSemialgebraic_image_cylinder_sectionSet_sineExampleDelineation`: its section is
  not semialgebraic.
-/

public section

open Polynomial Set

namespace TauCeti

/-- The one-member family `X - sin y` over the base `ℝ`, written as the subset `Set.univ` of
`Fin 1 → ℝ`. -/
noncomputable def sineExampleFamily (_ : Unit) (y : (univ : Set (Fin 1 → ℝ))) : ℝ[X] :=
  X - C (Real.sin (y.val 0))

/-- The single member of the family is `X - sin y`. -/
theorem sineExampleFamily_def (k : Unit) (y : (univ : Set (Fin 1 → ℝ))) :
    sineExampleFamily k y = X - C (Real.sin (y.val 0)) :=
  (rfl)

private theorem sign_eval_sineExampleFamily (k : Unit) (y : (univ : Set (Fin 1 → ℝ))) (t : ℝ) :
    SignType.sign ((sineExampleFamily k y).eval t) = SignType.sign (t - Real.sin (y.val 0)) := by
  rw [sineExampleFamily_def, eval_sub, eval_X, eval_C]

/-- The delineation of `X - sin y` over `ℝ`: a single section `t = sin y`, of multiplicity `1`. -/
noncomputable def sineExampleDelineation : Delineation sineExampleFamily where
  count := 1
  root _ y := Real.sin (y.val 0)
  continuous_root _ :=
    Real.continuous_sin.comp ((continuous_apply 0).comp continuous_subtypeVal)
  strictMono_root _ := Subsingleton.strictMono _
  multiplicity _ _ := 1
  rootMultiplicity_root _ _ _ := by
    classical
    rw [sineExampleFamily_def, rootMultiplicity_X_sub_C_self]
  exists_root_eq k y _ t ht := ⟨0, by
    rw [sineExampleFamily_def, IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at ht
    exact ht.symm⟩
  exists_multiplicity_pos _ := ⟨(), one_pos⟩
  eq_zero_or_ne_zero k := .inr fun y ↦ by rw [sineExampleFamily_def]; exact X_sub_C_ne_zero _
  natDegree_eq k y y' := by rw [sineExampleFamily_def, sineExampleFamily_def, natDegree_X_sub_C,
    natDegree_X_sub_C]
  signInvariant_sectionSet k _ := signInvariant_def.2 fun z hz w hw ↦ by
    rw [sign_eval_sineExampleFamily, sign_eval_sineExampleFamily, ← mem_sectionSet.1 hz,
      ← mem_sectionSet.1 hw, sub_self, sub_self]
  signInvariant_sectorSet k j := signInvariant_def.2 fun z hz w hw ↦ by
    rw [sign_eval_sineExampleFamily, sign_eval_sineExampleFamily]
    fin_cases j
    · have hz' := (mem_sectorSet.1 hz).2 0 (Fin.zero_le _)
      have hw' := (mem_sectorSet.1 hw).2 0 (Fin.zero_le _)
      rw [sign_neg (sub_neg.2 hz'), sign_neg (sub_neg.2 hw')]
    · have hz' := (mem_sectorSet.1 hz).1 0 (Fin.castSucc_lt_last 0)
      have hw' := (mem_sectorSet.1 hw).1 0 (Fin.castSucc_lt_last 0)
      rw [sign_pos (sub_pos.2 hz'), sign_pos (sub_pos.2 hw')]

/-- The stack of `X - sin y` has a single section. -/
theorem sineExampleDelineation_count : sineExampleDelineation.count = 1 :=
  (rfl)

/-- The single section of the stack of `X - sin y` is `t = sin y`. -/
theorem sineExampleDelineation_root (i : Fin sineExampleDelineation.count)
    (y : (univ : Set (Fin 1 → ℝ))) : sineExampleDelineation.root i y = Real.sin (y.val 0) :=
  (rfl)

/-- The single section of the stack of `X - sin y` is a simple root. -/
theorem sineExampleDelineation_multiplicity (k : Unit) (i : Fin sineExampleDelineation.count) :
    sineExampleDelineation.multiplicity k i = 1 :=
  (rfl)

/-- The section `t = sin y` meets the line `t = 0` in the set `y ∈ πℤ`. -/
theorem setOf_cons_zero_mem_image_cylinder_sectionSet_sineExampleDelineation
    (i : Fin sineExampleDelineation.count) :
    {y : Fin 1 → ℝ | Fin.cons 0 y ∈ cylinder univ '' sectionSet sineExampleDelineation.root i} =
      {y | ∃ n : ℤ, n * Real.pi = y 0} := by
  ext y
  simp only [mem_ofPred_eq, mem_image_cylinder, mem_sectionSet, sineExampleDelineation_root,
    Fin.tail_cons, Fin.cons_zero, mem_univ, exists_true_left, Real.sin_eq_zero_iff]

/-- **A non-semialgebraic section over a semialgebraic base.** The section `t = sin y` of the
delineation of `X - sin y` over `ℝ` is not semialgebraic in `ℝ²`, although the base `ℝ` is
(`TauCeti.isSemialgebraic_univ`). -/
theorem not_isSemialgebraic_image_cylinder_sectionSet_sineExampleDelineation
    (i : Fin sineExampleDelineation.count) :
    ¬ IsSemialgebraic (cylinder univ '' sectionSet sineExampleDelineation.root i) := by
  intro hE
  have hZ := hE.preimage_cons_left 0
  rw [setOf_cons_zero_mem_image_cylinder_sectionSet_sineExampleDelineation] at hZ
  set Z : Set (Fin 1 → ℝ) := {y | ∃ n : ℤ, n * Real.pi = y 0}
  let f : ℤ → Fin 1 → ℝ := fun n _ ↦ n * Real.pi
  have hf : Function.Injective f := fun m n h ↦ by
    simpa [f, Real.pi_ne_zero] using congrFun h 0
  have hZf : Z = range f := by
    ext y
    simp only [Z, f, mem_ofPred_eq, mem_range]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, funext fun j ↦ by rw [Subsingleton.elim j 0, hn]⟩,
      fun ⟨n, hn⟩ ↦ ⟨n, congrFun hn 0⟩⟩
  -- `Z` is countable, so its connected components are points; there are finitely many of them
  have hdisc := (hZf ▸ countable_range f : Z.Countable).isTotallyDisconnected
  have hinj : InjOn (connectedComponentIn Z) Z := fun y hy y' hy' h ↦
    hdisc _ (connectedComponentIn_subset Z y) isPreconnected_connectedComponentIn
      (mem_connectedComponentIn hy) (h ▸ mem_connectedComponentIn hy')
  exact (hZf ▸ infinite_range_of_injective hf : Z.Infinite)
    (hZ.finite_image_connectedComponentIn.of_finite_image hinj)

end TauCeti
