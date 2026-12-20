/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocallyFinite

/-!
# Examples of locally finite combinatorial maps

Concrete examples illustrating simple and infinite faces of `TauCeti.LocallyFiniteMap`:

* `TauCeti.Examples.CombinatorialMap.loopMap`: the single-edge loop map on two darts, whose face of
  dart `0` is simple of degree `1` (`isSimpleFace_loopMap`).
* `TauCeti.Examples.CombinatorialMap.lineMap`: the bi-infinite line map on `ℤ`, which has no simple
  faces (`not_isSimpleFace_lineMap`) and two distinct infinite face orbits
  (`not_sameCycle_lineMap_facePerm`).
-/

open Equiv Function

noncomputable section

public section

namespace TauCeti.Examples.CombinatorialMap

/-- The single-edge loop map on two darts (`σ = α = swap 0 1`), with one vertex and two simple
faces of degree `1`. -/
def loopMap : LocallyFiniteMap (Fin 2) where
  σ := swap 0 1
  α := swap 0 1
  α_involutive := fun d ↦ swap_apply_self 0 1 d
  α_free := by decide
  σ_periodic d := ⟨2, by decide, by rw [pow_two, Perm.mul_apply, swap_apply_self]⟩

/-- The face of dart `0` in `loopMap` is simple of degree `1`. -/
theorem isSimpleFace_loopMap : loopMap.IsSimpleFace 0 1 := by
  have hφ : loopMap.facePerm = 1 := by
    ext d
    simp [TauCeti.CombinatorialMap.facePerm_apply, loopMap]
  rw [LocallyFiniteMap.isSimpleFace_iff]
  refine ⟨by decide, ?_, fun i j hi hj _ ↦ by omega⟩
  rw [TauCeti.CombinatorialMap.faceDegree_def, hφ]
  exact minimalPeriod_id

/-- The bi-infinite line map on `ℤ` with darts `ℤ × Bool`: each vertex `k` has a rightward dart
`(k, true)` and a leftward dart `(k, false)` swapped by `σ`, and `α` pairs `(k, true)` with
`(k + 1, false)`. Its face permutation shifts `(k, true) ↦ (k + 1, true)` and
`(k, false) ↦ (k - 1, false)`, giving two infinite faces. -/
def lineMap : LocallyFiniteMap (ℤ × Bool) where
  σ := Function.Involutive.toPerm (fun p : ℤ × Bool ↦ (p.1, !p.2))
    (by rintro ⟨k, b⟩; cases b <;> simp)
  α := Function.Involutive.toPerm
    (fun p : ℤ × Bool ↦ if p.2 then (p.1 + 1, false) else (p.1 - 1, true))
    (by rintro ⟨k, b⟩; cases b <;> simp)
  α_involutive := fun ⟨k, b⟩ ↦ by cases b <;> simp [Function.Involutive.toPerm]
  α_free := fun ⟨k, b⟩ ↦ by cases b <;> simp [Function.Involutive.toPerm]
  σ_periodic d := ⟨2, by decide, by
    rw [pow_two, Perm.mul_apply]
    rcases d with ⟨k, b⟩
    cases b <;> simp [Function.Involutive.toPerm]⟩

/-- No face of `lineMap` is simple (no positive power of `facePerm` fixes any dart). -/
theorem not_isSimpleFace_lineMap (d : ℤ × Bool) (p : ℕ) : ¬ lineMap.IsSimpleFace d p := by
  have hpow : ∀ k : ℕ, (lineMap.facePerm ^ k) d =
      (if d.2 then d.1 + k else d.1 - k, d.2) := by
    intro k
    induction k with
    | zero => rcases d with ⟨n, b⟩; cases b <;> simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      rcases d with ⟨n, b⟩
      cases b <;> simp only [TauCeti.CombinatorialMap.facePerm_apply, lineMap,
        Function.Involutive.toPerm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, Bool.not_false, Prod.mk.injEq, and_true] <;> omega
  rw [LocallyFiniteMap.isSimpleFace_iff]
  rintro ⟨hp, hdp, _⟩
  have hfix : (lineMap.facePerm ^ p) d = d := by
    rw [← hdp, TauCeti.CombinatorialMap.faceDegree_def, Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  rw [hpow] at hfix
  rcases d with ⟨n, b⟩
  cases b <;> simp at hfix <;> omega

/-- The two face orbits `(0, true)` and `(0, false)` of `lineMap` are distinct. -/
theorem not_sameCycle_lineMap_facePerm :
    ¬ lineMap.facePerm.SameCycle (0, true) (0, false) := by
  have hdir : ∀ (z : ℤ) (p : ℤ × Bool), ((lineMap.facePerm ^ z) p).2 = p.2 := by
    have h1 : ∀ p : ℤ × Bool, (lineMap.facePerm p).2 = p.2 := fun ⟨k, b⟩ ↦ by
      cases b <;> simp [TauCeti.CombinatorialMap.facePerm_apply, lineMap,
        Function.Involutive.toPerm]
    have hinv : ∀ p : ℤ × Bool, (lineMap.facePerm⁻¹ p).2 = p.2 := fun p ↦ by
      simpa using (h1 (lineMap.facePerm⁻¹ p)).symm
    intro z
    induction z using Int.induction_on with
    | zero => intro p; rfl
    | succ n ih => intro p; rw [zpow_add_one, Perm.mul_apply, ih, h1]
    | pred n ih => intro p; rw [zpow_sub_one, Perm.mul_apply, ih, hinv]
  rintro ⟨z, hz⟩
  have := congrArg Prod.snd hz
  rw [hdir z] at this
  exact Bool.noConfusion this

end TauCeti.Examples.CombinatorialMap
