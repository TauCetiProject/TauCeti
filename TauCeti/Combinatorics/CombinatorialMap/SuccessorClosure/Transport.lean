/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Relabelling
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Closure

/-!
# The successor closure under a renaming of the darts

Let `T` be a combinatorial map on a type `D` of darts, and let `e : D ≃ D'` be a bijection. The map
`TauCeti.CombinatorialMap.transport` of `T` along `e` is the map `T` with the dart `d` renamed to
`e d`. Let `ℓ` be labels and `A` a set of active darts on `D'`, and give the darts of `T` the labels
`ℓ ∘ e` and the active set `e ⁻¹' A`. Then `e` carries successors to successors, and the closed map
of `T` to the closed map of its transport.

## Main statements

* `TauCeti.CombinatorialMap.closureSucc_transport`: the successor of `e d` is the image under `e` of
  the successor of `d`.
* `TauCeti.CombinatorialMap.closureRotation_transport`,
  `TauCeti.CombinatorialMap.closureMap_transport`: the closure rotation and the closed map commute
  with transport.
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D D' : Type*} (T : CombinatorialMap D) (e : D ≃ D') (ℓ : D' → ℤ) (A : Set D')

/-- **Successors are carried to successors.** In the transport of `T` along `e`, the successor of
`e d` is the image under `e` of the successor of `d` in `T`, for the labels and the active darts
read through `e`. Either both exist or neither does. -/
theorem closureSucc_transport (d : D) :
    (T.transport e).closureSucc ℓ A (e d) = (T.closureSucc (ℓ ∘ e) (e ⁻¹' A) d).map e := by
  rw [closureSucc_def, closureSucc_def, (T.semiconj_facePerm_transport e).nextVisit_apply]
  simp only [preimage, mem_ofPred_eq, comp_apply]

variable {ℓ A}

/-- The closure corner set of `e j` in the transport is the image of that of `j`. -/
private theorem preimage_closureCornerSet_transport (j : D) :
    e ⁻¹' (T.transport e).closureCornerSet ℓ A (e j) =
      T.closureCornerSet (ℓ ∘ e) (e ⁻¹' A) j := by
  ext i
  simp [closureSucc_transport]

/-- The inverse face permutations of a map and of its transport are conjugate under `e`. -/
private theorem semiconj_facePerm_symm_transport :
    Semiconj e T.facePerm.symm (T.transport e).facePerm.symm :=
  (T.semiconj_facePerm_transport e).inverses_right T.facePerm.rightInverse_symm
    (T.transport e).facePerm.leftInverse_symm

/-- Transport carries the first returns to the closure corner set of `j` to the first returns to the
closure corner set of `e j`. -/
private theorem inducedMap_closureCornerSet_transport (j x : D) :
    inducedMap (T.transport e).facePerm.symm ((T.transport e).closureCornerSet ℓ A (e j)) (e x) =
      e (inducedMap T.facePerm.symm (T.closureCornerSet (ℓ ∘ e) (e ⁻¹' A) j) x) := by
  rw [← preimage_closureCornerSet_transport]
  exact ((semiconj_facePerm_symm_transport T e).semiconj_inducedMap _ x).symm

/-- Transport carries the closure target of a position `x` of the closure corner set of `j` to the
closure target of the position `e x`. -/
private theorem closureTarget_transport {j : D} (hj : e j ∈ A)
    (x : T.closureCornerSet (ℓ ∘ e) (e ⁻¹' A) j)
    (hx : e x ∈ (T.transport e).closureCornerSet ℓ A (e j)) :
    (T.transport e).closureTarget ℓ A (e j) hj ⟨e x, hx⟩ =
      (T.closureTarget (ℓ ∘ e) (e ⁻¹' A) j hj x).map (e.subtypeEquiv fun _ ↦ Iff.rfl) id := by
  have hret := inducedMap_closureCornerSet_transport T e (ℓ := ℓ) (A := A) j x
  by_cases hy : inducedMap T.facePerm.symm (T.closureCornerSet (ℓ ∘ e) (e ⁻¹' A) j) x = j
  · rw [closureTarget_of_eq T _ _ _ _ hy, closureTarget_of_eq _ _ _ _ _ (hret.trans (by rw [hy]))]
    exact Prod.ext (Subtype.ext rfl) rfl
  · rw [closureTarget_of_ne T _ _ _ _ hy,
      closureTarget_of_ne _ _ _ _ _ (by rw [hret]; exact e.injective.ne hy)]
    exact Prod.ext (Subtype.ext hret) rfl

/-- **The closure rotation commutes with transport.** The bijection `e` of the darts acts on the
darts `(d, b)` of the closure by `(e d, b)`. -/
theorem closureRotation_transport (p : (e ⁻¹' A) × Bool) :
    (T.transport e).closureRotation ℓ A (p.map (e.subtypeEquiv fun _ ↦ Iff.rfl) id) =
      (T.closureRotation (ℓ ∘ e) (e ⁻¹' A) p).map (e.subtypeEquiv fun _ ↦ Iff.rfl) id := by
  obtain ⟨d, _ | _⟩ := p
  · have hs := closureSucc_transport T e ℓ A d
    cases hj : T.closureSucc (ℓ ∘ e) (e ⁻¹' A) d with
    | some j =>
      rw [hj, Option.map_some] at hs
      rw [closureRotation_false_of_closureSucc_eq_some _ _ _ hj, ← closureTarget_transport]
      exact closureRotation_false_of_closureSucc_eq_some _ _ _ (i := ⟨e d, d.property⟩) hs
    | none =>
      rw [hj, Option.map_none] at hs
      rw [closureRotation_false_of_closureSucc_eq_none _ _ _ hj]
      refine (closureRotation_false_of_closureSucc_eq_none _ _ _
        (i := ⟨e d, d.property⟩) hs).trans ?_
      refine Prod.ext (Subtype.ext ?_) rfl
      have hS : e ⁻¹' {x | x ∈ A ∧ (T.transport e).closureSucc ℓ A x = none} =
          {x | x ∈ e ⁻¹' A ∧ T.closureSucc (ℓ ∘ e) (e ⁻¹' A) x = none} := by
        ext
        simp [closureSucc_transport]
      have h := (semiconj_facePerm_symm_transport T e).semiconj_inducedMap
        {x | x ∈ A ∧ (T.transport e).closureSucc ℓ A x = none} d
      rw [hS] at h
      exact h.symm
  · have hσ : (T.transport e).σ (e d) = e (T.σ d) := by simp
    by_cases hd : T.σ d ∈ e ⁻¹' A
    · rw [closureRotation_true_of_mem T _ _ hd,
        ← closureTarget_transport T e hd _ (self_mem_closureCornerSet _ _ _ _)]
      refine (closureRotation_true_of_mem _ _ _ (d := ⟨e d, d.property⟩)
        (by rw [hσ]; exact hd)).trans ?_
      -- The corner `σ (e d)` is `e (σ d)`.
      have key {j : D'} (hj : j ∈ A) (h : j = e (T.σ d)) :
          (T.transport e).closureTarget ℓ A j hj ⟨j, self_mem_closureCornerSet _ _ _ _⟩ =
            (T.transport e).closureTarget ℓ A (e (T.σ d)) hd
              ⟨e (T.σ d), self_mem_closureCornerSet _ _ _ _⟩ := by
        subst h
        rfl
      exact key _ hσ
    · rw [closureRotation_true_of_notMem T _ _ hd]
      exact closureRotation_true_of_notMem _ _ _ (d := ⟨e d, d.property⟩) (by rw [hσ]; exact hd)

variable {T} {T' : CombinatorialMap D'} {ℓ₀ : D → ℤ} {A₀ : Set D} {e}

/-- **The closed map commutes with transport.** Let `e` carry the map `T` with the labels `ℓ₀` and
the active darts `A₀` to the map `T'` with the labels `ℓ` and the active darts `A`. Then the
bijection that sends the dart `(d, b)` to `(e d, b)` carries the closed map of `T` to that of `T'`.
-/
theorem closureMap_transport (he : T.transport e = T') (hℓ : ∀ d, ℓ (e d) = ℓ₀ d)
    (hA : ∀ d, d ∈ A₀ ↔ e d ∈ A) (h : Bijective (T.closureRotation ℓ₀ A₀))
    (h' : Bijective (T'.closureRotation ℓ A)) :
    (T.closureMap ℓ₀ A₀ h).transport ((e.subtypeEquiv hA).prodCongr (Equiv.refl Bool)) =
      T'.closureMap ℓ A h' := by
  subst he
  obtain rfl : ℓ ∘ e = ℓ₀ := funext hℓ
  obtain rfl : e ⁻¹' A = A₀ := Set.ext fun d ↦ (hA d).symm
  refine transport_eq_iff.2 fun p ↦ ⟨?_, ?_⟩
  · rw [closureMap_σ_apply, closureMap_σ_apply]
    simpa only [prodCongr_apply, coe_refl] using (closureRotation_transport T e p).symm
  · simp

end CombinatorialMap

end TauCeti
