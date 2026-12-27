/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Basic
import TauCeti.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Perm.Basic

/-!
# Rerooting combinatorial maps

How many rooted maps have a root face of a given degree? A face of degree `b` supplies
`b` possible roots, even if its boundary visits a vertex several times.

* `TauCeti.CombinatorialMap.natCard_rootedClass_and_of_forall_card_eq` counts rooted classes
  with an eligible root in a relabelling-invariant family of connected maps. Eligibility
  must be invariant under relabelling, and each map must have the same number of eligible darts.
* `TauCeti.CombinatorialMap.natCard_rootedClass_rootFaceDegree` applies this to families
  with a prescribed number of faces of one degree.
* `TauCeti.CombinatorialMap.natCard_rootedClass_innerFaceDegrees` counts disks by adding
  the outer face to the prescribed inner face counts.

The counting takes place on labelled maps, where swapping two darts moves one root to the
other. Rooted rigidity, via `TauCeti.CombinatorialMap.natCard_rootedClass_mul`, then removes
the labellings. No assumption on the genus is needed.
-/

public section

open Equiv

namespace TauCeti.CombinatorialMap

variable {D : Type*} {P : CombinatorialMap D → Prop}

/-- If each map in a relabelling-invariant family of connected maps has `k` eligible darts,
the fraction of rooted classes with an eligible root is `k / |D|`. The identity is stated
without division to include the empty family. Eligibility need only be
preserved by simultaneous relabelling of a map in the family and its dart. -/
theorem natCard_rootedClass_and_of_forall_card_eq [Finite D] (r : D)
    (hconn : ∀ M, P M → M.IsConnected) (hP : ∀ M (τ : Perm D), P M → P (τ • M))
    (Q : CombinatorialMap D → D → Prop)
    (hQ : ∀ M (τ : Perm D) d, P M → Q M d → Q (τ • M) (τ d))
    {k : ℕ} (hk : ∀ M, P M → Nat.card {d // Q M d} = k) :
    Nat.card D * Nat.card (RootedClass (fun M ↦ P M ∧ Q M r) r) =
      k * Nat.card (RootedClass P r) := by
  classical
  have hfix : ∀ M (τ : Perm D), τ r = r → P M ∧ Q M r → P (τ • M) ∧ Q (τ • M) r := by
    rintro M τ hr ⟨h, hd⟩
    exact ⟨hP M τ h, hr ▸ hQ M τ r h hd⟩
  let e : D × {M // P M ∧ Q M r} ≃ Σ M : {M // P M}, {d // Q M.val d} :=
    { toFun := fun ⟨d, M⟩ ↦
        ⟨⟨swap r d • M.val, hP _ _ M.property.1⟩,
          d, by simpa only [swap_apply_left] using hQ _ (swap r d) r M.property.1 M.property.2⟩
      invFun := fun ⟨M, d⟩ ↦
        ⟨d.val, swap r d.val • M.val, hP _ _ M.property,
          by simpa only [swap_apply_right] using hQ _ (swap r d.val) d.val M.property d.property⟩
      left_inv := fun _ ↦ Prod.ext rfl (Subtype.ext (swap_smul_self_smul _ _ _))
      right_inv := fun _ ↦ Sigma.subtype_ext (Subtype.ext (swap_smul_self_smul _ _ _)) rfl }
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (Nat.card D - 1))
  rw [mul_assoc, mul_assoc k]
  calc
    _ = Nat.card (D × {M // P M ∧ Q M r}) := by
      rw [Nat.card_prod, natCard_rootedClass_mul (fun M h ↦ hconn M h.1) hfix]
    _ = Nat.card (Σ M : {M // P M}, {d // Q M.val d}) := Nat.card_congr e
    _ = k * Nat.card {M // P M} :=
      Nat.card_sigma_of_forall_card_eq fun M ↦ hk M.val M.property
    _ = _ := by rw [natCard_rootedClass_mul hconn (fun M τ _ ↦ hP M τ)]

/-- Rerooting by face degree. In a relabelling-invariant family of connected maps with
`c` faces of degree `b` each, the number of rooted classes whose root face has degree
`b`, multiplied by the number of darts, equals `b * c` times the total number of rooted classes. -/
theorem natCard_rootedClass_rootFaceDegree [Finite D] (r : D)
    (hconn : ∀ M, P M → M.IsConnected) (hP : ∀ M (τ : Perm D), P M → P (τ • M))
    {b c : ℕ} (hcount : ∀ M, P M → Nat.card {f : M.Face // M.faceDegree f.out = b} = c) :
    Nat.card D * Nat.card (RootedClass (fun M ↦ P M ∧ M.faceDegree r = b) r) =
      b * c * Nat.card (RootedClass P r) := by
  refine natCard_rootedClass_and_of_forall_card_eq r hconn hP (fun M d ↦ M.faceDegree d = b)
    (fun M τ d _ hd ↦ by simpa using hd) ?_
  intro M hM
  have hdeg (d : D) : M.faceDegree d = b ↔ M.faceDegree (M.faceOf d).out = b := by
    rw [faceDegree_out_faceOf]
  rw [← hcount M hM, ← Nat.card_congr (sigmaSubtypeFiberEquivSubtype M.faceOf
    (q := fun f ↦ M.faceDegree f.out = b) hdeg)]
  apply Nat.card_sigma_of_forall_card_eq
  intro f
  have hf := M.ncard_preimage_faceOf f.val.out
  rw [M.faceOf_out, f.property, ← Nat.card_coe_set_eq] at hf
  -- The preimage of a singleton has membership predicate `M.faceOf d = f.val`.
  exact hf

/-- In a relabelling-invariant family of connected maps, the number of rooted classes
with root face of degree `b` and `n j` other faces of each degree `j`, multiplied by the number
of darts, equals `b * (n b + 1)` times the number of rooted classes with `n j` faces of each
degree `j` plus one extra face of degree `b`. For planar disks take `P` to be `IsPlanar`.
The boundary need not be simple. -/
theorem natCard_rootedClass_innerFaceDegrees [Finite D] (r : D)
    (hconn : ∀ M, P M → M.IsConnected) (hP : ∀ M (τ : Perm D), P M → P (τ • M))
    (b : ℕ) (n : ℕ → ℕ) :
    Nat.card D * Nat.card (RootedClass (fun M ↦ P M ∧ M.faceDegree r = b ∧
      ∀ j, Nat.card {f : M.Face // M.faceDegree f.out = j ∧ f ≠ M.faceOf r} = n j) r) =
    b * (n b + 1) * Nat.card (RootedClass (fun M ↦ P M ∧
      ∀ j, Nat.card {f : M.Face // M.faceDegree f.out = j} =
        n j + if b = j then 1 else 0) r) := by
  let R := fun M : CombinatorialMap D ↦ P M ∧
    ∀ j, Nat.card {f : M.Face // M.faceDegree f.out = j} = n j + if b = j then 1 else 0
  have heq : (fun M ↦ P M ∧ M.faceDegree r = b ∧
      ∀ j, Nat.card {f : M.Face // M.faceDegree f.out = j ∧ f ≠ M.faceOf r} = n j) =
      fun M ↦ R M ∧ M.faceDegree r = b := by
    funext M
    by_cases h : M.faceDegree r = b <;> simp [R, h, M.natCard_faceDegree_eq_inner_add r]
  rw [heq]
  refine natCard_rootedClass_rootFaceDegree (P := R) r (fun M h ↦ hconn M h.1) ?_
    (fun M h ↦ by simpa using h.2 b)
  intro M τ h
  refine ⟨hP _ _ h.1, fun j ↦ ?_⟩
  rw [natCard_faceDegree_smul, h.2 j]

end TauCeti.CombinatorialMap
