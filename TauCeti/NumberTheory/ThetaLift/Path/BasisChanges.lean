/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Admissible basis changes on two halves of a theta-lift path

The nodes of each half are indexed by `Option ι`, with `none` the common diagonal position
and `some i` the other positions, including the outer end of a nonempty half. At the diagonal,
the enlarged space has the smaller space as a coordinate summand. Its basis change must be
the smaller basis change extended by the identity. At the other positions one prescribes
independent subgroups: for instance the trivial group at a principal-level end and the full
group at an unconstrained interior node.

This describes the admissible families in `New.Data.IsPathDatum` in
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/PathData.lean`][short-proof]. The product
formula for their order counts the common diagonal change only once.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/PathData.lean
-/

public section

open Matrix

namespace TauCeti.ThetaLift

variable {R : Type*} [Ring R] {ι : Type*} {r : Bool × Option ι → ℕ}
  (e : Fin (r (false, none)) ↪ Fin (r (true, none)))
  (H : Subgroup (GL (Fin (r (false, none))) R))
  (K : ∀ v : Bool × ι, Subgroup (GL (Fin (r (v.1, some v.2))) R))

/-- The subgroup of admissible basis changes of the two halves, with the smaller diagonal
restricted to `H` and nondiagonal nodes restricted independently by `K`. -/
def admissiblePathBasisChanges : Subgroup (∀ v : Bool × Option ι, GL (Fin (r v)) R) :=
  let base := Pi.evalMonoidHom (fun v ↦ GL (Fin (r v)) R) (false, none)
  let enlarged := Pi.evalMonoidHom (fun v ↦ GL (Fin (r v)) R) (true, none)
  let other := MonoidHom.pi fun v : Bool × ι ↦
    Pi.evalMonoidHom (fun v ↦ GL (Fin (r v)) R) (v.1, some v.2)
  H.comap base ⊓ (enlarged.eqLocus ((e.extendGL R).comp base) ⊓
    (Subgroup.pi Set.univ K).comap other)

/-- Admissibility is precisely the level conditions at the free nodes and the diagonal
compatibility. There is no independent level datum on the enlarged diagonal. -/
@[simp] theorem mem_admissiblePathBasisChanges_iff
    {g : ∀ v : Bool × Option ι, GL (Fin (r v)) R} :
    g ∈ admissiblePathBasisChanges e H K ↔
      g (false, none) ∈ H ∧ g (true, none) = e.extendGL R (g (false, none)) ∧
        ∀ v : Bool × ι, g (v.1, some v.2) ∈ K v := by
  have heq :
      g ∈ (Pi.evalMonoidHom (fun v ↦ GL (Fin (r v)) R) (true, none)).eqLocus
        ((e.extendGL R).comp (Pi.evalMonoidHom (fun v ↦ GL (Fin (r v)) R) (false, none))) ↔
      g (true, none) = e.extendGL R (g (false, none)) := Iff.rfl
  simp only [admissiblePathBasisChanges, Subgroup.mem_inf, Subgroup.mem_comap, heq,
    Pi.evalMonoidHom_apply, Subgroup.mem_pi, Set.mem_univ, MonoidHom.pi_apply, true_implies]

/-- Read off the independent basis changes: the smaller diagonal and the other positions
of the two halves. The inverse extends the smaller diagonal change by the identity. -/
def admissiblePathBasisChangesEquiv :
    admissiblePathBasisChanges e H K ≃* H × (∀ v, K v) where
  toFun g :=
    let h := (mem_admissiblePathBasisChanges_iff e H K).mp g.property
    ⟨⟨g.val (false, none), h.1⟩, fun v ↦ ⟨g.val (v.1, some v.2), h.2.2 v⟩⟩
  invFun x := by
    let g : ∀ v : Bool × Option ι, GL (Fin (r v)) R := fun ⟨b, i⟩ ↦
      match i with
      | some j => x.2 (b, j)
      | none => match b with
        | false => x.1
        | true => e.extendGL R x.1
    exact ⟨g, (mem_admissiblePathBasisChanges_iff e H K).mpr
      ⟨x.1.property, rfl, fun v ↦ (x.2 v).property⟩⟩
  left_inv g := by
    apply Subtype.ext
    funext ⟨b, i⟩
    cases i with
    | some i => rfl
    | none =>
      cases b
      · rfl
      · exact ((mem_admissiblePathBasisChanges_iff e H K).mp g.property).2.1.symm
  right_inv := fun _ ↦ rfl
  map_mul' := fun _ _ ↦ rfl

/-- The first coordinate of the equivalence reads the smaller diagonal node. -/
@[simp] theorem coe_admissiblePathBasisChangesEquiv_fst (g : admissiblePathBasisChanges e H K) :
    ((admissiblePathBasisChangesEquiv e H K g).1 : GL (Fin (r (false, none))) R) =
      g.val (false, none) := (rfl)

/-- The other coordinates of the equivalence read the nondiagonal nodes of both halves. -/
@[simp] theorem coe_admissiblePathBasisChangesEquiv_snd (g : admissiblePathBasisChanges e H K)
    (v : Bool × ι) : ((admissiblePathBasisChangesEquiv e H K g).2 v :
      GL (Fin (r (v.1, some v.2))) R) = g.val (v.1, some v.2) := (rfl)

/-- Assembling a basis-change family fills the enlarged diagonal by identity extension. -/
@[simp] theorem admissiblePathBasisChangesEquiv_symm_apply_extension (x : H × (∀ v, K v)) :
    ((admissiblePathBasisChangesEquiv e H K).symm x).val (true, none) =
      e.extendGL R x.1 := (rfl)

/-- Assembling a basis-change family retains the prescribed smaller diagonal change. -/
@[simp] theorem admissiblePathBasisChangesEquiv_symm_apply_base (x : H × (∀ v, K v)) :
    ((admissiblePathBasisChangesEquiv e H K).symm x).val (false, none) = x.1.val := (rfl)

/-- Assembling a basis-change family retains each prescribed nondiagonal change. -/
@[simp] theorem admissiblePathBasisChangesEquiv_symm_apply_some (x : H × (∀ v, K v))
    (b : Bool) (i : ι) : ((admissiblePathBasisChangesEquiv e H K).symm x).val (b, some i) =
      (x.2 (b, i)).val := (rfl)

/-- The order of the admissible group is the product of the orders at the independent nodes.
In particular the enlarged diagonal contributes no second factor. -/
theorem natCard_admissiblePathBasisChanges [Fintype ι] :
    Nat.card (admissiblePathBasisChanges e H K) =
      Nat.card H * ∏ v : Bool × ι, Nat.card (K v) := by
  rw [Nat.card_congr (admissiblePathBasisChangesEquiv e H K).toEquiv,
    Nat.card_prod, Nat.card_pi]

end TauCeti.ThetaLift
