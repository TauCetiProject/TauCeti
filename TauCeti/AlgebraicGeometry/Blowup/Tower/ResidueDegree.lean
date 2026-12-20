/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# Residue degrees of the centres in a regular point blow-up tower

`centreResidueDegree` records the degree of the residue field of each centre over the base
field, with value zero for an infinite extension. The lemmas `centreResidueDegree_snoc_castSucc`
and `centreResidueDegree_snoc_last` describe the old and new entries after one blowup.
Over an algebraically closed field, `centreResidueDegree_eq_one_of_isAlgClosed` gives degree
one. These degrees weight the exceptional diagonal in `classIntersectionNumber_picardHom`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ}

namespace IsRegularPointTower

/-- The residue degree `[κ(pᵢ) : k]` of the `i`-th centre of a regular point tower over a
field `k`, with value zero for an infinite residue-field extension. -/
noncomputable def centreResidueDegree (k : Type u) [Field k] [X.Over (Spec (.of k))] :
    {n : ℕ} → {Y : Scheme.{u}} → {T : BlowupTower X n Y} → IsRegularPointTower X T → Fin n → ℕ
  | _, _, .nil, _ => Fin.elim0
  | _, _, .snoc T _, hT =>
    let h := snoc_iff.mp hT
    Fin.snoc (centreResidueDegree k h.1)
      ((T.toBase ≫ X ↘ Spec (.of k)).residueDegree h.2.choose)

/-- On a `snoc` regular point tower, earlier centre residue degrees come from the prefix tower. -/
@[simp]
theorem centreResidueDegree_snoc_castSucc (k : Type u) [Field k] [X.Over (Spec (.of k))]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) {p : Y} (hp : IsClosed ({p} : Set Y))
    (hreg : IsRegularLocalRing (Y.presheaf.stalk p))
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) (i : Fin n) :
    (hT.snoc p hp hreg hdim).centreResidueDegree k i.castSucc = hT.centreResidueDegree k i :=
  Fin.snoc_castSucc _ _ i

/-- On a `snoc` regular point tower, the last centre residue degree is the residue degree of
the final blown-up closed point over `k`, with value zero for an infinite residue-field
extension. -/
@[simp]
theorem centreResidueDegree_snoc_last (k : Type u) [Field k] [X.Over (Spec (.of k))]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) {p : Y} (hp : IsClosed ({p} : Set Y))
    (hreg : IsRegularLocalRing (Y.presheaf.stalk p))
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) :
    (hT.snoc p hp hreg hdim).centreResidueDegree k (Fin.last n) =
      (T.toBase ≫ X ↘ Spec (.of k)).residueDegree p := by
  dsimp only [centreResidueDegree]; rw [Fin.snoc_last]
  have hspec := (snoc_iff.mp (hT.snoc p hp hreg hdim)).2.choose_spec
  rw [vanishingIdeal_closure_singleton_inj.mp hspec.2.2.2.symm]

/-- Rationality of all centres implies rationality on the prefix and at the final point. -/
theorem centreResidueDegree_eq_one_of_snoc (k : Type u) [Field k] [X.Over (Spec (.of k))]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) {p : Y} (hp : IsClosed ({p} : Set Y))
    (hreg : IsRegularLocalRing (Y.presheaf.stalk p))
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2)
    (hdeg : ∀ i, (hT.snoc p hp hreg hdim).centreResidueDegree k i = 1) :
    (∀ i, hT.centreResidueDegree k i = 1) ∧ (T.toBase ≫ X ↘ Spec (.of k)).residueDegree p = 1 := by
  constructor
  · intro i
    rw [← centreResidueDegree_snoc_castSucc k hT hp hreg hdim i]
    exact hdeg _
  · rw [← centreResidueDegree_snoc_last k hT hp hreg hdim]
    exact hdeg _

/-- Over an algebraically closed field, every centre on a scheme locally of finite type has
residue degree one. -/
theorem centreResidueDegree_eq_one_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) (i : Fin n) :
    hT.centreResidueDegree k i = 1 := by
  induction hT with
  | nil => exact Fin.elim0 i
  | @snoc n Y T hT p hp hreg hdim ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [centreResidueDegree_snoc_last k hT hp hreg hdim]
      have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
      have : LocallyOfFiniteType (T.toBase ≫ X ↘ Spec (.of k)) := inferInstance
      exact (T.toBase ≫ X ↘ Spec (.of k)).residueDegree_eq_one_of_isClosed hp
    · rw [centreResidueDegree_snoc_castSucc k hT hp hreg hdim j]; exact ih j

end IsRegularPointTower

end TauCeti.AlgebraicGeometry.BlowupTower
