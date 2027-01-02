/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.MaximalContact
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Regular.Stalk

/-!
# Maximal contact along admissible blowup towers

At each stage the center is smooth and in the cosupport of the current ideal at the chosen
mark. For an admissible tower starting on a smooth scheme over a field of characteristic zero,
an everywhere stalk-order bound by the mark passes to the final controlled transform. The
iterated strict transform of a divisor of maximal contact at mark `m + 1` remains of maximal
contact at the same mark relative to the final controlled transform of a tower admissible
at that mark.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by
  blowing up the maximum strata of a local invariant*, Invent. Math. 128 (1997),
  Proposition 4.12 and Remarks 4.13.
* J. Kollár, *Lectures on Resolution of Singularities*, Annals of Math. Studies 166,
  §§3.8–3.9.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.BlowupTower

universe u

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}

/-- At each step the controlled transform is taken along a smooth center contained in
the marked cosupport. -/
inductive HasAdmissibleControlledTransform
    (f : X ⟶ Spec (.of k)) (m : ℕ) (I : X.IdealSheafData) :
    {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y → Y.IdealSheafData → Prop
  | nil : HasAdmissibleControlledTransform f m I .nil I
  | snoc {n : ℕ} {Y : Scheme.{u}} {T : BlowupTower X n Y} {J : Y.IdealSheafData}
      (hT : HasAdmissibleControlledTransform f m I T J) (P : Y.IdealSheafData)
      (hs : Smooth (P.subschemeι ≫ T.toBase ≫ f))
      (hP : (P.support : Set Y) ⊆ J.cosupport m) :
      HasAdmissibleControlledTransform f m I (.snoc T P) (P.blowupTransform J m)

omit [CharZero k] in
/-- The top of an admissible tower over a smooth scheme over a perfect field is smooth
over the ground field -/
theorem HasAdmissibleControlledTransform.smooth_toBase_comp [PerfectField k]
    {f : X ⟶ Spec (.of k)} [Smooth f] {m n : ℕ}
    {I : X.IdealSheafData} {Y : Scheme.{u}} {T : BlowupTower X n Y} {J : Y.IdealSheafData}
    (hT : HasAdmissibleControlledTransform f m I T J) : Smooth (T.toBase ≫ f) := by
  induction hT with
  | nil => simpa only [toBase_nil, Category.id_comp] using (inferInstance : Smooth f)
  | @snoc n Y T _ _ P hs _ ih =>
    have : Smooth (T.toBase ≫ f) := ih
    have : Smooth (P.subschemeι ≫ T.toBase ≫ f) := hs
    simpa only [toBase_snoc, Category.assoc] using
      P.smooth_blowupToBase_comp_of_smooth_subscheme (T.toBase ≫ f)

/-- For an admissible tower starting on a smooth scheme over a field of characteristic zero, an
everywhere stalk-order bound by the mark for the initial ideal passes to the final controlled
transform. -/
theorem HasAdmissibleControlledTransform.stalkOrder_le
    {f : X ⟶ Spec (.of k)} [Smooth f] {m n : ℕ} {I : X.IdealSheafData}
    {Y : Scheme.{u}} {T : BlowupTower X n Y} {J : Y.IdealSheafData}
    (hT : HasAdmissibleControlledTransform f m I T J) (hI : ∀ x, I.stalkOrder x ≤ m) :
    ∀ y, J.stalkOrder y ≤ m := by
  induction hT with
  | nil => exact hI
  | @snoc n Y T J hT P hs hP ih =>
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    let : P.blowup.Over (Spec (.of k)) := ⟨P.blowupToBase ≫ T.toBase ≫ f⟩
    let : P.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
    have : Smooth (T.toBase ≫ f) := hT.smooth_toBase_comp
    have : Smooth (Y ↘ Spec (.of k)) := hT.smooth_toBase_comp
    have : Smooth (P.subschemeι ≫ T.toBase ≫ f) := hs
    have : Smooth (P.blowup ↘ Spec (.of k)) :=
      P.smooth_blowupToBase_comp_of_smooth_subscheme (T.toBase ≫ f)
    have hJ := Scheme.IdealSheafData.le_pow_of_support_subset_cosupport (T.toBase ≫ f) P J m hP
    exact P.stalkOrder_le_of_comap_le_exceptional_pow_mul (K := k) J (P.blowupTransform J m) m
      (Scheme.IdealSheafData.comap_blowupToBase_eq_pow_mul_blowupTransform hJ).le ih

/-- Over a field of characteristic zero, the iterated strict transform of a maximal-contact
hypersurface on the initial smooth scheme is of maximal contact relative to the controlled
transform at the top of a tower admissible at mark `m + 1`. -/
theorem HasAdmissibleControlledTransform.isMaximalContact_strictTransformIdeal
    {f : X ⟶ Spec (.of k)} [Smooth f] {m n : ℕ} {I H : X.IdealSheafData}
    {Y : Scheme.{u}} {T : BlowupTower X n Y} {J : Y.IdealSheafData}
    (hT : HasAdmissibleControlledTransform f (m + 1) I T J)
    (hH : letI : X.Over (Spec (.of k)) := ⟨f⟩
          letI : Smooth (X ↘ Spec (.of k)) := ‹Smooth f›
          H.IsMaximalContact k I m) :
    letI : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    letI : Smooth (Y ↘ Spec (.of k)) := hT.smooth_toBase_comp
    (T.strictTransformIdeal H).IsMaximalContact k J m := by
  induction hT with
  | nil =>
    rw [strictTransformIdeal_nil]
    exact (Scheme.IdealSheafData.isMaximalContact_iff_of_structureMap_eq k
      (by rw [toBase_nil, Category.id_comp]) _ _ H I m).mp hH
  | @snoc n Y T J hT P hs hP ih =>
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    have : Smooth (T.toBase ≫ f) := hT.smooth_toBase_comp
    have : Smooth (Y ↘ Spec (.of k)) := hT.smooth_toBase_comp
    have : Smooth (P.subschemeι ≫ Y ↘ Spec (.of k)) := hs
    rw [strictTransformIdeal_snoc]
    exact (Scheme.IdealSheafData.isMaximalContact_iff_of_structureMap_eq k
      (show P.blowupToBase ≫ T.toBase ≫ f = (T.snoc P).toBase ≫ f by
        rw [toBase_snoc, Category.assoc]) _ _ _ _ m).mp
          (ih.isMaximalContact_ker_blowupMap k P hP)

end TauCeti.AlgebraicGeometry.BlowupTower
