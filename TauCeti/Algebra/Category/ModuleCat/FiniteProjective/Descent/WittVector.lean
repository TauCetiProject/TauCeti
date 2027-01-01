/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.PadicLift.Effective
public import TauCeti.AlgebraicGeometry.Descent.WittBundle
import TauCeti.Algebra.Category.Ring.Presheaf.WittVector

/-!
# Effective descent for Witt vectors from descent over the base

For a family of maps `A → B i` of perfect rings of characteristic `p`, suppose that ideals
generating the unit ideal in every `B i` already generate the unit ideal in `A`. If finite
projective modules satisfy effective descent along this family, so do finite projective
modules over `W(A)` and `W_m(A)`. For nonzero lengths the proof applies the lifting theorem
to the zeroth Witt coordinate. At length zero all modules are trivial.

## Main results

* `TauCeti.PerfectFpRingCat.isEquivalence_toDescentData_wittBundle_of_structurePresheaf`
* `TauCeti.PerfectFpRingCat.isEquivalence_toDescentData_truncatedWittBundle_of_structurePresheaf`

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, files `Affine.lean` and `PadicLift.lean` in
  `AlgebraicGeometry/Descent/Perfection/VStack/WittVector` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii).
-/

public section

open CategoryTheory.Functor (finiteProjectiveOver)

open CategoryTheory Opposite
open TauCeti.finiteProjectiveOver

universe u

namespace TauCeti

namespace PerfectFpRingCat

variable (p : ℕ)

variable [Fact p.Prime]

/-! ### Descent of Witt vector bundles -/

/-- Witt vector bundles are finite projective modules over the presheaf `wittPresheaf p`. -/
theorem wittBundle_eq : wittBundle.{u} p = finiteProjectiveOver (wittPresheaf p) := rfl

/-- Truncated Witt vector bundles are finite projective modules over the presheaf of rings
`truncatedWittPresheaf p m`. -/
theorem truncatedWittBundle_eq (m : ℕ) :
    truncatedWittBundle.{u} p m = finiteProjectiveOver (truncatedWittPresheaf p m) := rfl

section Descent

variable {p} {κ : Type*} {A : PerfectFpRingCat.{u} p} {B : κ → PerfectFpRingCat.{u} p}
  {f : ∀ i, A ⟶ B i}
  [((finiteProjectiveOver (structurePresheaf p)).toDescentData fun i ↦ (f i).op).IsEquivalence]

/-- Effective descent of finite projective modules over a perfect base lifts to Witt vectors
along any family which detects the unit ideal. -/
theorem isEquivalence_toDescentData_wittBundle_of_structurePresheaf
    (hI : ∀ I : Ideal A.obj, (∀ i, I.map (f i).hom.hom = ⊤) → I = ⊤) :
    ((wittBundle p).toDescentData fun i ↦ (f i).op).IsEquivalence :=
  wittBundle_eq p ▸ (isPadicLift_wittReduction p).isEquivalence_toDescentData hI

/-- Effective descent of finite projective modules over a perfect base lifts to truncated Witt
vectors of any length along any family which detects the unit ideal. -/
theorem isEquivalence_toDescentData_truncatedWittBundle_of_structurePresheaf (m : ℕ)
    (hI : ∀ I : Ideal A.obj, (∀ i, I.map (f i).hom.hom = ⊤) → I = ⊤) :
    ((truncatedWittBundle p m).toDescentData fun i ↦ (f i).op).IsEquivalence := by
  rw [truncatedWittBundle_eq]
  obtain rfl | _ := eq_zero_or_neZero m
  · have : Subsingleton ((truncatedWittPresheaf p 0).obj (op (op A))) :=
      ⟨fun x y ↦ TruncatedWittVector.ext (p := p) (n := 0) fun i ↦ i.elim0⟩
    exact isEquivalence_toDescentData_of_subsingleton
  exact (isPadicLift_truncatedWittReduction p m).isEquivalence_toDescentData hI

end Descent

end PerfectFpRingCat

end TauCeti
