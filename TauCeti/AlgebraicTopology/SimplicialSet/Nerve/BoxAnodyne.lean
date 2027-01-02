/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.IntervalAnodyne
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.UpperSetBoxes
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner

/-!
# The union of boxes in the lattice of upper sets

For a finite linear order, the boxes in the lattice of nonempty upper sets of the
square satisfy the interval cover criterion. The inclusion of their union is strong
inner anodyne and induces equivalences of functor quasicategories.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Construction 5.30 and Lemmas 5.34 and 6.8.
-/

open CategoryTheory MonoidalClosed SSet

universe u v

namespace CategoryTheory.nerve

variable (P : Type u) [LinearOrder P] [OrderTop P] [OrderBot P]

/-- The union of the box nerves in the lattice of nonempty upper sets of a square. -/
@[expose]
public def upperSetBoxNerve : (nerve (Set.Iic (UpperSet.Ici (⊤ : P × P)))).Subcomplex :=
  intervalCover (upperSetBoxLower P) (upperSetBoxUpper P)

variable [Finite P]

/-- The union of the boxes in the final row already includes by a strong inner
anodyne extension. -/
public theorem strongInnerAnodyneExtensions_upperSetBoxTop :
    strongInnerAnodyneExtensions
      (intervalCover (upperSetBoxLowerTop P) (upperSetBoxUpperTop P)).ι := by
  have := finite_upperSetBoxes P
  exact strongInnerAnodyneExtensions_intervalCover
    (upperSetBoxLowerTop P).monotone (upperSetBoxUpperTop P).monotone
    (fun i j _ => upperSetBox_lowerTop_le_upperTop i j) upperSetBox_cover

/-- The entire union also includes by a strong inner anodyne extension. -/
public theorem strongInnerAnodyneExtensions_upperSetBoxNerve :
    strongInnerAnodyneExtensions (upperSetBoxNerve P).ι := by
  have := finite_upperSetBoxes P
  exact strongInnerAnodyneExtensions_intervalCover_of_subcover
    (upperSetBoxLowerTop P).monotone (upperSetBoxUpperTop P).monotone
    (fun i j _ => upperSetBox_lowerTop_le_upperTop i j) upperSetBox_cover
    (fun i => ⟨(i, ⊤), le_rfl, le_rfl⟩)

/-- The same inclusion with the lattice lifted to a larger universe. -/
public theorem strongInnerAnodyneExtensions_upperSetBoxNerve_ulift :
    strongInnerAnodyneExtensions
      (intervalCover (ULift.up.{v} ∘ upperSetBoxLower P)
        (ULift.up.{v} ∘ upperSetBoxUpper P)).ι := by
  have := finite_upperSetBoxes P
  refine strongInnerAnodyneExtensions_intervalCover_of_subcover
    (l := ULift.up.{v} ∘ upperSetBoxLowerTop P)
    (r := ULift.up.{v} ∘ upperSetBoxUpperTop P) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ h => (upperSetBoxLowerTop P).monotone h
  · exact fun _ _ h => (upperSetBoxUpperTop P).monotone h
  · exact fun i j _ => upperSetBox_lowerTop_le_upperTop i j
  · exact fun x => upperSetBox_cover x.down
  · exact fun i => ⟨(i, ⊤), le_rfl, le_rfl⟩

/-- **Liu–Zheng, Lemma 5.34**. Restriction from all upper sets to the union
of the boxes induces an equivalence of functor quasicategories. -/
public theorem upperSetBoxNerve_isCategoricalEquivalence_pre_app
    (Q : SSet.{u}) [Q.Quasicategory] :
    QCat.IsCategoricalEquivalence
      (X := ⟨(ihom (nerve (Set.Iic (UpperSet.Ici (⊤ : P × P))))).obj Q, inferInstance⟩)
      (Y := ⟨(ihom (upperSetBoxNerve P : SSet)).obj Q, inferInstance⟩)
      (ObjectProperty.homMk ((pre (upperSetBoxNerve P).ι).app Q)) :=
  QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    ((strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_upperSetBoxNerve P)).rlp_monomorphisms_pre_app Q)

/-- The resulting equivalence of homotopy categories of diagrams. -/
public theorem upperSetBoxNerve_isEquivalence_hoFunctor (Q : SSet.{u}) [Q.Quasicategory] :
    (hoFunctor.map ((pre (upperSetBoxNerve P).ι).app Q)).toFunctor.IsEquivalence :=
  (upperSetBoxNerve_isCategoricalEquivalence_pre_app P Q).isEquivalence_mapHomotopyCategory

end CategoryTheory.nerve
