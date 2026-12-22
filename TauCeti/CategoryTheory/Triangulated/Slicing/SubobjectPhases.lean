/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic
public import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Phases of subobjects and quotients in the heart of a slicing

Let `s` be a slicing of a triangulated category and `a` a real number. The heart `P((a, a + 1])` of
the t-structure `s.tStructure a` is an abelian category whose short exact sequences are the
distinguished triangles with vertices in the heart. Its phases lie in an interval of length one, so
Bridgeland's Lemma 3.4 applies to them: in the heart, a nonzero quotient of `X` has least phase at
least that of `X`, and a nonzero subobject of `X` has greatest phase at most that of `X`.

So for an interval `I` of phases and subobjects `A ≤ B` of an object `X` of the heart, the phases of
the quotient `B / A` lie in `I` as soon as those of `B` and of `X / A` do.

## Main results

* `TauCeti.Slicing.phiMinus_le_phiMinus_of_epi`: `φ⁻(X) ≤ φ⁻(Y)` for an epimorphism `X ⟶ Y` of the
  heart with `Y` nonzero.
* `TauCeti.Slicing.phiPlus_le_phiPlus_of_mono`: `φ⁺(X) ≤ φ⁺(Y)` for a monomorphism `X ⟶ Y` of the
  heart with `X` nonzero.
* `TauCeti.Slicing.interval_cokernel_ofLE`: for subobjects `A ≤ B` of an object `X` of the heart
  with `B` and `X / A` in `P(I)`, where `I` is an interval, the quotient `B / A` is in `P(I)`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 3.4 and the paragraph after it.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Pretriangulated Triangulated ObjectProperty Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (s : Slicing C) {a : ℝ} {X Y : (s.tStructure a).heart.FullSubcategory}

/-- The objects of the heart of `s.tStructure a` lie in `P((a, a + 1])`. -/
lemma interval_Ioc_obj (X : (s.tStructure a).heart.FullSubcategory) :
    s.interval (Ioc a (a + 1)) X.obj := by
  simpa using X.property

/-- In the heart `P((a, a + 1])` of `s.tStructure a`, a nonzero quotient `Y` of `X` has least phase
at least that of `X` (Bridgeland, Lemma 3.4). -/
theorem phiMinus_le_phiMinus_of_epi (f : X ⟶ Y) [Epi f] (hY : ¬ IsZero Y) :
    s.phiMinus X.obj ≤ s.phiMinus Y.obj := by
  obtain ⟨δ, hT⟩ := (s.tStructure a).exists_distTriang_hom_of_shortExact
    (kernelSequence_shortExact f)
  exact s.phiMinus_le_phiMinus_of_distTriang (I := Ioc a (a + 1)) _ hT
    (fun x hx y hy ↦ hx.2.trans (add_le_add_left hy.1.le 1)) (s.interval_Ioc_obj _)
    (s.interval_Ioc_obj _) (fun h ↦ hY ((X.isZero_obj_iff.1 h).of_epi f))
    (mt Y.isZero_obj_iff.1 hY)

/-- In the heart `P((a, a + 1])` of `s.tStructure a`, a nonzero subobject `X` of `Y` has greatest
phase at most that of `Y` (Bridgeland, Lemma 3.4). -/
theorem phiPlus_le_phiPlus_of_mono (f : X ⟶ Y) [Mono f] (hX : ¬ IsZero X) :
    s.phiPlus X.obj ≤ s.phiPlus Y.obj := by
  obtain ⟨δ, hT⟩ := (s.tStructure a).exists_distTriang_hom_of_shortExact
    (cokernelSequence_shortExact f)
  exact s.phiPlus_le_phiPlus_of_distTriang (I := Ioc a (a + 1)) _ hT
    (fun x hx y hy ↦ hx.2.trans (add_le_add_left hy.1.le 1)) (s.interval_Ioc_obj _)
    (s.interval_Ioc_obj _) (mt X.isZero_obj_iff.1 hX)
    (fun h ↦ hX ((Y.isZero_obj_iff.1 h).of_mono f))

/-- Let `A ≤ B` be subobjects of an object `X` of the heart `P((a, a + 1])` of `s.tStructure a`, and
let `I` be an interval. If the phases of `B` and of `X / A` lie in `I`, so do those of `B / A`. -/
theorem interval_cokernel_ofLE {I : Set ℝ} [OrdConnected I] {A B : Subobject X} (h : A ≤ B)
    (hB : s.interval I (B : (s.tStructure a).heart.FullSubcategory).obj)
    (hA : s.interval I (cokernel A.arrow).obj) :
    s.interval I (cokernel (Subobject.ofLE A B h)).obj := by
  by_cases hQ : IsZero (cokernel (Subobject.ofLE A B h))
  · exact (s.interval I).prop_of_isZero ((FullSubcategory.isZero_obj_iff _).2 hQ)
  -- The quotient `B / A` is a subobject of `X / A`.
  let j : cokernel (Subobject.ofLE A B h) ⟶ cokernel A.arrow :=
    (cokernelCompSequence (Subobject.ofLE A B h) B.arrow).f ≫
      (cokernelIsoOfEq (Subobject.ofLE_arrow h)).hom
  have := (cokernelCompSequence_shortExact (Subobject.ofLE A B h) B.arrow).mono_f
  have : Mono j := mono_comp _ _
  have h₁ := s.phiMinus_le_phiMinus_of_epi (cokernel.π (Subobject.ofLE A B h)) hQ
  have h₂ := s.phiPlus_le_phiPlus_of_mono j hQ
  have h₃ := s.phiMinus_le_phiPlus (cokernel (Subobject.ofLE A B h)).obj
  have hB₀ : ¬ IsZero (B : (s.tStructure a).heart.FullSubcategory).obj := fun hz ↦
    hQ (((FullSubcategory.isZero_obj_iff _).1 hz).of_epi (cokernel.π _))
  have hA₀ : ¬ IsZero (cokernel A.arrow).obj := fun hz ↦
    hQ (((FullSubcategory.isZero_obj_iff _).1 hz).of_mono j)
  have hB' := (s.phiMinus_mem_and_phiPlus_mem hB₀ hB).1
  have hA' := (s.phiMinus_mem_and_phiPlus_mem hA₀ hA).2
  exact (s.interval_iff_of_ordConnected (mt (FullSubcategory.isZero_obj_iff _).1 hQ)).2
    ⟨Set.Icc_subset I hB' hA' ⟨h₁, h₃.trans h₂⟩, Set.Icc_subset I hB' hA' ⟨h₁.trans h₃, h₂⟩⟩

end TauCeti.Slicing
