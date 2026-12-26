/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic
public import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure
import Mathlib.CategoryTheory.Abelian.CommSq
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
* `TauCeti.Slicing.interval_Ioc_of_epi`: a quotient in the heart of an object with phases in
  `(b, a + 1]` has phases in `(b, a + 1]`.
* `TauCeti.Slicing.phiPlus_le_phiPlus_of_mono`: `φ⁺(X) ≤ φ⁺(Y)` for a monomorphism `X ⟶ Y` of the
  heart with `X` nonzero.
* `TauCeti.Slicing.interval_Ioc_of_mono`: a subobject in the heart of an object with phases in
  `(a, b]` has phases in `(a, b]`.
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

/-- In the heart `P((a, a + 1])` of `s.tStructure a`, a nonzero quotient `Y` of `X` has least phase
at least that of `X` (Bridgeland, Lemma 3.4). -/
theorem phiMinus_le_phiMinus_of_epi (f : X ⟶ Y) [Epi f] (hY : ¬ IsZero Y) :
    s.phiMinus X.obj ≤ s.phiMinus Y.obj := by
  let := (s.tStructure a).hasHeartFullSubcategory
  obtain ⟨δ, hT⟩ := (s.tStructure a).exists_distTriang_of_shortExact (kernelSequence_shortExact f)
  exact s.phiMinus_le_phiMinus_of_distTriang (I := Ioc a (a + 1)) _ hT
    (fun x hx y hy ↦ hx.2.trans (add_le_add_left hy.1.le 1)) (s.interval_Ioc_obj _)
    -- `(ι _).obj X` is `X.obj` by definition (`ObjectProperty.ι_obj`).
    (s.interval_Ioc_obj _) (fun h ↦ hY (((ι _).isZero_of_isZero_obj h).of_epi f))
    (mt (ι _).isZero_of_isZero_obj hY)

/-- In the heart `P((a, a + 1])` of `s.tStructure a`, a nonzero subobject `X` of `Y` has greatest
phase at most that of `Y` (Bridgeland, Lemma 3.4). -/
theorem phiPlus_le_phiPlus_of_mono (f : X ⟶ Y) [Mono f] (hX : ¬ IsZero X) :
    s.phiPlus X.obj ≤ s.phiPlus Y.obj := by
  let := (s.tStructure a).hasHeartFullSubcategory
  obtain ⟨δ, hT⟩ := (s.tStructure a).exists_distTriang_of_shortExact (cokernelSequence_shortExact f)
  exact s.phiPlus_le_phiPlus_of_distTriang (I := Ioc a (a + 1)) _ hT
    (fun x hx y hy ↦ hx.2.trans (add_le_add_left hy.1.le 1)) (s.interval_Ioc_obj _)
    -- As above, `(ι _).obj Y` is `Y.obj` by definition.
    (s.interval_Ioc_obj _) (mt (ι _).isZero_of_isZero_obj hX)
    (fun h ↦ hX (((ι _).isZero_of_isZero_obj h).of_mono f))

/-- In the heart `P((a, a + 1])` of `s.tStructure a`, a quotient of an object whose phases are all
above `b` has all its phases above `b`. -/
theorem interval_Ioc_of_epi (f : X ⟶ Y) [Epi f] {b : ℝ}
    (hX : s.interval (Ioc b (a + 1)) X.obj) : s.interval (Ioc b (a + 1)) Y.obj := by
  by_cases hY : IsZero Y
  · -- As above, `(ι _).obj Y` is `Y.obj` by definition.
    exact (s.interval _).prop_of_isZero ((ι _).map_isZero hY)
  have hY₀ := mt (ι _).isZero_of_isZero_obj hY
  have hX₀ : ¬ IsZero X.obj := fun h ↦ hY (((ι _).isZero_of_isZero_obj h).of_epi f)
  -- `hY₀` says that `(ι _).obj Y`, by definition `Y.obj` (`ObjectProperty.ι_obj`), is nonzero.
  exact (s.interval_Ioc_iff hY₀).2 ⟨((s.interval_Ioc_iff hX₀).1 hX).1.trans_le
    (s.phiMinus_le_phiMinus_of_epi f hY), ((s.interval_Ioc_iff hY₀).1 (s.interval_Ioc_obj Y)).2⟩

/-- In the heart `P((a, a + 1])` of `s.tStructure a`, a subobject of an object whose phases are all
at most `b` has all its phases at most `b`. -/
theorem interval_Ioc_of_mono (f : X ⟶ Y) [Mono f] {b : ℝ}
    (hY : s.interval (Ioc a b) Y.obj) : s.interval (Ioc a b) X.obj := by
  by_cases hX : IsZero X
  · -- As above, `(ι _).obj X` is `X.obj` by definition.
    exact (s.interval _).prop_of_isZero ((ι _).map_isZero hX)
  have hX₀ := mt (ι _).isZero_of_isZero_obj hX
  have hY₀ : ¬ IsZero Y.obj := fun h ↦ hX (((ι _).isZero_of_isZero_obj h).of_mono f)
  -- `hX₀` says that `(ι _).obj X`, by definition `X.obj` (`ObjectProperty.ι_obj`), is nonzero.
  exact (s.interval_Ioc_iff hX₀).2 ⟨((s.interval_Ioc_iff hX₀).1 (s.interval_Ioc_obj X)).1,
    (s.phiPlus_le_phiPlus_of_mono f hX).trans ((s.interval_Ioc_iff hY₀).1 hY).2⟩

/-- Let `A ≤ B` be subobjects of an object `X` of the heart `P((a, a + 1])` of `s.tStructure a`, and
let `I` be an interval. If the phases of `B` and of `X / A` lie in `I`, so do those of `B / A`. -/
theorem interval_cokernel_ofLE {I : Set ℝ} [OrdConnected I] {A B : Subobject X} (h : A ≤ B)
    (hB : s.interval I (B : (s.tStructure a).heart.FullSubcategory).obj)
    (hA : s.interval I (cokernel A.arrow).obj) :
    s.interval I (cokernel (Subobject.ofLE A B h)).obj := by
  by_cases hQ : IsZero (cokernel (Subobject.ofLE A B h))
  · -- As above, `(ι _).obj` is the underlying object by definition, here and at the end.
    exact (s.interval I).prop_of_isZero ((ι _).map_isZero hQ)
  -- The quotient `B / A` is a subobject of `X / A`.
  let j := cokernel.map (Subobject.ofLE A B h) A.arrow (𝟙 _) B.arrow (by simp)
  have : Mono j :=
    Abelian.mono_cokernel_map_of_isPullback (IsPullback.of_vert_isIso_mono ⟨by simp⟩)
  have hB₀ : ¬ IsZero (B : (s.tStructure a).heart.FullSubcategory).obj := fun hB₀ ↦
    hQ (((ι _).isZero_of_isZero_obj hB₀).of_epi (cokernel.π _))
  have hA₀ : ¬ IsZero (cokernel A.arrow).obj := fun hA₀ ↦
    hQ (((ι _).isZero_of_isZero_obj hA₀).of_mono j)
  exact s.interval_mono (Set.Icc_subset I (s.phiMinus_mem_and_phiPlus_mem hB₀ hB).1
      (s.phiMinus_mem_and_phiPlus_mem hA₀ hA).2) _
    ((s.interval_Icc_iff (mt (ι _).isZero_of_isZero_obj hQ)).2
      ⟨s.phiMinus_le_phiMinus_of_epi (cokernel.π (Subobject.ofLE A B h)) hQ,
        s.phiPlus_le_phiPlus_of_mono j hQ⟩)

end TauCeti.Slicing
