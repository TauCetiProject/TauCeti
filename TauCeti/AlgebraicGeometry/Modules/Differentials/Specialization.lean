/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.FiberAdjunction
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.CategoryTheory.Comma.Over.OverClass

/-!
# Specialization of pluriforms and the negative-fiber implication

Let `f : X ⟶ Y` be a morphism of smooth schemes over a field, smooth over an open `V`.
For a rational point `y` of `V` and a cartesian square exhibiting its fiber `i : F ⟶ X`,
we specialize pluriforms with poles along an effective Cartier divisor `E` on `X`. We require
the inverse image ideal on `F` to be effective Cartier as well.

The whole fiber lies in the smooth part of the family. Restricting there before applying
`fiberLogCanonicalIso` retains the determinant line at `y`. A trivialization of this line
gives a linear map to pluriforms on `F`. Whether the specialization vanishes is independent
of that choice, since the underlying section is pulled back along `i`.

This implements the negative-fiber argument of OpenAI, *The reverse logarithmic Kodaira
inequality and additivity*, §2.2, first paragraph, p. 5. For irreducible `X`, the image of
the nonvanishing locus of one nonzero positive pluriform meets `V` in a nonempty open
whenever `f⁻¹ V` is nonempty. Over this open no such fiber has negative logarithmic Kodaira
dimension in the sense of `NegLogKodaira`.
-/

public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Specialization

variable {R : Type u} [CommRing R] {X Y F : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] [F.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
  [Smooth (Y ↘ Spec (.of R))] [Smooth (F ↘ Spec (.of R))]
  {f : X ⟶ Y} [f.IsOver (Spec (.of R))] {V : Y.Opens} [Smooth (f ∣_ V)]
  {i : F ⟶ X} {y : Spec (.of R) ⟶ Y} [y.IsOver (Spec (.of R))]
  {E : X.IdealSheafData} (hE : E.IsEffectiveCartier) (hEF : (E.comap i).IsEffectiveCartier)
  (H : IsPullback i (F ↘ Spec (.of R)) f y) (hy : Set.range y ⊆ (V : Set Y))

open InvertibleSheaf

variable (e : (InvertibleSheaf.pullback y).obj
  (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det ≅ trivial (Spec (.of R)))

variable (R) in
/-- Specialization of pluriforms at a point of the smooth open, using the trivialization
`e` of the base determinant line at the point. Over a field, `e` sends a chosen basis to one. -/
def fiberPluriformSpecialization (m : ℕ) :
    pluriformSections R X hE m →ₗ[R] pluriformSections R F hEF m :=
  haveI := homIsOver_of_comp_eq (S := Spec (.of R)) f H.w
  pullbackTensorPowSectionsOfIso R i
    (fiberLogCanonicalIsoOfRestrict R hE hEF H hy ≪≫
      tensorProductCongrLeft ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).mapIso e ≪≫
        pullbackTrivialIso _) ≪≫ tensorTrivialLeftIso _) m

/-- Specialization is ordinary pullback of sections followed by adjunction and removal of
the trivialized base factor, all in tensor degree `m`. -/
lemma fiberPluriformSpecialization_apply {m : ℕ} (s : pluriformSections R X hE m) :
    fiberPluriformSpecialization R hE hEF H hy e m s =
      (pullbackTensorPowIsoOfIso i
        (fiberLogCanonicalIsoOfRestrict R hE hEF H hy ≪≫
          tensorProductCongrLeft ((InvertibleSheaf.pullback (F ↘ Spec (.of R))).mapIso e ≪≫
            pullbackTrivialIso _) ≪≫ tensorTrivialLeftIso _) m).hom.app ⊤
        (i.pullbackSections (TauCeti.tensorPow (logCanonical R X hE).obj m) ⊤ s) := by
  have := homIsOver_of_comp_eq (S := Spec (.of R)) f H.w
  rw [fiberPluriformSpecialization, pullbackTensorPowSectionsOfIso_apply,
    Scheme.Hom.pullbackSectionsLE_top]

/-- The nonvanishing locus on the fiber is the inverse image of the original locus. -/
@[simp]
theorem nonvanishingLocus_fiberPluriformSpecialization {m : ℕ} (s : pluriformSections R X hE m) :
    (TauCeti.tensorPow (logCanonical R F hEF).obj m).nonvanishingLocus
        (fiberPluriformSpecialization R hE hEF H hy e m s) =
      i ⁻¹ᵁ (TauCeti.tensorPow (logCanonical R X hE).obj m).nonvanishingLocus s := by
  have := homIsOver_of_comp_eq (S := Spec (.of R)) f H.w
  exact nonvanishingLocus_pullbackTensorPowSectionsOfIso R i _ s

/-- Vanishing of the specialized pluriform depends only on the pullback of the section,
independently of the trivialization and of the smooth open used for adjunction. -/
@[simp]
theorem fiberPluriformSpecialization_eq_zero_iff {m : ℕ} (s : pluriformSections R X hE m) :
    fiberPluriformSpecialization R hE hEF H hy e m s = 0 ↔
      i.pullbackSections (TauCeti.tensorPow (logCanonical R X hE).obj m) ⊤ s = 0 := by
  rw [fiberPluriformSpecialization_apply]
  exact (ConcreteCategory.bijective_of_isIso _).injective.eq_iff' (map_zero _)

end Specialization

section GeneralFiber

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] [Smooth (Y ↘ Spec (.of k))]
  [PreirreducibleSpace X] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
  {V : Y.Opens} (hV : (f ⁻¹ᵁ V : Set X).Nonempty) [Smooth (f ∣_ V)]
  {E : X.IdealSheafData} (hE : E.IsEffectiveCartier)

include hV

/-- **Generic nonvanishing of a pluriform.** A nonzero pluriform specializes nontrivially
over some nonempty open in `V`, simultaneously for every model of the fiber with effective
Cartier inverse image of `E` and every trivialization of the base determinant at the point.
The open can depend on the section. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_open_fiberPluriformSpecialization_ne_zero
    {m : ℕ} {s : pluriformSections k X hE m} (hs : s ≠ 0) :
    ∃ U : Y.Opens, ∃ hUV : U ≤ V, (U : Set Y).Nonempty ∧
      ∀ (y : Spec (.of k) ⟶ Y) [y.IsOver (Spec (.of k))] (hy : Set.range y ⊆ (U : Set Y))
        (F : Scheme.{u}) [F.Over (Spec (.of k))] [Smooth (F ↘ Spec (.of k))]
        (i : F ⟶ X) (H : IsPullback i (F ↘ Spec (.of k)) f y)
        (hEF : (E.comap i).IsEffectiveCartier)
        (e : (InvertibleSheaf.pullback y).obj
          (FiniteLocallyFreeSheaf.relativeDifferentials k Y).det ≅
            InvertibleSheaf.trivial (Spec (.of k))),
        fiberPluriformSpecialization k hE hEF H (hy.trans hUV) e m s ≠ 0 := by
  have : IsReduced X := (X ↘ Spec (.of k)).isReduced_of_smooth
  obtain ⟨U, hUV, hU, h⟩ := f.exists_open_pullbackSections_ne_zero hV (f ∣_ V).isOpenMap hs
  refine ⟨U, hUV, hU, ?_⟩
  intro y _ hy F _ _ i H hEF e
  rw [Ne, fiberPluriformSpecialization_eq_zero_iff]
  exact h H ⟨_, hy (Set.mem_range_self default), Set.mem_range_self default⟩

variable (k) in
/-- **Negative-fiber implication.** Over some nonempty open inside `V`, vanishing of the
positive plurigenera on any one fiber with effective Cartier pullback boundary implies
vanishing on the total space. The open works for every supplied model of every rational
fiber over it. Neither properness nor irreducibility of the fibers is required. -/
theorem negLogKodaira_of_general_fiber :
    ∃ U : Y.Opens, U ≤ V ∧ (U : Set Y).Nonempty ∧
      ∀ y : Spec (.of k) ⟶ Y, y ≫ (Y ↘ Spec (.of k)) = 𝟙 _ → Set.range y ⊆ (U : Set Y) →
      ∀ (F : Scheme.{u}) [F.Over (Spec (.of k))] [Smooth (F ↘ Spec (.of k))]
        (i : F ⟶ X), IsPullback i (F ↘ Spec (.of k)) f y →
      ∀ (EF : F.IdealSheafData) (hEF : EF.IsEffectiveCartier),
        EF = E.comap i → NegLogKodaira k F hEF → NegLogKodaira k X hE := by
  by_cases hX : NegLogKodaira k X hE
  · refine ⟨V, le_rfl, Set.nonempty_of_nonempty_preimage (f := f) hV, ?_⟩
    intros
    exact hX
  obtain ⟨m, hm, s, hs⟩ := not_negLogKodaira_iff.mp hX
  obtain ⟨U, hUV, hU, h⟩ := f.exists_open_fiberPluriformSpecialization_ne_zero hV hE hs
  refine ⟨U, hUV, hU, ?_⟩
  intro y hyk hy F _ _ i H EF hEF hEq hF
  have : y.IsOver (Spec (.of k)) := ⟨by simpa [specOverSpec_over] using hyk⟩
  subst EF
  -- The determinant at the point is a line on the spectrum of a field.
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (Subsingleton.elim
    (LineBundleClass.mk ((InvertibleSheaf.pullback y).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials k Y).det))
    (LineBundleClass.mk (InvertibleSheaf.trivial (Spec (.of k)))))
  exact (h y hy F i H hEF (ObjectProperty.isoMk _ e) (hF.eq_zero hm _)).elim

end GeneralFiber

end

end TauCeti.AlgebraicGeometry
