/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.TruncatedReflection
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
import Mathlib.Data.Subtype
import Mathlib.Logic.Equiv.Set

/-!
# Colour-class actions on almost-positive roots

The almost-positive roots of a based root pairing are its positive roots together with its
negative simple roots. A truncated simple reflection preserves their coefficient image.
An independent finite set of simple indices therefore gives an involutive permutation of
the actual almost-positive roots via the simultaneous truncated coefficient update.
On a negative simple root it exchanges the root with its positive counterpart if selected
and fixes it otherwise.
On positive roots a singleton class acts by the ordinary simple reflection.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §3, equation (3.2).
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- The positive roots and the negatives of the simple roots. -/
def almostPosRoots : Set ι :=
  posRoots P b ∪ Set.range fun i : b.support ↦ P.reflectionPerm i i

/-- An almost-positive root is positive or the negative of a simple root. -/
@[simp]
theorem mem_almostPosRoots {i : ι} :
    i ∈ b.almostPosRoots ↔ b.IsPos i ∨ ∃ j : b.support, P.reflectionPerm j j = i := by
  rw [almostPosRoots, Set.mem_union, mem_posRoots, Set.mem_range]

/-- A simple root, as an almost-positive root. -/
def almostPosSimple (i : b.support) : b.almostPosRoots :=
  ⟨i, b.mem_almostPosRoots.mpr (Or.inl (b.isPos_of_mem_support i.property))⟩

@[simp]
theorem coe_almostPosSimple (i : b.support) : (b.almostPosSimple i : ι) = i := (rfl)

/-- The negative of a simple root, as an almost-positive root. -/
def almostPosNegativeSimple (i : b.support) : b.almostPosRoots :=
  ⟨P.reflectionPerm i i, b.mem_almostPosRoots.mpr (Or.inr ⟨i, rfl⟩)⟩

@[simp]
theorem coe_almostPosNegativeSimple (i : b.support) :
    (b.almostPosNegativeSimple i : ι) = P.reflectionPerm i i := (rfl)

/-- Distinct simple roots give distinct negative simple roots. -/
lemma almostPosNegativeSimple_injective :
    Function.Injective b.almostPosNegativeSimple := by
  intro i j h
  apply Subtype.ext; apply P.root.injective; apply neg_inj.mp
  have h1 := congrArg (fun r : b.almostPosRoots ↦ P.root (r : ι)) h
  simpa only [b.coe_almostPosNegativeSimple, P.root_reflectionPerm, P.reflection_apply_self]
    using h1

/-- A negative simple root is not positive. -/
lemma not_isPos_almostPosNegativeSimple (i : b.support) :
    ¬ b.IsPos (b.almostPosNegativeSimple i : ι) := by
  rw [coe_almostPosNegativeSimple]
  intro hneg
  exact (Base.IsPos.neg_iff_not (b := b) (i : ι)).mp hneg (b.isPos_of_mem_support i.property)

/-- The simple-root coefficient columns of the almost-positive roots, written as an image so
`Equiv.Set.image` can be used directly on the carrier. -/
abbrev almostPosCoefficients : Set (b.support → ℤ) := b.rootCoefficients '' b.almostPosRoots

/-- The column of a given root lies in the coefficient image exactly when that root is positive
or the negative of a simple root. -/
theorem rootCoefficients_mem_almostPosCoefficients_iff {r : ι} :
    b.rootCoefficients r ∈ b.almostPosCoefficients ↔
      b.IsPos r ∨ ∃ i : b.support, P.reflectionPerm i i = r :=
  b.rootCoefficients_injective.mem_set_image.trans b.mem_almostPosRoots

/-- The simple-root coefficients determine an almost-positive root. -/
theorem rootCoefficients_coe_almostPosRoots_injective :
    Function.Injective fun r : b.almostPosRoots ↦ b.rootCoefficients (r : ι) :=
  b.rootCoefficients_injective.comp Subtype.val_injective

variable [DecidableEq ι] [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

omit [Finite ι] [IsDomain R] [P.IsReduced] in
/-- Truncated reflection of the coefficients of a positive root gives the coefficients of its
ordinary reflection. -/
theorem truncatedColumnReflection_rootCoefficients_of_isPos (i : b.support) {r : ι}
    (hr : b.IsPos r) :
    b.cartanMatrix.truncatedColumnReflection i (b.rootCoefficients r) =
      b.rootCoefficients (P.reflectionPerm i r) := by
  rw [b.cartanMatrix.truncatedColumnReflection_eq_columnReflection b.cartanMatrix_apply_same i _
    (fun j _ _ ↦ (b.zero_le_rootCoefficients_iff.mpr hr) j),
    b.coefficientReflection_rootCoefficients i r]

/-- A truncated simple reflection preserves the almost-positive root coefficient image. -/
theorem mapsTo_truncatedColumnReflection_almostPosCoefficients (i : b.support) :
    Set.MapsTo (b.cartanMatrix.truncatedColumnReflection i)
      b.almostPosCoefficients b.almostPosCoefficients := by
  rintro _ ⟨j, hj, rfl⟩
  rcases b.mem_almostPosRoots.mp hj with hpos | ⟨k, rfl⟩
  · rw [b.truncatedColumnReflection_rootCoefficients_of_isPos i hpos]
    apply b.rootCoefficients_mem_almostPosCoefficients_iff.mpr
    by_cases hji : j = (i : ι)
    · subst j
      exact Or.inr ⟨i, rfl⟩
    · have hother : j ∈ posRoots P b \ {(i : ι)} :=
        ⟨(mem_posRoots P b j).mpr hpos, by simpa only [Set.mem_singleton_iff] using hji⟩
      exact Or.inl ((mem_posRoots P b _).mp
        ((reflectionPerm_mem_posRoots_diff_singleton_iff P b i.property j).mpr hother).1)
  · by_cases hki : k = i
    · subst k
      refine ⟨(i : ι),
        b.mem_almostPosRoots.mpr (Or.inl (b.isPos_of_mem_support i.property)), ?_⟩
      simp only [rootCoefficients_reflectionPerm_self, rootCoefficients_coe,
        Matrix.truncatedColumnReflection_neg_single_self]
    · refine ⟨P.reflectionPerm k k, b.mem_almostPosRoots.mpr (Or.inr ⟨k, rfl⟩), ?_⟩
      simp only [rootCoefficients_reflectionPerm_self, rootCoefficients_coe,
        Matrix.truncatedColumnReflection_neg_single_of_ne _ hki]

/-- The simultaneous truncated update at an independent finite set of simple roots preserves the
almost-positive root coefficient image. -/
theorem mapsTo_truncatedColumnReflections_almostPosCoefficients (s : Finset b.support)
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0) :
    Set.MapsTo (b.cartanMatrix.truncatedColumnReflections s)
      b.almostPosCoefficients b.almostPosCoefficients := by
  induction s using Finset.induction_on with
  | empty => intro c hc; simpa only [Matrix.truncatedColumnReflections_empty] using hc
  | @insert i s hi ih =>
    intro c hc
    have horth (j : b.support) (hj : j ∈ s) : b.cartanMatrix j i = 0 :=
      hs (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h.symm ▸ hj))
    rw [b.cartanMatrix.truncatedColumnReflections_insert s i hi horth]
    exact b.mapsTo_truncatedColumnReflection_almostPosCoefficients i
      (ih (fun _ hj _ hk hjk ↦
        hs (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk) hc)

/-- The action of an independent finite colour class on almost-positive roots, obtained by
transporting the simultaneous truncated update through the coefficient equivalence. -/
def almostPosRootReflection (s : Finset b.support)
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0) :
    Equiv.Perm b.almostPosRoots :=
  let preserves (c : b.support → ℤ) (hc : c ∈ b.almostPosCoefficients) :=
    b.mapsTo_truncatedColumnReflections_almostPosCoefficients s hs hc
  let f := Subtype.map (b.cartanMatrix.truncatedColumnReflections s) preserves
  let e := Equiv.Set.image b.rootCoefficients b.almostPosRoots b.rootCoefficients_injective
  let hf : Function.Involutive f :=
    Subtype.map_involutive preserves (b.cartanMatrix.truncatedColumnReflections_involutive s hs)
  e.symm.permCongr (hf.toPerm f)

/-- The coefficients of the image root are given by the simultaneous truncated update. -/
@[simp]
theorem rootCoefficients_almostPosRootReflection_apply (s : Finset b.support)
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0)
    (r : b.almostPosRoots) :
    b.rootCoefficients (b.almostPosRootReflection s hs r : ι) =
      b.cartanMatrix.truncatedColumnReflections s (b.rootCoefficients r) := by
  suffices h : (Equiv.Set.image b.rootCoefficients b.almostPosRoots b.rootCoefficients_injective
      (b.almostPosRootReflection s hs r)).val =
      b.cartanMatrix.truncatedColumnReflections s (b.rootCoefficients r) by
    simpa only [Equiv.Set.image_apply] using h
  simp only [almostPosRootReflection, Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Function.Involutive.coe_toPerm, Subtype.map_coe,
    Equiv.Set.image_apply]

/-- On every positive root a singleton class acts by its ordinary simple reflection. -/
theorem coe_almostPosRootReflection_singleton_of_isPos (i : b.support)
    (r : b.almostPosRoots) (hr : b.IsPos (r : ι)) :
    (b.almostPosRootReflection {i} (by simp) r : ι) = P.reflectionPerm i r := by
  apply b.rootCoefficients_injective
  rw [rootCoefficients_almostPosRootReflection_apply, Matrix.truncatedColumnReflections_singleton,
    b.truncatedColumnReflection_rootCoefficients_of_isPos i hr]

/-- The colour-class action is an involution on almost-positive roots. -/
theorem almostPosRootReflection_involutive (s : Finset b.support)
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0) :
    Function.Involutive (b.almostPosRootReflection s hs) := by
  intro r
  apply b.rootCoefficients_coe_almostPosRoots_injective
  simp only [rootCoefficients_almostPosRootReflection_apply,
    Matrix.truncatedColumnReflections_truncatedColumnReflections _ _ hs]

/-- Applying the colour-class action twice restores the original root. -/
@[simp]
theorem almostPosRootReflection_apply_apply (s : Finset b.support)
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0)
    (r : b.almostPosRoots) :
    b.almostPosRootReflection s hs (b.almostPosRootReflection s hs r) = r :=
  b.almostPosRootReflection_involutive s hs r

/-- The inverse of the colour-class permutation is the same permutation. -/
@[simp]
theorem almostPosRootReflection_symm (s : Finset b.support)
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0) :
    (b.almostPosRootReflection s hs).symm = b.almostPosRootReflection s hs :=
  Function.Involutive.symm_eq_self_of_involutive _ (b.almostPosRootReflection_involutive s hs)

/-- A selected negative simple root is sent to its positive simple root. -/
@[simp]
theorem almostPosRootReflection_almostPosNegativeSimple_of_mem {s : Finset b.support}
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0)
    {i : b.support} (hi : i ∈ s) :
    b.almostPosRootReflection s hs (b.almostPosNegativeSimple i) = b.almostPosSimple i := by
  apply b.rootCoefficients_coe_almostPosRoots_injective
  simp only [rootCoefficients_almostPosRootReflection_apply, coe_almostPosNegativeSimple,
    coe_almostPosSimple, rootCoefficients_reflectionPerm_self, rootCoefficients_coe,
    Matrix.truncatedColumnReflections_neg_single_of_mem _ hi]

/-- A negative simple root outside the selected class is fixed. -/
@[simp]
theorem almostPosRootReflection_almostPosNegativeSimple_of_notMem {s : Finset b.support}
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0)
    {i : b.support} (hi : i ∉ s) :
    b.almostPosRootReflection s hs (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple i := by
  apply b.rootCoefficients_coe_almostPosRoots_injective
  simp only [rootCoefficients_almostPosRootReflection_apply, coe_almostPosNegativeSimple,
    rootCoefficients_reflectionPerm_self, rootCoefficients_coe,
    Matrix.truncatedColumnReflections_neg_single_of_notMem _ hi]

/-- A selected positive simple root is sent to its negative simple root. -/
@[simp]
theorem almostPosRootReflection_almostPosSimple_of_mem {s : Finset b.support}
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0)
    {i : b.support} (hi : i ∈ s) :
    b.almostPosRootReflection s hs (b.almostPosSimple i) = b.almostPosNegativeSimple i := by
  apply b.rootCoefficients_coe_almostPosRoots_injective
  simp only [rootCoefficients_almostPosRootReflection_apply, coe_almostPosSimple,
    coe_almostPosNegativeSimple,
    rootCoefficients_reflectionPerm_self, rootCoefficients_coe,
    Matrix.truncatedColumnReflections_single_of_mem _ hs hi]

end RootPairing.Base
