/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.TruncatedReflection
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection

/-!
# Colour-class actions on almost-positive roots

The almost-positive roots of a based root pairing are its positive roots together with its
negative simple roots. A truncated simple reflection preserves their coefficient image.
An independent finite set of simple indices therefore gives an involutive permutation of
the actual almost-positive roots via the simultaneous truncated coefficient update.
On a negative simple root it exchanges the root with its positive counterpart if selected
and fixes it otherwise.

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
theorem mem_almostPosRoots {i : ι} :
    i ∈ b.almostPosRoots ↔ b.IsPos i ∨ ∃ j : b.support, P.reflectionPerm j j = i := by
  rw [almostPosRoots, Set.mem_union, mem_posRoots]
  rfl

/-- The negative of a simple root, as an almost-positive root. -/
def almostPosNegativeSimple (i : b.support) : b.almostPosRoots :=
  ⟨P.reflectionPerm i i, b.mem_almostPosRoots.mpr (Or.inr ⟨i, rfl⟩)⟩

@[simp]
theorem coe_almostPosNegativeSimple (i : b.support) :
    (b.almostPosNegativeSimple i : ι) = P.reflectionPerm i i := (rfl)

/-- The simple-root coefficient columns of the almost-positive roots. -/
def almostPosCoefficients : Set (b.support → ℤ) := b.rootCoefficients '' b.almostPosRoots

/-- The coefficient map identifies the actual almost-positive roots with their coefficient
image. -/
def almostPosCoefficientEquiv : b.almostPosRoots ≃ b.almostPosCoefficients := by
  refine Equiv.ofBijective
    (fun r : b.almostPosRoots ↦ ⟨b.rootCoefficients r, ⟨r, r.property, rfl⟩⟩) ⟨?_, ?_⟩
  · intro i j h
    exact Subtype.ext (b.rootCoefficients_injective (congrArg Subtype.val h))
  · rintro ⟨_, j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

@[simp]
theorem coe_almostPosCoefficientEquiv_apply (r : b.almostPosRoots) :
    (b.almostPosCoefficientEquiv r : b.support → ℤ) = b.rootCoefficients r := (rfl)

variable [DecidableEq ι] [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- A truncated simple reflection preserves the almost-positive root coefficient image. -/
theorem mapsTo_truncatedColumnReflection_almostPosCoefficients (i : b.support) :
    Set.MapsTo (b.cartanMatrix.truncatedColumnReflection i)
      b.almostPosCoefficients b.almostPosCoefficients := by
  rintro _ ⟨j, hj, rfl⟩
  rcases b.mem_almostPosRoots.mp hj with hpos | ⟨k, rfl⟩
  · rw [b.cartanMatrix.truncatedColumnReflection_eq_columnReflection b.cartanMatrix_apply_same i _
      (fun l _ _ ↦ (b.zero_le_rootCoefficients_iff.mpr hpos) l),
      b.coefficientReflection_rootCoefficients i j]
    refine ⟨P.reflectionPerm i j, b.mem_almostPosRoots.mpr ?_, rfl⟩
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
  let f (c : b.almostPosCoefficients) : b.almostPosCoefficients :=
    ⟨b.cartanMatrix.truncatedColumnReflections s c,
      b.mapsTo_truncatedColumnReflections_almostPosCoefficients s hs c.property⟩
  let hf : Function.Involutive f := fun c ↦
    Subtype.ext (b.cartanMatrix.truncatedColumnReflections_involutive s hs c)
  (b.almostPosCoefficientEquiv.trans (hf.toPerm f)).trans b.almostPosCoefficientEquiv.symm

/-- The coefficients of the image root are given by the simultaneous truncated update. -/
theorem rootCoefficients_almostPosRootReflection_apply (s : Finset b.support)
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0)
    (r : b.almostPosRoots) :
    b.rootCoefficients (b.almostPosRootReflection s hs r : ι) =
      b.cartanMatrix.truncatedColumnReflections s (b.rootCoefficients r) := by
  rw [← b.coe_almostPosCoefficientEquiv_apply (b.almostPosRootReflection s hs r)]
  simp [almostPosRootReflection, Function.Involutive.toPerm]

/-- The colour-class action is an involution on almost-positive roots. -/
theorem almostPosRootReflection_involutive (s : Finset b.support)
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0) :
    Function.Involutive (b.almostPosRootReflection s hs) := by
  intro r
  apply Subtype.ext
  apply b.rootCoefficients_injective
  simp only [rootCoefficients_almostPosRootReflection_apply,
    Matrix.truncatedColumnReflections_truncatedColumnReflections _ _ hs]

/-- A selected negative simple root is sent to its positive simple root. -/
theorem coe_almostPosRootReflection_negativeSimple_of_mem {s : Finset b.support}
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0)
    {i : b.support} (hi : i ∈ s) :
    (b.almostPosRootReflection s hs (b.almostPosNegativeSimple i) : ι) = i := by
  apply b.rootCoefficients_injective
  simp only [rootCoefficients_almostPosRootReflection_apply, coe_almostPosNegativeSimple,
    rootCoefficients_reflectionPerm_self, rootCoefficients_coe,
    Matrix.truncatedColumnReflections_neg_single_of_mem _ hi]

/-- A negative simple root outside the selected class is fixed. -/
theorem almostPosRootReflection_negativeSimple_of_notMem {s : Finset b.support}
    (hs : (s : Set b.support).Pairwise fun i j ↦ b.cartanMatrix j i = 0)
    {i : b.support} (hi : i ∉ s) :
    b.almostPosRootReflection s hs (b.almostPosNegativeSimple i) = b.almostPosNegativeSimple i := by
  apply Subtype.ext
  apply b.rootCoefficients_injective
  simp only [rootCoefficients_almostPosRootReflection_apply, coe_almostPosNegativeSimple,
    rootCoefficients_reflectionPerm_self, rootCoefficients_coe,
    Matrix.truncatedColumnReflections_neg_single_of_notMem _ hi]

end RootPairing.Base
