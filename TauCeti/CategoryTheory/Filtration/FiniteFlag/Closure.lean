/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Extension
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Objects with finite flags

For an exact structure `E`, the objects admitting a finite flag with factors in `P` form the
least class containing zero and `P` and closed under extensions for `E`. A flag whose factors
themselves admit such flags can be refined to a single flag with factors in `P`.

Binary biproducts are split extensions in every exact structure. Together with the empty flag,
this gives closure under finite coproducts of objects admitting finite flags with factors in `P`.

For minimality see Enomoto, *Schur’s lemma for exact categories implies abelian*, Lemma 3.3.
The empty flag accounts for the zero object even if the allowed class is empty.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits TauCeti ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P Q : ObjectProperty C} {X : C}

/-- The object property of admitting a finite flag for `E` all of whose factors satisfy `P`. -/
def hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∃ n, Nonempty (FiniteFlag E P X n)

/-- Forget the length and the particular choice of flag. -/
lemma FiniteFlag.hasFiniteFlag {n : ℕ} (F : FiniteFlag E P X n) : P.hasFiniteFlag E X :=
  ⟨n, ⟨F⟩⟩

/-- A witness for the flag property gives a length and a flag of that length. -/
lemma prop_hasFiniteFlag_iff (E : ExactStructure C) (P : ObjectProperty C) (X : C) :
    P.hasFiniteFlag E X ↔ ∃ n, Nonempty (FiniteFlag E P X n) := Iff.rfl

instance (E : ExactStructure C) (P : ObjectProperty C) : (P.hasFiniteFlag E).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (FiniteFlag.nil E P (isZero_zero C)).hasFiniteFlag⟩

instance (E : ExactStructure C) (P : ObjectProperty C) :
    (P.hasFiniteFlag E).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro X Y e ⟨n, ⟨F⟩⟩
    exact (F.ofIso e).hasFiniteFlag

/-- Enlarging the class of allowed factors preserves the existence of a flag. -/
lemma hasFiniteFlag_monotone (h : P ≤ Q) : P.hasFiniteFlag E ≤ Q.hasFiniteFlag E := by
  rintro X ⟨n, ⟨F⟩⟩
  exact (F.mono h).hasFiniteFlag

/-- A one-step flag realizes every allowed factor. -/
@[simp]
lemma le_hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) :
    P ≤ P.hasFiniteFlag E :=
  fun _ hX ↦ (FiniteFlag.single E hX).hasFiniteFlag

/-- If each chosen factor of the given flag has a flag by `Q`, so does the whole object. -/
lemma FiniteFlag.hasFiniteFlag_of_factors {n : ℕ} (F : FiniteFlag E P X n)
    (h : ∀ i, Q.hasFiniteFlag E (F.piece i)) : Q.hasFiniteFlag E X := by
  choose k hk using h
  exact (F.refinement (fun i ↦ (hk i).some)).hasFiniteFlag

/-- To prove a property for all objects filtered by `P`, start with zero objects and
extend a previously treated object by one factor in `P`. -/
@[elab_as_elim]
lemma hasFiniteFlag.induction_on {motive : C → Prop} (hX : P.hasFiniteFlag E X)
    (zero : ∀ {Z : C}, IsZero Z → motive Z)
    (step : ∀ {S : ShortComplex C}, E.Conflation S →
      motive S.X₁ → P S.X₃ → motive S.X₂) : motive X := by
  obtain ⟨n, ⟨F⟩⟩ := hX
  exact F.induction_on (motive := fun _ ↦ motive) zero (fun hS ↦ step hS)

/-- Objects admitting flags with factors in `P` are closed under extensions for `E`. -/
lemma hasFiniteFlag_isExtensionClosed (E : ExactStructure C) (P : ObjectProperty C) :
    E.IsExtensionClosed (P.hasFiniteFlag E) where
  prop_X₂ := by
    rintro S hS ⟨m, ⟨F⟩⟩ ⟨n, ⟨G⟩⟩
    exact (F.append hS G).hasFiniteFlag

/-- This closure supplies the binary biproducts for the induced exact structure on
the full subcategory of filtered objects. -/
instance (E : ExactStructure C) (P : ObjectProperty C) :
    (P.hasFiniteFlag E).IsClosedUnderBinaryProducts :=
  (P.hasFiniteFlag_isExtensionClosed E).isClosedUnderBinaryProducts

section Abelian

variable {A : Type*} [Category* A] [Abelian A]

/-- For the canonical abelian exact structure, a flag of prescribed length exists precisely
when there is an exhaustive filtration from zero whose successive cokernels satisfy `P`.
Isomorphism closure allows the chosen factors to be replaced by these cokernels. -/
theorem FiniteFlag.nonempty_abelian_iff {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    {Y : A} {n : ℕ} :
    Nonempty (FiniteFlag (ExactStructure.abelian A) P Y n) ↔
      ∃ F : Filtration Y (Fin (n + 1)), IsZero (F.obj 0) ∧ IsIso (F.ι.app (Fin.last n)) ∧
        ∀ i, P (cokernel (F.flagStep i)) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨F.filtration, F.bottom, F.top, fun i ↦ ?_⟩
    have h := (ExactStructure.abelian A).isKernelCokernelPair _ (F.conflation i)
    let e := h.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel (F.filtration.flagStep i))
    exact P.prop_of_iso e (F.factor i)
  · rintro ⟨F, h₀, h₁, h⟩
    exact ⟨⟨F, h₀, h₁, fun i ↦ cokernel (F.flagStep i), fun i ↦ cokernel.π (F.flagStep i),
      fun i ↦ cokernel.condition _, fun i ↦ ExactStructure.abelian_conflation_of_mono _, h⟩⟩

/-- The usual short exact sequences preserve existence of flags in an abelian category. -/
instance (P : ObjectProperty A) :
    (P.hasFiniteFlag (ExactStructure.abelian A)).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).mp (P.hasFiniteFlag_isExtensionClosed _)

end Abelian

/-- Finite coproducts of filtered objects are filtered. -/
instance (E : ExactStructure C) (P : ObjectProperty C) :
    (P.hasFiniteFlag E).IsClosedUnderFiniteCoproducts := by
  let Q := P.hasFiniteFlag E
  have : Q.IsClosedUnderBinaryCoproducts := by
    refine ⟨?_⟩
    rintro X ⟨p⟩
    refine Q.prop_of_iso ?_
      ((P.hasFiniteFlag_isExtensionClosed E).prop_biprod
        (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact (BinaryBiproduct.isColimit _ _).coconePointsIsoOfNatIso p.isColimit
      (diagramIsoPair p.diag).symm
  have := hasFiniteCoproducts_of_has_binary_and_initial (C := C)
  exact .mk'

/-- Every extension-closed class containing zero and the allowed factors contains
all objects filtered by those factors. -/
lemma hasFiniteFlag_le [Q.ContainsZero] (hQ : E.IsExtensionClosed Q) (h : P ≤ Q) :
    P.hasFiniteFlag E ≤ Q := by
  have := hQ.isClosedUnderIsomorphisms
  intro X hX
  exact hX.induction_on (motive := Q) Q.prop_of_isZero
    (fun hS h₁ h₃ ↦ hQ.prop_X₂ hS h₁ (h _ h₃))

/-- Finite flags generate the least extension-closed class containing zero and `P`. -/
lemma hasFiniteFlag_le_iff [Q.ContainsZero] (hQ : E.IsExtensionClosed Q) :
    P.hasFiniteFlag E ≤ Q ↔ P ≤ Q :=
  ⟨(P.le_hasFiniteFlag E).trans, hasFiniteFlag_le hQ⟩

/-- An extension-closed class containing zero is unchanged by taking finite flags. -/
lemma hasFiniteFlag_eq_self (P : ObjectProperty C) [P.ContainsZero]
    (hP : E.IsExtensionClosed P) : P.hasFiniteFlag E = P :=
  le_antisymm (hasFiniteFlag_le hP le_rfl) (P.le_hasFiniteFlag E)

/-- A flag by objects filtered by `P` can be refined to a flag by `P`. -/
@[simp]
lemma hasFiniteFlag_hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) :
    (P.hasFiniteFlag E).hasFiniteFlag E = P.hasFiniteFlag E :=
  (P.hasFiniteFlag E).hasFiniteFlag_eq_self (P.hasFiniteFlag_isExtensionClosed E)

end CategoryTheory.ObjectProperty
