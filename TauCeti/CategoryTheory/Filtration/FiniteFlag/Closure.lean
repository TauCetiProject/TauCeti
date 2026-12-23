/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Extension
public import TauCeti.CategoryTheory.Exact.ExtensionClosed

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

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P Q : ObjectProperty C} {X : C}

/-- The object property of admitting a finite flag for `E` all of whose factors satisfy `P`. -/
def hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∃ n, Nonempty (FiniteFlag E P X n)

/-- Forget the length and the particular choice of flag. -/
lemma FiniteFlag.hasFiniteFlag {n : ℕ} (F : FiniteFlag E P X n) : E.hasFiniteFlag P X :=
  ⟨n, ⟨F⟩⟩

/-- A witness for the flag property gives a length and a flag of that length. -/
lemma prop_hasFiniteFlag_iff (E : ExactStructure C) (P : ObjectProperty C) (X : C) :
    E.hasFiniteFlag P X ↔ ∃ n, Nonempty (FiniteFlag E P X n) := Iff.rfl

instance (E : ExactStructure C) (P : ObjectProperty C) : (E.hasFiniteFlag P).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (FiniteFlag.nil E P (isZero_zero C)).hasFiniteFlag⟩

/-- Enlarging the class of allowed factors preserves the existence of a flag. -/
lemma hasFiniteFlag_monotone (E : ExactStructure C) : Monotone (E.hasFiniteFlag) := by
  rintro P Q h X ⟨n, ⟨F⟩⟩
  exact (F.ofLE h).hasFiniteFlag

/-- Extensivity of `hasFiniteFlag`. For the one-step flag itself, see `FiniteFlag.single`. -/
@[simp]
lemma le_hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) :
    P ≤ E.hasFiniteFlag P :=
  fun _ hX ↦ (FiniteFlag.single E hX).hasFiniteFlag

/-- If each chosen factor of the given flag has a flag by `Q`, so does the whole object. -/
lemma FiniteFlag.hasFiniteFlag_of_factors {n : ℕ} (F : FiniteFlag E P X n)
    (h : ∀ i, E.hasFiniteFlag Q (F.piece i)) : E.hasFiniteFlag Q X := by
  choose k hk using h
  exact (F.refinement (fun i ↦ (hk i).some)).hasFiniteFlag

/-- To prove a property for all objects filtered by `P`, start with zero objects and
extend a previously treated object by one factor in `P`. -/
@[elab_as_elim]
lemma hasFiniteFlag.induction_on {motive : C → Prop} (hX : E.hasFiniteFlag P X)
    (zero : ∀ {Z : C}, IsZero Z → motive Z)
    (step : ∀ {S : ShortComplex C}, E.Conflation S →
      motive S.X₁ → P S.X₃ → motive S.X₂) : motive X := by
  obtain ⟨n, ⟨F⟩⟩ := hX
  exact F.induction_on (motive := fun _ ↦ motive) zero (fun hS ↦ step hS)

/-- Objects admitting flags with factors in `P` are closed under extensions for `E`. -/
lemma isExtensionClosed_hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) :
    E.IsExtensionClosed (E.hasFiniteFlag P) where
  prop_X₂ := by
    rintro S hS ⟨m, ⟨F⟩⟩ ⟨n, ⟨G⟩⟩
    exact (F.append hS G).hasFiniteFlag

instance (E : ExactStructure C) (P : ObjectProperty C) :
    (E.hasFiniteFlag P).IsClosedUnderIsomorphisms :=
  (E.isExtensionClosed_hasFiniteFlag P).isClosedUnderIsomorphisms

/-- This closure supplies the binary biproducts for the induced exact structure on
the full subcategory of filtered objects. -/
instance (E : ExactStructure C) (P : ObjectProperty C) :
    (E.hasFiniteFlag P).IsClosedUnderBinaryProducts :=
  (E.isExtensionClosed_hasFiniteFlag P).isClosedUnderBinaryProducts

/-- Finite coproducts of filtered objects are filtered. -/
instance (E : ExactStructure C) (P : ObjectProperty C) :
    (E.hasFiniteFlag P).IsClosedUnderFiniteCoproducts :=
  (E.isExtensionClosed_hasFiniteFlag P).isClosedUnderFiniteCoproducts

section Abelian

variable {A : Type*} [Category* A] [Abelian A]

/-- For the canonical abelian exact structure, a flag of prescribed length exists precisely
when there is an exhaustive filtration from zero whose successive cokernels satisfy `P`.
Isomorphism closure allows the chosen factors to be replaced by these cokernels. -/
theorem FiniteFlag.nonempty_abelian_iff {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    {Y : A} {n : ℕ} :
    Nonempty (FiniteFlag (ExactStructure.abelian A) P Y n) ↔
      ∃ F : Filtration Y (Fin (n + 1)), IsZero (F.obj 0) ∧ IsIso (F.ι.app (Fin.last n)) ∧
        ∀ i : Fin n, P (cokernel (F.flagStep i)) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨F.filtration, F.bottom, F.top, fun i ↦ ?_⟩
    have h := (ExactStructure.abelian A).isKernelCokernelPair _ (F.conflation i)
    let e := h.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel (F.filtration.flagStep i))
    exact P.prop_of_iso e (F.factor i)
  · rintro ⟨F, h₀, h₁, h⟩
    have (i : Fin n) : Mono (F.flagStep i) := mono_of_mono_fac (F.flagStep_ι_app i)
    exact ⟨⟨F, h₀, h₁, fun i ↦ cokernel (F.flagStep i), fun i ↦ cokernel.π (F.flagStep i),
      fun i ↦ cokernel.condition _, fun i ↦ ExactStructure.abelian_conflation_of_mono _, h⟩⟩

/-- The usual short exact sequences preserve existence of flags in an abelian category. -/
instance (P : ObjectProperty A) :
    ((ExactStructure.abelian A).hasFiniteFlag P).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).mp
    ((ExactStructure.abelian A).isExtensionClosed_hasFiniteFlag P)

end Abelian

/-- Every extension-closed class containing zero and the allowed factors contains
all objects filtered by those factors. -/
lemma hasFiniteFlag_le [Q.ContainsZero] (hQ : E.IsExtensionClosed Q) (h : P ≤ Q) :
    E.hasFiniteFlag P ≤ Q := by
  have := hQ.isClosedUnderIsomorphisms
  intro X hX
  exact hX.induction_on (motive := Q) Q.prop_of_isZero
    (fun hS h₁ h₃ ↦ hQ.prop_X₂ hS h₁ (h _ h₃))

/-- Finite flags generate the least extension-closed class containing zero and `P`. -/
lemma hasFiniteFlag_le_iff [Q.ContainsZero] (hQ : E.IsExtensionClosed Q) :
    E.hasFiniteFlag P ≤ Q ↔ P ≤ Q :=
  ⟨(E.le_hasFiniteFlag P).trans, hasFiniteFlag_le hQ⟩

/-- An extension-closed class containing zero is unchanged by taking finite flags. -/
lemma hasFiniteFlag_eq_self (E : ExactStructure C) (P : ObjectProperty C) [P.ContainsZero]
    (hP : E.IsExtensionClosed P) : E.hasFiniteFlag P = P :=
  le_antisymm (hasFiniteFlag_le hP le_rfl) (E.le_hasFiniteFlag P)

/-- Allowing isomorphic copies of factors does not change the filtered objects. -/
@[simp]
lemma hasFiniteFlag_isoClosure (E : ExactStructure C) (P : ObjectProperty C) :
    E.hasFiniteFlag P.isoClosure = E.hasFiniteFlag P :=
  le_antisymm (hasFiniteFlag_le (E.isExtensionClosed_hasFiniteFlag P)
    ((P.isoClosure_le_iff _).mpr (E.le_hasFiniteFlag P)))
    (E.hasFiniteFlag_monotone P.le_isoClosure)

/-- Idempotence of `hasFiniteFlag`. For refinement of a given flag with specified flags
on its factors, see `FiniteFlag.refinement`. -/
@[simp]
lemma hasFiniteFlag_hasFiniteFlag (E : ExactStructure C) (P : ObjectProperty C) :
    E.hasFiniteFlag (E.hasFiniteFlag P) = E.hasFiniteFlag P :=
  E.hasFiniteFlag_eq_self (E.hasFiniteFlag P) (E.isExtensionClosed_hasFiniteFlag P)

namespace hasFiniteFlag

variable {ι κ : Type*} {Θ : ι → C} {Ψ : κ → C}

/-- Each member of a family admits a flag by that family. -/
theorem of_label (E : ExactStructure C) (Θ : ι → C) (i : ι) :
    E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure (Θ i) :=
  E.le_hasFiniteFlag _ _ ((ObjectProperty.ofObj Θ).le_isoClosure _ ⟨i⟩)

/-- Pass from a flag by `Θ` to a flag by `Ψ` by filtering the representatives. -/
theorem of_factors (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (hf : ∀ i, E.hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure (Θ i)) :
    E.hasFiniteFlag (ObjectProperty.ofObj Ψ).isoClosure X := by
  apply hasFiniteFlag_le (E.isExtensionClosed_hasFiniteFlag _) _ X hX
  rwa [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]

end hasFiniteFlag

end TauCeti.ExactStructure
