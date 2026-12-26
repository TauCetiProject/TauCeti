/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Extension
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Objects with finite flags

For an exact structure `E`, the objects admitting a finite flag with factors in `P` form the
least class containing zero and `P` and closed under extensions for `E`. A flag whose factors
themselves admit such flags can be refined to a single flag with factors in `P`.

Binary biproducts are split extensions in every exact structure. Together with the empty flag,
this gives closure under finite coproducts of objects admitting finite flags with factors in `P`.

In an abelian category, every class that contains zero and `P` and is closed under extensions
contains the objects with such flags (`hasFiniteFlag_le_of_isClosedUnderExtensions`).

If every subobject of an object with `P` in an abelian category has a finite flag with factors in
`P`, then so does every subobject of an object with such a flag (`hasFiniteFlag_of_mono`), and the
same holds for quotients (`hasFiniteFlag_of_epi`). A simple object with a finite flag with factors
in `P` has `P`, if `P` is closed under isomorphisms (`hasFiniteFlag.prop_of_simple`).

For a family `L` of objects of an abelian category and a set `s` of indices, `filteredBy L s` is the
class of the objects with a finite filtration whose factors are isomorphic to objects `L σ` with
`σ ∈ s`. It is the least class that contains zero and these `L σ` and is closed under extensions
(`filteredBy_le_iff`). A simple object in it is isomorphic to one of these `L σ`
(`exists_iso_of_filteredBy`).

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

/-- If every subobject of an object with `P` has a finite flag with factors in `P`, then so does
every subobject of an object with such a flag. -/
theorem hasFiniteFlag_of_mono {P : ObjectProperty A}
    (hsub : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) [Mono f], P Y → (abelian A).hasFiniteFlag P X)
    {X Y : A} (f : X ⟶ Y) [Mono f] (hY : (abelian A).hasFiniteFlag P Y) :
    (abelian A).hasFiniteFlag P X := by
  revert X
  refine hY.induction_on (motive := fun Y => ∀ {X : A} (f : X ⟶ Y) [Mono f],
    (abelian A).hasFiniteFlag P X) ?_ ?_
  · intro Z hZ X f _
    exact ObjectProperty.prop_of_isZero _ (hZ.of_mono f)
  · intro S hS ih h₃ X f _
    have hS := (abelian_conflation S).mp hS
    have := hS.mono_f
    have hk : (kernel.ι (f ≫ S.g) ≫ f) ≫ S.g = 0 := by simp
    have : Mono (hS.exact.lift _ hk) := by
      have : Mono (hS.exact.lift _ hk ≫ S.f) := by rw [hS.exact.lift_f]; infer_instance
      exact mono_of_mono _ S.f
    exact ObjectProperty.prop_X₂_of_shortExact _
      (ShortComplex.exact_kernel (f ≫ S.g)).shortExact_factorThruImage
      (ih (hS.exact.lift _ hk)) (hsub (image.ι (f ≫ S.g)) h₃)

/-- If every quotient of an object with `P` has a finite flag with factors in `P`, then so does
every quotient of an object with such a flag. -/
theorem hasFiniteFlag_of_epi {P : ObjectProperty A}
    (hquot : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) [Epi f], P X → (abelian A).hasFiniteFlag P Y)
    {X Y : A} (f : X ⟶ Y) [Epi f] (hX : (abelian A).hasFiniteFlag P X) :
    (abelian A).hasFiniteFlag P Y := by
  revert Y
  refine hX.induction_on (motive := fun X => ∀ {Y : A} (f : X ⟶ Y) [Epi f],
    (abelian A).hasFiniteFlag P Y) ?_ ?_
  · intro Z hZ Y f _
    exact ObjectProperty.prop_of_isZero _ (hZ.of_epi f)
  · intro S hS ih h₃ Y f _
    have hS := (abelian_conflation S).mp hS
    have := hS.epi_g
    have hc : S.f ≫ f ≫ cokernel.π (image.ι (S.f ≫ f)) = 0 := by
      rw [← Category.assoc, ← image.fac_assoc (S.f ≫ f), cokernel.condition, comp_zero]
    have : Epi (hS.exact.desc _ hc) := by
      have : Epi (S.g ≫ hS.exact.desc _ hc) := by rw [hS.exact.g_desc]; infer_instance
      exact epi_of_epi S.g _
    have h₁ : (abelian A).hasFiniteFlag P (image (S.f ≫ f)) := ih (factorThruImage (S.f ≫ f))
    have h₂ : (abelian A).hasFiniteFlag P (cokernel (image.ι (S.f ≫ f))) :=
      hquot (hS.exact.desc _ hc) h₃
    exact ObjectProperty.prop_X₂_of_shortExact _ (cokernelSequence_shortExact _) h₁ h₂

/-- A simple object with a finite flag with factors in `P` has `P`, if `P` is closed under
isomorphisms. -/
theorem hasFiniteFlag.prop_of_simple {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    {X : A} [hX : Simple X] (h : (abelian A).hasFiniteFlag P X) : P X := by
  refine h.induction_on (motive := fun X => Simple X → P X) ?_ ?_ hX
  · intro Z hZ _
    exact absurd hZ (Simple.not_isZero _)
  · intro S hS ih h₃ _
    have hS := (abelian_conflation S).mp hS
    by_cases hg : S.g = 0
    · have := hS.mono_f
      have := hS.exact.epi_f hg
      have := isIso_of_mono_of_epi S.f
      have : Simple S.X₁ := .of_iso (asIso S.f)
      exact P.prop_of_iso (asIso S.f) (ih this)
    · have := hS.epi_g
      have := isIso_of_epi_of_ne_zero hg
      exact P.prop_of_iso (asIso S.g).symm h₃

end Abelian

/-- Every extension-closed class containing zero and the allowed factors contains
all objects filtered by those factors. -/
lemma hasFiniteFlag_le [Q.ContainsZero] (hQ : E.IsExtensionClosed Q) (h : P ≤ Q) :
    E.hasFiniteFlag P ≤ Q := by
  have := hQ.isClosedUnderIsomorphisms
  intro X hX
  exact hX.induction_on (motive := Q) Q.prop_of_isZero
    (fun hS h₁ h₃ ↦ hQ.prop_X₂ hS h₁ (h _ h₃))

/-- In an abelian category, a class that contains zero, is closed under extensions and contains the
objects with `P` contains every object with a finite flag with factors in `P`. -/
theorem hasFiniteFlag_le_of_isClosedUnderExtensions {A : Type*} [Category* A] [Abelian A]
    {P Q : ObjectProperty A} [Q.ContainsZero] [Q.IsClosedUnderExtensions] (h : P ≤ Q) :
    (abelian A).hasFiniteFlag P ≤ Q :=
  hasFiniteFlag_le ((isExtensionClosed_abelian_iff Q).mpr inferInstance) h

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

/-! ### Objects filtered by the members of a family -/

section Family

variable {A I : Type*} [Category* A] [Abelian A] {L : I → A} {s t : Set I}

/-- The objects of an abelian category with a finite filtration whose factors are isomorphic to
objects `L σ` with `σ ∈ s`. -/
abbrev filteredBy (L : I → A) (s : Set I) : ObjectProperty A :=
  (abelian A).hasFiniteFlag (ObjectProperty.ofObjOn L s)

/-- `filteredBy L s` grows with `s`. -/
theorem filteredBy_mono (h : s ⊆ t) : filteredBy L s ≤ filteredBy L t :=
  hasFiniteFlag_monotone _ (ObjectProperty.ofObjOn_monotone L h)

/-- The object `L σ` is filtered by the members of the family with index in `s`, for `σ ∈ s`. -/
theorem filteredBy_apply {σ : I} (hσ : σ ∈ s) : filteredBy L s (L σ) :=
  le_hasFiniteFlag _ _ _ (ObjectProperty.ofObjOn_apply L hσ)

/-- A class that contains zero and is closed under extensions contains the objects filtered by the
`L σ` with `σ ∈ s` if and only if it contains these `L σ`. -/
theorem filteredBy_le_iff {Q : ObjectProperty A} [Q.ContainsZero] [Q.IsClosedUnderExtensions] :
    filteredBy L s ≤ Q ↔ ∀ σ ∈ s, Q (L σ) := by
  have hQ : (abelian A).IsExtensionClosed Q := (isExtensionClosed_abelian_iff Q).mpr inferInstance
  have := hQ.isClosedUnderIsomorphisms
  rw [hasFiniteFlag_le_iff hQ, ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff,
    Subtype.forall]

/-- A simple object that is filtered by the `L σ` with `σ ∈ s` is isomorphic to one of them. -/
theorem exists_iso_of_filteredBy {X : A} [Simple X] (h : filteredBy L s X) :
    ∃ σ ∈ s, Nonempty (X ≅ L σ) :=
  (ObjectProperty.ofObjOn_iff L).mp h.prop_of_simple

end Family

end TauCeti.ExactStructure
