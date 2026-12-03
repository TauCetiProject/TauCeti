/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Resolution.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Exact

/-!
# The Euler class of a finite resolution

For a finite `P`-resolution of an object `X` of an exact category, the *Euler class* is the
alternating sum

```text
[Q₀] - [Q₁] + ⋯ + (-1)ⁿ⁻¹ [Qₙ₋₁] + (-1)ⁿ [Kₙ]
```

of the classes of its resolving terms and its last syzygy in exact `K₀`. The conflation relation
telescopes the alternating sum, so the Euler class of a resolution of `X` is `[X]`. This is the
computation that makes the Euler class independent of the chosen resolution -- of its length, of
zero padding, and of every other choice -- and it is the first half of Weibel's resolution
theorem: it exhibits `[X]` as an integral combination of classes of objects satisfying `P`, so
those classes generate exact `K₀` as soon as every object admits a finite `P`-resolution.

For a property consisting of projectives, the second half — injectivity of the comparison map from
the exact `K₀` of the full subcategory on `P` — is proved by Schanuel's and the horseshoe lemmas
in `TauCeti/CategoryTheory/GrothendieckGroup/ProjectiveResolution.lean`; see
`TauCeti.ExactStructure.resolutionEquiv`. For a resolving subcategory it is proved with pullbacks
of deflations and dimension shifting in `TauCeti/CategoryTheory/GrothendieckGroup/Resolving.lean`;
see `TauCeti.ExactStructure.IsResolving.resolutionEquiv`.

The class of an object itself, as opposed to that of a resolution, is defined here by choosing one
of its finite `P`-resolutions; each of those two files removes the choice from its own
independence theorem.

## Main definitions

* `TauCeti.ExactStructure.FiniteResolution.eulerClass`: the alternating class of a finite
  resolution in ambient exact `K₀`.
* `TauCeti.ExactStructure.FiniteResolution.eulerClassFullSubcategory`: the alternating class in
  the exact `K₀` of an extension-closed full subcategory containing the resolution terms.
* `TauCeti.ExactStructure.eulerClassOf`: the alternating class, in that same `K₀`, of a chosen
  finite `P`-resolution of an object admitting one.

## Main results

* `TauCeti.ExactStructure.FiniteResolution.eulerClass_eq_of`: the Euler class of a resolution of
  `X` is the class of `X`; `TauCeti.ExactStructure.FiniteResolution.eulerClass_eq_eulerClass` is
  the resulting independence of the resolution.
* `TauCeti.ExactStructure.eulerClassOf_eq_of_forall_eulerClassFullSubcategory_eq`: a resolution
  whose alternating class is shared by every finite `P`-resolution of the same object computes
  `TauCeti.ExactStructure.eulerClassOf`.
* `TauCeti.ExactStructure.FiniteResolution.eulerClassFullSubcategory_map`: the Euler class of the
  image of a finite resolution under a conflation-exact functor is the alternating sum of the
  classes of the images of its terms.
* `TauCeti.ExactK0.mem_propClasses_iff`: membership in the generator set `propClasses E P` is
  being the class of an object satisfying `P`.
* `TauCeti.ExactK0.closure_propClasses_eq_top`: if every object admits a finite `P`-resolution,
  the classes of the objects satisfying `P` generate exact `K₀`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Theorem 7.6 and Lemma 7.6.1, the resolution theorem and the telescoping computation of the
  Euler class used here.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C}

namespace ExactStructure.FiniteResolution

section Ambient

variable [EssentiallySmall.{w} C]

/-- The Euler class of a finite `P`-resolution: the alternating sum of the classes of its
resolving terms, ending with the class of its last syzygy. -/
noncomputable def eulerClass :
    ∀ {X : C}, E.FiniteResolution P X → ExactK0 E
  | X, .base _ => ExactK0.of X
  | _, .step (Q := Q) _ _ _ _ _ r => ExactK0.of Q - r.eulerClass

@[simp] theorem eulerClass_base {X : C} (hX : P X) :
    (base (E := E) hX).eulerClass = ExactK0.of X := (rfl)

@[simp] theorem eulerClass_step {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : E.FiniteResolution P K) :
    (step hQ i p zero hp r).eulerClass = ExactK0.of Q - r.eulerClass := (rfl)

/-- **The Euler class of a resolution of `X` is the class of `X`.** The conflation relation
telescopes the alternating sum. -/
theorem eulerClass_eq_of {X : C} (r : E.FiniteResolution P X) :
    r.eulerClass = ExactK0.of X := by
  induction r with
  | base hX => rfl
  | step hQ i p zero hp r ih =>
      rw [eulerClass_step, ih, ExactK0.of_eq_add_of_conflation zero hp]
      abel

/-- The Euler class does not depend on the resolution: any two finite `P`-resolutions of the same
object have the same Euler class, whatever their lengths. -/
theorem eulerClass_eq_eulerClass {X : C} (r s : E.FiniteResolution P X) :
    r.eulerClass = s.eulerClass := by
  rw [eulerClass_eq_of, eulerClass_eq_of]

@[simp] theorem eulerClass_ofIso [P.IsClosedUnderIsomorphisms] {X Y : C} (e : X ≅ Y)
    (r : E.FiniteResolution P X) : (ofIso e r).eulerClass = r.eulerClass := by
  rw [eulerClass_eq_of, eulerClass_eq_of, ExactK0.of_congr e]

@[simp] theorem eulerClass_zeroPad [P.IsClosedUnderIsomorphisms] [P.ContainsZero] {X : C}
    (r : E.FiniteResolution P X) : r.zeroPad.eulerClass = r.eulerClass := by
  rw [eulerClass_eq_of, eulerClass_eq_of]

@[simp] theorem eulerClass_pad [P.IsClosedUnderIsomorphisms] [P.ContainsZero] {X : C}
    (r : E.FiniteResolution P X) (n : ℕ) : (r.pad n).eulerClass = r.eulerClass := by
  rw [eulerClass_eq_of, eulerClass_eq_of]

@[simp] theorem eulerClass_biprod [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts]
    {X Y : C} (r : E.FiniteResolution P X) (s : E.FiniteResolution P Y) :
    (r.biprod s).eulerClass = r.eulerClass + s.eulerClass := by
  rw [eulerClass_eq_of, eulerClass_eq_of, eulerClass_eq_of, ExactK0.of_biprod]

end Ambient

section FullSubcategory

variable [LocallySmall.{w} C] [ObjectProperty.EssentiallySmall.{w} P]
  [P.ContainsZero] [P.IsClosedUnderBinaryProducts]

/-- A property containing a zero object and closed under binary products is automatically
replete, by `CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_containsZero`. -/
local instance : P.IsClosedUnderIsomorphisms :=
  ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P

variable (hP : E.IsExtensionClosed P)

/-- **The Euler class of a finite `P`-resolution in the `K₀` of the full subcategory on `P`**: the
alternating sum `[Q₀] - [Q₁] + ⋯ + (-1)ⁿ [Kₙ]` of the classes of its resolving terms and its last
syzygy, all of which satisfy `P`, formed in the exact `K₀` of the exact structure induced on the
full subcategory on `P`.

Unlike `TauCeti.ExactStructure.FiniteResolution.eulerClass`, which lives in the `K₀` of the
ambient category and telescopes to `[X]`, this class carries genuine information: nothing in the
subcategory relates it to `X`. When `P` consists of projectives, its independence of the chosen
resolution is
`TauCeti.ExactStructure.FiniteResolution.eulerClassFullSubcategory_eq_eulerClassFullSubcategory`.
-/
noncomputable def eulerClassFullSubcategory :
    ∀ {X : C}, E.FiniteResolution P X → ExactK0 (E.fullSubcategory P hP)
  | _, .base hX => ExactK0.of ⟨_, hX⟩
  | _, .step (Q := Q) hQ _ _ _ _ r =>
      ExactK0.of ⟨Q, hQ⟩ - eulerClassFullSubcategory r

@[simp] theorem eulerClassFullSubcategory_base {X : C} (hX : P X) :
    (base (E := E) hX).eulerClassFullSubcategory hP = ExactK0.of ⟨X, hX⟩ := (rfl)

@[simp] theorem eulerClassFullSubcategory_step {K Q X : C} (hQ : P Q) (i : K ⟶ Q) (p : Q ⟶ X)
    (zero : i ≫ p = 0) (hp : E.Conflation (ShortComplex.mk i p zero))
    (r : E.FiniteResolution P K) :
    (step hQ i p zero hp r).eulerClassFullSubcategory hP =
      ExactK0.of ⟨Q, hQ⟩ - r.eulerClassFullSubcategory hP := (rfl)

@[simp] theorem eulerClassFullSubcategory_ofIso {X Y : C} (e : X ≅ Y)
    (r : E.FiniteResolution P X) :
    (ofIso e r).eulerClassFullSubcategory hP = r.eulerClassFullSubcategory hP := by
  cases r with
  | base hX =>
      rw [ofIso_base, eulerClassFullSubcategory_base, eulerClassFullSubcategory_base]
      exact ExactK0.of_congr (ObjectProperty.isoMk _ e.symm :
        (⟨Y, P.prop_of_iso e hX⟩ : P.FullSubcategory) ≅ ⟨X, hX⟩)
  | step hQ i p zero hp r =>
      rw [ofIso_step, eulerClassFullSubcategory_step, eulerClassFullSubcategory_step]

/-- Padding a finite resolution by one trivial conflation does not change its Euler class. -/
@[simp] theorem eulerClassFullSubcategory_zeroPad {X : C} (r : E.FiniteResolution P X) :
    r.zeroPad.eulerClassFullSubcategory hP = r.eulerClassFullSubcategory hP := by
  induction r with
  | base hX =>
      have hzero : IsZero (⟨0, P.prop_zero⟩ : P.FullSubcategory) :=
        IsZero.of_full_of_faithful_of_isZero P.ι _ (isZero_zero C)
      rw [zeroPad_base, eulerClassFullSubcategory_step, eulerClassFullSubcategory_base,
        eulerClassFullSubcategory_base, ExactK0.of_eq_zero_of_isZero hzero, sub_zero]
  | step hQ i p zero hp r ih =>
      rw [zeroPad_step, eulerClassFullSubcategory_step, eulerClassFullSubcategory_step, ih]

/-- Padding a finite resolution by any number of trivial conflations does not change its Euler
class. -/
@[simp] theorem eulerClassFullSubcategory_pad {X : C} (r : E.FiniteResolution P X) (n : ℕ) :
    (r.pad n).eulerClassFullSubcategory hP = r.eulerClassFullSubcategory hP := by
  induction n with
  | zero => rw [pad_zero]
  | succ n ih => rw [pad_succ, eulerClassFullSubcategory_zeroPad, ih]

@[simp] theorem eulerClassFullSubcategory_biprod {X Y : C} (r : E.FiniteResolution P X)
    (s : E.FiniteResolution P Y) :
    (r.biprod s).eulerClassFullSubcategory hP =
      r.eulerClassFullSubcategory hP + s.eulerClassFullSubcategory hP := by
  induction r generalizing Y with
  | @base X hX =>
      cases s with
      | @base Y hY =>
          rw [biprod_base_base, eulerClassFullSubcategory_base, eulerClassFullSubcategory_base,
            eulerClassFullSubcategory_base]
          exact ExactK0.of_biprod_fullSubcategory hP hX hY
      | @step K Q Y hQ i p zero hp s =>
          simp only [biprod_base_step, eulerClassFullSubcategory]
          rw [eulerClassFullSubcategory_ofIso,
            ExactK0.of_biprod_fullSubcategory hP hX hQ]
          abel
  | @step K Q X hQ i p zero hp r ih =>
      cases s with
      | @base Y hY =>
          simp only [biprod_step_base, eulerClassFullSubcategory]
          rw [eulerClassFullSubcategory_ofIso,
            ExactK0.of_biprod_fullSubcategory hP hQ hY]
          abel
      | @step K' Q' Y hQ' i' p' zero' hp' s =>
          simp only [biprod_step_step, eulerClassFullSubcategory]
          rw [ih, ExactK0.of_biprod_fullSubcategory hP hQ hQ']
          abel

variable [EssentiallySmall.{w} C]

/-- Mapping the Euler class of a finite resolution along the full-subcategory inclusion gives its
Euler class in the ambient exact Grothendieck group. -/
@[simp] theorem map_eulerClassFullSubcategory {X : C} (r : E.FiniteResolution P X) :
    ExactK0.map P.ι (E.isConflationExact_ι hP) (r.eulerClassFullSubcategory hP) = r.eulerClass := by
  induction r with
  | base hX => rw [eulerClassFullSubcategory_base, ExactK0.map_of, eulerClass_base]; rfl
  | step hQ i p zero hp r ih =>
      rw [eulerClassFullSubcategory_step, map_sub, ExactK0.map_of, ih, eulerClass_step]
      rfl

end FullSubcategory

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] [LocallySmall.{w'} D] {E' : ExactStructure D} {P' : ObjectProperty D}
  [ObjectProperty.EssentiallySmall.{w'} P'] [P'.ContainsZero] [P'.IsClosedUnderBinaryProducts]
  {F : C ⥤ D} [F.Additive] {X : C}

/-- **The Euler class of an image resolution.** Applying a conflation-exact functor carrying `P`
into `P'` to a finite `P`-resolution gives a finite `P'`-resolution whose Euler class is the
alternating sum of the classes of the images of the terms. -/
theorem eulerClassFullSubcategory_map (hP' : E'.IsExtensionClosed P')
    (hF : E.IsConflationExact E' F) (hPP' : P ≤ P'.inverseImage F)
    (r : E.FiniteResolution P X) :
    (r.map hF hPP').eulerClassFullSubcategory hP' =
      r.foldAlternating fun Z hZ => ExactK0.of (⟨F.obj Z, hPP' Z hZ⟩ : P'.FullSubcategory) := by
  induction r with
  | base hX => simp
  | step hQ i p zero hp r ih => simp [ih]

end Map

end ExactStructure.FiniteResolution

namespace ExactStructure

section EulerClassOf

variable [LocallySmall.{w} C] [ObjectProperty.EssentiallySmall.{w} P]
  [P.ContainsZero] [P.IsClosedUnderBinaryProducts]

/-- A property containing a zero object and closed under binary products is automatically
replete, by `CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_containsZero`. -/
local instance : P.IsClosedUnderIsomorphisms :=
  ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P

variable (hP : E.IsExtensionClosed P)

/-- **The Euler class of an object of finite `P`-dimension**, in the exact `K₀` of the structure
induced on the full subcategory on `P`: the alternating class of some, hence when `P` consists of
`E`-projectives, by `TauCeti.ExactStructure.eulerClassOf_eq`, or when `P` is resolving, by
`TauCeti.ExactStructure.IsResolving.eulerClassOf_eq`, of any, finite `P`-resolution of it. -/
noncomputable def eulerClassOf {X : C} (hX : E.admitsFiniteResolution P X) :
    ExactK0 (E.fullSubcategory P hP) :=
  ((E.admitsFiniteResolution_iff P).mp hX).some.eulerClassFullSubcategory hP

/-- If every finite `P`-resolution of `X` has the same alternating class as the resolution `r`,
then `r` computes `TauCeti.ExactStructure.eulerClassOf`. -/
theorem eulerClassOf_eq_of_forall_eulerClassFullSubcategory_eq {X : C}
    (hX : E.admitsFiniteResolution P X) (r : E.FiniteResolution P X)
    (h : ∀ s : E.FiniteResolution P X,
      s.eulerClassFullSubcategory hP = r.eulerClassFullSubcategory hP) :
    E.eulerClassOf hP hX = r.eulerClassFullSubcategory hP :=
  h _

end EulerClassOf

end ExactStructure

namespace ExactK0

variable [EssentiallySmall.{w} C]

variable (E P) in
/-- The classes of the objects satisfying `P`, as a subset of exact `K₀`. -/
noncomputable def propClasses : Set (ExactK0 E) := (ExactK0.of (E := E)) '' {X : C | P X}

/-- Membership in the generator set `propClasses E P`: an element of exact `K₀` lies in it
exactly when it is the class of an object satisfying `P`. -/
@[simp] theorem mem_propClasses_iff {x : ExactK0 E} :
    x ∈ propClasses E P ↔ ∃ Q : C, P Q ∧ (ExactK0.of Q : ExactK0 E) = x := by
  simp [propClasses]

/-- The class of an object satisfying `P` is one of the generators `propClasses E P`. -/
theorem of_mem_propClasses {Q : C} (hQ : P Q) : (ExactK0.of Q : ExactK0 E) ∈ propClasses E P :=
  ⟨Q, hQ, rfl⟩

/-- The class of an object admitting a finite `P`-resolution is an integral combination of
classes of objects satisfying `P`. -/
theorem of_mem_closure_propClasses {X : C} (hX : E.admitsFiniteResolution P X) :
    (ExactK0.of X : ExactK0 E) ∈ AddSubgroup.closure (propClasses E P) := by
  refine E.admitsFiniteResolution_induction (P := P)
    (motive := fun X => (ExactK0.of X : ExactK0 E) ∈ AddSubgroup.closure (propClasses E P))
    (fun Q hQ => AddSubgroup.subset_closure (of_mem_propClasses hQ)) ?_ hX
  intro K Q X hQ i p zero hp hK
  rw [of_eq_sub_of_conflation (S := ShortComplex.mk i p zero) hp] at hK
  have hQ' : (ExactK0.of Q : ExactK0 E) ∈ AddSubgroup.closure (propClasses E P) :=
    AddSubgroup.subset_closure (of_mem_propClasses hQ)
  simpa using AddSubgroup.sub_mem _ hQ' hK

variable (E P) in
/-- **The generating half of the resolution theorem.** If every object of `C` admits a finite
`P`-resolution, then the classes of the objects satisfying `P` generate exact `K₀`. -/
theorem closure_propClasses_eq_top (h : ∀ X : C, E.admitsFiniteResolution P X) :
    AddSubgroup.closure (propClasses E P) = ⊤ := by
  rw [eq_top_iff, ← ExactK0.closure_range_of, AddSubgroup.closure_le]
  rintro _ ⟨X, rfl⟩
  exact of_mem_closure_propClasses (h X)

end ExactK0

end TauCeti
