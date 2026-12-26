/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction
import TauCeti.CategoryTheory.Exact.ThreeByThree
import TauCeti.Data.Fin.PartialProd

/-!
# Additive functions on objects with finite flags

Let `P` be a property of objects of an abelian category closed under subobjects and quotients, and
`v` a function on objects, with values in an abelian group, that is additive on the short exact
sequences in `P`. Then `v` extends uniquely to a function additive on the short exact sequences of
objects with a finite filtration with factors in `P`. The extension sends an object to the sum of
the values of `v` on the factors of any such filtration. The content is that this sum does not
depend on the filtration, and is additive in the object.

## Implementation notes

Filtrations are not refined. Instead we consider the values obtained by adding up `v` along
_iterated_ extensions of objects of `P`, bracketed in any way. Two short exact sequences with the
same middle term cross in a `3 × 3` diagram, so a total of `v` over the middle term is the sum of
totals over a subobject and over the quotient by it. Hence an object has only one total.

## Main results

* `CategoryTheory.ObjectProperty.IsAdditiveOn.sum_piece_eq_sum_piece`: two finite flags on the same
  object have the same sum of values of `v` on their factors.
* `CategoryTheory.ObjectProperty.IsAdditiveOn.exists_isAdditiveOn_hasFiniteFlag` and
  `CategoryTheory.ObjectProperty.IsAdditiveOn.eq_of_hasFiniteFlag`: extension of additive functions
  from `P` to the objects with finite flags with factors in `P`, and its uniqueness.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.ExactStructure

namespace CategoryTheory.ObjectProperty

variable {A : Type*} [Category* A] [Abelian A] {P : ObjectProperty A} {G : Type*} [AddCommGroup G]
  {v : A → G}

/-- `IsFactorSum P v X c` says that `c` is a total of the values of `v` on the factors of some way
of building `X` from objects of `P` by iterated extensions. -/
private inductive IsFactorSum (P : ObjectProperty A) (v : A → G) : A → G → Prop
  | zero {Z : A} (hZ : IsZero Z) : IsFactorSum P v Z 0
  | of {X : A} (hX : P X) : IsFactorSum P v X (v X)
  | ext {S : ShortComplex A} (hS : S.ShortExact) {a b : G} (ha : IsFactorSum P v S.X₁ a)
      (hb : IsFactorSum P v S.X₃ b) : IsFactorSum P v S.X₂ (a + b)

namespace IsFactorSum

private theorem of_iso {X Y : A} {c : G} (h : IsFactorSum P v X c) (e : X ≅ Y) :
    IsFactorSum P v Y c := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := A)
  have hS : (ShortComplex.mk (0 : Z ⟶ Y) e.inv zero_comp).ShortExact :=
    (ShortComplex.Splitting.ofIsZeroOfIsIso _ hZ (inferInstanceAs (IsIso e.inv))).shortExact
  simpa using ext hS (zero hZ) h

/-- The sum of the values of `v` on the factors of a finite flag is a total. -/
private theorem sum_piece {X : A} {n : ℕ} (F : FiniteFlag (abelian A) P X n) :
    IsFactorSum P v X (∑ i, v (F.piece i)) := by
  have h (i : Fin (n + 1)) :
      IsFactorSum P v (F.filtration.obj i) (Fin.partialSum (fun i ↦ v (F.piece i)) i) := by
    induction i using Fin.induction with
    | zero => simpa using zero F.bottom
    | succ i ih =>
      rw [Fin.partialSum_succ]
      exact ext ((abelian_conflation _).mp (F.conflation i)) ih (of (F.factor i))
  have := F.top
  rw [← Fin.partialSum_last]
  exact (h (Fin.last n)).of_iso (asIso (F.filtration.ι.app (Fin.last n)))

/-- The only total over a zero object is zero. -/
private theorem eq_zero_of_isZero (hv : P.IsAdditiveOn v) {X : A} {c : G}
    (h : IsFactorSum P v X c) (hX : IsZero X) : c = 0 := by
  induction h with
  | zero _ => rfl
  | @of X h =>
    have hS : (ShortComplex.mk (0 : X ⟶ X) (𝟙 X) zero_comp).ShortExact :=
      (ShortComplex.Splitting.ofIsZeroOfIsIso _ hX (inferInstanceAs (IsIso (𝟙 X)))).shortExact
    exact left_eq_add.mp (hv.map_shortExact hS h h h)
  | @ext S hS _ _ _ _ iha ihb =>
    have := hS.mono_f
    have := hS.epi_g
    rw [iha (hX.of_mono S.f), ihb (hX.of_epi S.g), add_zero]

variable [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]

/-- A total over the middle term of a short exact sequence is a total over the subobject plus a
total over the quotient. -/
private theorem exists_add (hv : P.IsAdditiveOn v) {X : A} {c : G} (h : IsFactorSum P v X c)
    {K Q : A} {i : K ⟶ X} {p : X ⟶ Q} {w : i ≫ p = 0} (hS : (ShortComplex.mk i p w).ShortExact) :
    ∃ a b, IsFactorSum P v K a ∧ IsFactorSum P v Q b ∧ c = a + b := by
  induction h generalizing K Q with
  | zero hZ =>
    have := hS.mono_f
    have := hS.epi_g
    exact ⟨0, 0, zero (hZ.of_mono i), zero (hZ.of_epi p), (add_zero 0).symm⟩
  | of hX =>
    have h₁ := P.prop_X₁_of_shortExact hS hX
    have h₃ := P.prop_X₃_of_shortExact hS hX
    exact ⟨_, _, of h₁, of h₃, hv.map_shortExact hS h₁ hX h₃⟩
  | ext hT _ _ iha ihb =>
    -- The rows of the diagram are extensions, and the induction hypotheses apply to its outer
    -- columns.
    obtain ⟨T₁, T₃, φ, ψ, w, e₁, e₃, h₁, h₃, h, -, -⟩ := hT.exists_shortExact_of_shortExact hS
    have hc₁ := h.map_of_exact ShortComplex.π₁
    have hc₃ := h.map_of_exact ShortComplex.π₃
    rw [ShortComplex.map_π₁_eq] at hc₁
    rw [ShortComplex.map_π₃_eq] at hc₃
    obtain ⟨a₁, a₃, ha₁, ha₃, rfl⟩ := iha hc₁
    obtain ⟨b₁, b₃, hb₁, hb₃, rfl⟩ := ihb hc₃
    exact ⟨a₁ + b₁, a₃ + b₃, (ext h₁ ha₁ hb₁).of_iso e₁, (ext h₃ ha₃ hb₃).of_iso e₃,
      add_add_add_comm ..⟩

/-- An object has at most one total. -/
private theorem unique (hv : P.IsAdditiveOn v) {X : A} {c d : G} (h : IsFactorSum P v X c)
    (h' : IsFactorSum P v X d) : c = d := by
  induction h' generalizing c with
  | zero hZ => exact h.eq_zero_of_isZero hv hZ
  | of hX =>
    induction h with
    | zero hZ => exact ((of hX).eq_zero_of_isZero hv hZ).symm
    | of _ => rfl
    | ext hS _ _ iha ihb =>
      have h₁ := P.prop_X₁_of_shortExact hS hX
      have h₃ := P.prop_X₃_of_shortExact hS hX
      rw [iha h₁, ihb h₃, hv.map_shortExact hS h₁ hX h₃]
  | ext hS _ _ iha ihb =>
    obtain ⟨a, b, ha, hb, rfl⟩ := h.exists_add hv hS
    rw [iha ha, ihb hb]

end IsFactorSum

variable [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]

/-- **Independence of the filtration.** Let `P` be closed under subobjects and quotients, and `v`
additive on short exact sequences in `P`. Then the sum of the values of `v` on the factors of a
finite flag with factors in `P` depends only on the filtered object. -/
theorem IsAdditiveOn.sum_piece_eq_sum_piece (hv : P.IsAdditiveOn v) {X : A} {m n : ℕ}
    (F : FiniteFlag (abelian A) P X m) (F' : FiniteFlag (abelian A) P X n) :
    ∑ i, v (F.piece i) = ∑ i, v (F'.piece i) :=
  (IsFactorSum.sum_piece F).unique hv (IsFactorSum.sum_piece F')

/-- **Extension of additive functions along finite flags.** Let `P` be closed under subobjects and
quotients. A function that is additive on short exact sequences in `P` extends to one that is
additive on short exact sequences of objects with a finite flag with factors in `P`, by summing over
the factors of any flag. The extension is unique by
`CategoryTheory.ObjectProperty.IsAdditiveOn.eq_of_hasFiniteFlag`. -/
theorem IsAdditiveOn.exists_isAdditiveOn_hasFiniteFlag (hv : P.IsAdditiveOn v) :
    ∃ u : A → G, ((abelian A).hasFiniteFlag P).IsAdditiveOn u ∧ (∀ X, P X → u X = v X) ∧
      ∀ ⦃X : A⦄ ⦃n : ℕ⦄ (F : FiniteFlag (abelian A) P X n), u X = ∑ i, v (F.piece i) := by
  have (X : A) : ∃ c, (abelian A).hasFiniteFlag P X → IsFactorSum P v X c := by
    by_cases hX : (abelian A).hasFiniteFlag P X
    · obtain ⟨n, ⟨F⟩⟩ := (prop_hasFiniteFlag_iff ..).mp hX
      exact ⟨_, fun _ ↦ .sum_piece F⟩
    · exact ⟨0, fun h ↦ (hX h).elim⟩
  choose u hu using this
  exact ⟨u, (isAdditiveOn_iff ..).mpr fun S hS h₁ h₂ h₃ ↦
      (hu _ h₂).unique hv (.ext hS (hu _ h₁) (hu _ h₃)),
    fun X hX ↦ (hu X (le_hasFiniteFlag _ _ _ hX)).unique hv (.of hX),
    fun X n F ↦ (hu X F.hasFiniteFlag).unique hv (.sum_piece F)⟩

omit [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients] in
/-- Two functions that are additive on short exact sequences of objects with a finite flag with
factors in `P` agree on these objects if they agree on `P`. -/
theorem IsAdditiveOn.eq_of_hasFiniteFlag {u u' : A → G}
    (hu : ((abelian A).hasFiniteFlag P).IsAdditiveOn u)
    (hu' : ((abelian A).hasFiniteFlag P).IsAdditiveOn u') (h : ∀ X, P X → u X = u' X) {X : A}
    (hX : (abelian A).hasFiniteFlag P X) : u X = u' X := by
  suffices (abelian A).hasFiniteFlag P X ∧ u X = u' X from this.2
  refine hX.induction_on (motive := fun X ↦ (abelian A).hasFiniteFlag P X ∧ u X = u' X)
    (fun hZ ↦ ⟨prop_of_isZero _ hZ, by rw [hu.eq_zero_of_isZero hZ, hu'.eq_zero_of_isZero hZ]⟩) ?_
  intro S hS ⟨h₁, e₁⟩ h₃
  have hS := (abelian_conflation _).mp hS
  have h₃' := le_hasFiniteFlag (abelian A) P _ h₃
  have h₂ := prop_X₂_of_shortExact _ hS h₁ h₃'
  exact ⟨h₂, by rw [hu.map_shortExact hS h₁ h₂ h₃', hu'.map_shortExact hS h₁ h₂ h₃', e₁, h _ h₃]⟩

end CategoryTheory.ObjectProperty
