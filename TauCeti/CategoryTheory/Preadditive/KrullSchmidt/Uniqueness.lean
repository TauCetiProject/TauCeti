/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Logic.Equiv.Option
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic
import Mathlib.CategoryTheory.Idempotents.Biproducts
import TauCeti.CategoryTheory.Functor.LocalEnd
import TauCeti.CategoryTheory.Idempotents.Split
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Uniqueness of decompositions into objects with local endomorphism rings

In a preadditive category with finite biproducts, two decompositions `⨁ i, X i ≅ ⨁ j, Y j` of the
same object into objects with local endomorphism rings agree up to a bijection of the summands:
there is `σ : ι ≃ κ` with `X i ≅ Y (σ i)` for every `i`. This is the Krull-Remak-Schmidt-Azumaya
theorem in its categorical form. It is enough that the `X i` have local endomorphism rings and the
`Y j` are indecomposable: then the `Y j` have local endomorphism rings as well. The theorem needs no
hypothesis on the category beyond finite biproducts; in a Krull-Schmidt category it gives the
uniqueness of the decomposition of every object.

The proof is the exchange argument. Write `⨁ X = X i₀ ⊞ X'` (`TauCeti.biproductSubtypeNeIso`).
The identity of `X i₀` is the sum over `j` of its composites through `Y j`, and `End (X i₀)` is
local, so one composite is invertible; then `X i₀` is a retract of `Y j`, and since `End (Y j)` is
local and so has no nontrivial idempotents, `X i₀ ≅ Y j` (`TauCeti.isIso_of_isIso_comp`). Writing
`⨁ Y = Y j ⊞ Y'`, the isomorphism `X i₀ ⊞ X' ≅ Y j ⊞ Y'` has an invertible upper-left entry, so
Gaussian elimination gives `X' ≅ Y'` (`CategoryTheory.Biprod.isoElim`), and induction on the number
of summands finishes the proof.

The exchange argument also describes retracts of such biproducts. In the Karoubi envelope,
a retract `X` of `⨁ Y` has a complement `Z`. The local object `Y j₀` is a summand of `X` or of
`Z`. Splitting it off and exchanging it against a summand of `⨁ Y` leaves one fewer summand.
The induction selects terms of the original family, so the resulting decomposition of `X`
descends by full faithfulness.

## Main results

* `TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing`: uniqueness of decompositions into
  objects with local endomorphism rings, among decompositions into indecomposable objects.
* `TauCeti.exists_isSplitMono_comp_π_of_retract` and
  `TauCeti.exists_nonempty_retract_of_retract_biproduct`: a direct summand with local endomorphism
  ring of a finite biproduct is a direct summand of one of its terms.
* `TauCeti.exists_isIso_comp_π`: an object with local endomorphism ring isomorphic to a finite
  biproduct is isomorphic to one of the summands.
* `TauCeti.IsKrullSchmidt.exists_isLocalRing_end_iso_obj`: under an additive functor out of a
  Krull–Schmidt category, an image with local endomorphism ring is the image of an object with
  local endomorphism ring.
* `TauCeti.exists_isIso_comp_π_of_retract`: a direct summand with local endomorphism ring of a
  biproduct of objects with local endomorphism rings is isomorphic to one of them.
* `TauCeti.nonempty_retract_or_nonempty_retract_of_retract_biprod`: a direct summand with local
  endomorphism ring of `B ⊞ B'` is a direct summand of `B` or of `B'`.
* `TauCeti.exists_iso_biproduct_comp_of_retract`: a retract of a finite biproduct of objects
  with local endomorphism rings is a biproduct of a subfamily indexed by distinct indices.
* `CategoryTheory.Indecomposable.isLocalRing_end_of_retract_biproduct`: an indecomposable retract of
  a finite biproduct of objects with local endomorphism rings has a local endomorphism ring.

For finite-length modules the same statement, with indecomposable summands, is
`TauCeti.exists_equiv_iso_of_biproduct_iso` (and `TauCeti.exists_equiv_iso_of_iso_biproduct`),
proved there through external direct sums; indecomposable modules of finite length have local
endomorphism rings by Fitting's lemma.

## References

* Henning Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Theorem 4.2 and Corollary 4.3.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe w w' v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [HasFiniteBiproducts C] in
/-- **A local summand of a finite biproduct splits off one term**: if `A` is a retract of `⨁ Y` and
`End A` is local, then for some `j` the component `A ⟶ Y j` of the inclusion is a split
monomorphism. -/
theorem exists_isSplitMono_comp_π_of_retract {κ : Type w} [Finite κ] (Y : κ → C) [HasBiproduct Y]
    {A : C} [IsLocalRing (End A)] (h : Retract A (⨁ Y)) :
    ∃ j, IsSplitMono (h.i ≫ biproduct.π Y j) := by
  have := Fintype.ofFinite κ
  -- The identity of `A` is the sum of its composites through the `Y j`; one is invertible.
  have hsum : ∑ j, End.of (h.i ≫ biproduct.π Y j ≫ biproduct.ι Y j ≫ h.r) = 1 := by
    ext
    have hr : ∑ j, biproduct.π Y j ≫ biproduct.ι Y j ≫ h.r = h.r := by
      simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
    simp only [End.sum_asHom, End.one_asHom, ← Preadditive.comp_sum, hr, h.retract]
  obtain ⟨j, -, hj⟩ := IsLocalRing.exists_of_isUnit_sum (hsum ▸ isUnit_one : IsUnit (∑ j, _))
  have := (isUnit_iff_isIso _).1 hj
  exact ⟨j, IsSplitMono.mk' ⟨biproduct.ι Y j ≫ h.r ≫
    inv (h.i ≫ biproduct.π Y j ≫ biproduct.ι Y j ≫ h.r), by
      simpa only [Category.assoc] using
        IsIso.hom_inv_id (h.i ≫ biproduct.π Y j ≫ biproduct.ι Y j ≫ h.r)⟩⟩

omit [HasFiniteBiproducts C] in
/-- **A local summand of a finite biproduct is a summand of one term**: if `End A` is local and
`A` is a retract of `⨁ Y`, then `A` is a retract of some `Y j`. -/
theorem exists_nonempty_retract_of_retract_biproduct {κ : Type w} [Finite κ] (Y : κ → C)
    [HasBiproduct Y] {A : C} [IsLocalRing (End A)] (h : Retract A (⨁ Y)) :
    ∃ j, Nonempty (Retract A (Y j)) := by
  obtain ⟨j, _⟩ := exists_isSplitMono_comp_π_of_retract Y h
  exact ⟨j, ⟨⟨h.i ≫ biproduct.π Y j, retraction (h.i ≫ biproduct.π Y j), IsSplitMono.id _⟩⟩⟩

omit [HasFiniteBiproducts C] in
/-- **A local summand of a binary biproduct is a summand of one factor**: if `End A` is local and
`A` is a retract of `B ⊞ B'`, then `A` is a retract of `B` or of `B'`. -/
theorem nonempty_retract_or_nonempty_retract_of_retract_biprod {A B B' : C}
    [HasBinaryBiproduct B B'] [IsLocalRing (End A)] (h : Retract A (B ⊞ B')) :
    Nonempty (Retract A B) ∨ Nonempty (Retract A B') := by
  -- The identity of `A` is the sum of its composites through `B` and through `B'`.
  have hsum : (h.i ≫ biprod.fst) ≫ biprod.inl ≫ h.r + (h.i ≫ biprod.snd) ≫ biprod.inr ≫ h.r =
      𝟙 A := by
    simpa [-biprod.total] using h.i ≫= biprod.total =≫ h.r
  exact (isSplitMono_or_isSplitMono_of_add_eq_id hsum).imp
    (fun ⟨⟨s⟩⟩ ↦ ⟨⟨_, _, s.id⟩⟩) fun ⟨⟨s⟩⟩ ↦ ⟨⟨_, _, s.id⟩⟩

omit [HasFiniteBiproducts C] in
/-- **An object with local endomorphism ring isomorphic to a finite biproduct is one of the
summands**: if `End Y` is local and `i : Y ≅ ⨁ P`, then the component `Y ⟶ P j` of `i` is an
isomorphism for some `j`. No hypothesis on the summands is needed. -/
theorem exists_isIso_comp_π {κ : Type w} [Finite κ] (P : κ → C) [HasBiproduct P] {Y : C}
    [IsLocalRing (End Y)] (i : Y ≅ ⨁ P) : ∃ j, IsIso (i.hom ≫ biproduct.π P j) := by
  -- The component is split mono (as `Y` is a local summand) and split epi (as `i` is an iso).
  obtain ⟨j, hj⟩ := exists_isSplitMono_comp_π_of_retract P i.retract
  have : IsSplitMono (i.hom ≫ biproduct.π P j) := hj
  exact ⟨j, isIso_of_mono_of_isSplitEpi _⟩

/-- **An object with local endomorphism ring in the image of a Krull–Schmidt category** is the
image of an object with local endomorphism ring: if `C` is Krull–Schmidt, `F` is additive and
`End (F.obj Y)` is local, then `F.obj Y ≅ F.obj P` for some `P` with `End P` local. -/
theorem IsKrullSchmidt.exists_isLocalRing_end_iso_obj [IsKrullSchmidt C] {D : Type*} [Category* D]
    [Preadditive D] (F : C ⥤ D) [F.Additive] (Y : C)
    [IsLocalRing (End (F.obj Y))] :
    ∃ P : C, IsLocalRing (End P) ∧ Nonempty (F.obj Y ≅ F.obj P) := by
  obtain ⟨n, P, hP, ⟨i⟩⟩ := IsKrullSchmidt.exists_iso_biproduct Y
  obtain ⟨k, hk⟩ := exists_isIso_comp_π _ (F.mapIso i ≪≫ F.mapBiproduct P)
  exact ⟨P k, hP k, ⟨asIso ((F.mapIso i ≪≫ F.mapBiproduct P).hom ≫ biproduct.π _ k)⟩⟩

/-- **A summand with local endomorphism ring of a biproduct of objects with local endomorphism
rings is one of them**: if `A` is a retract of `⨁ Y` and the rings `End A` and `End (Y j)` are
local, then the component `A ⟶ Y j` of the inclusion is an isomorphism for some `j`. -/
theorem exists_isIso_comp_π_of_retract {κ : Type w} [Finite κ] (Y : κ → C)
    (hY : ∀ j, IsLocalRing (End (Y j))) {A : C} [IsLocalRing (End A)] (h : Retract A (⨁ Y)) :
    ∃ j, IsIso (h.i ≫ biproduct.π Y j) := by
  obtain ⟨j, hj⟩ := exists_isSplitMono_comp_π_of_retract Y h
  have := hY j
  -- `A` is a retract of `Y j`, whose idempotents are trivial, so `A ≅ Y j`.
  exact ⟨j, isIso_of_isIso_comp
    (fun h₀ ↦ indecomposable_of_isLocalRing_end.1 ((IsZero.iff_id_eq_zero A).2 h₀))
    (fun e he ↦ (IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing
      (a := End.of e) (End.ext he)).imp (congrArg End.asHom) (congrArg End.asHom))
    _ (retraction _) (by rw [IsSplitMono.id]; infer_instance)⟩

/-- **The exchange step.** If `A ⊞ A' ≅ ⨁ Y` with `End A` and all `End (Y j)` local, then
`A ≅ Y j` for some `j`, and `A'` is isomorphic to the biproduct of the other summands. -/
private theorem exchange {κ : Type w} [Finite κ] (Y : κ → C)
    (hY : ∀ j, IsLocalRing (End (Y j))) {A A' : C} [IsLocalRing (End A)] (g : A ⊞ A' ≅ ⨁ Y) :
    ∃ j, Nonempty (A ≅ Y j) ∧ Nonempty (A' ≅ ⨁ Subtype.restrict (· ≠ j) Y) := by
  classical
  obtain ⟨j, hj⟩ := exists_isIso_comp_π_of_retract Y hY
    { i := biprod.inl ≫ g.hom, r := g.inv ≫ biprod.fst, retract := by simp }
  have : IsIso (biprod.inl ≫ g.hom ≫ biproduct.π Y j) := by
    simpa only [Category.assoc] using hj
  refine ⟨j, ⟨asIso (biprod.inl ≫ g.hom ≫ biproduct.π Y j)⟩, ⟨?_⟩⟩
  -- The complements of `A` and of `Y j` in the two decompositions are isomorphic.
  let f := g ≪≫ biproductSubtypeNeIso Y j
  have hf : biprod.inl ≫ f.hom ≫ biprod.fst = biprod.inl ≫ g.hom ≫ biproduct.π Y j := by
    simp [f]
  have : IsIso (biprod.inl ≫ f.hom ≫ biprod.fst) := by
    rw [hf]
    infer_instance
  exact Biprod.isoElim f

private theorem exists_equiv_iso_aux (n : ℕ) : ∀ {ι : Type w} {κ : Type w'} [Fintype ι]
    [Finite κ] (X : ι → C) (Y : κ → C), Fintype.card ι = n → (∀ i, IsLocalRing (End (X i))) →
    (∀ j, IsLocalRing (End (Y j))) → (⨁ X ≅ ⨁ Y) → ∃ σ : ι ≃ κ, ∀ i, Nonempty (X i ≅ Y (σ i)) := by
  classical
  induction n with
  | zero =>
    intro ι κ _ _ X Y hn _ hY e
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    -- Every `Y j` is a retract of the zero object `⨁ X`, and is nonzero.
    have : IsEmpty κ := ⟨fun j ↦ by
      have := hY j
      have hz := (isZero_biproduct_of_isEmpty X).of_iso e.symm
      have h : 𝟙 (Y j) = 0 := by
        rw [← biproduct.ι_π_self Y j, hz.eq_of_tgt (biproduct.ι Y j) 0, zero_comp]
      exact zero_ne_one (α := End (Y j)) (End.ext h.symm)⟩
    exact ⟨Equiv.equivOfIsEmpty ι κ, fun i ↦ isEmptyElim i⟩
  | succ n ih =>
    intro ι κ _ _ X Y hn hX hY e
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by lia)
    have := hX i₀
    obtain ⟨j₀, ⟨φ₀⟩, ⟨φ'⟩⟩ := exchange Y hY ((biproductSubtypeNeIso X i₀).symm ≪≫ e)
    obtain ⟨σ', hσ'⟩ := ih (Subtype.restrict (· ≠ i₀) X) (Subtype.restrict (· ≠ j₀) Y)
      (by simp [Fintype.card_subtype_compl, hn]) (fun i ↦ hX i.val) (fun j ↦ hY j.val) φ'
    refine ⟨(Equiv.optionSubtypeNe i₀).symm.trans ((Equiv.optionCongr σ').trans
      (Equiv.optionSubtypeNe j₀)), fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      simpa [Equiv.optionSubtypeNe_symm_self] using ⟨φ₀⟩
    · simpa [Equiv.optionSubtypeNe_symm_of_ne hi] using hσ' ⟨i, hi⟩

section IsIdempotentComplete

variable [IsIdempotentComplete C]

private theorem exists_iso_biproduct_of_retract_aux (n : ℕ) : ∀ {κ : Type w} [Fintype κ]
    (Y : κ → C), Fintype.card κ = n → (∀ j, IsLocalRing (End (Y j))) → ∀ {X : C},
    Retract X (⨁ Y) → ∃ (ι : Type w) (_ : Finite ι) (σ : ι → κ),
      Function.Injective σ ∧ Nonempty (X ≅ ⨁ fun i ↦ Y (σ i)) := by
  classical
  induction n with
  | zero =>
    intro κ _ Y hn _ X h
    have : IsEmpty κ := Fintype.card_eq_zero_iff.1 hn
    exact ⟨PEmpty, inferInstance, PEmpty.elim, Function.injective_of_subsingleton _,
      ⟨((isZero_biproduct_of_isEmpty Y).of_mono h.i).iso (isZero_biproduct_of_isEmpty _)⟩⟩
  | succ n ih =>
    intro κ _ Y hn hY X h
    obtain ⟨j₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by lia)
    have := hY j₀
    have hcard (j : κ) : Fintype.card {k // k ≠ j} = n := by
      simp [Fintype.card_subtype_compl, hn]
    obtain ⟨Z, q, _⟩ := exists_isIso_biprod_lift_of_isSplitEpi h.r
    let e := asIso (biprod.lift h.r q)
    -- The local summand `Y j₀` of `⨁ Y ≅ X ⊞ Z` is a summand of `X` or of `Z`.
    rcases nonempty_retract_or_nonempty_retract_of_retract_biprod
      ⟨biproduct.ι Y j₀ ≫ e.hom, e.inv ≫ biproduct.π Y j₀, by simp⟩ with hr | hr
    · -- Split `X ≅ Y j₀ ⊞ X'`; exchanging `Y j₀` leaves `X' ⊞ Z` with one summand fewer.
      obtain ⟨r⟩ := hr
      obtain ⟨X', q', _⟩ := exists_isIso_biprod_lift_of_isSplitEpi r.r
      let e' := asIso (biprod.lift r.r q')
      obtain ⟨j, ⟨χ⟩, ⟨φ⟩⟩ := exchange Y hY
        ((biprod.associator _ _ _).symm ≪≫ biprod.mapIso e'.symm (Iso.refl Z) ≪≫ e.symm)
      obtain ⟨ι, _, σ, hσ, ⟨ψ⟩⟩ := ih (Subtype.restrict (· ≠ j) Y) (hcard j)
        (fun k ↦ hY k.val) ⟨biprod.inl ≫ φ.hom, φ.inv ≫ biprod.fst, by simp⟩
      -- The exchanged index is reserved for none. The other indices lie in its complement.
      let τ : Option ι → κ := Equiv.optionSubtypeNe j ∘ Option.map σ
      have hτ : Function.Injective τ :=
        (Equiv.optionSubtypeNe j).injective.comp (Option.map_injective hσ)
      exact ⟨Option ι, inferInstance, τ, hτ, ⟨e' ≪≫ biprod.mapIso χ ψ ≪≫
        (biproductOptionIso fun o ↦ Y (τ o)).symm⟩⟩
    · -- Split `Z ≅ Y j₀ ⊞ Z'`; exchanging `Y j₀` leaves `X ⊞ Z'` with one summand fewer.
      obtain ⟨r⟩ := hr
      obtain ⟨Z', q', _⟩ := exists_isIso_biprod_lift_of_isSplitEpi r.r
      let e' := asIso (biprod.lift r.r q')
      obtain ⟨j, -, ⟨φ⟩⟩ := exchange Y hY
        ((biprod.associator _ _ _).symm ≪≫ biprod.mapIso (biprod.braiding _ _) (Iso.refl Z') ≪≫
          biprod.associator _ _ _ ≪≫ biprod.mapIso (Iso.refl X) e'.symm ≪≫ e.symm)
      obtain ⟨ι, _, σ, hσ, e⟩ := ih (Subtype.restrict (· ≠ j) Y) (hcard j) (fun k ↦ hY k.val)
        ⟨biprod.inl ≫ φ.hom, φ.inv ≫ biprod.fst, by simp⟩
      exact ⟨ι, inferInstance, Subtype.val ∘ σ, Subtype.val_injective.comp hσ, e⟩

end IsIdempotentComplete

open CategoryTheory.Idempotents in
/-- A retract of a finite biproduct of objects with local endomorphism rings is a
biproduct of a subfamily, with each original index selected at most once.
This holds even when idempotents do not split in `C`. -/
theorem exists_iso_biproduct_comp_of_retract {κ : Type w} [Finite κ] (Y : κ → C)
    (hY : ∀ j, IsLocalRing (End (Y j))) {X : C} (h : Retract X (⨁ Y)) :
    ∃ (n : ℕ) (σ : Fin n → κ), Function.Injective σ ∧ Nonempty (X ≅ ⨁ fun i ↦ Y (σ i)) := by
  have := Fintype.ofFinite κ
  let F := toKaroubi C
  let r := (h.map F).trans (Retract.ofIso (F.mapBiproduct Y))
  obtain ⟨ι, _, σ, hσ, ⟨φ⟩⟩ := exists_iso_biproduct_of_retract_aux _ (F.obj ∘ Y) rfl
    (fun j ↦ (F.isLocalRing_end_obj_iff _).2 (hY j)) r
  -- Every selected summand lies in the image of the fully faithful embedding.
  let ψ : X ≅ ⨁ fun i ↦ Y (σ i) := (fullyFaithfulToKaroubi C).preimageIso
    (φ ≪≫ (F.mapBiproduct fun i ↦ Y (σ i)).symm)
  have := Fintype.ofFinite ι
  let g := Fintype.equivFin ι
  exact ⟨Fintype.card ι, σ ∘ g.symm, hσ.comp g.symm.injective,
    ⟨ψ ≪≫ biproduct.whiskerEquiv g fun i ↦ eqToIso (by simp)⟩⟩

/-- An indecomposable retract of a finite biproduct of objects with local endomorphism rings has a
local endomorphism ring. -/
theorem _root_.CategoryTheory.Indecomposable.isLocalRing_end_of_retract_biproduct {κ : Type w}
    [Finite κ] {X : C} (hX : Indecomposable X) {Y : κ → C} (hY : ∀ j, IsLocalRing (End (Y j)))
    (h : Retract X (⨁ Y)) : IsLocalRing (End X) := by
  obtain ⟨n, σ, -, ⟨φ⟩⟩ := exists_iso_biproduct_comp_of_retract Y hY h
  exact hX.isLocalRing_end_of_iso_biproduct (fun _ ↦ hY _) φ

/-- **Uniqueness of decompositions into objects with local endomorphism rings**: a decomposition
`⨁ X` into objects with local endomorphism rings and a decomposition `⨁ Y` of the same object into
indecomposable objects match up to a bijection of the summands. An object with a local endomorphism
ring is indecomposable (`TauCeti.indecomposable_of_isLocalRing_end`), so this applies when both
decompositions are into objects with local endomorphism rings. No hypothesis on the category beyond
finite biproducts is needed; in a Krull-Schmidt category this is the uniqueness of the decomposition
of every object. -/
theorem exists_equiv_iso_of_biproduct_iso_of_isLocalRing {ι : Type w} {κ : Type w'} [Finite ι]
    [Finite κ]
    (X : ι → C) (Y : κ → C) (hX : ∀ i, IsLocalRing (End (X i)))
    (hY : ∀ j, Indecomposable (Y j)) (e : ⨁ X ≅ ⨁ Y) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (X i ≅ Y (σ i)) := by
  classical
  have := Fintype.ofFinite ι
  exact exists_equiv_iso_aux _ X Y rfl hX (fun j ↦ (hY j).isLocalRing_end_of_retract_biproduct hX
    (((biproduct.bicone Y).retract j).trans e.symm.retract)) e

end TauCeti
