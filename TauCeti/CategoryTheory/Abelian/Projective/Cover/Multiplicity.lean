/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude. -/

public import TauCeti.CategoryTheory.Abelian.Projective.Cover.Basic
public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Algebra.Exact.Basic

/-!
# Hom multiplicities of projective covers

An essential epimorphism onto a simple object identifies maps from its source
to any simple object with maps from its head. Projectivity makes covariant Hom
exact along the actual inclusions of a subobject composition series. Thus the
rank of Hom out of a projective cover is the composition multiplicity times
the rank of the division endomorphism ring of its simple head.

The rank statement allows infinite dimensions. Applying Cardinal.toNat gives
the corresponding finrank statement, including its existing infinite-dimensional
value. Over an algebraically closed field, finite-dimensional endomorphisms of
the simple head have dimension one by the landed Schur lemma.

This is the weighted general-field form of Etingof–Gelaki–Nikshych–Ostrik,
Tensor Categories, AMS 2015 author final, equation (1.7), printed p. 11.
The same identity gives the Cartan entries of Definition 1.8.14 and occurs twice
in Proposition 7.16.5(ii), printed pp. 167–168. These conclusions use actual
projective covers and do not require splitting short exact sequences.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Precomposition by an essential epimorphism is a linear equivalence on maps
to a simple object. Neither projectivity of the source nor simplicity of its
head is needed here. -/
noncomputable def IsEssentialEpi.homEquivOfSimple {P S : C} {π : P ⟶ S}
    (hπ : IsEssentialEpi π) (k : Type*) [Semiring k] [Linear k C]
    (T : C) [Simple T] : (S ⟶ T) ≃ₗ[k] (P ⟶ T) := by
  have := hπ.epi
  exact LinearEquiv.ofBijective (Linear.leftComp k T π)
    ⟨fun _ _ h ↦ (cancel_epi π).mp h, fun g ↦
      ⟨Abelian.epiDesc π g (hπ.kernel_ι_comp_eq_zero_of_simple g),
        Abelian.comp_epiDesc π g (hπ.kernel_ι_comp_eq_zero_of_simple g)⟩⟩

section DivisionRing

variable {k : Type*} [DivisionRing k] [Linear k C]

/-- Covariant Hom out of a projective object adds ranks across a monomorphism
and its actual cokernel. -/
private theorem rank_hom_cokernel {P X Y : C} [Projective P] (f : X ⟶ Y) [Mono f] :
    Module.rank k (P ⟶ Y) =
      Module.rank k (P ⟶ X) + Module.rank k (P ⟶ cokernel f) := by
  let i := Linear.rightComp k P f
  let q := Linear.rightComp k P (cokernel.π f)
  have hi : Function.Injective i := fun _ _ h ↦ (cancel_mono f).mp h
  have hq : Function.Surjective q := fun g ↦
    ⟨Projective.factorThru g (cokernel.π f), Projective.factorThru_comp g (cokernel.π f)⟩
  have hex : Function.Exact i q := fun g ↦ by
    change g ≫ cokernel.π f = 0 ↔ ∃ a, a ≫ f = g
    constructor
    · intro hg
      exact ⟨Abelian.monoLift f g hg, Abelian.monoLift_comp f g hg⟩
    · rintro ⟨a, rfl⟩
      simp
  have hr := LinearMap.rank_eq_of_surjective hq
  rw [hex.linearMap_ker_eq, rank_range_of_injective i hi, add_comm] at hr
  exact hr

namespace IsEssentialEpi

variable {P S : C} {π : P ⟶ S} [Simple S]

open Classical in
/-- The projective/simple pairing, with the actual division-endomorphism weight.
The pairing itself needs only essentiality, not projectivity. -/
theorem rank_hom_simple (hπ : IsEssentialEpi π) (T : C) [Simple T] :
    Module.rank k (P ⟶ T) =
      if Nonempty (T ≅ S) then Module.rank k (End S) else 0 := by
  classical
  rw [← (hπ.homEquivOfSimple k T).rank_eq]
  split_ifs with h
  · exact ((Linear.homCongr k (Iso.refl S) h.some).trans
      (End.linearEquiv (R := k) (X := S)).symm).rank_eq
  · exact rank_zero_iff_forall_zero.mpr fun f ↦ by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact h ⟨(asIso f).symm⟩

variable [Projective P]

/-- Every actual subobject composition series computes the weighted Hom rank.
The statement includes length zero and infinite endomorphism weights. -/
theorem rank_hom_eq_compositionMultiplicity_mul_rank_end (hπ : IsEssentialEpi π)
    {X : C} (s : CompositionSeries (Subobject X)) (hb : s.head = ⊥) (ht : s.last = ⊤) :
    Module.rank k (P ⟶ X) =
      (Subobject.compositionMultiplicity s S : Cardinal.{v}) * Module.rank k (End S) := by
  classical
  let d (j : Fin (s.length + 1)) := Module.rank k (P ⟶ (s j : C))
  let w (i : Fin s.length) :=
    if Subobject.IsCompositionFactorAt s i S then Module.rank k (End S) else 0
  have hd (i : Fin s.length) : d i.succ = d i.castSucc + w i := by
    simpa only [d, w, Subobject.isCompositionFactorAt_iff] using
      (rank_hom_cokernel (k := k) (P := P) (Subobject.ofLE _ _ (s.step i).le)).trans
        (congrArg (fun t ↦ Module.rank k (P ⟶ (s i.castSucc : C)) + t)
          (hπ.rank_hom_simple (k := k) _))
  have hs0 : s 0 = ⊥ := by simpa only [RelSeries.apply_zero] using hb
  have hz : IsZero (s 0 : C) := (isZero_zero C).of_iso
    ((Subobject.isoOfEq _ _ hs0).trans Subobject.botCoeIsoZero)
  have hzero : d 0 = 0 := by
    have : Subsingleton (P ⟶ (s 0 : C)) := ⟨fun f g ↦ hz.eq_of_tgt f g⟩
    simp only [d, rank_subsingleton']
  have hsum (j : Fin (s.length + 1)) :
      d j = ∑ i : Fin j.val,
        w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩ := by
    induction j using Fin.induction with
    | zero =>
      change d 0 = ∑ i : Fin 0, _
      rw [Fin.sum_univ_zero]
      exact hzero
    | succ j ih =>
      simp only [Fin.val_succ]
      rw [Fin.sum_univ_castSucc]
      exact (hd j).trans (congrArg (fun t ↦ t + w j) ih)
  have hs1 : s (Fin.last s.length) = ⊤ := by
    simpa only [RelSeries.apply_last] using ht
  have : IsIso (s (Fin.last s.length)).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 hs1
  calc
    Module.rank k (P ⟶ X) = d (Fin.last s.length) :=
      (Linear.homCongr k (Iso.refl P) (asIso (s (Fin.last s.length)).arrow)).rank_eq.symm
    _ = ∑ i : Fin s.length, w i := by simpa using hsum (Fin.last s.length)
    _ = _ := by
      rw [Subobject.compositionMultiplicity_eq_sum_ite, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [w]
      split_ifs <;> simp

/-- The native Jordan–Hölder multiplicity gives the weighted Hom rank of a
projective cover, independently of the chosen composition series. -/
theorem rank_hom_eq_jordanHolderMultiplicity_mul_rank_end (hπ : IsEssentialEpi π)
    (X : C) [IsNoetherianObject X] [IsArtinianObject X] :
    Module.rank k (P ⟶ X) =
      (CategoryTheory.jordanHolderMultiplicity X S : Cardinal.{v}) * Module.rank k (End S) := by
  obtain ⟨s, hb, ht⟩ := exists_compositionSeries_of_isNoetherianObject_isArtinianObject X
  rw [← Subobject.compositionMultiplicity_eq_jordanHolderMultiplicity s hb ht S]
  exact hπ.rank_hom_eq_compositionMultiplicity_mul_rank_end (k := k) s hb ht

/-- The weighted finrank formula, including the existing value for infinite
dimensions. -/
theorem finrank_hom_eq_jordanHolderMultiplicity_mul_finrank_end (hπ : IsEssentialEpi π)
    (X : C) [IsNoetherianObject X] [IsArtinianObject X] :
    Module.finrank k (P ⟶ X) =
      CategoryTheory.jordanHolderMultiplicity X S * Module.finrank k (End S) := by
  simpa only [Module.finrank, Cardinal.toNat_mul, Cardinal.toNat_natCast] using
    congrArg Cardinal.toNat (hπ.rank_hom_eq_jordanHolderMultiplicity_mul_rank_end (k := k) X)

/-- Over a splitting field, the dimension of maps out of the cover is the
composition multiplicity itself. -/
theorem finrank_hom_eq_jordanHolderMultiplicity (hπ : IsEssentialEpi π)
    (hend : Module.finrank k (End S) = 1) (X : C)
    [IsNoetherianObject X] [IsArtinianObject X] :
    Module.finrank k (P ⟶ X) = CategoryTheory.jordanHolderMultiplicity X S := by
  rw [hπ.finrank_hom_eq_jordanHolderMultiplicity_mul_finrank_end (k := k) X, hend, mul_one]

end IsEssentialEpi

end DivisionRing

section IsAlgClosed

variable {k : Type*} [Field k] [IsAlgClosed k] [Linear k C]
  {P S : C} {π : P ⟶ S} [Simple S] [Projective P] [FiniteDimensional k (End S)]

/-- EGNO equation (1.7) over an algebraically closed field. Finiteness is needed
only for the endomorphisms of the simple head, with no characteristic restriction. -/
theorem IsEssentialEpi.finrank_hom_eq_jordanHolderMultiplicity_of_isAlgClosed
    (hπ : IsEssentialEpi π) (X : C) [IsNoetherianObject X] [IsArtinianObject X] :
    Module.finrank k (P ⟶ X) = CategoryTheory.jordanHolderMultiplicity X S := by
  have : FiniteDimensional k (S ⟶ S) :=
    (End.linearEquiv (R := k) (X := S)).finiteDimensional
  exact hπ.finrank_hom_eq_jordanHolderMultiplicity (k := k)
    ((End.linearEquiv (R := k) (X := S)).finrank_eq.trans
      (finrank_endomorphism_simple_eq_one k S)) X

end IsAlgClosed

end TauCeti
