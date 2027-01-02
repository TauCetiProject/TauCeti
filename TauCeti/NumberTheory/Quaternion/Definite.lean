/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.Algebra.Quaternion.Definite
public import TauCeti.NumberTheory.Quaternion.Ramification.Discriminant
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.Quaternion.Ramification.Existence

/-!
# Totally definite quaternion algebras

`IsTotallyDefinite` requires Mathlib’s `NumberField.IsTotallyReal`, existence of a real
embedding, and `IsHamiltonAtAllRealEmbeddings`.
The results `isDomain_of_isTotallyDefinite` and `divisionRingOfIsTotallyDefinite`
give the domain and division-ring consequences. Through
`IsTotallyDefinite.isHamiltonAtAllRealEmbeddings`, `IsHamiltonAtAllRealEmbeddings.posDef_normForm`
and `IsHamiltonAtAllRealEmbeddings.normForm_pos` say that the reduced norm of a totally definite
symbol algebra is positive definite at every real embedding.

For a symbol algebra `B = ℍ[F,a,b]` over a number field `F`, total definiteness says that `F` is
totally real and `B` is ramified at every real place
(`isTotallyDefinite_iff_forall_isRamifiedAtReal`). A number field with a complex place therefore
carries no totally definite quaternion algebra (`not_isTotallyDefinite_of_isComplex`); every
quaternion algebra over it is indefinite. Over a totally real field `F`, a finite set `S` of finite
places is the finite ramification of a totally definite quaternion algebra exactly when
`#S + [F : ℚ]` is even (`exists_isTotallyDefinite_ramifiedFinitePlaces_eq_iff`).

Over `ℚ`, whose only infinite place is real, `ℍ[ℚ,a,b]` is definite exactly when `a < 0` and
`b < 0` (`isTotallyDefinite_rat_iff`). By Hilbert's product formula the number of ramified places
is even, so `ℍ[ℚ,a,b]` is definite exactly when its discriminant `D` has an odd number of prime
factors (`isTotallyDefinite_iff_odd_card_primeFactors_discNat`), and indefinite exactly when that
number is even (`not_isTotallyDefinite_iff_even_card_primeFactors_discNat`).

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  §14.5.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K]

/-- A quaternion algebra is totally definite if its base field is totally real, has a real
embedding, and the algebra is Hamilton at every real embedding. -/
def IsTotallyDefinite (a b c : K) : Prop :=
  NumberField.IsTotallyReal K ∧ Nonempty (K →+* ℝ) ∧ IsHamiltonAtAllRealEmbeddings a b c

/- Keep the named predicate in simp normal forms rather than expanding it into a conjunction. -/
/-- Total definiteness combines total reality, existence of a real embedding, and the Hamilton
condition at all real embeddings. -/
theorem isTotallyDefinite_iff {a b c : K} :
    IsTotallyDefinite a b c ↔ NumberField.IsTotallyReal K ∧
      Nonempty (K →+* ℝ) ∧ IsHamiltonAtAllRealEmbeddings a b c :=
  Iff.rfl

/-- The base field of a totally definite quaternion algebra is totally real. -/
theorem IsTotallyDefinite.isTotallyReal {a b c : K} (h : IsTotallyDefinite a b c) :
    NumberField.IsTotallyReal K :=
  (isTotallyDefinite_iff.mp h).1

/-- A totally definite quaternion algebra is Hamilton at every real embedding. -/
theorem IsTotallyDefinite.isHamiltonAtAllRealEmbeddings {a b c : K}
    (h : IsTotallyDefinite a b c) : IsHamiltonAtAllRealEmbeddings a b c :=
  (isTotallyDefinite_iff.mp h).2.2

/-- A totally definite quaternion algebra is a domain. -/
theorem isDomain_of_isTotallyDefinite {a b c : K}
    (h : IsTotallyDefinite a b c) : IsDomain ℍ[K,a,b,c] := by
  let _ : Nonempty (K →+* ℝ) := (isTotallyDefinite_iff.mp h).2.1
  exact isDomain_of_isHamiltonAtAllRealEmbeddings h.isHamiltonAtAllRealEmbeddings

/-- A totally definite quaternion algebra is a division ring. -/
noncomputable abbrev divisionRingOfIsTotallyDefinite {a b c : K}
    (h : IsTotallyDefinite a b c) : DivisionRing ℍ[K,a,b,c] :=
  letI : IsDomain ℍ[K,a,b,c] := isDomain_of_isTotallyDefinite h
  divisionRingOfFiniteDimensional K ℍ[K,a,b,c]

/-- A field with a complex place carries no totally definite quaternion algebra: every quaternion
algebra over it is indefinite. -/
theorem not_isTotallyDefinite_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (a b c : K) : ¬IsTotallyDefinite a b c := fun h ↦
  not_isReal_iff_isComplex.mpr hw (h.isTotallyReal.isReal w)

/-! ### Symbol algebras over a number field -/

section NumberField

variable {F : Type*} [Field F] [NumberField F] {a b : Fˣ}

/-- **Total definiteness through ramification.** A symbol algebra `ℍ[F,a,b]` over a number field
is totally definite exactly when `F` is totally real and `ℍ[F,a,b]` is ramified at every real
place. -/
theorem isTotallyDefinite_iff_forall_isRamifiedAtReal :
    IsTotallyDefinite (a : F) 0 (b : F) ↔
      IsTotallyReal F ∧ ∀ w : {w : InfinitePlace F // w.IsReal}, IsRamifiedAtReal a b w := by
  simp only [isTotallyDefinite_iff, isHamiltonAtAllRealEmbeddings_iff_forall_neg,
    isRamifiedAtReal_iff]
  refine ⟨fun ⟨hF, _, h⟩ ↦ ⟨hF, fun w ↦ h _⟩, fun ⟨hF, h⟩ ↦ ⟨hF, ?_, fun σ ↦ ?_⟩⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact ⟨embedding_of_isReal (hF.isReal w)⟩
  · obtain ⟨w, hw, rfl⟩ := exists_embedding_of_isReal_eq σ
    exact h ⟨w, hw⟩

open Classical in
/-- A totally definite symbol algebra over a number field is ramified at every real place. -/
theorem IsTotallyDefinite.ramifiedRealPlaces_eq_univ (h : IsTotallyDefinite (a : F) 0 (b : F)) :
    ramifiedRealPlaces a b = Finset.univ :=
  Finset.eq_univ_of_forall fun w ↦
    mem_ramifiedRealPlaces.mpr ((isTotallyDefinite_iff_forall_isRamifiedAtReal.mp h).2 w)

/-- **Totally definite quaternion algebras with prescribed finite ramification.** A finite set `S`
of finite places of a number field `F` is the set of ramified finite places of a totally definite
quaternion algebra over `F` if and only if `F` is totally real and `#S + [F : ℚ]` is even. In
particular a totally definite quaternion algebra that is unramified at every finite place exists
exactly over the totally real fields of even degree. -/
theorem exists_isTotallyDefinite_ramifiedFinitePlaces_eq_iff
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (∃ a b : Fˣ, IsTotallyDefinite (a : F) 0 (b : F) ∧ ramifiedFinitePlaces a b = S) ↔
      IsTotallyReal F ∧ Even (S.card + Module.finrank ℚ F) := by
  classical
  have hcard [IsTotallyReal F] :
      (Finset.univ : Finset {w : InfinitePlace F // w.IsReal}).card = Module.finrank ℚ F := by
    rw [Finset.card_univ, IsTotallyReal.finrank]
  constructor
  · rintro ⟨a, b, h, rfl⟩
    have := h.isTotallyReal
    refine ⟨this, ?_⟩
    rw [← hcard, ← h.ramifiedRealPlaces_eq_univ]
    exact even_card_ramifiedFinitePlaces_add_card_ramifiedRealPlaces a b
  · rintro ⟨hF, hS⟩
    rw [← hcard, ← exists_ramifiedPlaces_eq_iff] at hS
    obtain ⟨a, b, ha, hb⟩ := hS
    exact ⟨a, b, isTotallyDefinite_iff_forall_isRamifiedAtReal.mpr ⟨hF, fun w ↦
      mem_ramifiedRealPlaces.mp (hb ▸ Finset.mem_univ w)⟩, ha⟩

end NumberField

/-! ### Symbol algebras over `ℚ` -/

section Rat

/-- **Definite quaternion algebras over `ℚ`.** `ℍ[ℚ,a,b]` is definite exactly when `a` and `b` are
both negative. -/
theorem isTotallyDefinite_rat_iff {a b : ℚ} : IsTotallyDefinite a 0 b ↔ a < 0 ∧ b < 0 := by
  simp only [isTotallyDefinite_iff, isHamiltonAtAllRealEmbeddings_iff_forall_neg, eq_ratCast,
    Rat.cast_lt_zero]
  exact ⟨fun h ↦ h.2.2 (Rat.castHom ℝ), fun h ↦ ⟨inferInstance, ⟨Rat.castHom ℝ⟩, fun _ ↦ h⟩⟩

variable {a b : ℚˣ}

/-- `ℍ[ℚ,a,b]` is definite exactly when it is ramified at the real place of `ℚ`. -/
theorem isTotallyDefinite_rat_iff_isRamifiedAtReal (w : {w : InfinitePlace ℚ // w.IsReal}) :
    IsTotallyDefinite (a : ℚ) 0 (b : ℚ) ↔ IsRamifiedAtReal a b w := by
  rw [isTotallyDefinite_iff_forall_isRamifiedAtReal,
    and_iff_right (inferInstance : IsTotallyReal ℚ)]
  refine ⟨fun h ↦ h w, fun h w' ↦ ?_⟩
  obtain rfl : w = w' := Subtype.ext (Subsingleton.elim _ _)
  exact h

/-- **The parity of the discriminant.** `ℍ[ℚ,a,b]` is definite exactly when it is ramified at an
odd number of primes. -/
theorem isTotallyDefinite_rat_iff_odd_card_ramifiedFinitePlaces :
    IsTotallyDefinite (a : ℚ) 0 (b : ℚ) ↔ Odd (ramifiedFinitePlaces a b).card := by
  -- `ℚ` has exactly one real place `w₀`, which is ramified exactly when `ℍ[ℚ,a,b]` is definite.
  let w₀ : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, IsTotallyReal.isReal _⟩
  have hparity := even_card_ramifiedFinitePlaces_add_card_ramifiedRealPlaces a b
  by_cases h : IsTotallyDefinite (a : ℚ) 0 (b : ℚ)
  · have hreal : ramifiedRealPlaces a b = {w₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_ramifiedRealPlaces.mpr ((isTotallyDefinite_rat_iff_isRamifiedAtReal w₀).mp h),
        fun w _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    rw [hreal, Finset.card_singleton, Nat.even_add_one, Nat.not_even_iff_odd] at hparity
    exact iff_of_true h hparity
  · have hreal : ramifiedRealPlaces a b = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦
      h ((isTotallyDefinite_rat_iff_isRamifiedAtReal w).mpr (mem_ramifiedRealPlaces.mp hw))
    rw [hreal, Finset.card_empty, add_zero] at hparity
    exact iff_of_false h (Nat.not_odd_iff_even.mpr hparity)

/-- `ℍ[ℚ,a,b]` is definite exactly when its discriminant `D` has an odd number of prime factors. -/
theorem isTotallyDefinite_iff_odd_card_primeFactors_discNat :
    IsTotallyDefinite (a : ℚ) 0 (b : ℚ) ↔ Odd (discNat a b).primeFactors.card := by
  rw [card_primeFactors_discNat, isTotallyDefinite_rat_iff_odd_card_ramifiedFinitePlaces]

/-- `ℍ[ℚ,a,b]` is indefinite exactly when its discriminant `D` has an even number of prime
factors. -/
theorem not_isTotallyDefinite_iff_even_card_primeFactors_discNat :
    ¬IsTotallyDefinite (a : ℚ) 0 (b : ℚ) ↔ Even (discNat a b).primeFactors.card := by
  rw [isTotallyDefinite_iff_odd_card_primeFactors_discNat, Nat.not_odd_iff_even]

/-! #### Worked examples -/

/-- Over `ℚ` there is no definite quaternion algebra that is unramified at every prime. -/
example : ¬∃ a b : ℚˣ, IsTotallyDefinite (a : ℚ) 0 (b : ℚ) ∧ ramifiedFinitePlaces a b = ∅ := by
  rw [exists_isTotallyDefinite_ramifiedFinitePlaces_eq_iff]
  simp

/-- For every prime `q` there is a definite quaternion algebra over `ℚ` whose only ramified prime
is `q`. -/
example (q : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ a b : ℚˣ, IsTotallyDefinite (a : ℚ) 0 (b : ℚ) ∧ ramifiedFinitePlaces a b = {q} :=
  (exists_isTotallyDefinite_ramifiedFinitePlaces_eq_iff {q}).2 ⟨inferInstance, by simp⟩

/-- For distinct primes `q` and `q'` there is an indefinite quaternion algebra over `ℚ` ramified
exactly at `q` and `q'`. -/
example {q q' : HeightOneSpectrum (𝓞 ℚ)} (h : q ≠ q') : ∃ a b : ℚˣ,
    ¬IsTotallyDefinite (a : ℚ) 0 (b : ℚ) ∧ (ramifiedFinitePlaces a b : Set _) = {q, q'} := by
  classical
  obtain ⟨a, b, hS, -⟩ := (exists_ramifiedPlaces_eq_iff {q, q'} ∅).2 (by simp [h])
  refine ⟨a, b, ?_, by simp [hS]⟩
  rw [isTotallyDefinite_rat_iff_odd_card_ramifiedFinitePlaces, hS, Finset.card_pair h]
  decide

end Rat

end TauCeti.QuaternionAlgebra
