/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Definite
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
import TauCeti.Data.Finset.Basic
import TauCeti.NumberTheory.Quaternion.Ramification.Adelic
import TauCeti.NumberTheory.Quaternion.Ramification.Classification
import TauCeti.NumberTheory.Quaternion.Ramification.Existence

/-!
# Exchanging local invariants of a quaternion algebra

Let `B = ℍ[F,a,b]` be a quaternion algebra over a number field `F`. Its local invariant at a place
is `1/2` if `B` is ramified there and `0` otherwise. This file changes these invariants at an even
number of finite and real places: there is a quaternion algebra `B'` over `F` that is ramified
exactly where `B` is, except at the chosen places, where the ramification is reversed. The algebras
`B` and `B'` are isomorphic at every other place, and over the finite adeles away from the chosen
finite places.

The case of one finite place `v₀` and one real place `τ₀` compares a totally definite algebra with
one that is split at a single real place. Let `F` be totally real of even degree. Then there is a
quaternion algebra `D₀` ramified at all real places and split at every finite place, and exchanging
its invariants at `τ₀` and `v₀` gives an algebra `D` ramified exactly at `v₀` and at the real places
other than `τ₀`. The identification of `D₀` and `D` over the finite adeles away from `v₀` is what
compares automorphic forms on the two algebras.

## Main results

* `TauCeti.QuaternionAlgebra.exists_ramifiedPlaces_eq_symmDiff_iff`: the ramification of
  `ℍ[F,a,b]` can be reversed exactly at the finite places in `S` and the real places in `T` if and
  only if `#S + #T` is even.
* `TauCeti.QuaternionAlgebra.exists_ramifiedPlaces_eq_symmDiff_of_even`: if `#S + #T` is even, the
  resulting algebra is isomorphic to `ℍ[F,a,b]` over the finite adeles away from `S` and over the
  completion at every infinite place outside `T`.
* `TauCeti.QuaternionAlgebra.IsRamifiedAtReal.exists_swap`: the exchange of a ramified real place
  with an unramified finite place.
* `TauCeti.QuaternionAlgebra.exists_isTotallyDefinite_swap`: the two algebras `D₀` and `D` over a
  totally real field of even degree.

## References

* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale p-adique de la tour
  de Drinfeld*, Forum Math. Pi 11 (2023), §4.1.2.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Chapter 14.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

open scoped Quaternion symmDiff

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F]

open scoped Classical in
/-- **Reversing the ramification at finitely many places.** There is a quaternion algebra `ℍ[F,c,d]`
whose ramification differs from that of `ℍ[F,a,b]` exactly at the finite places in `S` and the real
places in `T` if and only if `#S + #T` is even. -/
theorem exists_ramifiedPlaces_eq_symmDiff_iff (a b : Fˣ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (T : Finset {w : InfinitePlace F // w.IsReal}) :
    (∃ c d : Fˣ, ramifiedFinitePlaces c d = ramifiedFinitePlaces a b ∆ S ∧
      ramifiedRealPlaces c d = ramifiedRealPlaces a b ∆ T) ↔ Even (S.card + T.card) := by
  have h := even_card_ramifiedFinitePlaces_add_card_ramifiedRealPlaces a b
  rw [exists_ramifiedPlaces_eq_iff]
  simp only [Nat.even_add, Finset.even_card_symmDiff_iff] at h ⊢
  tauto

open scoped Classical in
/-- **Exchanging local invariants.** Let `S` be a finite set of finite places and `T` a finite set
of real places with `#S + #T` even. There is a quaternion algebra `ℍ[F,c,d]` whose ramification is
the opposite of that of `ℍ[F,a,b]` at the places in `S` and `T` and the same at all other places.
It is isomorphic to `ℍ[F,a,b]` over the finite adele ring away from `S`, and over the completion at
every infinite place outside `T`. -/
theorem exists_ramifiedPlaces_eq_symmDiff_of_even (a b : Fˣ) {S : Finset (HeightOneSpectrum (𝓞 F))}
    {T : Finset {w : InfinitePlace F // w.IsReal}} (h : Even (S.card + T.card)) :
    ∃ c d : Fˣ, ramifiedFinitePlaces c d = ramifiedFinitePlaces a b ∆ S ∧
      ramifiedRealPlaces c d = ramifiedRealPlaces a b ∆ T ∧
      Nonempty (ℍ[FiniteAdeleRing.Away (𝓞 F) F ↑S,algebraMap F _ (a : F),algebraMap F _ (b : F)]
          ≃ₐ[FiniteAdeleRing.Away (𝓞 F) F ↑S]
        ℍ[FiniteAdeleRing.Away (𝓞 F) F ↑S,algebraMap F _ (c : F),algebraMap F _ (d : F)]) ∧
      ∀ w : InfinitePlace F, (∀ hw : w.IsReal, ⟨w, hw⟩ ∉ T) →
        Nonempty (ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] ≃ₐ[w.Completion]
          ℍ[w.Completion,algebraMap F _ (c : F),algebraMap F _ (d : F)]) := by
  obtain ⟨c, d, hS, hT⟩ := (exists_ramifiedPlaces_eq_symmDiff_iff a b S T).2 h
  refine ⟨c, d, hS, hT, (nonempty_algEquiv_finiteAdeleRingAway_iff _).2 fun v hv ↦ ?_,
    fun w hw ↦ nonempty_algEquiv_completion_iff.2 fun hr ↦ ?_⟩
  · rw [← mem_ramifiedFinitePlaces, ← mem_ramifiedFinitePlaces, hS, Finset.mem_symmDiff]
    simp [Finset.mem_coe.not.1 hv]
  · rw [← mem_ramifiedRealPlaces, ← mem_ramifiedRealPlaces, hT, Finset.mem_symmDiff]
    simp [hw hr]

open scoped Classical in
/-- **Exchanging a real place with a finite place.** Let `ℍ[F,a,b]` be ramified at the real place
`τ₀` and unramified at the finite place `v₀`. There is a quaternion algebra `ℍ[F,c,d]` that is
ramified at `v₀`, unramified at `τ₀`, and ramified at every other place exactly when `ℍ[F,a,b]` is.
The two algebras are isomorphic over the finite adele ring away from `v₀` and over the completion at
every infinite place other than `τ₀`. -/
theorem IsRamifiedAtReal.exists_swap {a b : Fˣ} {τ₀ : {w : InfinitePlace F // w.IsReal}}
    (hτ₀ : IsRamifiedAtReal a b τ₀) {v₀ : HeightOneSpectrum (𝓞 F)} (hv₀ : ¬IsRamifiedAt a b v₀) :
    ∃ c d : Fˣ, ramifiedFinitePlaces c d = insert v₀ (ramifiedFinitePlaces a b) ∧
      ramifiedRealPlaces c d = (ramifiedRealPlaces a b).erase τ₀ ∧
      Nonempty (ℍ[FiniteAdeleRing.Away (𝓞 F) F {v₀},algebraMap F _ (a : F),algebraMap F _ (b : F)]
          ≃ₐ[FiniteAdeleRing.Away (𝓞 F) F {v₀}]
        ℍ[FiniteAdeleRing.Away (𝓞 F) F {v₀},algebraMap F _ (c : F),algebraMap F _ (d : F)]) ∧
      ∀ w : InfinitePlace F, w ≠ τ₀ →
        Nonempty (ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] ≃ₐ[w.Completion]
          ℍ[w.Completion,algebraMap F _ (c : F),algebraMap F _ (d : F)]) := by
  obtain ⟨c, d, hS, hT, hadele, hinf⟩ :=
    exists_ramifiedPlaces_eq_symmDiff_of_even a b (S := {v₀}) (T := {τ₀}) (by simp)
  rw [Finset.symmDiff_singleton, ite_eq_right (mt mem_ramifiedFinitePlaces.1 hv₀)] at hS
  rw [Finset.symmDiff_singleton, ite_eq_left (mem_ramifiedRealPlaces.2 hτ₀)] at hT
  rw [Finset.coe_singleton] at hadele
  exact ⟨c, d, hS, hT, hadele, fun w hw ↦ hinf w fun hr hmem ↦
    hw (congrArg Subtype.val (Finset.mem_singleton.1 hmem))⟩

open scoped Classical in
/-- **Swapped invariants over a totally real field of even degree.** Let `F` be totally real of even
degree, `v₀` a finite place and `τ₀` a real place. There are quaternion algebras `D₀ = ℍ[F,a,b]`,
totally definite and unramified at every finite place, and `D = ℍ[F,c,d]`, ramified exactly at `v₀`
and at the real places other than `τ₀`. They are isomorphic over the finite adele ring away from
`v₀` and over the completion at every infinite place other than `τ₀`. By
`TauCeti.QuaternionAlgebra.nonempty_algEquiv_iff_ramifiedPlaces_eq` both algebras are unique up to
isomorphism. -/
theorem exists_isTotallyDefinite_swap [IsTotallyReal F] (hF : Even (Module.finrank ℚ F))
    (v₀ : HeightOneSpectrum (𝓞 F)) (τ₀ : {w : InfinitePlace F // w.IsReal}) :
    ∃ a b c d : Fˣ, (IsTotallyDefinite (a : F) 0 (b : F) ∧ ramifiedFinitePlaces a b = ∅) ∧
      (ramifiedFinitePlaces c d = {v₀} ∧ ramifiedRealPlaces c d = Finset.univ.erase τ₀) ∧
      Nonempty (ℍ[FiniteAdeleRing.Away (𝓞 F) F {v₀},algebraMap F _ (a : F),algebraMap F _ (b : F)]
          ≃ₐ[FiniteAdeleRing.Away (𝓞 F) F {v₀}]
        ℍ[FiniteAdeleRing.Away (𝓞 F) F {v₀},algebraMap F _ (c : F),algebraMap F _ (d : F)]) ∧
      ∀ w : InfinitePlace F, w ≠ τ₀ →
        Nonempty (ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] ≃ₐ[w.Completion]
          ℍ[w.Completion,algebraMap F _ (c : F),algebraMap F _ (d : F)]) := by
  obtain ⟨a, b, hdef, hab⟩ :=
    (exists_isTotallyDefinite_ramifiedFinitePlaces_eq_iff (F := F) ∅).2 ⟨inferInstance, by simpa⟩
  obtain ⟨c, d, hS, hT, hadele, hinf⟩ := IsRamifiedAtReal.exists_swap (v₀ := v₀)
    ((isTotallyDefinite_iff_forall_isRamifiedAtReal.1 hdef).2 τ₀)
    (by simp [← mem_ramifiedFinitePlaces, hab])
  rw [hdef.ramifiedRealPlaces_eq_univ] at hT
  exact ⟨a, b, c, d, ⟨hdef, hab⟩, ⟨by simp [hS, hab], hT⟩, hadele, hinf⟩

/-! ### Worked examples -/

open scoped Classical in
/-- Over a number field of even degree, no quaternion algebra is ramified at one finite place and at
every real place: adding a finite place to the ramification of `D₀` without removing a real place
breaks the parity. -/
example (hF : Even (Module.finrank ℚ F)) (v₀ : HeightOneSpectrum (𝓞 F)) :
    ¬∃ c d : Fˣ, ramifiedFinitePlaces c d = {v₀} ∧ ramifiedRealPlaces c d = Finset.univ := by
  have hcard : Fintype.card {w : InfinitePlace F // w.IsReal} + 2 * nrComplexPlaces F =
      Module.finrank ℚ F := card_add_two_mul_card_eq_rank F
  rw [exists_ramifiedPlaces_eq_iff, Finset.card_univ, Finset.card_singleton]
  grind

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

end TauCeti.QuaternionAlgebra
