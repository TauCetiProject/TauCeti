/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Existence of pinnings

Let `G` be a reductive group over a field `k` of characteristic zero, let `T` be a split maximal
torus of `G`, and let `B` be a Borel subgroup of `G` that contains `T`. The simple roots of
`(T, B)` are nontrivial weights of `T` on `Lie G`, and their weight spaces are lines
(`TauCeti.SplitMaximalTorus.finrank_adjointWeightSpace_eq_one`). So a pinning of `G` with torus `T`
and Borel subgroup `B` is the same as a choice of a nonzero vector in each simple root space, and
in particular such a pinning exists.

Over an algebraically closed field every reductive group has a split maximal torus, and every
split maximal torus lies in a Borel subgroup, so every reductive group has a pinning.

## Main declarations

* `TauCeti.SplitMaximalTorus.existsUnique_pinning_rootVector_eq`: nonzero vectors in the simple
  root spaces of `(T, B)` are the root vectors of a unique pinning with torus `T` and Borel
  subgroup `B`.
* `TauCeti.SplitMaximalTorus.exists_pinning`: every split maximal torus `T` and every Borel
  subgroup `B ⊇ T` are the torus and the Borel subgroup of a pinning.
* `TauCeti.SplitMaximalTorus.exists_pinning_torus_eq`: over an algebraically closed field, every
  split maximal torus is the torus of a pinning.
* `TauCeti.Pinning.exists_nonempty_of_isAlgClosed`: over an algebraically closed field, every
  reductive group has a pinning.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Remark 6.1.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.6 and §21.1.
-/

public section

open CategoryTheory Module

namespace TauCeti

universe u

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] {r : ℕ}

namespace SplitMaximalTorus

/-- **Nonzero simple root vectors determine a pinning.** Let `T` be a split maximal torus of a
reductive group over a field of characteristic zero and let `B` be a Borel subgroup containing `T`.
If `x α` is a nonzero vector of the root space of every simple root `α` of `(T, B)`, then exactly
one pinning has torus `T`, Borel subgroup `B` and root vectors `x α`. The values of `x` at the other
characters of `T` do not matter. -/
theorem existsUnique_pinning_rootVector_eq
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal)
    (x : (ULift.{u} (Fin r) →₀ ℤ) → Dual k (Bialgebra.CotangentSpace k H))
    (hx : ∀ α, T.IsSimpleRoot B α →
      x α ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hx₀ : ∀ α, T.IsSimpleRoot B α → x α ≠ 0) :
    ∃! P : Pinning k H r, P.torus = T ∧ P.borel = B ∧
      ∀ α (hα : P.torus.IsSimpleRoot P.borel α), P.rootVector ⟨α, hα⟩ = x α := by
  -- A nonzero vector of the line `𝔤_α` trivializes it by `c ↦ c • x α`.
  have hbij (α : {α // T.IsSimpleRoot B α}) : Function.Bijective
      (LinearMap.toSpanSingleton k _ (⟨x α, hx α α.property⟩ :
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α.val))) := by
    have hne : (⟨x α, hx α α.property⟩ : Derivation.adjointWeightSpace T.coordinateMap.hom
        (Multiplicative.ofAdd α.val)) ≠ 0 := by simpa using hx₀ α α.property
    exact ⟨smul_left_injective k hne, (finrank_eq_one_iff_of_ne_zero' _ hne).mp
      (T.finrank_adjointWeightSpace_eq_one hH ((T.isPositiveRoot_iff B α).mp
        ((T.isSimpleRoot_iff B α).mp α.property).1).1)⟩
  refine ⟨⟨reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH, T, B, hB, hBT,
    fun α ↦ LinearEquiv.ofBijective _ (hbij α)⟩, ⟨rfl, rfl, fun α hα ↦ ?_⟩, ?_⟩
  · rw [Pinning.rootVector_def, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply,
      one_smul]
  · rintro Q ⟨hT, hQB, hQ⟩
    refine Pinning.ext_rootVector hT hQB fun α hα hα' ↦ ?_
    rw [hQ α hα, Pinning.rootVector_def, LinearEquiv.ofBijective_apply,
      LinearMap.toSpanSingleton_apply, one_smul]

/-- **Existence of pinnings.** Every split maximal torus `T` of a reductive group over a field of
characteristic zero and every Borel subgroup `B` containing `T` are the torus and the Borel
subgroup of a pinning. -/
theorem exists_pinning (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) :
    ∃ P : Pinning k H r, P.torus = T ∧ P.borel = B := by
  have h (α : ULift.{u} (Fin r) →₀ ℤ) : ∃ x : Dual k (Bialgebra.CotangentSpace k H),
      T.IsSimpleRoot B α →
        x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ∧ x ≠ 0 := by
    by_cases hα : T.IsSimpleRoot B α
    · obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        ((Derivation.mem_nontrivialAdjointWeights ..).mp ((T.isPositiveRoot_iff B α).mp
          ((T.isSimpleRoot_iff B α).mp hα).1).1).2
      exact ⟨x, fun _ ↦ ⟨hx, hx₀⟩⟩
    · exact ⟨0, fun h ↦ absurd h hα⟩
  choose x hx using h
  obtain ⟨P, ⟨hT, hPB, _⟩, _⟩ := T.existsUnique_pinning_rootVector_eq hH hB hBT x
    (fun α hα ↦ (hx α hα).1) fun α hα ↦ (hx α hα).2
  exact ⟨P, hT, hPB⟩

/-- Every split maximal torus of a reductive group over an algebraically closed field of
characteristic zero is the torus of a pinning. -/
theorem exists_pinning_torus_eq [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) : ∃ P : Pinning k H r, P.torus = T := by
  obtain ⟨B, hBT, hB⟩ := HopfIdeal.IsMaximalTorus.exists_isBorelOverAlgClosed_le
    (H := FiniteTypeCommHopfAlgCat.of k H) T.isMaximalTorus_definingIdeal
  obtain ⟨P, hT, _⟩ := T.exists_pinning hH
    (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed.mpr hB) hBT
  exact ⟨P, hT⟩

end SplitMaximalTorus

/-- **Every reductive group over an algebraically closed field of characteristic zero has a
pinning**, whose torus has some rank `r`. -/
theorem Pinning.exists_nonempty_of_isAlgClosed [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    ∃ r : ℕ, Nonempty (Pinning k H r) := by
  obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (H := H)
  obtain ⟨P, _⟩ := T.exists_pinning_torus_eq hH
  exact ⟨r, ⟨P⟩⟩

end TauCeti
