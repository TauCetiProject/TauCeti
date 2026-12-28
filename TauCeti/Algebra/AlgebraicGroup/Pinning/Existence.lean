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

* `TauCeti.SplitMaximalTorus.pinningOfRootVector`: the pinning with torus `T`, Borel subgroup `B`
  and given nonzero vectors in the simple root spaces as root vectors, with
  `TauCeti.SplitMaximalTorus.pinningOfRootVector_rootVector`.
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

/-- A nonzero vector `x` of the root space of a simple root trivializes it by `c ↦ c • x`. -/
private theorem bijective_toSpanSingleton_of_isSimpleRoot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : T.IsSimpleRoot B α)
    {x : Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)}
    (hx₀ : x ≠ 0) : Function.Bijective (LinearMap.toSpanSingleton k _ x) :=
  ⟨smul_left_injective k hx₀, (finrank_eq_one_iff_of_ne_zero' _ hx₀).mp
    (T.finrank_adjointWeightSpace_eq_one hH ((T.isPositiveRoot_iff B α).mp
      ((T.isSimpleRoot_iff B α).mp hα).1).1)⟩

/-- **The pinning with given root vectors.** Let `T` be a split maximal torus of a reductive group
over a field of characteristic zero and let `B` be a Borel subgroup containing `T`. If `x α` is a
nonzero vector of the root space of every simple root `α` of `(T, B)`, this is the pinning with
torus `T`, Borel subgroup `B` and root vectors `x α`. The values of `x` at the other characters of
`T` do not matter. -/
noncomputable def pinningOfRootVector
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal)
    (x : (ULift.{u} (Fin r) →₀ ℤ) → Dual k (Bialgebra.CotangentSpace k H))
    (hx : ∀ α, T.IsSimpleRoot B α →
      x α ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hx₀ : ∀ α, T.IsSimpleRoot B α → x α ≠ 0) : Pinning k H r where
  reductive := reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH
  torus := T
  borel := B
  isBorel := hB
  borel_le_torus := hBT
  rootSpaceEquiv α := LinearEquiv.ofBijective _
    (T.bijective_toSpanSingleton_of_isSimpleRoot hH α.property (x := ⟨x α, hx α α.property⟩)
      (by simpa using hx₀ α α.property))

section pinningOfRootVector

variable (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
  (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
  (hBT : B ≤ T.definingIdeal)
  (x : (ULift.{u} (Fin r) →₀ ℤ) → Dual k (Bialgebra.CotangentSpace k H))
  (hx : ∀ α, T.IsSimpleRoot B α →
    x α ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
  (hx₀ : ∀ α, T.IsSimpleRoot B α → x α ≠ 0)

/-- The torus of the pinning with given root vectors is the given torus. -/
@[simp]
theorem pinningOfRootVector_torus : (T.pinningOfRootVector hH hB hBT x hx hx₀).torus = T :=
  (rfl)

/-- The Borel subgroup of the pinning with given root vectors is the given Borel subgroup. -/
@[simp]
theorem pinningOfRootVector_borel : (T.pinningOfRootVector hH hB hBT x hx hx₀).borel = B :=
  (rfl)

/-- The root vectors of the pinning with given root vectors are the given ones. -/
@[simp↓]
theorem pinningOfRootVector_rootVector
    (α : {α // (T.pinningOfRootVector hH hB hBT x hx hx₀).torus.IsSimpleRoot
      (T.pinningOfRootVector hH hB hBT x hx hx₀).borel α}) :
    (T.pinningOfRootVector hH hB hBT x hx hx₀).rootVector α = x α.val := by
  rw [Pinning.rootVector_def]
  -- By definition, the trivialization of `pinningOfRootVector` at `α` sends `c` to `c • x α`.
  exact one_smul k (x α.val)

include hH hB hBT hx hx₀ in
/-- **Nonzero simple root vectors determine a pinning.** Let `T` be a split maximal torus of a
reductive group over a field of characteristic zero and let `B` be a Borel subgroup containing `T`.
If `x α` is a nonzero vector of the root space of every simple root `α` of `(T, B)`, then exactly
one pinning has torus `T`, Borel subgroup `B` and root vectors `x α`, namely
`TauCeti.SplitMaximalTorus.pinningOfRootVector`. The values of `x` at the other characters of `T`
do not matter. -/
theorem existsUnique_pinning_rootVector_eq :
    ∃! P : Pinning k H r, P.torus = T ∧ P.borel = B ∧
      ∀ α (hα : P.torus.IsSimpleRoot P.borel α), P.rootVector ⟨α, hα⟩ = x α := by
  refine ⟨T.pinningOfRootVector hH hB hBT x hx hx₀,
    ⟨pinningOfRootVector_torus .., pinningOfRootVector_borel ..,
      fun α hα ↦ T.pinningOfRootVector_rootVector hH hB hBT x hx hx₀ ⟨α, hα⟩⟩, ?_⟩
  rintro Q ⟨hT, hQB, hQ⟩
  exact Pinning.ext_rootVector (by rw [hT, pinningOfRootVector_torus])
    (by rw [hQB, pinningOfRootVector_borel]) fun α hα _ ↦ by
      rw [hQ α hα, pinningOfRootVector_rootVector]

end pinningOfRootVector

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
  exact ⟨T.pinningOfRootVector hH hB hBT x (fun α hα ↦ (hx α hα).1) fun α hα ↦ (hx α hα).2,
    pinningOfRootVector_torus .., pinningOfRootVector_borel ..⟩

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
