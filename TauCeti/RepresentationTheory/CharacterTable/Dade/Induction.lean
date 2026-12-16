/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dade.Isometry
public import TauCeti.RepresentationTheory.Induction.TrivialIntersection
public import TauCeti.RepresentationTheory.Induction.VirtualCharacter

/-!
# The Dade isometry with trivial complements is induction

Let `(L, A, H)` be Dade data in a group `G` (`TauCeti.DadeDatum`) whose complements are all
trivial, `H a = ⊥` for every `a ∈ A`. Such data are the same as a trivial-intersection set `A` for
`L` avoiding `1` (Peterfalvi (2.3), `TauCeti.DadeDatum.isTISet` and `TauCeti.IsTISet.dadeDatum`).
This file proves that the Dade map is then ordinary induction `Ind_L^G` on `CF(L, A)`. Induction
carries characters to characters, so in this case the Dade map carries virtual characters to
virtual characters and is the Dade isometry, and every Dade isometry is induction. In particular
induction is an isometry on `CF(L, A)` and `(Ind_L^G f) a = f a` for `a ∈ A`. Nothing is assumed of
`L` beyond the data: `L` need not be a trivial-intersection subgroup, which is the setting of
`TauCeti.characterPairing_ind_ind_of_isTISet`.

The comparison is pointwise. A point of the Dade support is conjugate to some `a ∈ A`, where both
maps take the value `f a` (`Subgroup.indClassFun_apply_coe_of_isTISet`). Off the Dade support no
conjugate of the point lies in `A`, so both maps vanish
(`Subgroup.indClassFun_apply_eq_zero_of_forall_conj_notMem`).

## Main results

* `TauCeti.DadeDatum.dadeMap_eq_indClassFunction`: with trivial complements, the Dade map is
  induction from `L`, over any semiring of coefficients.
* `TauCeti.DadeDatum.isDadeExtension_indClassFunction`: with trivial complements, induction from
  `L` is the Dade isometry; in particular it preserves the Hermitian pairing on `CF(L, A)`.
* `TauCeti.IsDadeExtension.eq_indClassFunction`: with trivial complements, a Dade isometry is
  induction from `L`.

## References

* T. Peterfalvi, *Character Theory for the Odd Order Theorem*, LMS Lecture Note Series 272,
  Cambridge University Press (2000), Part I, (2.3) and §2.
* I. M. Isaacs, *Character Theory of Finite Groups*, Lemma 7.7.
-/

public section

namespace TauCeti

open _root_.Subgroup

variable {G : Type*} [Group G] {L : Subgroup G} {A : Set G} {H : G → Subgroup G}

/-- **The Dade map with trivial complements is induction** (Peterfalvi (2.3); Isaacs, Lemma 7.7):
under Dade data with `H a = ⊥` for every `a ∈ A`, the Dade map of `f ∈ CF(L, A)` is `Ind_L^G f`. -/
theorem DadeDatum.dadeMap_eq_indClassFunction {k : Type*} [Semiring k] [L.FiniteIndex]
    (hD : DadeDatum L A H) (hH : ∀ a ∈ A, H a = ⊥) (f : supportedClassFunctions k L A) :
    dadeMap k L A H f = L.indClassFunction f.val := by
  have hf := mem_supportedClassFunctions.1 f.property
  ext x
  by_cases hx : x ∈ dadeSupport A H
  · -- `x` is conjugate to a point `a` of `A`, where both maps take the value `f a`.
    obtain ⟨a, ha, u, hu, hx⟩ := mem_dadeSupport_iff.1 hx
    rw [hH a ha, mem_bot] at hu
    subst hu
    rw [hD.dadeMap_apply_of_isConj f (a := ⟨a, (hD.subset ha).1⟩) ha (H a).one_mem hx,
      ← ClassFunction.eq_of_isConj _ hx, mul_one, indClassFunction_apply,
      L.indClassFun_apply_coe_of_isTISet (hD.isTISet hH) f.val.property hf (x := ⟨a, _⟩) ha]
  · -- No conjugate of `x` lies in `A`, so both maps vanish at `x`.
    rw [dadeMap_apply_of_notMem f hx, indClassFunction_apply,
      L.indClassFun_apply_eq_zero_of_forall_conj_notMem hf]
    refine fun g hg => hx (mem_dadeSupport_iff.2 ⟨_, hg, 1, (H _).one_mem, ?_⟩)
    exact isConj_iff.2 ⟨g, by group⟩

variable {K : Type*} [RCLike K] [Fintype G] [Fintype L]

/-- **Induction is the Dade isometry for trivial complements** (Peterfalvi (2.3) and (2.6); Isaacs,
Lemma 7.7): under Dade data with `H a = ⊥` for every `a ∈ A`, induction from `L`, restricted to
`CF(L, A)`, preserves the normalized Hermitian pairing, extends each `f ∈ CF(L, A)` on `A`, and
carries virtual characters to virtual characters. -/
theorem DadeDatum.isDadeExtension_indClassFunction (hD : DadeDatum L A H)
    (hH : ∀ a ∈ A, H a = ⊥) :
    IsDadeExtension L A H (L.indClassFunction ∘ₗ (supportedClassFunctions K L A).subtype) := by
  have hT : L.indClassFunction ∘ₗ (supportedClassFunctions K L A).subtype = dadeMap K L A H :=
    LinearMap.ext fun f => (hD.dadeMap_eq_indClassFunction hH f).symm
  rw [hT, hD.isDadeExtension_iff]
  refine ⟨rfl, fun f hf => ?_⟩
  rw [hD.dadeMap_eq_indClassFunction hH, funext (indClassFunction_apply L f.val)]
  exact L.indClassFun_mem_virtualCharacters hf

/-- **A Dade isometry with trivial complements is induction** (Peterfalvi (2.3) and (2.6); Isaacs,
Lemma 7.7): under Dade data with `H a = ⊥` for every `a ∈ A`, a Dade isometry `T` agrees on
`CF(L, A)` with induction from `L`. -/
theorem IsDadeExtension.eq_indClassFunction
    {T : supportedClassFunctions K L A →ₗ[K] ClassFunction K G} (hT : IsDadeExtension L A H T)
    (hD : DadeDatum L A H) (hH : ∀ a ∈ A, H a = ⊥) (f : supportedClassFunctions K L A) :
    T f = L.indClassFunction f.val := by
  rw [hT.eq_dadeMap hD, hD.dadeMap_eq_indClassFunction hH]

end TauCeti
