/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import TauCeti.GroupTheory.Coxeter.ExchangeCondition
public import TauCeti.LinearAlgebra.RootSystem.BraidRelation
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic
import all TauCeti.LinearAlgebra.RootSystem.SimpleReflections

/-!
# The Coxeter presentation of the Weyl group

The Coxeter matrix of a base gives an abstract presented group. Its generators map to the simple
reflections of the Weyl group because those reflections satisfy the Coxeter relations, and the
resulting homomorphism is surjective because the simple reflections generate the Weyl group.

**Tits' theorem** says that this homomorphism is also injective: the braid relations are the only
relations among the simple reflections, so the Weyl group with its simple reflections is a Coxeter
system for the Coxeter matrix of the base. Its Coxeter length is the number of inversions, the
positive roots sent to negative roots.

The proof is the characterization of Coxeter systems by the exchange condition
(`CoxeterSystem.ofExchange`), applied with the inversion count as length function. The inversion
count is the least length of a word in the simple reflections (`TauCeti.isLeast_ncard_inversions`),
the product of two simple reflections has the order prescribed by the Coxeter matrix
(`RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_coxeterMatrixOfBase`), and the exchange
condition is the root-level strong exchange condition
(`RootPairing.exists_wordProd_drop_apply_eq_and_wordProd_eraseIdx_eq_mul_ofIdx`): when the last
letter does not lengthen a word, its simple root is an inversion of the word, and the reflection
in it deletes a letter.

## Main definitions

* `TauCeti.weylCoxeterHom`: the canonical homomorphism from the Coxeter group of a base to its Weyl
  group.
* `TauCeti.weylCoxeterSystem`: the Weyl group as a Coxeter system for the Coxeter matrix of a
  base.
* `RootPairing.Base.leftDescents`: the set of the simple roots whose reflections shorten a
  Weyl-group element on the left.

## Main results

* `TauCeti.weylCoxeterHom_apply_simple`: the abstract generator maps to the corresponding simple
  root reflection.
* `TauCeti.weylCoxeterHom_wordProd`: the homomorphism sends an abstract word to the same word in
  the Weyl group.
* `TauCeti.weylCoxeterHom_surjective`: the canonical homomorphism is surjective.
* `TauCeti.weylCoxeterHom_injective`: **Tits' theorem**, the canonical homomorphism is injective.
* `TauCeti.weylCoxeterSystem_simple` and `TauCeti.weylCoxeterSystem_wordProd`: the simple
  reflections of the Coxeter system are the simple root reflections.
* `TauCeti.length_weylCoxeterSystem_ofIdx`: a simple root reflection has length one.
* `TauCeti.length_weylCoxeterSystem_eq`: the Coxeter length of a Weyl-group element is its number of
  inversions.
* `TauCeti.isReduced_weylCoxeterSystem_iff`: a word is reduced exactly when the element it spells
  has as many inversions as the word has letters.
* `RootPairing.exists_isReduced_forall_isLeftDescent`: some reduced word spells an element of which
  every simple reflection is a left descent (a reduced word of the longest element of the Weyl
  group).
* `RootPairing.weylCoxeterSystem_isReflection_ofIdx` and
  `RootPairing.weylCoxeterSystem_isReflection_iff_exists_ofIdx`: the reflections of the Coxeter
  system are precisely the root reflections.
* `RootPairing.bruhatStep_ofIdx_mul_iff_mem_inversions`: for a positive root `β`, `s_β w → w` is an
  edge of the Bruhat graph exactly when `β` is an inversion of `w⁻¹`.
* `RootPairing.bruhatStep_iff_exists_isPos` and
  `RootPairing.bruhatLE_iff_exists_isPos_of_length_eq_add_one`: the edges of the Bruhat graph are
  the left multiplications by positive root reflections that increase the length, and they are the
  Bruhat relations between elements of consecutive lengths.

## References

* J. Tits, *Le problème des mots dans les groupes de Coxeter*, Symposia Mathematica 1 (1969),
  175--185.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter VI, §1, no. 5, Theorem 2.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29 (1990), Sections 1.5--1.9.
-/

public section

namespace TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] (b : P.Base)

/-- The canonical homomorphism from the abstract Coxeter group attached to a base to its Weyl
group, sending each abstract generator to the corresponding simple root reflection. -/
noncomputable def weylCoxeterHom :
    (coxeterMatrixOfBase P b).Group →* P.weylGroup :=
  (coxeterMatrixOfBase P b).toCoxeterSystem.lift
    ⟨fun i : b.support => RootPairing.weylGroup.ofIdx P (i : ι),
      RootPairing.weylGroup.pow_coxeterMatrixOfBase_ofIdx_mul_ofIdx_eq_one P b⟩

/-- The canonical homomorphism sends an abstract Coxeter generator to the corresponding simple
root reflection. -/
@[simp]
theorem weylCoxeterHom_apply_simple (i : b.support) :
    weylCoxeterHom P b ((coxeterMatrixOfBase P b).simple i) =
      RootPairing.weylGroup.ofIdx P (i : ι) :=
  (coxeterMatrixOfBase P b).toCoxeterSystem.lift_apply_simple
    (RootPairing.weylGroup.pow_coxeterMatrixOfBase_ofIdx_mul_ofIdx_eq_one P b) i

/-- The canonical homomorphism sends a word in the abstract Coxeter generators to the same word in
the simple reflections of the Weyl group. -/
@[simp]
theorem weylCoxeterHom_wordProd (l : List b.support) :
    weylCoxeterHom P b ((coxeterMatrixOfBase P b).toCoxeterSystem.wordProd l) = wordProd P b l := by
  simp [CoxeterSystem.wordProd, wordProd, map_list_prod]

variable [P.IsReduced]

/-- The canonical homomorphism from the Coxeter presentation to the Weyl group is surjective. -/
theorem weylCoxeterHom_surjective : Function.Surjective (weylCoxeterHom P b) := by
  intro w
  obtain ⟨l, hl⟩ := exists_wordProd_eq P b w
  exact ⟨(coxeterMatrixOfBase P b).toCoxeterSystem.wordProd l, by simpa using hl⟩


omit [P.IsReduced] in
/-- The product of the images of two abstract generators has the order prescribed by the Coxeter
matrix of the base. -/
private theorem orderOf_weylCoxeterHom_simple_mul_simple (i i' : b.support) :
    orderOf (weylCoxeterHom P b ((coxeterMatrixOfBase P b).toCoxeterSystem.simple i) *
      weylCoxeterHom P b ((coxeterMatrixOfBase P b).toCoxeterSystem.simple i')) =
        coxeterMatrixOfBase P b i i' := by
  simp

/-- The inversion count is the least length of an abstract word spelling an element. -/
private theorem isLeast_ncard_inversions_weylCoxeterHom (w : P.weylGroup) :
    IsLeast {n | ∃ l : List b.support,
        weylCoxeterHom P b ((coxeterMatrixOfBase P b).toCoxeterSystem.wordProd l) = w ∧
          l.length = n} ((inversions P b w).ncard) := by
  simpa only [weylCoxeterHom_wordProd] using isLeast_ncard_inversions P b w

/-- The exchange condition for the simple reflections of the Weyl group, read off the inversion
count: if appending a simple reflection to a word does not raise the inversion count, its simple
root is an inversion of the word, and the strong exchange condition deletes a letter. -/
private theorem exchange_weylCoxeterHom (l : List b.support) (i : b.support)
    (hl : (inversions P b (weylCoxeterHom P b
      ((coxeterMatrixOfBase P b).toCoxeterSystem.wordProd l))).ncard = l.length)
    (hle : (inversions P b (weylCoxeterHom P b
      ((coxeterMatrixOfBase P b).toCoxeterSystem.wordProd l *
        (coxeterMatrixOfBase P b).toCoxeterSystem.simple i))).ncard ≤ l.length) :
    ∃ j < l.length,
      weylCoxeterHom P b ((coxeterMatrixOfBase P b).toCoxeterSystem.wordProd (l.eraseIdx j)) =
        weylCoxeterHom P b ((coxeterMatrixOfBase P b).toCoxeterSystem.wordProd l *
          (coxeterMatrixOfBase P b).toCoxeterSystem.simple i) := by
  simp only [map_mul, weylCoxeterHom_wordProd, CoxeterMatrix.toCoxeterSystem_simple,
    weylCoxeterHom_apply_simple] at hl hle ⊢
  have hpos := b.isPos_of_mem_support i.property
  have hlt : (inversions P b (wordProd P b l * RootPairing.weylGroup.ofIdx P (i : ι))).ncard <
      (inversions P b (wordProd P b l)).ncard := by
    rcases ncard_inversions_mul_ofIdx P (wordProd P b l) b i.property with h | h <;> omega
  have hmem := (ncard_inversions_mul_ofIdx_lt_iff P b _ hpos).mp hlt
  obtain ⟨j, hj, -, hprod⟩ :=
    P.exists_wordProd_drop_apply_eq_and_wordProd_eraseIdx_eq_mul_ofIdx b hpos l
      ((mem_inversions P b _ _).mp hmem).2
  exact ⟨j, hj, hprod⟩

/-- **Tits' theorem: the braid relations are the only relations among the simple reflections.**
The canonical homomorphism from the Coxeter group of a base to the Weyl group is injective. -/
theorem weylCoxeterHom_injective : Function.Injective (weylCoxeterHom P b) :=
  (coxeterMatrixOfBase P b).toCoxeterSystem.injective_of_exchange (weylCoxeterHom P b)
    (fun w ↦ (inversions P b w).ncard) (orderOf_weylCoxeterHom_simple_mul_simple P b)
    (fun w ↦ isLeast_ncard_inversions_weylCoxeterHom P b (weylCoxeterHom P b w))
    (exchange_weylCoxeterHom P b)

/-- **The Weyl group is a Coxeter system.** For a base `b` of a finite reduced crystallographic
root system, the Weyl group with the simple reflections of `b` is a Coxeter system for the Coxeter
matrix of `b`: by Tits' theorem, it is the abstract Coxeter group of that matrix. -/
noncomputable def weylCoxeterSystem :
    CoxeterSystem (coxeterMatrixOfBase P b) P.weylGroup :=
  (coxeterMatrixOfBase P b).toCoxeterSystem.ofExchange (weylCoxeterHom P b)
    (fun w ↦ (inversions P b w).ncard) (orderOf_weylCoxeterHom_simple_mul_simple P b)
    (isLeast_ncard_inversions_weylCoxeterHom P b) (exchange_weylCoxeterHom P b)

/-- The simple reflections of the Coxeter system of the Weyl group are the simple root
reflections. -/
@[simp]
theorem weylCoxeterSystem_simple (i : b.support) :
    (weylCoxeterSystem P b).simple i = RootPairing.weylGroup.ofIdx P (i : ι) := by
  rw [weylCoxeterSystem, CoxeterSystem.ofExchange_simple, CoxeterMatrix.toCoxeterSystem_simple,
    weylCoxeterHom_apply_simple]

/-- The reflection in a simple root has length one in the Coxeter system of the Weyl group. -/
theorem length_weylCoxeterSystem_ofIdx {i : ι} (hi : i ∈ b.support) :
    (weylCoxeterSystem P b).length (RootPairing.weylGroup.ofIdx P i) = 1 := by
  rw [← weylCoxeterSystem_simple P b ⟨i, hi⟩, CoxeterSystem.length_simple]

/-- A word in the simple reflections of the Coxeter system of the Weyl group spells the same
element as the word in the simple root reflections. -/
@[simp]
theorem weylCoxeterSystem_wordProd (l : List b.support) :
    (weylCoxeterSystem P b).wordProd l = wordProd P b l := by
  rw [weylCoxeterSystem, CoxeterSystem.ofExchange_wordProd, weylCoxeterHom_wordProd]

/-- **Length equals inversions.** The Coxeter length of a Weyl-group element is the number of
positive roots it sends to negative roots. -/
@[simp]
theorem length_weylCoxeterSystem_eq (w : P.weylGroup) :
    (weylCoxeterSystem P b).length w = (inversions P b w).ncard :=
  CoxeterSystem.length_ofExchange _ _ _ _ _ w

/-- A word in the simple reflections is reduced exactly when the element it spells has as many
inversions as the word has letters. -/
theorem isReduced_weylCoxeterSystem_iff (l : List b.support) :
    (weylCoxeterSystem P b).IsReduced l ↔ (inversions P b (wordProd P b l)).ncard = l.length := by
  rw [CoxeterSystem.IsReduced, weylCoxeterSystem_wordProd, length_weylCoxeterSystem_eq]

/-- **A reduced word for the longest element**: some reduced word in the simple reflections spells
an element of which every simple reflection is a left descent. -/
theorem _root_.RootPairing.exists_isReduced_forall_isLeftDescent :
    ∃ ω : List b.support, (weylCoxeterSystem P b).IsReduced ω ∧
      ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i := by
  have := P.finite_weylGroup_of_base b
  obtain ⟨w, hw⟩ := (weylCoxeterSystem P b).exists_forall_isLeftDescent
  obtain ⟨ω, hω, rfl⟩ := (weylCoxeterSystem P b).exists_isReduced w
  exact ⟨ω, hω, hw⟩

/-- **Root reflections are Coxeter reflections.** The reflection in any root, simple or not, is a
conjugate of a simple reflection of the Coxeter system of the Weyl group, because every root is
Weyl-conjugate to a simple root. -/
theorem _root_.RootPairing.weylCoxeterSystem_isReflection_ofIdx (i : ι) :
    (weylCoxeterSystem P b).IsReflection (RootPairing.weylGroup.ofIdx P i) := by
  obtain ⟨j, hj, w, rfl⟩ := exists_mem_support_weylGroupToPerm_eq b i
  refine ⟨w, ⟨j, hj⟩, ?_⟩
  rw [weylCoxeterSystem_simple, RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj]

/-- **Coxeter reflections of a Weyl group are precisely the root reflections.** Every conjugate of
a simple reflection is the reflection in the transported simple root, and conversely every root is
in the Weyl orbit of a simple root. -/
theorem _root_.RootPairing.weylCoxeterSystem_isReflection_iff_exists_ofIdx {w : P.weylGroup} :
    (weylCoxeterSystem P b).IsReflection w ↔ ∃ i : ι, w = RootPairing.weylGroup.ofIdx P i := by
  refine ⟨?_, fun ⟨i, hi⟩ ↦ hi ▸ P.weylCoxeterSystem_isReflection_ofIdx b i⟩
  rintro ⟨u, j, rfl⟩
  exact ⟨P.weylGroupToPerm u j, by
    rw [weylCoxeterSystem_simple, RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj]⟩

/-- **Bruhat steps by root reflections.** For a positive root `β`, reflecting in `β` moves `w` one
step down the Bruhat graph, `s_β w → w`, exactly when `β` is an inversion of `w⁻¹`. -/
theorem _root_.RootPairing.bruhatStep_ofIdx_mul_iff_mem_inversions (w : P.weylGroup) {β : ι}
    (hβ : b.IsPos β) :
    (weylCoxeterSystem P b).BruhatStep (RootPairing.weylGroup.ofIdx P β * w) w ↔
      β ∈ inversions P b w⁻¹ := by
  rw [← ncard_inversions_ofIdx_mul_lt_iff P b w hβ, ← length_weylCoxeterSystem_eq,
    ← length_weylCoxeterSystem_eq]
  refine ⟨CoxeterSystem.BruhatStep.length_lt, fun hlt ↦ ?_⟩
  have hstep := (weylCoxeterSystem P b).bruhatStep_mul_left
    (P.weylCoxeterSystem_isReflection_ofIdx b β) (u := RootPairing.weylGroup.ofIdx P β * w)
    (by rwa [← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul])
  rwa [← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul] at hstep

/-- **The edges of the Bruhat graph of a Weyl group**: `u → w` is an edge exactly when `w = s_β u`
for a positive root `β` and `w` is longer than `u`. -/
theorem _root_.RootPairing.bruhatStep_iff_exists_isPos {u w : P.weylGroup} :
    (weylCoxeterSystem P b).BruhatStep u w ↔ ∃ β, b.IsPos β ∧
      w = RootPairing.weylGroup.ofIdx P β * u ∧
        (weylCoxeterSystem P b).length u < (weylCoxeterSystem P b).length w := by
  let := P.indexNeg
  refine ⟨fun h ↦ ?_, fun ⟨β, _, hw, hlt⟩ ↦
    (CoxeterSystem.bruhatStep_iff _).mpr ⟨_, P.weylCoxeterSystem_isReflection_ofIdx b β, hw, hlt⟩⟩
  obtain ⟨t, ht, hw, hlt⟩ := (CoxeterSystem.bruhatStep_iff _).mp h
  obtain ⟨γ, rfl⟩ := (P.weylCoxeterSystem_isReflection_iff_exists_ofIdx b).mp ht
  rcases RootPairing.Base.IsPos.or_neg b γ with hγ | hγ
  · exact ⟨γ, hγ, hw, hlt⟩
  · exact ⟨-γ, hγ, by rw [RootPairing.weylGroup.ofIdx_neg, hw], hlt⟩

/-- If `w` is one longer than `u`, then `u ≤ w` in the Bruhat order exactly when `w = s_β u` for a
positive root `β`. -/
theorem _root_.RootPairing.bruhatLE_iff_exists_isPos_of_length_eq_add_one {u w : P.weylGroup}
    (h : (weylCoxeterSystem P b).length w = (weylCoxeterSystem P b).length u + 1) :
    (weylCoxeterSystem P b).BruhatLE u w ↔
      ∃ β, b.IsPos β ∧ w = RootPairing.weylGroup.ofIdx P β * u := by
  rw [CoxeterSystem.bruhatLE_iff_bruhatStep_of_length_eq_add_one _ h,
    P.bruhatStep_iff_exists_isPos b]
  exact exists_congr fun β ↦ and_congr_right fun _ ↦ and_iff_left (by omega)

/-! ### Left descent sets -/

section LeftDescents

variable {P}

open scoped Classical in
/-- **The left descent set** of an element `y` of the Weyl group: the simple roots `αᵢ` with
`ℓ(sᵢ y) < ℓ(y)`. -/
noncomputable def _root_.RootPairing.Base.leftDescents (y : P.weylGroup) : Finset b.support :=
  {i | (weylCoxeterSystem P b).IsLeftDescent y i}

variable {b} in
/-- A simple root lies in the left descent set of `y` exactly when it is a left descent of `y`. -/
@[simp]
theorem _root_.RootPairing.Base.mem_leftDescents {y : P.weylGroup} {i : b.support} :
    i ∈ b.leftDescents y ↔ (weylCoxeterSystem P b).IsLeftDescent y i := by
  simp [RootPairing.Base.leftDescents]

/-- The identity has no left descents. -/
@[simp]
theorem _root_.RootPairing.Base.leftDescents_one : b.leftDescents 1 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi ↦
    (weylCoxeterSystem P b).not_isLeftDescent_one i (RootPairing.Base.mem_leftDescents.mp hi)

/-- The only left descent of a simple reflection is its own simple root. -/
@[simp]
theorem _root_.RootPairing.Base.leftDescents_ofIdx (i : b.support) :
    b.leftDescents (RootPairing.weylGroup.ofIdx P (i : ι)) = {i} := by
  ext j
  -- `sⱼ sᵢ` is shorter than `sᵢ` exactly when it is the identity, that is, when `sⱼ = sᵢ`.
  have hdesc : (weylCoxeterSystem P b).IsLeftDescent (RootPairing.weylGroup.ofIdx P (i : ι)) j ↔
      RootPairing.weylGroup.ofIdx P (j : ι) = RootPairing.weylGroup.ofIdx P (i : ι) := by
    simp only [← weylCoxeterSystem_simple P b]
    rw [CoxeterSystem.IsLeftDescent, CoxeterSystem.length_simple, Nat.lt_one_iff,
      CoxeterSystem.length_eq_zero_iff, mul_eq_one_iff_eq_inv, CoxeterSystem.inv_simple]
  rw [RootPairing.Base.mem_leftDescents, Finset.mem_singleton, Subtype.ext_iff]
  exact hdesc.trans <| RootPairing.ofIdx_eq_ofIdx_iff_of_mem_posRoots P b
    (support_subset_posRoots P b j.property) (support_subset_posRoots P b i.property)

end LeftDescents

end TauCeti
