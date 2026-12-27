/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.GroupLike
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.TensorPower.Basic
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.Overgroup
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.PowerComodule
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.TensorPower.Normalizer
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Opposite

/-!
# Recognizing `SL₂` by its characters and highest weights

Let `T` be the diagonal torus of `SL₂` over a field `k`, and let `H` be an affine group with a
morphism to `SL₂` whose image contains `T`. This file gives conditions on the representations of `H`
under which the image is all of `SL₂`. On coordinate rings the morphism is a bialgebra morphism
`q : O(SL₂) → B`, and its image is `SL₂` exactly when `q` is injective. Neither `H` nor its image is
assumed to be reduced.

* If `2 ≠ 0` in `k` and `H` has no nontrivial characters, then the image is `SL₂`. For closed
  subgroups `H ⊆ SL₂` containing `T` the converse holds too, since `SL₂` is perfect.
* If `2 = 0` in `k` and `H` has no nontrivial characters, there is one more possibility: the reduced
  subgroup of the image is the normalizer `N(T)`. The normalizer itself is an example. It is
  excluded if the invariants of `H` in the even tensor powers of the standard representation have at
  most the dimension of the invariants of `SL₂` in characteristic zero.
* The simple representations of `H` have weights, for a cocharacter lifting that of `T`. If their
  highest weights are nonnegative and separate them, then `H` has no nontrivial characters.

Together these are the lemma by which Fargues and Scholze identify the special fibre of the dual
group of `PGL₂` with `SL₂`. In characteristic two the highest weights do not suffice, because they
separate the simple representations of `N(T)` as well
(`TauCeti.SpecialLinear.torusNormalizer_forall_exists_hom_bijective_iff`), and the count of
invariants is an additional hypothesis.

## The argument

Write `[[a, b], [c, d]]` for the matrix of coordinate functions. The reduced subgroup of the image
is `T`, `N(T)`, one of the two Borel subgroups containing `T`, or `SL₂`. If it is not `SL₂`, then
one of `b` and `c` is nilpotent on `H`, or `a b` and `c d` are both nilpotent on `H`. Replace the
matrix by that of its `Q`-th powers, for a large power `Q` of the characteristic exponent; it still
defines a morphism to `SL₂`. In the first case the function `d ^ Q` is a character of `H` of weight
`-Q`. In the second case the new morphism factors through `N(T)`, and the pullback of the sign
character is `a ^ Q d ^ Q + b ^ Q c ^ Q`. If this is trivial and `2 ≠ 0`, then `b c` is nilpotent,
hence so is `b`, and the first case applies.

## Main declarations

* `TauCeti.SpecialLinear.injective_or_isNilpotent_of_forall_groupLike_eq_one`: the image of a group
  without nontrivial characters is `SL₂`, or `2 = 0` and its reduced subgroup lies in `N(T)`.
* `TauCeti.SpecialLinear.eq_bot_iff_forall_groupLike_eq_one`: if `2 ≠ 0`, a closed subgroup of `SL₂`
  containing `T` is `SL₂` exactly when it has no nontrivial characters.
* `TauCeti.SpecialLinear.injective_of_highestWeight`: the criterion by highest weights, in every
  characteristic.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VI.11.2, p. 237.
-/

public section

open CategoryTheory Function WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.SpecialLinear

universe u v w

attribute [local instance] standardComodule

variable {k : Type u} [Field k]

/-- The coordinate functions of `SL₂`: the entries of the coefficient matrix of the standard
representation. -/
local notation "x" => Comodule.coefficientMatrix (C := coordinateHopfAlgebra k 2)
  (Pi.basisFun k (Fin 2))

/-- The determinant equation `a d - b c = 1` for the coordinate functions of `SL₂`. -/
private theorem coefficientMatrix_mul_sub_mul_eq_one : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by
  rw [← Matrix.det_fin_two, det_coefficientMatrix_basisFun]

/-- The cocharacter `t ↦ diag(t, t⁻¹)` on the coordinate functions. -/
private theorem simpleCorootCocharacter_coefficientMatrix (i j : Fin 2) :
    simpleCorootCocharacter 1 k 0 (x i j) =
      !![LaurentPolynomial.T 1, 0; 0, LaurentPolynomial.T (-1)] i j := by
  rw [← torusNormalizerCocharacter_torusNormalizerMatrix,
    ← torusNormalizerRestrict_coefficientMatrix, torusNormalizerCocharacter_torusNormalizerRestrict]

section Morphism

variable {B : Type v} [CommRing B] [HopfAlgebra k B] {q : coordinateHopfAlgebra k 2 →ₐc[k] B}

/-- If the image of a morphism to `SL₂` contains the diagonal torus, then the morphism is surjective
or some coordinate functions are nilpotent along it. This is the classification of the reduced
closed subgroups containing the torus. -/
private theorem injective_or_isNilpotent (hT : ∀ y, q y = 0 → y ∈ diagonalTorusDefiningIdeal 1 k) :
    Injective q ∨ (IsNilpotent (q (x 0 1)) ∨ IsNilpotent (q (x 1 0))) ∨
      ∀ i, IsNilpotent (q (x i 0 * x i 1)) := by
  have hle : HopfIdeal.ker q ≤ diagonalTorusDefiningIdeal 1 k :=
    fun y hy ↦ hT y ((HopfIdeal.mem_ker q).mp hy)
  have hnil {J : HopfIdeal k (coordinateHopfAlgebra k 2)}
      (hJ : (HopfIdeal.ker q).toIdeal.radical = J.toIdeal) {y : coordinateHopfAlgebra k 2}
      (hy : y ∈ J) : IsNilpotent (q y) := by
    rw [← HopfIdeal.mem_toIdeal, ← hJ] at hy
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, by rw [← map_pow]; exact (HopfIdeal.mem_ker q).mp (HopfIdeal.mem_toIdeal.mp hn)⟩
  have hmem {J : HopfIdeal k (coordinateHopfAlgebra k 2)} {i j : Fin 2}
      (h : pointsMulEquiv (R := k) (A := CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) J) 2
        (CommHopfAlgCat.universalPoint _ J) i j = 0) : x i j ∈ J := by
    rwa [← CommHopfAlgCat.universalPoint_apply_eq_zero_iff, ofConv_coefficientMatrix]
  have huniv (J : HopfIdeal k (coordinateHopfAlgebra k 2)) :=
    CommHopfAlgCat.universalPoint_mem_quotientPointsSubgroup _ J
  rcases (le_diagonalTorusDefiningIdeal_one_iff_radical _).mp hle with h | h | h | h | h
  · exact .inr <| .inl <| .inl <| hnil h <| hmem
      ((mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff _ _).mp (huniv _)).1
  · exact .inr <| .inr fun i ↦ hnil h (normalizer_diagonalTorusDefiningIdeal_one_le_iff.mp le_rfl i)
  · refine .inr <| .inl <| .inr <| hnil h <| hmem ?_
    exact SL2Borel.mem_iff.mp ((Borel.mem_definingPointsSubgroup_iff _ _).mp (huniv _))
  · exact .inr <| .inl <| .inl <| hnil h <| hmem
      ((UpperTriangular.mem_quotientPointsSubgroup_conjugate_weylPoint_iff _ _).mp (huniv _))
  · refine .inl <| (HopfIdeal.ker_eq_bot_iff q).mp <| le_bot_iff.mp ?_
    exact HopfIdeal.toIdeal_le_toIdeal.mp (Ideal.le_radical.trans h.le)

/-- If two functions on `SL₂` are nilpotent along a morphism, there is another morphism along which
their pullbacks by a power of the Frobenius vanish: its coordinate matrix consists of the `Q`-th
powers, for a power `Q` of the characteristic exponent. -/
private theorem exists_bialgHom_forall_coefficientMatrix_eq_pow {ι : Type*} [Finite ι]
    {y : ι → coordinateHopfAlgebra k 2} (hy : ∀ i, IsNilpotent (q (y i))) :
    ∃ (Q : ℕ) (f : coordinateHopfAlgebra k 2 →ₐc[k] B), Q ≠ 0 ∧ (∀ i, q (y i) ^ Q = 0) ∧
      ∀ i j, f (x i j) = q (x i j) ^ Q := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  cases ‹ExpChar k p› with
  | zero =>
    have := HopfIdeal.isReduced_quotient_of_charZero (HopfIdeal.ker q)
    refine ⟨1, q, one_ne_zero, fun i ↦ ?_, fun i j ↦ (pow_one _).symm⟩
    obtain ⟨n, hn⟩ := hy i
    rw [← map_pow, ← HopfIdeal.mem_ker, ← HopfIdeal.mem_toIdeal] at hn
    rw [pow_one, ← HopfIdeal.mem_ker, ← HopfIdeal.mem_toIdeal]
    exact (Ideal.isRadical_iff_quotient_reduced _).mpr this ⟨n, hn⟩
  | prime hp =>
    have := Fact.mk hp
    choose n hn using hy
    obtain ⟨r, hr⟩ := (Set.finite_range n).bddAbove
    refine ⟨p ^ r, q.comp (frobeniusBialgHom k p 2 ^ r), pow_ne_zero _ hp.ne_zero, fun i ↦ ?_,
      fun i j ↦ ?_⟩
    · exact pow_eq_zero_of_le ((hr ⟨i, rfl⟩).trans (Nat.lt_pow_self hp.one_lt).le) (hn i)
    · rw [BialgHom.comp_apply, frobeniusBialgHom_pow_coefficientMatrix, map_pow]

/-- The comultiplication of a coordinate function is given by matrix multiplication. -/
private theorem comul_map_coefficientMatrix (f : coordinateHopfAlgebra k 2 →ₐc[k] B)
    (i j : Fin 2) : Coalgebra.comul (R := k) (f (x i j)) =
      f (x i 0) ⊗ₜ[k] f (x 0 j) + f (x i 1) ⊗ₜ[k] f (x 1 j) := by
  rw [← CoalgHomClass.map_comp_comul_apply, Comodule.comul_coefficientMatrix_eq_sum, map_sum,
    Fin.sum_univ_two]
  simp only [TensorProduct.map_tmul, LinearMap.coe_ofClass]

/-- If one of the off-diagonal coordinate functions is nilpotent along a morphism to `SL₂`, then a
power of the last coordinate function is a character. -/
private theorem exists_groupLike_eq_pow
    (h : IsNilpotent (q (x 0 1)) ∨ IsNilpotent (q (x 1 0))) :
    ∃ (Q : ℕ) (g : GroupLike k B), Q ≠ 0 ∧ (g : B) = q (x 1 1) ^ Q := by
  obtain ⟨i, j, hij, hn⟩ : ∃ i j : Fin 2, i ≠ j ∧ IsNilpotent (q (x i j)) :=
    h.elim (⟨0, 1, zero_ne_one, ·⟩) (⟨1, 0, one_ne_zero, ·⟩)
  obtain ⟨Q, f, hQ, h0, hf⟩ :=
    exists_bialgHom_forall_coefficientMatrix_eq_pow (ι := Unit) fun _ ↦ hn
  have h0' : f (x i j) = 0 := (hf i j).trans (h0 ())
  refine ⟨Q, ⟨f (x 1 1), ⟨?_, ?_⟩⟩, hQ, hf 1 1⟩
  · rw [CoalgHomClass.counit_comp_apply, Comodule.counit_coefficientMatrix, ite_eq_left rfl]
  · rw [comul_map_coefficientMatrix]
    fin_cases i <;> fin_cases j <;> simp_all

/-- **The image of a group without nontrivial characters.** Let `H` be an affine group over a field
`k` whose only character is the trivial one, with a morphism to `SL₂` whose image contains the
diagonal torus `T`; it is given on coordinate rings by `q`. Then the image is `SL₂`, that is, `q` is
injective, or `2 = 0` in `k` and the equations `a b = 0` and `c d = 0` of the normalizer of `T` hold
on `H` up to nilpotents. No reducedness is assumed. -/
theorem injective_or_isNilpotent_of_forall_groupLike_eq_one (hB : ∀ g : GroupLike k B, g = 1)
    (hT : ∀ y, q y = 0 → y ∈ diagonalTorusDefiningIdeal 1 k) :
    Injective q ∨ (2 : k) = 0 ∧ ∀ i, IsNilpotent (q (x i 0 * x i 1)) := by
  -- No off-diagonal coordinate function is nilpotent: `d ^ Q` would be a nontrivial character.
  have hoff : ¬ (IsNilpotent (q (x 0 1)) ∨ IsNilpotent (q (x 1 0))) := fun h ↦ by
    obtain ⟨Q, g, hQ, hg⟩ := exists_groupLike_eq_pow h
    have h1 := mem_diagonalTorusDefiningIdeal_one_iff.mp <| hT (x 1 1 ^ Q - 1) <| by
      rw [map_sub, map_pow, map_one, ← hg, hB g, GroupLike.val_one, sub_self]
    rw [map_sub, map_pow, map_one, simpleCorootCocharacter_coefficientMatrix, sub_eq_zero,
      ← LaurentPolynomial.T_zero] at h1
    have h2 := congrArg LaurentPolynomial.degree ((LaurentPolynomial.T_pow (-1) Q).symm.trans h1)
    simp only [LaurentPolynomial.degree_T, WithBot.coe_inj] at h2
    exact hQ (by omega)
  refine (injective_or_isNilpotent hT).imp_right fun h ↦ ?_
  have hN := h.resolve_left hoff
  refine ⟨?_, hN⟩
  obtain ⟨Q, f, _, h0, hf⟩ := exists_bialgHom_forall_coefficientMatrix_eq_pow hN
  have hf0 (i : Fin 2) : f (x i 0 * x i 1) = 0 := by
    rw [map_mul, hf, hf, ← mul_pow, ← map_mul, h0]
  -- The pullback of the sign character of `N(T)` along the Frobenius twist is trivial.
  have hsign := congrArg GroupLike.val (hB ((torusNormalizerLift f hf0).mapGroupLike
    (torusNormalizerSign k)))
  rw [BialgHom.val_mapGroupLike, val_torusNormalizerSign, GroupLike.val_one] at hsign
  simp only [← torusNormalizerRestrict_coefficientMatrix, ← map_mul, ← map_add,
    torusNormalizerLift_torusNormalizerRestrict] at hsign
  have hdet := congrArg f (coefficientMatrix_mul_sub_mul_eq_one (k := k))
  have h01 := hf0 0
  simp only [map_add, map_sub, map_mul, map_one] at hsign hdet h01
  by_contra h2
  have h2' : IsUnit (2 : B) := by
    simpa only [map_ofNat] using (IsUnit.mk0 _ h2).map (algebraMap k B)
  -- So `b ^ Q c ^ Q = 0`, and `b ^ Q = b ^ Q (a ^ Q d ^ Q - b ^ Q c ^ Q) = 0`.
  have hbc : f (x 0 1) * f (x 1 0) = 0 :=
    h2'.mul_right_eq_zero.mp (by linear_combination hsign - hdet)
  refine hoff (.inl ⟨Q, ?_⟩)
  rw [← hf]
  linear_combination -f (x 0 1) * hdet + f (x 1 1) * h01 - f (x 0 1) * hbc

/-- **A group without nontrivial characters in characteristic different from two.** If `2 ≠ 0` in
`k`, an affine group over `k` without nontrivial characters, with a morphism to `SL₂` whose image
contains the diagonal torus, maps onto `SL₂`. -/
theorem injective_of_forall_groupLike_eq_one (h2 : (2 : k) ≠ 0)
    (hB : ∀ g : GroupLike k B, g = 1)
    (hT : ∀ y, q y = 0 → y ∈ diagonalTorusDefiningIdeal 1 k) : Injective q :=
  (injective_or_isNilpotent_of_forall_groupLike_eq_one hB hT).resolve_right fun h ↦ h2 h.1

/-- **A group without nontrivial characters in arbitrary characteristic.** Let `H` be an affine
group over a field `k` without nontrivial characters, and let `H` map to `SL₂` with image containing
the diagonal torus. If `2 = 0` in `k`, suppose that in every even tensor power of the standard
representation the dimension of the `H`-invariants is at most the dimension of the `SL₂`-invariants
over a domain `F` of characteristic zero. Then `H` maps onto `SL₂`. The normalizer of the diagonal
torus shows that the condition for `2 = 0` cannot be dropped. -/
theorem injective_of_forall_finrank_fixedSubcomodule_le (hB : ∀ g : GroupLike k B, g = 1)
    (hT : ∀ y, q y = 0 → y ∈ diagonalTorusDefiningIdeal 1 k)
    (F : Type w) [CommRing F] [IsDomain F] [CharZero F]
    (hF : (2 : k) = 0 → ∀ n, Even n →
      Module.finrank k (Comodule.fixedSubcomodule k B
          ((FGComoduleCat.corestrict.{u, u, v, u} q.toCoalgHom).obj
            (standardTensorPow k 2 n))).toSubmodule ≤
        Module.finrank F (Comodule.fixedSubcomodule F (coordinateHopfAlgebra F 2)
          (standardTensorPow F 2 n)).toSubmodule) : Injective q :=
  (injective_or_isNilpotent_of_forall_groupLike_eq_one hB hT).resolve_right fun ⟨h2, h⟩ ↦ by
    have : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact not_and_isNilpotent_of_forall_finrank_fixedSubcomodule_le q F (hF h2) ⟨h 0, h 1⟩

/-- **Recognition of `SL₂` by highest weights** (Fargues–Scholze, Lemma VI.11.2). Let `H` be an
affine group over a field `k` with a cocharacter `χ` and a morphism to `SL₂` which takes `χ` to
`t ↦ diag(t, t⁻¹)`; on coordinate rings the morphism is `q`. Suppose that

* every simple representation of `H` has a weight `n ≥ 0`;
* two simple representations of `H` of highest weight `0` are isomorphic;
* if `2 = 0` in `k`, then in every even tensor power of the standard representation the dimension of
  the `H`-invariants is at most the dimension of the `SL₂`-invariants over a domain `F` of
  characteristic zero.

Then `H` maps onto `SL₂`, that is, `q` is injective. In characteristic two the first two conditions
hold for the normalizer of the diagonal torus, so the third cannot be dropped. -/
theorem injective_of_highestWeight (χ : B →ₐc[k] k[T;T⁻¹])
    (hχ : χ.comp q = simpleCorootCocharacter 1 k 0)
    (hpos : ∀ (L : FGComoduleCat.{u, v, u} k B) [IsSimpleOrder (Subcomodule k B L)],
      ∃ n : ℕ, χ.cocharacterWeightSpace L n ≠ ⊥)
    (hsep : ∀ (L L' : FGComoduleCat.{u, v, u} k B) [IsSimpleOrder (Subcomodule k B L)]
      [IsSimpleOrder (Subcomodule k B L')],
        IsGreatest {m : ℤ | χ.cocharacterWeightSpace L m ≠ ⊥} 0 →
        IsGreatest {m : ℤ | χ.cocharacterWeightSpace L' m ≠ ⊥} 0 →
          ∃ f : Comodule.Hom k B L L', Bijective f)
    (F : Type w) [CommRing F] [IsDomain F] [CharZero F]
    (hF : (2 : k) = 0 → ∀ n, Even n →
      Module.finrank k (Comodule.fixedSubcomodule k B
          ((FGComoduleCat.corestrict.{u, u, v, u} q.toCoalgHom).obj
            (standardTensorPow k 2 n))).toSubmodule ≤
        Module.finrank F (Comodule.fixedSubcomodule F (coordinateHopfAlgebra F 2)
          (standardTensorPow F 2 n)).toSubmodule) : Injective q := by
  refine injective_of_forall_finrank_fixedSubcomodule_le
    (χ.groupLike_eq_one_of_highestWeight hpos hsep)
    (fun y hy ↦ mem_diagonalTorusDefiningIdeal_one_iff.mpr ?_) F hF
  rw [← hχ, BialgHom.comp_apply, hy, map_zero]

end Morphism

/-- **Closed subgroups of `SL₂` without nontrivial characters.** Over a field in which `2 ≠ 0`, a
closed subgroup scheme of `SL₂` containing the diagonal torus is `SL₂` exactly when it has no
nontrivial characters. In characteristic two the normalizer of the torus has none either. -/
theorem eq_bot_iff_forall_groupLike_eq_one (h2 : (2 : k) ≠ 0)
    {I : HopfIdeal k (coordinateHopfAlgebra k 2)} (hI : I ≤ diagonalTorusDefiningIdeal 1 k) :
    I = ⊥ ↔ ∀ g : GroupLike k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) I), g = 1 := by
  constructor
  · rintro rfl g
    let e := CommHopfAlgCat.quotientBotIso (coordinateHopfAlgebra k 2)
    have hg : e.hom.hom (g : CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) ⊥) = 1 := by
      rw [← BialgHom.val_mapGroupLike, groupLike_eq_one k 2 (e.hom.hom.mapGroupLike g),
        GroupLike.val_one]
    refine GroupLike.ext ?_
    have h := Iso.hom_inv_id_apply e (g : CommHopfAlgCat.quotient (coordinateHopfAlgebra k 2) ⊥)
    exact h.symm.trans ((congrArg _ hg).trans (map_one e.inv.hom))
  · intro h
    have hinj := injective_of_forall_groupLike_eq_one h2 h
      (q := (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k 2) I).hom) fun y hy ↦
        hI ((CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mp hy)
    refine le_bot_iff.mp fun y hy ↦ HopfIdeal.mem_bot.mpr <| hinj ?_
    rw [map_zero, (CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr hy]

end TauCeti.SpecialLinear
