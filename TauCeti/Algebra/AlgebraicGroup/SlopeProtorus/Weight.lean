/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Bialgebra.Hom.CodRestrictOfInjective
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.RingTheory.Pure.Basic
import TauCeti.Data.Rat.ZMultiples

/-!
# Rational weights and their denominators

Let `D` be the slope protorus and `ν : H →ₐc[R] R[ℚ]` the coordinate map of a homomorphism
`D → G = Spec H`. The theory of `TauCeti.DiagonalizableGroup.weightSpace` decomposes every
representation `V` of `G` as the direct sum of its rational weight submodules
`weightSpace V ν (ofAdd q)`, only finitely many of which are nonzero when `V` is finitely
generated. This file clears the denominators of `ν`.

On a single finitely generated representation, there is a positive integer `n` such that `n q` is an
integer for every weight `q` that occurs. If `G` is of finite type, one integer `n` works for the
homomorphism itself: `n ν` factors through the character `D → 𝔾ₘ` of slope `1`, so it is a
cocharacter of `G` in the usual sense. The weight spaces of that cocharacter are those of `ν`,
with weights multiplied by `n`.

## Main results

* `TauCeti.SlopeProtorus.exists_pos_forall_intCast_eq_mul_of_weightSpace_ne_bot`: clearing the
  denominators of the weights of a finitely generated representation.
* `TauCeti.SlopeProtorus.weightSpace_le_weightSpace_toDiagonalizable_comp`: the weights of a
  composite `D → D(X) → G`.
* `TauCeti.SlopeProtorus.exists_pos_existsUnique_character_one_comp_eq`: **a positive multiple of a
  homomorphism from the slope protorus to an affine group of finite type is a cocharacter.**
* `TauCeti.SlopeProtorus.weightSpace_scale_comp` and
  `TauCeti.SlopeProtorus.weightSpace_character_comp`: the weights of `r ν`, and of a cocharacter
  regarded as a homomorphism from the slope protorus. For the base change of the latter, see
  `TauCeti.SlopeProtorus.weightSpace_monoidAlgebraBaseChange_character_comp`.
* `TauCeti.SlopeProtorus.cocharacterWeightSpace_eq_of_character_one_comp_eq`: the weight spaces of
  the cocharacter `r ν`, for `r ≠ 0`. For any `r`, see
  `TauCeti.SlopeProtorus.cocharacterWeightSpace_eq_iSup_weightSpace`.
* `TauCeti.SlopeProtorus.exists_intCast_eq_mul_of_weightSpace_ne_bot`: if `r ν` is a cocharacter,
  then `q r` is an integer for every weight `q` of `ν`.
* `TauCeti.SlopeProtorus.isCentralPoint_character_comp_iff`: a cocharacter is central exactly when
  it is central as a homomorphism from the slope protorus.
* `TauCeti.SlopeProtorus.isCentralPoint_scale_comp_iff`: `r ν` is central exactly when `ν` is, for
  `r ≠ 0`.
* `TauCeti.SlopeProtorus.isCentralPoint_of_character_one_comp_eq`: if `ν` is central and `r ν` is a
  cocharacter, then this cocharacter is central.
* `TauCeti.SlopeProtorus.eq_trivialCocharacter_iff_of_character_comp_eq`: if `r ν` is a cocharacter
  and `r ≠ 0`, then this cocharacter is trivial exactly when `ν` is.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, §1.1.1.
* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open Multiplicative WithConv

namespace TauCeti.SlopeProtorus

variable {R : Type*} [CommSemiring R]

/-! ### Clearing the denominators of the weights -/

section Coalgebra

variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- **The weights of a finitely generated representation have a common denominator**: there is a
positive integer `n` such that `n q` is an integer for every rational number `q` whose weight
submodule is nonzero. -/
theorem exists_pos_forall_intCast_eq_mul_of_weightSpace_ne_bot [Module.Finite R V]
    (π : C →ₗc[R] CoordinateRing R) :
    ∃ n : ℕ, 0 < n ∧ ∀ q : ℚ, DiagonalizableGroup.weightSpace V π (ofAdd q) ≠ ⊥ →
      ∃ m : ℤ, (m : ℚ) = n * q := by
  have := (DiagonalizableGroup.finite_setOf_weightSpace_ne_bot V π).to_subtype
  obtain ⟨n, hn, h⟩ := Rat.exists_forall_mem_zmultiples_inv_natCast
    fun x : {x | DiagonalizableGroup.weightSpace V π x ≠ ⊥} ↦ x.val.toAdd
  refine ⟨n, hn, fun q hq ↦ ?_⟩
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (h ⟨ofAdd q, hq⟩)
  exact ⟨m, by rw [← toAdd_ofAdd q, ← hm, zsmul_eq_mul]; field_simp⟩

end Coalgebra

/-! ### Weights of multiples and of cocharacters -/

section Bialgebra

variable {H : Type*} [Semiring H] [Bialgebra R H]
variable (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- For `r ≠ 0`, the vectors of weight `q r` for `r ν` are the vectors of weight `q` for `ν`. -/
theorem weightSpace_scale_comp (ν : H →ₐc[R] CoordinateRing R) {r : ℚ} (hr : r ≠ 0) (q : ℚ) :
    DiagonalizableGroup.weightSpace V ((scale R r).comp ν).toCoalgHom (ofAdd (q * r)) =
      DiagonalizableGroup.weightSpace V ν.toCoalgHom (ofAdd q) := by
  have hq : ofAdd (q * r) = AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight r) (ofAdd q) := by
    simp
  rw [scale_def, toDiagonalizable_def, BialgHom.comp_toCoalgHom, hq,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp_of_injective _ _
      ((AddMonoidHom.toMultiplicative_injective_iff _).mpr (mul_left_injective₀ hr))]

/-- A vector of weight `x` for `D(X) → G` has weight `ν x` for the composite `D → D(X) → G` with the
homomorphism attached to `ν : X → ℚ`. -/
theorem weightSpace_le_weightSpace_toDiagonalizable_comp {X : Type*} [AddCommMonoid X]
    (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X)) (ν : X →+ ℚ) (x : X) :
    DiagonalizableGroup.weightSpace V π.toCoalgHom (ofAdd x) ≤
      DiagonalizableGroup.weightSpace V ((toDiagonalizable R ν).comp π).toCoalgHom
        (ofAdd (ν x)) := by
  simpa only [toDiagonalizable_def, BialgHom.comp_toCoalgHom,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd] using
      DiagonalizableGroup.weightSpace_le_weightSpace_mapDomainBialgHom_comp V π.toCoalgHom
        (AddMonoidHom.toMultiplicative ν) (ofAdd x)

/-- For `q ≠ 0`, regard a cocharacter `l` as a homomorphism from the slope protorus through the
character of slope `q`. Its vectors of weight `m q` are the vectors of weight `m` for `l`. -/
theorem weightSpace_character_comp (l : H →ₐc[R] LaurentPolynomial R) {q : ℚ} (hq : q ≠ 0)
    (m : ℤ) :
    DiagonalizableGroup.weightSpace V ((character R q).comp l).toCoalgHom (ofAdd (m * q)) =
      l.cocharacterWeightSpace V m := by
  have hm : ofAdd (m * q) = AddMonoidHom.toMultiplicative (zmultiplesHom ℚ q) (ofAdd m) := by
    simp
  rw [character_def, toDiagonalizable_def, BialgHom.comp_assoc, BialgHom.comp_toCoalgHom, hm,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp_of_injective _ _
      ((AddMonoidHom.toMultiplicative_injective_iff _).mpr (smul_left_injective ℤ hq)),
    BialgHom.cocharacterWeightSpace_def]

/-- Regard a cocharacter `l` as a homomorphism from the slope protorus through the character of
slope `q`. This is compatible with extension of scalars. -/
theorem monoidAlgebraBaseChange_character_comp (S : Type*) [CommSemiring S] [Algebra R S]
    (l : H →ₐc[R] LaurentPolynomial R) (q : ℚ) :
    ((character R q).comp l).monoidAlgebraBaseChange S =
      (character S q).comp (l.baseChangeCocharacter S) := by
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s x ↦ ?_)
  simp only [BialgHom.coe_toAlgHom, BialgHom.monoidAlgebraBaseChange_tmul, BialgHom.comp_apply,
    BialgHom.baseChangeCocharacter_tmul, map_smul]
  congr 1
  induction l x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single n a =>
    simp only [character_single, MonoidAlgebra.mapAlgHom_single, AddMonoidAlgebra.mapAlgHom_single]

open scoped TensorProduct in
/-- For `q ≠ 0`, regard a cocharacter `l` of `G` as a homomorphism from the slope protorus through
the character of slope `q`. Over an extension `S` of the base, the vectors of weight `m q` for its
base change are the base change of the vectors of weight `m` for `l`. -/
theorem weightSpace_monoidAlgebraBaseChange_character_comp {S : Type*} [CommSemiring S]
    [Algebra R S] (l : H →ₐc[R] LaurentPolynomial R) {q : ℚ} (hq : q ≠ 0) (m : ℤ) :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) S
    DiagonalizableGroup.weightSpace (S ⊗[R] V)
      (((character R q).comp l).monoidAlgebraBaseChange S).toCoalgHom (ofAdd (m * q)) =
        (l.cocharacterWeightSpace V m).baseChange S := by
  rw [DiagonalizableGroup.weightSpace_monoidAlgebraBaseChange, weightSpace_character_comp V l hq]

/-- If the multiple `r ν` with `r ≠ 0` is the cocharacter `l`, then the vectors of weight `m` for
`l` are the vectors of weight `m / r` for `ν`. -/
theorem cocharacterWeightSpace_eq_of_character_one_comp_eq {ν : H →ₐc[R] CoordinateRing R}
    {l : H →ₐc[R] LaurentPolynomial R} {r : ℚ} (hr : r ≠ 0)
    (h : (character R 1).comp l = (scale R r).comp ν) (m : ℤ) :
    l.cocharacterWeightSpace V m =
      DiagonalizableGroup.weightSpace V ν.toCoalgHom (ofAdd (m / r)) := by
  rw [← weightSpace_character_comp V l one_ne_zero, h, ← weightSpace_scale_comp V ν hr,
    div_mul_cancel₀ _ hr, mul_one]

/-- If the multiple `r ν` is the cocharacter `l`, then the vectors of weight `m` for `l` are the
sums of vectors of weights `q` for `ν` with `q r = m`. -/
theorem cocharacterWeightSpace_eq_iSup_weightSpace {ν : H →ₐc[R] CoordinateRing R}
    {l : H →ₐc[R] LaurentPolynomial R} {r : ℚ}
    (h : (character R 1).comp l = (scale R r).comp ν) (m : ℤ) :
    l.cocharacterWeightSpace V m =
      ⨆ (q : ℚ) (_ : q * r = m), DiagonalizableGroup.weightSpace V ν.toCoalgHom (ofAdd q) := by
  rw [← weightSpace_character_comp V l one_ne_zero, h, scale_def, toDiagonalizable_def,
    BialgHom.comp_toCoalgHom, DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp,
    ← ofAdd.iSup_comp]
  simp

/-- If the multiple `r ν` is a cocharacter, then `q r` is an integer for every weight `q` of `ν`. -/
theorem exists_intCast_eq_mul_of_weightSpace_ne_bot {ν : H →ₐc[R] CoordinateRing R}
    {l : H →ₐc[R] LaurentPolynomial R} {r : ℚ}
    (h : (character R 1).comp l = (scale R r).comp ν) {q : ℚ}
    (hq : DiagonalizableGroup.weightSpace V ν.toCoalgHom (ofAdd q) ≠ ⊥) :
    ∃ m : ℤ, (m : ℚ) = q * r := by
  contrapose! hq
  -- The vectors of weight `q` for `ν` have weight `q r` for `r ν = l`, and the weights of `l` are
  -- integers.
  have hle : DiagonalizableGroup.weightSpace V ν.toCoalgHom (ofAdd q) ≤
      DiagonalizableGroup.weightSpace V ((scale R r).comp ν).toCoalgHom (ofAdd (q * r)) := by
    simpa only [scale_def, AddMonoidHom.mulRight_apply] using
      weightSpace_le_weightSpace_toDiagonalizable_comp V ν (AddMonoidHom.mulRight r) q
  rw [← h, character_def, toDiagonalizable_def, BialgHom.comp_assoc, BialgHom.comp_toCoalgHom,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp] at hle
  refine eq_bot_iff.2 (hle.trans (iSup₂_le fun m hm ↦ (hq m.toAdd ?_).elim))
  simpa using congrArg toAdd hm

/-! ### A multiple of a homomorphism from the slope protorus is a cocharacter -/

variable (R H) in
/-- The trivial cocharacter, regarded as a homomorphism from the slope protorus through the
character of slope `q`, is the trivial homomorphism. -/
@[simp]
theorem character_comp_trivialCocharacter (q : ℚ) :
    (character R q).comp (trivialCocharacter R H) =
      (Bialgebra.unitBialgHom R (CoordinateRing R)).comp (Bialgebra.counitBialgHom R H) := by
  rw [trivialCocharacter_def, BialgHom.comp_unitBialgHom_comp_counitBialgHom]

/-- If a nonzero multiple `r ν` is the cocharacter `l`, regarded as a homomorphism from the slope
protorus through the character of slope `q ≠ 0`, then `l` is trivial exactly when `ν` is. -/
theorem eq_trivialCocharacter_iff_of_character_comp_eq {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0)
    {l : H →ₐc[R] LaurentPolynomial R} {ν : H →ₐc[R] CoordinateRing R}
    (h : (character R q).comp l = (scale R r).comp ν) :
    l = trivialCocharacter R H ↔
      ν = (Bialgebra.unitBialgHom R (CoordinateRing R)).comp (Bialgebra.counitBialgHom R H) := by
  rw [← scale_comp_eq_unitBialgHom_comp_counitBialgHom_iff R hr, ← h,
    ← character_comp_trivialCocharacter R H q]
  exact (character_comp_injective R hq).eq_iff.symm

/-- The power `l ^ n` of a cocharacter, regarded as a homomorphism from the slope protorus through
the character of slope `q`, is `l` regarded as one through the character of slope `n q`. -/
@[simp]
theorem character_comp_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) (q : ℚ) (n : ℤ) :
    (character R q).comp (l.powCocharacter n) = (character R (n * q)).comp l := by
  refine BialgHom.ext fun x ↦ ?_
  rw [BialgHom.comp_apply, BialgHom.powCocharacter_apply, BialgHom.comp_apply]
  induction l x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [AddMonoidAlgebra.mapDomain_zero, map_zero]
  | add f g hf hg => simp only [AddMonoidAlgebra.mapDomain_add, map_add, hf, hg]
  | single m a =>
    rw [AddMonoidAlgebra.mapDomain_single, character_single, character_single, Int.cast_mul,
      mul_assoc]

/-- If `r ν` is the cocharacter `l`, then `(r n) ν` is the power `l ^ n`. Thus an integer clearing
the denominators of `ν` may be replaced by a multiple. -/
theorem character_one_comp_powCocharacter_eq {ν : H →ₐc[R] CoordinateRing R}
    {l : H →ₐc[R] LaurentPolynomial R} {r : ℚ}
    (h : (character R 1).comp l = (scale R r).comp ν) (n : ℤ) :
    (character R 1).comp (l.powCocharacter n) = (scale R (r * n)).comp ν := by
  rw [character_comp_powCocharacter, ← scale_comp_scale_comp, ← h, scale_comp_character_comp,
    one_mul, mul_one]

/-- **A positive multiple of a homomorphism from the slope protorus to an affine group of finite
type is a cocharacter.** For the coordinate map `ν : H →ₐc[R] R[ℚ]` of a homomorphism `D → G`, with
`H` of finite type over `R`, there are a positive integer `n` and a unique cocharacter `l` of `G`
such that `n ν` is the composite of the character `D → 𝔾ₘ` of slope `1` with `l`. -/
theorem exists_pos_existsUnique_character_one_comp_eq [Algebra.FiniteType R H]
    (ν : H →ₐc[R] CoordinateRing R) :
    ∃ n : ℕ, 0 < n ∧
      ∃! l : H →ₐc[R] LaurentPolynomial R, (character R 1).comp l = (scale R n).comp ν := by
  classical
  have hinj := character_apply_injective R one_ne_zero
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := R) (A := H)
  -- Clear the denominators of the finitely many exponents occurring in the values of `ν` at the
  -- algebra generators.
  let E : Finset (Multiplicative ℚ) := S.biUnion fun s ↦ (ν s).coeff.support
  obtain ⟨n, hn, hE⟩ := Rat.exists_forall_mem_zmultiples_inv_natCast fun x : E ↦ x.val.toAdd
  have hgen : (S : Set H) ⊆ (character R 1 : LaurentPolynomial R →ₐ[R] CoordinateRing R).range.comap
      ((scale R n).comp ν : H →ₐ[R] CoordinateRing R) := fun s hs ↦ by
    rw [SetLike.mem_coe, Subalgebra.mem_comap, BialgHom.coe_toAlgHom, BialgHom.comp_apply,
      ← MonoidAlgebra.sum_coeff_single (ν s), Finsupp.sum, map_sum]
    refine sum_mem fun q hq ↦ ?_
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (hE ⟨q, Finset.mem_biUnion.mpr ⟨s, hs, hq⟩⟩)
    refine ⟨AddMonoidAlgebra.single m ((ν s).coeff q), ?_⟩
    have hmq : (m : ℚ) * 1 = q.toAdd * n := by
      rw [← hm, zsmul_eq_mul]
      field_simp
    exact (character_single R 1 m _).trans (by rw [hmq, scale_single])
  have hrange (x : H) : (scale R n).comp ν x ∈
      (character R 1 : LaurentPolynomial R →ₐ[R] CoordinateRing R).range :=
    Algebra.adjoin_le hgen (by rw [hS]; trivial)
  refine ⟨n, hn, ((scale R n).comp ν).codRestrictOfInjective _ hinj hrange,
    BialgHom.codRestrictOfInjective_comp _ _ _ _, fun l hl ↦
      BialgHom.eq_codRestrictOfInjective hinj hrange hl⟩

end Bialgebra

/-- Let `q ≠ 0`. A cocharacter `l` of `G` is central if and only if it is central when regarded as a
homomorphism from the slope protorus through the character of slope `q`. -/
theorem isCentralPoint_character_comp_iff {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) {q : ℚ} (hq : q ≠ 0) :
    HopfAlgebra.IsCentralPoint (toConv ((character R q).comp l).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) := by
  obtain ⟨ρ, hρ⟩ := exists_comp_character_eq_id R hq
  rw [← HopfAlgebra.isCentralPoint_mapValue_iff_of_rTensor_injective
    ((LinearMap.isPure_of_comp_eq_id hρ).rTensor_injective H) (g := toConv l.toAlgHom),
    AlgHom.mapValue_apply, ofConv_toConv, BialgHom.comp_toAlgHom]

/-- A nonzero rational multiple `r ν` of a homomorphism `ν` from the slope protorus is central if
and only if `ν` is central. -/
theorem isCentralPoint_scale_comp_iff {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
    (ν : H →ₐc[R] CoordinateRing R) {r : ℚ} (hr : r ≠ 0) :
    HopfAlgebra.IsCentralPoint (toConv ((scale R r).comp ν).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) := by
  have hinv : (scale R r⁻¹ : CoordinateRing R →ₐ[R] CoordinateRing R).toLinearMap ∘ₗ
      (scale R r : CoordinateRing R →ₐ[R] CoordinateRing R).toLinearMap = .id := by
    rw [← AlgHom.comp_toLinearMap, ← BialgHom.comp_toAlgHom, scale_comp_scale, mul_inv_cancel₀ hr,
      scale_one, BialgHom.id_toAlgHom, AlgHom.toLinearMap_id]
  rw [← HopfAlgebra.isCentralPoint_mapValue_iff_of_rTensor_injective
    ((LinearMap.isPure_of_comp_eq_id hinv).rTensor_injective H) (g := toConv ν.toAlgHom),
    AlgHom.mapValue_apply, ofConv_toConv, BialgHom.comp_toAlgHom]

/-- If a multiple `r ν` of a central homomorphism `ν : D → G` is a cocharacter `l`, then `l` is
central. -/
theorem isCentralPoint_of_character_one_comp_eq {R H : Type*} [CommRing R] [CommRing H]
    [Bialgebra R H] {ν : H →ₐc[R] CoordinateRing R}
    {l : H →ₐc[R] LaurentPolynomial R} {r : ℚ}
    (h : (character R 1).comp l = (scale R r).comp ν)
    (hν : HopfAlgebra.IsCentralPoint (toConv (ν : H →ₐ[R] CoordinateRing R))) :
    HopfAlgebra.IsCentralPoint (toConv (l : H →ₐ[R] LaurentPolynomial R)) := by
  rw [← isCentralPoint_character_comp_iff l one_ne_zero, h]
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, BialgHom.comp_toAlgHom] using
    hν.mapValue (scale R r : CoordinateRing R →ₐ[R] CoordinateRing R)

end TauCeti.SlopeProtorus
