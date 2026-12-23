/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
import TauCeti.Algebra.Bialgebra.Hom.CodRestrictOfInjective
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

* `TauCeti.SlopeProtorus.exists_pos_forall_weightSpace_ne_bot`: clearing the denominators of the
  weights of a finitely generated representation.
* `TauCeti.SlopeProtorus.exists_pos_existsUnique_character_one_comp_eq`: **a positive multiple of a
  homomorphism from the slope protorus to an affine group of finite type is a cocharacter.**
* `TauCeti.SlopeProtorus.weightSpace_scale_comp` and
  `TauCeti.SlopeProtorus.weightSpace_character_comp`: the weights of `r ν`, and of a cocharacter
  regarded as a homomorphism from the slope protorus.
* `TauCeti.SlopeProtorus.cocharacterWeightSpace_eq_of_character_one_comp_eq`: the weight spaces of
  the cocharacter `n ν`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, §1.1.1.
* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open Multiplicative

namespace TauCeti.SlopeProtorus

variable {R : Type*} [CommSemiring R]

/-! ### Clearing the denominators of the weights -/

section Coalgebra

variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- **The weights of a finitely generated representation have a common denominator**: there is a
positive integer `n` such that `n q` is an integer for every rational number `q` whose weight
submodule is nonzero. -/
theorem exists_pos_forall_weightSpace_ne_bot [Module.Finite R V]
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
  have hq : AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight r) ⁻¹' {ofAdd (q * r)} =
      {ofAdd q} := Set.ext fun x ↦ by simp [hr, ← toAdd.injective.eq_iff]
  rw [scale_def, BialgHom.comp_toCoalgHom, DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp,
    hq, iSup_singleton]

/-- For `q ≠ 0`, regard a cocharacter `l` as a homomorphism from the slope protorus through the
character of slope `q`. Its vectors of weight `m q` are the vectors of weight `m` for `l`. -/
theorem weightSpace_character_comp (l : H →ₐc[R] LaurentPolynomial R) {q : ℚ} (hq : q ≠ 0)
    (m : ℤ) :
    DiagonalizableGroup.weightSpace V ((character R q).comp l).toCoalgHom (ofAdd (m * q)) =
      l.cocharacterWeightSpace V m := by
  have hm : AddMonoidHom.toMultiplicative (zmultiplesHom ℚ q) ⁻¹' {ofAdd (m * q)} =
      {ofAdd m} := Set.ext fun x ↦ by simp [hq, ← toAdd.injective.eq_iff]
  rw [character_def, BialgHom.comp_assoc, BialgHom.comp_toCoalgHom,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp, hm, iSup_singleton,
    BialgHom.cocharacterWeightSpace_def]

/-- If the multiple `n ν` with `n ≠ 0` is the cocharacter `l`, then the vectors of weight `m` for
`l` are the vectors of weight `m / n` for `ν`. -/
theorem cocharacterWeightSpace_eq_of_character_one_comp_eq {ν : H →ₐc[R] CoordinateRing R}
    {l : H →ₐc[R] LaurentPolynomial R} {n : ℕ} (hn : n ≠ 0)
    (h : (character R 1).comp l = (scale R n).comp ν) (m : ℤ) :
    l.cocharacterWeightSpace V m =
      DiagonalizableGroup.weightSpace V ν.toCoalgHom (ofAdd ((m : ℚ) / n)) := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← weightSpace_character_comp V l one_ne_zero, h, ← weightSpace_scale_comp V ν hn',
    div_mul_cancel₀ _ hn', mul_one]

/-! ### A multiple of a homomorphism from the slope protorus is a cocharacter -/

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
  rw [character_comp_powCocharacter, ← scale_comp_scale, BialgHom.comp_assoc, ← h,
    ← BialgHom.comp_assoc, scale_comp_character, one_mul, mul_one]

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
  have hrange (x : H) : (scale R n).comp ν x ∈
      (character R 1 : LaurentPolynomial R →ₐ[R] CoordinateRing R).range := by
    have hx : x ∈ Algebra.adjoin R (S : Set H) := hS ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | algebraMap r =>
      exact (AlgHomClass.commutes ((scale R n).comp ν) r).symm ▸ algebraMap_mem _ r
    | add x y _ _ hx hy => exact map_add ((scale R n).comp ν) x y ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul ((scale R n).comp ν) x y ▸ mul_mem hx hy
    | mem s hs =>
      rw [BialgHom.comp_apply, ← MonoidAlgebra.sum_coeff_single (ν s), Finsupp.sum, map_sum]
      refine sum_mem fun q hq ↦ ?_
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (hE ⟨q, Finset.mem_biUnion.mpr ⟨s, hs, hq⟩⟩)
      refine ⟨AddMonoidAlgebra.single m ((ν s).coeff q), ?_⟩
      have hmq : (m : ℚ) * 1 = q.toAdd * n := by
        rw [← hm, zsmul_eq_mul]
        field_simp
      exact (character_single R 1 m _).trans (by rw [hmq, scale_single])
  refine ⟨n, hn, ((scale R n).comp ν).codRestrictOfInjective _ hinj hrange,
    BialgHom.codRestrictOfInjective_comp _ _ _ _, fun l hl ↦
      BialgHom.eq_codRestrictOfInjective hinj hrange hl⟩

end Bialgebra

end TauCeti.SlopeProtorus
