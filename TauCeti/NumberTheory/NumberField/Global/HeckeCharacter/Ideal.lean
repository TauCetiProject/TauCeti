/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.UnitCompatibility
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Away

import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PrincipalFinite

/-!
# The ideal character of a Hecke character

A Hecke character gives a canonical multiplicative character on the fractional ideals prime to
its finite conductor, that is, to its conductor modulus `HeckeCharacter.conductorModulus`, the
finite conductor with no real places. To evaluate it, represent an ideal by a finite idele and
replace the coordinates at the conductor primes by `1`. The remaining ambiguity consists of
integral local units away from the conductor, on which the character is trivial. Triviality is
proved for the whole finite idele, including infinitely many unit coordinates, using the exact
conductor filtration theorem.

On a principal ideal `(x)` prime to the finite conductor, the ideal character is the inverse of
the product of the components of the character at `x` at the infinite places and at the primes
dividing the finite conductor, because the character is trivial on the principal idele of `x`.
When `x` is congruent to `1` modulo the finite conductor the second product is `1`, so the ideal
character is the inverse of the product of the infinite components. For an algebraic
character and a generator positive at the real places where the sign parities differ (for
example, a totally positive generator) this is the inverse of the embedding monomial. The
inverse follows from the convention that a prime ideal is represented by a local uniformizer.
Finiteness of the narrow ray class group then shows that an algebraic Hecke character has
algebraic values on all fractional ideals prime to its conductor.

The representative may be taken to be a local unit on any finite set of primes containing the
ramified ones, correcting by the components of the character on that whole set. Choosing one set
for several characters shows that the ideal character is multiplicative in the Hecke character:
`(χψ)(a) = χ(a) ψ(a)` on the ideals prime to both conductors, and likewise for inverses and powers.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6.
* A. Weil, *Basic Number Theory*, Chapter VII, §3.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField nonZeroDivisors

namespace TauCeti.GlobalNumberFields
namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

private def idealCharacterLift (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) : 𝔸ᶠ[(𝓞 K), K]ˣ →* ℂˣ :=
  (χ.toMonoidHom.comp ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
    (IdeleGroup.ofFiniteIdele (𝓞 K) K))) *
    (∏ v ∈ S, (χ.finiteComponent v).toMonoidHom.comp
      ((v.ideleFiniteCoord).comp (IdeleGroup.ofFiniteIdele (𝓞 K) K)))⁻¹

private theorem idealCharacterLift_apply (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : 𝔸ᶠ[(𝓞 K), K]ˣ) :
    idealCharacterLift χ S a = χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K a)) *
      (∏ v ∈ S, χ.finiteComponent v
        (v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K a)))⁻¹ := by
  simp [idealCharacterLift]

private theorem idealCharacterLift_eq (χ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : 𝔸ᶠ[(𝓞 K), K]ˣ) :
    idealCharacterLift χ S a = χ (QuotientGroup.mk
      (IdeleGroup.ofFiniteIdele (𝓞 K) K a *
        (∏ v ∈ S, IdeleGroup.ofAdicCompletion (𝓞 K) K v
          (v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K a)))⁻¹)) := by
  rw [idealCharacterLift_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv,
    QuotientGroup.mk_prod, map_prod]
  simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]

private theorem ker_toIdealsAway_le_idealCharacterLift (χ : HeckeCharacter K) :
    (toIdealsAway K (Modulus.support ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩)).ker ≤
      ((idealCharacterLift χ
        (Modulus.support ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩)).comp
          (finiteIdelesAway K _).subtype).ker := by
  classical
  let 𝔣 : Modulus K := ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩
  intro a ha
  have hunit : (a : 𝔸ᶠ[(𝓞 K), K]ˣ) ∈ integralUnits (𝓞 K) K :=
    (toIdealsAway_eq_one_iff 𝔣.support a).mp (MonoidHom.mem_ker.mp ha)
  let x := IdeleGroup.ofFiniteIdele (𝓞 K) K (a : 𝔸ᶠ[(𝓞 K), K]ˣ)
  let z : IdeleGroup (𝓞 K) K :=
    ∏ v ∈ 𝔣.support, IdeleGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x)
  have hcoord (v : HeightOneSpectrum (𝓞 K)) :
      v.ideleFiniteCoord (x * z⁻¹) = if v ∈ 𝔣.support then 1 else v.ideleFiniteCoord x := by
    have hzcoord : v.ideleFiniteCoord z =
        if v ∈ 𝔣.support then v.ideleFiniteCoord x else 1 :=
      v.ideleFiniteCoord_prod_ofAdicCompletion 𝔣.support (fun w ↦ w.ideleFiniteCoord x)
    rw [map_mul, map_inv, hzcoord]
    split_ifs <;> simp
  have hχ := χ.finitePart_eq_one_of_forall_mem_unitFiltration (x * z⁻¹) (fun v ↦ by
    rw [hcoord]
    split_ifs with hv
    · exact (TauCeti.unitFiltration (v.adicCompletion K) _).one_mem
    · have he : χ.conductorExponent v = 0 := by
        have hn : ¬ v.asIdeal ∣ χ.finiteConductor := fun h ↦ hv ((𝔣.mem_support_iff v).mpr h)
        exact not_not.mp ((χ.dvd_finiteConductor_iff v).not.mp hn)
      rw [he, HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
      have hu : Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
        simpa only [x, HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele]
          using (mem_integralUnits_iff.mp hunit) v
      refine ⟨hu, ?_⟩
      simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hu.le (map_one _).le))
  have hfinite : IdeleGroup.ofFiniteIdele (𝓞 K) K
      (IdeleGroup.toFiniteIdele (𝓞 K) K (x * z⁻¹)) = x * z⁻¹ := by
    apply IdeleGroup.ext
    · intro w
      simp [x, z]
    · intro v
      apply Units.ext
      simp only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
        IdeleGroup.coe_toFiniteIdele]
  rw [hfinite] at hχ
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply,
    idealCharacterLift_eq]
  exact hχ

/-- The **conductor modulus** of a Hecke character `χ`: its finite conductor, with no real places.
The ideal character `HeckeCharacter.idealCharacter` is defined on the fractional ideals prime to
it, which are those prime to every prime at which `χ` is ramified
(`HeckeCharacter.mem_idealsPrimeTo_conductorModulus_iff`). -/
abbrev conductorModulus (χ : HeckeCharacter K) : Modulus K :=
  ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩

/-- The canonical character on fractional ideals prime to the finite conductor of `χ`.
Its value at a prime is the finite component evaluated on a uniformizer at that prime. -/
def idealCharacter (χ : HeckeCharacter K) : idealsPrimeTo χ.conductorModulus →* ℂˣ :=
  (toIdealsAway K _).liftOfSurjective (toIdealsAway_surjective _)
    ⟨(idealCharacterLift χ _).comp (finiteIdelesAway K _).subtype,
      ker_toIdealsAway_le_idealCharacterLift χ⟩

/-- Evaluate the ideal character on any finite-idele representative: remove the contributions
at the conductor primes. This also expresses independence of the representative. -/
@[simp]
theorem idealCharacter_apply_toIdealsAway (χ : HeckeCharacter K)
    (a : finiteIdelesAway K (Modulus.support ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩)) :
    χ.idealCharacter (toIdealsAway K _ a) =
      χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K (a : 𝔸ᶠ[(𝓞 K), K]ˣ))) *
        (∏ v ∈ (⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ : Modulus K).support,
          χ.finiteComponent v (v.ideleFiniteCoord
            (IdeleGroup.ofFiniteIdele (𝓞 K) K (a : 𝔸ᶠ[(𝓞 K), K]ˣ))))⁻¹ := by
  rw [idealCharacter, MonoidHom.liftOfRightInverse_comp_apply]
  exact idealCharacterLift_apply χ _ _

/-- A representative whose conductor coordinates are `1` needs no correction. -/
theorem idealCharacter_apply_toIdealsAway_of_eq_one (χ : HeckeCharacter K)
    (a : finiteIdelesAway K (Modulus.support ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩))
    (ha : ∀ v ∈ (⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ : Modulus K).support,
      v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K (a : 𝔸ᶠ[(𝓞 K), K]ˣ)) = 1) :
    χ.idealCharacter (toIdealsAway K _ a) =
      χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K (a : 𝔸ᶠ[(𝓞 K), K]ˣ))) := by
  rw [idealCharacter_apply_toIdealsAway]
  have hprod : (∏ v ∈ (⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ : Modulus K).support,
      χ.finiteComponent v (v.ideleFiniteCoord
        (IdeleGroup.ofFiniteIdele (𝓞 K) K (a : 𝔸ᶠ[(𝓞 K), K]ˣ)))) = 1 :=
    Finset.prod_eq_one fun v hv ↦ by rw [ha v hv, map_one]
  rw [hprod, inv_one, mul_one]

/-- At a prime away from the conductor, the ideal character evaluates the local component
on any uniformizer. In particular the value is independent of the choice of uniformizer. -/
theorem idealCharacter_apply_prime (χ : HeckeCharacter K)
    (I : idealsPrimeTo ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩)
    (v : HeightOneSpectrum (𝓞 K))
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = v.asIdeal)
    (u : (v.adicCompletion K)ˣ) (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    χ.idealCharacter I = χ.finiteComponent v u := by
  classical
  let 𝔣 : Modulus K := ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩
  let x := IdeleGroup.ofAdicCompletion (𝓞 K) K v u
  have hideal : toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K x) =
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
    rw [IdeleGroup.toFiniteIdele_ofAdicCompletion,
      toFractionalIdeal_unitsOfAdicCompletion_of_valued_eq_exp_neg_one v hu]
    exact Units.ext ((HeightOneSpectrum.coe_unitOfPrime v K).trans hI.symm)
  let a : finiteIdelesAway K 𝔣.support := ⟨IdeleGroup.toFiniteIdele (𝓞 K) K x, by
    rw [mem_finiteIdelesAway_iff]
    apply (toFractionalIdeal_mem_idealsAway_iff 𝔣.support _).mp
    rw [hideal]
    exact I.property⟩
  have hI' : toIdealsAway K 𝔣.support a = I := by
    apply Subtype.ext
    rw [coe_toIdealsAway]
    exact hideal
  have hxfin : IdeleGroup.ofFiniteIdele (𝓞 K) K
      (IdeleGroup.toFiniteIdele (𝓞 K) K x) = x := by
    apply IdeleGroup.ext
    · intro w
      simp [x]
    · intro v
      apply Units.ext
      simp only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
        IdeleGroup.coe_toFiniteIdele]
  have hv : v ∉ 𝔣.support := NumberFieldArithmetic.notMem_of_coe_eq_asIdeal I.property hI
  rw [← hI', idealCharacter_apply_toIdealsAway_of_eq_one χ a]
  · rw [hxfin]
    exact (χ.finiteComponent_apply v u).symm
  · intro w hw
    rw [hxfin]
    exact w.ideleFiniteCoord_ofAdicCompletion_of_ne (ne_of_mem_of_not_mem hw hv) u

/-- **The ideal character on a principal ideal prime to the finite conductor.** If `(x)` is prime
to the finite conductor of `χ`, the ideal character at `(x)` is the inverse of the product of the
infinite components of `χ` at `x`, times the inverse of the product of its components at `x` at
the primes dividing the finite conductor. This is the triviality of `χ` on the principal idele of
`x`. -/
theorem idealCharacter_apply_toPrincipalIdeal_eq_prod_inv_mul_prod_inv (χ : HeckeCharacter K)
    (x : Kˣ) (hx : toPrincipalIdeal (𝓞 K) K x ∈
      idealsPrimeTo ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩) :
    χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx⟩ =
      (∏ w : InfinitePlace K,
        χ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x))⁻¹ *
      (∏ v ∈ (⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ : Modulus K).support,
        χ.finiteComponent v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x))⁻¹ := by
  classical
  let 𝔣 : Modulus K := ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩
  -- Represent the principal ideal by its diagonal finite idele.
  let a : finiteIdelesAway K 𝔣.support := ⟨unitEmbedding (𝓞 K) K x, by
    rw [mem_finiteIdelesAway_iff]
    apply (toFractionalIdeal_mem_idealsAway_iff 𝔣.support _).mp
    rw [toFractionalIdeal_unitEmbedding]
    exact hx⟩
  have hideal : toIdealsAway K 𝔣.support a = ⟨toPrincipalIdeal (𝓞 K) K x, hx⟩ := by
    apply Subtype.ext
    rw [coe_toIdealsAway]
    exact toFractionalIdeal_unitEmbedding x
  rw [← hideal, idealCharacter_apply_toIdealsAway]
  simp only [a, ideleFiniteCoord_ofFiniteIdele_unitEmbedding]
  rw [χ.apply_ofFiniteIdele_unitEmbedding]

/-- Congruence to `1` modulo the finite conductor kills the correction factors at the
conductor primes: the local component of `χ` at such a prime is trivial at `x`. -/
private theorem finiteComponent_units_map_eq_one_of_isCongrOne
    (χ : HeckeCharacter K) (x : Kˣ)
    (hx : IsCongrOne ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ x)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∈ (⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ : Modulus K).support) :
    χ.finiteComponent v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x) = 1 := by
  let 𝔣 : Modulus K := ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩
  refine χ.finiteComponent_eq_one_of_mem_unitFiltration ?_
  rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
  have hdvd := (𝔣.mem_support_iff v).mp hv
  have he : 𝔣.exponent v = χ.conductorExponent v := by
    rw [Modulus.exponent_def]
    exact χ.count_finiteConductor v
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  constructor
  · simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation'] using
      hx.valuation_eq_one hdvd
  · rw [← map_one (algebraMap K (v.adicCompletion K)), ← map_sub,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation', ← he]
    exact hx.valuation_sub_one_le hdvd

/-- On a principal ideal generated by an element congruent to `1` modulo the finite conductor,
the ideal character is the inverse of the product of the infinite components. -/
theorem idealCharacter_apply_toPrincipalIdeal (χ : HeckeCharacter K) (x : Kˣ)
    (hx : IsCongrOne ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ x) :
    χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ =
      (∏ w : InfinitePlace K,
        χ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x))⁻¹ := by
  rw [idealCharacter_apply_toPrincipalIdeal_eq_prod_inv_mul_prod_inv,
    Finset.prod_eq_one (finiteComponent_units_map_eq_one_of_isCongrOne χ x hx), inv_one, mul_one]

/-- For a matching algebraic infinity type `n`, a generator congruent to `1` modulo the finite
conductor has ideal-character value the inverse embedding monomial, provided it is positive at
every real place where the sign parity of `χ` differs from the parity of `n` (in particular, if it
is totally positive). -/
theorem idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv (χ : HeckeCharacter K)
    (n : AlgebraicInfinityType K)
    (hn : χ.infinityType.AgreesOnIdentityComponent (AlgebraicInfinityType.toContinuous n))
    (x : Kˣ) (hx : IsCongrOne ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩ x)
    (hpos : ∀ w : {w : InfinitePlace K // w.IsReal},
      χ.infinityType.realParity w ≠ (AlgebraicInfinityType.toContinuous n).realParity w →
        0 < InfinitePlace.embedding_of_isReal w.property (x : K)) :
    χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ =
      (n.embeddingCharacter x)⁻¹ := by
  rw [idealCharacter_apply_toPrincipalIdeal χ x hx]
  congr 1
  apply Units.ext
  simpa only [Units.coe_prod] using
    χ.coe_prod_infiniteComponent_eq_embeddingCharacter_of_realParity n hn x hpos

/-- An algebraic Hecke character has algebraic values on every fractional ideal prime to its
finite conductor. Finiteness of the narrow ray class group supplies a positive power that is
principal with a totally positive generator congruent to `1`. -/
theorem IsAlgebraic.isAlgebraic_idealCharacter {χ : HeckeCharacter K} (hχ : χ.IsAlgebraic)
    (I : idealsPrimeTo ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩) :
    _root_.IsAlgebraic ℚ (χ.idealCharacter I : ℂ) := by
  classical
  obtain ⟨n, e, hn⟩ := isAlgebraic_iff.mp hχ
  have hn' : χ.infinityType.AgreesOnIdentityComponent (AlgebraicInfinityType.toContinuous n) :=
    (ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType
      χ.infinityType (AlgebraicInfinityType.toContinuous n)).mpr ⟨e, hn⟩
  let 𝔣 : Modulus K := ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩
  let 𝔪 : Modulus K :=
    ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, (narrowModulus K).infinitePart⟩
  let J : idealsPrimeTo 𝔪 := ⟨(I : (FractionalIdeal (𝓞 K)⁰ K)ˣ),
    NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦
      (NumberFieldArithmetic.mem_idealsAway_iff.mp I.property) v
        ((𝔣.mem_support_iff v).mpr ((𝔪.mem_support_iff v).mp hv))⟩
  let N := Nat.card (RayClassGroup 𝔪)
  have hN : 0 < N := Nat.card_pos
  have hJ : J ^ N ∈ ray 𝔪 := by
    rw [← rayClassMk_eq_one_iff, map_pow]
    exact pow_card_eq_one'
  obtain ⟨x, hx, hxJ⟩ := mem_ray_iff.mp hJ
  have hfm : 𝔣 ∣ 𝔪 := Modulus.dvd_iff.mpr ⟨dvd_refl _, Finset.empty_subset _⟩
  have hxf : IsCongrOne 𝔣 x := hx.mono hfm
  have hpos : IsTotallyPositive (x : K) := isTotallyPositive_iff.mpr fun w hw ↦
    hx.pos (mem_narrowModulus_infinitePart ⟨w, hw⟩)
  have hI : I ^ N = ⟨toPrincipalIdeal (𝓞 K) K x, hxf.toPrincipalIdeal_mem_idealsPrimeTo⟩ :=
    Subtype.ext hxJ.symm
  have hpower : (χ.idealCharacter I : ℂ) ^ N = (n.embeddingCharacter x : ℂ)⁻¹ := by
    have h := congrArg (fun u : ℂˣ ↦ (u : ℂ))
      (χ.idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv n hn' x hxf
        fun w _ ↦ isTotallyPositive_iff.mp hpos w.val w.property)
    rw [← hI, map_pow] at h
    simpa only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] using h
  have halg : _root_.IsAlgebraic ℚ ((n.embeddingCharacter x : ℂ)⁻¹) := by
    simpa only [map_inv, Units.val_inv_eq_inv_val] using
      n.isAlgebraic_embeddingCharacter_apply x⁻¹
  exact _root_.IsAlgebraic.of_pow hN (hpower.symm ▸ halg)

/-! ### The conductor modulus and products of characters -/

/-- The finite part of the conductor modulus is the finite conductor. -/
@[simp]
theorem conductorModulus_finitePart (χ : HeckeCharacter K) :
    χ.conductorModulus.finitePart = χ.finiteConductor :=
  (rfl)

/-- The conductor modulus has no real places. -/
@[simp]
theorem conductorModulus_infinitePart (χ : HeckeCharacter K) :
    χ.conductorModulus.infinitePart = ∅ :=
  (rfl)

/-- **The support of the conductor modulus is the set of ramified primes.** -/
theorem mem_support_conductorModulus_iff (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ χ.conductorModulus.support ↔ χ.conductorExponent v ≠ 0 := by
  rw [Modulus.mem_support_iff, conductorModulus_finitePart, dvd_finiteConductor_iff]

/-- **A fractional ideal is prime to the conductor modulus exactly when it is prime to every prime
at which the character is ramified.** -/
theorem mem_idealsPrimeTo_conductorModulus_iff {χ : HeckeCharacter K}
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    I ∈ idealsPrimeTo χ.conductorModulus ↔
      ∀ v : HeightOneSpectrum (𝓞 K), χ.conductorExponent v ≠ 0 →
        FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  simp only [NumberFieldArithmetic.mem_idealsAway_iff, mem_support_conductorModulus_iff]

/-- The trivial character has the trivial conductor modulus. -/
@[simp]
theorem conductorModulus_one : (1 : HeckeCharacter K).conductorModulus = Modulus.one K :=
  Modulus.ext (by rw [conductorModulus_finitePart, finiteConductor_one, Modulus.one_finitePart])
    (by rw [conductorModulus_infinitePart, Modulus.one_infinitePart])

/-- A character and its inverse have the same conductor modulus. -/
@[simp]
theorem conductorModulus_inv (χ : HeckeCharacter K) :
    χ⁻¹.conductorModulus = χ.conductorModulus :=
  Modulus.ext (finiteConductor_inv χ) (rfl)

/-- A fractional ideal prime to the conductors of `χ` and `ψ` is prime to the conductor of
`χ * ψ`. -/
theorem mem_idealsPrimeTo_conductorModulus_mul {χ ψ : HeckeCharacter K}
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hχ : I ∈ idealsPrimeTo χ.conductorModulus)
    (hψ : I ∈ idealsPrimeTo ψ.conductorModulus) :
    I ∈ idealsPrimeTo (χ * ψ).conductorModulus := by
  rw [mem_idealsPrimeTo_conductorModulus_iff] at hχ hψ ⊢
  intro v hv
  by_cases h : χ.conductorExponent v = 0
  · have he := conductorExponent_mul_of_conductorExponent_eq_zero ψ χ v h
    rw [mul_comm ψ χ] at he
    exact hψ v (he ▸ hv)
  · exact hχ v h

/-- A fractional ideal prime to the conductor of `χ` is prime to the conductor of every power of
`χ`. -/
theorem mem_idealsPrimeTo_conductorModulus_pow {χ : HeckeCharacter K}
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hχ : I ∈ idealsPrimeTo χ.conductorModulus) (n : ℕ) :
    I ∈ idealsPrimeTo (χ ^ n).conductorModulus := by
  rw [mem_idealsPrimeTo_conductorModulus_iff] at hχ ⊢
  intro v hv
  refine hχ v fun h ↦ hv ?_
  simpa only [zpow_natCast] using conductorExponent_zpow_eq_zero χ n v h

/-- **The ideal character on any representative that is a local unit on a set of primes containing
the ramified ones.** The correction runs over the whole set: at the unramified primes of the set,
the representative is a local unit, on which the component of `χ` is trivial. -/
theorem idealCharacter_apply_eq_of_support_subset (χ : HeckeCharacter K)
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hT : χ.conductorModulus.support ⊆ T)
    (a : finiteIdelesAway K T) (I : idealsPrimeTo χ.conductorModulus)
    (hI : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = toIdealsAway K T a) :
    χ.idealCharacter I =
      χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K (a : 𝔸ᶠ[(𝓞 K), K]ˣ))) *
        (∏ v ∈ T, χ.finiteComponent v
          (v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K (a : 𝔸ᶠ[(𝓞 K), K]ˣ))))⁻¹ := by
  have ha := (mem_finiteIdelesAway_iff T _).mp a.property
  let a' : finiteIdelesAway K χ.conductorModulus.support :=
    ⟨a, (mem_finiteIdelesAway_iff _ _).mpr fun v hv ↦ ha v (hT hv)⟩
  have hI' : toIdealsAway K _ a' = I := Subtype.ext (by rw [coe_toIdealsAway, hI, coe_toIdealsAway])
  rw [← hI', idealCharacter_apply_toIdealsAway]
  congr 2
  refine Finset.prod_subset hT fun v hvT hvS ↦ ?_
  have he : χ.conductorExponent v = 0 := by
    simpa only [mem_support_conductorModulus_iff, not_not] using hvS
  refine (conductorExponent_eq_zero_iff χ v).mp he _ ?_
  have hu : Valued.v (v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K
      (a : 𝔸ᶠ[(𝓞 K), K]ˣ)) : v.adicCompletion K) = 1 := by
    simpa only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele] using
      adicOrd_eq_zero_iff.mp (ha v hvT)
  rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
  refine ⟨hu, ?_⟩
  simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hu.le (map_one _).le)

/-- The trivial character has trivial ideal character. -/
@[simp]
theorem idealCharacter_one_apply (I : idealsPrimeTo (1 : HeckeCharacter K).conductorModulus) :
    (1 : HeckeCharacter K).idealCharacter I = 1 := by
  obtain ⟨a, ha⟩ := toIdealsAway_surjective (K := K) _ I
  rw [idealCharacter_apply_eq_of_support_subset 1 subset_rfl a I (by rw [ha])]
  simp

/-- **The ideal character is multiplicative in the Hecke character**, on the fractional ideals
prime to both conductors. -/
theorem idealCharacter_mul_apply (χ ψ : HeckeCharacter K) {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hχ : I ∈ idealsPrimeTo χ.conductorModulus) (hψ : I ∈ idealsPrimeTo ψ.conductorModulus) :
    (χ * ψ).idealCharacter ⟨I, mem_idealsPrimeTo_conductorModulus_mul hχ hψ⟩ =
      χ.idealCharacter ⟨I, hχ⟩ * ψ.idealCharacter ⟨I, hψ⟩ := by
  classical
  let T := χ.conductorModulus.support ∪ ψ.conductorModulus.support
  have hIT : I ∈ NumberFieldArithmetic.idealsAway K T := by
    rw [NumberFieldArithmetic.mem_idealsAway_iff] at hχ hψ ⊢
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hχ v hv
    · exact hψ v hv
  have hTmul : (χ * ψ).conductorModulus.support ⊆ T := fun v hv ↦ by
    rw [mem_support_conductorModulus_iff] at hv
    rw [Finset.mem_union, mem_support_conductorModulus_iff, mem_support_conductorModulus_iff]
    by_contra h
    simp only [not_or, not_not] at h
    exact hv (Nat.le_zero.mp ((conductorExponent_mul_le χ ψ v).trans (by simp [h.1, h.2])))
  obtain ⟨a, ha⟩ := toIdealsAway_surjective (K := K) T ⟨I, hIT⟩
  have hI : I = toIdealsAway K T a := by rw [ha]
  rw [idealCharacter_apply_eq_of_support_subset _ hTmul a _ hI,
    idealCharacter_apply_eq_of_support_subset χ Finset.subset_union_left a _ hI,
    idealCharacter_apply_eq_of_support_subset ψ Finset.subset_union_right a _ hI]
  simp only [_root_.mul_apply, finiteComponent_mul, Finset.prod_mul_distrib, mul_inv]
  exact mul_mul_mul_comm _ _ _ _

/-- **The ideal character of the inverse character is the inverse of the ideal character.** -/
theorem idealCharacter_inv_apply (χ : HeckeCharacter K)
    (I : idealsPrimeTo χ⁻¹.conductorModulus) :
    χ⁻¹.idealCharacter I = (χ.idealCharacter ⟨I, by simpa using I.property⟩)⁻¹ := by
  obtain ⟨a, ha⟩ := toIdealsAway_surjective (K := K) _ I
  have hI : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = toIdealsAway K _ a := by rw [ha]
  rw [idealCharacter_apply_eq_of_support_subset _ subset_rfl a _ hI,
    idealCharacter_apply_eq_of_support_subset χ (by simp) a _ hI]
  simp only [_root_.inv_apply, finiteComponent_inv, Finset.prod_inv_distrib, mul_inv]

/-- **The ideal character of a power of a character is the power of the ideal character.** -/
theorem idealCharacter_pow_apply (χ : HeckeCharacter K) (n : ℕ)
    (I : idealsPrimeTo χ.conductorModulus) :
    (χ ^ n).idealCharacter ⟨I, mem_idealsPrimeTo_conductorModulus_pow I.property n⟩ =
      χ.idealCharacter I ^ n := by
  obtain ⟨a, ha⟩ := toIdealsAway_surjective (K := K) _ I
  have hI : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = toIdealsAway K _ a := by rw [ha]
  have hT : (χ ^ n).conductorModulus.support ⊆ χ.conductorModulus.support := fun v hv ↦ by
    rw [mem_support_conductorModulus_iff] at hv ⊢
    exact fun h ↦ hv (by simpa only [zpow_natCast] using conductorExponent_zpow_eq_zero χ n v h)
  rw [idealCharacter_apply_eq_of_support_subset _ hT a _ hI,
    idealCharacter_apply_eq_of_support_subset χ subset_rfl a _ hI]
  simp only [_root_.pow_apply, finiteComponent_pow, Finset.prod_pow, mul_pow, inv_pow]

/-- If `χ ^ n = 1`, the values of the ideal character of `χ` are `n`-th roots of unity. -/
theorem idealCharacter_apply_pow_eq_one {χ : HeckeCharacter K} {n : ℕ} (hχ : χ ^ n = 1)
    (I : idealsPrimeTo χ.conductorModulus) : χ.idealCharacter I ^ n = 1 := by
  rw [← idealCharacter_pow_apply]
  generalize mem_idealsPrimeTo_conductorModulus_pow I.property n = h
  revert h
  rw [hχ]
  exact fun h ↦ idealCharacter_one_apply _

end HeckeCharacter
end TauCeti.GlobalNumberFields
