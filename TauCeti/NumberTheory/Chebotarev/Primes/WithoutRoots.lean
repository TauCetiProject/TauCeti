/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.NumberTheory.PrimeFactors.PolynomialValues
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.GroupTheory.FrobeniusKernel
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Irreducible polynomials without roots modulo infinitely many primes

Let `K` be a number field and let `f ∈ 𝓞_K[x]`, of degree at least two, be irreducible over `K`.
Then `f` has no root modulo infinitely many primes `𝔭` of `𝓞_K`: no `w ∈ 𝓞_K` has `f(w) ∈ 𝔭`
(`TauCeti.infinite_setOf_forall_eval_notMem`). For `K = ℚ`, infinitely many rational primes are
not prime divisors of the polynomial (`Polynomial.infinite_setOf_notMem_primeDivisors`).

For monic `f`, let `L` be the splitting field of `f` over `K`. By Jordan's lemma
(`TauCeti.exists_forall_smul_ne`) the Galois group of `L / K`, acting transitively on the roots,
contains an element `σ` fixing no root. By the Chebotarev density theorem
(`NumberField.Chebotarev.infinite_frobeniusPrimeSet`), for infinitely many primes `𝔭` of `𝓞_K`
there is a prime `𝔔` of `𝓞_L` above `𝔭` at which `σ` is a Frobenius element.
If `f(w) ∈ 𝔭`, then `w ≡ α (mod 𝔔)` for a root `α`,
hence `w ≡ σ α (mod 𝔔)`, and `α − σ α ∈ 𝔔`; this happens only for the finitely many `𝔭`
containing the discriminant of `f`. A polynomial `f` with
leading coefficient `a` is reduced to the monic case through its integral normalization `g`, for
which `g(a w) = a^{deg f − 1} f(w)`.

The argument is adapted from `POLY/Irreducibility/HilbertFrobenius.lean` of B. Braams,
`lean-POLY` (<https://github.com/bjbraams/lean-POLY>).

## References

* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Springer, 1976, Part VIII,
  Problem 100, p. 131, and its solution, p. 323.
* J.-P. Serre, *On a theorem of Jordan*, Bull. Amer. Math. Soc. 40 (2003), 429–440.
-/

public section

open Polynomial IsDedekindDomain
open scoped NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- An algebraic integer congruent to a base integer is congruent to its Frobenius image. -/
private theorem sub_smul_mem_of_isArithFrobAt {L : Type*} [Field L]
    [Algebra K L] {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} (hFrob : IsArithFrobAt (𝓞 K) σ Q)
    {w : 𝓞 K} {b : 𝓞 L} (hw : algebraMap (𝓞 K) (𝓞 L) w - b ∈ Q) :
    b - σ • b ∈ Q := by
  have hσ : algebraMap (𝓞 K) (𝓞 L) w - σ • b ∈ Q := by
    have h : MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ
        (algebraMap (𝓞 K) (𝓞 L) w - b) ∈ Q := hFrob.le_comap hw
    rwa [map_sub, AlgHom.commutes, MulSemiringAction.toAlgHom_apply] at h
  simpa only [sub_sub_sub_cancel_left] using Q.sub_mem hσ hw

/-- The monic case of `TauCeti.infinite_setOf_forall_eval_notMem`. -/
private theorem infinite_setOf_forall_eval_notMem_of_monic {f : (𝓞 K)[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap (𝓞 K) K))) (hdeg : 1 < f.natDegree) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | ∀ w, f.eval w ∉ 𝔭.asIdeal}.Infinite := by
  classical
  set g := f.map (algebraMap (𝓞 K) K) with hg
  set L := g.SplittingField
  have : NumberField L := NumberField.of_module_finite K L
  have hsep : g.Separable := hirr.separable
  have : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  have := Gal.galActionAux_isPretransitive hirr
  have hcard : Fintype.card (g.rootSet L) = f.natDegree := by
    rw [card_rootSet_eq_natDegree hsep (SplittingField.splits g), hg, hf.natDegree_map]
  obtain ⟨σ, hσ⟩ := exists_forall_smul_ne (G := g.Gal) (α := g.rootSet L) (by
    rwa [Nat.card_eq_fintype_card, hcard])
  -- The roots `ι x` of `f` in `𝓞 L` enumerate its roots, so `f = ∏ (X - ι x)` over `𝓞 L`.
  have hint (x : g.rootSet L) : IsIntegral ℤ (x : L) :=
    isIntegral_trans (R := ℤ) (A := 𝓞 K) _ ⟨f, hf, by
      rw [← aeval_def, ← aeval_map_algebraMap K, ← hg]
      exact (mem_rootSet.mp x.property).2⟩
  let ι : g.rootSet L → 𝓞 L := fun x ↦ ⟨x, hint x⟩
  have hprod : f.map (algebraMap (𝓞 K) (𝓞 L)) = ∏ x, (X - C (ι x)) :=
    ((hf.map _).isRootEnumeration_algebraMap_comp_iff (by rw [hf.natDegree_map, hcard])
      NumberField.RingOfIntegers.coe_injective).1 <| (isRootEnumeration_map _ _).2 <|
        (isRootEnumeration_map (S := K) f _).1 <| isRootEnumeration_of_injective
          Subtype.val_injective (fun x ↦ mem_aroots'.2 (mem_rootSet'.1 x.property))
          (by rw [natDegree_map, card_rootSet_eq_natDegree hsep (SplittingField.splits g)])
  have he : f.discr ≠ 0 := (hf.discr_ne_zero_iff_separable_map K).2 hsep
  refine Set.Infinite.mono ?_ ((NumberField.Chebotarev.infinite_frobeniusPrimeSet K L
    (ConjClasses.mk σ)).sdiff (finite_setOf_mem_asIdeal he))
  rintro 𝔭 ⟨h𝔭S, h𝔭E⟩ w hw
  refine h𝔭E ?_
  obtain ⟨⟨Q, hQ, hQ𝔭⟩, hFrob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭S
  have hwQ := (Ideal.mem_of_liesOver Q 𝔭.asIdeal _).mp hw
  rw [← eval₂_at_apply, ← eval_map, hprod, eval_prod] at hwQ
  obtain ⟨x, -, hx⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQ)).1 hwQ
  have hwx : algebraMap (𝓞 K) (𝓞 L) w - ι x ∈ Q := by simpa using hx
  have hι : (σ : Gal(L/K)) • ι x = ι (σ • x) := NumberField.RingOfIntegers.coe_injective <|
    (NumberField.RingOfIntegers.coe_smul' (σ : Gal(L/K)) (ι x)).trans <|
      (Gal.smul_eq_apply σ x).trans (Gal.coe_smul σ x).symm
  have hdiff : ι x - ι (σ • x) ∈ Q := by
    rw [← hι]
    exact sub_smul_mem_of_isArithFrobAt hFrob hwx
  have hprodQ : (∏ y, ∏ z ∈ Finset.univ.erase y, (ι y - ι z)) ∈ Q := by
    refine (Ideal.IsPrime.prod_mem_iff (hp := hQ)).2 ⟨x, Finset.mem_univ _, ?_⟩
    exact (Ideal.IsPrime.prod_mem_iff (hp := hQ)).2
      ⟨σ • x, Finset.mem_erase.2 ⟨hσ x, Finset.mem_univ _⟩, hdiff⟩
  rw [Finset.prod_prod_erase_sub_eq_neg_one_pow_mul_discr, ← hprod, hf.discr_map,
    Ideal.unit_mul_mem_iff_mem Q (isUnit_neg_one.pow _)] at hprodQ
  exact (Ideal.mem_of_liesOver Q 𝔭.asIdeal _).mpr hprodQ

/-- **Primes without a root** (Pólya–Szegő, Part VIII, Problem 100, for degree two over `ℚ`): a
polynomial `f ∈ 𝓞_K[x]` of degree at least two that is irreducible over the number field `K` has
no root modulo infinitely many primes `𝔭` of `𝓞_K`, that is, `f(w) ∉ 𝔭` for every `w ∈ 𝓞_K`. -/
theorem infinite_setOf_forall_eval_notMem {f : (𝓞 K)[X]}
    (hirr : Irreducible (f.map (algebraMap (𝓞 K) K))) (hdeg : 1 < f.natDegree) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | ∀ w, f.eval w ∉ 𝔭.asIdeal}.Infinite := by
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  have hf0 : f ≠ 0 := fun h ↦ hirr.ne_zero (by rw [h, Polynomial.map_zero])
  have hlc : algebraMap (𝓞 K) K f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (leadingCoeff_ne_zero.2 hf0)
  set g := f.integralNormalization
  have hgirr : Irreducible (g.map (algebraMap (𝓞 K) K)) := by
    rw [← integralNormalization_map _ _ hlc, ← irreducible_mul_isUnit (isUnit_C.2
      (leadingCoeff_ne_zero.2 (hirr.ne_zero)).isUnit), integralNormalization_mul_C_leadingCoeff]
    exact hirr.scaleRoots (leadingCoeff_ne_zero.2 hirr.ne_zero).isUnit
  refine Set.Infinite.mono ?_ (infinite_setOf_forall_eval_notMem_of_monic
    (monic_integralNormalization hf0) hgirr (by rwa [natDegree_integralNormalization]))
  intro 𝔭 h𝔭 w hw
  refine h𝔭 (f.leadingCoeff * w) ?_
  have := integralNormalization_eval₂_leadingCoeff_mul hdeg.le (RingHom.id _) w
  rw [eval₂_id, eval₂_id, RingHom.id_apply] at this
  rw [this]
  exact Ideal.mul_mem_left _ _ hw

end TauCeti

namespace Polynomial

/-- **Primes that are not prime divisors** (Pólya–Szegő, Part VIII, Problem 100, for degree two,
and the remark in its solution for every degree): an integer polynomial of degree at least two
that is irreducible over `ℚ` has infinitely many primes that are not prime divisors. -/
theorem infinite_setOf_notMem_primeDivisors {f : ℤ[X]}
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (hdeg : 2 ≤ f.natDegree) :
    {p : ℕ | p.Prime ∧ p ∉ primeDivisors (f.map (Int.castRingHom ℚ))}.Infinite := by
  set g := f.map (Int.castRingHom (𝓞 ℚ))
  have hg : g.map (algebraMap (𝓞 ℚ) ℚ) = f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_map]
    exact congrArg f.map (RingHom.ext_int _ _)
  have hS := TauCeti.infinite_setOf_forall_eval_notMem (f := g) (hg ▸ hirr) (by
    rw [natDegree_map_eq_of_injective Int.cast_injective]
    omega)
  -- A height-one prime `𝔭` of `𝓞 ℚ` is generated by its rational prime, which is injective in `𝔭`.
  refine Set.infinite_of_injOn_mapsTo (Rat.HeightOneSpectrum.natGenerator_injective
    (R := 𝓞 ℚ)).injOn (fun 𝔭 h𝔭 ↦ ⟨Rat.HeightOneSpectrum.prime_natGenerator 𝔭, fun hdiv ↦ ?_⟩) hS
  obtain ⟨n, -, k, hk⟩ := (mem_primeDivisors_map_iff_exists_eval.1 hdiv).2
  refine h𝔭 n ?_
  rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, Ideal.mem_span_singleton,
    eval_intCast_map]
  simp [hk]

end Polynomial
