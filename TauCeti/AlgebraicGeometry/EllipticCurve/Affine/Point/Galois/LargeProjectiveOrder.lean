/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.LinearAlgebra.GeneralLinearGroup.CartanOrExceptional
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Frobenius
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FiniteCyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.OrdinaryPrimes
import TauCeti.NumberTheory.LucasSequence.Divisibility
import TauCeti.NumberTheory.LucasSequence.MatrixPower
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The mod `p` image of an elliptic curve is not exceptional for large `p`

Let `E` be an elliptic curve over a number field `K`, and for a prime `p` let
`ρ_p : Gal(K^alg/K) → GL(E[p])` be its mod `p` representation. Serre's theorem says that if `E` has
no complex multiplication over `K^alg`, then for `p` large the image of `ρ_p` contains every
automorphism of determinant one. Its proof goes through the subgroups of `GL₂(𝔽_p)`: the image
contains `SL₂(𝔽_p)`, or preserves a line, or lies in the normalizer of a Cartan subgroup, or is
*exceptional*, with image `A₄`, `S₄` or `A₅` in `PGL₂(𝔽_p)`. The elements of an exceptional
projective image have order at most `5`.

This file excludes the exceptional case, for every `E`: the image of `ρ_p` in `PGL(E[p])` has
elements of order greater than any given bound once `p` is large. For `E` without complex
multiplication, `E[p]` has a stable line for only finitely many `p`
(`WeierstrassCurve.finite_setOf_prime_exists_addSubgroup`). So for `p` large the image contains
`SL₂(𝔽_p)` or lies in the normalizer of a Cartan subgroup.

## The proof

Serre reads off elements of large projective order from the action of inertia above `p`. Here a
single Frobenius element is used instead. Let `v` be a place of `K` of prime norm `q` at which `E`
has good ordinary reduction, let `a` be the trace of Frobenius at `v`, and let `σ` be a Frobenius
element above `v`. For every `p ≠ q` the automorphism `ρ_p(σ)` has trace `a` and determinant `q`
modulo `p`. Its `n`-th power is scalar only if `p` divides the discriminant `a² - 4q` or the term
`Uₙ` of the Lucas sequence with parameters `(a, q)`. As `q` is prime to `a`, all these integers are
nonzero for `n ≥ 1`. So for `p` large the order of `ρ_p(σ)` in `PGL(E[p])` exceeds any given `N`.

## Main results

* `WeierstrassCurve.exists_isCoprime_forall_trace_det_torsionGaloisRepresentation_eq`: some
  `σ ∈ Gal(K^alg/K)` acts on `E[n]` with trace `a` and determinant `q` for all `n` prime to `q`,
  with `q` prime and `a` an integer prime to `q`.
* `WeierstrassCurve.exists_forall_lt_exists_lt_orderOf_mk_torsionGaloisRepresentation`: for every
  `N`, the mod `p` image has an element of projective order greater than `N` for `p` large.
* `WeierstrassCurve.exists_forall_lt_range_toGeneralLinearGroup_le_or_exists_pair_or_le_normalizer`:
  for `E` without complex multiplication over `K^alg` and `p` large, the mod `p` image contains
  `SL(E[p])` or lies in the normalizer of a split or a nonsplit Cartan subgroup.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. 15 (1972), 259–331, §2.6 and §4.2, Théorème 2. The argument given here for the exceptional
  case is not Serre's.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.2 and VII.3.
-/

public section

open IsDedekindDomain LinearMap Module NumberField TauCeti TauCeti.GaloisRep
open scoped LinearAlgebra.Projectivization Pointwise

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
  (E : WeierstrassCurve K) [E.IsElliptic]

/-- **A Galois element with the same trace and determinant on all `E[n]`.** For an elliptic curve
`E` over a number field `K` there are a prime `q`, an integer `a` prime to `q` and an automorphism
`σ` of `K^alg` over `K` that acts on `E[n]` with trace `a` and determinant `q`, modulo `n`, for
every `n` prime to `q`. The proof takes for `σ` a Frobenius element above a place of norm `q` at
which `E` has good ordinary reduction. -/
theorem exists_isCoprime_forall_trace_det_torsionGaloisRepresentation_eq :
    ∃ (a : ℤ) (q : ℕ) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), q.Prime ∧
      IsCoprime a q ∧ ∀ n : ℕ, n.Coprime q →
        LinearMap.trace (ZMod n) _ (E.torsionGaloisRepresentation (AlgebraicClosure K) n σ) = a ∧
        LinearMap.det (E.torsionGaloisRepresentation (AlgebraicClosure K) n σ) = q := by
  obtain ⟨v, hq, hv⟩ := E.infinite_setOf_prime_absNorm_hasGoodOrdinaryReduction.nonempty
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨σ, hσ⟩ := exists_mem_frobeniusSet_singleton v
  refine ⟨(E.reduction (Localization.AtPrime v.asIdeal)).frobeniusTrace, Ideal.absNorm v.asIdeal, σ,
    hq, ?_, fun n hn ↦ ?_⟩
  · exact ((Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr
      ((hasGoodOrdinaryReduction_absNorm_iff_not_dvd_frobeniusTrace hq).mp hv)).symm
  · have hnv : (n : 𝓞 K) ∉ v.asIdeal := fun h ↦ by
      obtain ⟨x, y, hxy⟩ := hn.cast (R := 𝓞 K)
      exact v.isPrime.one_notMem <| hxy ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left x h)
        (v.asIdeal.mul_mem_left y (Ideal.absNorm_mem v.asIdeal))
    exact ⟨trace_torsionGaloisRepresentation_of_mem_frobeniusSet hσ hnv,
      det_torsionGaloisRepresentation_of_mem_frobeniusSet hσ hnv⟩

/-- **The mod `p` image has elements of large projective order.** For an elliptic curve `E` over a
number field `K` and every `N`, if `p` is a large enough prime, then some `σ ∈ Gal(K^alg/K)` acts on
`E[p]` by an automorphism whose image in `PGL(E[p])` has order greater than `N`. For `N = 5` this
excludes the exceptional projective images `A₄`, `S₄` and `A₅`. -/
theorem exists_forall_lt_exists_lt_orderOf_mk_torsionGaloisRepresentation (N : ℕ) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      N < orderOf (QuotientGroup.mk' (Subgroup.center (GeneralLinearGroup (ZMod p)
        (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (p : ℤ))))
          ((E.torsionGaloisRepresentation (AlgebraicClosure K) p).asGroupHom σ)) := by
  obtain ⟨a, q, σ, hq, haq, hσ⟩ :=
    E.exists_isCoprime_forall_trace_det_torsionGaloisRepresentation_eq
  have hqu : ¬IsUnit (q : ℤ) := (Nat.prime_iff_prime_int.mp hq).not_isUnit
  have hdisc : a ^ 2 - 4 * q ≠ 0 := fun h ↦ hqu <|
    (haq.pow_left (m := 2)).isUnit_of_dvd' ⟨4, by linear_combination h⟩ dvd_rfl
  -- a nonzero integer divisible by `q`, by the discriminant and by `U₁, …, U_N`
  set M : ℤ := q * (a ^ 2 - 4 * q) * ∏ n ∈ Finset.Icc 1 N, lucasU a (q : ℤ) n
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (mod_cast hq.ne_zero) hdisc) <|
    Finset.prod_ne_zero_iff.mpr fun n hn ↦
      lucasU_ne_zero_of_isCoprime haq hqu (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)
  refine ⟨M.natAbs, fun p hp hpM ↦ ⟨σ, ?_⟩⟩
  have hdvd {m : ℤ} (hm : m ∣ M) : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h ↦ hM (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h.trans hm) (by simpa using hpM))
  have : Fact p.Prime := ⟨hp⟩
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr fun h ↦
    hdvd (m := q) ((dvd_mul_right _ _).mul_right _) (by simp [← h])
  obtain ⟨ht, hd⟩ := hσ p hpq
  have hp0 : (p : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have : Finite (End (ZMod p)
      (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (p : ℤ))) :=
    Module.finite_of_finite (ZMod p)
  refine GeneralLinearGroup.lt_orderOf_mk_center_of_forall_lucasU_ne_zero
    (finrank_torsionBy (E⁄(AlgebraicClosure K)) hp.ne_one hp0) (isOfFinOrder_of_finite _) ?_
    fun n hn hnN ↦ ?_
  · rw [Representation.asGroupHom_apply, ht, hd, ← sub_ne_zero]
    exact_mod_cast hdvd (m := a ^ 2 - 4 * q) ((dvd_mul_left _ _).mul_right _)
  · rw [Representation.asGroupHom_apply, ht, hd, ← Int.cast_natCast, ← intCast_lucasU]
    exact hdvd ((Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hn, hnN⟩)).mul_left _)

variable {E} in
/-- A Galois-stable line in `E[p]` is a Galois-stable subgroup of `E(K^alg)` strictly between `0`
and `E[p]`. -/
private theorem exists_addSubgroup_of_stable_line {p : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p)
      (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (p : ℤ))}
    (hL : finrank (ZMod p) L = 1)
    (hstab : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      L.map (E.torsionGaloisRepresentation (AlgebraicClosure K) p σ) ≤ L) :
    ∃ C : AddSubgroup (E⁄(AlgebraicClosure K)).toAffine.Point,
      (∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ P ∈ C,
        Multiplicative.toAdd (E.pointGaloisAction σ) P ∈ C) ∧
      C ≠ ⊥ ∧ C < AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point p := by
  refine ⟨L.toAddSubgroup.map (AddSubgroup.subtype _), ?_, ?_, ?_⟩
  · rintro σ _ ⟨P, hP, rfl⟩
    exact ⟨_, hstab σ (Submodule.mem_map_of_mem hP), by
      rw [AddSubgroup.subtype_apply, coe_torsionGaloisRepresentation_apply,
        pointGaloisAction_apply, AddSubgroup.subtype_apply]⟩
  · rw [Ne, AddSubgroup.map_eq_bot_iff_of_injective _ (AddSubgroup.subtype_injective _)]
    intro h
    have : L = ⊥ := Submodule.toAddSubgroup_injective (by rw [h]; rfl)
    rw [this, finrank_bot] at hL
    exact zero_ne_one hL
  · refine lt_of_le_of_ne (AddSubgroup.map_subtype_le _) fun h ↦ ?_
    have : L = ⊤ := Submodule.eq_top_iff'.mpr fun P ↦ by
      obtain ⟨Q, hQ, hQP⟩ := h.ge P.property
      exact Subtype.val_injective hQP ▸ hQ
    rw [this, finrank_top, finrank_torsionBy _ (Fact.out : p.Prime).ne_one
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)] at hL
    exact absurd hL (by decide)

open Subgroup in
/-- **Large mod `p` image up to normalizers of Cartan subgroups.** Let `E` be an elliptic curve over
a number field `K` without complex multiplication over `K^alg`: every endomorphism of `E` over
`K^alg` is multiplication by an integer. For every large enough prime `p`, the image of
`Gal(K^alg/K)` in `GL(E[p])` contains `SL(E[p])`, or preserves a pair of distinct lines, that is,
lies in the normalizer of a split Cartan subgroup, or lies in the normalizer of a nonsplit Cartan
subgroup. -/
theorem exists_forall_lt_range_toGeneralLinearGroup_le_or_exists_pair_or_le_normalizer
    (hE : Function.Surjective (Int.cast : ℤ → Isogeny.Hom (E⁄(AlgebraicClosure K)).toAffine
      (E⁄(AlgebraicClosure K)).toAffine)) :
    ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
      (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p)
        (V := AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (p : ℤ))).range ≤
          (E.torsionGaloisRepresentation (AlgebraicClosure K) p).asGroupHom.range ∨
      (∃ P Q : ℙ (ZMod p)
          (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (p : ℤ)), P ≠ Q ∧
        (E.torsionGaloisRepresentation (AlgebraicClosure K) p).asGroupHom.range ≤
          MulAction.stabilizer _ ({P, Q} : Set (ℙ (ZMod p) _))) ∨
      (∃ C : Subalgebra (ZMod p) (End (ZMod p)
          (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (p : ℤ))),
        C.IsNonsplitCartan ∧
        (E.torsionGaloisRepresentation (AlgebraicClosure K) p).asGroupHom.range ≤
          Subgroup.normalizer (C.toSubmonoid.units : Set (End (ZMod p) _)ˣ)) := by
  obtain ⟨B, hB⟩ := E.exists_forall_lt_exists_lt_orderOf_mk_torsionGaloisRepresentation 5
  obtain ⟨B', hB'⟩ := (E.finite_setOf_prime_exists_addSubgroup hE).bddAbove
  refine ⟨max B B', fun p hp hlt ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hB p hp.out ((le_max_left _ _).trans_lt hlt)
  obtain h | ⟨L, hL, hstab⟩ | h :=
    range_toGeneralLinearGroup_le_or_exists_stable_line_or_pair_or_le_normalizer_of_five_lt_orderOf
      (E.torsionGaloisRepresentation (AlgebraicClosure K) p).asGroupHom.range
      (finrank_torsionBy (E⁄(AlgebraicClosure K)) hp.out.ne_one
        (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ⟨σ, rfl⟩ hσ
  · exact .inl h
  · refine absurd (hB' ⟨hp.out, exists_addSubgroup_of_stable_line hL fun τ ↦ ?_⟩)
      ((le_max_right _ _).trans_lt hlt).not_ge
    simpa only [Representation.asGroupHom_apply] using hstab _ ⟨τ, rfl⟩
  · exact .inr h

end WeierstrassCurve
