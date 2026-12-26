/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteLocal
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Grunwald
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.FullLocalDegree
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.RootsOfUnity.PrimeOrder

/-!
# Cyclic extensions of prime degree with full local degrees at prescribed places

Let `K` be a number field, `S` a finite set of finite places of `K` and `p` a prime. This file
constructs a cyclic extension `L/K` of degree `p` whose local degree is `p` at every place above a
place of `S`, and which is totally complex when `p = 2`
(`TauCeti.ClassFieldTheory.exists_isCyclic_forall_finrank_adicCompletion_eq`).

Such an extension splits every Brauer class of `K` that is killed by `p` and is ramified only at
`S` and at the infinite places. This is how one finds a cyclic maximal subfield of a central
division algebra of degree `p` over `K`.

For `p = 2` the quadratic extension of `TauCeti.NumberField.exists_forall_finrank_adicCompletion_eq`
is already cyclic. For the other primes that extension is a radical one, which need not be Galois,
and class field theory replaces it. Enlarge `S` by one auxiliary finite place, so that `S` is not
empty. Let `ψ` be the character of the finite ideles which is unramified of order `p` at the places
of `S` and trivial at the other places. Grunwald's theorem in exponent `p` gives a character `μ` of
`G_K^ab` of exponent `p` whose restriction to `K_vˣ` is that of `ψ` for `v ∈ S`. The class field `L`
of the kernel of `μ` has degree `p`, because `μ` is not trivial. The decomposition group of a place
above `v ∈ S` is the image of `K_vˣ`, on which `μ` is not trivial, so it is all of `Gal(L/K)`.

For a degree which is not prime, a cyclic extension with full local degrees also exists. That
statement needs the Grunwald–Wang theorem for prime powers, and it is not proved here.

## Main results

* `TauCeti.ClassFieldTheory.exists_isCyclic_forall_finrank_adicCompletion_eq`: the cyclic extension
  of prime degree `p` with full local degree at the places of `S`, totally complex for `p = 2`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VIII, §2, Corollary 2.5.
* E. Artin and J. Tate, *Class Field Theory* (1968), Chapter X.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped AdicCompletionExtension Pointwise

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- For an exponent `p > 1` and a finite set `S` of finite places there is a character `ψ` of the
finite ideles with open kernel and `ψ ^ p = 1` which is nontrivial on the uniformizers at each `v ∈
S`. -/
private theorem exists_monoidHom_apply_unitsOfAdicCompletion_ne_one {p : ℕ} (hp : 1 < p)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ,
      IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) ∧ (∀ a, ψ a ^ p = 1) ∧
        ∀ v ∈ S, ∀ x : (v.adicCompletion K)ˣ,
          Valued.v (x : v.adicCompletion K) = WithZero.exp (-1) →
            ψ (unitsOfAdicCompletion K v x) ≠ 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ p :=
    ⟨_, (Complex.isPrimitiveRoot_exp p hp0).isUnit_unit hp0⟩
  -- `ψ` is the product over `v ∈ S` of the characters `a ↦ ζ ^ log |a_v|_v`.
  let ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ := ∏ v ∈ S,
    (Valuation.powChar (Valued.v : Valuation (v.adicCompletion K) _) ζ).comp (unitsProj K v)
  have hψ (a : (FiniteAdeleRing (𝓞 K) K)ˣ) : ψ a =
      ∏ v ∈ S, ζ ^ WithZero.log (Valued.v (unitsProj K v a : v.adicCompletion K)) := by
    simp only [ψ, prod_apply, MonoidHom.comp_apply, Valuation.powChar_apply]
  refine ⟨ψ, ?_, fun a ↦ ?_, fun v hv x hx ↦ ?_⟩
  · refine Subgroup.isOpen_mono (fun a ha ↦ ?_) (isOpen_integralUnits (𝓞 K) K)
    refine MonoidHom.mem_ker.2 <| (hψ a).trans <| Finset.prod_eq_one fun v _ ↦ ?_
    rw [coe_unitsProj_apply, mem_integralUnits_iff.1 ha v, WithZero.log_one, zpow_zero]
  · rw [hψ, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun v _ ↦ by
      rw [← zpow_natCast, zpow_comm, hζ.zpow_eq_one, one_zpow]
  · have hψx : ψ (unitsOfAdicCompletion K v x) = ζ⁻¹ := by
      rw [hψ, Finset.prod_eq_single_of_mem v hv fun w _ hw ↦ by
        simp [unitsProj_unitsOfAdicCompletion_of_ne hw], unitsProj_unitsOfAdicCompletion, hx,
        WithZero.log_exp, zpow_neg_one]
    simpa [hψx] using hζ.ne_one hp

/-- The extension of `exists_isCyclic_forall_finrank_adicCompletion_eq`, for every prime `p` and
without the condition at the infinite places. -/
private theorem exists_isGalois_forall_finrank_adicCompletion_eq (K : Type) [Field K]
    [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) {p : ℕ} (hp : p.Prime) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧ Module.finrank K L = p ∧
        ∀ v ∈ S, ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
          Module.finrank (v.adicCompletion K) (w.adicCompletion L) = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- A place `v₀`, added to `S`, makes the character nontrivial also when `S` is empty.
  let v₀ := Classical.arbitrary (HeightOneSpectrum (𝓞 K))
  obtain ⟨ψ, hψ_open, hψ_pow, hψ⟩ :=
    exists_monoidHom_apply_unitsOfAdicCompletion_ne_one hp.one_lt (insert v₀ S)
  obtain ⟨μ, hμ_open, hμ_pow, hμ⟩ := exists_eq_comp_finiteIdeleArtinMap_unitsOfAdicCompletion hp
    (insert v₀ S).finite_toSet ψ hψ_open hψ_pow
  have hμS (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ insert v₀ S) : ∃ x : (v.adicCompletion K)ˣ,
      μ (finiteIdeleArtinMap K (unitsOfAdicCompletion K v x)) ≠ 1 := by
    obtain ⟨x, hx⟩ := v.exists_unit_valued_eq_exp K (-1)
    refine ⟨x, ?_⟩
    rw [hμ v x (.inl (Finset.mem_coe.2 hv))]
    exact hψ v hv x hx
  obtain ⟨L, _, _, hL⟩ := OpenSubgroup.exists_ker_decompositionRestrict_eq ⟨μ.ker, hμ_open⟩
  have : NumberField L := .of_module_finite K L
  obtain ⟨x₀, hx₀⟩ := hμS v₀ (Finset.mem_insert_self _ _)
  have hdeg : Module.finrank K L = p :=
    (μ.finrank_eq_natCard_range_of_ker_eq_decompositionRestrict hL.symm).trans
      (MonoidHom.natCard_range_eq_of_forall_pow_eq_one hμ_pow hx₀)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hdeg, fun v hv w _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hμS v (Finset.mem_insert_of_mem hv)
  -- The local degree is the order of the image of the local Artin symbol, a divisor of `p`.
  rw [v.finrank_adicCompletion_eq_card_range_localArtinAt w]
  have hdvd : Nat.card (localArtinAt K L v).range ∣ p := by
    rw [← hdeg, ← IsGalois.card_aut_eq_finrank K L]
    exact (Subgroup.card_subgroup_dvd_card _).trans (Subgroup.card_quotient_dvd_card _)
  refine ((Nat.dvd_prime hp).1 hdvd).resolve_left fun h1 ↦ hx ?_
  have h : localArtinAt K L v x = 1 :=
    Subgroup.mem_bot.1 ((Subgroup.card_eq_one.1 h1).le ⟨x, rfl⟩)
  refine MonoidHom.mem_ker.1 (hL.le (MonoidHom.mem_ker.2 ?_))
  rw [decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion, h, inv_one]

/-- **Cyclic extensions of prime degree with full local degree at prescribed places.** For a finite
set `S` of finite places of a number field `K` and a prime `p` there is a cyclic extension `L/K` of
degree `p` whose local degree `[L_w : K_v]` is `p` at every place `w` above a place `v ∈ S`, and
which is totally complex if `p` is even. -/
theorem exists_isCyclic_forall_finrank_adicCompletion_eq (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {p : ℕ} (hp : p.Prime) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧ IsCyclic Gal(L/K) ∧ Module.finrank K L = p ∧
      (∀ v ∈ S, ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
        Module.finrank (v.adicCompletion K) (w.adicCompletion L) = p) ∧
      (Even p → IsTotallyComplex L) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, _, _, _, hgal, hL, hloc, hinf⟩ : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (_ : Algebra K L), IsGalois K L ∧ Module.finrank K L = p ∧
      (∀ v ∈ S, ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
        Module.finrank (v.adicCompletion K) (w.adicCompletion L) = p) ∧
      (Even p → IsTotallyComplex L) := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · obtain ⟨L, _, _, _, hL, h⟩ :=
        NumberField.exists_forall_finrank_adicCompletion_eq K S two_ne_zero
      have : Algebra.IsQuadraticExtension K L := ⟨hL⟩
      exact ⟨L, inferInstance, inferInstance, inferInstance,
        Algebra.IsQuadraticExtension.isGalois K L, hL, h⟩
    · obtain ⟨L, _, _, _, hgal, hL, hloc⟩ := exists_isGalois_forall_finrank_adicCompletion_eq K S hp
      exact ⟨L, inferInstance, inferInstance, inferInstance, hgal, hL, hloc,
        fun h ↦ absurd h (Nat.not_even_iff_odd.2 hodd)⟩
  exact ⟨L, inferInstance, inferInstance, inferInstance, hgal,
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank K L).trans hL), hL, hloc, hinf⟩

end TauCeti.ClassFieldTheory
