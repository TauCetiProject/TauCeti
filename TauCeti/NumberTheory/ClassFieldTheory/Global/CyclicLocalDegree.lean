/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteLocal
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Grunwald
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.TotallyPositiveNorm
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.FullLocalDegree
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

/-!
# Cyclic extensions of prime degree with full local degrees at prescribed places

Let `K` be a number field, `S` a finite set of finite places of `K` and `p` a prime. This file
constructs a cyclic extension `L/K` of degree `p` whose local degree is `p` at every place above a
place of `S`, and which is totally complex when `p = 2`
(`TauCeti.ClassFieldTheory.exists_isCyclic_forall_finrank_adicCompletion_eq`).

Such an extension splits every Brauer class of `K` that is killed by `p` and is ramified only at
`S` and at the infinite places. This is how one finds a cyclic maximal subfield of a central
division algebra of degree `p` over `K`.

For `p = 2` the quadratic extension of
`TauCeti.NumberField.exists_forall_finrank_adicCompletion_eq` is already cyclic. For the other
primes that extension is a radical one, which need not be Galois, and class field theory replaces
it. Let `ψ` be the character of the finite ideles which is unramified of order `p` at the places of
`S` and trivial at the other places. Grunwald's theorem in exponent `p` gives a character `μ` of
`G_K^ab` of exponent `p` whose restriction to `K_vˣ` is that of `ψ` for `v ∈ S`. The class field
`L` of the kernel of `μ` has degree `p`. The decomposition group of a place above `v ∈ S` is the
image of `K_vˣ`, on which `μ` is not trivial, so it is all of `Gal(L/K)`.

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

/-- For a prime `p` and a finite set `S` of finite places there is a character `ψ` of the finite
ideles with open kernel and `ψ ^ p = 1` which is nontrivial on the uniformizers at each `v ∈ S`. -/
private theorem exists_monoidHom_apply_unitsOfAdicCompletion_ne_one {p : ℕ} (hp : p.Prime)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ,
      IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) ∧ (∀ a, ψ a ^ p = 1) ∧
        ∀ v ∈ S, ∀ x : (v.adicCompletion K)ˣ,
          Valued.v (x : v.adicCompletion K) = WithZero.exp (-1) →
            ψ (unitsOfAdicCompletion K v x) ≠ 1 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ p :=
    ⟨_, (Complex.isPrimitiveRoot_exp p hp.ne_zero).isUnit_unit hp.ne_zero⟩
  -- `ψ a = ζ ^ n`, where `n` is the sum over `v ∈ S` of the logarithms of the valuations of `a_v`.
  let ord (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x ↦ .ofAdd (WithZero.log (Valued.v (x : v.adicCompletion K)))) fun x y ↦ by
      rw [Units.val_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 x.ne_zero)
        ((Valuation.ne_zero_iff _).2 y.ne_zero), ofAdd_add]
  have hord {v : HeightOneSpectrum (𝓞 K)} (x : (v.adicCompletion K)ˣ) :
      ord v x = .ofAdd (WithZero.log (Valued.v (x : v.adicCompletion K))) := rfl
  let d : (FiniteAdeleRing (𝓞 K) K)ˣ →* Multiplicative ℤ :=
    ∏ v ∈ S, (ord v).comp (unitsProj K v)
  have hd (a : (FiniteAdeleRing (𝓞 K) K)ˣ) : d a = ∏ v ∈ S, ord v (unitsProj K v a) := by
    simp only [d, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  refine ⟨(zpowersHom ℂˣ ζ).comp d, ?_, fun a ↦ ?_, fun v hv x hx ↦ ?_⟩
  · refine Subgroup.isOpen_mono (fun a ha ↦ ?_) (isOpen_integralUnits (𝓞 K) K)
    have hda : d a = 1 := (hd a).trans <| Finset.prod_eq_one fun v _ ↦ by
      rw [hord, coe_unitsProj_apply, mem_integralUnits_iff.1 ha v, WithZero.log_one, ofAdd_zero]
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hda, map_one]
  · rw [MonoidHom.comp_apply, zpowersHom_apply, ← zpow_natCast, zpow_comm, zpow_natCast,
      hζ.pow_eq_one, one_zpow]
  · have hdx : d (unitsOfAdicCompletion K v x) = .ofAdd (-1) := by
      rw [hd, Finset.prod_eq_single_of_mem v hv fun w _ hw ↦ by
        rw [unitsProj_unitsOfAdicCompletion_of_ne hw, map_one], unitsProj_unitsOfAdicCompletion,
        hord, hx, WithZero.log_exp]
    rw [MonoidHom.comp_apply, hdx, zpowersHom_apply, toAdd_ofAdd, zpow_neg_one, ne_eq, inv_eq_one]
    exact hζ.ne_one hp.one_lt

/-- An open subgroup of `G_K^ab` is the kernel of the restriction to a finite abelian extension of
`K`, namely to its class field. -/
private theorem exists_ker_decompositionRestrict_eq
    (U : OpenSubgroup (Field.absoluteGaloisGroupAbelianization K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsAbelianGalois K L),
      (decompositionRestrict K K L).ker = U.toSubgroup := by
  obtain ⟨V, hab, hV⟩ := U.exists_absoluteGlobalArtinMap_mem_iff
  have : IsAbelianGalois K (classField K V) := isAbelianGalois_classField_iff.2 hab
  refine ⟨classField K V, inferInstance, inferInstance, inferInstance, this,
    Subgroup.ext fun g ↦ ?_⟩
  obtain ⟨a, rfl⟩ := surjective_finiteIdeleArtinMap K g
  rw [finiteIdeleArtinMap_apply, inv_mem_iff, inv_mem_iff, MonoidHom.mem_ker,
    decompositionRestrict_absoluteGlobalArtinMap_eq_one_iff,
    ← globalNormSubgroup_eq_range_classField]
  exact (hV _).symm

/-- Let `μ` be a character of `G_K^ab` with open kernel and `μ ^ p = 1`, for a prime `p`. If `L/K`
is a finite abelian extension such that `μ` and the restriction to `Gal(L/K)` have the same kernel,
and if `μ` is not trivial, then `L/K` has degree `p`. -/
private theorem finrank_eq_of_ker_decompositionRestrict_eq {p : ℕ} (hp : p.Prime)
    {μ : Field.absoluteGaloisGroupAbelianization K →* ℂˣ} (hμ : ∀ g, μ g ^ p = 1)
    {g : Field.absoluteGaloisGroupAbelianization K} (hg : μ g ≠ 1) {L : Type} [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (hL : (decompositionRestrict K K L).ker = μ.ker) : Module.finrank K L = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  -- The degree is the order of the image of `μ`, which is a group of `p`-th roots of unity.
  have hcard : Module.finrank K L = Nat.card μ.range := by
    rw [← index_finiteIdeleNormGroupWithTotallyPositiveUnits_eq_finrank K L,
      ← μ.ker_comp_finiteIdeleArtinMap_of_ker_eq_decompositionRestrict hL.symm, Subgroup.index_ker,
      MonoidHom.range_comp_of_surjective _ _ (surjective_finiteIdeleArtinMap K)]
  have hdvd : Nat.card μ.range ∣ p := by
    rw [← Complex.card_rootsOfUnity p]
    refine Subgroup.card_dvd_of_le ?_
    rintro _ ⟨g, rfl⟩
    exact (mem_rootsOfUnity p _).2 (hμ g)
  exact hcard.trans <| (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h ↦
    hg (Subgroup.mem_bot.1 ((Subgroup.card_eq_one.1 h).le ⟨g, rfl⟩))

/-- A Galois extension `L/K` of prime degree `p` has local degree `p` at the places above `v`, if
some `x ∈ K_vˣ` has a nontrivial local Artin symbol in `L/K`. -/
private theorem finrank_adicCompletion_eq_of_localArtinAt_ne_one {p : ℕ} (hp : p.Prime) {L : Type}
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (hL : Module.finrank K L = p)
    {v : HeightOneSpectrum (𝓞 K)} {x : (v.adicCompletion K)ˣ} (hx : localArtinAt K L v x ≠ 1)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) = p := by
  -- The decomposition group has order `1` or `p`, and it contains the local Artin symbols.
  have hdvd : Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) ∣ p := by
    rw [← hL, ← IsGalois.card_aut_eq_finrank K L]
    exact Subgroup.card_subgroup_dvd_card _
  rw [← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w]
  refine (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h ↦ hx ?_
  have hrange := range_localArtinAt (K := K) (L := L) v w
  rw [Subgroup.card_eq_one.1 h, Subgroup.map_bot] at hrange
  exact Subgroup.mem_bot.1 (hrange.le ⟨x, rfl⟩)

/-- The extension of `exists_isCyclic_forall_finrank_adicCompletion_eq`, for every prime `p` and
without the condition at the infinite places. -/
private theorem exists_isGalois_forall_finrank_adicCompletion_eq (K : Type) [Field K]
    [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) {p : ℕ} (hp : p.Prime) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧ Module.finrank K L = p ∧
        ∀ v ∈ S, ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
          Module.finrank (v.adicCompletion K) (w.adicCompletion L) = p := by
  classical
  -- A place `v₀`, added to `S`, makes the character nontrivial also when `S` is empty.
  let v₀ := Classical.arbitrary (HeightOneSpectrum (𝓞 K))
  obtain ⟨ψ, hψ_open, hψ_pow, hψ⟩ :=
    exists_monoidHom_apply_unitsOfAdicCompletion_ne_one hp (insert v₀ S)
  obtain ⟨μ, hμ_open, hμ_pow, hμ⟩ := exists_eq_comp_finiteIdeleArtinMap_unitsOfAdicCompletion hp
    (insert v₀ S).finite_toSet ψ hψ_open hψ_pow
  have hμS (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ insert v₀ S) : ∃ x : (v.adicCompletion K)ˣ,
      μ (finiteIdeleArtinMap K (unitsOfAdicCompletion K v x)) ≠ 1 := by
    obtain ⟨x, hx⟩ := v.exists_unit_valued_eq_exp K (-1)
    refine ⟨x, ?_⟩
    rw [hμ v x (.inl (Finset.mem_coe.2 hv))]
    exact hψ v hv x hx
  obtain ⟨L, _, _, _, _, hL⟩ := exists_ker_decompositionRestrict_eq ⟨μ.ker, hμ_open⟩
  obtain ⟨x₀, hx₀⟩ := hμS v₀ (Finset.mem_insert_self _ _)
  have hdeg : Module.finrank K L = p := finrank_eq_of_ker_decompositionRestrict_eq hp hμ_pow hx₀ hL
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hdeg, fun v hv w _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hμS v (Finset.mem_insert_of_mem hv)
  refine finrank_adicCompletion_eq_of_localArtinAt_ne_one hp hdeg (x := x) (fun h ↦ hx ?_) w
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
