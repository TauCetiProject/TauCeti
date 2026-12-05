/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.Restriction
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure

/-!
# Decomposed genericity over a linearly disjoint extension

Let `r : Gal(L/F) →* GL n k` be a representation of the Galois group of a finite Galois extension
`L / F` of number fields, with `k` of characteristic `ℓ > 0`, and let `N / ℚ` be a finite Galois
extension containing `L` and the `ℓ`-th roots of unity. If `r` is decomposed generic and `K / ℚ`
is a finite Galois extension with `N ∩ K = ℚ`, then `r` has infinitely many decomposed generic
primes that moreover split completely in `K`. Consequently the restriction of `r` to the
compositum `F K` (read on the Galois group over `F K` of a Galois extension containing `L` and
`K`) is again decomposed generic. Decomposed genericity is invariant under inflation
(`MonoidHom.isDecomposedGeneric_comp_restrictNormalHom_iff`), so for a representation of the
absolute Galois group of `F` one may take `L` to be the field cut out by its kernel; then `N` can
be the Galois closure over `ℚ` of `L(ζ_ℓ)`, which is the condition of ACC+ Lemma 7.1.7.

The proof is the Chebotarev argument of ACC+ Lemma 7.1.7. All fields are placed in a finite Galois
extension `Ω / ℚ`. Let `σ ∈ Gal(Ω/ℚ)` be a Frobenius element at a prime above a decomposed generic
prime `p`. Since `N ∩ K = ℚ`, the subgroups of `Gal(Ω/ℚ)` fixing `N` and `K` generate it, and the
first is normal, so `σ = a τ` with `a` fixing `N` and `τ` fixing `K`. By the Chebotarev density
theorem infinitely many rational primes `p'` have Frobenius class that of `τ`. Restricted to `N`
their Frobenius class is that of `σ`, so `p'` is again decomposed generic unless `p' = ℓ`
(`MonoidHom.IsDecomposedGenericPrime.absNorm_of_mem_frobeniusPrimeSet`); restricted to `K` it is
trivial, so `p'` splits completely in `K`. Such a prime splits completely in every subfield of
`F K`, and the ascent of decomposed generic primes along a field in which they split completely
(`MonoidHom.IsDecomposedGenericPrime.comp_restrictNormalHom_comp_restrictScalarsHom`) gives the
genericity of the restriction.

The disjointness hypothesis cannot be dropped: for the trivial two-dimensional representation over
`𝔽₃` of `Gal(ℚ/ℚ)` and `K = ℚ(ζ₃)`, the primes splitting completely in `K` are `≡ 1 mod 3`, so
none of them is decomposed generic.

## Main results

Both are in the `MonoidHom` namespace.

* `IsDecomposedGeneric.infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank`:
  infinitely many decomposed generic primes split completely in a finite Galois extension of `ℚ`
  meeting `N` only in `ℚ`.
* `IsDecomposedGeneric.comp_restrictNormalHom_comp_restrictScalarsHom_of_inf_eq_bot`:
  the restriction of a decomposed generic representation to a subfield of such a compositum
  `F K` is decomposed generic.

## References

* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  Definition 4.3.1 and Lemma 7.1.7.
-/

public section

open Ideal Module NumberField IntermediateField

namespace MonoidHom

variable {F L Ω k n : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] [Field Ω] [NumberField Ω] [IsGalois ℚ Ω] [Algebra L Ω] [Field k] [Fintype n]
  [DecidableEq n] {r : Gal(L/F) →* GL n k}

/-- **Decomposed generic primes splitting completely in a disjoint extension** (the Chebotarev
step of ACC+ Lemma 7.1.7). Let `r : Gal(L/F) →* GL n k` be decomposed generic, with `k` of
positive characteristic `ℓ`, and let `L` lie in a finite Galois extension `Ω / ℚ`. Let `N ⊆ Ω` be
a Galois extension of `ℚ` containing `L` and a primitive `ℓ`-th root of unity, and `K ⊆ Ω` a
Galois extension of `ℚ` with `N ⊓ K = ⊥`. Then infinitely many rational primes are decomposed
generic for `r` and split completely in `K`. -/
theorem IsDecomposedGeneric.infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank
    (h : r.IsDecomposedGeneric) (hk : ringChar k ≠ 0) {N K : IntermediateField ℚ Ω}
    [IsGalois ℚ N] [IsGalois ℚ K] (hLN : (IsScalarTower.toAlgHom ℚ L Ω).fieldRange ≤ N) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (ringChar k)) (hζN : ζ ∈ N) (hNK : N ⊓ K = ⊥) :
    {p | r.IsDecomposedGenericPrime p ∧
      ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K}.Infinite := by
  obtain ⟨p, hp⟩ := isDecomposedGeneric_iff.mp h
  have : Fact p.Prime := ⟨hp.prime⟩
  obtain ⟨Q₀, hQ₀⟩ : ((span {(p : ℤ)}).primesOver (𝓞 Ω)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have := hQ₀.1
  have := hQ₀.2
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (K := Ω) (p := p) Q₀
  -- Since `N ⊓ K = ⊥`, the Frobenius element `σ` is `a * τ` with `a` fixing `N` and `τ` fixing `K`.
  have hσ' : σ ∈ N.fixingSubgroup ⊔ K.fixingSubgroup := by
    rw [← fixingSubgroup_inf, hNK, fixingSubgroup_bot]
    exact Subgroup.mem_top σ
  obtain ⟨a, ha, τ, hτ, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hσ'
  -- View `L` and `F` inside `N`.
  let i : L →ₐ[ℚ] N := (inclusion hLN).comp
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ L Ω)).toAlgHom
  let _ : Algebra L N := i.toRingHom.toAlgebra
  let _ : Algebra F N := ((algebraMap L N).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hζ' : IsPrimitiveRoot (⟨ζ, hζN⟩ : N) (ringChar k) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  -- On `N` the element `τ` acts as the Frobenius element `σ`, and on `K` it acts trivially.
  have hτN : AlgEquiv.restrictNormalHom N (a * τ) = AlgEquiv.restrictNormalHom N τ := by
    rw [← restrictNormalHom_ker] at ha
    rw [map_mul, MonoidHom.mem_ker.mp ha, one_mul]
  have hτK : AlgEquiv.restrictNormalHom K τ = 1 := by
    rw [← restrictNormalHom_ker] at hτ
    exact MonoidHom.mem_ker.mp hτ
  have hσN : IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom N τ) (Q₀.under (𝓞 N)) := by
    rw [← hτN, ← isArithFrobAt_ringOfIntegers_rat_iff]
    exact ((isArithFrobAt_ringOfIntegers_rat_iff _ Q₀).mpr hσ).restrictNormal
  refine (((Chebotarev.infinite_frobeniusPrimeSet ℚ Ω (ConjClasses.mk τ)).image
    Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).sdiff
      (Set.finite_singleton (ringChar k))).mono ?_
  rintro _ ⟨⟨v, hv, rfl⟩, hvk⟩
  have hvN : v ∈ Chebotarev.frobeniusPrimeSet ℚ N
      (ConjClasses.mk (AlgEquiv.restrictNormalHom N τ)) :=
    Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := N) _ hv
  have hvK : v ∈ Chebotarev.frobeniusPrimeSet ℚ K 1 := by
    have := Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom (M := K) _ hv
    rwa [ConjClasses.map_mk, hτK, ← ConjClasses.one_eq_mk_one] at this
  refine ⟨hp.absNorm_of_mem_frobeniusPrimeSet hk hζ' _ hσN hvN hvk, ?_⟩
  -- Translate complete splitting of `v` in `K` into complete splitting of its rational prime.
  rw [Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank] at hvK
  obtain ⟨Q, hQ⟩ : (v.asIdeal.primesOver (𝓞 K)).Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have := hQ.1
  have := hQ.2
  have := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  rwa [← primesOver_under_ringOfIntegers_rat_eq Q, ← Q.over_def v.asIdeal]

/-- **Decomposed genericity over a disjoint compositum** (ACC+ Lemma 7.1.7, genericity part). Let
`r : Gal(L/F) →* GL n k` be decomposed generic, with `k` of positive characteristic `ℓ`, and let
`F ⊆ L` lie in a finite Galois extension `Ω / ℚ`. Let `N ⊆ Ω` be a Galois extension of `ℚ`
containing `L` and a primitive `ℓ`-th root of unity, and `K ⊆ Ω` a Galois extension of `ℚ` with
`N ⊓ K = ⊥`. Then for every extension `F' / F` inside `Ω` contained in the compositum `F K`, the
restriction of `r` to `F'`, read on `Gal(Ω/F')`, is decomposed generic. -/
theorem IsDecomposedGeneric.comp_restrictNormalHom_comp_restrictScalarsHom_of_inf_eq_bot
    [Algebra F Ω] [IsScalarTower F L Ω] {F' : Type*} [Field F'] [NumberField F'] [Algebra F F']
    [Algebra F' Ω] [IsScalarTower F F' Ω] (h : r.IsDecomposedGeneric) (hk : ringChar k ≠ 0)
    {N K : IntermediateField ℚ Ω} [IsGalois ℚ N] [IsGalois ℚ K]
    (hLN : (IsScalarTower.toAlgHom ℚ L Ω).fieldRange ≤ N) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (ringChar k)) (hζN : ζ ∈ N) (hNK : N ⊓ K = ⊥)
    (hF' : (IsScalarTower.toAlgHom ℚ F' Ω).fieldRange ≤
      (IsScalarTower.toAlgHom ℚ F Ω).fieldRange ⊔ K) :
    ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom F : Gal(Ω/F') →* Gal(Ω/F))).IsDecomposedGeneric := by
  obtain ⟨p, hp, hpK⟩ := (h.infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank
    hk hLN hζ hζN hNK).nonempty
  have : Fact p.Prime := ⟨hp.prime⟩
  have : IsGalois F Ω := IsGalois.tower_top_of_isGalois ℚ F Ω
  refine isDecomposedGeneric_iff.mpr ⟨p, hp.comp_restrictNormalHom_comp_restrictScalarsHom ?_⟩
  -- `p` splits completely in `F` and in `K`, so the decomposition groups above `p` fix `F K`.
  have hF := (ncard_primesOver_span_eq_finrank_iff_forall_stabilizer_le (N := Ω) p).mp
    hp.ncard_primesOver_eq_finrank
  have hK := (ncard_primesOver_span_eq_finrank_iff_forall_stabilizer_le (N := Ω) p).mp hpK
  have hKrange : (IsScalarTower.toAlgHom ℚ K Ω).fieldRange = K := fieldRange_val K
  rw [hKrange] at hK
  refine (ncard_primesOver_span_eq_finrank_iff_forall_stabilizer_le (N := Ω) p).mpr
    fun Q hQ ↦ (le_inf (hF Q hQ) (hK Q hQ)).trans ?_
  rw [← fixingSubgroup_sup]
  exact fixingSubgroup_antitone hF'

end MonoidHom
