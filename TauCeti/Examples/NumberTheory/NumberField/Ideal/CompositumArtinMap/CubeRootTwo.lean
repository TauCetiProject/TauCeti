/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Ideal.CompositumArtinMap
public import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Check: change of base field for the Artin map from `ℚ(i)` to `ℚ(∛2)` at `3`

Let `H = ℚ(i)`, let `K = ℚ(∛2)`, presented as any number field of degree `3` over `ℚ` containing
a root `x` of `X³ - 2`, and let `L` be a quadratic extension of `K` into which `H` embeds, such as
the compositum `K(i)`. This file checks the change of base field formula
`TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_artinHomAway` in the case
`F = ℚ`, `H = ℚ(i)` and `K = ℚ(∛2)`, which is not Galois over `ℚ`, at the prime `𝔓` of `K` above
`3`:

```text
(artinHomAway (L/K) 𝔓)|_H = artinHomAway (H/ℚ) (N_{K/ℚ} 𝔓).
```

* `3` is totally ramified in `K`: `(x + 1)³ = 3 (x² + x + 1)` with `x² + x + 1` a unit, so
  `3 𝓞_K = 𝔓³` and `𝔓` has ramification index `3` (`ramificationIdx_eq_three`) and residue degree
  `1` (`inertiaDeg_eq_one`). Hence `N_{K/ℚ} 𝔓 = (3)`
  (`coe_relNorm_unitOfPrime_eq_spanSingleton_three`). The factorization of `3` is the one used in
  `TauCeti.Examples.RestrictedRamification.not_isUnramifiedIn_three_of_pow_three_eq_two`.
* The right side is complex conjugation `i ↦ -i`, since `3 ≡ 3 mod 4`
  (`artinHomAway_idealsAwayRelNorm_apply_eq_neg`).
* So a Frobenius of `L / K` at any prime above `𝔓` sends `i` to `-i`
  (`apply_eq_neg_of_isArithFrobAt`). The restriction `Gal(L/K) → Gal(H/ℚ)` is injective because
  `K`, having odd degree, has a real place and so contains no square root of `-1`; this is what
  the change of base field requires of `L`, and it makes `L / K` unramified at `𝔓` although `𝔓` is
  ramified over `ℚ`.
* Accordingly `𝔓` is inert in `L`: its Frobenius is nontrivial, so every prime of `L` above `𝔓`
  has residue degree `2` over `K` (`inertiaDeg_eq_two_of_liesOver`). Classically, the residue field
  of `𝔓` is `𝔽₃`, over which `X² + 1` is irreducible.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, Proposition 3.3 and Example 3.2.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
open TauCeti.NumberFieldArithmetic
open scoped NumberField nonZeroDivisors

namespace TauCeti.Examples.CompositumArtinMap.CubeRootTwo

/-- A prime of `𝓞 ℚ` containing `3` has absolute norm `3`. -/
private lemma absNorm_eq_three {v : HeightOneSpectrum (𝓞 ℚ)} (hv : (3 : 𝓞 ℚ) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = 3 :=
  (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v) Nat.prime_three).mp
    ((Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mp (by exact_mod_cast hv))

section Norm

variable {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 3) {x : K}
  (hx : x ^ 3 = 2) {w : HeightOneSpectrum (𝓞 K)} (hw : (3 : 𝓞 K) ∈ w.asIdeal)

include hK hx hw

/-- A prime of `ℚ(∛2)` above `3` has ramification index `3` and residue degree `1` over `ℚ`:
`(x + 1)³ = 3 (x² + x + 1)` with `x² + x + 1` a unit, so `3 ∈ 𝔓³`. -/
private lemma ramificationIdx_eq_three_and_inertiaDeg_eq_one :
    w.asIdeal.ramificationIdx (𝓞 ℚ) = 3 ∧ w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- `x` as an integer of `K`, with `3 = (z + 1) ^ 3 * (z - 1)` and `z - 1` a unit.
  have h2 : IsIntegral ℤ (2 : K) := by simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := 2)
  let z : 𝓞 K := ⟨x, IsIntegral.of_pow three_pos (hx ▸ h2)⟩
  have hz : z ^ 3 = 2 := NumberField.RingOfIntegers.ext <| by push_cast [z]; exact hx
  have h3 : (3 : 𝓞 K) = (z + 1) ^ 3 * (z - 1) := by linear_combination (-(z + 2)) * hz
  have hunit : IsUnit (z - 1) :=
    isUnit_iff_exists_inv.2 ⟨z ^ 2 + z + 1, by linear_combination hz⟩
  have hz1 : z + 1 ∈ w.asIdeal := by
    rw [h3] at hw
    rcases w.isPrime.mem_or_mem hw with h | h
    · exact w.isPrime.mem_of_pow_mem 3 h
    · exact absurd (w.asIdeal.eq_top_of_isUnit_mem h hunit) w.isPrime.ne_top
  -- `3 ∈ 𝔓 ^ 3`, so the ramification index over `ℤ` is at least `3`.
  have : w.asIdeal.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) :=
    (TauCeti.NumberField.liesOver_span_natCast_iff w.isPrime.ne_top).mpr (by exact_mod_cast hw)
  have hle : (Ideal.span {((3 : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≤ w.asIdeal ^ 3 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, map_natCast,
      Nat.cast_ofNat, h3]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hz1 3)
  have h0 : (Ideal.span {((3 : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast (three_ne_zero : (3 : K) ≠ 0)
  have hfin :
      FiniteMultiplicity w.asIdeal ((Ideal.span {((3 : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 K))) :=
    .of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime) h0
  have he : 3 ≤ w.asIdeal.ramificationIdx (𝓞 ℚ) := by
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
      Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ w.asIdeal h0]
    exact hfin.le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 hle)
  -- The contribution `e f` of `𝔓` is at most the degree `3`.
  have hef := TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank (𝓞 ℚ) w.asIdeal
  rw [← IsFractionRing.finrank_eq (𝓞 ℚ) ℚ (𝓞 K) K, hK] at hef
  have hf := w.asIdeal.inertiaDeg_pos (𝓞 ℚ)
  constructor <;> nlinarith

/-- **`3` is totally ramified in `ℚ(∛2)`.** A prime of a cubic field `K` containing a root of
`X³ - 2` above `3` has ramification index `3` over `ℚ`, so `3 𝓞_K = 𝔓³`. -/
theorem ramificationIdx_eq_three : w.asIdeal.ramificationIdx (𝓞 ℚ) = 3 :=
  (ramificationIdx_eq_three_and_inertiaDeg_eq_one hK hx hw).1

/-- **The prime of `ℚ(∛2)` above `3` has residue degree `1`.** -/
theorem inertiaDeg_eq_one : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 :=
  (ramificationIdx_eq_three_and_inertiaDeg_eq_one hK hx hw).2

/-- **The norm of the prime of `ℚ(∛2)` above `3` is `(3)`.** -/
theorem coe_relNorm_unitOfPrime_eq_spanSingleton_three :
    ((FractionalIdeal.relNorm (𝓞 ℚ) ℚ (w.unitOfPrime K) : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :
        FractionalIdeal (𝓞 ℚ)⁰ ℚ) = FractionalIdeal.spanSingleton _ (3 : ℚ) := by
  have hv : (3 : 𝓞 ℚ) ∈ (w.under (𝓞 ℚ)).asIdeal := by
    rwa [under_asIdeal, Ideal.mem_comap, map_ofNat]
  rw [FractionalIdeal.relNorm_unitOfPrime_eq_pow, inertiaDeg_eq_one hK hx hw, pow_one,
    coe_unitOfPrime, Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
    ← Rat.HeightOneSpectrum.absNorm_asIdeal, absNorm_eq_three hv,
    FractionalIdeal.coeIdeal_span_singleton, Nat.cast_ofNat, map_ofNat]

end Norm

section Artin

variable {H K L : Type*} [Field H] [NumberField H] [IsCyclotomicExtension {4} ℚ H] [IsGalois ℚ H]
  [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Algebra H L]
  [Algebra.IsQuadraticExtension K L]

omit [IsCyclotomicExtension {4} ℚ H] in
/-- At a prime `v` of `𝓞 ℚ` containing `3`, the Artin symbol in `ℚ(i) / ℚ` is complex
conjugation: it sends a square root `i` of `-1` to `-i`, since `3 ≡ 3 mod 4`. -/
private lemma artinHomAway_apply_eq_neg (hab : ∀ σ τ : H ≃ₐ[ℚ] H, Commute σ τ)
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hur : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
      ∀ (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q)
    (J : idealsAway ℚ S) (v : HeightOneSpectrum (𝓞 ℚ))
    (hJ : ((J : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = v.asIdeal)
    (hv : (3 : 𝓞 ℚ) ∈ v.asIdeal) {i : H} (hi : i ^ 2 = -1) :
    artinHomAway hab S hur J i = -i := by
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt ℚ Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  have h4 : ((4 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_eq_three hv]
    decide
  have hi4 : i ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hi]; norm_num
  rw [artinHomAway_apply_prime hab S hur J v hJ Q τ hτ,
    hτ.apply_eq_pow_absNorm_of_pow_eq_one hi4 v h4 Q, absNorm_eq_three hv, pow_succ, hi,
    neg_one_mul]

omit [IsCyclotomicExtension {4} ℚ H] in
/-- **The right-hand side of the change of base field.** For the prime `𝔓` of `K = ℚ(∛2)` above
`3`, the Artin symbol in `ℚ(i) / ℚ` of `N_{K/ℚ} 𝔓 = (3)` is complex conjugation `i ↦ -i`. -/
theorem artinHomAway_idealsAwayRelNorm_apply_eq_neg (hK : Module.finrank ℚ K = 3) {x : K}
    (hx : x ^ 3 = 2) {w : HeightOneSpectrum (𝓞 K)} (hw : (3 : 𝓞 K) ∈ w.asIdeal)
    (hab : ∀ σ τ : H ≃ₐ[ℚ] H, Commute σ τ) {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hur : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
      ∀ (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q)
    {T : Finset (HeightOneSpectrum (𝓞 K))}
    (hST : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∈ S → w ∈ T) (I : idealsAway K T)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = w.asIdeal)
    {i : H} (hi : i ^ 2 = -1) :
    artinHomAway hab S hur (idealsAwayRelNorm ℚ hST I) i = -i := by
  have hwT : w ∉ T := notMem_of_coe_eq_asIdeal I.property hI
  let J : idealsAway ℚ S := ⟨(w.under (𝓞 ℚ)).unitOfPrime ℚ,
    (idealsAway_eq_closure_primes S).ge
      (Subgroup.subset_closure ⟨_, fun h ↦ hwT (hST w h), coe_unitOfPrime _ _⟩)⟩
  have hIw : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = w.unitOfPrime K :=
    Units.ext (hI.trans (coe_unitOfPrime w K).symm)
  have hN : idealsAwayRelNorm ℚ hST I = J := Subtype.ext <| by
    rw [coe_idealsAwayRelNorm, hIw, FractionalIdeal.relNorm_unitOfPrime_eq_pow,
      inertiaDeg_eq_one hK hx hw, pow_one]
  rw [hN]
  exact artinHomAway_apply_eq_neg hab hur J _ (coe_unitOfPrime _ _)
    (by rwa [under_asIdeal, Ideal.mem_comap, map_ofNat]) hi

/-- A field of odd degree over `ℚ` has a real place, so it contains no square root of `-1`. -/
private lemma sq_ne_neg_one (hK : Odd (Module.finrank ℚ K)) (y : K) : y ^ 2 ≠ -1 := by
  intro hy
  obtain ⟨⟨v, hv⟩⟩ : Nonempty {v : NumberField.InfinitePlace K // v.IsReal} := by
    classical
    exact Fintype.card_pos_iff.mp (NumberField.InfinitePlace.nrRealPlaces_pos_of_odd_finrank hK)
  have h := congrArg (NumberField.InfinitePlace.embedding_of_isReal hv) hy
  rw [map_pow, map_neg, map_one] at h
  nlinarith [sq_nonneg (NumberField.InfinitePlace.embedding_of_isReal hv y)]

omit [IsGalois ℚ H] in
/-- A primitive fourth root of unity of `ℚ(i)` squares to `-1`. -/
private lemma zeta_four_sq : IsCyclotomicExtension.zeta 4 ℚ H ^ 2 = -1 :=
  ((IsCyclotomicExtension.zeta_spec 4 ℚ H).pow (by norm_num)
    (rfl : 4 = 2 * 2)).eq_neg_one_of_two_right

/-- **Restriction from `Gal(L/K)` to `Gal(ℚ(i)/ℚ)` is injective** when `K` has odd degree over
`ℚ`: an automorphism of the quadratic extension `L / K` fixing `i` is trivial, since otherwise `i`
would be fixed by all of `Gal(L/K)` and so lie in `K`. -/
private lemma injective_restrictRestrictAlgEquivMapHom (hK : Odd (Module.finrank ℚ K)) :
    Function.Injective (restrictRestrictAlgEquivMapHom ℚ H K L) := by
  rw [injective_iff_map_eq_one]
  intro φ hφ
  by_contra hne
  -- A square root `ζ` of `-1` in `H`, fixed by `φ`.
  have hζ2 := zeta_four_sq (H := H)
  have hfix : φ (algebraMap H L (IsCyclotomicExtension.zeta 4 ℚ H)) =
      algebraMap H L (IsCyclotomicExtension.zeta 4 ℚ H) := by
    have h := AlgEquiv.restrictNormal_commutes (φ.restrictScalars ℚ) H
      (IsCyclotomicExtension.zeta 4 ℚ H)
    rw [← restrictRestrictAlgEquivMapHom_eq_restrictNormal, hφ, AlgEquiv.one_apply] at h
    exact h.symm
  -- `Gal(L/K) = {1, φ}` fixes it, so it comes from `K`.
  have hall : ∀ g : L ≃ₐ[K] L, g (algebraMap H L (IsCyclotomicExtension.zeta 4 ℚ H)) =
      algebraMap H L (IsCyclotomicExtension.zeta 4 ℚ H) := by
    intro g
    rcases eq_or_ne g 1 with rfl | hg
    · rfl
    have hcard : Nat.card (L ≃ₐ[K] L) = 2 := by
      rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
    obtain ⟨ψ, -, hψ⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).mp hcard
    rw [hψ g hg, ← hψ φ hne, hfix]
  obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hall
  refine sq_ne_neg_one hK y ((algebraMap K L).injective ?_)
  rw [map_pow, hy, ← map_pow, hζ2, map_neg, map_neg, map_one, map_one]

section Frobenius

variable (hK : Module.finrank ℚ K = 3) {x : K} (hx : x ^ 3 = 2) {w : HeightOneSpectrum (𝓞 K)}
  (hw : (3 : 𝓞 K) ∈ w.asIdeal)

/-- The primes of `ℚ` above `2`, outside which `ℚ(i) / ℚ` is unramified. -/
private noncomputable abbrev primesOverTwo (F : Type*) [Field F] [NumberField F] :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  TauCeti.NumberField.heightOneSpectrumPrimesOverFinset F 2

private lemma mem_primesOverTwo_iff {F : Type*} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} : v ∈ primesOverTwo F ↔ (2 : 𝓞 F) ∈ v.asIdeal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff.trans (by norm_cast)

omit [IsGalois ℚ H] in
private lemma isUnramifiedAt_of_notMem_primesOverTwo (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ primesOverTwo ℚ) (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
  refine IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem H 4 (p := v.asIdeal)
    (fun h ↦ hv ?_) Q
  rw [mem_primesOverTwo_iff]
  rw [show ((4 : ℕ) : 𝓞 ℚ) = 2 * 2 by norm_num] at h
  exact (v.isPrime.mem_or_mem h).elim id id

private lemma mem_primesOverTwo_of_under_mem (w : HeightOneSpectrum (𝓞 K))
    (h : w.under (𝓞 ℚ) ∈ primesOverTwo ℚ) : w ∈ primesOverTwo K := by
  rw [mem_primesOverTwo_iff, under_asIdeal, Ideal.mem_comap, map_ofNat] at h
  exact mem_primesOverTwo_iff.mpr h

include hw in
private lemma notMem_primesOverTwo : w ∉ primesOverTwo K := fun h ↦ by
  have h1 : (1 : 𝓞 K) ∈ w.asIdeal := by
    have h := w.asIdeal.sub_mem hw (mem_primesOverTwo_iff.mp h)
    norm_num at h
    exact h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

omit [IsGalois ℚ H] in
include hK hx hw in
/-- **The Artin symbol of `𝔓` in `L / K`.** Let `𝔓` be the prime of `K = ℚ(∛2)` above `3` and `L`
a quadratic extension of `K` containing `ℚ(i)`, such as `K(i)`. An arithmetic Frobenius
`σ ∈ Gal(L/K)` at a prime above `𝔓`, which is the value of `artinHomAway` at `𝔓`
(`TauCeti.NumberFieldArithmetic.artinHomAway_apply_prime`), sends `i` to `-i`.

This is computed through the change of base field: the restriction of `σ` to `ℚ(i)` is the Artin
symbol of `N_{K/ℚ} 𝔓 = (3)` in `ℚ(i) / ℚ`, complex conjugation. The ramification of `𝔓` over `ℚ`
plays no part. -/
theorem apply_eq_neg_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.LiesOver w.asIdeal]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) {i : H} (hi : i ^ 2 = -1) :
    σ (algebraMap H L i) = -algebraMap H L i := by
  have : IsGalois ℚ H := IsCyclotomicExtension.isGalois {4} ℚ H
  have hinj := injective_restrictRestrictAlgEquivMapHom (H := H) (L := L)
    (by rw [hK]; decide : Odd (Module.finrank ℚ K))
  let I : idealsAway K (primesOverTwo K) := ⟨w.unitOfPrime K,
    (idealsAway_eq_closure_primes _).ge
      (Subgroup.subset_closure ⟨_, notMem_primesOverTwo hw, coe_unitOfPrime _ _⟩)⟩
  have hab : ∀ σ τ : H ≃ₐ[ℚ] H, Commute σ τ :=
    (IsCyclotomicExtension.isMulCommutative {4} ℚ H).is_comm.comm
  have h := restrictRestrictAlgEquivMapHom_artinHomAway hinj hab
    isUnramifiedAt_of_notMem_primesOverTwo mem_primesOverTwo_of_under_mem I
  rw [artinHomAway_apply_prime _ (primesOverTwo K) _ I w (coe_unitOfPrime w K) Q σ hσ] at h
  have hc := AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) H i
  rw [← restrictRestrictAlgEquivMapHom_eq_restrictNormal, h,
    artinHomAway_idealsAwayRelNorm_apply_eq_neg hK hx hw hab _ _ I (coe_unitOfPrime w K) hi,
    map_neg] at hc
  exact hc.symm

omit [IsGalois ℚ H] in
variable (H) in
include H hK hx hw in
/-- **`𝔓` is inert in `L`.** Every prime of `L` above the prime `𝔓` of `K = ℚ(∛2)` above `3` has
residue degree `2` over `K`, for `L` a quadratic extension of `K` containing `ℚ(i)`: the
Frobenius of `L / K` there acts as complex conjugation on `ℚ(i)`, so it is nontrivial. -/
theorem inertiaDeg_eq_two_of_liesOver (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    Q.inertiaDeg (𝓞 K) = 2 := by
  have : IsGalois ℚ H := IsCyclotomicExtension.isGalois {4} ℚ H
  have hinj := injective_restrictRestrictAlgEquivMapHom (H := H) (L := L)
    (by rw [hK]; decide : Odd (Module.finrank ℚ K))
  have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom hinj
      isUnramifiedAt_of_notMem_primesOverTwo mem_primesOverTwo_of_under_mem w
      (notMem_primesOverTwo hw) Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q)
  have hζ2 := zeta_four_sq (H := H)
  -- `σ` is nontrivial, and `Gal(L/K)` has order `2`.
  have hσ1 : σ ≠ 1 := fun h ↦ by
    have h' := apply_eq_neg_of_isArithFrobAt hK hx hw Q hσ hζ2
    rw [h, AlgEquiv.one_apply, eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero] at h'
    exact h'.elim two_ne_zero ((map_ne_zero _).mpr
      ((IsCyclotomicExtension.zeta_spec 4 ℚ H).ne_zero (by norm_num)))
  have hσ2 : σ ^ 2 = 1 := by
    rw [← Algebra.IsQuadraticExtension.finrank_eq_two K L, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ, orderOf_eq_prime hσ2 hσ1]

end Frobenius

end Artin

end TauCeti.Examples.CompositumArtinMap.CubeRootTwo
