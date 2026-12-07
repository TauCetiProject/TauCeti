/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import TauCeti.Algebra.Homology.EulerCharacteristic.Finite
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.Finrank

/-!
# Euler--Poincaré for chain complexes of vector spaces indexed by `ℕ`

A chain complex `K` indexed by `ℕ`, with differentials `Kₙ₊₁ ⟶ Kₙ`, is the shape of singular and
cellular chains.  When its terms are finite-dimensional vector spaces, rank--nullity for each
differential, applied to the boundaries `Bₙ = im (Kₙ₊₁ ⟶ Kₙ)`, gives

```text
dim Kₙ = dim Hₙ(K) + dim Bₙ + dim Bₙ₋₁,
```

(`ChainComplex.finrank_X_zero`, `ChainComplex.finrank_X_succ`, and `ChainComplex.finrank_X` in
every degree at once), and the alternating sum of these
identities telescopes: up to degree `n` the alternating sums of the dimensions of the terms and
of the homology differ by `(-1)ⁿ dim Bₙ`
(`ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology_add`).  If the differential
`Kₙ₊₁ ⟶ Kₙ` vanishes, the last boundary term `dim Bₙ` vanishes, so the alternating sums of the
dimensions of the terms and of the homology agree up to degree `n`
(`ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology`).  The terms in degrees above
`n + 1` play no role.

For a complex of finite-dimensional vector spaces that vanishes in all large degrees this is the
equality of Mathlib's term and homology Euler characteristics
(`ChainComplex.eulerChar_eq_homologyEulerChar`).  Both sides are `finsum`s, and the vanishing
hypothesis is what makes them honest finite sums.  The same equality for bounded cochain
complexes indexed by `ℤ` with terms in `FGModuleCat k` is
`HomologicalComplex.eulerChar_forgetFG_eq_homologyEulerChar`; here the complex stays in
`ModuleCat k` with the homological indexing by `ℕ`, and finite-dimensionality of its terms is a
hypothesis.

Rank--nullity in each degree also controls a chain map `f : K ⟶ L` that is injective in every
degree and bijective in every degree except `m + 1`, where `dim L_{m+1} = dim K_{m+1} + 1`: either
`dim H_{m+1}` goes up by one, or `dim H_m` goes down by one, and no other homology dimension changes
(`ChainComplex.finrank_homology_eq_add_one_or_add_one_eq`). For simplicial chain complexes this is
the dichotomy of positive and negative simplices. The homology dimension in degree `q` does not
change when `f` is bijective in degree `q`, surjective in degree `q + 1` and injective in degree
`q - 1`, over any ring: `f` is then a quasi-isomorphism in degree `q`
(`ChainComplex.quasiIsoAt_of_surjective_of_injective`,
`ChainComplex.finrank_homology_eq_of_surjective_of_injective`). This is the case of complexes of
modules indexed by `ℕ` of `HomologicalComplex.quasiIsoAt_of_epi_of_isIso_of_mono`.

Over any ring, both Euler characteristics of a complex indexed by `ℕ` unfold to the alternating
sums `∑ᶠ i, (-1)ⁱ · finrank` (`ChainComplex.eulerChar_eq_finsum_finrank` and
`ChainComplex.homologyEulerChar_eq_finsum_finrank`).

The telescoping rests on the description of the homology of one short complex `X₁ ⟶ X₂ ⟶ X₃` of
modules as the kernel of the second map modulo the range of the first: over a division ring its
dimension is `dim ker g - dim im f`
(`CategoryTheory.ShortComplex.finrank_homology_add_finrank_range_f`).  The same description shows
that over a noetherian ring the homology is finitely generated when `X₂` is
(`CategoryTheory.ShortComplex.finite_homology`).

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Sections 1.1 and 1.3.
-/

public section

open CategoryTheory Limits Module

universe u v

namespace ChainComplex

section Ring

variable {R : Type u} [Ring R] (K : ChainComplex (ModuleCat.{v} R) ℕ)

/-- For a chain complex indexed by `ℕ`, Mathlib's Euler characteristic of the terms is the
alternating sum `∑ᶠ i, (-1)ⁱ · finrank R (Kᵢ)`. -/
theorem eulerChar_eq_finsum_finrank :
    K.eulerChar = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank R (K.X i) := by
  simp only [HomologicalComplex.eulerChar, GradedObject.eulerChar,
    ComplexShape.eulerCharSignsDownNat_χ, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- For a chain complex indexed by `ℕ`, Mathlib's Euler characteristic of the homology is the
alternating sum `∑ᶠ i, (-1)ⁱ · finrank R (Hᵢ(K))`. -/
theorem homologyEulerChar_eq_finsum_finrank :
    K.homologyEulerChar = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank R (K.homology i) := by
  simp only [HomologicalComplex.homologyEulerChar, GradedObject.eulerChar,
    ComplexShape.eulerCharSignsDownNat_χ, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

variable {K} in
/-- A chain map of complexes of modules that is bijective in degree `q`, surjective in degree
`q + 1` and injective in degree `q - 1` is a quasi-isomorphism in degree `q`. This is
`HomologicalComplex.quasiIsoAt_of_epi_of_isIso_of_mono` for complexes of modules indexed by `ℕ`,
where the degrees around `q` are `q + 1` and `q - 1`. -/
theorem quasiIsoAt_of_surjective_of_injective {L : ChainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ L)
    {q : ℕ} (hsurj₁ : Function.Surjective (f.f (q + 1)).hom)
    (hsurj : Function.Surjective (f.f q).hom) (hinj : Function.Injective (f.f q).hom)
    (hinj₁ : Function.Injective (f.f (q - 1)).hom) : QuasiIsoAt f q := by
  have hk : (ComplexShape.down ℕ).next q = q - 1 := by
    cases q with
    | zero => exact ChainComplex.next_nat_zero
    | succ n => exact ChainComplex.next_nat_succ n
  have : Epi (f.f ((ComplexShape.down ℕ).prev q)) := by
    rw [ChainComplex.prev ℕ q]
    exact (ModuleCat.epi_iff_surjective _).2 hsurj₁
  have : IsIso (f.f q) := (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩
  have : Mono (f.f ((ComplexShape.down ℕ).next q)) := by
    rw [hk]
    exact (ModuleCat.mono_iff_injective _).2 hinj₁
  exact HomologicalComplex.quasiIsoAt_of_epi_of_isIso_of_mono f q

variable {K} in
/-- A chain map of complexes of modules that is bijective in degree `q`, surjective in degree
`q + 1` and injective in degree `q - 1` keeps the rank of the homology in degree `q`. -/
theorem finrank_homology_eq_of_surjective_of_injective {L : ChainComplex (ModuleCat.{v} R) ℕ}
    (f : K ⟶ L) {q : ℕ} (hsurj₁ : Function.Surjective (f.f (q + 1)).hom)
    (hsurj : Function.Surjective (f.f q).hom) (hinj : Function.Injective (f.f q).hom)
    (hinj₁ : Function.Injective (f.f (q - 1)).hom) :
    finrank R (L.homology q) = finrank R (K.homology q) := by
  have := quasiIsoAt_of_surjective_of_injective f hsurj₁ hsurj hinj hinj₁
  exact (isoOfQuasiIsoAt f q).toLinearEquiv.finrank_eq.symm

end Ring

variable {k : Type u} [DivisionRing k] (K : ChainComplex (ModuleCat.{v} k) ℕ)

/-- In degree `0`, every element is a cycle, so `dim K₀ = dim H₀(K) + dim im (K₁ ⟶ K₀)`. -/
theorem finrank_X_zero [Module.Finite k (K.X 0)] :
    finrank k (K.X 0) = finrank k (K.homology 0) + finrank k (LinearMap.range (K.d 1 0).hom) := by
  have h := K.finrank_X_eq_finrank_range_add_finrank_homology_add (i := 1) (ChainComplex.prev ℕ 0)
    ChainComplex.next_nat_zero
  -- `simp` cannot rewrite the submodule inside `finrank`, as the instances depend on it.
  rw [K.shape 0 0 (by simp), ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot] at h
  omega

/-- In degree `n + 1`, rank--nullity for `Kₙ₊₁ ⟶ Kₙ` gives
`dim Kₙ₊₁ = dim Hₙ₊₁(K) + dim im (Kₙ₊₂ ⟶ Kₙ₊₁) + dim im (Kₙ₊₁ ⟶ Kₙ)`. -/
theorem finrank_X_succ (n : ℕ) [Module.Finite k (K.X (n + 1))] :
    finrank k (K.X (n + 1)) = finrank k (K.homology (n + 1)) +
      finrank k (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
        finrank k (LinearMap.range (K.d (n + 1) n).hom) := by
  rw [K.finrank_X_eq_finrank_range_add_finrank_homology_add (i := n + 2) (ChainComplex.prev ℕ _)
    (ChainComplex.next_nat_succ n), add_comm (finrank k (LinearMap.range _))]

/-- In every degree `n`, rank--nullity gives
`dim Kₙ = dim Hₙ(K) + dim im (Kₙ₊₁ ⟶ Kₙ) + dim im (Kₙ ⟶ Kₙ₋₁)`, where in degree `0` the last
differential is `K.d 0 0 = 0`. This is `ChainComplex.finrank_X_zero` and
`ChainComplex.finrank_X_succ` in one formula. -/
theorem finrank_X (n : ℕ) [Module.Finite k (K.X n)] :
    finrank k (K.X n) = finrank k (K.homology n) +
      finrank k (LinearMap.range (K.d (n + 1) n).hom) +
        finrank k (LinearMap.range (K.d n (n - 1)).hom) := by
  cases n with
  | zero =>
    rw [K.finrank_X_zero, Nat.zero_sub, K.shape 0 0 (by simp), ModuleCat.hom_zero,
      LinearMap.range_zero, finrank_bot, add_zero]
  | succ n =>
    rw [Nat.add_sub_cancel]
    exact K.finrank_X_succ n

/-- If the terms of `K` through degree `n` are finite-dimensional, the alternating sums up to
degree `n` of the dimensions of the terms and of the homology of `K` differ by the dimension of
the boundaries `im (Kₙ₊₁ ⟶ Kₙ)` in degree `n`, with sign `(-1)ⁿ`. -/
theorem sum_range_finrank_X_eq_sum_range_finrank_homology_add (n : ℕ)
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.X i) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.homology i) +
        (-1 : ℤ) ^ n * finrank k (LinearMap.range (K.d (n + 1) n).hom) := by
  induction n with
  | zero =>
    let _ := hfinite 0 le_rfl
    simp [K.finrank_X_zero]
  | succ n ih =>
    let _ := hfinite (n + 1) le_rfl
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hfinite i (hi.trans n.le_succ)),
      Finset.sum_range_succ _ (n + 1), K.finrank_X_succ n]
    push_cast
    ring

/-- **Euler--Poincaré for a chain complex of vector spaces indexed by `ℕ`.**  If the terms of
`K` through degree `n` are finite-dimensional and the differential `Kₙ₊₁ ⟶ Kₙ` vanishes, then
the alternating sums up to degree `n` of the dimensions of the terms and of the homology of `K`
agree. -/
theorem sum_range_finrank_X_eq_sum_range_finrank_homology {n : ℕ}
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) (hn : K.d (n + 1) n = 0) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.X i) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.homology i) := by
  rw [K.sum_range_finrank_X_eq_sum_range_finrank_homology_add n hfinite, hn, ModuleCat.hom_zero,
    LinearMap.range_zero, finrank_bot]
  simp

/-- **Euler--Poincaré for a bounded chain complex of vector spaces.**  For a chain complex of
finite-dimensional vector spaces indexed by `ℕ` whose terms vanish in all large degrees, Mathlib's
Euler characteristic of the terms equals that of the homology. -/
theorem eulerChar_eq_homologyEulerChar [∀ n, Module.Finite k (K.X n)]
    (hK : ∀ᶠ n in Filter.atTop, IsZero (K.X n)) :
    K.eulerChar = K.homologyEulerChar := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hK
  exact K.eulerChar_eq_homologyEulerChar_of_finset (Finset.range (n + 1))
    (fun i hi ↦ hn i (by simp at hi; omega)) (fun _ _ ↦ inferInstance)

variable {K} in
/-- **Positive and negative cells.**  Let `f : K ⟶ L` be a map of chain complexes of
finite-dimensional vector spaces, injective in every degree and surjective in every degree except
`m + 1`, where the dimension goes up by one. Then either `dim H_{m+1}` goes up by one, or `dim H_m`
goes down by one, and no other homology dimension changes. -/
theorem finrank_homology_eq_add_one_or_add_one_eq [∀ n, Module.Finite k (K.X n)]
    {L : ChainComplex (ModuleCat.{v} k) ℕ} (f : K ⟶ L) {m : ℕ}
    (hinj : ∀ n, Function.Injective (f.f n).hom)
    (hsurj : ∀ n ≠ m + 1, Function.Surjective (f.f n).hom)
    (hX : finrank k (L.X (m + 1)) = finrank k (K.X (m + 1)) + 1) :
    (finrank k (L.homology (m + 1)) = finrank k (K.homology (m + 1)) + 1 ∧
        ∀ q ≠ m + 1, finrank k (L.homology q) = finrank k (K.homology q)) ∨
      (finrank k (L.homology m) + 1 = finrank k (K.homology m) ∧
        ∀ q ≠ m, finrank k (L.homology q) = finrank k (K.homology q)) := by
  have hfin : ∀ n, Module.Finite k (L.X n) := fun n ↦ by
    by_cases hn : n = m + 1
    · subst hn
      exact Module.finite_of_finrank_pos (by omega)
    · exact Module.Finite.of_surjective _ (hsurj n hn)
  have hdim : ∀ n ≠ m + 1, finrank k (L.X n) = finrank k (K.X n) := fun n hn ↦
    (LinearEquiv.ofBijective (f.f n).hom ⟨hinj n, hsurj n hn⟩).finrank_eq.symm
  have hA : ∀ i j, i ≠ m + 1 → finrank k (LinearMap.range (L.d i j).hom) =
      finrank k (LinearMap.range (K.d i j).hom) := fun i j hi ↦
    HomologicalComplex.finrank_range_d_eq_of_surjective_of_injective f (hsurj i hi) (hinj j)
  have hq : ∀ q, q ≠ m → q ≠ m + 1 → finrank k (L.homology q) = finrank k (K.homology q) :=
    fun q _ h₂ ↦ finrank_homology_eq_of_surjective_of_injective f
      (hsurj (q + 1) (by omega)) (hsurj q h₂) (hinj q) (hinj (q - 1))
  -- The rank of `L_{m+1} ⟶ L_m` exceeds that of `K_{m+1} ⟶ K_m` by `0` or `1`.
  have hB₁ := HomologicalComplex.finrank_range_d_le_finrank_range_d_of_injective f (i := m + 1)
    (hinj m)
  have hB₂ := HomologicalComplex.finrank_range_d_le_finrank_range_d_add_one f (j := m)
    (hinj (m + 1)) hX
  have hLm := L.finrank_X m
  have hKm := K.finrank_X m
  have hLm₁ := L.finrank_X_succ m
  have hKm₁ := K.finrank_X_succ m
  have := hdim m (by omega)
  have := hA m (m - 1) (by omega)
  have := hA (m + 2) (m + 1) (by omega)
  rcases Nat.le_succ_iff.1 hB₂ with h | h
  · left
    refine ⟨by omega, fun q hq₁ ↦ ?_⟩
    by_cases hqm : q = m
    · subst hqm
      omega
    · exact hq q hqm hq₁
  · right
    refine ⟨by omega, fun q hq₁ ↦ ?_⟩
    by_cases hqm : q = m + 1
    · subst hqm
      omega
    · exact hq q hq₁ hqm

end ChainComplex
