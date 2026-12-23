/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import TauCeti.FieldTheory.Kummer.Character
import TauCeti.RingTheory.RootsOfUnity.PPower

/-!
# Descending roots along a field extension

This file gives three conditions under which an element `x` of a field `K` is an `n`-th power
in `K`.

For the first two, let `L / K` be a field extension and let `x` be an `n`-th power in `L`.

* If `n` is coprime to `[L : K]`, write `x = yⁿ` with `y ∈ L`. Taking norms gives
  `N(y)ⁿ = x ^ [L : K]`, and a Bézout identity between `n` and `[L : K]` turns this into an `n`-th
  root of `x` in `K`.
* If `L / K` is Galois and `x = y ^ m`, then `σ y / y` is an `m`-th root of unity for every
  automorphism `σ`. When every `m`-th root of unity of `L` is an `r`-th root of unity, `y ^ r` is
  fixed by the Galois group, so it lies in `K`. In particular, if `L` contains no primitive
  `p ^ (k + 1)`-th root of unity for a prime `p` and `x` is a `p ^ (k + e)`-th power in `L`, then
  `x` is a `p ^ e`-th power in `K`.

For the third, let `M / K` be a Galois extension in which `x` has an `n`-th root, and let `L` be an
intermediate field that contains the `n`-th roots of unity of `M` and is cyclic over `K`. Here `x`
need not be an `n`-th power in `L`.

* If every automorphism of `M / K` fixes some `n`-th root of `x` in `M`, then an `n`-th root fixed
  by a lift of a generator of `Gal(L / K)` lies in `K`.

The first two are descent steps in Chevalley's proof that a congruence condition detects the
`n`-th powers in a finitely generated subgroup of the multiplicative group of a number field `M`.
The coprime case descends roots from the field `M(μ_p)`, whose degree over `M` divides `p - 1`.
The Galois case, for `p = 2` with `L = M(i)` and `2 ^ k` the largest order of a `2`-power root of
unity in `L`, returns roots from `M(i)` to `M` when `i ∉ M`.
The third is the step from local to global `n`-th powers in the Grunwald–Wang theorem: over a number
field, Chebotarev's theorem supplies the fixed roots.

## Main results

* `TauCeti.exists_pow_eq_of_coprime_finrank`: if `n` is coprime to `[L : K]`, then an element of
  `K` that is an `n`-th power in `L` is an `n`-th power in `K`.
* `TauCeti.pow_mem_range_algebraMap_of_forall_pow_eq_one`: for `L / K` Galois, if `y ^ m ∈ K` and
  every `m`-th root of unity of `L` is an `r`-th root of unity, then `y ^ r ∈ K`.
* `TauCeti.exists_pow_eq_of_forall_not_isPrimitiveRoot`: for `L / K` Galois without primitive
  `p ^ (k + 1)`-th roots of unity, a `p ^ (k + e)`-th power in `L` of an element of `K` is a
  `p ^ e`-th power in `K`.
* `IntermediateField.exists_pow_eq_of_forall_exists_apply_eq`: for `M / K` Galois whose `n`-th
  roots of unity lie in a cyclic subextension, an element of `K` is an `n`-th power in `K` once
  every automorphism of `M / K` fixes one of its `n`-th roots.

## References

* E. Artin and J. Tate, *Class Field Theory* (1968), Chapter X, §1.
* C. Chevalley, *Deux théorèmes d'arithmétique*, J. Math. Soc. Japan 3 (1951), 36–44, §§1–5.
-/

public section

open Module

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Descent of roots through a coprime degree.** If `n` is coprime to `[L : K]`, an element of
`K` that is an `n`-th power in `L` is an `n`-th power in `K`. If `L / K` is infinite then
`finrank K L = 0`, so the hypothesis forces `n = 1`. -/
theorem exists_pow_eq_of_coprime_finrank {n : ℕ} (hn : n.Coprime (finrank K L)) {x : K} {y : L}
    (hy : y ^ n = algebraMap K L x) : ∃ z : K, z ^ n = x := by
  have h : Algebra.norm K y ^ n = x ^ finrank K L := by
    rw [← map_pow, hy, Algebra.norm_algebraMap]
  obtain ⟨z, -, hz⟩ := (pow_eq_pow_iff_of_coprime hn).1 h
  exact ⟨z, hz.symm⟩

/-- **Galois descent of a root.** Let `L / K` be Galois, and suppose every `m`-th root of unity of
`L` is an `r`-th root of unity. If `y ^ m` lies in `K`, then so does `y ^ r`: each automorphism `σ`
moves `y` by the `m`-th root of unity `σ y / y`, which is then an `r`-th root of unity. -/
theorem pow_mem_range_algebraMap_of_forall_pow_eq_one [IsGalois K L] {m r : ℕ}
    (hμ : ∀ ζ : L, ζ ^ m = 1 → ζ ^ r = 1) {y : L} (hy : y ^ m ∈ Set.range (algebraMap K L)) :
    y ^ r ∈ Set.range (algebraMap K L) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rcases r with _ | r
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at hy ⊢
  intro σ
  have h := hμ _ (apply_div_pow_eq_one hy0 (hy σ))
  rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy0), ← map_pow] at h

/-- **Galois descent of `p`-power roots.** Let `L / K` be Galois, `p` a prime, and suppose `L`
contains no primitive `p ^ (k + 1)`-th root of unity. If `x ∈ K` is a `p ^ (k + e)`-th power in
`L`, then it is a `p ^ e`-th power in `K`. -/
theorem exists_pow_eq_of_forall_not_isPrimitiveRoot [IsGalois K L] {p k e : ℕ} (hp : p.Prime)
    (hμ : ∀ ζ : L, ¬IsPrimitiveRoot ζ (p ^ (k + 1))) {x : K} {y : L}
    (hy : y ^ p ^ (k + e) = algebraMap K L x) : ∃ z : K, z ^ p ^ e = x := by
  obtain ⟨z, hz⟩ := pow_mem_range_algebraMap_of_forall_pow_eq_one (m := p ^ (k + e))
    (fun ζ hζ ↦ pow_prime_pow_eq_one_of_forall_not_isPrimitiveRoot hp hμ hζ) ⟨x, hy.symm⟩
  refine ⟨z, (algebraMap K L).injective ?_⟩
  rw [map_pow, hz, ← pow_mul, ← pow_add, hy]

/-- **Descent of a root fixed by each automorphism separately.** Let `M / K` be Galois, and let `L`
be an intermediate field that contains the `n`-th roots of unity of `M` and is normal over `K` with
cyclic Galois group. If every automorphism of `M / K` fixes some `n`-th root of `x ∈ K` in `M`,
where the root may depend on the automorphism, then `x` is an `n`-th power in `K`.

The cyclicity cannot be dropped: every automorphism of `ℚ(ζ₈) / ℚ` fixes one of `√2`, `√-2` and
`1 + i`, which are eighth roots of `16`, but `16` is not an eighth power in `ℚ`. -/
theorem _root_.IntermediateField.exists_pow_eq_of_forall_exists_apply_eq {M : Type*} [Field M]
    [Algebra K M] [IsGalois K M] (L : IntermediateField K M) [Normal K L] [IsCyclic Gal(L/K)]
    {n : ℕ} (hL : ∀ ζ : M, ζ ^ n = 1 → ζ ∈ L) {x : K}
    (h : ∀ σ : Gal(M/K), ∃ y : M, y ^ n = algebraMap K M x ∧ σ y = y) : ∃ z : K, z ^ n = x := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨y, hy, -⟩ := h 1
    exact ⟨1, (algebraMap K M).injective (by rw [← hy, pow_zero, pow_zero, map_one])⟩
  have : IsGalois K L := {}
  have : IsGalois L M := {}
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M g
  obtain ⟨r, hr, hτr⟩ := h τ
  -- The root `r` fixed by `τ` lies in `L`: `ρ ∈ Gal(M / L)` fixes a root `s`, and `r / s ∈ L`.
  have hrL : r ∈ Set.range (algebraMap L M) := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 fun ρ ↦ ?_
    obtain ⟨s, hs, hρs⟩ := h (ρ.restrictScalars K)
    rw [AlgEquiv.restrictScalars_apply] at hρs
    rcases eq_or_ne r 0 with rfl | hr0
    · exact map_zero ρ
    have hsn : s ^ n ≠ 0 := by rw [hs, ← hr]; exact pow_ne_zero n hr0
    have hq : ρ (r / s) = r / s :=
      ρ.commutes ⟨r / s, hL _ (by rw [div_pow, hr, ← hs, div_self hsn])⟩
    rw [map_div₀, hρs] at hq
    exact (div_left_inj₀ ((pow_ne_zero_iff hn).1 hsn)).1 hq
  obtain ⟨r, rfl⟩ := hrL
  -- As `τ` restricts to a generator of `Gal(L / K)`, all of `Gal(L / K)` fixes `r`.
  have hfix : r ∈ Set.range (algebraMap K L) := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 fun σ ↦ ?_
    have hle : Subgroup.zpowers (AlgEquiv.restrictNormalHom L τ) ≤
        MulAction.stabilizer Gal(L/K) r := by
      rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact Subtype.ext ((AlgEquiv.restrictNormalHom_apply L τ r).trans hτr)
    exact MulAction.mem_stabilizer_iff.1 (hle (hg σ))
  obtain ⟨z, rfl⟩ := hfix
  refine ⟨z, (algebraMap K M).injective ?_⟩
  rw [map_pow, IsScalarTower.algebraMap_apply K L M z, hr]

end TauCeti
