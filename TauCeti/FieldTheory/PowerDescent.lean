/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Group.PowerClassGroup.Basic

import TauCeti.FieldTheory.Kummer.Character
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.RingTheory.RootsOfUnity.PPower
import TauCeti.RingTheory.RootsOfUnity.PowFiber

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

Finally, let `ρ` be an automorphism of `L / K` whose fixed points are the elements of `K` and which
inverts the `n`-th roots of unity of `L`, as complex conjugation does on `ℚ(i)`. Then at most one
nontrivial class of `Kˣ ⧸ (Kˣ)ⁿ` becomes trivial in `Lˣ ⧸ (Lˣ)ⁿ`. If `x = yⁿ` with `y ∈ L`, the
ratio `ρ y / y` is an `n`-th root of unity. When it is the square `η ^ 2` of an `n`-th root of
unity, `η y` is an `n`-th root of `x` fixed by `ρ`, so `x` is an `n`-th power in `K`. The `n`-th
roots of unity of `L` form a cyclic group, in which the squares have index at most two, and the
ratios attached to `x` and `x'` multiply to the ratio attached to `x x'`. This bounds the
Grunwald–Wang kernel, which dies in `K(i)`.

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
* `TauCeti.natCard_ker_powerClassMap_eq_one_or_eq_two`: for an automorphism of `L / K` with fixed
  field `K` inverting the `n`-th roots of unity, the kernel of `Kˣ ⧸ (Kˣ)ⁿ → Lˣ ⧸ (Lˣ)ⁿ` has one
  or two elements.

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
  -- The root `r` fixed by `τ` lies in `L`: `ρ ∈ Gal(M / L)` fixes a root `s = ζ⁻¹ r`, `ζ ∈ L`.
  have hrL : r ∈ Set.range (algebraMap L M) := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 fun ρ ↦ ?_
    obtain ⟨s, hs, hρs⟩ := h (ρ.restrictScalars K)
    rw [AlgEquiv.restrictScalars_apply] at hρs
    obtain ⟨ζ, rfl⟩ := (pow_eq_pow_iff_exists_rootsOfUnity_smul hn).1 (hs.trans hr.symm)
    have hζ : ρ (ζ : Mˣ) = (ζ : Mˣ) :=
      ρ.commutes ⟨_, hL _ ((mem_rootsOfUnity' n _).1 ζ.property)⟩
    rw [rootsOfUnity.smul_eq_mul, map_mul, hζ, hρs]
  obtain ⟨r, rfl⟩ := hrL
  -- As `τ` restricts to a generator of `Gal(L / K)`, all of `Gal(L / K)` fixes `r`.
  have hfix : r ∈ Set.range (algebraMap K L) := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 fun σ ↦ ?_
    exact smul_eq_self_of_mem_zpowers (a := r) (hg σ)
      (Subtype.ext ((AlgEquiv.restrictNormalHom_apply L τ r).trans hτr))
  obtain ⟨z, rfl⟩ := hfix
  refine ⟨z, (algebraMap K M).injective ?_⟩
  rw [map_pow, IsScalarTower.algebraMap_apply K L M z, hr]

/-- An `n`-th root `y ∈ L` of `x ∈ K` that `ρ` moves by the square of an `n`-th root of unity
can be corrected to one fixed by `ρ`, so `x` is an `n`-th power in `K`. -/
private theorem exists_pow_eq_of_apply_eq_sq_mul {n : ℕ} {ρ : L ≃ₐ[K] L}
    (hfix : ∀ z : L, ρ z = z → z ∈ Set.range (algebraMap K L))
    (hinv : ∀ ζ : L, ζ ^ n = 1 → ρ ζ = ζ⁻¹) {x : K} {y η : L}
    (hy : y ^ n = algebraMap K L x) (hη : η ^ n = 1) (hρy : ρ y = η ^ 2 * y) :
    ∃ z : K, z ^ n = x := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, (algebraMap K L).injective (by rw [pow_zero, map_one, ← hy, pow_zero])⟩
  have hη0 : η ≠ 0 := by
    rintro rfl
    simp [zero_pow hn] at hη
  obtain ⟨z, hz⟩ := hfix (η * y) <| by
    rw [map_mul, hinv η hη, hρy]
    field_simp
  refine ⟨z, (algebraMap K L).injective ?_⟩
  rw [map_pow, hz, mul_pow, hη, one_mul, hy]

/-- Two units of `K` with `n`-th roots `y₁, y₂ ∈ L` have the same `n`-th power class once the
ratios `ρ yᵢ / yᵢ` agree up to the square of an `n`-th root of unity. -/
private theorem powerClassHom_eq_of_div_eq_sq {n : ℕ} {ρ : L ≃ₐ[K] L}
    (hfix : ∀ z : L, ρ z = z → z ∈ Set.range (algebraMap K L))
    (hinv : ∀ ζ : L, ζ ^ n = 1 → ρ ζ = ζ⁻¹) {u₁ u₂ : Kˣ} {y₁ y₂ η : L}
    (hy₁ : y₁ ^ n = algebraMap K L u₁) (hy₂ : y₂ ^ n = algebraMap K L u₂) (hη : η ^ n = 1)
    (h : η ^ 2 = (ρ y₂ / y₂) / (ρ y₁ / y₁)) :
    powerClassHom Kˣ n u₁ = powerClassHom Kˣ n u₂ := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- For `n = 0`, both units are `1`.
    have h1 : ∀ {u : Kˣ} {y : L}, y ^ 0 = algebraMap K L u → u = 1 := fun hy ↦
      Units.ext <| (algebraMap K L).injective (by simpa using hy.symm)
    rw [h1 hy₁, h1 hy₂]
  have : NeZero n := ⟨hn⟩
  have hρ0 : ρ y₁ ≠ 0 := by simpa using ne_zero_of_pow_eq_algebraMap hy₁
  obtain ⟨z, hz⟩ := exists_pow_eq_of_apply_eq_sq_mul hfix hinv
    (x := (u₁⁻¹ * u₂ : Kˣ)) (y := y₂ / y₁) (η := η)
    (by rw [div_pow, hy₁, hy₂]; simp [div_eq_inv_mul]) hη
    (by
      rw [map_div₀, h]
      field_simp [ne_zero_of_pow_eq_algebraMap hy₁, ne_zero_of_pow_eq_algebraMap hy₂, hρ0])
  have h1 : powerClassHom Kˣ n (u₁⁻¹ * u₂) = 1 :=
    (Units.powerClassHom_eq_one_iff_exists_pow _).2 ⟨z, hz⟩
  rwa [map_mul, map_inv, inv_mul_eq_one] at h1

/-- **An automorphism inverting the roots of unity bounds the power classes that become
trivial.** Let `ρ` be an automorphism of `L / K` whose fixed points lie in `K` and which inverts
every `n`-th root of unity of `L`. Then the kernel of the map `Kˣ ⧸ (Kˣ)ⁿ → Lˣ ⧸ (Lˣ)ⁿ` has one or
two elements.

Two is attained: for `L = ℚ(i)` with complex conjugation and `n = 4`, the class of
`-4 = (1 + i) ^ 4` is the nontrivial element of the kernel. -/
theorem natCard_ker_powerClassMap_eq_one_or_eq_two {n : ℕ} {ρ : L ≃ₐ[K] L}
    (hfix : ∀ z : L, ρ z = z → z ∈ Set.range (algebraMap K L))
    (hinv : ∀ ζ : L, ζ ^ n = 1 → ρ ζ = ζ⁻¹) :
    Nat.card (powerClassMap n (Units.map (algebraMap K L : K →* L))).ker = 1 ∨
      Nat.card (powerClassMap n (Units.map (algebraMap K L : K →* L))).ker = 2 := by
  set H := (powerClassMap n (Units.map (algebraMap K L : K →* L))).ker
  -- Every class of the kernel is the class of a unit `u q` with an `n`-th root `y q` in `L`.
  have hroot : ∀ q : H, ∃ u : Kˣ, ∃ y : L, powerClassHom Kˣ n u = q ∧
      y ^ n = algebraMap K L u := by
    rintro ⟨q, hq⟩
    obtain ⟨u, rfl⟩ := powerClassHom_surjective Kˣ n q
    obtain ⟨y, hy⟩ := (mem_powerSubgroup_iff n).1
      ((powerClassHom_mem_ker_powerClassMap_iff n _).1 hq)
    exact ⟨u, y, rfl, by simpa using congrArg Units.val hy⟩
  choose u y hu hy using hroot
  rcases eq_or_ne n 0 with rfl | hn
  · -- For `n = 0` the map is injective: `y ^ 0 = u` forces `u = 1`.
    left
    have h1 : ∀ q : H, q = 1 := fun q ↦ by
      have : u q = 1 := Units.ext <| (algebraMap K L).injective (by simpa using (hy q).symm)
      exact Subtype.ext (by rw [← hu q, this, map_one, OneMemClass.coe_one])
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun q₁ q₂ ↦ by rw [h1 q₁, h1 q₂]⟩, ⟨1⟩⟩
  have : NeZero n := ⟨hn⟩
  have hε : ∀ q, (ρ (y q) / y q) ^ n = 1 := fun q ↦
    apply_div_pow_eq_one (ne_zero_of_pow_eq_algebraMap (hy q)) (by rw [hy, AlgEquiv.commutes])
  -- The ratio `ρ (y q) / y q`, modulo squares of `n`-th roots of unity, determines `q`.
  let C := rootsOfUnity n L
  let ε : H → C := fun q ↦ rootsOfUnity.mkOfPowEq _ (hε q)
  have hinj : Function.Injective fun q ↦
      (QuotientGroup.mk (ε q) : C ⧸ (powMonoidHom 2 : C →* C).range) := by
    intro q₁ q₂ h
    obtain ⟨η, hη⟩ := QuotientGroup.eq.1 h
    have hη1 : ((η : Lˣ) : L) ^ n = 1 := by
      simpa using congrArg (fun c : Lˣ ↦ (c : L)) ((mem_rootsOfUnity n _).1 η.property)
    have hη2 : ((η : Lˣ) : L) ^ 2 = (ρ (y q₂) / y q₂) / (ρ (y q₁) / y q₁) := by
      simpa [ε, div_eq_inv_mul, mul_comm] using congrArg (fun c : C ↦ ((c : Lˣ) : L)) hη
    rw [Subtype.ext_iff, ← hu q₁, ← hu q₂]
    exact powerClassHom_eq_of_div_eq_sq hfix hinv (hy q₁) (hy q₂) hη1 hη2
  -- The `n`-th roots of unity form a cyclic group, whose squares have index at most two.
  have : Finite H := Finite.of_injective _ hinj
  have h2 : Nat.card H ≤ 2 := by
    refine (Nat.card_le_card_of_injective _ hinj).trans ?_
    rw [← Subgroup.index_eq_card, IsCyclic.index_powMonoidHom_range]
    exact Nat.gcd_le_right _ two_pos
  have h0 : 0 < Nat.card H := Nat.card_pos
  omega

end TauCeti
