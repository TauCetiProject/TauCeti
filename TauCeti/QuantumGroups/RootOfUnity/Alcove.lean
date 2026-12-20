/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualCoxeterNumber
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# The level-`ℓ` alcove of a root system

Let `b` be a base of a finite, reduced, irreducible, crystallographic root pairing `P`, with Weyl
vector `ρ`, highest root `θ`, highest short root `θ_s` and lacing number `m`
(`RootPairing.Base.highestShortRoot`, `RootPairing.Base.lacingNumber`). For a positive integer
`ℓ`, the **level-`ℓ` alcove** is the set `C_ℓ` of dominant integral weights `λ` with

* `m ⟨λ + ρ, θ^∨⟩ < ℓ`, when `m` divides `ℓ`;
* `⟨λ + ρ, θ_s^∨⟩ < ℓ`, when `m` does not divide `ℓ`.

When `q` is a root of unity in a field of characteristic zero and `ℓ` is the order of `q²`, the
weights in `C_ℓ` are, provided `0 ∈ C_ℓ`, the highest weights of the simple objects of the
semisimplified category of tilting modules over the quantum group `U_q(𝔤)` (Sawin, Theorem 2).
The conditions above are the explicit form of the condition that `λ + ρ` lie in the open
fundamental alcove of the affine Weyl group `W_ℓ`. That identification is proved in
`TauCeti.QuantumGroups.RootOfUnity.LevelAlcove`, phrased with the fundamental alcove of the
level-`ℓ` pairing `P_ℓ` of a symmetrizer `d`: when `m ∤ ℓ` and every `d_β` is prime to `ℓ`
(`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime`), and when
every `d_β` divides `ℓ` and `d_θ = m`, so that `m ∣ ℓ`
(`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd`). The two cases
reflect the structure of `W_ℓ`: its translation lattice is `ℓ` times the root lattice when `m ∤ ℓ`
and `ℓ` times the coroot lattice, through the normalized invariant form, when `m ∣ ℓ` (Sawin,
Lemma 1). For instance,
for `𝔰𝔩₂` the alcove `C_ℓ` consists of the multiples `nϖ` of the fundamental weight with
`0 ≤ n ≤ ℓ - 2`.

The alcove only depends on the pairings of a weight with the coroots, so it is defined here for a
single simple factor and for all weights of `M`; the alcove of a weight lattice `X` with
`ℤΦ ⊆ X` is its intersection with `X`.

## Main definitions

* `RootPairing.Base.levelAlcove`: the level-`ℓ` alcove `C_ℓ`.

## Main results

* `RootPairing.Base.levelAlcove_eq_setOf_coroot'_highestRoot_le`: **the alcove at integer
  level**: if `ℓ = m (k + h^∨)`, then `C_ℓ` is the set of dominant integral weights `λ` with
  `⟨λ, θ^∨⟩ ≤ k`, the level-`k` integrable highest weights of the affine Lie algebra.
* `RootPairing.Base.zero_mem_levelAlcove_iff`: **`0` lies in `C_ℓ` exactly when Sawin's bound
  holds**, in the form `ℓ ≥ m h^∨` when `m ∣ ℓ` and `ℓ ≥ h` when `m ∤ ℓ`, where `h^∨` is the dual
  Coxeter number and `h - 1 = ⟨ρ, θ_s^∨⟩` is the height of `θ_s^∨`. Sawin states the second
  condition as `ℓ > h`, which is equivalent because `m` divides `h` in every type with `m > 1`.
* `RootPairing.Base.levelAlcove_eq_of_support_eq_singleton`: in semisimple rank one, `C_ℓ` is the
  set of weights `λ` with `⟨λ, α^∨⟩ ∈ {0, …, ℓ - 2}`.
* `RootPairing.Base.neg_longestElement_smul_mem_levelAlcove`: **`C_ℓ` is stable under `-w₀`**,
  which on the simple objects of the semisimplified category is taking duals.
* `RootPairing.Base.levelAlcove_add_corootKer`: **`C_ℓ + X^W = C_ℓ`**, for the weights `X^W`
  killed by every coroot.
* `RootPairing.Base.finite_image_mkQ_levelAlcove`: **`C_ℓ / X^W` is finite**.
* `RootPairing.Base.finite_levelAlcove_iff`: **a nonempty `C_ℓ` is finite exactly in the semisimple
  case** `X^W = 0`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006): the alcove `C_ℓ`, Lemma 1 (the affine Weyl group) and Theorem 2 (the bound).
* V. G. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Cambridge University Press (1990),
  Chapter 12 (the dominant integral weights of level `k`).
-/

public section

namespace RootPairing.Base

open TauCeti

variable {ι R M N : Type*} [Fintype ι] [Nonempty ι] [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [CharZero R] [P.IsCrystallographic]
  [Invertible (2 : R)] (b : P.Base)

section Definition

variable [Preorder R]

/-- The **level-`ℓ` alcove** `C_ℓ` of a base: the dominant integral weights `λ` with
`m ⟨λ + ρ, θ^∨⟩ < ℓ` if the lacing number `m` divides `ℓ`, and with `⟨λ + ρ, θ_s^∨⟩ < ℓ`
otherwise, where `ρ` is the Weyl vector, `θ` the highest root and `θ_s` the highest short root.
This is the explicit form of the condition that `λ + ρ` lie in the open fundamental alcove of the
affine Weyl group at level `ℓ`; see
`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime` and
`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd`. -/
def levelAlcove (ℓ : ℕ) : Set M :=
  {x | (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
    if b.lacingNumber ∣ (ℓ : ℤ) then
      (b.lacingNumber : R) * P.coroot' b.highestRoot (x + weylVector P b) < ℓ
    else P.coroot' b.highestShortRoot (x + weylVector P b) < ℓ}

variable {b}

/-- Membership in the level-`ℓ` alcove, unfolded. -/
@[simp]
theorem mem_levelAlcove_iff {ℓ : ℕ} {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      if b.lacingNumber ∣ (ℓ : ℤ) then
        (b.lacingNumber : R) * P.coroot' b.highestRoot (x + weylVector P b) < ℓ
      else P.coroot' b.highestShortRoot (x + weylVector P b) < ℓ :=
  Iff.rfl

/-- **Membership in the alcove when the lacing number divides the level**: the dominant integral
weights `λ` with `m ⟨λ + ρ, θ^∨⟩ < ℓ`. -/
theorem mem_levelAlcove_iff_of_dvd {ℓ : ℕ} (h : b.lacingNumber ∣ (ℓ : ℤ)) {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      (b.lacingNumber : R) * P.coroot' b.highestRoot (x + weylVector P b) < ℓ := by
  rw [mem_levelAlcove_iff, ite_eq_left h]

/-- **Membership in the alcove when the lacing number does not divide the level**: the dominant
integral weights `λ` with `⟨λ + ρ, θ_s^∨⟩ < ℓ`. -/
theorem mem_levelAlcove_iff_of_not_dvd {ℓ : ℕ} (h : ¬b.lacingNumber ∣ (ℓ : ℤ)) {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      P.coroot' b.highestShortRoot (x + weylVector P b) < ℓ := by
  rw [mem_levelAlcove_iff, ite_eq_right h]

end Definition

section Translation

variable [Preorder R] {b}

open Pointwise in
/-- **The alcove is stable under translation by `X^W`**: a weight `z` killed by every coroot
changes none of the pairings that define `C_ℓ`, so `λ + z ∈ C_ℓ` exactly when `λ ∈ C_ℓ`. -/
theorem add_mem_levelAlcove_iff {ℓ : ℕ} {x z : M} (hz : z ∈ P.corootKer) :
    x + z ∈ b.levelAlcove ℓ ↔ x ∈ b.levelAlcove ℓ := by
  have h0 (j : ι) : P.coroot' j (x + z) = P.coroot' j x := by
    rw [map_add, mem_corootKer.mp hz j, add_zero]
  have h (j : ι) (y : M) : P.coroot' j (x + z + y) = P.coroot' j (x + y) := by
    rw [add_right_comm, map_add (P.coroot' j) (x + y), mem_corootKer.mp hz j, add_zero]
  simp only [mem_levelAlcove_iff, h0, h]

open Pointwise in
/-- **`C_ℓ + X^W = C_ℓ`**: the alcove is a union of cosets of the weights killed by every
coroot. -/
theorem levelAlcove_add_corootKer (ℓ : ℕ) :
    b.levelAlcove ℓ + (P.corootKer : Set M) = b.levelAlcove ℓ := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, hx, 0, zero_mem _, add_zero x⟩⟩
  rintro ⟨y, hy, z, hz, rfl⟩
  exact (add_mem_levelAlcove_iff hz).mpr hy

end Translation

section Opposition

variable [Preorder R] [IsDomain R] [P.IsReduced] [P.IsIrreducible]

/-- **The alcove is stable under `-w₀`**, for the longest element `w₀` of the Weyl group: `-w₀`
permutes the simple coroots and fixes the coroots of `θ` and of `θ_s`. On the simple objects of
the semisimplified category of tilting modules, `λ ↦ -w₀ λ` is taking duals. -/
theorem neg_longestElement_smul_mem_levelAlcove {ℓ : ℕ} {x : M} (hx : x ∈ b.levelAlcove ℓ) :
    -(longestElement P b • x) ∈ b.levelAlcove ℓ := by
  -- `⟨-w₀ x, α^∨⟩ = ⟨x, (-w₀ α)^∨⟩`, so a coroot fixed by the opposition involution takes the
  -- same value on `x` and on `-w₀ x`.
  have hfix : ∀ j, opposition P b j = j →
      P.coroot' j (-(longestElement P b • x) + weylVector P b) =
        P.coroot' j (x + weylVector P b) := fun j hj ↦ by
    rw [map_add, map_add, map_neg, ← coroot'_opposition, hj]
  rw [mem_levelAlcove_iff] at hx ⊢
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hx.1 _ (opposition_mem_support P b hi)
    exact ⟨n, by rw [map_neg, ← coroot'_opposition, hn]⟩
  · rw [hfix _ (opposition_highestRoot P b), hfix _ (opposition_highestShortRoot P b)]
    exact hx.2

end Opposition

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsReduced] [P.IsIrreducible]

/-- **The alcove at integer level**: if `ℓ = m (k + h^∨)` for the lacing number `m` and the dual
Coxeter number `h^∨`, the level-`ℓ` alcove consists of the dominant integral weights `λ` with
`⟨λ, θ^∨⟩ ≤ k`. These are the highest weights of the integrable modules of level `k` over the
affine Lie algebra. -/
theorem levelAlcove_eq_setOf_coroot'_highestRoot_le {ℓ k : ℕ}
    (hℓ : (ℓ : ℤ) = b.lacingNumber * (k + b.dualCoxeterNumber)) :
    b.levelAlcove ℓ = {x | (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      P.coroot' b.highestRoot x ≤ k} := by
  have := P.flip_isReduced
  have hm := b.lacingNumber_pos
  ext x
  rw [mem_levelAlcove_iff_of_dvd (Dvd.intro _ hℓ.symm), Set.mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  -- `⟨λ + ρ, θ^∨⟩` is a positive integer `n + 1`, since `λ + ρ` is strictly dominant integral.
  obtain ⟨n, hn⟩ := exists_coroot'_eq_natCast_add_one_of_mem_posRoots (x := x + weylVector P b)
    (fun i hi ↦ by
      obtain ⟨n, hn⟩ := hx i hi
      exact ⟨n, by rw [coroot'_add_weylVector P b hi, hn]⟩)
    ((mem_posRoots P b _).mpr b.isPos_highestRoot)
  have hθ : P.coroot' b.highestRoot x = n + 2 - b.dualCoxeterNumber := by
    have h := b.coroot'_highestRoot_weylVector
    rw [map_add, h] at hn
    linear_combination hn
  have hℓR : (ℓ : R) = b.lacingNumber * (k + b.dualCoxeterNumber) := by exact_mod_cast hℓ
  have key : b.lacingNumber * ((n : ℤ) + 1) < b.lacingNumber * (k + b.dualCoxeterNumber) ↔
      (n : ℤ) + 2 - b.dualCoxeterNumber ≤ k := by
    rw [mul_lt_mul_iff_of_pos_left hm]
    omega
  rw [hn, hθ, hℓR]
  exact_mod_cast key

/-- **`0` lies in the alcove exactly when Sawin's bound holds**: `ℓ ≥ m h^∨` when the lacing
number `m` divides `ℓ`, and `ℓ ≥ h` when it does not, where `h^∨` is the dual Coxeter number and
`h = ⟨ρ, θ_s^∨⟩ + 1` is one more than the height of the coroot of the highest short root, the
Coxeter number. -/
theorem zero_mem_levelAlcove_iff {ℓ : ℕ} :
    (0 : M) ∈ b.levelAlcove ℓ ↔
      (b.lacingNumber ∣ (ℓ : ℤ) ∧ b.lacingNumber * b.dualCoxeterNumber ≤ ℓ) ∨
        (¬b.lacingNumber ∣ (ℓ : ℤ) ∧ b.flip.height b.highestShortRoot + 1 ≤ ℓ) := by
  have h0 : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (0 : M) = n := fun _ _ ↦ ⟨0, by simp⟩
  by_cases hd : b.lacingNumber ∣ (ℓ : ℤ)
  · rw [mem_levelAlcove_iff_of_dvd hd, zero_add, b.coroot'_highestRoot_weylVector,
      or_iff_left fun h ↦ h.1 hd, and_iff_right hd, and_iff_right h0]
    obtain ⟨t, ht⟩ := hd
    have hm := b.lacingNumber_pos
    have key : b.lacingNumber * (b.dualCoxeterNumber - 1) < ℓ ↔
        b.lacingNumber * b.dualCoxeterNumber ≤ ℓ := by
      rw [ht, mul_lt_mul_iff_of_pos_left hm, mul_le_mul_iff_of_pos_left hm]
      omega
    exact_mod_cast key
  · rw [mem_levelAlcove_iff_of_not_dvd hd, zero_add, coroot'_weylVector_eq_height_flip,
      or_iff_right fun h ↦ hd h.1, and_iff_right hd, and_iff_right h0]
    have key : b.flip.height b.highestShortRoot < ℓ ↔ b.flip.height b.highestShortRoot + 1 ≤ ℓ :=
      Int.lt_iff_add_one_le
    exact_mod_cast key

variable {b} in
/-- **The simple coroots are bounded on the alcove**: every simple coroot takes a value below `ℓ`
at a weight of `C_ℓ`, since `⟨λ, αᵢ^∨⟩ < ⟨λ + ρ, αᵢ^∨⟩` and the latter is at most
`⟨λ + ρ, θ^∨⟩` and at most `⟨λ + ρ, θ_s^∨⟩`. -/
theorem coroot'_lt_of_mem_levelAlcove {ℓ : ℕ} {x : M} (hx : x ∈ b.levelAlcove ℓ) {i : ι}
    (hi : i ∈ b.support) : P.coroot' i x < ℓ := by
  rw [mem_levelAlcove_iff] at hx
  have hdom : ∀ j ∈ b.support, 0 ≤ P.coroot' j (x + weylVector P b) := fun j hj ↦ by
    obtain ⟨n, hn⟩ := hx.1 j hj
    rw [coroot'_add_weylVector P b hj, hn]
    positivity
  have hρ : P.coroot' i x < P.coroot' i (x + weylVector P b) := by
    rw [coroot'_add_weylVector P b hi]
    exact lt_add_one _
  split_ifs at hx with hm
  · have hθ := coroot'_le_coroot'_highestRoot hdom hi
    have h1 : (1 : R) ≤ b.lacingNumber := by exact_mod_cast b.one_le_lacingNumber
    calc P.coroot' i x < P.coroot' b.highestRoot (x + weylVector P b) := hρ.trans_le hθ
      _ ≤ b.lacingNumber * P.coroot' b.highestRoot (x + weylVector P b) :=
        le_mul_of_one_le_left ((hdom i hi).trans hθ) h1
      _ < ℓ := hx.2
  · exact hρ.trans_le (coroot'_le_coroot'_highestShortRoot hdom i) |>.trans hx.2

/-- **`C_ℓ / X^W` is finite**: the alcove has finitely many images modulo the weights killed by
every coroot. Such an image is determined by the values of the simple coroots, which are natural
numbers below `ℓ` on `C_ℓ`. -/
theorem finite_image_mkQ_levelAlcove (ℓ : ℕ) :
    (P.corootKer.mkQ '' b.levelAlcove ℓ).Finite := by
  -- `L` records the values of the simple coroots, and its kernel is `P.corootKer`.
  let L : M →ₗ[R] b.support → R := LinearMap.pi fun i ↦ P.coroot' i
  have hker : LinearMap.ker L = P.corootKer := by
    ext x
    simp only [LinearMap.mem_ker, mem_corootKer, L, funext_iff, LinearMap.pi_apply,
      Pi.zero_apply, Subtype.forall]
    exact ⟨P.coroot'_eq_zero_of_forall_mem_support b, fun h i _ ↦ h i⟩
  have hinj : Function.Injective (P.corootKer.liftQ L hker.ge) :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (Set.Finite.pi' fun _ ↦ (Set.finite_Iio ℓ).image ((↑) : ℕ → R)).subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
  obtain ⟨n, hn⟩ := (mem_levelAlcove_iff.mp hx).1 i i.property
  have hlt := coroot'_lt_of_mem_levelAlcove hx i.property
  rw [hn] at hlt
  exact ⟨n, by exact_mod_cast hlt, by simp [L, hn]⟩

/-- **In the semisimple case the alcove is finite**: when no nonzero weight is killed by every
coroot, `C_ℓ` is finite. -/
theorem finite_levelAlcove_of_corootKer_eq_bot (h : P.corootKer = ⊥) (ℓ : ℕ) :
    (b.levelAlcove ℓ).Finite :=
  (b.finite_image_mkQ_levelAlcove ℓ).of_finite_image
    (LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ, h])).injOn

/-- **A nonempty alcove is finite exactly in the semisimple case**: if a nonzero weight `z` is
killed by every coroot, the alcove contains `λ + n z` for every `λ ∈ C_ℓ` and every `n`, and these
are distinct since `M` is dual to `N`, so a nonempty `C_ℓ` is infinite. -/
theorem finite_levelAlcove_iff {ℓ : ℕ} (hne : (b.levelAlcove ℓ).Nonempty) :
    (b.levelAlcove ℓ).Finite ↔ P.corootKer = ⊥ := by
  refine ⟨fun hfin ↦ ?_, fun h ↦ b.finite_levelAlcove_of_corootKer_eq_bot h ℓ⟩
  by_contra hne'
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
  obtain ⟨x, hx⟩ := hne
  -- `z` pairs nontrivially with some `y`, which separates the multiples of `z`.
  obtain ⟨y, hy⟩ : ∃ y, P.toLinearMap z y ≠ 0 := by
    by_contra! H
    exact hz0 ((LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
      (by ext y; simpa using H y))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ x + n • z) (fun m n hmn ↦ ?_)
    (fun n ↦ (add_mem_levelAlcove_iff (nsmul_mem hz n)).mpr hx) hfin
  have h := congrArg (fun v ↦ P.toLinearMap v y) (add_left_cancel hmn)
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ hy h

omit [P.IsIrreducible] in
/-- **The alcove in semisimple rank one**: when the base has a single simple root `α`, the
level-`ℓ` alcove consists of the weights `λ` with `⟨λ, α^∨⟩` a natural number `n ≤ ℓ - 2`. For
`SL₂` these are the multiples `nϖ` of the fundamental weight with `0 ≤ n ≤ ℓ - 2`, and for `PGL₂`
the even ones among them. -/
theorem levelAlcove_eq_of_support_eq_singleton {i : ι} (h : b.support = {i}) (ℓ : ℕ) :
    b.levelAlcove ℓ = {x | ∃ n : ℕ, P.coroot' i x = n ∧ n + 2 ≤ ℓ} := by
  have hm := lacingNumber_eq_one_of_support_eq_singleton h
  have hi : i ∈ b.support := h ▸ Finset.mem_singleton_self i
  ext x
  rw [mem_levelAlcove_iff_of_dvd (hm ▸ one_dvd _), hm, highestRoot_eq_of_support_eq_singleton h,
    coroot'_add_weylVector P b hi, h, Set.mem_ofPred_eq, Int.cast_one, one_mul]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨⟨n, hn⟩, hlt⟩
    exact ⟨n, hn, by rw [hn] at hlt; exact_mod_cast hlt⟩
  · rintro ⟨n, hn, hle⟩
    exact ⟨⟨n, hn⟩, by rw [hn]; exact_mod_cast hle⟩

end RootPairing.Base
