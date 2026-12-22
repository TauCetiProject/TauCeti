/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.LevelAlcove
import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parabolic

/-!
# The level-`ℓ` alcove of a reductive root datum

Let `P` be a finite, reduced, crystallographic root pairing over an ordered field, with a base `b`,
Weyl vector `ρ`, a symmetrizer `d` and a level `ℓ > 0`, and put `ℓ_β = ℓ / gcd(ℓ, d_β)`
(`TauCeti.rootLevel`). The **level-`ℓ` alcove** is the set `C_ℓ` of dominant integral weights `λ`
with `⟨λ + ρ, β^∨⟩ < ℓ_β` for every positive root `β`.

Neither irreducibility nor semisimplicity is assumed, so this applies to the root datum of a
reductive group such as `GL_n`. The conditions at the positive roots of one simple factor only
involve that factor, so this is the alcove cut out one simple factor at a time. The definitions
`RootPairing.fundamentalAlcove` and `RootPairing.Base.levelAlcove` instead bound the coroot of a
single highest root, which describes the alcove only for an irreducible root pairing. There the
three agree (`RootPairing.Base.mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove`,
`RootPairing.Base.rootLevelAlcove_eq_levelAlcove_of_coprime`,
`RootPairing.Base.rootLevelAlcove_eq_levelAlcove_of_dvd`).

Write `X^W` for the weights killed by every coroot (`RootPairing.corootKer`), which vanish exactly
when `P` is semisimple. The alcove is a union of cosets of `X^W`, finitely many of them, and it can
be empty: it is nonempty exactly when it contains `0`, that is when the height of `β^∨` is less
than `ℓ_β` for every positive root `β`. So for a weight lattice `X`, a nonempty `C_ℓ ∩ X` is finite
exactly when `X` contains no nonzero weight killed by every coroot.

## Main definitions

* `RootPairing.Base.rootLevelAlcove`: the level-`ℓ` alcove `C_ℓ`.

## Main results

* `RootPairing.Base.rootLevelAlcove_add_corootKer`: `C_ℓ + X^W = C_ℓ`.
* `RootPairing.Base.finite_image_mkQ_rootLevelAlcove`: **`C_ℓ / X^W` is finite.**
* `RootPairing.Base.finite_rootLevelAlcove_inter_iff`: **a nonempty `C_ℓ ∩ X` is finite exactly
  when `X ∩ X^W = 0`.**
* `RootPairing.Base.zero_mem_rootLevelAlcove_iff`, `RootPairing.Base.nonempty_rootLevelAlcove_iff`:
  when `0` lies in `C_ℓ`, and that `C_ℓ` is empty otherwise.
* `RootPairing.Base.neg_longestElement_smul_mem_rootLevelAlcove`: `C_ℓ` is stable under `-w₀`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2.
-/

public section

open TauCeti

namespace RootPairing

/-- `ℓ_β` is constant on the orbits of the Weyl group. -/
theorem IsSymmetrizer.rootLevel_weylGroupToPerm {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsCrystallographic] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) (w : P.weylGroup) (j : ι) :
    rootLevel d ℓ (P.weylGroupToPerm w j) = rootLevel d ℓ j := by
  obtain ⟨w, hw⟩ := w
  induction hw using weylGroup.induction generalizing j with
  | mem i => exact hd.rootLevel_reflectionPerm ℓ i j
  | one => rw [show (⟨1, _⟩ : P.weylGroup) = 1 from rfl, map_one, Equiv.Perm.one_apply]
  | mul u v hu hv ihu ihv =>
    rw [show (⟨u * v, _⟩ : P.weylGroup) = ⟨u, hu⟩ * ⟨v, hv⟩ from rfl, map_mul,
      Equiv.Perm.mul_apply, ihu, ihv]

namespace Base

variable {ι R M N : Type*} [Finite ι] [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [CharZero R] [Invertible (2 : R)]

/-- The **level-`ℓ` alcove** `C_ℓ` of a base, for a root pairing that need not be irreducible: the
dominant integral weights `λ` with `⟨λ + ρ, β^∨⟩ < ℓ_β` for every positive root `β`, where `ρ` is
the Weyl vector and `ℓ_β = ℓ / gcd(ℓ, d_β)`. -/
def rootLevelAlcove [Preorder R] (b : P.Base) (d : ι → ℕ) (ℓ : ℕ) : Set M :=
  {x | (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
    ∀ j, b.IsPos j → P.coroot' j (x + weylVector P b) < rootLevel d ℓ j}

variable {b : P.Base} {d : ι → ℕ} {ℓ : ℕ} {x z : M}

section Preorder

variable [Preorder R]

/-- Membership in the level-`ℓ` alcove, unfolded. -/
theorem mem_rootLevelAlcove_iff :
    x ∈ b.rootLevelAlcove d ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      ∀ j, b.IsPos j → P.coroot' j (x + weylVector P b) < rootLevel d ℓ j :=
  Iff.rfl

/-- **The alcove is stable under translation by `X^W`**: a weight `z` killed by every coroot
changes none of the pairings that define `C_ℓ`. -/
theorem add_mem_rootLevelAlcove_iff (hz : z ∈ P.corootKer) :
    x + z ∈ b.rootLevelAlcove d ℓ ↔ x ∈ b.rootLevelAlcove d ℓ := by
  have h (j : ι) : P.coroot' j (x + z) = P.coroot' j x := by
    rw [map_add, mem_corootKer.mp hz j, add_zero]
  simp only [mem_rootLevelAlcove_iff, map_add _ _ (weylVector P b), h]

open Pointwise in
/-- **`C_ℓ + X^W = C_ℓ`**: the alcove is a union of cosets of the weights killed by every
coroot. -/
theorem rootLevelAlcove_add_corootKer :
    b.rootLevelAlcove d ℓ + (P.corootKer : Set M) = b.rootLevelAlcove d ℓ := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, hx, 0, zero_mem _, add_zero x⟩⟩
  rintro ⟨y, hy, z, hz, rfl⟩
  exact (add_mem_rootLevelAlcove_iff hz).mpr hy

end Preorder

section Ordered

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced]

/-- Every simple coroot takes a value below `ℓ_α` at a weight of the alcove. -/
theorem coroot'_lt_of_mem_rootLevelAlcove (hx : x ∈ b.rootLevelAlcove d ℓ) {i : ι}
    (hi : i ∈ b.support) : P.coroot' i x < rootLevel d ℓ i := by
  have h := hx.2 i (b.isPos_of_mem_support hi)
  rw [coroot'_add_weylVector P b hi] at h
  exact (lt_add_one _).trans h

/-- **`C_ℓ / X^W` is finite**: a weight of `C_ℓ` is determined modulo `X^W` by the values of the
simple coroots, and the value of the coroot of a simple root `α` is a natural number below
`ℓ_α`. -/
theorem finite_image_mkQ_rootLevelAlcove :
    (P.corootKer.mkQ '' b.rootLevelAlcove d ℓ).Finite := by
  -- `L` records the values of the simple coroots; its kernel is `X^W`.
  let L : M →ₗ[R] b.support → R := LinearMap.pi fun i ↦ P.coroot' i
  have hL : P.corootKer = LinearMap.ker L := by
    rw [← b.iInf_ker_coroot'_support_eq_corootKer]
    ext x
    simp [L, funext_iff]
  refine Set.Finite.of_finite_image (f := P.corootKer.liftQ L hL.le) ?_
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hL.ge)).injOn
  refine (Set.Finite.pi' fun i : b.support ↦
    (Set.finite_Iio (rootLevel d ℓ i)).image ((↑) : ℕ → R)).subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
  obtain ⟨n, hn⟩ := hx.1 i i.property
  have hlt := coroot'_lt_of_mem_rootLevelAlcove hx i.property
  rw [hn] at hlt
  exact ⟨n, by exact_mod_cast hlt, by simp [L, hn]⟩

/-- **When a nonempty alcove is finite**: for a lattice `X` of weights such that `C_ℓ` contains a
weight of `X`, the set `C_ℓ ∩ X` is finite exactly when `X` contains no nonzero weight killed by
every coroot. For the weight lattice of a reductive group this says that the group is
semisimple. The hypothesis that `C_ℓ ∩ X` is nonempty cannot be dropped: for `GL_n` and `ℓ < n` the
alcove is empty. -/
theorem finite_rootLevelAlcove_inter_iff (X : AddSubgroup M)
    (hne : (b.rootLevelAlcove d ℓ ∩ X).Nonempty) :
    (b.rootLevelAlcove d ℓ ∩ X).Finite ↔ ∀ z ∈ X, z ∈ P.corootKer → z = 0 := by
  refine ⟨fun hfin z hzX hz ↦ ?_, fun h ↦ ?_⟩
  · -- `x + n z` lies in `C_ℓ ∩ X` for every natural number `n`.
    obtain ⟨x, hx, hxX⟩ := hne
    by_contra hz0
    refine Set.infinite_range_of_injective (f := fun n : ℕ ↦ x + n • z) (fun m n hmn ↦ ?_)
      (hfin.subset ?_)
    · have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
      have h : (m : R) • z = (n : R) • z := by simpa [Nat.cast_smul_eq_nsmul] using hmn
      exact Nat.cast_injective (smul_left_injective R hz0 h)
    · rintro _ ⟨n, rfl⟩
      exact ⟨(add_mem_rootLevelAlcove_iff (nsmul_mem hz n)).mpr hx, add_mem hxX (nsmul_mem hzX n)⟩
  · refine Set.Finite.of_finite_image
      (finite_image_mkQ_rootLevelAlcove.subset (Set.image_mono Set.inter_subset_left)) ?_
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩ hxy
    exact sub_eq_zero.mp (h _ (sub_mem hx hy) ((Submodule.Quotient.eq _).mp hxy))

/-- **`0` lies in the alcove exactly when the height of `β^∨` is less than `ℓ_β`** for every
positive root `β`. -/
theorem zero_mem_rootLevelAlcove_iff :
    (0 : M) ∈ b.rootLevelAlcove d ℓ ↔ ∀ j, b.IsPos j → b.flip.height j < rootLevel d ℓ j := by
  rw [mem_rootLevelAlcove_iff, and_iff_right fun _ _ ↦ ⟨0, by simp⟩, zero_add]
  refine forall₂_congr fun j _ ↦ ?_
  have := P.flip_isReduced
  rw [coroot'_weylVector_eq_height_flip]
  exact_mod_cast Iff.rfl

/-- **The alcove is empty unless it contains `0`**: at a dominant weight `λ` the pairing
`⟨λ + ρ, β^∨⟩` is at least `⟨ρ, β^∨⟩`, for every positive root `β`. -/
theorem nonempty_rootLevelAlcove_iff :
    (b.rootLevelAlcove d ℓ).Nonempty ↔ (0 : M) ∈ b.rootLevelAlcove d ℓ := by
  have := P.flip_isReduced
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨fun _ _ ↦ ⟨0, by simp⟩, fun j hj ↦ lt_of_le_of_lt ?_ (hx.2 j hj)⟩,
    fun h ↦ ⟨0, h⟩⟩
  rw [zero_add, map_add, le_add_iff_nonneg_left]
  refine coroot'_nonneg_of_mem_posRoots P b ((mem_dominantChamber P b x).mpr fun i hi ↦ ?_)
    ((mem_posRoots P b j).mpr hj)
  obtain ⟨n, hn⟩ := hx.1 i hi
  exact hn ▸ n.cast_nonneg

/-- **The alcove is stable under `-w₀`**, for the longest element `w₀` of the Weyl group: `-w₀`
permutes the simple coroots and the positive coroots, and preserves `ℓ_β`. -/
theorem neg_longestElement_smul_mem_rootLevelAlcove (hd : P.IsSymmetrizer d)
    (hx : x ∈ b.rootLevelAlcove d ℓ) :
    -(longestElement P b • x) ∈ b.rootLevelAlcove d ℓ := by
  have key (j : ι) : P.coroot' j (-(longestElement P b • x)) = P.coroot' (opposition P b j) x := by
    rw [coroot'_opposition, map_neg]
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hx.1 _ (opposition_mem_support P b hi)
    exact ⟨n, by rw [key, hn]⟩
  · have hρ : P.coroot' j (weylVector P b) = P.coroot' (opposition P b j) (weylVector P b) := by
      rw [coroot'_opposition, longestElement_smul_weylVector, map_neg, neg_neg]
    have hl : rootLevel d ℓ (opposition P b j) = rootLevel d ℓ j := by
      have h : opposition P b j = P.reflectionPerm (P.weylGroupToPerm (longestElement P b) j)
          (P.weylGroupToPerm (longestElement P b) j) := P.root.injective <| by
        rw [root_opposition, root_reflectionPerm, reflection_apply_self, weylGroup_apply_root]
      rw [h, hd.rootLevel_reflectionPerm, hd.rootLevel_weylGroupToPerm]
    rw [map_add, key, hρ, ← map_add, ← hl]
    exact hx.2 _ (isPos_opposition hj)

end Ordered

section Irreducible

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Nonempty ι] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Invertible (2 : K)] {d : ι → ℕ}
  (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ] {b : P.Base}

/-- **For an irreducible root pairing, `C_ℓ` is the set of dominant integral weights `λ` such that
`λ + ρ` lies in the fundamental alcove of the level-`ℓ` pairing.** -/
theorem mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove [Finite ι] {x : M} :
    x ∈ b.rootLevelAlcove d ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      x + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
  rw [mem_rootLevelAlcove_iff, P.mem_fundamentalAlcove_levelPairing_iff hd ℓ b]
  refine and_congr_right fun hx ↦ forall₂_congr fun j hj ↦ (and_iff_right ?_).symm
  refine coroot'_pos_of_mem_posRoots P b (add_weylVector_mem_openDominantChamber P b
    ((mem_dominantChamber P b x).mpr fun i hi ↦ ?_)) ((mem_posRoots P b j).mpr hj)
  obtain ⟨n, hn⟩ := hx i hi
  exact hn ▸ n.cast_nonneg

variable [Fintype ι]

include hd in
/-- For an irreducible root pairing, `C_ℓ` is `RootPairing.Base.levelAlcove` when the lacing number
does not divide `ℓ` and every `d_β` is prime to `ℓ`. -/
theorem rootLevelAlcove_eq_levelAlcove_of_coprime (hm : ¬b.lacingNumber ∣ (ℓ : ℤ))
    (h : ∀ i, ℓ.Coprime (d i)) : b.rootLevelAlcove d ℓ = b.levelAlcove ℓ := by
  ext x
  rw [mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove hd,
    mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime hd hm h]

include hd in
/-- For an irreducible root pairing, `C_ℓ` is `RootPairing.Base.levelAlcove` when every `d_β`
divides `ℓ` and `d_θ` is the lacing number, for the highest root `θ`. -/
theorem rootLevelAlcove_eq_levelAlcove_of_dvd (h : ∀ i, d i ∣ ℓ)
    (hθ : (d b.highestRoot : ℤ) = b.lacingNumber) : b.rootLevelAlcove d ℓ = b.levelAlcove ℓ := by
  ext x
  rw [mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove hd,
    mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd hd h hθ]

end Irreducible

end Base

end RootPairing
