/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.LevelAlcove
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import TauCeti.LinearAlgebra.RootSystem.CorootKer
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parabolic

/-!
# The level-`ℓ` alcove of a reductive root datum

Let `P` be a finite, reduced, crystallographic root pairing over a partially ordered domain, with a
base `b`, Weyl vector `ρ`, natural numbers `d_β` and a level `ℓ`, and put
`ℓ_β = ℓ / gcd(ℓ, d_β)` (`TauCeti.rootLevel`). The **level-`ℓ` alcove** is the set `C_ℓ` of all
vectors `λ` of the weight space `M` on which the simple coroots take natural values and which
satisfy `⟨λ + ρ, β^∨⟩ < ℓ_β` for every positive root `β`.

The vectors of `C_ℓ` need not lie in a given weight lattice. For a root datum with weight lattice
`X ⊆ M`, the alcove of dominant weights of `X` is `C_ℓ ∩ X`, and it can be smaller than `C_ℓ`: when
`P` is not semisimple, `C_ℓ` is stable under translation by every vector killed by the coroots, and
when `P` is semisimple, `X` can be smaller than the lattice of all integral weights. The statements
about `C_ℓ ∩ X` below are for an arbitrary subgroup `X` of `M`.

In the quantum group at a root of unity `q`, `ℓ` is the order of `q²` and `d` is a symmetrizer. The
results before the comparison with an irreducible root pairing hold for any `d`, except that
stability under `-w₀` assumes that `-w₀` preserves the levels `ℓ_β`. So they include `d = 1`, where
`ℓ_β = ℓ` for every root.

Neither irreducibility nor semisimplicity is assumed, so this applies to the root datum of a
reductive group such as `GL_n`. The conditions at the positive roots of one simple factor only
involve that factor, so this is the alcove cut out one simple factor at a time. By contrast,
`RootPairing.fundamentalAlcove` bounds the highest root of a pairing, and
`RootPairing.Base.levelAlcove` bounds the coroot of the highest root or of the highest short root.
With several simple factors a single such bound does not suffice in general: for `A₁ × A₁` it leaves
one of the two coordinates unbounded.

For an irreducible root pairing and a symmetrizer `d`, a vector `λ` with natural values on the
simple coroots lies in `C_ℓ` exactly when `λ + ρ` lies in the fundamental alcove of the level-`ℓ`
pairing (`RootPairing.Base.mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove`). This
pairing is defined over a field, so here the coefficients are a linearly ordered field. For an
irreducible root pairing, `C_ℓ` is `RootPairing.Base.levelAlcove` in two cases:
* `d_β` is prime to `ℓ` for every positive root `β`, and the lacing number does not divide `ℓ`
  (`RootPairing.Base.rootLevelAlcove_eq_levelAlcove_of_coprime`). Here `d` need not be a
  symmetrizer.
* The coefficients are a linearly ordered field, `d` is a symmetrizer, every `d_β` divides `ℓ`, and
  `d_θ` is the lacing number for the highest root `θ`
  (`RootPairing.Base.rootLevelAlcove_eq_levelAlcove_of_dvd`).

Write `M^W` for the vectors killed by every coroot (`RootPairing.corootKer`), which vanish exactly
when `P` is semisimple. The alcove is a union of cosets of `M^W`, finitely many of them, and it can
be empty: it is nonempty exactly when it contains `0`, that is when the height of `β^∨` is less
than `ℓ_β` for every positive root `β`. So for a weight lattice `X`, a nonempty `C_ℓ ∩ X` is finite
exactly when `X` contains no nonzero weight killed by every coroot.

## Main definitions

* `RootPairing.Base.rootLevelAlcove`: the level-`ℓ` alcove `C_ℓ`.

## Main results

* `RootPairing.Base.rootLevelAlcove_add_corootKer`: `C_ℓ + M^W = C_ℓ`.
* `RootPairing.Base.finite_image_mkQ_rootLevelAlcove`: **`C_ℓ / M^W` is finite.**
* `RootPairing.Base.finite_rootLevelAlcove_inter`: `C_ℓ ∩ X` is finite when `X ∩ M^W = 0`.
* `RootPairing.Base.finite_rootLevelAlcove_inter_iff`: **a nonempty `C_ℓ ∩ X` is finite exactly
  when `X ∩ M^W = 0`.**
* `RootPairing.Base.zero_mem_rootLevelAlcove_iff`, `RootPairing.Base.nonempty_rootLevelAlcove_iff`:
  when `0` lies in `C_ℓ`, and that `C_ℓ` is empty otherwise.
* `RootPairing.Base.neg_longestElement_smul_mem_rootLevelAlcove_of_opposition`: `C_ℓ` is stable
  under `-w₀` when `-w₀` preserves the levels of the positive roots, and
  `RootPairing.Base.neg_longestElement_smul_mem_rootLevelAlcove`: this holds when the levels are
  invariant under the reflections.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2.
-/

public section

open TauCeti

namespace RootPairing

namespace Base

variable {ι R M N : Type*} [Finite ι] [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [CharZero R] [Invertible (2 : R)]

/-- The **level-`ℓ` alcove** `C_ℓ` of a base, for a root pairing that need not be irreducible: the
vectors `λ` of the weight space `M` on which the simple coroots take natural values and with
`⟨λ + ρ, β^∨⟩ < ℓ_β` for every positive root `β`, where `ρ` is the Weyl vector and
`ℓ_β = ℓ / gcd(ℓ, d_β)`. No weight lattice is chosen: for a weight lattice `X ⊆ M`, the alcove of
dominant weights of `X` is `C_ℓ ∩ X`. -/
def rootLevelAlcove [Preorder R] (b : P.Base) (d : ι → ℕ) (ℓ : ℕ) : Set M :=
  {x | (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
    ∀ j, b.IsPos j → P.coroot' j (x + weylVector P b) < rootLevel d ℓ j}

variable {b : P.Base} {d : ι → ℕ} {ℓ : ℕ} {x z : M}

section Preorder

variable [Preorder R]

/-- Membership in the level-`ℓ` alcove, unfolded. -/
@[simp]
theorem mem_rootLevelAlcove_iff :
    x ∈ b.rootLevelAlcove d ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      ∀ j, b.IsPos j → P.coroot' j (x + weylVector P b) < rootLevel d ℓ j :=
  Iff.rfl

/-- Membership in the alcove depends only on the values of the coroots. -/
private theorem mem_rootLevelAlcove_iff_of_forall_coroot'_eq (x y : M)
    (h : ∀ j, P.coroot' j x = P.coroot' j y) :
    x ∈ b.rootLevelAlcove d ℓ ↔ y ∈ b.rootLevelAlcove d ℓ := by
  simp only [mem_rootLevelAlcove_iff, map_add, h]

/-- **The alcove is stable under translation by `M^W`**: a vector `z` killed by every coroot
changes none of the pairings that define `C_ℓ`. -/
theorem add_mem_rootLevelAlcove_iff (hz : z ∈ P.corootKer) :
    x + z ∈ b.rootLevelAlcove d ℓ ↔ x ∈ b.rootLevelAlcove d ℓ :=
  add_mem_iff_of_mem_corootKer mem_rootLevelAlcove_iff_of_forall_coroot'_eq hz

open Pointwise in
/-- **`C_ℓ + M^W = C_ℓ`**: the alcove is a union of cosets of the vectors killed by every
coroot. -/
@[simp]
theorem rootLevelAlcove_add_corootKer :
    b.rootLevelAlcove d ℓ + (P.corootKer : Set M) = b.rootLevelAlcove d ℓ :=
  add_corootKer_eq_of_forall_mem_iff mem_rootLevelAlcove_iff_of_forall_coroot'_eq

end Preorder

section Ordered

variable [PartialOrder R] [IsStrictOrderedRing R] [IsDomain R] [P.IsCrystallographic]
  [P.IsReduced]

/-- Every simple coroot takes a value below `ℓ_α` on the alcove. -/
theorem coroot'_lt_of_mem_rootLevelAlcove (hx : x ∈ b.rootLevelAlcove d ℓ) {i : ι}
    (hi : i ∈ b.support) : P.coroot' i x < rootLevel d ℓ i := by
  have h := hx.2 i (b.isPos_of_mem_support hi)
  rw [coroot'_add_weylVector P b hi] at h
  exact (lt_add_one _).trans h

/-- **`C_ℓ / M^W` is finite**: an element of `C_ℓ` is determined modulo `M^W` by the values of the
simple coroots, and the value of the coroot of a simple root `α` is a natural number below
`ℓ_α`. -/
theorem finite_image_mkQ_rootLevelAlcove :
    (P.corootKer.mkQ '' b.rootLevelAlcove d ℓ).Finite := by
  refine b.finite_image_mkQ_corootKer (rootLevel d ℓ) fun x hx i hi ↦ ?_
  obtain ⟨n, hn⟩ := hx.1 i hi
  have hlt := coroot'_lt_of_mem_rootLevelAlcove hx hi
  rw [hn] at hlt
  exact ⟨n, by exact_mod_cast hlt, hn⟩

/-- **The alcove is finite in a lattice without central weights**: `C_ℓ ∩ X` is finite if the
lattice `X` contains no nonzero weight killed by every coroot. -/
theorem finite_rootLevelAlcove_inter (X : AddSubgroup M)
    (h : ∀ z ∈ X, z ∈ P.corootKer → z = 0) : (b.rootLevelAlcove d ℓ ∩ X).Finite := by
  refine Set.Finite.of_finite_image
    (finite_image_mkQ_rootLevelAlcove.subset (Set.image_mono Set.inter_subset_left)) ?_
  rintro x ⟨-, hx⟩ y ⟨-, hy⟩ hxy
  exact sub_eq_zero.mp (h _ (sub_mem hx hy) ((Submodule.Quotient.eq _).mp hxy))

/-- **When a nonempty alcove is finite**: for a lattice `X` of weights such that `C_ℓ` contains a
weight of `X`, the set `C_ℓ ∩ X` is finite exactly when `X` contains no nonzero weight killed by
every coroot. For the weight lattice of a reductive group this says that the group is
semisimple. The hypothesis that `C_ℓ ∩ X` is nonempty cannot be dropped: for `GL₃` and `ℓ = 2` the
alcove is empty, although `GL₃` is not semisimple. -/
theorem finite_rootLevelAlcove_inter_iff (X : AddSubgroup M)
    (hne : (b.rootLevelAlcove d ℓ ∩ X).Nonempty) :
    (b.rootLevelAlcove d ℓ ∩ X).Finite ↔ ∀ z ∈ X, z ∈ P.corootKer → z = 0 := by
  refine ⟨fun hfin z hzX hz ↦ ?_, finite_rootLevelAlcove_inter X⟩
  -- `x + n z` lies in `C_ℓ ∩ X` for every natural number `n`.
  obtain ⟨x, hx, hxX⟩ := hne
  by_contra hz0
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have := HasUniqueDiv.of_isTorsionFree R M
  refine (infinite_range_add_nsmul_iff x z).mpr hz0 (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨(add_mem_rootLevelAlcove_iff (nsmul_mem hz n)).mpr hx, add_mem hxX (nsmul_mem hzX n)⟩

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
  exact coroot'_nonneg_of_mem_posRoots P b (mem_dominantChamber_of_forall_exists_natCast hx.1)
    ((mem_posRoots P b j).mpr hj)

end Ordered

section Opposition

variable [Preorder R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The alcove is stable under `-w₀`**, for the longest element `w₀` of the Weyl group, when `-w₀`
preserves the levels of the positive roots: `-w₀` permutes the simple coroots and the positive
coroots. -/
theorem neg_longestElement_smul_mem_rootLevelAlcove_of_opposition
    (hl : ∀ j, b.IsPos j → rootLevel d ℓ (opposition P b j) = rootLevel d ℓ j)
    (hx : x ∈ b.rootLevelAlcove d ℓ) : -(longestElement P b • x) ∈ b.rootLevelAlcove d ℓ := by
  have key (j : ι) : P.coroot' j (-(longestElement P b • x)) = P.coroot' (opposition P b j) x := by
    rw [coroot'_opposition, map_neg]
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hx.1 _ (opposition_mem_support P b hi)
    exact ⟨n, by rw [key, hn]⟩
  · have hρ : P.coroot' j (weylVector P b) = P.coroot' (opposition P b j) (weylVector P b) := by
      rw [coroot'_opposition, longestElement_smul_weylVector, map_neg, neg_neg]
    rw [map_add, key, hρ, ← map_add, ← hl j hj]
    exact hx.2 _ (isPos_opposition hj)

/-- **The alcove is stable under `-w₀`** when the levels `ℓ_β` are invariant under the reflections.
They are for a symmetrizer `d` (`RootPairing.IsSymmetrizer.rootLevel_reflectionPerm`), for a
constant `d`, and when every `d_β` is prime to `ℓ`. -/
theorem neg_longestElement_smul_mem_rootLevelAlcove
    (hl : ∀ i j, rootLevel d ℓ (P.reflectionPerm i j) = rootLevel d ℓ j)
    (hx : x ∈ b.rootLevelAlcove d ℓ) : -(longestElement P b • x) ∈ b.rootLevelAlcove d ℓ := by
  refine neg_longestElement_smul_mem_rootLevelAlcove_of_opposition (fun j _ ↦ ?_) hx
  have h : opposition P b j = P.reflectionPerm (P.weylGroupToPerm (longestElement P b) j)
      (P.weylGroupToPerm (longestElement P b) j) := P.root.injective <| by
    rw [root_opposition, root_reflectionPerm, reflection_apply_self, weylGroup_apply_root]
  rw [h, hl, rootLevel_weylGroupToPerm hl]

end Opposition

section Coprime

variable {ι R M N : Type*} [Fintype ι] [Nonempty ι] [CommRing R] [PartialOrder R]
  [IsStrictOrderedRing R] [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  [Invertible (2 : R)] {d : ι → ℕ} {ℓ : ℕ} {b : P.Base}

/-- For an irreducible root pairing, `C_ℓ` is `RootPairing.Base.levelAlcove` when the lacing number
does not divide `ℓ` and `d_β` is prime to `ℓ` for every positive root `β`. Then `ℓ_β = ℓ`, and the
largest of the pairings `⟨λ + ρ, β^∨⟩` is the one at the highest short root. -/
theorem rootLevelAlcove_eq_levelAlcove_of_coprime (hm : ¬b.lacingNumber ∣ (ℓ : ℤ))
    (h : ∀ j, b.IsPos j → ℓ.Coprime (d j)) : b.rootLevelAlcove d ℓ = b.levelAlcove ℓ := by
  ext x
  rw [mem_rootLevelAlcove_iff, mem_levelAlcove_iff_of_not_dvd hm]
  refine and_congr_right fun hx ↦ ⟨fun H ↦ ?_, fun H j hj ↦ ?_⟩
  · have hs := H _ b.isPos_highestShortRoot
    rwa [rootLevel_of_coprime (h _ b.isPos_highestShortRoot)] at hs
  · rw [rootLevel_of_coprime (h j hj)]
    refine (coroot'_le_coroot'_highestShortRoot (fun i hi ↦ ?_) j).trans_lt H
    exact (coroot'_add_weylVector_pos (mem_dominantChamber_of_forall_exists_natCast hx)
      (b.isPos_of_mem_support hi)).le

end Coprime

section Irreducible

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Nonempty ι] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] [Invertible (2 : K)] {d : ι → ℕ}
  (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ] {b : P.Base}

/-- **For an irreducible root pairing, `C_ℓ` is the set of vectors `λ` with natural values on the
simple coroots such that `λ + ρ` lies in the fundamental alcove of the level-`ℓ` pairing.** -/
theorem mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove [Finite ι] {x : M} :
    x ∈ b.rootLevelAlcove d ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      x + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) := by
  rw [mem_rootLevelAlcove_iff, P.mem_fundamentalAlcove_levelPairing_iff hd ℓ b]
  refine and_congr_right fun hx ↦ forall₂_congr fun j hj ↦ (and_iff_right ?_).symm
  exact coroot'_add_weylVector_pos (mem_dominantChamber_of_forall_exists_natCast hx) hj

variable [Fintype ι]

omit [NeZero ℓ] in
include hd in
/-- For an irreducible root pairing, `C_ℓ` is `RootPairing.Base.levelAlcove` when every `d_β`
divides `ℓ` and `d_θ` is the lacing number, for the highest root `θ`. For `ℓ = 0` both
are empty. -/
theorem rootLevelAlcove_eq_levelAlcove_of_dvd (h : ∀ i, d i ∣ ℓ)
    (hθ : (d b.highestRoot : ℤ) = b.lacingNumber) : b.rootLevelAlcove d ℓ = b.levelAlcove ℓ := by
  ext x
  obtain rfl | hℓ := eq_or_ne ℓ 0
  · -- Both sides ask a positive coroot to be negative on `x + ρ`.
    rw [mem_rootLevelAlcove_iff, mem_levelAlcove_iff_of_dvd (dvd_zero _)]
    refine and_congr_right fun hx ↦ ?_
    have hpos := coroot'_add_weylVector_pos (mem_dominantChamber_of_forall_exists_natCast hx)
      b.isPos_highestRoot
    have hm : (0 : K) ≤ b.lacingNumber := by exact_mod_cast hθ ▸ Int.natCast_nonneg _
    refine iff_of_false (fun H ↦ (H _ b.isPos_highestRoot).not_ge ?_) (not_lt.mpr ?_)
    · simpa [rootLevel_def] using hpos.le
    · simpa using mul_nonneg hm hpos.le
  have : NeZero ℓ := ⟨hℓ⟩
  rw [mem_rootLevelAlcove_iff_add_weylVector_mem_fundamentalAlcove hd,
    mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd hd h hθ]

end Irreducible

end Base

end RootPairing
