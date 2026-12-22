/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Induction on dominant weights by adding fundamental weights

Let `P` be a reduced root datum with base `b` and weight lattice `M`. Write `μ ≤_ℚ λ` when some
positive multiple of `λ - μ` is a sum of simple roots (`RootPairing.Base.RatLE`); this is the
partial order for which `λ - μ` is a combination of simple roots with nonnegative rational
coefficients.

For a dominant weight `x` the sum of `x - w x` over the Weyl group `W` is a sum of simple roots, and
`∑_w w x` pairs to `0` with every coroot
(`RootPairing.sum_weylGroup_smul_mem_corootKer`). So if only `0` pairs to `0` with every
coroot, that is if `P` is semisimple, then `|W| x` is a sum of simple roots
(`RootPairing.card_nsmul_mem_posRootCone_of_mem_dominantChamber`), and `0 ≤_ℚ x`.

If moreover `M` contains the fundamental weights `ωᵢ`, every dominant weight `x ≠ 0` has the form
`y + ωᵢ` with `y` dominant and `y <_ℚ x` (`RootPairing.Base.exists_sub_mem_dominantChamber`). As
`≤_ℚ` is well founded on the dominant weights, this gives an induction principle
(`RootPairing.Base.dominantChamber_induction`): a property holds for every dominant weight if it
holds for `0`, and if it holds for `x + ωᵢ` whenever `x` is dominant and it holds for every dominant
weight `y <_ℚ x + ωᵢ`, in particular for `x`.

## References

* H. H. Andersen, C. Stroppel, D. Tubbenhauer, *Cellular structures using `U_q`-tilting modules*,
  Pacific J. Math. 292 (2018), 21–59; the induction is in the supplementary notes.
-/

public section

open TauCeti

namespace RootPairing

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  (b : P.Base)

omit [Finite ι] in
/-- The sum of a Weyl orbit, with multiplicity, pairs to `0` with every coroot. -/
theorem sum_weylGroup_smul_mem_corootKer [Fintype P.weylGroup] (x : M) :
    ∑ w : P.weylGroup, w • x ∈ P.corootKer := by
  refine mem_corootKer.mpr fun i ↦ ?_
  have h : P.reflection i (∑ w : P.weylGroup, w • x) = ∑ w : P.weylGroup, w • x := by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (weylGroup.ofIdx P i)) _ _ fun w ↦ by
      rw [Equiv.coe_mulLeft, mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul]
  have h2 := congrArg (P.coroot' i) h
  rw [reflection_apply, map_sub, map_smul, root_coroot'_eq_pairing, pairing_same, smul_eq_mul] at h2
  omega

variable [P.IsReduced]

/-- **A multiple of a dominant weight of a reduced semisimple root datum is a sum of simple
roots.** -/
theorem card_nsmul_mem_posRootCone_of_mem_dominantChamber (hP : P.corootKer = ⊥) {x : M}
    (hx : x ∈ dominantChamber P b) : Nat.card P.weylGroup • x ∈ posRootCone P b := by
  have := P.finite_weylGroup_of_base b
  have := Fintype.ofFinite P.weylGroup
  have h0 := P.sum_weylGroup_smul_mem_corootKer x
  rw [hP, Submodule.mem_bot] at h0
  have h : Nat.card P.weylGroup • x = ∑ w : P.weylGroup, (x - w • x) := by
    rw [Finset.sum_sub_distrib, h0, sub_zero, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card]
  rw [h]
  refine sum_mem fun w _ ↦ sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral
    (P := P) (b := b) (fun i hi ↦ ?_) w
  exact Int.eq_ofNat_of_zero_le ((mem_dominantChamber P b x).mp hx i hi)

namespace Base

variable {P}

omit [Finite ι] [P.IsReduced] in
/-- **The rational dominance order** `μ ≤_ℚ λ`: some positive multiple of `λ - μ` is a sum of simple
roots. -/
def RatLE (μ lam : M) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n • (lam - μ) ∈ posRootCone P b

omit [Finite ι] [P.IsReduced] in
theorem ratLE_iff {μ lam : M} :
    b.RatLE μ lam ↔ ∃ n : ℕ, 0 < n ∧ n • (lam - μ) ∈ posRootCone P b := Iff.rfl

omit [Finite ι] [P.IsReduced] in
@[refl]
theorem RatLE.refl (x : M) : b.RatLE x x :=
  ⟨1, one_pos, by rw [sub_self, smul_zero]; exact zero_mem _⟩

variable {b} in
omit [Finite ι] [P.IsReduced] in
theorem RatLE.trans {x y z : M} (hxy : b.RatLE x y) (hyz : b.RatLE y z) : b.RatLE x z := by
  obtain ⟨m, hm, hxy⟩ := hxy
  obtain ⟨n, hn, hyz⟩ := hyz
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  have h : (m * n) • (z - x) = m • (n • (z - y)) + n • (m • (y - x)) := by
    simp only [smul_smul, mul_comm n m, ← smul_add, sub_add_sub_cancel]
  rw [h]
  exact add_mem (nsmul_mem hyz m) (nsmul_mem hxy n)

/-- In a reduced semisimple root datum, `x ≤_ℚ x + y` for every weight `x` and every dominant weight
`y`. -/
theorem ratLE_add_of_mem_dominantChamber (hP : P.corootKer = ⊥) (x : M) {y : M}
    (hy : y ∈ dominantChamber P b) : b.RatLE x (x + y) := by
  have := P.finite_weylGroup_of_base b
  refine ⟨Nat.card P.weylGroup, Nat.card_pos, ?_⟩
  rw [add_sub_cancel_left]
  exact P.card_nsmul_mem_posRootCone_of_mem_dominantChamber b hP hy

/-- The sum of the positive coroots is positive on the nonzero sums of simple roots. -/
private theorem eq_zero_or_pos_of_mem_posRootCone {v : M} (hv : v ∈ posRootCone P b) :
    v = 0 ∨ 0 < P.toLinearMap v (twoWeylVector P.flip b.flip) := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : P.flip.IsReduced := P.instFlipIsReduced
  rw [posRootCone_def] at hv
  induction hv using AddSubmonoid.closure_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    have h : P.toLinearMap (P.root i) (twoWeylVector P.flip b.flip) = 2 :=
      coroot'_twoWeylVector P.flip b.flip (i := i) hi
    exact .inr (by rw [h]; exact two_pos)
  | zero => exact .inl rfl
  | add v w _ _ h1 h2 =>
    rw [map_add, LinearMap.add_apply]
    rcases h1 with rfl | h1
    · simpa using h2
    · rcases h2 with rfl | h2
      · right; simpa using h1
      · exact .inr (add_pos h1 h2)

/-- The sum of the positive coroots is strictly monotone for the rational dominance order. -/
private theorem toLinearMap_twoWeylVector_lt {x y : M} (h : b.RatLE x y) (hne : x ≠ y) :
    P.toLinearMap x (twoWeylVector P.flip b.flip) <
      P.toLinearMap y (twoWeylVector P.flip b.flip) := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  obtain ⟨n, hn, h⟩ := h
  rcases b.eq_zero_or_pos_of_mem_posRootCone h with h | h
  · rw [← natCast_zsmul, smul_eq_zero_iff_right (by exact_mod_cast hn.ne'), sub_eq_zero] at h
    exact absurd h.symm hne
  · rw [← natCast_zsmul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have := pos_of_mul_pos_right h (by positivity)
    rwa [map_sub, LinearMap.sub_apply, sub_pos] at this

/-- The sum of the positive coroots is nonnegative on the dominant weights. -/
private theorem toLinearMap_twoWeylVector_nonneg (hP : P.corootKer = ⊥) {x : M}
    (hx : x ∈ dominantChamber P b) : 0 ≤ P.toLinearMap x (twoWeylVector P.flip b.flip) := by
  rcases eq_or_ne 0 x with rfl | h
  · simp
  · have h1 := b.ratLE_add_of_mem_dominantChamber hP 0 hx
    rw [zero_add] at h1
    simpa using (b.toLinearMap_twoWeylVector_lt h1 h).le

/-- A nonzero dominant weight of a reduced semisimple root datum is positive on some simple
coroot. -/
theorem exists_coroot'_pos_of_mem_dominantChamber (hP : P.corootKer = ⊥) {x : M}
    (hx : x ∈ dominantChamber P b) (hne : x ≠ 0) : ∃ i ∈ b.support, 0 < P.coroot' i x := by
  by_contra! h
  -- Otherwise `-x` is dominant too, but the sum of the positive coroots is positive on `x`.
  have hneg : -x ∈ dominantChamber P b :=
    (mem_dominantChamber P b _).mpr fun i hi ↦ by rw [map_neg]; exact neg_nonneg.mpr (h i hi)
  have h1 := b.ratLE_add_of_mem_dominantChamber hP 0 hx
  rw [zero_add] at h1
  have h2 := b.toLinearMap_twoWeylVector_lt h1 hne.symm
  have h3 := b.toLinearMap_twoWeylVector_nonneg hP hneg
  simp only [map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply] at h2 h3
  omega

/-- **A nonzero dominant weight is a dominant weight plus a fundamental weight**: if `P` is reduced
and semisimple with fundamental weights `ωᵢ`, and `x ≠ 0` is dominant, then for some `i` the weight
`x - ωᵢ` is dominant and strictly below `x` in the rational dominance order. -/
theorem exists_sub_mem_dominantChamber (hP : P.corootKer = ⊥) {ω : ι → M}
    (hω : ∀ i ∈ b.support, P.coroot' i (ω i) = 1)
    (hω' : ∀ i ∈ b.support, ∀ j ∈ b.support, j ≠ i → P.coroot' j (ω i) = 0) {x : M}
    (hx : x ∈ dominantChamber P b) (hne : x ≠ 0) :
    ∃ i ∈ b.support, x - ω i ∈ dominantChamber P b ∧ b.RatLE (x - ω i) x ∧ x - ω i ≠ x := by
  obtain ⟨i, hi, hpos⟩ := b.exists_coroot'_pos_of_mem_dominantChamber hP hx hne
  have hωi : ω i ∈ dominantChamber P b := (mem_dominantChamber P b _).mpr fun j hj ↦ by
    obtain rfl | h := eq_or_ne j i
    · rw [hω j hj]; exact zero_le_one
    · rw [hω' i hi j hj h]
  refine ⟨i, hi, (mem_dominantChamber P b _).mpr fun j hj ↦ ?_, ?_, fun h ↦ ?_⟩
  · obtain rfl | h := eq_or_ne j i
    · rw [map_sub, hω j hj]; omega
    · rw [map_sub, hω' i hi j hj h, sub_zero]; exact (mem_dominantChamber P b x).mp hx j hj
  · simpa using b.ratLE_add_of_mem_dominantChamber hP (x - ω i) hωi
  · have h1 := hω i hi
    rw [sub_eq_self.mp h, map_zero] at h1
    exact zero_ne_one h1

variable {b} in
/-- The rational dominance order is antisymmetric. -/
theorem RatLE.antisymm {x y : M} (hxy : b.RatLE x y) (hyx : b.RatLE y x) : x = y := by
  by_contra h
  exact lt_asymm (b.toLinearMap_twoWeylVector_lt hxy h)
    (b.toLinearMap_twoWeylVector_lt hyx (Ne.symm h))

/-- **Induction on dominant weights by adding fundamental weights.** Let `P` be a reduced semisimple
root datum, and let `ωᵢ` be the fundamental weights. A property `p` holds for every dominant weight
if it holds for `0`, and if it holds for `x + ωᵢ` whenever `x` is dominant and `p` holds for every
dominant weight `y ≠ x + ωᵢ` with `y ≤_ℚ x + ωᵢ`. The weight `x` is such a `y`
(`RootPairing.Base.ratLE_add_of_mem_dominantChamber`), and `p x` is also given separately. -/
theorem dominantChamber_induction (hP : P.corootKer = ⊥) {ω : ι → M}
    (hω : ∀ i ∈ b.support, P.coroot' i (ω i) = 1)
    (hω' : ∀ i ∈ b.support, ∀ j ∈ b.support, j ≠ i → P.coroot' j (ω i) = 0)
    {p : M → Prop} (zero : p 0)
    (add : ∀ x ∈ dominantChamber P b, ∀ i ∈ b.support, p x →
      (∀ y ∈ dominantChamber P b, b.RatLE y (x + ω i) → y ≠ x + ω i → p y) → p (x + ω i))
    {x : M} (hx : x ∈ dominantChamber P b) : p x := by
  induction hn : (P.toLinearMap x (twoWeylVector P.flip b.flip)).toNat using
    Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    have ih' (y : M) (hy : y ∈ dominantChamber P b) (h : b.RatLE y x) (hne : y ≠ x) : p y := by
      refine ih _ ?_ hy rfl
      have h1 := b.toLinearMap_twoWeylVector_lt h hne
      have h2 := b.toLinearMap_twoWeylVector_nonneg hP hy
      omega
    rcases eq_or_ne x 0 with rfl | hne
    · exact zero
    obtain ⟨i, hi, hy, hle, hlt⟩ := b.exists_sub_mem_dominantChamber hP hω hω' hx hne
    have h := add (x - ω i) hy i hi
    rw [sub_add_cancel] at h
    exact h (ih' _ hy hle hlt) ih'

end Base

end RootPairing
