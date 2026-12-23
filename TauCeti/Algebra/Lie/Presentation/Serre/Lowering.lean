/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import TauCeti.Algebra.Lie.Presentation.Serre

import TauCeti.Algebra.FreeAlgebra.Operator
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.ToEndPow
import TauCeti.RingTheory.Derivation.FirstOrder

/-!
# The action of a Kac-Moody algebra on the algebra of the Serre relations

Let `A` be a matrix of integers with diagonal entries `2`, off-diagonal entries at most `0`, and
`Aᵢⱼ = 0` only if `Aⱼᵢ = 0`. Let `M` be the quotient of the free algebra on generators `eᵢ` by the
relations `(ad eᵢ)^(1 - Aᵢⱼ) eⱼ = 0` for `i ≠ j`. The left multiplications by the `eᵢ` on `M` are
the raising operators of a Serre system: the lowering operators `Fᵢ` satisfy `Fᵢ 1 = 0` and
`Fᵢ (eⱼ x) = eⱼ Fᵢ x - δᵢⱼ Hᵢ x`, and `Hᵢ` acts on a word by the sum of its weight and the value of
an arbitrary functional `μ`. So `M` is a module over the Lie algebra presented by Serre's relations
in which `1` has weight `μ`. With the raising and the lowering operators exchanged this is Kac's
construction of a module with a highest weight vector of weight `μ`.

The operators are first defined on the free algebra. They descend to `M` because `Fₖ` commutes with
the left multiplications by the Serre elements. The Serre relations between the `Fᵢ` hold because
the Serre elements in the `Fᵢ` commute with every `eₖ` and kill `1`.

## Main results

* `TauCeti.lie_ad_pow_succ_eq_zero`: the Serre elements in the raising elements commute with the
  lowering elements.
* `TauCeti.exists_isSerreSystem_mulLeft`: the Serre system on `M`.

## References

* V. Kac, *Infinite-dimensional Lie algebras*, third edition, Theorem 1.2 and §3.3.
-/

public section

open Module LieAlgebra

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Brackets with the higher Serre elements -/

section Lie

variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **The Serre elements commute with the opposite generators.** Let `A` be a matrix of integers
with diagonal entries `2`, off-diagonal entries at most `0`, and `Aᵢⱼ = 0` only if `Aⱼᵢ = 0`.
Suppose that `⁅Uᵢ, Vᵢ⁆ = Hᵢ`, that `Uᵢ` and `Vⱼ` commute for `i ≠ j`, and that `⁅Hᵢ, Vⱼ⁆ = -Aᵢⱼ
Vⱼ`. Then every `Uₖ` commutes with `(ad Vᵢ)^(1 - Aᵢⱼ) Vⱼ`. -/
theorem lie_ad_pow_succ_eq_zero {A : Matrix I I ℤ} (hd : ∀ i, A i i = 2)
    (hle : ∀ i j, i ≠ j → A i j ≤ 0) (h0 : ∀ i j, A i j = 0 → A j i = 0) {U V H : I → L}
    (hUV : ∀ i, ⁅U i, V i⁆ = H i) (hne : ∀ i j, i ≠ j → ⁅U i, V j⁆ = 0)
    (hHV : ∀ i j, ⁅H i, V j⁆ = (-A i j) • V j) (k i j : I) :
    ⁅U k, (ad R L (V i) ^ ((-A i j).toNat + 1)) (V j)⁆ = 0 := by
  obtain rfl | hij := eq_or_ne i j
  · rw [pow_succ, mul_apply_eq_comp, ad_apply, lie_self, map_zero, lie_zero]
  by_cases hki : k = i
  · subst hki
    have hw : ⁅H k, V j⁆ = (-A k j : R) • V j := by
      rw [hHV, ← Int.cast_neg, Int.cast_smul_eq_zsmul]
    have hA : (((-A k j).toNat : ℕ) : R) = -A k j := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := hle k j hij; omega), Int.cast_neg]
    rw [ad_eq_toEnd, lie_pow_toEnd_of_lie_eq_smul (hUV k)
      (by simp [hHV, hd, ofNat_smul_eq_nsmul]) hw, hne k j hij, map_zero, zero_add,
      Nat.cast_add, hA, Nat.cast_one, sub_add_cancel_left, neg_add_cancel, mul_zero, zero_smul]
  rw [ad_eq_toEnd, lie_pow_toEnd_of_lie_eq_zero (hne k i hki), ← ad_eq_toEnd]
  by_cases hkj : k = j
  · subst hkj
    have h1 : ⁅V i, H k⁆ = A k i • V i := by rw [← lie_skew, hHV, neg_smul, neg_neg]
    rw [hUV, pow_succ, mul_apply_eq_comp, ad_apply, h1]
    rcases eq_or_ne (A i k) 0 with h | h
    · rw [h0 i k h, zero_smul, map_zero]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := (-A i k).toNat)
        (by have := hle i k hij; omega)
      rw [hm, Nat.succ_eq_add_one, pow_succ, mul_apply_eq_comp, map_zsmul (ad R L (V i)), ad_apply,
        lie_self, smul_zero, map_zero]
  · rw [hne k j hkj, map_zero]

end Lie

variable {R I : Type*} [CommRing R]

local notation "𝐓" => FreeAlgebra R I
local notation "𝐞" => FreeAlgebra.ι R (X := I)
local notation "𝐋" => LinearMap.mulLeft R

/-- Left multiplication as a homomorphism of Lie algebras, so that it commutes with powers of `ad`
by `LieHom.map_ad_pow`. -/
private theorem lmul_toLieHom_apply {A : Type*} [Ring A] [Algebra R A] (a : A) :
    (Algebra.lmul R A).toLieHom a = 𝐋 a := by
  ext x
  simp

/-- If `G` descends to `G'` along a homomorphism of algebras, then so does its commutator with a
left multiplication. -/
private theorem lie_mulLeft_map_apply {A M : Type*} [Ring A] [Algebra R A] [Ring M] [Algebra R M]
    {π : A →ₐ[R] M} {G : End R A} {G' : End R M} (hG : ∀ x, G' (π x) = π (G x)) (a x : A) :
    ⁅G', 𝐋 (π a)⁆ (π x) = π (⁅G, 𝐋 a⁆ x) := by
  simp only [LinearMap.lie_mulLeft_apply, map_sub, map_mul, ← hG]

/-- Operators on the free algebra with the commutators of the Cartan elements and of the lowering
operators with the left multiplications by the generators. The `Fₖ` commute with the Serre elements,
and the `Hₖ` commute with them up to a multiple. -/
private theorem exists_free_operators {Y : Type*} (w : I → Y → R) (μ : Y → R) (h : I → Y)
    {A : Matrix I I ℤ} (hd : ∀ i, A i i = 2) (hA : ∀ i j, w j (h i) = A i j)
    (hle : ∀ i j, i ≠ j → A i j ≤ 0) (h0 : ∀ i j, A i j = 0 → A j i = 0) [DecidableEq I] :
    ∃ (H : Y → End R 𝐓) (F : I → End R 𝐓), (∀ k, H k 1 = μ k • 1) ∧ (∀ k, F k 1 = 0) ∧
      (∀ k i x, H k (𝐞 i * x) = 𝐞 i * H k x + (w i k • 𝐋 (𝐞 i)) x) ∧
      (∀ k i x, F k (𝐞 i * x) = 𝐞 i * F k x + (if k = i then -H (h k) else 0) x) ∧
      (∀ k i j y, F k ((ad R 𝐓 (𝐞 i) ^ ((-A i j).toNat + 1)) (𝐞 j) * y) =
        (ad R 𝐓 (𝐞 i) ^ ((-A i j).toNat + 1)) (𝐞 j) * F k y) ∧
      ∀ k i j n y, ∃ c : R, H k ((ad R 𝐓 (𝐞 i) ^ n) (𝐞 j) * y) =
        (ad R 𝐓 (𝐞 i) ^ n) (𝐞 j) * H k y + c • ((ad R 𝐓 (𝐞 i) ^ n) (𝐞 j) * y) := by
  choose H hH1 hH using fun k => FreeAlgebra.exists_linearMap_ι_mul (R := R) (μ k • 1)
    fun i => w i k • 𝐋 (𝐞 i)
  choose F hF1 hF using fun k => FreeAlgebra.exists_linearMap_ι_mul (R := R) (I := I) 0
    fun i => if k = i then -H (h k) else 0
  have hHE (k : Y) (i : I) : ⁅H k, 𝐋 (𝐞 i)⁆ = w i k • 𝐋 (𝐞 i) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.lie_mulLeft_apply, hH, add_sub_cancel_left]
  have hFE (k i : I) : ⁅F k, 𝐋 (𝐞 i)⁆ = if k = i then -H (h k) else 0 := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.lie_mulLeft_apply, hF, add_sub_cancel_left]
  -- The operators `Fₖ` commute with the Serre elements, and the `Hₖ` up to a multiple.
  have hFs (k i j : I) (y : 𝐓) :
      F k ((ad R 𝐓 (𝐞 i) ^ ((-A i j).toNat + 1)) (𝐞 j) * y) =
        (ad R 𝐓 (𝐞 i) ^ ((-A i j).toNat + 1)) (𝐞 j) * F k y := by
    have h := lie_ad_pow_succ_eq_zero (R := R) hd hle h0 (U := F) (V := fun i => 𝐋 (𝐞 i))
      (H := fun i => -H (h i)) (fun i => by rw [hFE, ite_eq_left rfl])
      (fun i j hij => by rw [hFE, ite_eq_right hij])
      (fun i j => by rw [neg_lie, hHE, hA, neg_smul, Int.cast_smul_eq_zsmul]) k i j
    simp only [← lmul_toLieHom_apply, ← LieHom.map_ad_pow] at h
    exact sub_eq_zero.1 congr($h y)
  have hHs (k : Y) (i j : I) (n : ℕ) (y : 𝐓) : ∃ c : R, H k ((ad R 𝐓 (𝐞 i) ^ n) (𝐞 j) * y) =
      (ad R 𝐓 (𝐞 i) ^ n) (𝐞 j) * H k y + c • ((ad R 𝐓 (𝐞 i) ^ n) (𝐞 j) * y) := by
    have h (n : ℕ) : ∃ c : R, ⁅H k, (ad R (End R 𝐓) (𝐋 (𝐞 i)) ^ n) (𝐋 (𝐞 j))⁆ =
        c • (ad R (End R 𝐓) (𝐋 (𝐞 i)) ^ n) (𝐋 (𝐞 j)) := by
      induction n with
      | zero => exact ⟨w j k, hHE k j⟩
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih
        exact ⟨w i k + c, by rw [pow_succ', mul_apply_eq_comp, ad_apply, leibniz_lie, hHE, hc,
          smul_lie, lie_smul, add_smul]⟩
    obtain ⟨c, hc⟩ := h n
    simp only [← lmul_toLieHom_apply, ← LieHom.map_ad_pow] at hc
    exact ⟨c, by rw [add_comm]; exact sub_eq_iff_eq_add.1 congr($hc y)⟩
  exact ⟨H, F, hH1, hF1, hH, hF, hFs, hHs⟩

/-- The operators of `exists_free_operators` descend to the quotient by the Serre relations. -/
private theorem exists_operators {Y : Type*} (w : I → Y → R) (μ : Y → R) (h : I → Y)
    {A : Matrix I I ℤ} (hd : ∀ i, A i i = 2) (hA : ∀ i j, w j (h i) = A i j)
    (hle : ∀ i j, i ≠ j → A i j ≤ 0) (h0 : ∀ i j, A i j = 0 → A j i = 0) [DecidableEq I]
    {M : Type*} [Ring M] [Algebra R M] {π : 𝐓 →ₐ[R] M} (hπ : Function.Surjective π) {s : Set 𝐓}
    (hker : ∀ x, π x = 0 ↔ x ∈ TwoSidedIdeal.span s)
    (hs : ∀ x ∈ s, ∃ i j, ∃ r : R,
      x = r • (ad R 𝐓 (𝐞 i) ^ ((-A i j).toNat + 1)) (𝐞 j)) :
    ∃ (H' : Y → End R M) (F' : I → End R M), (∀ k, H' k 1 = μ k • 1) ∧ (∀ k, F' k 1 = 0) ∧
      (∀ k i, ⁅H' k, 𝐋 (π (𝐞 i))⁆ = w i k • 𝐋 (π (𝐞 i))) ∧
      ∀ k i, ⁅F' k, 𝐋 (π (𝐞 i))⁆ = if k = i then -H' (h k) else 0 := by
  obtain ⟨H, F, hH1, hF1, hH, hF, hFs, hHs⟩ := exists_free_operators (R := R) w μ h hd hA hle h0
  have hH' (k : Y) : ∃ H' : End R M, ∀ x, H' (π x) = π (H k x) := by
    refine FreeAlgebra.exists_linearMap_apply_eq hπ hker (hH k) (fun i x hx => ?_) fun x hx y => ?_
    · rw [LinearMap.smul_apply, LinearMap.mulLeft_apply, map_smul, map_mul, hx, mul_zero,
        smul_zero]
    · have h1 : π x = 0 := (hker x).2 (TwoSidedIdeal.subset_span hx)
      obtain ⟨i, j, r, rfl⟩ := hs x hx
      obtain ⟨c, hc⟩ := hHs k i j ((-A i j).toNat + 1) y
      have h2 (z : M) : r • (π ((ad R 𝐓 (𝐞 i) ^ ((-A i j).toNat + 1)) (𝐞 j)) * z) = 0 := by
        rw [← smul_mul_assoc, ← map_smul, h1, zero_mul]
      simp only [smul_mul_assoc, hc, map_smul, map_add, map_mul, smul_add, h2, smul_comm r c,
        smul_zero, add_zero]
  choose H' hH' using hH'
  have hF' (k : I) : ∃ F' : End R M, ∀ x, F' (π x) = π (F k x) := by
    refine FreeAlgebra.exists_linearMap_apply_eq hπ hker (hF k) (fun i x hx => ?_) fun x hx y => ?_
    · split_ifs
      · rw [LinearMap.neg_apply, map_neg, ← hH', hx, map_zero, neg_zero]
      · simp
    · have h1 : π x = 0 := (hker x).2 (TwoSidedIdeal.subset_span hx)
      obtain ⟨i, j, r, rfl⟩ := hs x hx
      rw [smul_mul_assoc, map_smul, hFs k i j, ← smul_mul_assoc, map_mul, h1, zero_mul]
  choose F' hF' using hF'
  have hHE' (k : Y) (i : I) : ⁅H' k, 𝐋 (π (𝐞 i))⁆ = w i k • 𝐋 (π (𝐞 i)) := by
    refine LinearMap.ext fun m => ?_
    obtain ⟨x, rfl⟩ := hπ m
    rw [lie_mulLeft_map_apply (hH' k), LinearMap.lie_mulLeft_apply, hH, add_sub_cancel_left]
    simp
  have hFE' (k i : I) : ⁅F' k, 𝐋 (π (𝐞 i))⁆ = if k = i then -H' (h k) else 0 := by
    refine LinearMap.ext fun m => ?_
    obtain ⟨x, rfl⟩ := hπ m
    rw [lie_mulLeft_map_apply (hF' k), LinearMap.lie_mulLeft_apply, hF, add_sub_cancel_left]
    split_ifs <;> simp [hH']
  have hH1' (k : Y) : H' k 1 = μ k • 1 := by rw [← map_one π, hH', hH1, map_smul]
  have hF1' (k : I) : F' k 1 = 0 := by rw [← map_one π, hF', hF1, map_zero]
  exact ⟨H', F', hH1', hF1', hHE', hFE'⟩

/-- Operators with the commutators of the Cartan elements and with the values `μ(y)` at `1` are
linear in `y`. -/
private theorem exists_semilinearMap_eq {S Y : Type*} [CommRing S] {σ : S →+* R} [AddCommGroup Y]
    [Module S Y] {M : Type*} [Ring M] [Algebra R M] {π : 𝐓 →ₐ[R] M} (hπ : Function.Surjective π)
    (w : I → Y →ₛₗ[σ] R) (μ : Y →ₛₗ[σ] R) {H' : Y → End R M}
    (hHE' : ∀ y i, ⁅H' y, 𝐋 (π (𝐞 i))⁆ = w i y • 𝐋 (π (𝐞 i))) (hH1' : ∀ y, H' y 1 = μ y • 1) :
    ∃ H : Y →ₛₗ[σ] End R M, ⇑H = H' := by
  have hadd (y z : Y) : H' (y + z) = H' y + H' z := by
    refine sub_eq_zero.1 (FreeAlgebra.eq_zero_of_lie_mulLeft hπ (fun k => ?_) ?_)
    · rw [sub_lie, add_lie, hHE', hHE', hHE', map_add, add_smul, sub_self]
    · rw [LinearMap.sub_apply, LinearMap.add_apply, hH1', hH1', hH1', map_add, add_smul, sub_self]
  have hsmul (c : S) (y : Y) : H' (c • y) = σ c • H' y := by
    refine sub_eq_zero.1 (FreeAlgebra.eq_zero_of_lie_mulLeft hπ (fun k => ?_) ?_)
    · rw [sub_lie, smul_lie, hHE', hHE', map_smulₛₗ, smul_eq_mul, mul_smul, sub_self]
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, hH1', hH1', map_smulₛₗ, smul_eq_mul, mul_smul,
        sub_self]
  exact ⟨⟨⟨H', hadd⟩, hsmul⟩, rfl⟩

/-- **The action of a Kac-Moody algebra on the quotient of a free algebra by the Serre
relations.** Let `A` be a matrix of integers with diagonal entries `2`, off-diagonal entries at
most `0`, and `Aᵢⱼ = 0` only if `Aⱼᵢ = 0`. Let `M` be the quotient of the free algebra by the
ideal generated by multiples of the elements `(ad eᵢ)^(1 - Aᵢⱼ) eⱼ`, all of which are
`0` in `M`. Then the left multiplications by the generators are the raising operators of a Serre
system on `M`, and the lowering operators kill `1`. The Cartan elements are part of an action of
any module `Y` with elements `hᵢ` and weights `wⱼ` such that `wⱼ(hᵢ) = Aᵢⱼ`, and `y ∈ Y` acts on
`1` by `μ(y)` for the given functional `μ`. Here `Y` is a module over a ring `S` with a
homomorphism `σ` to the ground ring: a lattice for `S = ℤ`, or a vector space for `σ = id`. -/
theorem exists_isSerreSystem_mulLeft {S Y : Type*} [CommRing S] {σ : S →+* R} [AddCommGroup Y]
    [Module S Y] (w : I → Y →ₛₗ[σ] R) (μ : Y →ₛₗ[σ] R) (h : I → Y)
    {A : Matrix I I ℤ} (hd : ∀ i, A i i = 2) (hA : ∀ i j, w j (h i) = A i j)
    (hle : ∀ i j, i ≠ j → A i j ≤ 0) (h0 : ∀ i j, A i j = 0 → A j i = 0) {M : Type*} [Ring M]
    [Algebra R M] {π : FreeAlgebra R I →ₐ[R] M} (hπ : Function.Surjective π)
    {s : Set (FreeAlgebra R I)}
    (hker : ∀ x, π x = 0 ↔ x ∈ TwoSidedIdeal.span s)
    (hs : ∀ x ∈ s, ∃ i j, ∃ r : R, x = r • (ad R (FreeAlgebra R I) (FreeAlgebra.ι R i) ^
      ((-A i j).toNat + 1)) (FreeAlgebra.ι R j))
    (hM : ∀ i j, i ≠ j → (ad R M (π (FreeAlgebra.ι R i)) ^ ((-A i j).toNat + 1))
      (π (FreeAlgebra.ι R j)) = 0) :
    ∃ (H : Y →ₛₗ[σ] End R M) (F : I → End R M),
      IsSerreSystem R A (fun i => H (h i))
        (fun i => LinearMap.mulLeft R (π (FreeAlgebra.ι R i))) F ∧
      (∀ y z, ⁅H y, H z⁆ = 0) ∧
      (∀ y i, ⁅H y, LinearMap.mulLeft R (π (FreeAlgebra.ι R i))⁆ =
        w i y • LinearMap.mulLeft R (π (FreeAlgebra.ι R i))) ∧
      (∀ y i, ⁅H y, F i⁆ = -(w i y • F i)) ∧
      (∀ y, H y 1 = μ y • 1) ∧ ∀ i, F i 1 = 0 := by
  classical
  obtain ⟨H', F', hH1', hF1', hHE', hFE'⟩ :=
    exists_operators (fun i => w i) μ h hd hA hle h0 hπ hker hs
  obtain ⟨H', rfl⟩ := exists_semilinearMap_eq hπ w μ hHE' hH1'
  have hEF' (k i : I) : ⁅𝐋 (π (𝐞 i)), F' k⁆ = if k = i then H' (h k) else 0 := by
    rw [← lie_skew, hFE']
    split_ifs <;> simp
  have hHH (i j : Y) : ⁅H' i, H' j⁆ = 0 := by
    refine FreeAlgebra.eq_zero_of_lie_mulLeft hπ (fun k => ?_) ?_
    · rw [lie_lie, hHE', hHE', lie_smul, lie_smul, hHE', hHE', smul_comm, sub_self]
    · rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hH1', hH1',
        map_smul, map_smul, hH1', hH1', smul_comm, sub_self]
  have hHF (i : Y) (j : I) : ⁅H' i, F' j⁆ = -(w j i • F' j) := by
    refine eq_neg_of_add_eq_zero_left (FreeAlgebra.eq_zero_of_lie_mulLeft hπ (fun k => ?_) ?_)
    · rw [add_lie, lie_lie, smul_lie, hHE', lie_smul, hFE']
      split_ifs with hjk
      · rw [hjk, lie_neg, hHH, neg_zero, zero_sub, neg_add_cancel]
      · simp
    · rw [Ring.lie_def, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, LinearMap.smul_apply, hH1', hF1', map_zero, map_smul, hF1',
        smul_zero, smul_zero, sub_zero, add_zero]
  refine ⟨H', F', ⟨fun i j => hHH _ _,
    fun i => by rw [hEF', ite_eq_left rfl],
    fun i j hij => by rw [hEF', ite_eq_right hij.symm], fun i j => ?_,
    fun i j => ?_, fun i j => ?_, fun i j => ?_⟩, hHH, hHE', hHF, hH1', hF1'⟩
  · exact (hHE' _ _).trans (by rw [hA, Int.cast_smul_eq_zsmul])
  · exact (hHF _ _).trans (by rw [hA, Int.cast_smul_eq_zsmul])
  · rcases eq_or_ne i j with rfl | hij
    · rw [lie_self, map_zero]
    · rw [← ad_apply R (End R M), ← mul_apply_eq_comp, ← pow_succ]
      simp only [← lmul_toLieHom_apply, ← LieHom.map_ad_pow,
        hM i j hij, map_zero]
  · rw [← ad_apply R (End R M), ← mul_apply_eq_comp, ← pow_succ]
    refine FreeAlgebra.eq_zero_of_lie_mulLeft hπ (fun k => ?_) ?_
    · rw [← lie_skew, lie_ad_pow_succ_eq_zero (R := R) hd hle h0
        (U := fun i => 𝐋 (π (𝐞 i))) (V := F') (H := fun i => H' (h i))
        (fun i => by rw [hEF', ite_eq_left rfl])
        (fun i j hij => by rw [hEF', ite_eq_right hij.symm])
        (fun i j => by rw [hHF, hA, neg_smul, Int.cast_smul_eq_zsmul]) k i j, neg_zero]
    · have h (n : ℕ) : ((ad R (End R M) (F' i) ^ n) (F' j)) 1 = 0 := by
        induction n with
        | zero => exact hF1' j
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, ad_apply, Ring.lie_def, LinearMap.sub_apply,
            mul_apply_eq_comp, mul_apply_eq_comp, ih, hF1', map_zero, map_zero, sub_zero]
      exact h _

end TauCeti
