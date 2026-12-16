/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.WeightDecomposition

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.Data.Multiset.Product

/-!
# Mixed endomorphisms and their weight multisets

Let `V` be a finite-dimensional vector space over a field `K` of characteristic zero and `F` an
endomorphism of `V`. Following Deligne, `F` is *mixed* relative to a real number `q` if every
eigenvalue of `F`, that is every root of its characteristic polynomial in an algebraic closure of
`K`, is a Weil `q`-number of some integer weight (`TauCeti.IsMixed`). Then `V` is the direct sum
of the pure parts `TauCeti.weightPart q n F` (`TauCeti.IsMixed.isInternal_weightPart`), so this is
the linear form of Deligne's mixedness: a successive extension of pure pieces. For a Frobenius
element of a Weil-group representation it is the condition that the representation is
*geometric*.

The *weight* `TauCeti.weilWeight q α` of a Weil `q`-number `α` is its unique integer weight; it is
`0` on elements that are not Weil `q`-numbers of any weight. The *weight multiset*
`TauCeti.weightMultiset q F` lists the weights of the eigenvalues of `F` with algebraic
multiplicity. For mixed `F` the multiplicity of `n` is the dimension of the weight-`n` part, `F`
is pure of weight `n` exactly when its weight multiset is constant equal to `n`, and the weights
behave as expected under the linear operations:

* the weights of a direct sum, or of an extension, are those of the two pieces together, with
  multiplicity;
* the weights of `F ⊗ G` are the sums of a weight of `F` and a weight of `G`;
* the weights of an inverse (in particular of the contragredient action) are the negatives;
* the weights of `F ^ r` relative to `q ^ r` are those of `F` relative to `q`, for `r ≠ 0`.

The last two hold for every endomorphism, mixed or not, because an element is a Weil number
exactly when its inverse is, and exactly when its `r`-th power is a Weil `q ^ r`-number.

## Main definitions

* `TauCeti.weilWeight q α`: the weight of a Weil `q`-number, `0` on other elements.
* `TauCeti.IsMixed q F`: every eigenvalue of `F` is a Weil `q`-number of some integer weight.
* `TauCeti.weightMultiset q F`: the weights of the eigenvalues of `F`, with multiplicity.

## Main results

* `TauCeti.IsWeilNumber.weilWeight_eq`: a Weil number of weight `n` has weight `n`.
* `TauCeti.isMixed_iff_forall_mem_aroots`, `TauCeti.weightMultiset_eq_map_aroots`: both may be
  computed in any algebraically closed field over `K`.
* `TauCeti.IsMixed.isInternal_weightPart`: a mixed endomorphism is the direct sum of its pure
  parts.
* `TauCeti.count_weightMultiset`: for mixed `F`, the multiplicity of `n` in the weight multiset is
  the dimension of the weight-`n` part.
* `TauCeti.isPure_iff_isMixed_and_weightMultiset_eq`: purity of weight `n` is mixedness with
  constant weight multiset `n`.
* `TauCeti.isMixed_prodMap_iff`, `TauCeti.weightMultiset_prodMap`: direct sums.
* `TauCeti.IsMixed.tensorProduct`, `TauCeti.weightMultiset_tensorProduct`: tensor products.
* `TauCeti.isMixed_iff_of_mul_eq_one`, `TauCeti.weightMultiset_of_mul_eq_one`: inverses.
* `TauCeti.isMixed_pow_iff`, `TauCeti.weightMultiset_pow`: powers, with `q` replaced by `q ^ r`.

The file closes with the examples: multiplication by `2` on `ℚ` is mixed of weight multiset `{1}`
relative to `4`, multiplication by `3` is not mixed relative to `4`, and neither is their direct
sum.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.1)–(1.2.2) and
  Stabilités (1.2.5).
* D. Ciubotaru, M. Harris, *Geometric local parameters and the purity of discrete series*,
  §2.3, Definition 2.5.
-/

public section

open Module Polynomial

namespace TauCeti

/-! ### The weight of a Weil number -/

section WeilWeight

variable {K L : Type*} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]
  {q : ℝ} {n : ℤ} {α β : K}

open Classical in
/-- The *weight* of a Weil `q`-number `α`: the unique integer `n` such that `α` is a Weil
`q`-number of weight `n` (`TauCeti.IsWeilNumber.unique`). It is `0` when `α` is not a Weil
`q`-number of any weight. -/
noncomputable def weilWeight (q : ℝ) (α : K) : ℤ :=
  if h : ∃ n : ℤ, IsWeilNumber q n α then h.choose else 0

/-- A Weil `q`-number of weight `n` has weight `n`. -/
theorem IsWeilNumber.weilWeight_eq (h : IsWeilNumber q n α) : weilWeight q α = n := by
  have h' : ∃ m : ℤ, IsWeilNumber q m α := ⟨n, h⟩
  rw [weilWeight]
  split_ifs
  exact h'.choose_spec.unique h

/-- An element that is not a Weil `q`-number of any weight has weight `0`. -/
theorem weilWeight_eq_zero_of_not_exists (h : ¬∃ n : ℤ, IsWeilNumber q n α) :
    weilWeight q α = 0 := by
  rw [weilWeight]
  split_ifs
  rfl

/-- An element is a Weil `q`-number of its weight exactly when it is a Weil `q`-number of some
weight. -/
theorem isWeilNumber_weilWeight_iff :
    IsWeilNumber q (weilWeight q α) α ↔ ∃ n : ℤ, IsWeilNumber q n α :=
  ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦ h.weilWeight_eq ▸ h⟩

/-- For an element that is a Weil `q`-number of some weight, being a Weil `q`-number of weight
`n` means having weight `n`. -/
theorem isWeilNumber_iff_weilWeight_eq (h : ∃ m : ℤ, IsWeilNumber q m α) :
    IsWeilNumber q n α ↔ weilWeight q α = n :=
  ⟨IsWeilNumber.weilWeight_eq, fun h' ↦ h' ▸ isWeilNumber_weilWeight_iff.mpr h⟩

/-- The weight is invariant under field homomorphisms. -/
@[simp]
theorem weilWeight_map {F : Type*} [FunLike F K L] [RingHomClass F K L] (f : F) :
    weilWeight q (f α) = weilWeight q α := by
  by_cases h : ∃ n : ℤ, IsWeilNumber q n α
  · obtain ⟨n, hn⟩ := h
    rw [hn.weilWeight_eq, ((isWeilNumber_map_iff f).mpr hn).weilWeight_eq]
  · rw [weilWeight_eq_zero_of_not_exists h, weilWeight_eq_zero_of_not_exists]
    simpa only [isWeilNumber_map_iff] using h

/-- Relative to `q ≤ 1` there are no Weil `q`-numbers, so every weight is `0`. -/
theorem weilWeight_of_le_one (hq : q ≤ 1) (α : K) : weilWeight q α = 0 :=
  weilWeight_eq_zero_of_not_exists fun ⟨_, h⟩ ↦ hq.not_gt h.one_lt

/-- The weight of `α⁻¹` is the negative of the weight of `α`. -/
@[simp]
theorem weilWeight_inv (α : K) : weilWeight q α⁻¹ = -weilWeight q α := by
  by_cases h : ∃ n : ℤ, IsWeilNumber q n α
  · obtain ⟨n, hn⟩ := h
    rw [hn.weilWeight_eq, hn.inv.weilWeight_eq]
  · rw [weilWeight_eq_zero_of_not_exists h, weilWeight_eq_zero_of_not_exists, neg_zero]
    rintro ⟨n, hn⟩
    exact h ⟨-n, isWeilNumber_inv_iff.mp hn⟩

/-- The weight of a product of Weil `q`-numbers is the sum of their weights. -/
theorem weilWeight_mul (hα : ∃ n : ℤ, IsWeilNumber q n α) (hβ : ∃ n : ℤ, IsWeilNumber q n β) :
    weilWeight q (α * β) = weilWeight q α + weilWeight q β := by
  obtain ⟨n, hn⟩ := hα
  obtain ⟨m, hm⟩ := hβ
  rw [hn.weilWeight_eq, hm.weilWeight_eq, (hn.mul hm).weilWeight_eq]

/-- The weight of `α ^ r` relative to `q ^ r` is the weight of `α` relative to `q`, for `r ≠ 0`
and `0 ≤ q`. -/
theorem weilWeight_pow {r : ℕ} (hr : r ≠ 0) (hq : 0 ≤ q) (α : K) :
    weilWeight (q ^ r) (α ^ r) = weilWeight q α := by
  by_cases h : ∃ n : ℤ, IsWeilNumber q n α
  · obtain ⟨n, hn⟩ := h
    rw [hn.weilWeight_eq, ((isWeilNumber_pow_iff hr hq).mpr hn).weilWeight_eq]
  · rw [weilWeight_eq_zero_of_not_exists h, weilWeight_eq_zero_of_not_exists]
    simpa only [isWeilNumber_pow_iff hr hq] using h

end WeilWeight

/-! ### Mixed endomorphisms -/

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {q : ℝ} {n : ℤ} {F : End K V}

/-- An endomorphism `F` of a finite-dimensional vector space over a field `K` of characteristic
zero is *mixed* relative to `q` if every root of its characteristic polynomial in an algebraic
closure of `K` is a Weil `q`-number of some integer weight. See
`TauCeti.isMixed_iff_forall_mem_aroots` for the independence of the algebraic closure. -/
def IsMixed (q : ℝ) (F : End K V) : Prop :=
  ∀ α ∈ F.charpoly.aroots (AlgebraicClosure K), ∃ n : ℤ, IsWeilNumber q n α

omit [Algebra ℚ K] in
/-- The characteristic roots of `F` in an algebraically closed field `Ω` over `K` are the images
of those in the algebraic closure of `K`. -/
private theorem aroots_charpoly_eq_map (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] :
    F.charpoly.aroots Ω = (F.charpoly.aroots (AlgebraicClosure K)).map
      (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] Ω) := by
  let φ : AlgebraicClosure K →ₐ[K] Ω := IsAlgClosed.lift
  rw [aroots_def, aroots_def, ← φ.comp_algebraMap, ← map_map]
  exact (IsAlgClosed.splits _).roots_map_of_injective φ.injective

/-- Mixedness may be tested on the characteristic roots in any algebraically closed field `Ω`
over `K`. -/
theorem isMixed_iff_forall_mem_aroots (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra ℚ Ω] : IsMixed q F ↔ ∀ α ∈ F.charpoly.aroots Ω, ∃ n : ℤ, IsWeilNumber q n α := by
  rw [IsMixed, aroots_charpoly_eq_map Ω, Multiset.forall_mem_map_iff]
  simp only [isWeilNumber_map_iff]

/-- Every root of the characteristic polynomial of a mixed endomorphism in a field `L` over `K` is
a Weil `q`-number of some integer weight. -/
theorem IsMixed.exists_isWeilNumber_of_mem_aroots {L : Type*} [Field L] [Algebra K L]
    [Algebra ℚ L] (h : IsMixed q F) {α : L} (hα : α ∈ F.charpoly.aroots L) :
    ∃ n : ℤ, IsWeilNumber q n α := by
  simp_rw [← isWeilNumber_map_iff (algebraMap L (AlgebraicClosure L))]
  refine (isMixed_iff_forall_mem_aroots (AlgebraicClosure L)).mp h _ ?_
  rw [LinearMap.mem_aroots_charpoly_iff] at hα ⊢
  rw [aeval_algebraMap_apply, hα, map_zero]

/-- An endomorphism of a nonzero space can only be mixed relative to `q > 1`. -/
theorem IsMixed.one_lt [Nontrivial V] (h : IsMixed q F) : 1 < q := by
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp
    ((F.card_aroots_charpoly (AlgebraicClosure K)).symm ▸ finrank_pos)
  obtain ⟨n, hn⟩ := h α hα
  exact hn.one_lt

/-- A pure endomorphism is mixed. -/
theorem IsPure.isMixed (h : IsPure q n F) : IsMixed q F := fun _ hα ↦
  ⟨n, h.isWeilNumber_of_mem_aroots hα⟩

/-- Every endomorphism of the zero space is mixed, relative to every `q`. -/
@[simp]
theorem isMixed_of_subsingleton [Subsingleton V] : IsMixed q F :=
  (isPure_of_subsingleton (n := 0)).isMixed

/-- Mixedness is preserved and reflected by extension of scalars to any field `L` over `K`. -/
@[simp]
theorem isMixed_baseChange_iff (L : Type*) [Field L] [Algebra K L] [Algebra ℚ L] :
    IsMixed q (F.baseChange L) ↔ IsMixed q F := by
  rw [isMixed_iff_forall_mem_aroots (AlgebraicClosure L),
    isMixed_iff_forall_mem_aroots (AlgebraicClosure L), LinearMap.charpoly_baseChange, aroots_map]

/-- Mixedness is invariant under conjugation by a linear equivalence. -/
@[simp]
theorem isMixed_conj_iff {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) : IsMixed q (e.conj F) ↔ IsMixed q F := by
  rw [IsMixed, IsMixed, LinearEquiv.charpoly_conj]

/-- A mixed endomorphism is the internal direct sum of its weight parts, each of which is pure
(`TauCeti.isPure_restrict_weightPart`). -/
theorem IsMixed.isInternal_weightPart (h : IsMixed q F) :
    DirectSum.IsInternal fun n ↦ weightPart q n F :=
  TauCeti.isInternal_weightPart h

/-! ### Subobjects, quotients, extensions and direct sums -/

section Extension

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] {F₁ : End K V₁} {F₂ : End K V₂}

/-- If the characteristic polynomial of `F₁` divides that of a mixed endomorphism `F`, then `F₁` is
mixed. -/
theorem IsMixed.of_charpoly_dvd (h : IsMixed q F) (hd : F₁.charpoly ∣ F.charpoly) :
    IsMixed q F₁ := fun α hα ↦
  h α <| Multiset.mem_of_le
    (roots.le_of_dvd (F.charpoly_monic.map _).ne_zero (Polynomial.map_dvd _ hd)) hα

/-- If an injective linear map `i` carries `F₁` into a mixed endomorphism `F`, then `F₁` is
mixed. -/
theorem IsMixed.of_injective (h : IsMixed q F) {i : V₁ →ₗ[K] V} (hi : Function.Injective i)
    (hF : F ∘ₗ i = i ∘ₗ F₁) : IsMixed q F₁ :=
  h.of_charpoly_dvd (LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp F₁ F i hi hF.symm)

/-- If a surjective linear map `π` carries a mixed endomorphism `F` onto `F₂`, then `F₂` is
mixed. -/
theorem IsMixed.of_surjective (h : IsMixed q F) {π : V →ₗ[K] V₂} (hπ : Function.Surjective π)
    (hF : π ∘ₗ F = F₂ ∘ₗ π) : IsMixed q F₂ :=
  h.of_charpoly_dvd (LinearMap.charpoly_dvd_of_surjective_of_comp_eq_comp F₂ F π hπ hF)

/-- If the characteristic polynomial of `F` is the product of those of `F₁` and `F₂`, then `F` is
mixed exactly when `F₁` and `F₂` both are. -/
theorem isMixed_iff_of_charpoly_eq_mul (h : F.charpoly = F₁.charpoly * F₂.charpoly) :
    IsMixed q F ↔ IsMixed q F₁ ∧ IsMixed q F₂ := by
  simp only [IsMixed, h, aroots_mul (F₁.charpoly_monic.mul F₂.charpoly_monic).ne_zero,
    Multiset.mem_add, or_imp, forall_and]

/-- **Mixedness along a short exact sequence.** Let `0 → V₁ --i--> V --π--> V₂ → 0` be exact, and
let `F₁`, `F`, `F₂` be endomorphisms commuting with `i` and `π`. Then `F` is mixed exactly when `F₁`
and `F₂` both are. The sequence need not split. -/
theorem isMixed_iff_of_exact {i : V₁ →ₗ[K] V} {π : V →ₗ[K] V₂} (hi : Function.Injective i)
    (hπ : Function.Surjective π) (hex : Function.Exact i π) (h₁ : F ∘ₗ i = i ∘ₗ F₁)
    (h₂ : π ∘ₗ F = F₂ ∘ₗ π) : IsMixed q F ↔ IsMixed q F₁ ∧ IsMixed q F₂ :=
  isMixed_iff_of_charpoly_eq_mul (LinearMap.charpoly_eq_mul_of_exact hi hπ hex h₁ h₂)

/-- A direct sum of endomorphisms is mixed exactly when both summands are. -/
@[simp]
theorem isMixed_prodMap_iff : IsMixed q (F₁.prodMap F₂) ↔ IsMixed q F₁ ∧ IsMixed q F₂ :=
  isMixed_iff_of_charpoly_eq_mul (LinearMap.charpoly_prodMap F₁ F₂)

end Extension

/-! ### Tensor products, inverses and powers -/

/-- A tensor product of mixed endomorphisms is mixed: its characteristic roots are the products of
those of the factors. -/
theorem IsMixed.tensorProduct {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {G : End K W} (hF : IsMixed q F) (hG : IsMixed q G) :
    IsMixed q (TensorProduct.map F G) := by
  intro γ hγ
  rw [LinearMap.aroots_charpoly_tensorProduct (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    Multiset.mem_map] at hγ
  obtain ⟨⟨α, β⟩, hαβ, rfl⟩ := hγ
  rw [Multiset.mem_product] at hαβ
  obtain ⟨n, hn⟩ := hF α hαβ.1
  obtain ⟨m, hm⟩ := hG β hαβ.2
  exact ⟨n + m, hn.mul hm⟩

/-- If `G * F = 1`, then `G` is mixed exactly when `F` is: the characteristic roots of `G` are the
inverses of those of `F`. -/
theorem isMixed_iff_of_mul_eq_one {G : End K V} (h : G * F = 1) : IsMixed q G ↔ IsMixed q F := by
  rw [IsMixed, IsMixed, LinearMap.aroots_charpoly_of_mul_eq_one h, Multiset.forall_mem_map_iff]
  refine forall₂_congr fun α _ ↦ ⟨fun ⟨n, hn⟩ ↦ ⟨-n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨-n, hn.inv⟩⟩
  rwa [← isWeilNumber_inv_iff]

/-- Every power of a mixed endomorphism is mixed, relative to the same `q`. -/
theorem IsMixed.pow (h : IsMixed q F) (r : ℕ) : IsMixed q (F ^ r) := by
  intro γ hγ
  rw [LinearMap.aroots_charpoly_pow F (IsAlgClosed.splits _), Multiset.mem_map] at hγ
  obtain ⟨α, hα, rfl⟩ := hγ
  obtain ⟨n, hn⟩ := h α hα
  exact ⟨r * n, hn.pow r⟩

/-- For `r ≠ 0` and `0 ≤ q`, `F ^ r` is mixed relative to `q ^ r` exactly when `F` is mixed
relative to `q`. -/
theorem isMixed_pow_iff {r : ℕ} (hr : r ≠ 0) (hq : 0 ≤ q) :
    IsMixed (q ^ r) (F ^ r) ↔ IsMixed q F := by
  rw [IsMixed, IsMixed, LinearMap.aroots_charpoly_pow F (IsAlgClosed.splits _),
    Multiset.forall_mem_map_iff]
  simp only [isWeilNumber_pow_iff hr hq]

/-! ### The weight multiset -/

/-- The *weight multiset* of an endomorphism `F` relative to `q`: the weights
`TauCeti.weilWeight q α` of the roots `α` of the characteristic polynomial of `F` in an algebraic
closure of `K`, counted with algebraic multiplicity. It is meaningful for mixed `F`
(`TauCeti.IsMixed`); a root that is not a Weil `q`-number contributes `0`. -/
noncomputable def weightMultiset (q : ℝ) (F : End K V) : Multiset ℤ :=
  (F.charpoly.aroots (AlgebraicClosure K)).map (weilWeight q)

theorem weightMultiset_def :
    weightMultiset q F = (F.charpoly.aroots (AlgebraicClosure K)).map (weilWeight q) :=
  (rfl)

/-- The weight multiset may be computed from the characteristic roots in any algebraically closed
field `Ω` over `K`. -/
theorem weightMultiset_eq_map_aroots (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra ℚ Ω] : weightMultiset q F = (F.charpoly.aroots Ω).map (weilWeight q) := by
  rw [weightMultiset_def, aroots_charpoly_eq_map Ω, Multiset.map_map]
  exact Multiset.map_congr rfl fun α _ ↦ (weilWeight_map _).symm

/-- The weight multiset has one element for each dimension. -/
@[simp]
theorem card_weightMultiset : Multiset.card (weightMultiset q F) = finrank K V := by
  rw [weightMultiset_def, Multiset.card_map, F.card_aroots_charpoly]

/-- Relative to `q ≤ 1` the weight multiset is `0` repeated `dim V` times. -/
theorem weightMultiset_of_le_one (hq : q ≤ 1) :
    weightMultiset q F = Multiset.replicate (finrank K V) 0 := by
  rw [← card_weightMultiset (q := q) (F := F), weightMultiset_def, Multiset.card_map,
    ← Multiset.map_const']
  exact Multiset.map_congr rfl fun α _ ↦ weilWeight_of_le_one hq α

/-- For a mixed endomorphism, `n` occurs in the weight multiset exactly when some characteristic
root is a Weil `q`-number of weight `n`. -/
theorem IsMixed.mem_weightMultiset_iff (h : IsMixed q F) :
    n ∈ weightMultiset q F ↔
      ∃ α ∈ F.charpoly.aroots (AlgebraicClosure K), IsWeilNumber q n α := by
  rw [weightMultiset_def, Multiset.mem_map]
  exact exists_congr fun α ↦ and_congr_right fun hα ↦ (isWeilNumber_iff_weilWeight_eq (h α hα)).symm

/-- For a mixed endomorphism `F`, the multiplicity of `n` in the weight multiset is the dimension
of the weight-`n` part of `F`. -/
theorem count_weightMultiset (h : IsMixed q F) (n : ℤ) :
    (weightMultiset q F).count n = finrank K (weightPart q n F) := by
  classical
  rw [finrank_weightPart, weightMultiset_def, Multiset.count_map, ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun α hα ↦
    propext (eq_comm.trans (isWeilNumber_iff_weilWeight_eq (h α hα)).symm)

/-- The weight multiset of an endomorphism pure of weight `n` is `n` repeated `dim V` times. -/
theorem IsPure.weightMultiset_eq (h : IsPure q n F) :
    weightMultiset q F = Multiset.replicate (finrank K V) n := by
  rw [Multiset.eq_replicate, card_weightMultiset]
  refine ⟨rfl, fun m hm ↦ ?_⟩
  obtain ⟨α, hα, hm⟩ := h.isMixed.mem_weightMultiset_iff.mp hm
  exact hm.unique (h.isWeilNumber_of_mem_aroots hα)

/-- An endomorphism is pure of weight `n` exactly when it is mixed with weight multiset `n`
repeated `dim V` times. -/
theorem isPure_iff_isMixed_and_weightMultiset_eq :
    IsPure q n F ↔ IsMixed q F ∧ weightMultiset q F = Multiset.replicate (finrank K V) n := by
  refine ⟨fun h ↦ ⟨h.isMixed, h.weightMultiset_eq⟩, fun ⟨hF, hw⟩ ↦
    (isPure_iff_forall_mem_aroots (AlgebraicClosure K)).mpr fun α hα ↦ ?_⟩
  rw [isWeilNumber_iff_weilWeight_eq (hF α hα)]
  have hmem : weilWeight q α ∈ weightMultiset q F := by
    rw [weightMultiset_def]
    exact Multiset.mem_map_of_mem _ hα
  exact Multiset.eq_of_mem_replicate (hw ▸ hmem)

/-- The weight multiset is invariant under extension of scalars. -/
@[simp]
theorem weightMultiset_baseChange (L : Type*) [Field L] [Algebra K L] [Algebra ℚ L] :
    weightMultiset q (F.baseChange L) = weightMultiset q F := by
  rw [weightMultiset_eq_map_aroots (AlgebraicClosure L),
    weightMultiset_eq_map_aroots (AlgebraicClosure L), LinearMap.charpoly_baseChange, aroots_map]

/-- The weight multiset is invariant under conjugation by a linear equivalence. -/
@[simp]
theorem weightMultiset_conj {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) : weightMultiset q (e.conj F) = weightMultiset q F := by
  rw [weightMultiset_def, weightMultiset_def, LinearEquiv.charpoly_conj]

section Extension

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] {F₁ : End K V₁} {F₂ : End K V₂}

/-- If the characteristic polynomial of `F` is the product of those of `F₁` and `F₂`, then the
weight multiset of `F` is the sum of those of `F₁` and `F₂`. -/
theorem weightMultiset_of_charpoly_eq_mul (h : F.charpoly = F₁.charpoly * F₂.charpoly) :
    weightMultiset q F = weightMultiset q F₁ + weightMultiset q F₂ := by
  rw [weightMultiset_def, h, aroots_mul (F₁.charpoly_monic.mul F₂.charpoly_monic).ne_zero,
    Multiset.map_add, weightMultiset_def, weightMultiset_def]

/-- The weight multiset along a short exact sequence, which need not split, is the sum of the
weight multisets of the two ends. -/
theorem weightMultiset_of_exact {i : V₁ →ₗ[K] V} {π : V →ₗ[K] V₂} (hi : Function.Injective i)
    (hπ : Function.Surjective π) (hex : Function.Exact i π) (h₁ : F ∘ₗ i = i ∘ₗ F₁)
    (h₂ : π ∘ₗ F = F₂ ∘ₗ π) : weightMultiset q F = weightMultiset q F₁ + weightMultiset q F₂ :=
  weightMultiset_of_charpoly_eq_mul (LinearMap.charpoly_eq_mul_of_exact hi hπ hex h₁ h₂)

/-- The weight multiset of a direct sum is the sum of the weight multisets. -/
@[simp]
theorem weightMultiset_prodMap :
    weightMultiset q (F₁.prodMap F₂) = weightMultiset q F₁ + weightMultiset q F₂ :=
  weightMultiset_of_charpoly_eq_mul (LinearMap.charpoly_prodMap F₁ F₂)

end Extension

/-- The weight multiset of a tensor product of mixed endomorphisms consists of the sums of a
weight of each factor, with multiplicity. -/
theorem weightMultiset_tensorProduct {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {G : End K W} (hF : IsMixed q F) (hG : IsMixed q G) :
    weightMultiset q (TensorProduct.map F G) =
      (weightMultiset q F ×ˢ weightMultiset q G).map fun x ↦ x.1 + x.2 := by
  rw [weightMultiset_def,
    LinearMap.aroots_charpoly_tensorProduct (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    weightMultiset_def, weightMultiset_def, ← Multiset.map_prodMap_product, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun x hx ↦ ?_
  rw [Multiset.mem_product] at hx
  exact weilWeight_mul (hF _ hx.1) (hG _ hx.2)

/-- If `G * F = 1`, then the weight multiset of `G` consists of the negatives of the weights of
`F`. No mixedness is needed. -/
theorem weightMultiset_of_mul_eq_one {G : End K V} (h : G * F = 1) :
    weightMultiset q G = (weightMultiset q F).map Neg.neg := by
  rw [weightMultiset_def, LinearMap.aroots_charpoly_of_mul_eq_one h, weightMultiset_def,
    Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun α _ ↦ weilWeight_inv α

/-- For `r ≠ 0` and `0 ≤ q`, the weight multiset of `F ^ r` relative to `q ^ r` is that of `F`
relative to `q`: passing to the extension of degree `r` of a finite field does not change the
weights. No mixedness is needed. -/
theorem weightMultiset_pow {r : ℕ} (hr : r ≠ 0) (hq : 0 ≤ q) :
    weightMultiset (q ^ r) (F ^ r) = weightMultiset q F := by
  rw [weightMultiset_def, LinearMap.aroots_charpoly_pow F (IsAlgClosed.splits _),
    weightMultiset_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun α _ ↦ weilWeight_pow hr hq α

/-! ### Examples -/

section Examples

/-- `2` is a Weil `4`-number of weight `1`. -/
private theorem isWeilNumber_four_one_two : IsWeilNumber 4 1 (2 : ℚ) := by
  refine IsWeilNumber.of_aeval_eq_zero (P := X - C 2) (by norm_num) (X_sub_C_ne_zero 2)
    (by simp) fun z hz ↦ ?_
  rw [aroots_X_sub_C, Multiset.mem_singleton] at hz
  subst hz
  have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
  rw [map_ofNat, Complex.norm_ofNat, h4, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `3` is not a Weil `4`-number of any weight: `3 ≠ 2 ^ n`. -/
private theorem not_isWeilNumber_four_three (n : ℤ) : ¬IsWeilNumber 4 n (3 : ℚ) := by
  intro h
  have h3 := h.norm_apply_eq (Rat.castHom ℂ)
  have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
  have h2n : (2 : ℝ) * (n / 2) = n := by ring
  rw [map_ofNat, Complex.norm_ofNat, h4, ← Real.rpow_mul (by norm_num), h2n,
    Real.rpow_intCast] at h3
  rcases le_or_gt n 1 with hn | hn
  · have : (2 : ℝ) ^ n ≤ 2 ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn
    norm_num at this
    linarith
  · have : (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ n := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith

/-- The characteristic polynomial of multiplication by `c` on the line `ℚ`. -/
private theorem charpoly_lsmul (c : ℚ) : (c • LinearMap.id : End ℚ ℚ).charpoly = X - C c := by
  rw [← LinearMap.charpoly_toMatrix _ (Basis.singleton Unit ℚ), map_smul, LinearMap.toMatrix_id,
    Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal, Fintype.prod_unique]

/-- Multiplication by `2` on `ℚ` is mixed relative to `4`, with weight multiset `{1}`. -/
example : IsMixed 4 ((2 : ℚ) • LinearMap.id : End ℚ ℚ) ∧
    weightMultiset 4 ((2 : ℚ) • LinearMap.id : End ℚ ℚ) = {1} := by
  have hroots : ((2 : ℚ) • LinearMap.id : End ℚ ℚ).charpoly.aroots (AlgebraicClosure ℚ) = {2} := by
    rw [charpoly_lsmul, aroots_X_sub_C, map_ofNat]
  have h2 : IsWeilNumber 4 1 (2 : AlgebraicClosure ℚ) := by
    simpa using (isWeilNumber_map_iff (algebraMap ℚ (AlgebraicClosure ℚ))).mpr
      isWeilNumber_four_one_two
  refine ⟨fun α hα ↦ ⟨1, ?_⟩, ?_⟩
  · rw [hroots, Multiset.mem_singleton] at hα
    exact hα ▸ h2
  · rw [weightMultiset_def, hroots, Multiset.map_singleton, h2.weilWeight_eq]

/-- Multiplication by `3` on `ℚ` is not mixed relative to `4`. -/
example : ¬IsMixed 4 ((3 : ℚ) • LinearMap.id : End ℚ ℚ) := by
  rw [isMixed_iff_forall_mem_aroots (AlgebraicClosure ℚ), charpoly_lsmul, aroots_X_sub_C]
  rintro h
  obtain ⟨n, hn⟩ := h _ (Multiset.mem_singleton_self _)
  exact not_isWeilNumber_four_three n ((isWeilNumber_map_iff _).mp hn)

/-- The direct sum of multiplication by `2` and by `3` on `ℚ`, the matrix `diag(2, 3)`, is not
mixed relative to `4`, although its first summand is. -/
example : ¬IsMixed 4 (((2 : ℚ) • LinearMap.id : End ℚ ℚ).prodMap
    ((3 : ℚ) • LinearMap.id : End ℚ ℚ)) := by
  rw [isMixed_prodMap_iff, isMixed_iff_forall_mem_aroots (AlgebraicClosure ℚ)
    (F := (3 : ℚ) • LinearMap.id), charpoly_lsmul, aroots_X_sub_C]
  rintro ⟨-, h⟩
  obtain ⟨n, hn⟩ := h _ (Multiset.mem_singleton_self _)
  exact not_isWeilNumber_four_three n ((isWeilNumber_map_iff _).mp hn)

end Examples

end TauCeti
