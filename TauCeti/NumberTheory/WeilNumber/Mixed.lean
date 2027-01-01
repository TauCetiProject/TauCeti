/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.NumberTheory.WeilNumber.Weight.Decomposition

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.Filtration
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.Data.Multiset.Bind

/-!
# Mixed endomorphisms and their weight multisets

Let `V` be a finite-dimensional vector space over a field `K` of characteristic zero and `F` an
endomorphism of `V`. Following Deligne, `F` is *mixed* relative to a real number `q` if every
eigenvalue of `F`, that is every root of its characteristic polynomial in an algebraic closure of
`K`, is a Weil `q`-number of some integer weight (`TauCeti.IsMixed`). Then `V` is the direct sum
of the pure parts `TauCeti.weightPart q n F` (`TauCeti.isInternal_weightPart`), so this is
the linear form of Deligne's mixedness: a successive extension of pure pieces. For a Frobenius
element of a Weil-group representation it is the condition that the representation is
*geometric*.

The *weight multiset* `TauCeti.weightMultiset q F` lists the weights
`TauCeti.weilWeight q α` of the eigenvalues `α` of `F` with algebraic multiplicity. For mixed `F`
the multiplicity of `n` is the dimension of the weight-`n` part, `F` is pure of weight `n` exactly
when its weight multiset is constant equal to `n`, and the weights behave as expected under the
linear operations:

* the weights of a direct sum, or of an extension, are those of the two pieces together, with
  multiplicity;
* the weights of `F ⊗ G` are the sums of a weight of `F` and a weight of `G`;
* the weights of an inverse (in particular of the contragredient action) are the negatives;
* the weights of `F ^ r` relative to `q ^ r` are those of `F` relative to `q`, for `r ≠ 0` and
  `0 ≤ q`.

The last two hold for every endomorphism, mixed or not, because an element is a Weil number
exactly when its inverse is, and, for `r ≠ 0` and `0 ≤ q`, exactly when its `r`-th power is a Weil
`q ^ r`-number.

## Main definitions

* `TauCeti.IsMixed q F`: every eigenvalue of `F` is a Weil `q`-number of some integer weight.
* `TauCeti.weightMultiset q F`: the weights of the eigenvalues of `F`, with multiplicity.

## Main results

* `TauCeti.isMixed_iff_forall_mem_aroots`, `TauCeti.weightMultiset_eq_map_aroots`: both may be
  computed in any algebraically closed field over `K`.
* `TauCeti.isMixed_iff_of_charpoly_eq_map`, `TauCeti.weightMultiset_eq_of_charpoly_eq_map`: both
  depend only on the characteristic polynomial, up to an extension of the coefficient field.
* `TauCeti.count_weightMultiset`: for mixed `F`, the multiplicity of `n` in the weight multiset is
  the dimension of the weight-`n` part.
* `TauCeti.isPure_iff_isMixed_and_weightMultiset_eq`: purity of weight `n` is mixedness with
  constant weight multiset `n`.
* `TauCeti.isMixed_prodMap_iff`, `TauCeti.weightMultiset_prodMap`, `TauCeti.isMixed_piMap_iff`,
  `TauCeti.weightMultiset_piMap`: direct sums.
* `TauCeti.IsMixed.tensorProduct`, `TauCeti.weightMultiset_tensorProduct`: tensor products.
* `TauCeti.isMixed_iff_of_mul_eq_one`, `TauCeti.isPure_iff_of_mul_eq_one`,
  `TauCeti.weightMultiset_of_mul_eq_one`: inverses.
* `TauCeti.IsMixed.mul_of_commute`: products of commuting endomorphisms.
* `TauCeti.isMixed_pow_iff`, `TauCeti.weightMultiset_pow`: powers, with `q` replaced by `q ^ r`.
* `TauCeti.weightMultiset_of_pow_eq_one`: all weights of an endomorphism of finite order are zero.
* `TauCeti.IsMixed.of_pow_left`: mixedness relative to `q ^ r`, for `r ≠ 0` and `0 ≤ q`, implies
  mixedness relative to `q`.
* `TauCeti.sum_weightMultiset_eq_map_aroots_prod_charpoly`: the weights of finitely many
  endomorphisms together, from the product of their characteristic polynomials.
* `TauCeti.isMixed_iff_iSup_weightPart_eq_top`: an endomorphism is mixed exactly when its weight
  parts span.
* `TauCeti.IsMixed.le_iSup_inf_weightPart`: a stable subspace is the sum of its intersections with
  the weight parts.
* `TauCeti.IsMixed.subquotient_map`: mixedness passes to subquotients.
* `TauCeti.isMixed_iff_forall_isMixed_gradedPiece_map`,
  `TauCeti.weightMultiset_eq_sum_weightMultiset_gradedPiece_map`: finite filtrations; and
  `TauCeti.sum_weightMultiset_gradedPiece_map_le` for any increasing filtration.

The file closes with the examples: multiplication by `2` on `ℚ` is mixed of weight multiset `{1}`
relative to `4`, multiplication by `3` is not mixed relative to `4`, and neither is their direct
sum.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.1)–(1.2.2) and
  Stabilités (1.2.5).
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.5.
-/

public section

open Module Polynomial

namespace TauCeti

/-! ### Mixed endomorphisms -/

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {q : ℝ} {n : ℤ} {F : End K V}

/-- An endomorphism `F` of a finite-dimensional vector space over a field `K` of characteristic
zero is *mixed* relative to `q` if every root of its characteristic polynomial in an algebraic
closure of `K` is a Weil `q`-number of some integer weight. See
`TauCeti.isMixed_iff_forall_mem_aroots` for the independence of the algebraic closure. -/
def IsMixed (q : ℝ) (F : End K V) : Prop :=
  ∀ α ∈ F.charpoly.aroots (AlgebraicClosure K), ∃ n : ℤ, IsWeilNumber q n α

/-- Mixedness may be tested on the characteristic roots in any algebraically closed field `Ω`
over `K`. -/
theorem isMixed_iff_forall_mem_aroots (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra ℚ Ω] : IsMixed q F ↔ ∀ α ∈ F.charpoly.aroots Ω, ∃ n : ℤ, IsWeilNumber q n α := by
  rw [IsMixed, ← (IsAlgClosed.splits _).map_aroots_algHom
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] Ω), Multiset.forall_mem_map_iff]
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

/-- Over an algebraically closed field, `F` is mixed exactly when each of its eigenvalues is a Weil
`q`-number of some integer weight. -/
theorem isMixed_iff_forall_hasEigenvalue [IsAlgClosed K] :
    IsMixed q F ↔ ∀ α, F.HasEigenvalue α → ∃ n : ℤ, IsWeilNumber q n α := by
  simp only [isMixed_iff_forall_mem_aroots K, End.hasEigenvalue_iff_mem_aroots_charpoly]

/-- Mixedness depends only on the characteristic polynomial, up to an extension `f : K → L` of the
coefficient field: if the characteristic polynomial of `G` is the image under `f` of that of `F`,
then `G` is mixed exactly when `F` is. -/
theorem isMixed_iff_of_charpoly_eq_map {L W : Type*} [Field L] [Algebra ℚ L] [AddCommGroup W]
    [Module L W] [FiniteDimensional L W] {G : End L W} (f : K →+* L)
    (h : G.charpoly = F.charpoly.map f) : IsMixed q G ↔ IsMixed q F := by
  let _ := f.toAlgebra
  rw [← RingHom.algebraMap_toAlgebra f] at h
  rw [isMixed_iff_forall_mem_aroots (AlgebraicClosure L),
    isMixed_iff_forall_mem_aroots (AlgebraicClosure L), h, aroots_map]

/-- Endomorphisms with the same characteristic polynomial are mixed together. -/
theorem isMixed_iff_of_charpoly_eq {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {G : End K W} (h : G.charpoly = F.charpoly) :
    IsMixed q G ↔ IsMixed q F := by
  rw [IsMixed, IsMixed, h]

/-- Mixedness is preserved and reflected by extension of scalars to any field `L` over `K`. -/
@[simp]
theorem isMixed_baseChange_iff (L : Type*) [Field L] [Algebra K L] [Algebra ℚ L] :
    IsMixed q (F.baseChange L) ↔ IsMixed q F :=
  isMixed_iff_of_charpoly_eq_map (algebraMap K L) (F.charpoly_baseChange L)

/-- Mixedness is invariant under conjugation by a linear equivalence. -/
@[simp]
theorem isMixed_conj_iff {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) : IsMixed q (e.conj F) ↔ IsMixed q F :=
  isMixed_iff_of_charpoly_eq (LinearEquiv.charpoly_conj e F)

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

/-- An endomorphism is mixed exactly when its weight parts span the whole space. -/
theorem isMixed_iff_iSup_weightPart_eq_top : IsMixed q F ↔ ⨆ n, weightPart q n F = ⊤ := by
  rw [IsMixed]
  simpa using (biSup_weightPart_eq_top_iff (q := q) (F := F) (s := Set.univ)).symm

/-- A subspace stable under a mixed endomorphism `F` is the sum of its intersections with the weight
parts of `F`. -/
theorem IsMixed.le_iSup_inf_weightPart (h : IsMixed q F) {U : Submodule K V}
    (hU : U ≤ U.comap F) : U ≤ ⨆ n, U ⊓ weightPart q n F := by
  have h' := inf_biSup_weightPart (q := q) hU Set.univ
  simp only [Set.mem_univ, iSup_pos, isMixed_iff_iSup_weightPart_eq_top.1 h, inf_top_eq] at h'
  exact h'.le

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

/-- An endomorphism of a finite product acting coordinatewise is mixed exactly when each of its
coordinates is. -/
@[simp]
theorem isMixed_piMap_iff {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)] {f : ∀ i, End K (M i)} :
    IsMixed q (LinearMap.piMap f) ↔ ∀ i, IsMixed q (f i) := by
  have := Fintype.ofFinite ι
  simp only [IsMixed, LinearMap.aroots_charpoly_piMap, Multiset.mem_sum, Finset.mem_univ, true_and,
    forall_exists_index]
  exact forall_comm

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

/-- If `G * F = 1`, then `G` is pure of weight `n` exactly when `F` is pure of weight `-n`: the
characteristic roots of `G` are the inverses of those of `F`. -/
theorem isPure_iff_of_mul_eq_one {G : End K V} (h : G * F = 1) :
    IsPure q n G ↔ IsPure q (-n) F := by
  rw [isPure_iff_forall_mem_aroots (AlgebraicClosure K),
    isPure_iff_forall_mem_aroots (AlgebraicClosure K), LinearMap.aroots_charpoly_of_mul_eq_one h,
    Multiset.forall_mem_map_iff]
  refine forall₂_congr fun α _ ↦ ?_
  rw [← isWeilNumber_inv_iff]

/-- If `G * F = 1`, then the weight-`n` part of `G` is the weight-`(-n)` part of `F`. -/
theorem weightPart_of_mul_eq_one {G : End K V} (h : G * F = 1) :
    weightPart q n G = weightPart q (-n) F := by
  have hle {F G : End K V} {m : ℤ} (h : G * F = 1) : weightPart q (-m) F ≤ weightPart q m G := by
    have hG : weightPart q (-m) F ≤ (weightPart q (-m) F).comap G :=
      Submodule.map_le_iff_le_comap.mp <| G.map_weightPart_le <| by
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, h, mul_eq_one_comm.mp h]
    refine le_weightPart_of_isPure hG ((isPure_iff_of_mul_eq_one ?_).mpr isPure_restrict_weightPart)
    exact LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun h (x : V))
  refine le_antisymm ?_ (hle h)
  simpa using hle (m := -n) (mul_eq_one_comm.mp h)

/-- Every power of a mixed endomorphism is mixed, relative to the same `q`. -/
theorem IsMixed.pow (h : IsMixed q F) (r : ℕ) : IsMixed q (F ^ r) := by
  intro γ hγ
  rw [LinearMap.aroots_charpoly_pow F (IsAlgClosed.splits _), Multiset.mem_map] at hγ
  obtain ⟨α, hα, rfl⟩ := hγ
  obtain ⟨n, hn⟩ := h α hα
  exact ⟨r * n, hn.pow r⟩

/-- The product of two commuting mixed endomorphisms is mixed. -/
theorem IsMixed.mul_of_commute {G : End K V} (hF : IsMixed q F) (hG : IsMixed q G)
    (h : Commute F G) : IsMixed q (F * G) := by
  rw [← isMixed_baseChange_iff (AlgebraicClosure K), isMixed_iff_forall_hasEigenvalue] at hF hG ⊢
  intro γ hγ
  rw [LinearMap.baseChange_mul] at hγ
  obtain ⟨α, β, hα, hβ, rfl⟩ := hγ.exists_mul_eq_of_commute
    (h.map (Module.End.baseChangeHom K (AlgebraicClosure K) V))
  obtain ⟨m, hm⟩ := hF α hα
  obtain ⟨n, hn⟩ := hG β hβ
  exact ⟨m + n, hm.mul hn⟩

/-- For `r ≠ 0` and `0 ≤ q`, `F ^ r` is mixed relative to `q ^ r` exactly when `F` is mixed
relative to `q`. -/
theorem isMixed_pow_iff {r : ℕ} (hr : r ≠ 0) (hq : 0 ≤ q) :
    IsMixed (q ^ r) (F ^ r) ↔ IsMixed q F := by
  rw [IsMixed, IsMixed, LinearMap.aroots_charpoly_pow F (IsAlgClosed.splits _),
    Multiset.forall_mem_map_iff]
  simp only [isWeilNumber_pow_iff hr hq]

/-- An endomorphism that is mixed relative to a power `q ^ r`, with `r ≠ 0` and `0 ≤ q`, is
mixed relative to `q`: a weight `n` relative to `q ^ r` is the weight `r * n` relative to `q`. The
converse fails, because a weight relative to `q` need not be divisible by `r`. -/
theorem IsMixed.of_pow_left {r : ℕ} (hr : r ≠ 0) (hq : 0 ≤ q) (h : IsMixed (q ^ r) F) :
    IsMixed q F := fun α hα ↦
  have ⟨n, hn⟩ := h α hα
  ⟨r * n, (isWeilNumber_pow_left_iff hr hq).1 hn⟩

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
  rw [weightMultiset_def, ← (IsAlgClosed.splits _).map_aroots_algHom
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] Ω), Multiset.map_map]
  exact Multiset.map_congr rfl fun α _ ↦ (weilWeight_map _).symm

/-- The weight multiset has one element for each dimension. -/
@[simp]
theorem card_weightMultiset : Multiset.card (weightMultiset q F) = finrank K V := by
  rw [weightMultiset_def, Multiset.card_map, F.card_aroots_charpoly]

/-- An endomorphism of the zero space has no weights. -/
@[simp]
theorem weightMultiset_of_subsingleton [Subsingleton V] : weightMultiset q F = 0 := by
  rw [← Multiset.card_eq_zero, card_weightMultiset, finrank_zero_of_subsingleton]

/-- Relative to `q ≤ 1` the weight multiset is `0` repeated `dim V` times. -/
theorem weightMultiset_of_le_one (hq : q ≤ 1) :
    weightMultiset q F = Multiset.replicate (finrank K V) 0 := by
  rw [← card_weightMultiset (q := q) (F := F), weightMultiset_def, Multiset.card_map,
    ← Multiset.map_const']
  exact Multiset.map_congr rfl fun α _ ↦ weilWeight_of_le_one hq α

/-- All weights of the identity are zero, for every `q`. -/
@[simp]
theorem weightMultiset_one :
    weightMultiset q (1 : End K V) = Multiset.replicate (finrank K V) 0 := by
  have h : weilWeight q (1 : AlgebraicClosure K) = 0 := by
    have := weilWeight_inv (q := q) (1 : AlgebraicClosure K)
    rw [inv_one] at this
    omega
  have hr : (X - 1 : (AlgebraicClosure K)[X]).roots = {1} := by rw [← C_1, roots_X_sub_C]
  rw [weightMultiset_def, LinearMap.charpoly_one]
  simp [aroots_def, hr, h, Multiset.nsmul_singleton]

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

/-- The weight multiset depends only on the characteristic polynomial, up to an extension
`f : K → L` of the coefficient field. -/
theorem weightMultiset_eq_of_charpoly_eq_map {L W : Type*} [Field L] [Algebra ℚ L] [AddCommGroup W]
    [Module L W] [FiniteDimensional L W] {G : End L W} (f : K →+* L)
    (h : G.charpoly = F.charpoly.map f) : weightMultiset q G = weightMultiset q F := by
  let _ := f.toAlgebra
  rw [← RingHom.algebraMap_toAlgebra f] at h
  rw [weightMultiset_eq_map_aroots (AlgebraicClosure L),
    weightMultiset_eq_map_aroots (AlgebraicClosure L), h, aroots_map]

/-- Endomorphisms with the same characteristic polynomial have the same weights. -/
theorem weightMultiset_eq_of_charpoly_eq {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {G : End K W} (h : G.charpoly = F.charpoly) :
    weightMultiset q G = weightMultiset q F := by
  rw [weightMultiset_def, weightMultiset_def, h]

/-- The weight multiset is invariant under extension of scalars. -/
@[simp]
theorem weightMultiset_baseChange (L : Type*) [Field L] [Algebra K L] [Algebra ℚ L] :
    weightMultiset q (F.baseChange L) = weightMultiset q F :=
  weightMultiset_eq_of_charpoly_eq_map (algebraMap K L) (F.charpoly_baseChange L)

/-- The weight multiset is invariant under conjugation by a linear equivalence. -/
@[simp]
theorem weightMultiset_conj {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) : weightMultiset q (e.conj F) = weightMultiset q F :=
  weightMultiset_eq_of_charpoly_eq (LinearEquiv.charpoly_conj e F)

section Extension

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] {F₁ : End K V₁} {F₂ : End K V₂}

/-- If the characteristic polynomial of `F` is the product of those of `F₁` and `F₂`, then the
weight multiset of `F` is the sum of those of `F₁` and `F₂`. -/
theorem weightMultiset_of_charpoly_eq_mul (h : F.charpoly = F₁.charpoly * F₂.charpoly) :
    weightMultiset q F = weightMultiset q F₁ + weightMultiset q F₂ := by
  rw [weightMultiset_def, h, aroots_mul (F₁.charpoly_monic.mul F₂.charpoly_monic).ne_zero,
    Multiset.map_add, weightMultiset_def, weightMultiset_def]

/-- The weights of finitely many endomorphisms, taken together with multiplicity, are the weights of
the roots of the product of their characteristic polynomials, in any algebraically closed field `Ω`
over `K`. -/
theorem sum_weightMultiset_eq_map_aroots_prod_charpoly (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [Algebra ℚ Ω] {ι : Type*} {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)] (G : ∀ i, End K (U i)) (s : Finset ι) :
    ∑ i ∈ s, weightMultiset q (G i) =
      ((∏ i ∈ s, (G i).charpoly).aroots Ω).map (weilWeight q) := by
  rw [aroots_prod _ _ fun i _ ↦ ((G i).charpoly_monic.map _).ne_zero,
    ← Multiset.coe_mapAddMonoidHom, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ weightMultiset_eq_map_aroots Ω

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

/-- The weight multiset of an endomorphism of a finite product acting coordinatewise is the sum of
the weight multisets of its coordinates. -/
@[simp]
theorem weightMultiset_piMap {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)] (f : ∀ i, End K (M i)) :
    weightMultiset q (LinearMap.piMap f) = ∑ i, weightMultiset q (f i) := by
  rw [weightMultiset_def, LinearMap.charpoly_piMap,
    sum_weightMultiset_eq_map_aroots_prod_charpoly (AlgebraicClosure K)]

end Extension

/-- The weight multiset of a tensor product of mixed endomorphisms consists of the sums of a
weight of each factor, with multiplicity. -/
theorem weightMultiset_tensorProduct {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {G : End K W} (hF : IsMixed q F) (hG : IsMixed q G) :
    weightMultiset q (TensorProduct.map F G) =
      (weightMultiset q F ×ˢ weightMultiset q G).map fun x ↦ x.1 + x.2 := by
  rw [weightMultiset_def,
    LinearMap.aroots_charpoly_tensorProduct (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    weightMultiset_def, weightMultiset_def, ← Multiset.prodMap_map_product, Multiset.map_map,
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

/-- All weights of an endomorphism of finite order are zero, for every `q`. -/
theorem weightMultiset_of_pow_eq_one {r : ℕ} (hr : r ≠ 0) (hF : F ^ r = 1) :
    weightMultiset q F = Multiset.replicate (finrank K V) 0 := by
  obtain hq | hq := le_total q 1
  · exact weightMultiset_of_le_one hq
  · rw [← weightMultiset_pow hr (zero_le_one.trans hq), hF, weightMultiset_one]

/-! ### Subquotients and filtrations -/

/-- A mixed endomorphism is mixed on the subquotient of any two submodules it preserves. -/
theorem IsMixed.subquotient_map (h : IsMixed q F) {U U' : Submodule K V} (hU : U ≤ U.comap F)
    (hU' : U' ≤ U'.comap F) : IsMixed q (Submodule.Subquotient.map F hU hU') :=
  h.of_charpoly_dvd (LinearMap.charpoly_subquotient_map_dvd_charpoly hU hU')

section Filtration

variable {Fil : ℤ → Submodule K V}

/-- A mixed endomorphism is mixed on every graded piece of a filtration it preserves. -/
theorem IsMixed.gradedPiece_map (h : IsMixed q F) (hF : ∀ p, Fil p ≤ (Fil p).comap F) (p : ℤ) :
    IsMixed q (GradedPiece.map F hF p) := by
  rw [GradedPiece.map_def]
  exact h.subquotient_map _ _

/-- **Mixedness along a filtration.** An endomorphism preserving an increasing filtration that runs
from `Fil a = 0` to `Fil b = V` is mixed exactly when it is mixed on every graded piece. -/
theorem isMixed_iff_forall_isMixed_gradedPiece_map (hFil : Monotone Fil)
    (hF : ∀ p, Fil p ≤ (Fil p).comap F) {a b : ℤ} (ha : Fil a = ⊥) (hb : Fil b = ⊤) :
    IsMixed q F ↔ ∀ p, IsMixed q (GradedPiece.map F hF p) := by
  have hprod := LinearMap.charpoly_eq_prod_charpoly_gradedPiece_map hFil hF ha hb
  refine ⟨fun h ↦ h.gradedPiece_map hF, fun h α hα ↦ ?_⟩
  rw [LinearMap.mem_aroots_charpoly_iff, hprod, map_prod, Finset.prod_eq_zero_iff] at hα
  obtain ⟨p, -, hp⟩ := hα
  exact h p α ((LinearMap.mem_aroots_charpoly_iff _).2 hp)

/-- **The weights along a filtration.** For an endomorphism preserving an increasing filtration that
runs from `Fil a = 0` to `Fil b = V`, the weight multiset is the sum of the weight multisets of the
graded pieces. The filtration need not split, and no mixedness is needed. -/
theorem weightMultiset_eq_sum_weightMultiset_gradedPiece_map (hFil : Monotone Fil)
    (hF : ∀ p, Fil p ≤ (Fil p).comap F) {a b : ℤ} (ha : Fil a = ⊥) (hb : Fil b = ⊤) :
    weightMultiset q F = ∑ p ∈ Finset.Ioc a b, weightMultiset q (GradedPiece.map F hF p) := by
  rw [weightMultiset_def, LinearMap.charpoly_eq_prod_charpoly_gradedPiece_map hFil hF ha hb,
    sum_weightMultiset_eq_map_aroots_prod_charpoly (AlgebraicClosure K)]

/-- The weights of finitely many graded pieces of an increasing filtration are among the weights of
the endomorphism, with multiplicity. The filtration need not start at `0` or end at `V`. -/
theorem sum_weightMultiset_gradedPiece_map_le (hFil : Monotone Fil)
    (hF : ∀ p, Fil p ≤ (Fil p).comap F) (s : Finset ℤ) :
    ∑ p ∈ s, weightMultiset q (GradedPiece.map F hF p) ≤ weightMultiset q F := by
  rw [sum_weightMultiset_eq_map_aroots_prod_charpoly (AlgebraicClosure K), weightMultiset_def]
  exact Multiset.map_le_map (roots.le_of_dvd (F.charpoly_monic.map _).ne_zero
    (Polynomial.map_dvd _ (LinearMap.prod_charpoly_gradedPiece_map_dvd_charpoly hFil hF s)))

end Filtration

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
