/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import TauCeti.NumberTheory.WeilNumber.Basic
public import TauCeti.LinearAlgebra.Charpoly.Roots
public import TauCeti.LinearAlgebra.Charpoly.ExteriorPower
public import TauCeti.LinearAlgebra.Charpoly.TensorProduct
public import TauCeti.LinearAlgebra.SymmetricPower.Charpoly

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Semisimple
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Pure endomorphisms

Let `V` be a finite-dimensional vector space over a field `K` of characteristic zero, `F` an
endomorphism of `V`, `q` a real number and `n` an integer. Following Deligne, `F` is *pure of
weight `n` relative to `q`* if every eigenvalue of `F`, that is every root of the characteristic
polynomial of `F` in an algebraic closure of `K`, is a Weil `q`-number of weight `n`. For the
geometric Frobenius acting on the `ℓ`-adic cohomology `Hⁱ` of a smooth projective variety over a
finite field with `q` elements this is Deligne's purity theorem, with `n = i`.

Purity is a condition on the characteristic roots only: it does not see Jordan blocks, so a pure
endomorphism need not be semisimple. Since Weil numbers are nonzero, a pure endomorphism is
invertible. The zero space is pure of every weight. Because being a Weil number is preserved and
reflected by field homomorphisms, purity can be tested in any algebraically closed field over
`K`, and it is preserved and reflected by extension of scalars to any field over `K`.

The characteristic polynomial is multiplicative along an invariant subspace, with no invariant
complement needed. So `F` is pure of weight `n` exactly when its restriction to an invariant
subspace and the endomorphism induced on the quotient both are; more generally purity is
preserved and reflected along short exact sequences, which need not split, and the pure
endomorphisms of weight `n` are closed under subobjects, quotients, extensions and direct sums.
Since the characteristic roots of `F ⊗ G` are the products of those of `F` and `G`, weights add
under tensor products. Since the characteristic roots of `⋀ʳ F` are the products of the
`r`-element sub-multisets of those of `F`, the `r`-th exterior power of a pure endomorphism of
weight `n` is pure of weight `r * n`. The determinant of a pure endomorphism of weight `n` of a
space of dimension `d` is a Weil number of weight `d * n`.

## Main definitions

* `TauCeti.IsPure q n F`: `F` is pure of weight `n` relative to `q`.

## Main results

* `TauCeti.isPure_iff_forall_mem_aroots`: purity may be tested on the characteristic roots in
  any algebraically closed field over `K`.
* `TauCeti.isPure_iff_forall_hasEigenvalue`: over an algebraically closed field, purity is a
  condition on the eigenvalues.
* `TauCeti.IsPure.isWeilNumber_of_mem_aroots`: every characteristic root of a pure endomorphism
  in any field over `K` is a Weil number of its weight.
* `TauCeti.IsPure.isWeilNumber_of_hasEigenvalue`: every eigenvalue in `K` of a pure endomorphism
  is a Weil number of its weight.
* `TauCeti.isPure_iff_of_charpoly_eq_map`: purity depends only on the characteristic polynomial, up
  to an extension of the coefficient field.
* `TauCeti.isPure_baseChange_iff`: purity is preserved and reflected by extension of scalars.
* `TauCeti.isPure_conj_iff`: purity is invariant under conjugation by a linear equivalence.
* `TauCeti.IsPure.isUnit`: a pure endomorphism is invertible.
* `TauCeti.IsPure.unique`: a pure endomorphism of a nonzero space has a unique weight.
* `TauCeti.IsPure.of_injective`, `TauCeti.IsPure.of_surjective`: purity passes to subobjects and
  quotients.
* `TauCeti.isPure_of_subsingleton`: every endomorphism of the zero space is pure of every weight.
* `TauCeti.isPure_smul_one`: multiplication by a Weil number of weight `n` is pure of weight `n`.
* `TauCeti.isPure_iff_of_exact`, `TauCeti.isPure_iff_restrict_and_mapQ`: purity along a short
  exact sequence, and on an invariant subspace and its quotient.
* `TauCeti.isPure_iff_of_charpoly_eq_prod_expand` tests purity factor by factor after power
  substitutions in the characteristic polynomial.
* `TauCeti.isPure_prodMap_iff`: a direct sum is pure exactly when both summands are.
* `TauCeti.IsPure.tensorProduct`: a tensor product of pure endomorphisms of weights `n` and `m` is
  pure of weight `n + m`.
* `TauCeti.IsPure.exteriorPower`: the `r`-th exterior power of a pure endomorphism of weight `n`
  is pure of weight `r * n`.
* `TauCeti.IsPure.symmetricPower`: the `r`-th symmetric power of a pure endomorphism of weight `n`
  is pure of weight `r * n`.
* `TauCeti.IsPure.isWeilNumber_det`: the determinant of a pure endomorphism of weight `n` of a
  space of dimension `d` is a Weil number of weight `d * n`.

The file closes with examples: a Jordan block `[[q, 1], [0, q]]` is pure of weight `2` without
being semisimple, the matrix `[[0, -q], [1, 0]]` is pure of weight `1` although it has no
eigenvalue in `ℚ`, and `diag(1, q)` is pure of no weight.

## References

* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), §2, (2.6).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.1),
  Variante (1.2.4) and Stabilités (1.2.5)(i)–(ii); §1.5, proof of (1.5.3).
-/

public section

open Module Polynomial

namespace TauCeti

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {q : ℝ} {n m : ℤ} {F : End K V}

/-- An endomorphism `F` of a finite-dimensional vector space over a field `K` of characteristic
zero is *pure of weight `n` relative to `q`* if every root of its characteristic polynomial in an
algebraic closure of `K` is a Weil `q`-number of weight `n`. See
`TauCeti.isPure_iff_forall_mem_aroots` for the independence of the algebraic closure. -/
def IsPure (q : ℝ) (n : ℤ) (F : End K V) : Prop :=
  ∀ α ∈ F.charpoly.aroots (AlgebraicClosure K), IsWeilNumber q n α

/-- Purity may be tested on the characteristic roots in any algebraically closed field `Ω`
over `K`. -/
theorem isPure_iff_forall_mem_aroots (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra ℚ Ω] : IsPure q n F ↔ ∀ α ∈ F.charpoly.aroots Ω, IsWeilNumber q n α := by
  rw [IsPure, ← (IsAlgClosed.splits _).map_aroots_algHom
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] Ω), Multiset.forall_mem_map_iff]
  simp only [isWeilNumber_map_iff]

/-- Over an algebraically closed field, an endomorphism is pure exactly when its eigenvalues are
Weil numbers of the given weight. -/
theorem isPure_iff_forall_hasEigenvalue [IsAlgClosed K] :
    IsPure q n F ↔ ∀ μ, F.HasEigenvalue μ → IsWeilNumber q n μ := by
  simp only [isPure_iff_forall_mem_aroots K, End.hasEigenvalue_iff_mem_aroots_charpoly]

/-- Purity depends only on the characteristic polynomial, up to an extension `f : K → L` of the
coefficient field: if the characteristic polynomial of `G` is the image under `f` of that of `F`,
then `G` is pure of weight `n` exactly when `F` is. -/
theorem isPure_iff_of_charpoly_eq_map {L W : Type*} [Field L] [Algebra ℚ L] [AddCommGroup W]
    [Module L W] [FiniteDimensional L W] {G : End L W} (f : K →+* L)
    (h : G.charpoly = F.charpoly.map f) : IsPure q n G ↔ IsPure q n F := by
  let _ := f.toAlgebra
  rw [← RingHom.algebraMap_toAlgebra f] at h
  rw [isPure_iff_forall_mem_aroots (AlgebraicClosure L),
    isPure_iff_forall_mem_aroots (AlgebraicClosure L), h, aroots_map]

/-- Purity is preserved and reflected by extension of scalars to any field `L` over `K`. -/
@[simp]
theorem isPure_baseChange_iff (L : Type*) [Field L] [Algebra K L] [Algebra ℚ L] :
    IsPure q n (F.baseChange L) ↔ IsPure q n F :=
  isPure_iff_of_charpoly_eq_map (algebraMap K L) (F.charpoly_baseChange L)

/-- Purity is invariant under conjugation by a linear equivalence. -/
@[simp]
theorem isPure_conj_iff {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : V ≃ₗ[K] W) : IsPure q n (e.conj F) ↔ IsPure q n F := by
  rw [IsPure, IsPure, LinearEquiv.charpoly_conj]

/-- Every endomorphism of the zero space is pure of every weight, relative to every `q`. -/
@[simp]
theorem isPure_of_subsingleton [Subsingleton V] : IsPure q n F := by
  intro α hα
  have hcard := F.card_aroots_charpoly (AlgebraicClosure K)
  rw [finrank_zero_of_subsingleton, Multiset.card_eq_zero] at hcard
  simp [hcard] at hα

/-- Multiplication by a Weil `q`-number `c` of weight `n` is pure of weight `n`: its only
characteristic root is `c`. -/
theorem isPure_smul_one {c : K} (hc : IsWeilNumber q n c) : IsPure q n (c • 1 : End K V) := by
  intro α hα
  rw [(Module.finBasis K V).charpoly_of_apply (c • 1 : End K V) (a := fun _ ↦ c) (fun _ ↦ by simp),
    Finset.prod_const, aroots_pow, aroots_X_sub_C, Multiset.mem_nsmul,
    Multiset.mem_singleton] at hα
  rw [hα.2, isWeilNumber_map_iff]
  exact hc

namespace IsPure

/-- Every root of the characteristic polynomial of a pure endomorphism in a field `L` over `K`
is a Weil number of the weight of the endomorphism. -/
theorem isWeilNumber_of_mem_aroots {L : Type*} [Field L] [Algebra K L] [Algebra ℚ L]
    (h : IsPure q n F) {α : L} (hα : α ∈ F.charpoly.aroots L) : IsWeilNumber q n α := by
  rw [← isWeilNumber_map_iff (algebraMap L (AlgebraicClosure L))]
  refine (isPure_iff_forall_mem_aroots (AlgebraicClosure L)).mp h _ ?_
  rw [LinearMap.mem_aroots_charpoly_iff] at hα ⊢
  rw [aeval_algebraMap_apply, hα, map_zero]

/-- Every eigenvalue in `K` of a pure endomorphism is a Weil number of its weight. -/
theorem isWeilNumber_of_hasEigenvalue (h : IsPure q n F) {α : K} (hα : F.HasEigenvalue α) :
    IsWeilNumber q n α :=
  h.isWeilNumber_of_mem_aroots (F.hasEigenvalue_iff_mem_aroots_charpoly.mp hα)

/-- A pure endomorphism is invertible: its characteristic roots are Weil numbers, hence
nonzero. -/
theorem isUnit (h : IsPure q n F) : IsUnit F := by
  rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact ((LinearMap.not_hasEigenvalue_zero_tfae F).out 1 4).mp fun h0 ↦
    not_isWeilNumber_zero (h.isWeilNumber_of_hasEigenvalue h0)

/-- The weight of a pure endomorphism of a nonzero space is unique. -/
theorem unique [Nontrivial V] (h : IsPure q n F) (h' : IsPure q m F) : n = m := by
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp
    ((F.card_aroots_charpoly (AlgebraicClosure K)).symm ▸ finrank_pos)
  exact (h α hα).unique (h' α hα)

end IsPure

/-! ### Subobjects, quotients, extensions and direct sums -/

section Extension

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] {F₁ : End K V₁} {F₂ : End K V₂}

/-- If the characteristic polynomial of `F₁` divides that of a pure endomorphism `F`, then `F₁` is
pure of the same weight. -/
theorem IsPure.of_charpoly_dvd (h : IsPure q n F) (hd : F₁.charpoly ∣ F.charpoly) :
    IsPure q n F₁ := fun α hα ↦
  h α <| Multiset.mem_of_le
    (roots.le_of_dvd (F.charpoly_monic.map _).ne_zero (Polynomial.map_dvd _ hd)) hα

/-- If an injective linear map `i` carries `F₁` into a pure endomorphism `F`, then `F₁` is pure of
the same weight. -/
theorem IsPure.of_injective (h : IsPure q n F) {i : V₁ →ₗ[K] V} (hi : Function.Injective i)
    (hF : F ∘ₗ i = i ∘ₗ F₁) : IsPure q n F₁ :=
  h.of_charpoly_dvd (LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp F₁ F i hi hF.symm)

/-- If a surjective linear map `π` carries a pure endomorphism `F` onto `F₂`, then `F₂` is pure of
the same weight. -/
theorem IsPure.of_surjective (h : IsPure q n F) {π : V →ₗ[K] V₂} (hπ : Function.Surjective π)
    (hF : π ∘ₗ F = F₂ ∘ₗ π) : IsPure q n F₂ :=
  h.of_charpoly_dvd (LinearMap.charpoly_dvd_of_surjective_of_comp_eq_comp F₂ F π hπ hF)

/-- If the characteristic polynomial of `F` is the product of those of `F₁` and `F₂`, then `F` is
pure of weight `n` exactly when `F₁` and `F₂` both are: the characteristic roots of `F` are those
of `F₁` together with those of `F₂`. -/
theorem isPure_iff_of_charpoly_eq_mul (h : F.charpoly = F₁.charpoly * F₂.charpoly) :
    IsPure q n F ↔ IsPure q n F₁ ∧ IsPure q n F₂ := by
  simp only [IsPure, h, aroots_mul (F₁.charpoly_monic.mul F₂.charpoly_monic).ne_zero,
    Multiset.mem_add, or_imp, forall_and]

/-- Suppose `q` is nonnegative and every exponent `d i` is positive.
If the characteristic polynomial of `F` is the product of the characteristic
polynomials of `A i` evaluated at `X ^ d i`, purity of `F` is equivalent to purity of
each `A i` at the same weight with residue size raised to `d i`. -/
theorem isPure_iff_of_charpoly_eq_prod_expand
    {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)] {A : ∀ i, End K (W i)} {d : ι → ℕ}
    (hd : ∀ i, d i ≠ 0) (hq : 0 ≤ q)
    (h : F.charpoly = ∏ i, expand K (d i) (A i).charpoly) :
    IsPure q n F ↔ ∀ i, IsPure (q ^ d i) n (A i) := by
  have hroots (α : AlgebraicClosure K) :
      α ∈ F.charpoly.aroots (AlgebraicClosure K) ↔
        ∃ i, α ^ d i ∈ (A i).charpoly.aroots (AlgebraicClosure K) := by
    rw [LinearMap.mem_aroots_charpoly_iff, h]
    simp only [LinearMap.mem_aroots_charpoly_iff, map_prod, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, expand_aeval]
  simp only [isPure_iff_forall_mem_aroots (AlgebraicClosure K)]
  constructor
  · intro hF i β hβ
    obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq β (Nat.pos_of_ne_zero (hd i))
    exact (isWeilNumber_pow_iff (hd i) hq).mpr (hF α ((hroots α).mpr ⟨i, hβ⟩))
  · intro hA α hα
    obtain ⟨i, hi⟩ := (hroots α).mp hα
    exact (isWeilNumber_pow_iff (hd i) hq).mp (hA i _ hi)

/-- **Purity along a short exact sequence.** Let `0 → V₁ --i--> V --π--> V₂ → 0` be exact, and
let `F₁`, `F`, `F₂` be endomorphisms commuting with `i` and `π`. Then `F` is pure of weight `n`
exactly when `F₁` and `F₂` both are. The sequence need not split. -/
theorem isPure_iff_of_exact {i : V₁ →ₗ[K] V} {π : V →ₗ[K] V₂} (hi : Function.Injective i)
    (hπ : Function.Surjective π) (hex : Function.Exact i π) (h₁ : F ∘ₗ i = i ∘ₗ F₁)
    (h₂ : π ∘ₗ F = F₂ ∘ₗ π) : IsPure q n F ↔ IsPure q n F₁ ∧ IsPure q n F₂ :=
  isPure_iff_of_charpoly_eq_mul (LinearMap.charpoly_eq_mul_of_exact hi hπ hex h₁ h₂)

/-- An endomorphism is pure of weight `n` exactly when its restriction to an invariant subspace
and the endomorphism it induces on the quotient both are. -/
theorem isPure_iff_restrict_and_mapQ (W : Submodule K V) (hW : W ≤ W.comap F) :
    IsPure q n F ↔ IsPure q n (F.restrict hW) ∧ IsPure q n (W.mapQ W F hW) :=
  isPure_iff_of_charpoly_eq_mul (LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W F hW)

/-- A direct sum of endomorphisms is pure of weight `n` exactly when both summands are. -/
@[simp]
theorem isPure_prodMap_iff : IsPure q n (F₁.prodMap F₂) ↔ IsPure q n F₁ ∧ IsPure q n F₂ :=
  isPure_iff_of_charpoly_eq_mul (LinearMap.charpoly_prodMap F₁ F₂)

end Extension

/-! ### Tensor products -/

/-- If `F` is pure of weight `n` and `G` of weight `m`, relative to the same `q`, then `F ⊗ G` is
pure of weight `n + m`: its characteristic roots are the products of those of `F` and `G`. -/
theorem IsPure.tensorProduct {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {G : End K W} (hF : IsPure q n F) (hG : IsPure q m G) :
    IsPure q (n + m) (TensorProduct.map F G) := by
  intro γ hγ
  rw [LinearMap.aroots_charpoly_tensorProduct (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    Multiset.mem_map] at hγ
  obtain ⟨⟨α, β⟩, hαβ, rfl⟩ := hγ
  rw [Multiset.mem_product] at hαβ
  exact (hF α hαβ.1).mul (hG β hαβ.2)

/-! ### Exterior powers -/

/-- If `F` is pure of weight `n` relative to `q > 1`, then `⋀ʳ F` is pure of weight `r * n`: its
characteristic roots are the products of the `r`-element sub-multisets of those of `F`. The
hypothesis `1 < q` is only needed for `r = 0`, where the sole characteristic root is `1`. -/
theorem IsPure.exteriorPower (hF : IsPure q n F) (hq : 1 < q) (r : ℕ) :
    IsPure q (r * n) (exteriorPower.map r F) := by
  intro γ hγ
  rw [LinearMap.aroots_charpoly_exteriorPower_map (IsAlgClosed.splits _), Multiset.mem_map] at hγ
  obtain ⟨s, hs, rfl⟩ := hγ
  rw [Multiset.mem_powersetCard] at hs
  rw [← hs.2]
  exact IsWeilNumber.multiset_prod hq fun α hα ↦ hF α (Multiset.mem_of_le hs.1 hα)

/-! ### Symmetric powers -/

/-- If `F` is pure of weight `n` relative to `q > 1`, then `Sym^r F` is pure of weight `r * n`: its
characteristic roots are the products of the unordered `r`-tuples of those of `F`, with
repetitions allowed. The hypothesis `1 < q` is only needed for `r = 0`, where the sole
characteristic root is `1`. -/
theorem IsPure.symmetricPower (hF : IsPure q n F) (hq : 1 < q) (r : ℕ) :
    IsPure q (r * n) (SymmetricPower.map (ι := Fin r) F) := by
  intro γ hγ
  obtain ⟨s, hs, rfl⟩ :=
    (F.mem_aroots_charpoly_symmetricPower_map_iff (IsAlgClosed.splits _) r).1 hγ
  have := IsWeilNumber.multiset_prod (s := (s : Multiset _)) hq fun α hα ↦
    hF α (hs α (Sym.mem_coe.1 hα))
  rwa [Sym.card_coe] at this

/-! ### Determinants -/

/-- If `F` is pure of weight `n` relative to `q > 1`, then its determinant is a Weil `q`-number of
weight `dim V * n`, being the product of the `dim V` characteristic roots of `F`. The hypothesis
`1 < q` is only needed for the zero space, where the determinant is `1`. -/
theorem IsPure.isWeilNumber_det (hF : IsPure q n F) (hq : 1 < q) :
    IsWeilNumber q (finrank K V * n) (LinearMap.det F) := by
  rw [← isWeilNumber_map_iff (algebraMap K (AlgebraicClosure K)),
    LinearMap.algebraMap_det_eq_prod_aroots_charpoly _ (IsAlgClosed.splits _),
    ← F.card_aroots_charpoly (AlgebraicClosure K)]
  exact IsWeilNumber.multiset_prod hq hF

/-! ### Examples -/

/- A Jordan block `[[q, 1], [0, q]]` with `1 < q` rational is pure of weight `2` relative to `q`
and is not semisimple: purity does not see Jordan blocks. -/
example {q : ℚ} (hq : 1 < q) :
    IsPure (q : ℝ) 2 (Matrix.toLin' !![(q : K), 1; 0, q]) ∧
      ¬Module.End.IsSemisimple (Matrix.toLin' !![(q : K), 1; 0, q]) := by
  refine ⟨fun α hα ↦ ?_, fun hs ↦ ?_⟩
  · have hpoly : (Matrix.toLin' !![(q : K), 1; 0, q]).charpoly = (X - C (q : K)) ^ 2 := by
      rw [Matrix.toLin'_apply', Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two]
      simp only [Matrix.trace_fin_two_of, map_add, Matrix.det_fin_two_of, mul_zero, sub_zero,
        map_mul]
      ring
    rw [hpoly, aroots_pow, aroots_X_sub_C, Multiset.mem_nsmul_of_ne_zero two_ne_zero,
      Multiset.mem_singleton] at hα
    rw [hα, map_ratCast]
    exact isWeilNumber_ratCast hq
  · have hN : Matrix.toLin' !![(q : K), 1; 0, q] - algebraMap K (End K (Fin 2 → K)) q =
        Matrix.toLin' !![0, 1; 0, 0] := by
      ext v i
      fin_cases v <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hnil : IsNilpotent (Matrix.toLin' !![(0 : K), 1; 0, 0]) := by
      refine ⟨2, ?_⟩
      ext v i
      fin_cases v <;> fin_cases i <;> simp [sq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil
      (hN ▸ (Module.End.isSemisimple_sub_algebraMap_iff.mpr hs))
    have := congrArg (fun f ↦ f (Pi.single 1 1) 0) h0
    simp at this

/- The matrix `[[0, -q], [1, 0]]` on `ℚ²`, for rational `q > 1`, has characteristic polynomial
`X² + q`. Its characteristic roots `± i √q` lie in an algebraic closure of `ℚ`, not in `ℚ`, and
are Weil `q`-numbers of weight `1`, so it is pure of weight `1`. -/
example {q : ℚ} (hq : 1 < q) : IsPure (q : ℝ) 1 (Matrix.toLin' !![0, -q; 1, 0]) := by
  have hpoly : (Matrix.toLin' !![0, -q; 1, 0]).charpoly = X ^ 2 + C q := by
    rw [Matrix.toLin'_apply', Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two]
    simp
  intro α hα
  rw [hpoly, mem_aroots'] at hα
  have hα2 : α ^ 2 = ((-q : ℚ) : AlgebraicClosure ℚ) := by
    have := hα.2
    simp only [map_add, map_pow, aeval_X, aeval_C, eq_ratCast] at this
    push_cast
    linear_combination this
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (zero_lt_one.trans hq).le
  rw [← isWeilNumber_pow_iff two_ne_zero hq0, hα2]
  refine IsWeilNumber.of_aeval_eq_zero (P := X - C (-q)) ?_ (X_sub_C_ne_zero _) (by simp)
    fun z hz ↦ ?_
  · exact one_lt_pow₀ (by exact_mod_cast hq) two_ne_zero
  · rw [aroots_X_sub_C, Multiset.mem_singleton] at hz
    rw [hz, eq_ratCast, Complex.norm_ratCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
    norm_num [abs_of_pos (zero_lt_one.trans hq), (zero_lt_one.trans hq).le]

/- `diag(1, q)`, for rational `q > 1`, is pure of no weight relative to `q`: its eigenvalues `1`
and `q` have weights `0` and `2`. -/
example {q : ℚ} (hq : 1 < q) (n : ℤ) : ¬IsPure (q : ℝ) n (Matrix.toLin' !![(1 : K), 0; 0, q]) := by
  intro h
  have hroot (a : K) (ha : a = 1 ∨ a = q) :
      a ∈ (Matrix.toLin' !![(1 : K), 0; 0, q]).charpoly.aroots K := by
    rw [LinearMap.mem_aroots_charpoly_iff, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin,
        Matrix.charpoly_fin_two]
    rcases ha with rfl | rfl
    · simp
    · simp only [Matrix.trace_fin_two_of, map_add, map_one, Matrix.det_fin_two_of, one_mul,
        mul_zero, sub_zero, coe_aeval_eq_eval, eval_add, eval_sub, eval_pow, eval_X, eval_mul,
        eval_one, eval_C]
      ring
  have h1 := (h.isWeilNumber_of_mem_aroots (hroot 1 (.inl rfl))).unique
    (isWeilNumber_one (by exact_mod_cast hq))
  have h2 := (h.isWeilNumber_of_mem_aroots (hroot q (.inr rfl))).unique
    (isWeilNumber_ratCast hq)
  omega

/- The zero space is pure of every weight. -/
example : IsPure q n (0 : End K (Fin 0 → K)) := isPure_of_subsingleton

end TauCeti
