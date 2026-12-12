/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.RootChain.UnitaryStrings
import TauCeti.Data.Multiset.Fintype
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Satake parameters of unitary and complementary strings

The unitary and complementary block patterns come from Tadić's classification (Theorem D).
We take the blocks as input. A length-`m` block with character value `z` and real twist `s`
contributes the unramified parameters `z q^((m-1)/2-s-j)` for `0 ≤ j < m`. For `0 < q`, the
Hecke normalization multiplies each by `q^((n-1)/2)`. We compute the resulting string tops,
their norms and arguments, and the multiset of roots of a family with finitely many positions
in total. There may be infinitely many empty blocks.

For `0 < q`, each block position contributes one linear factor in
`TauCeti.glnHeckePolynomial_satakeBlockEigenvalues` and one root occurrence in
`TauCeti.roots_glnHeckePolynomial_satakeBlockEigenvalues`. The block factorization determines
the eigenvalue tuple by `TauCeti.glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_satakeBlockEigenvalues`.
The theorem `TauCeti.roots_glnHeckePolynomial_satakeBlockEigenvalues_eq_sum` groups the roots
by occupied block, preserving multiplicities even when roots coincide.

These results specialize `TauCeti.glnHeckePolynomial_pow_mul_esymm`, its converse and
`Polynomial.roots_prod_X_sub_C_map`. The top criteria then give
`TauCeti.HasTadicStringDecomposition` for the upward root-chain bounds. This membership
statement does not record multiplicities or pair complementary strings.

## References

* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. Éc. Norm. Supér. (4) 19 (1986), 335–382,
  Theorem D.
-/

public section

open Polynomial

namespace TauCeti

/-- The normalized top formula for a length-`m` block with character value `z` and twist
`s` in rank `N`. For `0 < q` and `0 < m`, this is the normalized root at position zero. -/
noncomputable def satakeStringTop (q : ℝ) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) : ℂ :=
  z * (q ^ (((N : ℝ) + m - 2) / 2 - s) : ℝ)

variable {q : ℝ} {N : ℤ} {m : ℕ} {z : ℂ} {s : ℝ}

/-- Explicit value of the normalized string top. -/
theorem satakeStringTop_def (q : ℝ) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) :
    satakeStringTop q N m z s = z * (q ^ (((N : ℝ) + m - 2) / 2 - s) : ℝ) :=
  (rfl)

/-- For `0 < q`, normalization and the real twist preserve the character's argument. -/
@[simp]
theorem arg_satakeStringTop (hq : 0 < q) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) :
    (satakeStringTop q N m z s).arg = z.arg := by
  rw [satakeStringTop_def]
  exact Complex.arg_mul_ofReal z (Real.rpow_pos_of_pos hq _)

/-- For `0 ≤ q`, the squared norm of a string top is the squared norm of the character value
times the scale factor determined by the rank, length and twist. -/
theorem norm_sq_satakeStringTop (hq : 0 ≤ q) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) :
    ‖satakeStringTop q N m z s‖ ^ 2 = ‖z‖ ^ 2 * q ^ ((N : ℝ) + m - 2 - 2 * s) := by
  simp only [satakeStringTop_def, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.rpow_nonneg hq _)]
  rw [← Real.rpow_mul_natCast hq]
  congr 2
  push_cast
  ring

/-- For `0 ≤ q` and `‖z‖ = 1`, an untwisted block gives a unitary string. -/
theorem isUnitaryRootString_satakeStringTop (hq : 0 ≤ q) (hz : ‖z‖ = 1) (N : ℤ) (m : ℕ) :
    IsUnitaryRootString q N (satakeStringTop q N m z 0) m := by
  rw [isUnitaryRootString_iff, norm_sq_satakeStringTop hq, ← Real.rpow_intCast]
  simp [hz]

/-- For `1 < q` and `‖z‖ = 1`, either sign of a nonzero twist of magnitude less than one half
gives a complementary-series string. -/
theorem isComplementaryRootString_satakeStringTop (hq : 1 < q) (hz : ‖z‖ = 1)
    (hs : |s| < 1 / 2) (hs₀ : s ≠ 0) (N : ℤ) (m : ℕ) :
    IsComplementaryRootString q N (satakeStringTop q N m z s) m := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  rw [isComplementaryRootString_iff, norm_sq_satakeStringTop hq₀.le, hz, one_pow, one_mul]
  simp only [← Real.rpow_intCast, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one]
  obtain ⟨hl, hu⟩ := abs_lt.mp hs
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hq (by linarith),
    Real.rpow_lt_rpow_of_exponent_lt hq (by linarith), ?_⟩
  intro he
  exact hs₀ (by linarith [(Real.rpow_right_inj hq₀ hq.ne').mp he])

/-- For `0 < q`, opposite twists cancel in the product of the squared norms of two tops
with the same length and character value. -/
theorem norm_sq_satakeStringTop_mul_norm_sq_satakeStringTop_neg (hq : 0 < q)
    (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) :
    ‖satakeStringTop q N m z s‖ ^ 2 * ‖satakeStringTop q N m z (-s)‖ ^ 2 =
      ‖z‖ ^ 4 * q ^ (2 * (N + (m : ℤ) - 2)) := by
  rw [norm_sq_satakeStringTop hq.le, norm_sq_satakeStringTop hq.le, mul_mul_mul_comm,
    ← Real.rpow_add hq, ← Real.rpow_intCast]
  congr 1
  · ring
  · congr 1
    push_cast
    ring

/-- The root multiset of one block in rank `N`, with one occurrence for every position
`0 ≤ j < m` and no occurrences when `m = 0`. -/
noncomputable def satakeBlockRoots (q : ℝ) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) : Multiset ℂ :=
  ∑ j : Fin m, {satakeStringTop q N m z s * (q : ℂ) ^ (-((j : ℕ) : ℤ))}

/-- Each position contributes a singleton to the multiset, even if some roots coincide. -/
theorem satakeBlockRoots_def (q : ℝ) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) :
    satakeBlockRoots q N m z s =
      ∑ j : Fin m, {satakeStringTop q N m z s * (q : ℂ) ^ (-((j : ℕ) : ℤ))} :=
  (rfl)

/-- An empty block contributes no roots. -/
@[simp]
theorem satakeBlockRoots_zero (q : ℝ) (N : ℤ) (z : ℂ) (s : ℝ) :
    satakeBlockRoots q N 0 z s = 0 := by
  simp [satakeBlockRoots_def]

/-- The number of roots of a block, counted with multiplicity, is its length. -/
@[simp]
theorem card_satakeBlockRoots (q : ℝ) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) :
    (satakeBlockRoots q N m z s).card = m := by
  simp [satakeBlockRoots_def, Multiset.card_sum]

/-- Forgetting the multiplicities of a block recovers the string used in the root-chain
bounds. -/
@[simp]
theorem toFinset_satakeBlockRoots (q : ℝ) (N : ℤ) (m : ℕ) (z : ℂ) (s : ℝ) :
    (satakeBlockRoots q N m z s).toFinset = rootString q (satakeStringTop q N m z s) m := by
  ext x
  simp [satakeBlockRoots_def, Fin.exists_iff, eq_comm]

section Blocks

variable {ι : Type*} {n : ℕ} {lengths : ι → ℕ}

/-- The Satake parameter of a position in a family of blocks. The second index counts
downwards from the top of each string, starting at zero. -/
noncomputable def satakeBlockParameter (q : ℝ) (z : ι → ℂ) (s : ι → ℝ)
    (x : Σ a, Fin (lengths a)) : ℂ :=
  z x.1 * (q ^ (((lengths x.1 : ℝ) - 1) / 2 - s x.1 - (x.2 : ℕ)) : ℝ)

/-- The Hecke eigenvalues obtained by the normalized Satake substitution on a block family.
The equivalence `e` lists the positions of all blocks in any order. -/
noncomputable def satakeBlockEigenvalues (q : ℝ) (z : ι → ℂ) (s : ι → ℝ)
    (e : Fin n ≃ Σ a, Fin (lengths a)) (i : Fin (n + 1)) : ℂ :=
  (Real.sqrt q : ℂ) ^ ((i : ℕ) * (n - i)) *
    (Finset.univ.val.map (satakeBlockParameter q z s ∘ e)).esymm i

variable (z : ι → ℂ) (s : ι → ℝ) (e : Fin n ≃ Σ a, Fin (lengths a))

/-- The unnormalized value at a given block position. -/
theorem satakeBlockParameter_apply (q : ℝ) (x : Σ a, Fin (lengths a)) :
    satakeBlockParameter q z s x =
      z x.1 * (q ^ (((lengths x.1 : ℝ) - 1) / 2 - s x.1 - (x.2 : ℕ)) : ℝ) :=
  (rfl)

/-- The eigenvalue at index `i` is a normalized elementary symmetric sum. -/
theorem satakeBlockEigenvalues_apply (q : ℝ) (i : Fin (n + 1)) :
    satakeBlockEigenvalues q z s e i = (Real.sqrt q : ℂ) ^ ((i : ℕ) * (n - i)) *
      (Finset.univ.val.map (satakeBlockParameter q z s ∘ e)).esymm i :=
  (rfl)

/-- For `0 < q`, the normalized Satake parameter equals the root at the same position in
the block's string. -/
theorem rpow_mul_satakeBlockParameter (hq : 0 < q) (N : ℤ) (x : Σ a, Fin (lengths a)) :
    (q ^ (((N : ℝ) - 1) / 2) : ℝ) * satakeBlockParameter q z s x =
      satakeStringTop q N (lengths x.1) (z x.1) (s x.1) * (q : ℂ) ^ (-((x.2 : ℕ) : ℤ)) := by
  rw [satakeBlockParameter_apply, satakeStringTop_def]
  let t := ((N : ℝ) + lengths x.1 - 2) / 2 - s x.1
  have hpow : q ^ t / q ^ (x.2 : ℕ) =
      q ^ (((N : ℝ) - 1) / 2) *
        q ^ (((lengths x.1 : ℝ) - 1) / 2 - s x.1 - (x.2 : ℕ)) := by
    rw [← Real.rpow_sub_natCast hq.ne', ← Real.rpow_add hq]
    congr 1
    dsimp only [t]
    ring
  symm
  calc
    _ = z x.1 * (q ^ t : ℝ) * (↑((q ^ (x.2 : ℕ))⁻¹) : ℂ) := by
      simp only [t, zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow]
    _ = z x.1 * (↑(q ^ t / q ^ (x.2 : ℕ)) : ℂ) := by
      rw [mul_assoc, ← Complex.ofReal_mul, ← div_eq_mul_inv]
    _ = _ := by
      rw [congrArg Complex.ofReal hpow, Complex.ofReal_mul]
      ac_rfl

/-- The zeroth Hecke eigenvalue is one for every block family and scale. -/
@[simp]
theorem satakeBlockEigenvalues_zero (q : ℝ) : satakeBlockEigenvalues q z s e 0 = 1 := by
  simp [satakeBlockEigenvalues_apply]

/-- Reordering the positions does not change any Hecke eigenvalue. -/
theorem satakeBlockEigenvalues_eq (q : ℝ) (e' : Fin n ≃ Σ a, Fin (lengths a)) :
    satakeBlockEigenvalues q z s e = satakeBlockEigenvalues q z s e' := by
  have h : Finset.univ.val.map (satakeBlockParameter q z s ∘ e) =
      Finset.univ.val.map (satakeBlockParameter q z s ∘ e') :=
    Multiset.map_univ_val_eq_of_equiv (e.trans e'.symm) fun i ↦ by simp
  funext i
  rw [satakeBlockEigenvalues_apply, satakeBlockEigenvalues_apply, h]

/-- For `0 < q`, a Hecke tuple is the Satake tuple exactly when its polynomial factors
over all block positions with the specified normalized roots. -/
theorem glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_satakeBlockEigenvalues (hq : 0 < q)
    (T : Fin (n + 1) → ℂ) :
    glnHeckePolynomial n (q : ℂ) T =
      ∏ x ∈ Finset.univ.map e.toEmbedding,
        (X - C (satakeStringTop q n (lengths x.1) (z x.1) (s x.1) *
          (q : ℂ) ^ (-((x.2 : ℕ) : ℤ)))) ↔
      T = satakeBlockEigenvalues q z s e := by
  have hu : IsUnit (Real.sqrt q : ℂ) :=
    isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')
  have h := glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_pow_mul_esymm hu
    (z := satakeBlockParameter q z s ∘ e) (T := T)
  rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le] at h
  rw [funext (satakeBlockEigenvalues_apply z s e q), funext_iff, ← h, Finset.prod_map]
  refine iff_of_eq (congrArg (glnHeckePolynomial n (q : ℂ) T = ·) ?_)
  symm
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hn : 1 ≤ n := Fin.pos j
  have hsqrt : Real.sqrt q ^ (n - 1) = q ^ ((((n : ℤ) : ℝ) - 1) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ hq.le, ← Real.rpow_natCast]
    simp [Nat.cast_sub hn]
  rw [Function.comp_apply, Equiv.coe_toEmbedding, ← Complex.ofReal_pow, hsqrt,
    rpow_mul_satakeBlockParameter z s hq]

/-- For `0 < q`, the Hecke polynomial factors into one linear factor per block position.
The enumeration `e` supplies the finite set of all positions. -/
theorem glnHeckePolynomial_satakeBlockEigenvalues (hq : 0 < q) :
    glnHeckePolynomial n (q : ℂ) (satakeBlockEigenvalues q z s e) =
      ∏ x ∈ Finset.univ.map e.toEmbedding,
        (X - C (satakeStringTop q n (lengths x.1) (z x.1) (s x.1) *
          (q : ℂ) ^ (-((x.2 : ℕ) : ℤ)))) :=
  (glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_satakeBlockEigenvalues z s e hq _).mpr rfl

/-- For `0 < q`, the root multiset keeps every position, including coincidences between
different strings. -/
theorem roots_glnHeckePolynomial_satakeBlockEigenvalues (hq : 0 < q) :
    (glnHeckePolynomial n (q : ℂ) (satakeBlockEigenvalues q z s e)).roots =
      (Finset.univ.map e.toEmbedding).val.map fun x ↦
        satakeStringTop q n (lengths x.1) (z x.1) (s x.1) * (q : ℂ) ^ (-((x.2 : ℕ) : ℤ)) := by
  rw [glnHeckePolynomial_satakeBlockEigenvalues z s e hq]
  exact roots_prod_X_sub_C_map _ _

/-- For `0 < q`, the roots are the sum of the root multisets of the occupied blocks.
Projecting the enumerated positions onto their first indices selects each such block once,
even when the family has infinitely many empty blocks. -/
theorem roots_glnHeckePolynomial_satakeBlockEigenvalues_eq_sum [DecidableEq ι] (hq : 0 < q) :
    (glnHeckePolynomial n (q : ℂ) (satakeBlockEigenvalues q z s e)).roots =
      ∑ a ∈ (Finset.univ.map e.toEmbedding).image Sigma.fst,
        satakeBlockRoots q n (lengths a) (z a) (s a) := by
  have hpositions : ((Finset.univ.map e.toEmbedding).image Sigma.fst).sigma
      (fun a ↦ (Finset.univ : Finset (Fin (lengths a)))) = Finset.univ.map e.toEmbedding := by
    ext x
    have hx : x ∈ Finset.univ.map e.toEmbedding := Finset.mem_map_equiv.mpr (Finset.mem_univ _)
    exact iff_of_true (Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩) hx
  rw [roots_glnHeckePolynomial_satakeBlockEigenvalues z s e hq,
    ← Multiset.sum_map_singleton (Multiset.map _ _), Multiset.map_map, Finset.sum_map_val]
  simp only [satakeBlockRoots_def, Finset.sum_sigma', hpositions, Function.comp_apply]

/-- For `0 < q`, suppose `‖z a‖ = 1` on occupied blocks. All twists at `q = 1` and all zero
twists give unitary strings. For the other occupied blocks, assume `1 < q` and
`|s a| < 1 / 2`. This gives the string membership needed for the upward root-chain bounds
without a pairing assumption on the twists. -/
theorem hasTadicStringDecomposition_glnHeckePolynomial_satakeBlockEigenvalues
    (hq : 0 < q) (hz : ∀ a, 0 < lengths a → ‖z a‖ = 1)
    (hs : ∀ a, 0 < lengths a → q ≠ 1 → s a ≠ 0 → 1 < q ∧ |s a| < 1 / 2) :
    HasTadicStringDecomposition q n (glnHeckePolynomial n (q : ℂ)
      (satakeBlockEigenvalues q z s e)) := by
  let _ := Fintype.ofEquiv (Fin n) e
  rw [glnHeckePolynomial_satakeBlockEigenvalues z s e hq, Finset.map_univ_equiv]
  apply hasTadicStringDecomposition_prod_X_sub_C
    (fun a ↦ satakeStringTop q n (lengths a) (z a) (s a))
  intro a ha
  by_cases hq₁ : q = 1
  · left
    rw [isUnitaryRootString_iff, norm_sq_satakeStringTop hq.le]
    simp [hz a ha, hq₁]
  by_cases hsa : s a = 0
  · rw [hsa]
    exact Or.inl (isUnitaryRootString_satakeStringTop hq.le (hz a ha) _ _)
  obtain ⟨hq', hs'⟩ := hs a ha hq₁ hsa
  exact Or.inr (isComplementaryRootString_satakeStringTop hq' (hz a ha) hs' hsa _ _)

end Blocks

end TauCeti
