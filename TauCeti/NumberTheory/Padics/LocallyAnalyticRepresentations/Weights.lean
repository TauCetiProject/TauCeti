/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import TauCeti.NumberTheory.Padics.NormUnitPartCharacter
public import TauCeti.Order.Preorder.Finite
public import TauCeti.RingTheory.AlgebraicCharacter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin

/-!
# Weights and twists of the locally analytic principal series of `GL_n`

Let `L` be a finite extension of `ℚ_p` and `E` a coefficient field receiving all `[L : ℚ_p]`
embeddings `σ : L → E`. Ding's description of the locally analytic principal series of
`GL_n(L)` attached to smooth characters `φ = (φ_i)` of `Lˣ` and Hodge–Tate–Sen weights
`h = (h_{i,σ})` uses the following weights and characters of the diagonal torus `T(L) = (Lˣ)ⁿ`,
indexed here from `0`:

* the shift `θ = (0, -1, …, 1 - n)` (`TauCeti.weightShift`), and for a standard parabolic `P`
  with Levi blocks of sizes `n_1, …, n_r` the shift `θ^P`, constant on each block and equal to
  `-(n_1 + ⋯ + n_{k-1})` on the `k`-th one (`TauCeti.blockShift`); `θ^B = θ`;
* the weight `λ = h - θ`, `λ_{i,σ} = h_{i,σ} + i` (`TauCeti.shiftedWeight`), which is dominant
  exactly when `h` is strictly dominant, since the weights are integers;
* the twist `η = 1 ⊠ |·|_L ⊠ ⋯ ⊠ |·|_L^{n-1} = |·|_L⁻¹ ∘ θ` (`TauCeti.principalSeriesTwist`),
  where `|·|_L = |N_{L/ℚ_p}(·)|_p` is `TauCeti.normAbsCharacter`.

The algebraic character `z^μ` of `T(L)` is the tuple of the algebraic characters
`x ↦ ∏_σ σ(x) ^ μ_{i,σ}` of `Lˣ` (`TauCeti.algebraicCharacter`). The main result is the identity
of characters of `T(L)`

```text
η z^λ = z^h (ε⁻¹ ∘ θ),       ε = N_{L/ℚ_p} · |·|_L,
```

(`TauCeti.principalSeriesTwist_mul_algebraicCharacter_shiftedWeight`), which rewrites the
inducing character `φ η z^λ` of the principal series in terms of the Hodge–Tate–Sen weights `h`
and the cyclotomic character `ε` (`TauCeti.normUnitPartCharacter`). It rests on the norm being
the algebraic character with exponent `1` at every embedding (`TauCeti.algebraicCharacter_one`),
which needs `E` to receive all embeddings of `L`. Its coordinatewise form,
`(|·|_L⁻¹) ^ c z^{k - c} = z^k (ε⁻¹) ^ c` for an integer `c`
(`TauCeti.inv_normAbsCharacter_zpow_mul_algebraicCharacter_sub`), also gives the block twists
`ε⁻¹ ∘ θ^P`.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.1 and §3.1.1–3.1.2.
-/

public section

noncomputable section

namespace TauCeti

section Shift

variable {ι κ : Type*} [Fintype ι] [Preorder κ] [DecidableLT κ]

/-- The shift `θ^P` of a parabolic with blocks given by `b : ι → κ`: its value at `i` is minus the
number of indices in blocks strictly before the block of `i`, the strict rank
`TauCeti.strictRank b i`. For the standard parabolic of
`GL_n` with Levi blocks of sizes `n_1, …, n_r`, read through the monotone block map, it is
`-(n_1 + ⋯ + n_{k-1})` on the `k`-th block. -/
def blockShift (b : ι → κ) (i : ι) : ℤ :=
  -(strictRank b i : ℤ)

/-- The value of `θ^P` at `i` is minus the number of indices in earlier blocks. -/
theorem blockShift_apply (b : ι → κ) (i : ι) :
    blockShift b i = -(strictRank b i : ℤ) :=
  (rfl)

/-- `θ^P` is constant on each block. -/
theorem blockShift_eq_of_eq {b : ι → κ} {i j : ι} (h : b i = b j) :
    blockShift b i = blockShift b j := by
  simp only [blockShift_apply, strictRank_def, h]

/-- For a single block, the parabolic of `G` itself, `θ^G = 0`. -/
@[simp]
theorem blockShift_of_subsingleton [Subsingleton κ] (b : ι → κ) : blockShift b = 0 := by
  ext i
  simp [blockShift_apply, strictRank_def, Subsingleton.elim (b _) (b i)]

end Shift

section WeightShift

variable {n : ℕ}

/-- Ding's shift `θ = (0, -1, …, 1 - n)` for `GL_n`, indexed from `0`: `θ_i = -i`. -/
def weightShift (n : ℕ) (i : Fin n) : ℤ :=
  -(i : ℤ)

/-- `θ_i = -i`. -/
@[simp]
theorem weightShift_apply (i : Fin n) : weightShift n i = -(i : ℤ) :=
  (rfl)

/-- The shift `θ^B` of the Borel subgroup, whose blocks are the single positions, is `θ`. -/
@[simp]
theorem blockShift_id : blockShift (id : Fin n → Fin n) = weightShift n := by
  ext i
  rw [blockShift_apply, weightShift_apply, strictRank_def]
  simp only [id_eq]
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- The entries of `θ` add up to `-n(n-1)/2`. -/
theorem sum_weightShift (n : ℕ) : ∑ i, weightShift n i = -(n.choose 2 : ℤ) := by
  simp only [weightShift_apply, Finset.sum_neg_distrib, neg_inj]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℤ)) n, ← Nat.cast_sum, Finset.sum_range_id,
    Nat.choose_two_right]

end WeightShift

section ShiftedWeight

variable {n : ℕ} {ι : Type*}

/-- The weight `λ = h - θ` attached to the Hodge–Tate–Sen weights `h = (h_{i,σ})`:
`λ_{i,σ} = h_{i,σ} - θ_i`, the highest weight of the algebraic representation in the locally
algebraic representation attached to `h`. -/
def shiftedWeight (h : Fin n → ι → ℤ) (i : Fin n) (σ : ι) : ℤ :=
  h i σ - weightShift n i

/-- `λ_{i,σ} = h_{i,σ} + i`. -/
@[simp]
theorem shiftedWeight_apply (h : Fin n → ι → ℤ) (i : Fin n) (σ : ι) :
    shiftedWeight h i σ = h i σ + i := by
  rw [shiftedWeight, weightShift_apply, sub_neg_eq_add]

/-- **`λ = h - θ` is dominant exactly when `h` is strictly dominant.** At each embedding `σ`,
`λ_{·,σ}` is antitone if and only if `h_{·,σ}` is strictly antitone: for integers,
`h_{i+1,σ} < h_{i,σ}` means `h_{i+1,σ} + (i + 1) ≤ h_{i,σ} + i`. Read backwards, `h = λ + θ`
is the sequence `TauCeti.DominantWeight.rhoShift` of the dominant weight `λ`. -/
theorem antitone_shiftedWeight_iff {h : Fin n → ι → ℤ} {σ : ι} :
    Antitone (fun i ↦ shiftedWeight h i σ) ↔ StrictAnti fun i ↦ h i σ := by
  rcases n with _ | n
  · exact ⟨fun _ i ↦ i.elim0, fun _ i ↦ i.elim0⟩
  rw [Fin.antitone_iff_succ_le, Fin.strictAnti_iff_succ_lt]
  refine forall_congr' fun i ↦ ?_
  simp only [shiftedWeight_apply, Fin.val_succ, Fin.val_castSucc]
  push_cast
  omega

/-- At each embedding the entries of `λ = h - θ` add up to those of `h` plus `n(n-1)/2`. -/
theorem sum_shiftedWeight (h : Fin n → ι → ℤ) (σ : ι) :
    ∑ i, shiftedWeight h i σ = ∑ i, h i σ + (n.choose 2 : ℤ) := by
  simp only [shiftedWeight, Finset.sum_sub_distrib, sum_weightShift, sub_neg_eq_add]

end ShiftedWeight

section Twist

variable (p : ℕ) [Fact p.Prime] (L E : Type*) [Ring L] [Algebra ℚ_[p] L] [CommRing E]
  [Algebra ℚ_[p] E]

/-- The twist `η = 1 ⊠ |·|_L ⊠ ⋯ ⊠ |·|_L^{n-1}` of the diagonal torus of `GL_n(L)`, indexed from
`0`, with `|·|_L = |N_{L/ℚ_p}(·)|_p`. It is `|·|_L⁻¹ ∘ θ`
(`TauCeti.principalSeriesTwist_eq_zpow_weightShift`). -/
def principalSeriesTwist (n : ℕ) (i : Fin n) : Lˣ →* Eˣ :=
  normAbsCharacter p L E ^ (i : ℕ)

variable {p L E}

/-- `η_i = |·|_L ^ i`. -/
@[simp]
theorem principalSeriesTwist_apply {n : ℕ} (i : Fin n) :
    principalSeriesTwist p L E n i = normAbsCharacter p L E ^ (i : ℕ) :=
  (rfl)

/-- `η = |·|_L⁻¹ ∘ θ`: `η_i = (|·|_L⁻¹) ^ θ_i`. -/
theorem principalSeriesTwist_eq_zpow_weightShift {n : ℕ} (i : Fin n) :
    principalSeriesTwist p L E n i = (normAbsCharacter p L E)⁻¹ ^ weightShift n i := by
  refine MonoidHom.ext fun x ↦ ?_
  simp [principalSeriesTwist_apply]

variable (p L E) in
/-- The product of the entries of `η` is `|·|_L ^ (n(n-1)/2)`: the twist `η` restricts to the
centre `Lˣ` of `GL_n(L)` as `|·|_L ^ (n(n-1)/2)`. -/
theorem prod_principalSeriesTwist (n : ℕ) :
    ∏ i, principalSeriesTwist p L E n i = normAbsCharacter p L E ^ n.choose 2 := by
  simp only [principalSeriesTwist_apply, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, Finset.sum_range_id, Nat.choose_two_right]

end Twist

section Characters

variable {p : ℕ} [Fact p.Prime] {L E : Type*} [Field L] [Algebra ℚ_[p] L] [Field E]
  [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] L] [Fintype (L →ₐ[ℚ_[p]] E)]

/-- **The norm twist of an algebraic character.** If `E` receives all `[L : ℚ_p]` embeddings of
`L`, then for exponents `k` and an integer `c`, `(|·|_L⁻¹) ^ c z^{k - c} = z^k (ε⁻¹) ^ c`, where
`ε = N_{L/ℚ_p} · |·|_L`: the norm is the algebraic character with every exponent `1`. -/
theorem inv_normAbsCharacter_zpow_mul_algebraicCharacter_sub
    (hE : Fintype.card (L →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] L)
    (k : (L →ₐ[ℚ_[p]] E) → ℤ) (c : ℤ) :
    (normAbsCharacter p L E)⁻¹ ^ c * algebraicCharacter ℚ_[p] L E (fun σ ↦ k σ - c) =
      algebraicCharacter ℚ_[p] L E k * (normUnitPartCharacter p L E)⁻¹ ^ c := by
  rw [normUnitPartCharacter_eq_mul_normAbsCharacter, ← algebraicCharacter_one hE]
  refine MonoidHom.ext fun x ↦ Units.ext ?_
  simp [algebraicCharacter_apply, zpow_sub, mul_zpow, Finset.prod_mul_distrib, Finset.prod_zpow]
  ring

/-- **`η z^λ = z^h (ε⁻¹ ∘ θ)`.** If `E` receives all `[L : ℚ_p]` embeddings of `L`, then for
Hodge–Tate–Sen weights `h` and `λ = h - θ`, the characters `η z^λ` and `z^h (ε⁻¹ ∘ θ)` of the
diagonal torus of `GL_n(L)` agree at every coordinate `i`:
`η_i z^{λ_i} = z^{h_i} (ε⁻¹) ^ θ_i`, with `ε = N_{L/ℚ_p} · |·|_L`. -/
theorem principalSeriesTwist_mul_algebraicCharacter_shiftedWeight
    (hE : Fintype.card (L →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] L) {n : ℕ}
    (h : Fin n → (L →ₐ[ℚ_[p]] E) → ℤ) (i : Fin n) :
    principalSeriesTwist p L E n i * algebraicCharacter ℚ_[p] L E (shiftedWeight h i) =
      algebraicCharacter ℚ_[p] L E (h i) * (normUnitPartCharacter p L E)⁻¹ ^ weightShift n i := by
  rw [principalSeriesTwist_eq_zpow_weightShift]
  exact inv_normAbsCharacter_zpow_mul_algebraicCharacter_sub hE (h i) (weightShift n i)

end Characters

end TauCeti
