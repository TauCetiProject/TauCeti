/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Minkowski
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic

/-!
# The isotropic subspace of a point high in a cusp

Let `V` be a hermitian space of dimension `n` over a CM field `E`, with an adelic frame of any
signs, `Λ_V` its lattice and `λ(V)` its first minimum (truncated at one). By Minkowski's second
theorem there is a basis of `E^n` in `Λ_V`, ordered by length and starting with a shortest vector,
the product of whose lengths is bounded in terms of `E` and `n` alone
(`TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_prod_vectorLength_sq_le`).

If `λ(V)` is small, the initial segments of such a basis span a nonzero isotropic subspace `A` and
its orthogonal complement, and the bounds for the lengths of the two spanning families have a
product less than `δ`, where `δ ^ n` is a constant times `λ(V)`.

## Main results

* `TauCeti.FramedHermitianSpace.exists_basis_prod_vectorLength_sq_lt_of_mul_firstMinimum_lt_one`:
  the short lattice basis.
* `TauCeti.FramedHermitianSpace.exists_short_isotropic_subspace_of_mul_firstMinimum_lt_one`: the
  isotropic subspace.

## Attribution

Adapted from `New.Space.nonempty_cuspFrame` and `New.Space.exists_height_le_or_cuspFrame` in
`src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Module NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type} {ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]
  [DecidableEq ι]

variable (E ι) in
/-- **A short lattice basis at a point high in a cusp.** There is `κ ≥ 1`, depending only on `E`
and `ι`, with the following property. Let `V` be a hermitian space with an adelic frame and
`κ λ(V) < 1`. Then `n = m + 2`, and there are a basis `b` of `E^n` in `Λ_V` ordered by length `ℓ`
and `0 < δ < 1` with `δ ^ n = κ λ(V)` and `(ℓ (b 0) * ∏ j, ℓ (b j)) ^ 2 < δ ^ (m + 3)`. -/
theorem exists_basis_prod_vectorLength_sq_lt_of_mul_firstMinimum_lt_one :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {s : ι → ℤˣ} (V : FramedHermitianSpace E s), κ * V.firstMinimum < 1 →
      ∃ (m : ℕ) (b : Basis (Fin (m + 2)) E (ι → E)) (δ : ℝ), Fintype.card ι = m + 2 ∧
        (∀ j, b j ∈ V.lattice) ∧ Monotone (V.vectorLength ∘ b) ∧ 0 < δ ∧ δ < 1 ∧
        δ ^ Fintype.card ι = κ * V.firstMinimum ∧
        (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < δ ^ (m + 3) := by
  set D : ℝ := (Fintype.card (InfinitePlace E) * Fintype.card ι * rootDiscr E) ^ Fintype.card ι
  refine ⟨max 1 √D, le_max_left _ _, fun {s} V hV ↦ ?_⟩
  set κ := max 1 √D
  have hmin := V.firstMinimum_pos
  have _ : 0 < κ := by positivity
  have hlt : V.firstMinimum < 1 :=
    (le_mul_of_one_le_left hmin.le (le_max_left 1 √D)).trans_lt hV
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (V.two_le_card_of_firstMinimum_lt_one hlt)
  obtain ⟨b, hb, hmono, hb₀, hprod⟩ := V.exists_basis_mem_lattice_prod_vectorLength_sq_le hm
  have hn₀ : Fintype.card ι ≠ 0 := by omega
  -- `δ` is the `n`-th root of `κ λ(V)`
  set δ : ℝ := (κ * V.firstMinimum) ^ ((Fintype.card ι : ℝ)⁻¹)
  have hδ : 0 < δ := by positivity
  have hδ_pow : δ ^ Fintype.card ι = κ * V.firstMinimum :=
    Real.rpow_inv_natCast_pow (by positivity) hn₀
  have hδ₁ : δ < 1 := (pow_lt_one_iff_of_nonneg hδ.le hn₀).1 (hδ_pow ▸ hV)
  have hD : D ≤ κ ^ 2 := Real.sqrt_le_left (by positivity) |>.1 (le_max_right 1 √D)
  refine ⟨m, b, δ, hm, hb, hmono, hδ, hδ₁, hδ_pow, ?_⟩
  calc _ = V.firstMinimum ^ 2 * (∏ j, V.vectorLength (b j)) ^ 2 := by rw [hb₀ hlt, mul_pow]
    _ ≤ V.firstMinimum ^ 2 * κ ^ 2 :=
      mul_le_mul_of_nonneg_left (hprod.trans hD) (sq_nonneg _)
    _ = δ ^ (Fintype.card ι * 2) := by rw [pow_mul, hδ_pow]; ring
    _ < δ ^ (m + 3) := pow_lt_pow_right_of_lt_one₀ hδ hδ₁ (by omega)

variable (E ι) in
/-- **The isotropic subspace of a point high in a cusp.** There is `κ > 0`, depending only on `E`
and `ι`, with the following property. Let `V` be a hermitian space with an adelic frame and
`κ λ(V) < 1`. Then there are `0 < δ ≤ 1` with `δ ^ n = κ λ(V)` and a nonzero isotropic subspace
`A` of `E^n` such that `A` is spanned by lattice vectors of length at most `r` and its orthogonal
complement by lattice vectors of length at most `R`, where `r R < δ`. -/
theorem exists_short_isotropic_subspace_of_mul_firstMinimum_lt_one :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {s : ι → ℤˣ} (V : FramedHermitianSpace E s), κ * V.firstMinimum < 1 →
      ∃ (δ : ℝ) (A : Submodule E (ι → E)) (r R : ℝ), 0 < δ ∧ δ ≤ 1 ∧
        δ ^ Fintype.card ι = κ * V.firstMinimum ∧ A ≠ ⊥ ∧ A ≤ A.orthogonalBilin V.gramForm ∧
        r * R < δ ∧
        Submodule.span E {x ∈ A | x ∈ V.lattice ∧ V.vectorLength x ≤ r} = A ∧
        Submodule.span E {x ∈ A.orthogonalBilin V.gramForm |
          x ∈ V.lattice ∧ V.vectorLength x ≤ R} = A.orthogonalBilin V.gramForm := by
  obtain ⟨κ, hκ, h⟩ := exists_basis_prod_vectorLength_sq_lt_of_mul_firstMinimum_lt_one E ι
  refine ⟨κ, zero_lt_one.trans_le hκ, fun {s} V hV ↦ ?_⟩
  obtain ⟨m, b, δ, -, hb, hmono, hδ, hδ₁, hδ_pow, hsmall⟩ := h V hV
  obtain ⟨A, r, R, hA⟩ := V.exists_short_isotropic_subspace b hb hmono hδ.le hδ₁.le hsmall
  exact ⟨δ, A, r, R, hδ, hδ₁.le, hδ_pow, hA.1, hA.2.1, hA.2.2.2⟩

end TauCeti.FramedHermitianSpace
