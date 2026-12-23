/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Reduced
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Standard blocks over the completed maximal unramified extension

Let `E` be a nonarchimedean local field of any characteristic, `Breve E` the completion of its
maximal unramified extension, `σ` the arithmetic Frobenius of `Breve E` over `E`, and `π ≠ 0` an
element of `Breve E` fixed by `σ`, that is, an element of `E`
(`TauCeti.MaxUnramifiedCompletion.frobenius_eq_self_iff`). The standard block `D(s, r)` is
`(Breve E) ^ r` with `Φ e_i = e_(i+1)` for `i < r - 1` and `Φ e_(r-1) = π ^ s • e_0`.

This file proves that `D(g s, g r)` is the direct sum of `g` copies of `D(s, r)`. So `D(s, r)` is a
direct sum of copies of the block of slope `s / r` with coprime parameters, and the tensor product
of the blocks `D_a` and `D_b` of slopes `a` and `b` with coprime parameters is the direct sum of
`a.den * b.den / (a + b).den` copies of `D_(a + b)`.

The input of `TauCeti.FiniteIsocrystal.standardBlockPiIsoOfMatrix` is an invertible `g × g` matrix
`B` with `B (m + 1) j = σ ^ r (B m j)`, indices `m` taken modulo `g`. Let `x` be a root of unity
which generates the unramified extension of `E` of degree `g r`. Its conjugates `σ ^ (r m) x` for
`m < g` are distinct, and `σ ^ (g r) x = x`. So the Vandermonde matrix `B m j = (σ ^ (r m) x) ^ j`
has the two properties. For example, for `g = 2`, `r = 1` and `s = 0`, the vectors `e_0 + e_1` and
`x • e_0 + σ x • e_1` of `D(0, 2)` are fixed by `Φ`, and they form a basis because `σ x ≠ x`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.standardBlockPiIso`: the isomorphism from `g` copies of `D(s, r)`
  to `D(g s, g r)`.
* `TauCeti.MaxUnramifiedCompletion.standardBlockReducedPiIso`: the isomorphism from `r / q.den`
  copies of `D(q.num, q.den)` to `D(s, r)`, for `q = s / r`.
* `TauCeti.MaxUnramifiedCompletion.standardBlockTensorReducedIso`: the isomorphism from
  `a.den * b.den / (a + b).den` copies of `D_(a + b)` to `D_a ⊗ D_b`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.exists_isUnit_apply_finRotate_eq`: there is an invertible matrix
  `B` over `Breve E` with `B (m + 1) j = σ ^ r (B m j)`, indices modulo `g`.
* `TauCeti.MaxUnramifiedCompletion.exists_standardBlockPiIso_eq`,
  `TauCeti.MaxUnramifiedCompletion.exists_standardBlockReducedPiIso_eq` and
  `TauCeti.MaxUnramifiedCompletion.exists_standardBlockTensorReducedIso_eq`: the three isomorphisms
  are the `...OfMatrix` isomorphisms of such matrices.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Proposition 8.2.6.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), §4.1.
-/

public section

open CategoryTheory TauCeti.FiniteIsocrystal
open scoped MonoidalCategory

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

variable (E) in
/-- There is an invertible matrix `B` over `Breve E` with `B (m + 1) j = σ ^ r (B m j)`, indices
modulo `g`: the Vandermonde matrix of the conjugates under `σ ^ r` of an element with minimal period
`g r` under `σ`. -/
theorem exists_isUnit_apply_finRotate_eq (g r : ℕ) [NeZero r] :
    ∃ B : Matrix (Fin g) (Fin g) (Breve E), IsUnit B ∧
      ∀ m j, B (finRotate g m) j = (frobenius E ^ r) (B m j) := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨1, isUnit_one, fun m => m.elim0⟩
  obtain ⟨x, hx⟩ := exists_minimalPeriod_frobenius_eq E (mul_ne_zero hg (NeZero.ne r))
  have hxg : Function.minimalPeriod (frobenius E ^ r) x = g := by
    rw [AlgEquiv.coe_pow, Function.minimalPeriod_iterate_eq_div_gcd (NeZero.ne r), hx,
      Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne r))]
  exact ⟨_, Matrix.isUnit_vandermonde_iterate hxg.ge,
    Matrix.vandermonde_iterate_finRotate (frobenius E ^ r) hxg⟩

/-- **`D(g s, g r)` is `g` copies of `D(s, r)`** over `Breve E`, for `r > 0` and `π ≠ 0` fixed by
Frobenius. -/
noncomputable def standardBlockPiIso {π : Breve E} (hπ : π ≠ 0) (hσπ : frobenius E π = π) (s : ℤ)
    (g r : ℕ) [NeZero r] :
    pi (fun _ : Fin g => standardBlock (frobenius E) hπ s r) ≅
      standardBlock (frobenius E) hπ (g * s) (g * r) :=
  standardBlockPiIsoOfMatrix hσπ _ (exists_isUnit_apply_finRotate_eq E g r).choose_spec.1
    (exists_isUnit_apply_finRotate_eq E g r).choose_spec.2

/-- `standardBlockPiIso` is `standardBlockPiIsoOfMatrix` for some matrix `B`, so the formulas for
the latter apply to it. -/
theorem exists_standardBlockPiIso_eq {π : Breve E} (hπ : π ≠ 0) (hσπ : frobenius E π = π) (s : ℤ)
    (g r : ℕ) [NeZero r] :
    ∃ (B : Matrix (Fin g) (Fin g) (Breve E)) (hB : IsUnit B)
      (hBσ : ∀ m j, B (finRotate _ m) j = (frobenius E ^ r) (B m j)),
      standardBlockPiIso hπ hσπ s g r =
        standardBlockPiIsoOfMatrix hσπ B hB hBσ :=
  ⟨_, (exists_isUnit_apply_finRotate_eq E g r).choose_spec.1,
    (exists_isUnit_apply_finRotate_eq E g r).choose_spec.2, (rfl)⟩

/-- **Reduction to a block with coprime parameters** over `Breve E`. For `π ≠ 0` fixed by Frobenius,
`r > 0` and `q = s / r`, the block `D(s, r)` is the direct sum of `r / q.den` copies of
`D(q.num, q.den)`, whose parameters are coprime (`Rat.reduced`). -/
noncomputable def standardBlockReducedPiIso {π : Breve E} (hπ : π ≠ 0) (hσπ : frobenius E π = π)
    (s : ℤ) (r : ℕ) [NeZero r] :
    pi (fun _ : Fin (r / ((s : ℚ) / r).den) =>
        standardBlock (frobenius E) hπ ((s : ℚ) / r).num ((s : ℚ) / r).den) ≅
      standardBlock (frobenius E) hπ s r :=
  haveI : NeZero ((s : ℚ) / r).den := ⟨Rat.den_ne_zero _⟩
  standardBlockReducedPiIsoOfMatrix hσπ rfl _
    (exists_isUnit_apply_finRotate_eq E _ _).choose_spec.1
    (exists_isUnit_apply_finRotate_eq E _ _).choose_spec.2

/-- `standardBlockReducedPiIso` is
`standardBlockReducedPiIsoOfMatrix` for some matrix `B`, so the formulas for the latter
apply to it. -/
theorem exists_standardBlockReducedPiIso_eq {π : Breve E} (hπ : π ≠ 0) (hσπ : frobenius E π = π)
    (s : ℤ) (r : ℕ) [NeZero r] :
    ∃ (B : Matrix (Fin (r / ((s : ℚ) / r).den))
        (Fin (r / ((s : ℚ) / r).den)) (Breve E)) (hB : IsUnit B)
      (hBσ : ∀ m j, B (finRotate _ m) j = (frobenius E ^ ((s : ℚ) / r).den) (B m j)),
      standardBlockReducedPiIso hπ hσπ s r =
        standardBlockReducedPiIsoOfMatrix hσπ rfl B hB hBσ :=
  haveI : NeZero ((s : ℚ) / r).den := ⟨Rat.den_ne_zero _⟩
  ⟨_, (exists_isUnit_apply_finRotate_eq E _ _).choose_spec.1,
    (exists_isUnit_apply_finRotate_eq E _ _).choose_spec.2, (rfl)⟩

/-- **Tensor products of standard blocks with coprime parameters** over `Breve E`. Let `π ≠ 0` be
fixed by Frobenius, and for a rational `a` write `D_a = D(a.num, a.den)`, the block of slope `a`
with coprime parameters. Then `D_a ⊗ D_b` is the direct sum of `a.den * b.den / (a + b).den` copies
of `D_(a + b)`. For example, `D_(1/2) ⊗ D_(1/2)` is the direct sum of four copies of `D_1`. -/
noncomputable def standardBlockTensorReducedIso {π : Breve E} (hπ : π ≠ 0)
    (hσπ : frobenius E π = π) (a b : ℚ) :
    pi (fun _ : Fin (a.den * b.den / (a + b).den) =>
        standardBlock (frobenius E) hπ (a + b).num (a + b).den) ≅
      standardBlock (frobenius E) hπ a.num a.den ⊗ standardBlock (frobenius E) hπ b.num b.den :=
  haveI : NeZero (a + b).den := ⟨(a + b).den_ne_zero⟩
  standardBlockTensorReducedIsoOfMatrix hσπ _
    (exists_isUnit_apply_finRotate_eq E _ _).choose_spec.1
    (exists_isUnit_apply_finRotate_eq E _ _).choose_spec.2

/-- `standardBlockTensorReducedIso` is
`standardBlockTensorReducedIsoOfMatrix` for some matrix `B`, so the formulas for the latter
apply to it. -/
theorem exists_standardBlockTensorReducedIso_eq {π : Breve E} (hπ : π ≠ 0) (hσπ : frobenius E π = π)
    (a b : ℚ) :
    ∃ (B : Matrix (Fin (a.den.lcm b.den / (a + b).den))
        (Fin (a.den.lcm b.den / (a + b).den)) (Breve E))
      (hB : IsUnit B)
      (hBσ : ∀ m j, B (finRotate _ m) j = (frobenius E ^ (a + b).den) (B m j)),
      standardBlockTensorReducedIso hπ hσπ a b =
        standardBlockTensorReducedIsoOfMatrix hσπ B hB hBσ :=
  haveI : NeZero (a + b).den := ⟨(a + b).den_ne_zero⟩
  ⟨_, (exists_isUnit_apply_finRotate_eq E _ _).choose_spec.1,
    (exists_isUnit_apply_finRotate_eq E _ _).choose_spec.2, (rfl)⟩

end TauCeti.MaxUnramifiedCompletion
