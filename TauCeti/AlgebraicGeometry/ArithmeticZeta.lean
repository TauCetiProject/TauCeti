/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.AlgebraicGeometry.RationalPoint.Finite
import TauCeti.Analysis.Normed.Field.ProdOneSubMul
import TauCeti.Analysis.PSeries

/-!
# Absolute convergence of the arithmetic Euler product of a scheme of finite type over `ℤ`

Let `X` be a scheme of finite type over `Spec ℤ`. Its arithmetic zeta function is the Euler
product `ζ_X(s) = ∏_x (1 - N(x) ^ (-s))⁻¹` over the closed points `x` of `X`, where
`N(x) = #κ(x)` is the size of the residue field. For `X = Spec ℤ` it is the Riemann zeta
function, and for `X = Spec 𝓞_K` the Dedekind zeta function of a number field `K`. This file
proves that the product converges absolutely on a right half-plane `Re s > c`
(`AlgebraicGeometry.Scheme.Hom.arithmeticZeta_absoluteConvergence`).

The proof counts points by their residue fields. A point `x` whose residue field has `q` elements
gives a morphism `Spec 𝔽_q ⟶ X` with image `x`, for a fixed field `𝔽_q` with `q` elements, since
finite fields of the same size are isomorphic. So there are at most as many such points as
`𝔽_q`-points of `X`, and those number at most `C * q ^ n` for constants `C` and `n` depending only
on `X` (`AlgebraicGeometry.Scheme.Hom.exists_numberOfRationalPoints_le`). The Dirichlet series
`∑_x N(x) ^ (-σ)` therefore converges for `σ > n + 1`
(`TauCeti.summable_natCast_rpow_neg_of_ncard_fiber_le`), and each Euler factor differs from `1` by
at most `2 * N(x) ^ (-σ)` once `σ ≥ 1`.

The statements are about all points `x : X`, with `N(x) = Nat.card κ(x)`. A point with infinite
residue field, such as the generic point of `Spec ℤ`, has `N(x) = 0` by the convention of
`Nat.card`, so its term `0 ^ (-s)` is `0` and its Euler factor is `1`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_setOf_natCard_residueField_eq`: for `q ≠ 0`, a scheme of
  finite type over `ℤ` has finitely many points with residue field of size `q`.
* `AlgebraicGeometry.Scheme.Hom.exists_ncard_setOf_natCard_residueField_eq_le`: and at most
  `C * q ^ n` of them, for constants `C` and `n` independent of `q`.
* `AlgebraicGeometry.Scheme.Hom.exists_summable_natCard_residueField_rpow_neg`: the Dirichlet
  series `∑_x N(x) ^ (-σ)` converges on a half-line `σ > c`.
* `AlgebraicGeometry.Scheme.Hom.arithmeticZeta_absoluteConvergence`: the Euler product
  `∏_x (1 - N(x) ^ (-s))⁻¹` over the closed points converges absolutely for `Re s > c`.

## References

* J.-P. Serre, *Zeta and L functions*, in *Arithmetical Algebraic Geometry* (Purdue, 1963),
  Harper & Row, 1965, pp. 82–92, §1.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), §§1.1–1.1.3.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{0}} (a : X ⟶ Spec (.of ℤ))

/-- The points of `X` whose residue field has as many elements as a finite field `L` embed into
the `L`-points of `X`: such a point `x` gives `Spec L ≅ Spec κ(x) ⟶ X`, with image `x`. -/
private theorem exists_injective_points_of_natCard_residueField_eq (L : Type) [Field L]
    [Finite L] :
    ∃ f : {x : X | Nat.card (X.residueField x) = Nat.card L} →
      {y : Spec (.of L) ⟶ X // y ≫ a = Spec.map (CommRingCat.ofHom (algebraMap ℤ L))},
      Function.Injective f := by
  have e (x : {x : X | Nat.card (X.residueField x) = Nat.card L}) : X.residueField x ≃+* L := by
    have hx : Nat.card (X.residueField x) = Nat.card L := x.property
    have : Finite (X.residueField x) :=
      Nat.finite_of_card_ne_zero (by rw [hx]; exact Nat.card_pos.ne')
    let _ := Fintype.ofFinite (X.residueField x)
    let _ := Fintype.ofFinite L
    exact FiniteField.ringEquivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hx)
  refine ⟨fun x ↦ ⟨Spec.map (CommRingCat.ofHom (e x : X.residueField x →+* L)) ≫
    X.fromSpecResidueField x, specZIsTerminal.hom_ext _ _⟩, fun x x' h ↦ Subtype.ext ?_⟩
  have := congrArg (fun y ↦ y.val (default : Spec (.of L))) h
  simp only [Scheme.Hom.comp_apply] at this
  rwa [Scheme.fromSpecResidueField_apply, Scheme.fromSpecResidueField_apply] at this

/-- **A scheme of finite type over `ℤ` has finitely many points with residue field of a given
finite size.** Each such point is the image of a point with values in a fixed finite field with
`q` elements, and there are finitely many of those. -/
theorem finite_setOf_natCard_residueField_eq [QuasiCompact a] [LocallyOfFiniteType a] {q : ℕ}
    (hq : q ≠ 0) : {x : X | Nat.card (X.residueField x) = q}.Finite := by
  rcases Set.eq_empty_or_nonempty {x : X | Nat.card (X.residueField x) = q} with h | ⟨x₀, hx₀⟩
  · simp [h]
  obtain rfl : Nat.card (X.residueField x₀) = q := hx₀
  have : Finite (X.residueField x₀) := Nat.finite_of_card_ne_zero hq
  obtain ⟨f, hf⟩ := exists_injective_points_of_natCard_residueField_eq a (X.residueField x₀)
  have := finite_points (L := X.residueField x₀) a
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- **Points of a scheme of finite type over `ℤ` with residue field of size `q` number at most
`C * q ^ n`**, for natural numbers `C` and `n` independent of `q`. -/
theorem exists_ncard_setOf_natCard_residueField_eq_le [QuasiCompact a] [LocallyOfFiniteType a] :
    ∃ C n : ℕ, ∀ q ≠ 0, {x : X | Nat.card (X.residueField x) = q}.ncard ≤ C * q ^ n := by
  obtain ⟨C, n, h⟩ := exists_numberOfRationalPoints_le a
  refine ⟨C, n, fun q hq ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty {x : X | Nat.card (X.residueField x) = q} with he | ⟨x₀, hx₀⟩
  · simp [he]
  obtain rfl : Nat.card (X.residueField x₀) = q := hx₀
  have : Finite (X.residueField x₀) := Nat.finite_of_card_ne_zero hq
  obtain ⟨f, hf⟩ := exists_injective_points_of_natCard_residueField_eq a (X.residueField x₀)
  have := finite_points (L := X.residueField x₀) a
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective f hf).trans
    ((numberOfRationalPoints_def a).symm.trans_le (h (X.residueField x₀)))

/-- **The Dirichlet series of a scheme of finite type over `ℤ` converges on a half-line.** There
is a real `c` such that `∑_x N(x) ^ (-σ)` converges for every `σ > c`, where `N(x)` is the size of
the residue field at `x`. The sum runs over all points of `X`; the points with infinite residue
field contribute `0`. -/
theorem exists_summable_natCard_residueField_rpow_neg [QuasiCompact a] [LocallyOfFiniteType a] :
    ∃ c : ℝ, ∀ σ : ℝ, c < σ →
      Summable fun x : X ↦ (Nat.card (X.residueField x) : ℝ) ^ (-σ) := by
  obtain ⟨C, n, h⟩ := exists_ncard_setOf_natCard_residueField_eq_le a
  exact ⟨n + 1, fun σ hσ ↦ TauCeti.summable_natCast_rpow_neg_of_ncard_fiber_le _
    (fun _ hq ↦ finite_setOf_natCard_residueField_eq a hq) h hσ⟩

/-- An Euler factor `(1 - N ^ (-s))⁻¹` at a point with residue field of size `N` differs from `1`
by at most `2 * N ^ (-Re s)` when `Re s ≥ 1`. -/
private theorem norm_eulerFactor_sub_one_le (x : X) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(1 - (Nat.card (X.residueField x) : ℂ) ^ (-s))⁻¹ - 1‖ ≤
      2 * (Nat.card (X.residueField x) : ℝ) ^ (-s.re) := by
  set N := Nat.card (X.residueField x)
  have hnorm : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) :=
    Complex.norm_natCast_cpow_of_re_ne_zero N (by simp; linarith)
  -- A field has at least two elements, so `N ^ (-Re s) ≤ 2⁻¹` unless `N = 0`.
  have hhalf : ‖(N : ℂ) ^ (-s)‖ ≤ 2⁻¹ := by
    rw [hnorm]
    rcases eq_or_ne N 0 with hN | hN
    · rw [hN, Nat.cast_zero, Real.zero_rpow (by linarith)]
      norm_num
    have : Finite (X.residueField x) := Nat.finite_of_card_ne_zero hN
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast Finite.one_lt_card (α := X.residueField x)
    calc (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ 2⁻¹ := by
          rw [Real.rpow_neg_one]
          exact inv_anti₀ two_pos h2
  have := TauCeti.norm_inv_prod_one_sub_mul_sub_one_le (fun _ : Unit ↦ (1 : ℂ)) Finset.univ
    (d := 1) (by simp) (by simp) hhalf (by norm_num)
  simp only [Finset.univ_unique, Finset.prod_singleton, one_mul, Nat.cast_one] at this
  rw [← hnorm]
  linarith

/-- **The arithmetic Euler product of a scheme of finite type over `ℤ` converges absolutely on a
right half-plane.** There is a real `c` such that for every `s` with `Re s > c`, the Euler factors
`(1 - N(x) ^ (-s))⁻¹` over the closed points `x` of `X`, with `N(x)` the size of the residue
field, satisfy `∑_x ‖(1 - N(x) ^ (-s))⁻¹ - 1‖ < ∞`, and their product converges. -/
theorem arithmeticZeta_absoluteConvergence [QuasiCompact a] [LocallyOfFiniteType a] :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re →
      Summable (fun x : {x : X // IsClosed ({x} : Set X)} ↦
        ‖(1 - (Nat.card (X.residueField x.val) : ℂ) ^ (-s))⁻¹ - 1‖) ∧
      Multipliable fun x : {x : X // IsClosed ({x} : Set X)} ↦
        (1 - (Nat.card (X.residueField x.val) : ℂ) ^ (-s))⁻¹ := by
  obtain ⟨c, hc⟩ := exists_summable_natCard_residueField_rpow_neg a
  refine ⟨max c 1, fun s hs ↦ ?_⟩
  have hsum : Summable fun x : {x : X // IsClosed ({x} : Set X)} ↦
      ‖(1 - (Nat.card (X.residueField x.val) : ℂ) ^ (-s))⁻¹ - 1‖ :=
    (((hc s.re (lt_of_le_of_lt (le_max_left _ _) hs)).mul_left 2).subtype _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _)
      fun x ↦ norm_eulerFactor_sub_one_le x.val (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs))
  refine ⟨hsum, ?_⟩
  simpa using Complex.multipliable_one_add_of_summable hsum.of_norm

end AlgebraicGeometry.Scheme.Hom
