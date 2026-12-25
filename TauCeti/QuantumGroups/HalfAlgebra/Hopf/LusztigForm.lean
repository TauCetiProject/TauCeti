/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable
public import TauCeti.LinearAlgebra.Matrix.Cartan.RootForm
public import TauCeti.LinearAlgebra.Matrix.FinsuppBilinForm
public import TauCeti.QuantumGroups.HalfAlgebra.Braiding
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf.CartanPairing
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization

/-!
# The pairing of the halves and Lusztig's form

Let `f` be Lusztig's half algebra of a Cartan datum, with its symmetric form `(-, -)` normalized by
`(θᵢ, θᵢ) = (1 - qᵢ⁻²)⁻¹`, and let `p` be the pairing of the positive and negative halves of the
quantized enveloping algebra, `p(Eᵢ, Fⱼ) = δᵢⱼ (qᵢ - qᵢ⁻¹)⁻¹`. If `τ` is the algebra
anti-homomorphism with `τ(Fᵢ) = Eᵢ`, then for `y` of degree `ν`

`p(τ(y), y') = q^(-(ν, ν)/2) (y, y')`.

Here `U⁺` and `U⁻` are both read as `f`, by `θᵢ ↦ Eᵢ` and `θᵢ ↦ Fᵢ`, so `τ` becomes the
anti-endomorphism of `f` that fixes the generators, and `(ν, ν)` is the symmetrized Cartan form,
`(αᵢ, αⱼ) = dᵢ aᵢⱼ`, for which `(ν, ν)` is even
(`SymmetrizableDatum.two_dvd_finsuppBilinForm_symmetrizedMatrix_self`). The formulas for the norms
have their usual meaning when `qᵢ² ≠ 1`. When `qᵢ² = 1` both norms are `0⁻¹ = 0` in Lean, and the
comparison holds with these values.

Both come from forms on the free algebra, Lusztig's form for a symmetric braiding `χ` and `p` for
its pointwise inverse `χ'`. After reversing one argument they differ on a word `θᵢ₁ ⋯ θᵢₙ` by the
product of `χ(iₐ, i_b)` over `a < b` (`freePairing_list_prod_eq_mul_freePairing_star`) and by
the ratio of the generator norms. So the comparison holds for every symmetric braiding over a
commutative ring and all norms `c`, `c'` for which these factors are given by a function `Q` of the
degree. For a Cartan datum, `Q(ν) = q^(-(ν, ν)/2)`.

## Main results

* `TauCeti.freePairingWithNorms_star_right_eq_mul`: the comparison on the free algebra.
* `TauCeti.halfNilpotentPairing_halfMk_star_eq_mul`,
  `TauCeti.halfNilpotentPairing_unop_eq_mul`: the comparison on the halves, on representatives and
  for an anti-homomorphism `τ`.
* `TauCeti.CartanDatum.nilpotentPairing_halfMk_star_eq_zpow_mul_lusztigHalfPairing`,
  `TauCeti.CartanDatum.nilpotentPairing_unop_eq_zpow_mul_lusztigHalfPairing`: the comparison
  for a Cartan datum.
* `TauCeti.CartanDatum.nilpotentPairing_generator_pow_eq_inv_mul_lusztigHalfPairing`:
  `p(Eᵢⁿ, Fᵢⁿ) = qᵢ^(-n²) (Fᵢⁿ, Fᵢⁿ)` for each simple generator.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

open FreeAlgebra MulOpposite

namespace TauCeti

local notation "deg" => fun i => Finsupp.single i (1 : ℕ)

section Free

variable {R I : Type*} [CommSemiring R] [DecidableEq I] {χ χ' : I → I → R}

variable {c c' : I → R} {Q : (I →₀ ℕ) → R}
  {ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)}

omit [DecidableEq I] in
/-- The ratio of the norms and the braiding factors of a word depend only on its degree. -/
private theorem prod_map_eq_mul_pairProd
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j) (hQ0 : Q 0 = 1)
    (hQ : ∀ i ν, Q (Finsupp.single i 1 + ν) * (c i * ψ (Finsupp.single i 1) ν) = c' i * Q ν)
    (w : List I) :
    (w.map c').prod = Q (w.map deg).sum * ((w.map c).prod * w.pairProd χ) := by
  have hdeg (i : I) (w : List I) :
      ψ (Finsupp.single i 1) (w.map deg).sum = (w.map (χ i)).prod := by
    induction w with
    | nil => simp
    | cons j w ih => simp [AddChar.map_add_eq_mul, ih, hψ]
  induction w with
  | nil => simp [hQ0]
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.pairProd_cons, ih, ← hdeg]
    rw [← mul_assoc (c' i), ← hQ i (w.map deg).sum]
    ring

/-- **Inverting the braiding and reversing one argument.** Let `χ'` be the pointwise inverse of the
braiding `χ`, let `c`, `c'` be generator norms, and let `ψ` be the bicharacter on degrees with
`ψ(αᵢ, αⱼ) = χ(i, j)`. Suppose that `Q` is a function of the degree with `Q(0) = 1` and
`Q(αᵢ + ν) cᵢ ψ(αᵢ, ν) = c'ᵢ Q(ν)`. Then for `x` of degree `ν` the form for `χ'` and `c'` at
`(x, y*)` is `Q(ν)` times the form for `χ` and `c` at `(x, y)`, where `y*` is the word reversal of
`y`. -/
theorem freePairingWithNorms_star_right_eq_mul (hinv : ∀ i j, χ' i j * χ i j = 1)
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j) (hQ0 : Q 0 = 1)
    (hQ : ∀ i ν, Q (Finsupp.single i 1 + ν) * (c i * ψ (Finsupp.single i 1) ν) = c' i * Q ν)
    {ν : I →₀ ℕ} {x : FreeAlgebra R I} (hx : x ∈ GradedAlgebra.wordSpan R (ι R) deg ν)
    (y : FreeAlgebra R I) :
    freePairingWithNorms χ' c' x (star y) = Q ν * freePairingWithNorms χ c x y := by
  induction hx using GradedAlgebra.wordSpan_induction with
  | word w hw =>
    simp only [freePairingWithNorms_apply, diagScale_list_prod, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    rw [freePairing_list_prod_eq_mul_freePairing_star hinv, prod_map_eq_mul_pairProd hψ hQ0 hQ, hw]
    ring
  | zero => simp
  | add x z _ _ hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add]
  | smul r x _ hx =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hx]
    ring

end Free

section Half

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ χ' : I → I → R}
variable (hχ : ∀ i j, χ i j = χ j i) (hχ' : ∀ i j, χ' i j = χ' j i)
variable (hinv : ∀ i j, χ' i j * χ i j = 1) {c c' : I → R} {Q : (I →₀ ℕ) → R}
  {ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)}

/-- The pairing of the halves for `χ` and `χ'` against the form of the half for `χ`, on
representatives: `p(x*, y) = Q(ν) (x, y)` for `x` of degree `ν`, where `x*` is the word reversal.
The hypotheses on `ψ` and `Q` are those of `TauCeti.freePairingWithNorms_star_right_eq_mul`. -/
theorem halfNilpotentPairing_halfMk_star_eq_mul
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j) (hQ0 : Q 0 = 1)
    (hQ : ∀ i ν, Q (Finsupp.single i 1 + ν) * (c i * ψ (Finsupp.single i 1) ν) = c' i * Q ν)
    {ν : I →₀ ℕ} {x : FreeAlgebra R I} (hx : x ∈ GradedAlgebra.wordSpan R (ι R) deg ν)
    (y : FreeAlgebra R I) :
    halfNilpotentPairing hχ hχ' hinv c' (halfMk χ hχ (star x)) (halfMk χ' hχ' y) =
      Q ν * halfPairingWithNorms χ hχ c (halfMk χ hχ x) (halfMk χ hχ y) := by
  rw [halfNilpotentPairing_halfMk, halfPairingWithNorms_halfMk,
    ← freePairingWithNorms_star_star _ _ hχ', star_star,
    freePairingWithNorms_star_right_eq_mul hinv hψ hQ0 hQ hx]

/-- An algebra anti-endomorphism of the half fixing the generators is word reversal on
representatives. -/
private theorem unop_halfMk_eq {τ : Half χ hχ →ₐ[R] (Half χ hχ)ᵐᵒᵖ}
    (hτ : ∀ i, τ (halfGenerator χ hχ i) = op (halfGenerator χ hχ i)) (x : FreeAlgebra R I) :
    unop (τ (halfMk χ hχ x)) = halfMk χ hχ (star x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 i => simp [hτ]
  | mul a b ha hb => rw [map_mul, map_mul, unop_mul, ha, hb, star_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, unop_add, ha, hb, star_add, map_add]

/-- **The pairing of the halves against the form of one half.** Let `τ` be the algebra
anti-endomorphism of the half that fixes the generators. For `y` of degree `ν`,
`p(τ(y), y') = Q(ν) (y, y')`, where the second argument of `p` is carried to the half for `χ'` by
`TauCeti.halfEquivInv`. The hypotheses on `ψ` and `Q` are those of
`TauCeti.freePairingWithNorms_star_right_eq_mul`. -/
theorem halfNilpotentPairing_unop_eq_mul
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j) (hQ0 : Q 0 = 1)
    (hQ : ∀ i ν, Q (Finsupp.single i 1 + ν) * (c i * ψ (Finsupp.single i 1) ν) = c' i * Q ν)
    {τ : Half χ hχ →ₐ[R] (Half χ hχ)ᵐᵒᵖ}
    (hτ : ∀ i, τ (halfGenerator χ hχ i) = op (halfGenerator χ hχ i)) {ν : I →₀ ℕ}
    {y : Half χ hχ} (hy : y ∈ halfGradedPiece χ hχ ν) (y' : Half χ hχ) :
    halfNilpotentPairing hχ hχ' hinv c' (unop (τ y)) (halfEquivInv hχ hχ' hinv y') =
      Q ν * halfPairingWithNorms χ hχ c y y' := by
  obtain ⟨x, hx, rfl⟩ := (mem_halfGradedPiece_iff _ _).mp hy
  obtain ⟨x', rfl⟩ := halfMk_surjective χ hχ y'
  rw [unop_halfMk_eq hχ hτ, halfEquivInv_halfMk,
    halfNilpotentPairing_halfMk_star_eq_mul hχ hχ' hinv hψ hQ0 hQ hx]

end Half

namespace CartanDatum

variable {K I X Y : Type*} [Field K] [DecidableEq I] [AddCommGroup X] [AddCommGroup Y]
  (D : CartanDatum I X Y) {q : K}

local notation "B" => D.toSymmetrizableDatum.symmetrizedMatrix.finsuppBilinForm
local notation "toRootLattice" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

omit [DecidableEq I] in
/-- The function `Q(ν) = q^(-(ν, ν)/2)` compares Lusztig's norms with those of the pairing. -/
private theorem zpow_neg_div_two_single_add (hq : q ≠ 0) (i : I) (ν : I →₀ ℕ) :
    q ^ (-(B (toRootLattice (Finsupp.single i 1 + ν))
        (toRootLattice (Finsupp.single i 1 + ν)) / 2)) *
        ((1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ *
          cartanBicharacter D.toSymmetrizableDatum (Units.mk0 q hq) (Finsupp.single i 1) ν) =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ *
        q ^ (-(B (toRootLattice ν) (toRootLattice ν) / 2)) := by
  have hqi : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  have hc : (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ =
      (q ^ D.symmetrizer i)⁻¹ * (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ := by
    rw [← mul_inv]
    congr 1
    field_simp
  have hs : toRootLattice (Finsupp.single i 1) = Finsupp.single i (1 : ℤ) := by simp
  have hd : B (Finsupp.single i 1) (Finsupp.single i 1) / 2 = D.symmetrizer i := by
    rw [SymmetrizableDatum.finsuppBilinForm_symmetrizedMatrix_single_self, one_pow, mul_one,
      Int.mul_ediv_cancel_left _ two_ne_zero, toSymmetrizableDatum_symmetrizer]
  have hz := zpow_ne_zero (B (Finsupp.single i 1) (toRootLattice ν)) hq
  rw [cartanBicharacter_apply, map_add, hs,
    SymmetrizableDatum.finsuppBilinForm_symmetrizedMatrix_add_self_div_two, hd, hc]
  simp only [neg_add, zpow_add₀ hq, zpow_neg, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    zpow_natCast]
  field_simp

/-- The pairing `p` against Lusztig's form on representatives: `p(x*, y) = q^(-(ν, ν)/2) (x, y)` for
`x` of degree `ν`, where `x*` is the word reversal of `x`. -/
theorem nilpotentPairing_halfMk_star_eq_zpow_mul_lusztigHalfPairing (hq : q ≠ 0) {ν : I →₀ ℕ}
    {x : FreeAlgebra K I} (hx : x ∈ GradedAlgebra.wordSpan K (ι K) deg ν) (y : FreeAlgebra K I) :
    D.nilpotentPairing hq (halfMk _ (cartanBraiding_symm D q) (star x))
        (halfMk _ (cartanBraiding_symm D q⁻¹) y) =
      q ^ (-(B (toRootLattice ν) (toRootLattice ν) / 2)) *
        D.lusztigHalfPairing q (halfMk _ (cartanBraiding_symm D q) x)
          (halfMk _ (cartanBraiding_symm D q) y) := by
  rw [nilpotentPairing_def, lusztigHalfPairing_def]
  exact halfNilpotentPairing_halfMk_star_eq_mul _ _ _
    (Q := fun ν => q ^ (-(B (toRootLattice ν) (toRootLattice ν) / 2)))
    (cartanBicharacter_mk0_single_single D q hq) (by simp) (D.zpow_neg_div_two_single_add hq) hx y

/-- **The pairing `p` against Lusztig's form.** Let `τ` be the algebra anti-endomorphism of the half
that fixes the generators, so that it exchanges `Fᵢ` and `Eᵢ` when the half is read as `U⁻` and as
`U⁺`. For `y` of degree `ν`, `p(τ(y), y') = q^(-(ν, ν)/2) (y, y')`, where the second argument of `p`
is carried to the half for `q⁻¹` by `TauCeti.halfEquivInv`. -/
theorem nilpotentPairing_unop_eq_zpow_mul_lusztigHalfPairing (hq : q ≠ 0)
    {τ : Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₐ[K]
      (Half (cartanBraiding D q) (cartanBraiding_symm D q))ᵐᵒᵖ}
    (hτ : ∀ i, τ (halfGenerator _ (cartanBraiding_symm D q) i) =
      op (halfGenerator _ (cartanBraiding_symm D q) i)) {ν : I →₀ ℕ}
    {y : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hy : y ∈ halfGradedPiece _ (cartanBraiding_symm D q) ν)
    (y' : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    D.nilpotentPairing hq (unop (τ y)) (halfEquivInv (cartanBraiding_symm D q)
        (cartanBraiding_symm D q⁻¹) (cartanBraiding_inv_mul_cancel D hq) y') =
      q ^ (-(B (toRootLattice ν) (toRootLattice ν) / 2)) *
        D.lusztigHalfPairing q y y' := by
  rw [nilpotentPairing_def, lusztigHalfPairing_def]
  exact halfNilpotentPairing_unop_eq_mul _ _ _
    (Q := fun ν => q ^ (-(B (toRootLattice ν) (toRootLattice ν) / 2)))
    (cartanBicharacter_mk0_single_single D q hq) (by simp) (D.zpow_neg_div_two_single_add hq)
    hτ hy y'

/-- For each simple generator, `p(Eᵢⁿ, Fᵢⁿ) = qᵢ^(-n²) (Fᵢⁿ, Fᵢⁿ)`. -/
theorem nilpotentPairing_generator_pow_eq_inv_mul_lusztigHalfPairing (hq : q ≠ 0) (i : I) (n : ℕ) :
    D.nilpotentPairing hq (halfGenerator _ (cartanBraiding_symm D q) i ^ n)
        (halfGenerator _ (cartanBraiding_symm D q⁻¹) i ^ n) =
      ((q ^ D.symmetrizer i) ^ (n ^ 2))⁻¹ *
        D.lusztigHalfPairing q (halfGenerator _ (cartanBraiding_symm D q) i ^ n)
          (halfGenerator _ (cartanBraiding_symm D q) i ^ n) := by
  have hx : (ι K i) ^ n ∈ GradedAlgebra.wordSpan K (ι K) deg (Finsupp.single i n) := by
    simpa using GradedAlgebra.prod_mem_wordSpan (R := K) (ι K) deg (List.replicate n i)
  have h := D.nilpotentPairing_halfMk_star_eq_zpow_mul_lusztigHalfPairing hq hx (ι K i ^ n)
  simp only [star_pow, FreeAlgebra.star_ι, map_pow, halfMk_ι] at h
  rw [h]
  congr 1
  have he : B (toRootLattice (Finsupp.single i n)) (toRootLattice (Finsupp.single i n)) / 2 =
      (D.symmetrizer i * n ^ 2 : ℕ) := by
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      SymmetrizableDatum.finsuppBilinForm_symmetrizedMatrix_single_self, mul_assoc,
      Int.mul_ediv_cancel_left _ two_ne_zero]
    simp
  rw [he, zpow_neg, zpow_natCast, pow_mul]

/-- For `n = 2` the factor is `qᵢ⁻⁴`. -/
example (hq : q ≠ 0) (i : I) :
    D.nilpotentPairing hq (halfGenerator _ (cartanBraiding_symm D q) i ^ 2)
        (halfGenerator _ (cartanBraiding_symm D q⁻¹) i ^ 2) =
      ((q ^ D.symmetrizer i) ^ 4)⁻¹ *
        D.lusztigHalfPairing q (halfGenerator _ (cartanBraiding_symm D q) i ^ 2)
          (halfGenerator _ (cartanBraiding_symm D q) i ^ 2) :=
  D.nilpotentPairing_generator_pow_eq_inv_mul_lusztigHalfPairing hq i 2

end CartanDatum

end TauCeti
