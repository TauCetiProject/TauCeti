/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Center
public import TauCeti.CategoryTheory.Monoidal.Pivotal.TensorPowInt

/-!
# Generalized Frobenius–Schur indicators for all integers

Let `C` be a pivotal category, `X : Center C` and `V : C`. The operators `E_{X,V}^{(m,l)}` of Ng and
Schauenburg act on `X.1 ⟶ V^m` for arbitrary integers `m` and `l`, where `V^m = (Vᘁ)^⊗(-m)` for
`m < 0`. The operators for `m ≥ 0` are `CategoryTheory.Center.frobeniusSchurRotate`. For `m < 0` the
operator is defined here by `E_{X,V}^{(m,l)} = E_{X,Vᘁ}^{(-m,-l)}`.

The definition of the source leads a strand `V^l` around `X`, whatever the signs of `m` and `l`.
Here this is a theorem: if `0 ≤ m l`, the operator leads `V^l` around `X` from the left to the right
(`CategoryTheory.Center.frobeniusSchurZRotate_eq_encircle`), and if `m l ≤ 0`, it leads `V^(-l)`
from the right to the left (`CategoryTheory.Center.frobeniusSchurZRotate_eq_coencircle`). The strand
is opened and closed with an arbitrary dual in `CategoryTheory.Center.encircle_eq_of_exactPairing`
and `CategoryTheory.Center.coencircle_eq_of_exactPairing`; the source uses the duality
`TauCeti.tensorPowIntExactPairing` between `V^l` and `V^(-l)`.

The laws for `m ≥ 0` extend to all integers: `E^{(m,k+l)} = E^{(m,k)} E^{(m,l)}` if `k l ≥ 0` or
`m ≠ 0`, `E^{(m,mN+l)}(f) = E^{(m,l)}(f) ∘ θ_X⁻ᴺ`, and the period divides `|m| N` if `θ_X^N = id`.

## Main declarations

* `CategoryTheory.Center.frobeniusSchurZRotate`: the operator `E_{X,V}^{(m,l)}` for integers `m`
  and `l`;
* `CategoryTheory.Center.frobeniusSchurZRotate_eq_encircle` and
  `CategoryTheory.Center.frobeniusSchurZRotate_eq_coencircle`: the description by a strand;
* `CategoryTheory.Center.frobeniusSchurZRotate_rightDual`: the comparison
  `E_{X,Vᘁ}^{(m,l)} = E_{X,V}^{(-m,-l)}` for all integers;
* `CategoryTheory.Center.frobeniusSchurZRotate_index_add_of_mul_nonneg` and
  `CategoryTheory.Center.frobeniusSchurZRotate_index_add`: additivity in `l`, with invertibility
  `CategoryTheory.Center.frobeniusSchurZRotate_bijective` for `m ≠ 0`;
* `CategoryTheory.Center.frobeniusSchurZRotate_self_add`,
  `CategoryTheory.Center.frobeniusSchurZRotate_mul_add` and
  `CategoryTheory.Center.frobeniusSchurZRotate_natAbs_mul_eq_self_of_pow_eq_one`: the relation with
  the twist and its powers, and the period;
* `CategoryTheory.Center.frobeniusSchurZEnd` and `CategoryTheory.Center.frobeniusSchurZIndicator`:
  the linear operator and its trace, the generalized indicator `ν_{m,l}^X(V)`;
* `CategoryTheory.Center.frobeniusSchurZIndicator_rightDual`: `ν_{m,l}^X(Vᘁ) = ν_{-m,-l}^X(V)`.

## References

* S.-H. Ng, P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur indicators*,
  Comm. Math. Phys. **300** (2010), 1–46, [arXiv:0806.2493](https://arxiv.org/abs/0806.2493),
  Definition 2.1, Lemmas 2.5 and 2.7
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  (X : Center C) (V : C)

/-- For `m = 0`, replacing `V` by its dual reverses the direction of the strand:
`E_{X,Vᘁ}^{(0,l)} = E_{X,V}^{(0,-l)}`. -/
theorem frobeniusSchurRotate_zero_rightDual (l : ℤ) (f : X.1 ⟶ 𝟙_ C) :
    frobeniusSchurRotate X Vᘁ 0 l f = frobeniusSchurRotate X V 0 (-l) f := by
  have h (l : ℕ) (p : ExactPairing (tensorPow V l) (tensorPow Vᘁ l)) :
      frobeniusSchurRotate X Vᘁ 0 l f = frobeniusSchurRotate X V 0 (-l) f ∧
        frobeniusSchurRotate X Vᘁ 0 (-l) f = frobeniusSchurRotate X V 0 l f := by
    rw [frobeniusSchurRotate_index_natCast, frobeniusSchurRotate_index_natCast,
      frobeniusSchurRotate_index_neg_natCast, frobeniusSchurRotate_index_neg_natCast,
      tensorPowAddCommIso_zero_left_hom, tensorPowAddCommIso_zero_left_hom,
      tensorPowAddCommIso_zero_right_hom, tensorPowAddCommIso_zero_right_hom]
    exact ⟨encircle_whiskerRight_unit_eq_coencircle X p.pivotalSwap f,
      (encircle_whiskerRight_unit_eq_coencircle X p f).symm⟩
  obtain ⟨l, rfl | rfl⟩ := l.eq_nat_or_neg
  · exact (h l ((HasRightDual.exact : ExactPairing V Vᘁ).tensorPow l)).1
  · rw [neg_neg]
    exact (h l ((HasRightDual.exact : ExactPairing V Vᘁ).tensorPow l)).2

/-- The operator `E_{X,V}^{(m,l)}` of Ng and Schauenburg on `X.1 ⟶ V^m`, for integers `m` and `l`:
the operator `frobeniusSchurRotate X V m l` for `m ≥ 0`, and the operator
`frobeniusSchurRotate X Vᘁ (-m) (-l)` for `m < 0`. By `frobeniusSchurZRotate_eq_encircle` and
`frobeniusSchurZRotate_eq_coencircle` it leads a strand `V^l` around `X`. -/
noncomputable def frobeniusSchurZRotate :
    (m l : ℤ) → (X.1 ⟶ tensorPowInt V m) → (X.1 ⟶ tensorPowInt V m)
  | (m : ℕ), l, f => frobeniusSchurRotate X V m l f
  | Int.negSucc m, l, f => frobeniusSchurRotate X Vᘁ (m + 1) (-l) f

/-- For a natural number `m`, `E^{(m,l)}` is `frobeniusSchurRotate`. -/
@[simp]
theorem frobeniusSchurZRotate_natCast (m : ℕ) (l : ℤ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurZRotate X V m l f = frobeniusSchurRotate X V m l f := (rfl)

/-- For `m < 0`, `E_{X,V}^{(m,l)}` is `E_{X,Vᘁ}^{(-m,-l)}`. -/
@[simp]
theorem frobeniusSchurZRotate_negSucc (m : ℕ) (l : ℤ) (f : X.1 ⟶ tensorPow Vᘁ (m + 1)) :
    frobeniusSchurZRotate X V (Int.negSucc m) l f =
      frobeniusSchurRotate X Vᘁ (m + 1) (-l) f := (rfl)

/-- At the exponent `-(n + 1)`, written as a negated cast, `E_{X,V}^{(m,l)}` is
`E_{X,Vᘁ}^{(n+1,-l)}`. -/
theorem frobeniusSchurZRotate_neg_natCast_succ (n : ℕ) (l : ℤ)
    (f : X.1 ⟶ tensorPow Vᘁ (n + 1)) :
    frobeniusSchurZRotate X V (-(n + 1 : ℕ)) l f = frobeniusSchurRotate X Vᘁ (n + 1) (-l) f :=
  (rfl)

/-- At the exponent `n + 1`, written as the negative of `Int.negSucc n`, `E_{X,V}^{(m,l)}` is
`frobeniusSchurRotate`. -/
theorem frobeniusSchurZRotate_neg_negSucc (n : ℕ) (l : ℤ) (f : X.1 ⟶ tensorPow V (n + 1)) :
    frobeniusSchurZRotate X V (-Int.negSucc n) l f = frobeniusSchurRotate X V (n + 1) l f :=
  (rfl)

/-- The operator `E^{(m,0)}` is the identity. -/
@[simp]
theorem frobeniusSchurZRotate_index_zero (m : ℤ) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m 0 f = f := by
  cases m <;> simp

/-- **`E^{(m,l)}` leads the strand `V^l` around `X`** from the left to the right, if
`0 ≤ m l`. -/
theorem frobeniusSchurZRotate_eq_encircle (m l : ℤ) (h : 0 ≤ m * l) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m l f =
      encircle X (f ▷ tensorPowInt V l ≫ (tensorPowIntAddCommIso V m l h).hom) := by
  match m, l with
  | (m : ℕ), (l : ℕ) =>
    rw [frobeniusSchurZRotate_natCast, frobeniusSchurRotate_index_natCast,
      tensorPowIntAddCommIso_natCast_natCast]
  | Int.negSucc m, Int.negSucc l =>
    rw [frobeniusSchurZRotate_negSucc, Int.neg_negSucc, frobeniusSchurRotate_index_natCast,
      tensorPowIntAddCommIso_negSucc_negSucc]
  | (0 : ℕ), Int.negSucc l =>
    -- The type of `f` depends on the exponent, so the cast of `0` cannot be rewritten to `0`.
    -- The step `hi` holds because `((0 : ℕ) : ℤ)` reduces to `0`.
    have hi : (tensorPowIntAddCommIso V (0 : ℕ) (Int.negSucc l) h).hom =
        (λ_ (tensorPow Vᘁ (l + 1))).hom ≫ (ρ_ (tensorPow Vᘁ (l + 1))).inv :=
      tensorPowIntAddCommIso_zero_left_hom V (Int.negSucc l) h
    have hl : frobeniusSchurRotate X V 0 (Int.negSucc l) f =
        frobeniusSchurRotate X Vᘁ 0 (l + 1 : ℕ) f := by
      rw [frobeniusSchurRotate_zero_rightDual, Int.neg_ofNat_succ]
    rw [frobeniusSchurZRotate_natCast, hl, frobeniusSchurRotate_index_natCast,
      tensorPowAddCommIso_zero_left_hom, hi]
  | Int.negSucc m, (0 : ℕ) =>
    -- The type of the strand depends on `l`, so the cast of `0` cannot be rewritten to `0`.
    -- The steps `hi` and `h0` hold because `((0 : ℕ) : ℤ)` reduces to `0`.
    have hi : (tensorPowIntAddCommIso V (Int.negSucc m) (0 : ℕ) h).hom =
        (ρ_ (tensorPow Vᘁ (m + 1))).hom ≫ (λ_ (tensorPow Vᘁ (m + 1))).inv :=
      tensorPowIntAddCommIso_zero_right_hom V (Int.negSucc m) h
    have h0 : frobeniusSchurZRotate X V (Int.negSucc m) (0 : ℕ) f = f :=
      frobeniusSchurZRotate_index_zero X V (Int.negSucc m) f
    rw [h0, hi, encircle_unit]
    simp
  | (m + 1 : ℕ), Int.negSucc l =>
    exact absurd h (Int.not_le.2 (Int.mul_neg_of_pos_of_neg (by omega) (Int.negSucc_lt_zero l)))
  | Int.negSucc m, (l + 1 : ℕ) =>
    exact absurd h (Int.not_le.2 (Int.mul_neg_of_neg_of_pos (Int.negSucc_lt_zero m) (by omega)))

/-- **`E^{(m,l)}` leads the strand `V^(-l)` around `X`** from the right to the left, if
`m l ≤ 0`. For `m l = 0` both descriptions hold. -/
theorem frobeniusSchurZRotate_eq_coencircle (m l : ℤ) (h : 0 ≤ -l * m)
    (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m l f =
      coencircle X (tensorPowInt V (-l) ◁ f ≫ (tensorPowIntAddCommIso V (-l) m h).hom) := by
  -- Replace `l` by `-l`, so that the exponent of the strand is a variable.
  obtain ⟨l, rfl⟩ : ∃ l', l = -l' := ⟨-l, (neg_neg l).symm⟩
  revert h
  rw [neg_neg]
  intro h
  match m, l with
  | (m : ℕ), (l : ℕ) =>
    rw [frobeniusSchurZRotate_natCast, frobeniusSchurRotate_index_neg_natCast,
      tensorPowIntAddCommIso_natCast_natCast]
  | Int.negSucc m, Int.negSucc l =>
    have h' := frobeniusSchurRotate_index_neg_natCast X Vᘁ (m + 1) (l + 1) f
    rw [Int.neg_ofNat_succ] at h'
    rw [frobeniusSchurZRotate_negSucc, neg_neg, h', tensorPowIntAddCommIso_negSucc_negSucc]
  | (0 : ℕ), Int.negSucc l =>
    -- As in `frobeniusSchurZRotate_eq_encircle`, the cast of `0` cannot be rewritten to `0`, and
    -- the step `hi` holds because it reduces to `0`.
    have hi : (tensorPowIntAddCommIso V (Int.negSucc l) (0 : ℕ) h).hom =
        (ρ_ (tensorPow Vᘁ (l + 1))).hom ≫ (λ_ (tensorPow Vᘁ (l + 1))).inv :=
      tensorPowIntAddCommIso_zero_right_hom V (Int.negSucc l) h
    have hl : frobeniusSchurRotate X V 0 (-Int.negSucc l) f =
        frobeniusSchurRotate X Vᘁ 0 (-(l + 1 : ℕ)) f := by
      rw [frobeniusSchurRotate_zero_rightDual, neg_neg, Int.neg_negSucc]
    rw [frobeniusSchurZRotate_natCast, hl, frobeniusSchurRotate_index_neg_natCast,
      tensorPowAddCommIso_zero_right_hom, hi]
  | Int.negSucc m, (0 : ℕ) =>
    -- As in `frobeniusSchurZRotate_eq_encircle`, the cast of `0` cannot be rewritten to `0`, and
    -- the steps `hi` and `h0` hold because it and its negative reduce to `0`.
    have hi : (tensorPowIntAddCommIso V (0 : ℕ) (Int.negSucc m) h).hom =
        (λ_ (tensorPow Vᘁ (m + 1))).hom ≫ (ρ_ (tensorPow Vᘁ (m + 1))).inv :=
      tensorPowIntAddCommIso_zero_left_hom V (Int.negSucc m) h
    have h0 : frobeniusSchurZRotate X V (Int.negSucc m) (-(0 : ℕ)) f = f :=
      frobeniusSchurZRotate_index_zero X V (Int.negSucc m) f
    rw [h0, hi, coencircle_unit]
    simp
  | (m + 1 : ℕ), Int.negSucc l =>
    exact absurd h (Int.not_le.2 (Int.mul_neg_of_neg_of_pos (Int.negSucc_lt_zero l) (by omega)))
  | Int.negSucc m, (l + 1 : ℕ) =>
    exact absurd h (Int.not_le.2 (Int.mul_neg_of_pos_of_neg (by omega) (Int.negSucc_lt_zero m)))

/-- **Comparison for the dual object**: `E_{X,Vᘁ}^{(m,l)} = E_{X,V}^{(-m,-l)}` for all integers `m`
and `l`, after the identification `(Vᘁ)^m ≅ V^(-m)`. -/
theorem frobeniusSchurZRotate_rightDual (m l : ℤ) (f : X.1 ⟶ tensorPowInt Vᘁ m) :
    frobeniusSchurZRotate X V (-m) (-l) (f ≫ (rightDualTensorPowIntIso V m).hom) =
      frobeniusSchurZRotate X Vᘁ m l f ≫ (rightDualTensorPowIntIso V m).hom := by
  match m with
  | (0 : ℕ) =>
    -- The type of `f` depends on the exponent, so the casts of `0` cannot be rewritten to `0`.
    -- The two steps below hold because `((0 : ℕ) : ℤ)` and its negative both reduce to `0`.
    have hi : rightDualTensorPowIntIso V (0 : ℕ) = Iso.refl (𝟙_ C) :=
      rightDualTensorPowIntIso_zero V
    have hz (g : X.1 ⟶ 𝟙_ C) : frobeniusSchurZRotate X V (-(0 : ℕ)) (-l) g =
        frobeniusSchurRotate X V 0 (-l) g := frobeniusSchurZRotate_natCast X V 0 (-l) g
    rw [hi, hz, frobeniusSchurZRotate_natCast, frobeniusSchurRotate_zero_rightDual, Iso.refl_hom,
      Category.comp_id, Category.comp_id]
  | (n + 1 : ℕ) =>
    rw [rightDualTensorPowIntIso_natCast_succ, frobeniusSchurZRotate_neg_natCast_succ,
      frobeniusSchurZRotate_natCast, neg_neg, Iso.refl_hom, Category.comp_id, Category.comp_id]
  | Int.negSucc n =>
    rw [rightDualTensorPowIntIso_negSucc, frobeniusSchurZRotate_neg_negSucc,
      frobeniusSchurZRotate_negSucc, frobeniusSchurRotate_comp_tensorPowMapIso_hom]

variable {X} in
/-- `E_{X,V}^{(m,l)}` is natural in `X`. -/
theorem frobeniusSchurZRotate_f_comp {Z : Center C} (a : Z ⟶ X) (m l : ℤ)
    (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate Z V m l (a.f ≫ f) = a.f ≫ frobeniusSchurZRotate X V m l f := by
  match m with
  | (m : ℕ) => simp only [frobeniusSchurZRotate_natCast, frobeniusSchurRotate_f_comp]
  | Int.negSucc m => simp only [frobeniusSchurZRotate_negSucc, frobeniusSchurRotate_f_comp]

/-- `E_{X,V}^{(m,l)}` is natural in `V` for isomorphisms. -/
theorem frobeniusSchurZRotate_comp_tensorPowIntMapIso_hom {V W : C} (e : V ≅ W) (m l : ℤ)
    (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X W m l (f ≫ (tensorPowIntMapIso e m).hom) =
      frobeniusSchurZRotate X V m l f ≫ (tensorPowIntMapIso e m).hom := by
  match m with
  | (m : ℕ) =>
    rw [tensorPowIntMapIso_natCast, frobeniusSchurZRotate_natCast, frobeniusSchurZRotate_natCast,
      frobeniusSchurRotate_comp_tensorPowMapIso_hom]
  | Int.negSucc m =>
    rw [tensorPowIntMapIso_negSucc, frobeniusSchurZRotate_negSucc, frobeniusSchurZRotate_negSucc,
      frobeniusSchurRotate_comp_tensorPowMapIso_hom]

/-- **Additivity in `l`**, for `k` and `l` of the same sign: `E^{(m,k+l)} = E^{(m,k)} E^{(m,l)}`.
This includes the case `m = 0`. -/
theorem frobeniusSchurZRotate_index_add_of_mul_nonneg (m : ℤ) {k l : ℤ} (h : 0 ≤ k * l)
    (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m (k + l) f =
      frobeniusSchurZRotate X V m k (frobeniusSchurZRotate X V m l f) := by
  match m with
  | (m : ℕ) =>
    simp only [frobeniusSchurZRotate_natCast]
    exact frobeniusSchurRotate_index_add_of_mul_nonneg X V m h f
  | Int.negSucc m =>
    simp only [frobeniusSchurZRotate_negSucc]
    rw [neg_add, frobeniusSchurRotate_index_add_of_mul_nonneg X Vᘁ _ (by rwa [neg_mul_neg])]

section NeZero

variable (m : ℤ) [NeZero m]

/-- **Additivity in `l`**, for `m ≠ 0`: `E^{(m,k+l)} = E^{(m,k)} E^{(m,l)}` for all integers `k`
and `l`. -/
theorem frobeniusSchurZRotate_index_add (k l : ℤ) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m (k + l) f =
      frobeniusSchurZRotate X V m k (frobeniusSchurZRotate X V m l f) := by
  match m, ‹NeZero m›, f with
  | (m : ℕ), _, f =>
    have : NeZero m := ⟨fun h ↦ NeZero.ne (m : ℤ) (by simp [h])⟩
    simp only [frobeniusSchurZRotate_natCast]
    exact frobeniusSchurRotate_index_add X V m k l f
  | Int.negSucc m, _, f =>
    simp only [frobeniusSchurZRotate_negSucc]
    rw [neg_add, frobeniusSchurRotate_index_add]

/-- For `m ≠ 0`, `E^{(m,-l)}` is a left inverse of `E^{(m,l)}`. -/
@[simp]
theorem frobeniusSchurZRotate_neg_frobeniusSchurZRotate (l : ℤ) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m (-l) (frobeniusSchurZRotate X V m l f) = f := by
  rw [← frobeniusSchurZRotate_index_add, neg_add_cancel, frobeniusSchurZRotate_index_zero]

/-- For `m ≠ 0`, `E^{(m,-l)}` is a right inverse of `E^{(m,l)}`. -/
@[simp]
theorem frobeniusSchurZRotate_frobeniusSchurZRotate_neg (l : ℤ) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m l (frobeniusSchurZRotate X V m (-l) f) = f := by
  rw [← frobeniusSchurZRotate_index_add, add_neg_cancel, frobeniusSchurZRotate_index_zero]

/-- For `m ≠ 0`, the operators `E^{(m,l)}` are invertible. -/
theorem frobeniusSchurZRotate_bijective (l : ℤ) :
    Function.Bijective (frobeniusSchurZRotate X V m l) :=
  Function.bijective_iff_has_inverse.2 ⟨frobeniusSchurZRotate X V m (-l),
    frobeniusSchurZRotate_neg_frobeniusSchurZRotate X V m l,
    frobeniusSchurZRotate_frobeniusSchurZRotate_neg X V m l⟩

end NeZero

/-- **Ng–Schauenburg**: `E^{(m,m+l)}(f) = E^{(m,l)}(f) ∘ θ_X⁻¹`. -/
theorem frobeniusSchurZRotate_self_add (m l : ℤ) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m (m + l) f =
      ((balancedOfBraidedPivotal (Center C)).twist.inv.app X).f ≫
        frobeniusSchurZRotate X V m l f := by
  match m with
  | (m : ℕ) =>
    simp only [frobeniusSchurZRotate_natCast]
    exact frobeniusSchurRotate_self_add X V m l f
  | Int.negSucc m =>
    simp only [frobeniusSchurZRotate_negSucc]
    rw [neg_add, Int.neg_negSucc, frobeniusSchurRotate_self_add]

/-- The rotation with `l = m` is the inverse twist: `E^{(m,m)}(f) = f ∘ θ_X⁻¹`. -/
theorem frobeniusSchurZRotate_self (m : ℤ) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m m f =
      ((balancedOfBraidedPivotal (Center C)).twist.inv.app X).f ≫ f := by
  simpa using frobeniusSchurZRotate_self_add X V m 0 f

/-- The rotation with `l = -m` is the twist: `E^{(m,-m)}(f) = f ∘ θ_X`. -/
theorem frobeniusSchurZRotate_neg_self (m : ℤ) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m (-m) f =
      ((balancedOfBraidedPivotal (Center C)).twist.hom.app X).f ≫ f := by
  match m with
  | (m : ℕ) => rw [frobeniusSchurZRotate_natCast, frobeniusSchurRotate_neg_self]
  | Int.negSucc m =>
    rw [frobeniusSchurZRotate_negSucc, Int.neg_negSucc, frobeniusSchurRotate_neg_self]

/-- `E^{(m,mN+l)}(f) = E^{(m,l)}(f) ∘ θ_X⁻ᴺ`, for every integer `m`. The exponent of the twist has
the same sign for `m < 0`, because both indices change sign in the passage to `Vᘁ`. -/
theorem frobeniusSchurZRotate_mul_add (m : ℤ) (N : ℕ) (l : ℤ) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m (m * N + l) f =
      ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N).asIso.inv.f ≫
        frobeniusSchurZRotate X V m l f := by
  match m with
  | (m : ℕ) =>
    simp only [frobeniusSchurZRotate_natCast]
    exact frobeniusSchurRotate_mul_add X V m N l f
  | Int.negSucc m =>
    simp only [frobeniusSchurZRotate_negSucc]
    rw [neg_add, ← neg_mul, Int.neg_negSucc, frobeniusSchurRotate_mul_add]

/-- If `θ_X^N = id`, then `E^{(m,l)}` depends only on `l` modulo `m N`. -/
theorem frobeniusSchurZRotate_mul_add_of_pow_eq_one (m : ℤ) {N : ℕ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1) (l : ℤ)
    (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m (m * N + l) f = frobeniusSchurZRotate X V m l f := by
  rw [frobeniusSchurZRotate_mul_add, h]
  simp only [Aut.one_asIso, Iso.refl_inv, id_f, Category.id_comp]

/-- **The period of the rotation**: if `θ_X^N = id`, then `E^{(m,|m| N)} = id`. -/
theorem frobeniusSchurZRotate_natAbs_mul_eq_self_of_pow_eq_one (m : ℤ) {N : ℕ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1)
    (f : X.1 ⟶ tensorPowInt V m) : frobeniusSchurZRotate X V m (m.natAbs * N) f = f := by
  rcases Int.natAbs_eq m with hm | hm
  · rw [← hm]
    simpa using frobeniusSchurZRotate_mul_add_of_pow_eq_one X V m h 0 f
  · rw [show (m.natAbs : ℤ) = -m by omega,
      ← frobeniusSchurZRotate_mul_add_of_pow_eq_one X V m h (-m * N) f]
    simp

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- `E_{X,V}^{(m,l)}` is additive. -/
@[simp]
theorem frobeniusSchurZRotate_add (m l : ℤ) (f g : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m l (f + g) =
      frobeniusSchurZRotate X V m l f + frobeniusSchurZRotate X V m l g := by
  match m with
  | (m : ℕ) => simp only [frobeniusSchurZRotate_natCast, frobeniusSchurRotate_add]
  | Int.negSucc m =>
    simp only [frobeniusSchurZRotate_negSucc]
    exact frobeniusSchurRotate_add X Vᘁ (m + 1) (-l) f g

/-- `E_{X,V}^{(m,l)}` is `k`-linear. -/
@[simp]
theorem frobeniusSchurZRotate_smul {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
    (m l : ℤ) (c : k) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZRotate X V m l (c • f) = c • frobeniusSchurZRotate X V m l f := by
  match m with
  | (m : ℕ) => simp only [frobeniusSchurZRotate_natCast, frobeniusSchurRotate_smul]
  | Int.negSucc m =>
    simp only [frobeniusSchurZRotate_negSucc]
    exact frobeniusSchurRotate_smul X Vᘁ (m + 1) (-l) c f

variable (k : Type*)

section Semiring

variable [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The operator `E_{X,V}^{(m,l)}` as a `k`-linear endomorphism of `X.1 ⟶ V^m`. -/
noncomputable def frobeniusSchurZEnd (m l : ℤ) : Module.End k (X.1 ⟶ tensorPowInt V m) where
  toFun := frobeniusSchurZRotate X V m l
  map_add' := frobeniusSchurZRotate_add X V m l
  map_smul' := frobeniusSchurZRotate_smul X V m l

/-- The linear operator `frobeniusSchurZEnd X V k m l` is `frobeniusSchurZRotate X V m l`. -/
@[simp]
theorem frobeniusSchurZEnd_apply (m l : ℤ) (f : X.1 ⟶ tensorPowInt V m) :
    frobeniusSchurZEnd X V k m l f = frobeniusSchurZRotate X V m l f :=
  (rfl)

/-- For a natural number `m`, the operator is `frobeniusSchurEnd`. -/
@[simp]
theorem frobeniusSchurZEnd_natCast (m : ℕ) (l : ℤ) :
    frobeniusSchurZEnd X V k m l = frobeniusSchurEnd X V k m l :=
  LinearMap.ext fun f ↦ by
    rw [frobeniusSchurZEnd_apply, frobeniusSchurZRotate_natCast, frobeniusSchurEnd_apply]

/-- For `m < 0`, the operator is `frobeniusSchurEnd` for the dual object. -/
@[simp]
theorem frobeniusSchurZEnd_negSucc (m : ℕ) (l : ℤ) :
    frobeniusSchurZEnd X V k (Int.negSucc m) l = frobeniusSchurEnd X Vᘁ k (m + 1) (-l) :=
  LinearMap.ext fun f ↦ by
    rw [frobeniusSchurZEnd_apply, frobeniusSchurZRotate_negSucc, frobeniusSchurEnd_apply]

/-- `E^{(m,0)} = 1`. -/
@[simp]
theorem frobeniusSchurZEnd_index_zero (m : ℤ) : frobeniusSchurZEnd X V k m 0 = 1 :=
  LinearMap.ext fun f ↦ by simp

/-- `E^{(m,k+l)} = E^{(m,k)} E^{(m,l)}` for `m ≠ 0`. -/
theorem frobeniusSchurZEnd_index_add (m : ℤ) [NeZero m] (l l' : ℤ) :
    frobeniusSchurZEnd X V k m (l + l') =
      frobeniusSchurZEnd X V k m l * frobeniusSchurZEnd X V k m l' :=
  LinearMap.ext fun f ↦ by simp [frobeniusSchurZRotate_index_add]

/-- For `m ≠ 0`, the operators `E^{(m,l)}` are units of the endomorphism ring. -/
theorem isUnit_frobeniusSchurZEnd (m : ℤ) [NeZero m] (l : ℤ) :
    IsUnit (frobeniusSchurZEnd X V k m l) := by
  have h : ⇑(frobeniusSchurZEnd X V k m l) = frobeniusSchurZRotate X V m l :=
    funext (frobeniusSchurZEnd_apply X V k m l)
  rw [Module.End.isUnit_iff, h]
  exact frobeniusSchurZRotate_bijective X V m l

/-- The powers of the operators: `(E^{(m,l)})^j = E^{(m,j l)}` for all integers `m` and `l` and
every natural number `j`. This includes the case `m = 0`. -/
theorem frobeniusSchurZEnd_pow (m l : ℤ) (j : ℕ) :
    frobeniusSchurZEnd X V k m l ^ j = frobeniusSchurZEnd X V k m (j * l) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : 0 ≤ (j * l) * l := by
      rw [mul_assoc]
      exact mul_nonneg j.cast_nonneg (mul_self_nonneg l)
    refine LinearMap.ext fun f ↦ ?_
    rw [pow_succ, ih, Nat.cast_succ, add_one_mul, mul_apply_eq_comp, frobeniusSchurZEnd_apply,
      frobeniusSchurZEnd_apply, frobeniusSchurZEnd_apply,
      frobeniusSchurZRotate_index_add_of_mul_nonneg X V m h]

/-- `E^{(m,l)}` is the `l`-th power of `E^{(m,1)}`, for a natural number `l`. This includes the
case `m = 0`. -/
theorem frobeniusSchurZEnd_index_natCast (m : ℤ) (l : ℕ) :
    frobeniusSchurZEnd X V k m l = frobeniusSchurZEnd X V k m 1 ^ l := by
  rw [frobeniusSchurZEnd_pow, mul_one]

/-- If `θ_X^N = id`, then `(E^{(m,l)})^(|m| N) = 1` for all integers `m` and `l`. -/
theorem frobeniusSchurZEnd_pow_natAbs_mul_eq_one_of_pow_eq_one (m l : ℤ) {N : ℕ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1) :
    frobeniusSchurZEnd X V k m l ^ (m.natAbs * N) = 1 := by
  have hl : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^
      (N * l.natAbs) = 1 := by rw [pow_mul, h, one_pow]
  -- The index `|m| N l` is `m N |l|` or its negative, and both are periods.
  have hpos : frobeniusSchurZEnd X V k m (m * (N * l.natAbs : ℕ)) = 1 :=
    LinearMap.ext fun f ↦ by
      simpa using frobeniusSchurZRotate_mul_add_of_pow_eq_one X V m hl 0 f
  have hneg : frobeniusSchurZEnd X V k m (-(m * (N * l.natAbs : ℕ))) = 1 :=
    LinearMap.ext fun f ↦ by
      simpa using (frobeniusSchurZRotate_mul_add_of_pow_eq_one X V m hl
        (-(m * (N * l.natAbs : ℕ))) f).symm
  have hind : ((m.natAbs * N : ℕ) : ℤ) * l = m * (N * l.natAbs : ℕ) ∨
      ((m.natAbs * N : ℕ) : ℤ) * l = -(m * (N * l.natAbs : ℕ)) := by
    have h' : ((m.natAbs * N : ℕ) : ℤ) * l = N * (m.natAbs * l) := by push_cast; ring
    have h'' : m * (N * l.natAbs : ℕ) = N * (m * l.natAbs) := by push_cast; ring
    rw [h', h'', ← mul_neg]
    rcases Int.natAbs_eq m with hm | hm <;> rcases Int.natAbs_eq l with hl | hl
    · left; rw [← hm, ← hl]
    · right; rw [← hm, ← mul_neg, ← hl]
    · right; rw [← hl, ← neg_mul, show (m.natAbs : ℤ) = -m by omega]
    · left; rw [show (m.natAbs : ℤ) = -m by omega, neg_mul, ← mul_neg,
        show (l.natAbs : ℤ) = -l by omega]
  rw [frobeniusSchurZEnd_pow]
  rcases hind with hi | hi
  · rw [hi, hpos]
  · rw [hi, hneg]

/-- If `θ_X^N = id`, then `(E^{(m,1)})^(|m| N) = 1`. -/
theorem frobeniusSchurZEnd_one_pow_natAbs_mul_eq_one_of_pow_eq_one (m : ℤ) {N : ℕ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1) :
    frobeniusSchurZEnd X V k m 1 ^ (m.natAbs * N) = 1 :=
  frobeniusSchurZEnd_pow_natAbs_mul_eq_one_of_pow_eq_one X V k m 1 h

end Semiring

section CommSemiring

variable [CommSemiring k] [Linear k C] [MonoidalLinear k C]

/-- The *generalized Frobenius–Schur indicator* `ν_{m,l}^X(V)` of Ng and Schauenburg, for
`X : Center C`, `V : C` and integers `m` and `l`: the trace of `E_{X,V}^{(m,l)}` on `X.1 ⟶ V^m`. If
this module is not finite and free over `k`, it is `0`, by the convention of
`LinearMap.trace`. -/
noncomputable def frobeniusSchurZIndicator (m l : ℤ) : k :=
  LinearMap.trace k _ (frobeniusSchurZEnd X V k m l)

/-- The defining formula of the generalized indicator. -/
theorem frobeniusSchurZIndicator_def (m l : ℤ) :
    frobeniusSchurZIndicator X V k m l = LinearMap.trace k _ (frobeniusSchurZEnd X V k m l) :=
  (rfl)

/-- For a natural number `m`, the indicator is `frobeniusSchurIndicator`. -/
@[simp]
theorem frobeniusSchurZIndicator_natCast (m : ℕ) (l : ℤ) :
    frobeniusSchurZIndicator X V k m l = frobeniusSchurIndicator X V k m l := by
  rw [frobeniusSchurZIndicator_def, frobeniusSchurZEnd_natCast, frobeniusSchurIndicator_def]

/-- For `m < 0`, the indicator is `frobeniusSchurIndicator` for the dual object. -/
@[simp]
theorem frobeniusSchurZIndicator_negSucc (m : ℕ) (l : ℤ) :
    frobeniusSchurZIndicator X V k (Int.negSucc m) l =
      frobeniusSchurIndicator X Vᘁ k (m + 1) (-l) := by
  rw [frobeniusSchurZIndicator_def, frobeniusSchurZEnd_negSucc, frobeniusSchurIndicator_def]

/-- If `θ_X^N = id`, then `ν_{m,l}^X(V)` depends only on `l` modulo `m N`. -/
theorem frobeniusSchurZIndicator_mul_add_of_pow_eq_one (m : ℤ) {N : ℕ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1) (l : ℤ) :
    frobeniusSchurZIndicator X V k m (m * N + l) = frobeniusSchurZIndicator X V k m l := by
  have hE : frobeniusSchurZEnd X V k m (m * N + l) = frobeniusSchurZEnd X V k m l :=
    LinearMap.ext fun f ↦ by
      rw [frobeniusSchurZEnd_apply, frobeniusSchurZEnd_apply,
        frobeniusSchurZRotate_mul_add_of_pow_eq_one X V m h]
  rw [frobeniusSchurZIndicator_def, frobeniusSchurZIndicator_def, hE]

/-- Indicators agree if an isomorphism of the targets intertwines the operators. -/
private theorem frobeniusSchurZIndicator_eq_of_comp {V W : C} {m l m' l' : ℤ}
    (e : tensorPowInt V m ≅ tensorPowInt W m') (h : ∀ f : X.1 ⟶ tensorPowInt V m,
      frobeniusSchurZRotate X W m' l' (f ≫ e.hom) = frobeniusSchurZRotate X V m l f ≫ e.hom) :
    frobeniusSchurZIndicator X V k m l = frobeniusSchurZIndicator X W k m' l' := by
  let L := Linear.homCongr k (Iso.refl X.1) e
  have hL : L.conj (frobeniusSchurZEnd X V k m l) = frobeniusSchurZEnd X W k m' l' := by
    refine LinearMap.ext fun f ↦ ?_
    simp [L, LinearEquiv.conj_apply_apply, Linear.homCongr_apply, Linear.homCongr_symm_apply, ← h]
  rw [frobeniusSchurZIndicator_def, frobeniusSchurZIndicator_def, ← hL,
    LinearMap.trace_linearEquiv_conj]

/-- The generalized indicators of isomorphic objects `V` and `W` agree. -/
theorem frobeniusSchurZIndicator_congr {V W : C} (e : V ≅ W) (m l : ℤ) :
    frobeniusSchurZIndicator X V k m l = frobeniusSchurZIndicator X W k m l :=
  frobeniusSchurZIndicator_eq_of_comp X k (tensorPowIntMapIso e m)
    (frobeniusSchurZRotate_comp_tensorPowIntMapIso_hom X e m l)

/-- **Indicators of the dual object**: `ν_{m,l}^X(Vᘁ) = ν_{-m,-l}^X(V)`. -/
theorem frobeniusSchurZIndicator_rightDual (m l : ℤ) :
    frobeniusSchurZIndicator X Vᘁ k m l = frobeniusSchurZIndicator X V k (-m) (-l) :=
  frobeniusSchurZIndicator_eq_of_comp X k (rightDualTensorPowIntIso V m)
    (frobeniusSchurZRotate_rightDual X V m l)

variable {X} in
/-- The generalized indicators for isomorphic objects `X` and `Y` of the centre agree. -/
theorem frobeniusSchurZIndicator_congr_center {Y : Center C} (e : X ≅ Y) (m l : ℤ) :
    frobeniusSchurZIndicator X V k m l = frobeniusSchurZIndicator Y V k m l := by
  match m with
  | (m : ℕ) =>
    rw [frobeniusSchurZIndicator_natCast, frobeniusSchurZIndicator_natCast,
      frobeniusSchurIndicator_congr_center V k e]
  | Int.negSucc m =>
    rw [frobeniusSchurZIndicator_negSucc, frobeniusSchurZIndicator_negSucc,
      frobeniusSchurIndicator_congr_center Vᘁ k e]

end CommSemiring

end Linear

end CategoryTheory.Center
