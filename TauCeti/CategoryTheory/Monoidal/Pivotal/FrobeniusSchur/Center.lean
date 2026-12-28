/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Encircle
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Generalized Frobenius–Schur indicators

Let `C` be a pivotal category, `X : Center C` and `V : C`. For `m : ℕ` and `l : ℤ`, Ng and
Schauenburg define an operator `E_{X,V}^{(m,l)}` on `X.1 ⟶ V^⊗m`. For `l ≥ 0` it leads a strand
`V^⊗l` around `X` from the left to the right, using the half-braiding of `X`, and re-brackets
`V^⊗m ⊗ V^⊗l` as `V^⊗l ⊗ V^⊗m`. For `l < 0` it leads a strand `V^⊗(-l)` around `X` in the other
direction. This is `CategoryTheory.Center.frobeniusSchurRotate X V m l`. No power of a rotation
enters the definition; that `E^{(m,l)}` is the `l`-th power of `E^{(m,1)}` for `l ≥ 0` is
`CategoryTheory.Center.frobeniusSchurEnd_index_natCast`.

The operators satisfy `E^{(m,k+l)} = E^{(m,k)} E^{(m,l)}` if `k l ≥ 0` or `m ≠ 0`, and
`E^{(m,m+l)}(f) = E^{(m,l)}(f) ∘ θ_X⁻¹`. Consequently `E^{(m,mN)} = id` if `θ_X^N = id`. For `X`
the unit of the centre and `n : ℕ`, `E^{(n+1,1)}` is the operator
`TauCeti.frobeniusSchurRotate V n` on `𝟙_ C ⟶ V^⊗(n+1)`, whose trace is the ordinary
Frobenius–Schur indicator `ν_{n+1}(V)`. In the linear case, the *generalized Frobenius–Schur
indicator* `ν_{m,l}^X(V)` is the trace of `E_{X,V}^{(m,l)}`.

## Conventions

The twist `θ` is that of `TauCeti.balancedOfBraidedPivotal (Center C)`, that is
`θ_X = φ_X ≫ u_X⁻¹` for the pivotal isomorphism `φ_X : X ≅ Xᘁᘁ` and the Drinfeld isomorphism `u_X`
of the braiding of the centre, which at `(X, β)` is `β`. Its inverse is the loop
`X ⟶ X ⊗ Xᘁ ⊗ X ⟶ Xᘁ ⊗ X ⊗ X ⟶ X` through `β Xᘁ`
(`CategoryTheory.Center.balancedOfBraidedPivotal_twist_inv_app_f`), the same loop as in the diagram
`CategoryTheory.Center.encircle_eq_coevaluation_comp` of `E^{(m,l)}` for `l ≥ 0`. This is why the
*inverse* twist occurs in `E^{(m,m)}(f) = f ∘ θ_X⁻¹`, which has the form of Lemma 2.7 of Ng and
Schauenburg.

Only the exponents `m ≥ 0` are treated here. The operators for all integers `m`, where `V^⊗m` is a
tensor power of the dual of `V` if `m < 0`, are `CategoryTheory.Center.frobeniusSchurZRotate` in
`TauCeti/CategoryTheory/Monoidal/Pivotal/FrobeniusSchur/Center/ZPow.lean`.

The strand led around `X` is `V^⊗|l|`, and it is closed with its chosen right dual `(V^⊗|l|)ᘁ`, for
both signs of `l`. Ng and Schauenburg close it instead with the tensor power `(Vᘁ)^⊗|l|` of the
dual. The operator does not depend on this choice: by
`CategoryTheory.Center.encircle_eq_of_exactPairing` and
`CategoryTheory.Center.coencircle_eq_of_exactPairing` the strand may be closed with any dual, and
`TauCeti.tensorPowIntExactPairing` is the duality with the tensor power of the dual.

## Main declarations

* `CategoryTheory.Center.frobeniusSchurRotate`: the operator `E_{X,V}^{(m,l)}`;
* `CategoryTheory.Center.frobeniusSchurRotate_index_add_of_mul_nonneg` and
  `CategoryTheory.Center.frobeniusSchurRotate_index_add`: additivity in `l`;
* `CategoryTheory.Center.frobeniusSchurRotate_self_add`: the relation with the twist, with
  `CategoryTheory.Center.frobeniusSchurRotate_self` and
  `CategoryTheory.Center.frobeniusSchurRotate_neg_self` for `l = m` and `l = -m`, and
  `CategoryTheory.Center.frobeniusSchurRotate_mul_eq_self_of_pow_eq_one`: the period `m N` when
  `θ_X^N = id`;
* `CategoryTheory.Center.frobeniusSchurRotate_one_eq_encircle` and
  `CategoryTheory.Center.frobeniusSchurRotate_neg_one_eq_coencircle`: `E^{(m,1)}` and `E^{(m,-1)}`
  lead a single strand `V` around `X`;
* `CategoryTheory.Center.twist_pow_hom_f_comp_eq_coencircle` and
  `CategoryTheory.Center.twist_pow_inv_f_comp_eq_encircle`: composing `f : X.1 ⟶ V` with a power of
  the twist of `X` leads a strand `V^⊗n` around `X`;
* `CategoryTheory.Center.frobeniusSchurRotate_neg_frobeniusSchurRotate`,
  `CategoryTheory.Center.frobeniusSchurRotate_frobeniusSchurRotate_neg` and
  `CategoryTheory.Center.frobeniusSchurRotate_bijective`: invertibility for `m ≠ 0`;
* `CategoryTheory.Center.frobeniusSchurRotate_f_comp` and
  `CategoryTheory.Center.frobeniusSchurRotate_comp_tensorPowMap`: naturality in `X`, and in `V` for
  `m ≠ 0`; for isomorphisms of `V` the case `m = 0` is included
  (`CategoryTheory.Center.frobeniusSchurRotate_comp_tensorPowMapIso_hom`);
* `CategoryTheory.Center.frobeniusSchurRotate_unit`: the comparison with
  `TauCeti.frobeniusSchurRotate`;
* `CategoryTheory.Center.frobeniusSchurEnd`: the operator as a linear endomorphism, with
  `CategoryTheory.Center.frobeniusSchurEnd_index_natCast`: it is a power of `E^{(m,1)}` for `l ≥ 0`;
* `CategoryTheory.Center.frobeniusSchurIndicator`: the generalized indicator `ν_{m,l}^X(V)`.

## References

* S.-H. Ng, P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur indicators*,
  Comm. Math. Phys. **300** (2010), 1–46, [arXiv:0806.2493](https://arxiv.org/abs/0806.2493),
  Definition 2.1, Remarks 2.4 and 2.6, Lemmas 2.5 and 2.7
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  (X : Center C) (V : C)

/-- The operator `E_{X,V}^{(m,l)}` of Ng and Schauenburg on `X.1 ⟶ V^⊗m`, for `m : ℕ` and `l : ℤ`:
lead a strand `V^⊗l` around `X` from the left to the right if `l ≥ 0`, and a strand `V^⊗(-l)` from
the right to the left if `l < 0`. -/
noncomputable def frobeniusSchurRotate (m : ℕ) :
    ℤ → (X.1 ⟶ tensorPow V m) → (X.1 ⟶ tensorPow V m)
  | Int.ofNat l, f => encircle X (f ▷ tensorPow V l ≫ (tensorPowAddCommIso V m l).hom)
  | Int.negSucc l, f =>
    coencircle X (tensorPow V (l + 1) ◁ f ≫ (tensorPowAddCommIso V (l + 1) m).hom)

/-- The defining formula of `E^{(m,l)}` for `l ≥ 0`. -/
theorem frobeniusSchurRotate_index_natCast (m l : ℕ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m l f =
      encircle X (f ▷ tensorPow V l ≫ (tensorPowAddCommIso V m l).hom) :=
  (rfl)

/-- The operator `E^{(m,0)}` is the identity. -/
@[simp]
theorem frobeniusSchurRotate_index_zero (m : ℕ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m 0 f = f := by
  rw [← Nat.cast_zero, frobeniusSchurRotate_index_natCast, encircle_unit,
    tensorPowAddCommIso_zero_right_hom]
  simp

/-- The formula of `E^{(m,-l)}` for `l ≥ 0`. -/
theorem frobeniusSchurRotate_index_neg_natCast (m l : ℕ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (-l) f =
      coencircle X (tensorPow V l ◁ f ≫ (tensorPowAddCommIso V l m).hom) := by
  cases l with
  | zero =>
    rw [Nat.cast_zero, neg_zero, frobeniusSchurRotate_index_zero, coencircle_unit,
      tensorPowAddCommIso_zero_left_hom]
    simp
  | succ l => rw [Int.neg_ofNat_succ, frobeniusSchurRotate]

variable {X} in
/-- `E_{X,V}^{(m,l)}` is natural in `X`. -/
theorem frobeniusSchurRotate_f_comp {Z : Center C} (a : Z ⟶ X) (m : ℕ) (l : ℤ)
    (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate Z V m l (a.f ≫ f) = a.f ≫ frobeniusSchurRotate X V m l f := by
  obtain ⟨l, rfl | rfl⟩ := l.eq_nat_or_neg
  · rw [frobeniusSchurRotate_index_natCast, frobeniusSchurRotate_index_natCast,
      ← encircle_f_whiskerRight_comp, comp_whiskerRight, Category.assoc]
  · rw [frobeniusSchurRotate_index_neg_natCast, frobeniusSchurRotate_index_neg_natCast,
      ← coencircle_whiskerLeft_f_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- `E_{X,V}^{(m,l)}` is natural in `V` for isomorphisms, for every `m`. For `m ≠ 0` it is natural
for all morphisms, by `frobeniusSchurRotate_comp_tensorPowMap`. -/
theorem frobeniusSchurRotate_comp_tensorPowMapIso_hom {V W : C} (e : V ≅ W) (m : ℕ) (l : ℤ)
    (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X W m l (f ≫ (tensorPowMapIso e m).hom) =
      frobeniusSchurRotate X V m l f ≫ (tensorPowMapIso e m).hom := by
  let b := tensorPowMapIso e m
  obtain ⟨l, rfl | rfl⟩ := l.eq_nat_or_neg
  · let a := tensorPowMapIso e l
    -- The encircled morphism for `W`, with the strand `W^⊗l` at its end replaced by `V^⊗l`.
    let g : X.1 ⊗ tensorPow W l ⟶ tensorPow V l ⊗ tensorPow W m :=
      (f ≫ b.hom) ▷ tensorPow W l ≫ (tensorPowAddCommIso W m l).hom ≫ a.inv ▷ tensorPow W m
    have hW : g ≫ a.hom ▷ tensorPow W m =
        (f ≫ b.hom) ▷ tensorPow W l ≫ (tensorPowAddCommIso W m l).hom := by simp [g]
    have hn : tensorPow V m ◁ a.hom ≫ b.hom ▷ tensorPow W l ≫ (tensorPowAddCommIso W m l).hom =
        (tensorPowAddCommIso V m l).hom ≫ tensorPow V l ◁ b.hom ≫ a.hom ▷ tensorPow W m := by
      simpa [a, b, tensorHom_def'] using tensorPowAddCommIso_hom_naturality e.hom m l
    have hV : X.1 ◁ a.hom ≫ g =
        (f ▷ tensorPow V l ≫ (tensorPowAddCommIso V m l).hom) ≫ tensorPow V l ◁ b.hom :=
      calc
        _ = f ▷ tensorPow V l ≫ (tensorPow V m ◁ a.hom ≫ b.hom ▷ tensorPow W l ≫
            (tensorPowAddCommIso W m l).hom) ≫ a.inv ▷ tensorPow W m := by
          simp only [g, comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
        _ = _ := by rw [hn]; simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    rw [frobeniusSchurRotate_index_natCast, frobeniusSchurRotate_index_natCast, ← hW,
      encircle_comp_whiskerRight, hV, encircle_comp_whiskerLeft]
  · let a := tensorPowMapIso e l
    -- The encircled morphism for `W`, with the strand `W^⊗l` at its end replaced by `V^⊗l`.
    let g : tensorPow W l ⊗ X.1 ⟶ tensorPow W m ⊗ tensorPow V l :=
      tensorPow W l ◁ (f ≫ b.hom) ≫ (tensorPowAddCommIso W l m).hom ≫ tensorPow W m ◁ a.inv
    have hW : g ≫ tensorPow W m ◁ a.hom =
        tensorPow W l ◁ (f ≫ b.hom) ≫ (tensorPowAddCommIso W l m).hom := by simp [g]
    have hn : a.hom ▷ tensorPow V m ≫ tensorPow W l ◁ b.hom ≫ (tensorPowAddCommIso W l m).hom =
        (tensorPowAddCommIso V l m).hom ≫ b.hom ▷ tensorPow V l ≫ tensorPow W m ◁ a.hom := by
      simpa [a, b, tensorHom_def] using tensorPowAddCommIso_hom_naturality e.hom l m
    have hV : a.hom ▷ X.1 ≫ g =
        (tensorPow V l ◁ f ≫ (tensorPowAddCommIso V l m).hom) ≫ b.hom ▷ tensorPow V l :=
      calc
        _ = tensorPow V l ◁ f ≫ (a.hom ▷ tensorPow V m ≫ tensorPow W l ◁ b.hom ≫
            (tensorPowAddCommIso W l m).hom) ≫ tensorPow W m ◁ a.inv := by
          simp only [g, MonoidalCategory.whiskerLeft_comp, Category.assoc,
            ← whisker_exchange_assoc]
        _ = _ := by rw [hn]; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
    rw [frobeniusSchurRotate_index_neg_natCast, frobeniusSchurRotate_index_neg_natCast, ← hW,
      coencircle_comp_whiskerLeft, hV, coencircle_comp_whiskerRight]

/-- Additivity of `E^{(m,l)}` for nonnegative `l`. -/
private theorem frobeniusSchurRotate_index_natCast_add (m a b : ℕ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (b + a : ℕ) f =
      frobeniusSchurRotate X V m b (frobeniusSchurRotate X V m a f) := by
  let e := tensorPowAddIso V a b
  have h := encircle_comp_whiskerRight X e.hom
    (f ▷ tensorPow V (b + a) ≫ (tensorPowAddCommIso V m (b + a)).hom ≫ e.inv ▷ tensorPow V m)
  simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id] at h
  rw [frobeniusSchurRotate_index_natCast, frobeniusSchurRotate_index_natCast,
    frobeniusSchurRotate_index_natCast, ← encircle_tensor, h, whisker_exchange_assoc,
    whiskerLeft_tensorPowAddIso_hom_comp_tensorPowAddCommIso_hom_assoc, hom_inv_whiskerRight]
  congr 1
  monoidal

/-- Additivity of `E^{(m,l)}` for nonpositive `l`. -/
private theorem frobeniusSchurRotate_index_neg_natCast_add (m a b : ℕ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (-(b + a : ℕ)) f =
      frobeniusSchurRotate X V m (-a) (frobeniusSchurRotate X V m (-b) f) := by
  let e := tensorPowAddIso V a b
  have h := coencircle_comp_whiskerLeft X e.hom
    (tensorPow V (b + a) ◁ f ≫ (tensorPowAddCommIso V (b + a) m).hom ≫ tensorPow V m ◁ e.inv)
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id] at h
  rw [frobeniusSchurRotate_index_neg_natCast, frobeniusSchurRotate_index_neg_natCast,
    frobeniusSchurRotate_index_neg_natCast, ← coencircle_tensor, h, ← whisker_exchange_assoc,
    tensorPowAddIso_hom_whiskerRight_comp_tensorPowAddCommIso_hom_assoc, whiskerLeft_hom_inv]
  congr 1
  monoidal

/-- **Additivity in `l`**, for `k` and `l` of the same sign: `E^{(m,k+l)} = E^{(m,k)} E^{(m,l)}`.
This includes the case `m = 0`. -/
theorem frobeniusSchurRotate_index_add_of_mul_nonneg (m : ℕ) {k l : ℤ} (h : 0 ≤ k * l)
    (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (k + l) f =
      frobeniusSchurRotate X V m k (frobeniusSchurRotate X V m l f) := by
  rcases mul_nonneg_iff.1 h with ⟨hk, hl⟩ | ⟨hk, hl⟩
  · lift k to ℕ using hk
    lift l to ℕ using hl
    exact_mod_cast frobeniusSchurRotate_index_natCast_add X V m l k f
  · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hk
    obtain ⟨l, rfl⟩ := Int.exists_eq_neg_ofNat hl
    rw [← frobeniusSchurRotate_index_neg_natCast_add]
    congr 1
    push_cast
    ring

/-- `E^{(m,1)}` leads a single strand `V` around `X` from the left to the right. -/
theorem frobeniusSchurRotate_one_eq_encircle (m : ℕ) (x : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m 1 x = encircle X (x ▷ V ≫ (tensorPowSuccIso V m).hom) := by
  let g : X.1 ⊗ V ⟶ (V ⊗ 𝟙_ C) ⊗ tensorPow V m :=
    x ▷ V ≫ tensorPow V m ◁ (ρ_ V).inv ≫ (tensorPowAddCommIso V m 1).hom
  have h₁ : X.1 ◁ (ρ_ V).hom ≫ g = x ▷ tensorPow V 1 ≫ (tensorPowAddCommIso V m 1).hom := by
    simp only [g]
    rw [whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
  have h₂ : g ≫ (ρ_ V).hom ▷ tensorPow V m = x ▷ V ≫ (tensorPowSuccIso V m).hom := by
    simp only [g, Category.assoc, whiskerLeft_rightUnitor_inv_comp_tensorPowAddCommIso_hom]
  rw [← Nat.cast_one, frobeniusSchurRotate_index_natCast, ← h₁, ← encircle_comp_whiskerRight, h₂]

/-- `E^{(m,-1)}` leads a single strand `V` around `X` from the right to the left. -/
theorem frobeniusSchurRotate_neg_one_eq_coencircle (m : ℕ) (x : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (-1) x = coencircle X (V ◁ x ≫ (tensorPowSuccIso V m).inv) := by
  let g : V ⊗ X.1 ⟶ tensorPow V m ⊗ (V ⊗ 𝟙_ C) :=
    V ◁ x ≫ (ρ_ V).inv ▷ tensorPow V m ≫ (tensorPowAddCommIso V 1 m).hom
  have h₁ : (ρ_ V).hom ▷ X.1 ≫ g = tensorPow V 1 ◁ x ≫ (tensorPowAddCommIso V 1 m).hom := by
    simp only [g]
    rw [← whisker_exchange_assoc, hom_inv_whiskerRight_assoc]
  have h₂ : g ≫ tensorPow V m ◁ (ρ_ V).hom = V ◁ x ≫ (tensorPowSuccIso V m).inv := by
    simp only [g, Category.assoc, rightUnitor_inv_whiskerRight_comp_tensorPowAddCommIso_hom]
  have h := frobeniusSchurRotate_index_neg_natCast X V m 1 x
  rw [Nat.cast_one] at h
  rw [h, ← h₁, ← coencircle_comp_whiskerLeft, h₂]

/-- The operator `E^{(n+1,1)}` rotates the first factor of `V^⊗(n+1) = V ⊗ V^⊗n` around `X` to the
end. -/
theorem frobeniusSchurRotate_succ_one (n : ℕ) (f : X.1 ⟶ tensorPow V (n + 1)) :
    frobeniusSchurRotate X V (n + 1) 1 f = rotate X f ≫ (tensorPowSuccIso V n).hom := by
  rw [frobeniusSchurRotate_one_eq_encircle, tensorPowSuccIso_succ_hom, ← Category.assoc,
    encircle_comp_whiskerLeft, rotate_def]

/-- The operator `E^{(n+1,-1)}` rotates the last factor of `V^⊗(n+1) ≅ V^⊗n ⊗ V` around `X` to the
front. -/
theorem frobeniusSchurRotate_succ_neg_one (n : ℕ) (f : X.1 ⟶ tensorPow V (n + 1)) :
    frobeniusSchurRotate X V (n + 1) (-1) f = rotateInv X (f ≫ (tensorPowSuccIso V n).inv) := by
  rw [frobeniusSchurRotate_neg_one_eq_coencircle, tensorPowSuccIso_succ_inv, rotateInv_def,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

section NeZero

variable (m : ℕ) [NeZero m]

/-- For `m ≠ 0`, the operators `E^{(m,1)}` and `E^{(m,-1)}` are inverse to each other. -/
private theorem frobeniusSchurRotate_one_neg_one (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m 1 (frobeniusSchurRotate X V m (-1) f) = f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [frobeniusSchurRotate_succ_one, frobeniusSchurRotate_succ_neg_one, rotate_rotateInv]
  simp

/-- For `m ≠ 0`, the operators `E^{(m,-1)}` and `E^{(m,1)}` are inverse to each other. -/
private theorem frobeniusSchurRotate_neg_one_one (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (-1) (frobeniusSchurRotate X V m 1 f) = f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [frobeniusSchurRotate_succ_neg_one, frobeniusSchurRotate_succ_one]
  simp

/-- For `m ≠ 0`, `E^{(m,l+1)}` is `E^{(m,l)}` followed by `E^{(m,1)}`. -/
private theorem frobeniusSchurRotate_one_add (l : ℤ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (1 + l) f =
      frobeniusSchurRotate X V m 1 (frobeniusSchurRotate X V m l f) := by
  rcases le_or_gt 0 l with hl | hl
  · exact frobeniusSchurRotate_index_add_of_mul_nonneg X V m (by omega) f
  · have h := frobeniusSchurRotate_index_add_of_mul_nonneg X V m (k := -1) (l := 1 + l) (by omega) f
    rw [neg_add_cancel_left] at h
    rw [h, frobeniusSchurRotate_one_neg_one]

/-- **Additivity in `l`**, for `m ≠ 0`: `E^{(m,k+l)} = E^{(m,k)} E^{(m,l)}` for all integers `k`
and `l`. -/
theorem frobeniusSchurRotate_index_add (k l : ℤ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (k + l) f =
      frobeniusSchurRotate X V m k (frobeniusSchurRotate X V m l f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_comm (k : ℤ) 1, add_assoc, frobeniusSchurRotate_one_add, ih,
      ← frobeniusSchurRotate_one_add]
  | pred k ih =>
    refine (frobeniusSchurRotate_neg_one_one X V m _).symm.trans
      (Eq.trans ?_ (frobeniusSchurRotate_neg_one_one X V m _))
    rw [← frobeniusSchurRotate_one_add, ← frobeniusSchurRotate_one_add,
      show 1 + (-(k : ℤ) - 1 + l) = -k + l by ring, show 1 + (-(k : ℤ) - 1) = -k by ring, ih]

/-- For `m ≠ 0`, `E^{(m,-l)}` is a left inverse of `E^{(m,l)}`. -/
@[simp]
theorem frobeniusSchurRotate_neg_frobeniusSchurRotate (l : ℤ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (-l) (frobeniusSchurRotate X V m l f) = f := by
  rw [← frobeniusSchurRotate_index_add, neg_add_cancel, frobeniusSchurRotate_index_zero]

/-- For `m ≠ 0`, `E^{(m,-l)}` is a right inverse of `E^{(m,l)}`. -/
@[simp]
theorem frobeniusSchurRotate_frobeniusSchurRotate_neg (l : ℤ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m l (frobeniusSchurRotate X V m (-l) f) = f := by
  rw [← frobeniusSchurRotate_index_add, add_neg_cancel, frobeniusSchurRotate_index_zero]

/-- For `m ≠ 0`, the operators `E^{(m,l)}` are invertible. -/
theorem frobeniusSchurRotate_bijective (l : ℤ) :
    Function.Bijective (frobeniusSchurRotate X V m l) :=
  Function.bijective_iff_has_inverse.2 ⟨frobeniusSchurRotate X V m (-l),
    frobeniusSchurRotate_neg_frobeniusSchurRotate X V m l,
    frobeniusSchurRotate_frobeniusSchurRotate_neg X V m l⟩

/-- `E_{X,V}^{(m,l)}` is natural in `V` for `m ≠ 0`: it commutes with the tensor powers of a
morphism. The case `m = 0` is excluded because the strand led around `X` is then a closed loop. -/
theorem frobeniusSchurRotate_comp_tensorPowMap {V W : C} (a : V ⟶ W) (l : ℤ)
    (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X W m l (f ≫ tensorPowMap a m) =
      frobeniusSchurRotate X V m l f ≫ tensorPowMap a m := by
  have h1 (f : X.1 ⟶ tensorPow V m) : frobeniusSchurRotate X W m 1 (f ≫ tensorPowMap a m) =
      frobeniusSchurRotate X V m 1 f ≫ tensorPowMap a m := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    -- Rotation commutes with the map on the last `n` factors and on the first factor.
    have hr : rotate X (f ≫ tensorPowMap a (n + 1)) =
        rotate X f ≫ (tensorPowMap a n ⊗ₘ a) :=
      calc
        _ = rotate X ((f ≫ a ▷ tensorPow V n) ≫ W ◁ tensorPowMap a n) := by
          rw [tensorPowMap_succ, tensorHom_def, Category.assoc]
        _ = (rotate X f ≫ tensorPow V n ◁ a) ≫ tensorPowMap a n ▷ W := by
          rw [rotate_comp_whiskerLeft, rotate_comp_whiskerRight]
        _ = _ := by rw [tensorHom_def', Category.assoc]
    rw [frobeniusSchurRotate_succ_one, frobeniusSchurRotate_succ_one, hr]
    simp only [Category.assoc, tensorPowSuccIso_hom_naturality]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [add_comm, frobeniusSchurRotate_index_add, ih, h1, ← frobeniusSchurRotate_index_add]
  | pred l ih =>
    refine (frobeniusSchurRotate_bijective X W m 1).1 ?_
    rw [h1, ← frobeniusSchurRotate_index_add, ← frobeniusSchurRotate_index_add, add_sub_cancel, ih]

end NeZero

/-- **The `m`-th rotation is the inverse twist**: `E^{(m,m)}(f) = f ∘ θ_X⁻¹`. -/
theorem frobeniusSchurRotate_self (m : ℕ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m m f =
      ((balancedOfBraidedPivotal (Center C)).twist.inv.app X).f ≫ f := by
  rw [frobeniusSchurRotate_index_natCast, tensorPowAddCommIso_self, Iso.refl_hom, Category.comp_id,
    encircle_whiskerRight]

/-- The `m`-th rotation in the other direction is the twist: `E^{(m,-m)}(f) = f ∘ θ_X`. -/
theorem frobeniusSchurRotate_neg_self (m : ℕ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (-m) f =
      ((balancedOfBraidedPivotal (Center C)).twist.hom.app X).f ≫ f := by
  rw [frobeniusSchurRotate_index_neg_natCast, tensorPowAddCommIso_self, Iso.refl_hom,
    Category.comp_id, coencircle_whiskerLeft]

/-- **Ng–Schauenburg**: `E^{(m,m+l)}(f) = E^{(m,l)}(f) ∘ θ_X⁻¹`. -/
theorem frobeniusSchurRotate_self_add (m : ℕ) (l : ℤ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (m + l) f =
      ((balancedOfBraidedPivotal (Center C)).twist.inv.app X).f ≫
        frobeniusSchurRotate X V m l f := by
  rw [← frobeniusSchurRotate_self]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have : NeZero m := ⟨hm⟩
    exact frobeniusSchurRotate_index_add X V m m l f

/-- `E^{(m,mN+l)}(f) = E^{(m,l)}(f) ∘ θ_X⁻ᴺ`. -/
theorem frobeniusSchurRotate_mul_add (m N : ℕ) (l : ℤ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (m * N + l) f =
      ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N).asIso.inv.f ≫
        frobeniusSchurRotate X V m l f := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm ((m : ℤ) * N), add_assoc,
      frobeniusSchurRotate_self_add, ih, pow_succ']
    simp only [Aut.mul_asIso, Iso.trans_inv, comp_f, Iso.app_inv, Category.assoc]

variable {V} in
/-- **Powers of the inverse twist**: composing `f : X.1 ⟶ V` with `θ_X⁻ⁿ` leads a strand `V^⊗n`
around `X` from the left to the right. -/
theorem twist_pow_inv_f_comp_eq_encircle (n : ℕ) (f : X.1 ⟶ V) :
    ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ n).asIso.inv.f ≫ f =
      encircle X (f ▷ tensorPow V n ≫ (tensorPowSuccIso V n).inv) := by
  have h := frobeniusSchurRotate_mul_add X V 1 n 0 (f ≫ (ρ_ V).inv)
  rw [Nat.cast_one, one_mul, add_zero, frobeniusSchurRotate_index_zero,
    frobeniusSchurRotate_index_natCast, ← Category.assoc] at h
  rw [← cancel_mono (ρ_ V).inv, ← h, ← encircle_comp_whiskerLeft,
    ← rightUnitor_inv_whiskerRight_comp_tensorPowAddCommIso_hom]
  congr 1
  simp

variable {V} in
/-- **Powers of the twist**: composing `f : X.1 ⟶ V` with `θ_Xⁿ` leads a strand `V^⊗n` around `X`
from the right to the left. -/
theorem twist_pow_hom_f_comp_eq_coencircle (n : ℕ) (f : X.1 ⟶ V) :
    ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ n).asIso.hom.f ≫ f =
      coencircle X (tensorPow V n ◁ f ≫ (tensorPowSuccIso V n).hom) := by
  -- Both sides are carried to `f` by the inverse of the power of the twist.
  let e := (forget C).mapIso ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) :
    Aut X) ^ n).asIso
  have h := frobeniusSchurRotate_mul_add X V 1 n 0
    (frobeniusSchurRotate X V 1 (-(n : ℤ)) (f ≫ (ρ_ V).inv))
  rw [Nat.cast_one, one_mul, add_zero, frobeniusSchurRotate_index_zero,
    frobeniusSchurRotate_frobeniusSchurRotate_neg, frobeniusSchurRotate_index_neg_natCast] at h
  have h' : e.hom ≫ f ≫ (ρ_ V).inv = coencircle X (tensorPow V n ◁ (f ≫ (ρ_ V).inv) ≫
      (tensorPowAddCommIso V n 1).hom) :=
    (congrArg (e.hom ≫ ·) h).trans (e.hom_inv_id_assoc _)
  refine (cancel_mono (ρ_ V).inv).1 ((Category.assoc _ _ _).trans (h'.trans ?_))
  rw [← coencircle_comp_whiskerRight, ← whiskerLeft_rightUnitor_inv_comp_tensorPowAddCommIso_hom]
  congr 1
  simp

/-- If `θ_X^N = id`, then `E^{(m,l)}` depends only on `l` modulo `m N`. -/
theorem frobeniusSchurRotate_mul_add_of_pow_eq_one (m : ℕ) {N : ℕ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1) (l : ℤ)
    (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (m * N + l) f = frobeniusSchurRotate X V m l f := by
  rw [frobeniusSchurRotate_mul_add, h]
  simp only [Aut.one_asIso, Iso.refl_inv, id_f, Category.id_comp]

/-- **The period of the rotation**: if `θ_X^N = id`, then `E^{(m,mN)} = id`. -/
theorem frobeniusSchurRotate_mul_eq_self_of_pow_eq_one (m : ℕ) {N : ℕ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1)
    (f : X.1 ⟶ tensorPow V m) : frobeniusSchurRotate X V m (m * N) f = f := by
  simpa using frobeniusSchurRotate_mul_add_of_pow_eq_one X V m h 0 f

/-- For the unit object of the centre, the rotation around it is `TauCeti.pivotalRotate`. -/
theorem rotate_unit {A Y : C} (f : 𝟙_ C ⟶ A ⊗ Y) :
    rotate (𝟙_ (Center C)) f = pivotalRotate f := by
  -- The underlying object of the unit of the centre is `𝟙_ C`, and its half-braiding at `Aᘁ` is
  -- `λ_ Aᘁ ≪≫ (ρ_ Aᘁ).symm`, both by definition.
  have h : rotate (𝟙_ (Center C)) f = (ρ_ (𝟙_ C)).inv ≫
      𝟙_ C ◁ @ExactPairing.coevaluation C _ _ Aᘁ A (pivotalExactPairing A) ≫
        (α_ (𝟙_ C) (Aᘁ : C) A).inv ≫ ((λ_ (Aᘁ : C)).hom ≫ (ρ_ (Aᘁ : C)).inv) ▷ A ≫
          (α_ (Aᘁ : C) (𝟙_ C) A).hom ≫ Aᘁ ◁ (f ▷ A ≫ (α_ A Y A).hom) ≫
            (α_ (Aᘁ : C) A (Y ⊗ A)).inv ≫ ε_ A Aᘁ ▷ (Y ⊗ A) ≫ (λ_ (Y ⊗ A)).hom :=
    (rotate_def (𝟙_ (Center C)) f).trans (encircle_eq_coevaluation_comp (𝟙_ (Center C)) _)
  rw [h, pivotalRotate_def]
  monoidal

/-- For the unit object of the centre, `E^{(n+1,1)}` is the operator
`TauCeti.frobeniusSchurRotate V n` on `𝟙_ C ⟶ V^⊗(n+1)`. -/
theorem frobeniusSchurRotate_unit (n : ℕ) (f : 𝟙_ C ⟶ tensorPow V (n + 1)) :
    frobeniusSchurRotate (𝟙_ (Center C)) V (n + 1) 1 f = TauCeti.frobeniusSchurRotate V n f := by
  rw [TauCeti.frobeniusSchurRotate_def]
  -- The terms are composed with `.trans`, since `f` starts at `𝟙_ C`, which is the underlying
  -- object of `𝟙_ (Center C)` only by definition, and `rw` does not see through this.
  exact (frobeniusSchurRotate_succ_one (𝟙_ (Center C)) V n f).trans
    (congrArg (· ≫ (tensorPowSuccIso V n).hom) (rotate_unit f))

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- `E_{X,V}^{(m,l)}` is additive. -/
@[simp]
theorem frobeniusSchurRotate_add (m : ℕ) (l : ℤ) (f g : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m l (f + g) =
      frobeniusSchurRotate X V m l f + frobeniusSchurRotate X V m l g := by
  obtain ⟨l, rfl | rfl⟩ := l.eq_nat_or_neg
  · simp [frobeniusSchurRotate_index_natCast]
  · simp [frobeniusSchurRotate_index_neg_natCast]

/-- `E_{X,V}^{(m,l)}` is `k`-linear. -/
@[simp]
theorem frobeniusSchurRotate_smul {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
    (m : ℕ) (l : ℤ) (c : k) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m l (c • f) = c • frobeniusSchurRotate X V m l f := by
  obtain ⟨l, rfl | rfl⟩ := l.eq_nat_or_neg
  · simp [frobeniusSchurRotate_index_natCast]
  · simp [frobeniusSchurRotate_index_neg_natCast]

variable (k : Type*)

section Semiring

variable [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The operator `E_{X,V}^{(m,l)}` as a `k`-linear endomorphism of `X.1 ⟶ V^⊗m`. -/
noncomputable def frobeniusSchurEnd (m : ℕ) (l : ℤ) : Module.End k (X.1 ⟶ tensorPow V m) where
  toFun := frobeniusSchurRotate X V m l
  map_add' := frobeniusSchurRotate_add X V m l
  map_smul' := frobeniusSchurRotate_smul X V m l

/-- The linear operator `frobeniusSchurEnd X V k m l` is `frobeniusSchurRotate X V m l`. -/
@[simp]
theorem frobeniusSchurEnd_apply (m : ℕ) (l : ℤ) (f : X.1 ⟶ tensorPow V m) :
    frobeniusSchurEnd X V k m l f = frobeniusSchurRotate X V m l f :=
  (rfl)

/-- `E^{(m,0)} = 1`. -/
@[simp]
theorem frobeniusSchurEnd_index_zero (m : ℕ) : frobeniusSchurEnd X V k m 0 = 1 := by
  ext f
  simp

/-- `E^{(m,k+l)} = E^{(m,k)} E^{(m,l)}` for `m ≠ 0`. -/
theorem frobeniusSchurEnd_index_add (m : ℕ) [NeZero m] (l l' : ℤ) :
    frobeniusSchurEnd X V k m (l + l') =
      frobeniusSchurEnd X V k m l * frobeniusSchurEnd X V k m l' := by
  ext f
  simp [frobeniusSchurRotate_index_add]

/-- For `m ≠ 0`, the operators `E^{(m,l)}` are units of the endomorphism ring. -/
theorem isUnit_frobeniusSchurEnd (m : ℕ) [NeZero m] (l : ℤ) :
    IsUnit (frobeniusSchurEnd X V k m l) :=
  (Module.End.isUnit_iff _).2 (frobeniusSchurRotate_bijective X V m l)

/-- `E^{(m,l)}` is the `l`-th power of `E^{(m,1)}`, for a natural number `l`. This includes the
case `m = 0`. -/
theorem frobeniusSchurEnd_index_natCast (m l : ℕ) :
    frobeniusSchurEnd X V k m l = frobeniusSchurEnd X V k m 1 ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    ext f
    rw [pow_succ, ← ih, Nat.cast_succ, mul_apply_eq_comp, frobeniusSchurEnd_apply,
      frobeniusSchurRotate_index_add_of_mul_nonneg X V m (by positivity), frobeniusSchurEnd_apply,
      frobeniusSchurEnd_apply]

/-- If `θ_X^N = id`, then `(E^{(m,1)})^(m N) = 1`. -/
theorem frobeniusSchurEnd_one_pow_mul_eq_one_of_pow_eq_one (m : ℕ) {N : ℕ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1) :
    frobeniusSchurEnd X V k m 1 ^ (m * N) = 1 := by
  rw [← frobeniusSchurEnd_index_natCast]
  ext f
  simpa using frobeniusSchurRotate_mul_eq_self_of_pow_eq_one X V m h f

end Semiring

section CommSemiring

variable [CommSemiring k] [Linear k C] [MonoidalLinear k C]

/-- The *generalized Frobenius–Schur indicator* `ν_{m,l}^X(V)` of Ng and Schauenburg, for
`X : Center C`, `V : C`, `m : ℕ` and `l : ℤ`: the trace of `E_{X,V}^{(m,l)}` on `X.1 ⟶ V^⊗m`. If
this module is not finite and free over `k`, it is `0`, by the convention of
`LinearMap.trace`. -/
noncomputable def frobeniusSchurIndicator (m : ℕ) (l : ℤ) : k :=
  LinearMap.trace k _ (frobeniusSchurEnd X V k m l)

/-- The defining formula of the generalized indicator. -/
theorem frobeniusSchurIndicator_def (m : ℕ) (l : ℤ) :
    frobeniusSchurIndicator X V k m l = LinearMap.trace k _ (frobeniusSchurEnd X V k m l) :=
  (rfl)

/-- If `θ_X^N = id`, then `ν_{m,l}^X(V)` depends only on `l` modulo `m N`. -/
theorem frobeniusSchurIndicator_mul_add_of_pow_eq_one (m : ℕ) {N : ℕ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1) (l : ℤ) :
    frobeniusSchurIndicator X V k m (m * N + l) = frobeniusSchurIndicator X V k m l := by
  rw [frobeniusSchurIndicator_def, frobeniusSchurIndicator_def]
  congr 1
  ext f
  exact frobeniusSchurRotate_mul_add_of_pow_eq_one X V m h l f

/-- The generalized indicators of isomorphic objects `V` and `W` agree. -/
theorem frobeniusSchurIndicator_congr {V W : C} (e : V ≅ W) (m : ℕ) (l : ℤ) :
    frobeniusSchurIndicator X V k m l = frobeniusSchurIndicator X W k m l := by
  let L := Linear.homCongr k (Iso.refl X.1) (tensorPowMapIso e m)
  have hL : L.conj (frobeniusSchurEnd X V k m l) = frobeniusSchurEnd X W k m l := by
    ext f
    -- The maps `tensorPowMapIso` are kept folded, in the form of the naturality lemma.
    simp [L, LinearEquiv.conj_apply_apply, Linear.homCongr_apply, Linear.homCongr_symm_apply,
      ← frobeniusSchurRotate_comp_tensorPowMapIso_hom, -tensorPowMapIso_hom,
      -tensorPowMapIso_inv]
  rw [frobeniusSchurIndicator_def, frobeniusSchurIndicator_def, ← hL,
    LinearMap.trace_linearEquiv_conj]

variable {X} in
/-- The generalized indicators for isomorphic objects `X` and `Y` of the centre agree. -/
theorem frobeniusSchurIndicator_congr_center {Y : Center C} (e : X ≅ Y) (m : ℕ) (l : ℤ) :
    frobeniusSchurIndicator X V k m l = frobeniusSchurIndicator Y V k m l := by
  let e' : X.1 ≅ Y.1 := (forget C).mapIso e
  -- `forget C` sends a morphism of the centre to its field `f`, by definition.
  have hhom : e'.hom = e.hom.f := rfl
  have hinv : e'.inv = e.inv.f := rfl
  let L := Linear.homCongr k e' (Iso.refl (tensorPow V m))
  have hL : L.conj (frobeniusSchurEnd X V k m l) = frobeniusSchurEnd Y V k m l := by
    ext f
    have h : e.inv.f ≫ e.hom.f = 𝟙 Y.1 := e'.inv_hom_id
    simp [L, hhom, hinv, LinearEquiv.conj_apply_apply, Linear.homCongr_apply,
      Linear.homCongr_symm_apply, frobeniusSchurRotate_f_comp, reassoc_of% h]
  rw [frobeniusSchurIndicator_def, frobeniusSchurIndicator_def, ← hL,
    LinearMap.trace_linearEquiv_conj]

end CommSemiring

section CommRing

variable [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- For the unit object of the centre, `ν_{n,1}(V)` is the ordinary Frobenius–Schur indicator
`ν_n(V)`. -/
theorem frobeniusSchurIndicator_unit (n : ℕ+) :
    frobeniusSchurIndicator (𝟙_ (Center C)) V k n 1 = TauCeti.frobeniusSchurIndicator k V n := by
  obtain ⟨n, rfl⟩ : ∃ n' : ℕ, n = n'.succPNat := ⟨n.natPred, (PNat.succPNat_natPred n).symm⟩
  rw [TauCeti.frobeniusSchurIndicator_succPNat]
  have h : frobeniusSchurEnd (𝟙_ (Center C)) V k (n + 1) 1 = TauCeti.frobeniusSchurEnd k V n :=
    -- As in `frobeniusSchurRotate_unit`, the two spaces of morphisms agree by definition.
    LinearMap.ext fun f ↦ (frobeniusSchurRotate_unit V n f).trans
      (congrFun (coe_frobeniusSchurEnd k V n) f).symm
  exact congrArg (LinearMap.trace k _) h

end CommRing

end Linear

end CategoryTheory.Center
