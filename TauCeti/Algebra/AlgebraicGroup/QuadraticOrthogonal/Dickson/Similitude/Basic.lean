/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Descent
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.MultiplierKernel
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Similitude.ScalarMul
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.LocalHom
import TauCeti.Algebra.AlgebraicGroup.Product

/-!
# The Dickson invariant of similitudes

Let `q` be a quadratic form on `R^{2n}`, `n ≥ 1`, which is split over a faithfully flat `R`-algebra
(`QuadraticForm.IsFlatLocallySplit`), and let `GO(q)` be its similitude group scheme, of pairs
`(g, c)` with `q(g x) = c q(x)` (`TauCeti.QuadraticSimilitude`). This file extends the Dickson
invariant `D_q : O(q) → ℤ/2ℤ` to a homomorphism
```text
GO(q) → ℤ/2ℤ
```
which is trivial on scalars. Nothing is assumed of `2`.

If the multiplier of a similitude is a square `s²`, the similitude is `(s h, s²)` for a point `h` of
`O(q)` (`TauCeti.QuadraticSimilitude.exists_eq_scalarMulPoints`), and its Dickson invariant is
`D_q(h)`. This does not depend on `s`: another square root changes `h` by a scalar `u` with
`u² = 1`, which acts trivially on the even Clifford algebra and therefore has Dickson invariant `0`.
Every unit has a square root over a free algebra of rank two, so the general case follows by
faithfully flat descent
(`TauCeti.CommHopfAlgCat.exists_forall_mapDomain_eq_of_local`).

The file `TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Similitude.Center` identifies
this invariant with the action of similitudes on the centre of the even Clifford algebra.

## Main definitions

* `TauCeti.QuadraticSimilitude.dicksonMap`: the coordinate morphism `O(ℤ/2ℤ) ⟶ O(GO(q))` of the
  Dickson invariant of similitudes.

## Main results

* `TauCeti.QuadraticSimilitude.mapDomain_dicksonMap_of_eq_scalarMulPoints`: the Dickson invariant of
  `(s h, s²)` is `D_q(h)`.
* `TauCeti.QuadraticSimilitude.dicksonMap_comp_orthogonalCoordinateMap`: the restriction to `O(q)`,
  along `TauCeti.QuadraticSimilitude.orthogonalCoordinateMap`, is `D_q`.
* `TauCeti.QuadraticSimilitude.mapDomain_dicksonMap_eq_one_of_eq_scalar`: scalars have trivial
  Dickson invariant.
* `TauCeti.QuadraticSimilitude.eq_dicksonMap_of_comp_orthogonalCoordinateMap`: the Dickson
  invariant of similitudes is determined by the last two properties.
* `TauCeti.QuadraticSimilitude.det_eq_pow_mul_one_sub_two_mul_dicksonMap_delta`:
  `det g = c^n (1 - 2 D)`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for the Dickson invariant of a
  nondegenerate quadratic space of even rank.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (IsFlatLocallySplit)
open scoped TensorProduct LaurentPolynomial

namespace TauCeti.QuadraticSimilitude

universe u w

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

/-! ### Independence of the square root -/

section Scalar

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsFlatLocallySplit q) {A : Type w} [CommRing A] [Algebra R A]

/-- The Dickson invariant of `h` depends only on the similitude `(s h, s²)`. -/
private theorem mapDomain_dicksonMap_congr {s s' : Aˣ}
    {h h' : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A)}
    (hh : scalarMulPoints R (2 * n) q A (s, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q A h) =
      scalarMulPoints R (2 * n) q A (s', QuadraticOrthogonal.pointsMulEquiv R (2 * n) q A h')) :
    BialgHom.mapDomain (A := A) (QuadraticOrthogonal.dicksonMap hq).hom h =
      BialgHom.mapDomain (A := A) (QuadraticOrthogonal.dicksonMap hq).hom h' := by
  have h1 := congrArg (fun g : pointsSubgroup R (2 * n) q A ↦ (g : GL (Fin (2 * n)) A × Aˣ).1) hh
  simp only [coe_scalarMulPoints] at h1
  have h3 : BialgHom.mapDomain (A := A) (QuadraticOrthogonal.dicksonMap hq).hom (h * h'⁻¹) = 1 := by
    refine QuadraticOrthogonal.mapDomain_dicksonMap_eq_one_of_eq_scalar hq _ (s := s⁻¹ * s') ?_
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_eq_iff_eq_mul, map_mul,
      mul_assoc, ← h1, map_inv, inv_mul_cancel_left]
  rw [← inv_mul_cancel_right h h', map_mul, h3, one_mul]

end Scalar

/-! ### The Dickson invariant of similitudes -/

section Dickson

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsFlatLocallySplit q) {A : Type w} [CommRing A] [Algebra R A]

/-- The coordinate Hopf algebra of the constant group `ℤ/2ℤ`. -/
local notation3 "ℤ₂" => ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))

omit [NeZero n] in
variable (q) in
/-- The generic similitude is `(s h, s²)` over a faithfully flat extension of its value algebra. -/
private theorem exists_generic_eq_scalarMulPoints :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra (coordinateHopfAlgebra R (2 * n) q) B)
      (_ : IsScalarTower R (coordinateHopfAlgebra R (2 * n) q) B)
      (_ : Module.FaithfullyFlat (coordinateHopfAlgebra R (2 * n) q) B) (s : Bˣ)
      (h : WithConv (QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q →ₐ[R] B)),
      pointsMulEquiv R (2 * n) q (A := B)
          (toConv (IsScalarTower.toAlgHom R (coordinateHopfAlgebra R (2 * n) q) B)) =
        scalarMulPoints R (2 * n) q B (s, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q B h) := by
  obtain ⟨B, _, _, _, _, _, s, h, hh⟩ := exists_faithfullyFlat_eq_scalarMulPoints
    (R := R) (q := q) (toConv (AlgHom.id R (coordinateHopfAlgebra R (2 * n) q)))
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id] at hh
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, s, h, hh⟩

/-- The Dickson invariant of similitudes exists: it sends `(s h, s²)` to `D_q(h)`. -/
private theorem exists_dicksonMap :
    ∃ f : _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra R (2 * n) q,
      ∀ (A : Type u) [CommRing A] [Algebra R A]
        (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) (k : WithConv (ℤ₂ →ₐ[R] A)),
        (∃ (s : Aˣ) (h : WithConv (QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)),
          pointsMulEquiv R (2 * n) q (A := A) p = scalarMulPoints R (2 * n) q A
            (s, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q A h) ∧
          BialgHom.mapDomain (A := A) (QuadraticOrthogonal.dicksonMap hq).hom h = k) →
        BialgHom.mapDomain (A := A) f.hom p = k := by
  apply CommHopfAlgCat.exists_forall_mapDomain_eq_of_local
  · rintro A B _ _ _ _ φ p k ⟨s, h, hp, rfl⟩
    exact ⟨_, _, pointsMulEquiv_mapValue_of_eq_scalarMulPoints φ hp,
      BialgHom.mapDomain_mapValue_apply _ _ _⟩
  · rintro A _ _ p k k' ⟨s, h, hp, rfl⟩ ⟨s', h', hp', rfl⟩
    exact mapDomain_dicksonMap_congr hq (hp.symm.trans hp')
  · rintro A _ _ p p' k k' ⟨s, h, hp, rfl⟩ ⟨s', h', hp', rfl⟩
    refine ⟨s * s', h * h', ?_, map_mul _ _ _⟩
    rw [map_mul, hp, hp', ← map_mul, Prod.mk_mul_mk, ← map_mul]
  · obtain ⟨B, _, _, _, _, _, s, h, hh⟩ := exists_generic_eq_scalarMulPoints q
    exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, s, h,
      hh, rfl⟩

/-- **The Dickson invariant of similitudes** of a flat-locally split form `q` of rank `2n ≥ 2`: the
coordinate morphism `O(ℤ/2ℤ) ⟶ O(GO(q))` of a homomorphism of group schemes `GO(q) → ℤ/2ℤ` which
extends `D_q : O(q) → ℤ/2ℤ` and is trivial on scalars. It is characterized by its value `D_q(h)` on
`(s h, s²)`, for `h` a point of `O(q)` and `s` a unit
(`TauCeti.QuadraticSimilitude.mapDomain_dicksonMap_of_eq_scalarMulPoints`); every similitude has
this form after adjoining a square root of its multiplier. -/
noncomputable def dicksonMap :
    _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra R (2 * n) q :=
  (exists_dicksonMap hq).choose

/-- **The Dickson invariant of `(s h, s²)` is that of `h`**, for a unit `s` and a point `h` of
`O(q)` with values in any `R`-algebra. -/
theorem mapDomain_dicksonMap_of_eq_scalarMulPoints
    {p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A)}
    {s : Aˣ} {h : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A)}
    (hp : pointsMulEquiv R (2 * n) q (A := A) p =
      scalarMulPoints R (2 * n) q A (s, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q A h)) :
    BialgHom.mapDomain (A := A) (dicksonMap hq).hom p =
      BialgHom.mapDomain (A := A) (QuadraticOrthogonal.dicksonMap hq).hom h := by
  -- `(h, s)` is a specialization of the generic point of `O(q) × 𝔾_m`, whose value algebra `U`
  -- lies in the universe of `R`
  let U := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q ⊗[R] R[T;T⁻¹]
  let u : WithConv (U →ₐ[R] U) := toConv (AlgHom.id R U)
  let h₀ : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R U) :=
    (AffineGroup.Product.pointsMulEquiv u).1
  let t₀ : WithConv (R[T;T⁻¹] →ₐ[R] U) := (AffineGroup.Product.pointsMulEquiv u).2
  let s₀ : Uˣ := MultiplicativeGroup.pointsMulEquiv t₀
  let p₀ := (pointsMulEquiv R (2 * n) q (A := U)).symm
    (scalarMulPoints R (2 * n) q U (s₀, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q U h₀))
  have hp₀ := (pointsMulEquiv R (2 * n) q (A := U)).apply_symm_apply
    (scalarMulPoints R (2 * n) q U (s₀, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q U h₀))
  let t := (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm s
  let φ : U →ₐ[R] A := (AffineGroup.Product.pointsMulEquiv.symm (h, t)).ofConv
  have hu : AlgHom.mapValue (H := U) φ u = AffineGroup.Product.pointsMulEquiv.symm (h, t) := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  have hh : AlgHom.mapValue (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) φ h₀ =
      h := by
    rw [← AffineGroup.Product.pointsMulEquiv_mapValue_fst, hu, MulEquiv.apply_symm_apply]
  have ht : AlgHom.mapValue (H := R[T;T⁻¹]) φ t₀ = t := by
    rw [← AffineGroup.Product.pointsMulEquiv_mapValue_snd, hu, MulEquiv.apply_symm_apply]
  have hs : Units.map (φ : U →* A) s₀ = s := by
    rw [← MultiplicativeGroup.pointsMulEquiv_mapValue, ht, MulEquiv.apply_symm_apply]
  have hpp : AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) φ p₀ = p := by
    apply (pointsMulEquiv R (2 * n) q (A := A)).injective
    rw [pointsMulEquiv_mapValue_of_eq_scalarMulPoints φ hp₀, hs, hh, hp]
  rw [← hpp, ← hh, BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_mapValue_apply]
  exact congrArg _ ((exists_dicksonMap hq).choose_spec U p₀ _ ⟨s₀, h₀, hp₀, rfl⟩)

/-- **Scalars have trivial Dickson invariant**: the similitude `(s, s²)` given by a unit `s` is sent
to the identity of `ℤ/2ℤ`. -/
theorem mapDomain_dicksonMap_eq_one_of_eq_scalar
    {p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A)}
    {s : Aˣ} (hp : (pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ) =
      (GeneralLinearGroup.scalar (Fin (2 * n)) s, s ^ 2)) :
    BialgHom.mapDomain (A := A) (dicksonMap hq).hom p = 1 := by
  rw [mapDomain_dicksonMap_of_eq_scalarMulPoints hq (s := s) (h := 1), map_one]
  apply Subtype.ext
  rw [hp, coe_scalarMulPoints, map_one, Subgroup.coe_one, mul_one]

/-- If the similitude `p` becomes `(s h, s²)` over `B`, its Dickson invariant, as an idempotent,
becomes that of `h`. -/
theorem map_dicksonMap_delta_of_eq_scalarMulPoints {B : Type*} [CommRing B] [Algebra R B]
    {φ : A →ₐ[R] B}
    {p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A)}
    {s : Bˣ} {h : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R B)}
    (hp : pointsMulEquiv R (2 * n) q (A := B)
        (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) φ p) =
      scalarMulPoints R (2 * n) q B (s, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q B h)) :
    φ (p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ))) =
      h.ofConv ((QuadraticOrthogonal.dicksonMap hq).hom
        (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) := by
  have hD := congrArg (fun k ↦ k.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ))
    (mapDomain_dicksonMap_of_eq_scalarMulPoints hq hp)
  rwa [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply,
    ofConv_toConv, AlgHom.comp_apply] at hD

/-- **`det g = c^n (-1)^{D(g, c)}` on `GO(q)`**: the determinant of a similitude `(g, c)` of a form
of rank `2n`, with values in any `R`-algebra, is `c^n (1 - 2 D)`, for `D` its Dickson invariant.
Nothing is assumed of `2`. -/
theorem det_eq_pow_mul_one_sub_two_mul_dicksonMap_delta
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    ((pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).1 :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A).det =
      ((pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).2 : A) ^ n *
        (1 - 2 * p.ofConv
          ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ))) := by
  obtain ⟨B, _, _, _, _, _, s, h, hh⟩ := exists_faithfullyFlat_eq_scalarMulPoints p
  let ι : A →ₐ[R] B := IsScalarTower.toAlgHom R A B
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective A B
  apply hι
  have h1 := congrArg (fun g ↦ ((GeneralLinearGroup.det g : Bˣ) : B))
    (map_fst_pointsMulEquiv_of_eq_scalarMulPoints hh)
  have h2 := congrArg Units.val (map_snd_pointsMulEquiv_of_eq_scalarMulPoints hh)
  rw [Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val] at h2
  simp only [map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_mul,
    Units.val_pow_eq_pow_val, GeneralLinearGroup.val_det_apply,
    QuadraticOrthogonal.det_eq_one_sub_two_mul_dicksonMap_delta hq h] at h1
  rw [map_mul, map_pow, map_sub, map_mul, map_one, map_ofNat, h2, ← pow_mul,
    map_dicksonMap_delta_of_eq_scalarMulPoints hq hh, ← h1]
  exact AlgHom.map_det ι _

/-- **When `2` is invertible, the Dickson invariant of a similitude is determined by `det`**:
`D(g, c) = (1 - c⁻ⁿ det g) / 2`. -/
theorem dicksonMap_delta_eq_invOf_two_mul [Invertible (2 : A)]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      ⅟2 * (1 - (((pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).2⁻¹ : Aˣ) :
          A) ^ n * ((pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).1 :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A).det) := by
  rw [det_eq_pow_mul_one_sub_two_mul_dicksonMap_delta hq, ← mul_assoc, ← mul_pow, Units.inv_mul,
    one_pow, one_mul, sub_sub_cancel, invOf_mul_cancel_left']

/-- A point of `GO(q)` lies in the kernel of the Dickson invariant exactly when its value on the
indicator function of the nontrivial element of `ℤ/2ℤ` is `0`. -/
theorem mapDomain_dicksonMap_eq_one_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    BialgHom.mapDomain (A := A) (dicksonMap hq).hom p = 1 ↔
      p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) = 0 := by
  rw [ConstantGroup.zmodTwo_point_eq_one_iff, BialgHom.mapDomain_apply_apply]

end Dickson

/-! ### Restriction to the orthogonal group -/

section Orthogonal

variable {R : Type u} [CommRing R]

/-- **The Dickson invariant of similitudes extends that of `O(q)`**: its restriction along the
inclusion `O(q) → GO(q)` is `D_q`. -/
@[reassoc (attr := simp)]
theorem dicksonMap_comp_orthogonalCoordinateMap {n : ℕ} [NeZero n]
    {q : QuadraticForm R (Fin (2 * n) → R)} (hq : IsFlatLocallySplit q) :
    dicksonMap hq ≫ orthogonalCoordinateMap R (2 * n) q = QuadraticOrthogonal.dicksonMap hq := by
  ext x
  let H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q
  let g₀ : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R H) := toConv (AlgHom.id R H)
  have h := mapDomain_dicksonMap_of_eq_scalarMulPoints hq (s := 1) (h := g₀)
    (p := BialgHom.mapDomain (A := H) (orthogonalCoordinateMap R (2 * n) q).hom g₀) (by
      apply Subtype.ext
      rw [coe_pointsMulEquiv_mapDomain_orthogonalCoordinateMap, coe_scalarMulPoints, map_one,
        one_mul, one_pow])
  have hx := DFunLike.congr_fun (congrArg ofConv h) x
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
    BialgHom.mapDomain_apply_apply] at hx
  exact hx

/-- **Uniqueness of the Dickson invariant of similitudes**: it is the only homomorphism
`GO(q) → ℤ/2ℤ` which restricts to `D_q` on `O(q)` and is trivial on scalars. -/
theorem eq_dicksonMap_of_comp_orthogonalCoordinateMap {n : ℕ} [NeZero n]
    {q : QuadraticForm R (Fin (2 * n) → R)} (hq : IsFlatLocallySplit q)
    {f : _root_.CommHopfAlgCat.of R (ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))) ⟶
      coordinateHopfAlgebra R (2 * n) q}
    (hf : f ≫ orthogonalCoordinateMap R (2 * n) q = QuadraticOrthogonal.dicksonMap hq)
    (hs : ∀ (A : Type u) [CommRing A] [Algebra R A]
      (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
        (CommAlgCat.of R A)) (s : Aˣ),
      (pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ) =
        (GeneralLinearGroup.scalar (Fin (2 * n)) s, s ^ 2) →
      BialgHom.mapDomain (A := A) f.hom p = 1) :
    f = dicksonMap hq := by
  -- compare the two morphisms at the generic point, after the faithfully flat extension
  obtain ⟨B, _, _, _, _, _, s, h, hp⟩ := exists_generic_eq_scalarMulPoints q
  apply CommHopfAlgCat.eq_of_mapDomain_toAlgHom_eq (B := B)
  let p₁ := (pointsMulEquiv R (2 * n) q (A := B)).symm (scalarMulPoints R (2 * n) q B (s, 1))
  let p₂ := BialgHom.mapDomain (A := B) (orthogonalCoordinateMap R (2 * n) q).hom h
  have hp₁ : (pointsMulEquiv R (2 * n) q (A := B) p₁ : GL (Fin (2 * n)) B × Bˣ) =
      (GeneralLinearGroup.scalar (Fin (2 * n)) s, s ^ 2) := by
    rw [MulEquiv.apply_symm_apply, coe_scalarMulPoints, Subgroup.coe_one, mul_one]
  have hpp : toConv (IsScalarTower.toAlgHom R (coordinateHopfAlgebra R (2 * n) q) B) =
      p₁ * p₂ := by
    apply (pointsMulEquiv R (2 * n) q (A := B)).injective
    apply Subtype.ext
    rw [hp, map_mul, Subgroup.coe_mul, hp₁,
      coe_pointsMulEquiv_mapDomain_orthogonalCoordinateMap, coe_scalarMulPoints, Prod.mk_mul_mk,
      mul_one]
  rw [mapDomain_dicksonMap_of_eq_scalarMulPoints hq hp, hpp, map_mul, hs B p₁ s hp₁, one_mul,
    ← hf, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

end Orthogonal

end TauCeti.QuadraticSimilitude
