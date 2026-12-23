/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Descent
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.MultiplierKernel
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Similitude
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.LocalHom
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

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
`O(q)`, and its Dickson invariant is `D_q(h)`. This does not depend on `s`: another square root
changes `h` by a scalar `u` with `u² = 1`, which acts trivially on the even Clifford algebra and
therefore has Dickson invariant `0`. Every unit has a square root over a free algebra of rank two,
so the general case follows by faithfully flat descent
(`TauCeti.CommHopfAlgCat.exists_forall_mapDomain_eq_of_local`).

The file `TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.SimilitudeCenter` identifies
this invariant with the action of similitudes on the centre of the even Clifford algebra.

## Main definitions

* `TauCeti.QuadraticSimilitude.scalarMulPoints`: the homomorphism `(s, h) ↦ (s h, s²)` on points.
* `TauCeti.QuadraticSimilitude.dicksonMap`: the coordinate morphism `O(ℤ/2ℤ) ⟶ O(GO(q))` of the
  Dickson invariant of similitudes.
* `TauCeti.QuadraticSimilitude.orthogonalCoordinateMap`: the coordinate morphism of the inclusion
  `O(q) → GO(q)`.

## Main results

* `TauCeti.QuadraticSimilitude.mapDomain_dicksonMap_of_eq_scalarMulPoints`: the Dickson invariant of
  `(s h, s²)` is `D_q(h)`.
* `TauCeti.QuadraticSimilitude.dicksonMap_comp_orthogonalCoordinateMap`: the restriction to `O(q)`
  is `D_q`.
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
open QuadraticForm (IsFlatLocallySplit IsSplitting isFlatLocallySplit_iff baseChangeForm)
open TauCeti.QuadraticForm (splitForm)
open scoped TensorProduct LaurentPolynomial

namespace TauCeti.QuadraticSimilitude

universe u w

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

/-! ### Scalar multiples of points of the orthogonal group -/

section ScalarMul

variable (R : Type u) [CommRing R] (n : ℕ) (q : QuadraticForm R (Fin n → R))
  (A : Type w) [CommRing A] [Algebra R A]

variable {n A} in
private theorem scalar_mulVec (s : Aˣ) (x : Fin n → A) :
    ((GeneralLinearGroup.scalar (Fin n) s : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ x =
      (s : A) • x := by
  rw [GeneralLinearGroup.coe_scalar, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]

/-- **Multiplication by scalars, on points**: the homomorphism `Aˣ × O(q)(A) → GO(q)(A)`,
`(s, h) ↦ (s h, s²)`. -/
def scalarMulPoints :
    Aˣ × QuadraticOrthogonal.pointsSubgroup R n q A →* pointsSubgroup R n q A where
  toFun p := ⟨(GeneralLinearGroup.scalar (Fin n) p.1 * p.2, p.1 ^ 2), by
    rw [mem_pointsSubgroup_iff]
    intro x
    rw [Units.val_mul, ← mulVec_mulVec, scalar_mulVec, QuadraticMap.map_smul,
      (QuadraticOrthogonal.mem_pointsSubgroup_iff _).mp p.2.property, Units.val_pow_eq_pow_val,
      smul_eq_mul, pow_two]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' p p' := by
    apply Subtype.ext
    refine Prod.ext ?_ (mul_pow _ _ 2)
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc _ (p.2 : GL (Fin n) A),
      GeneralLinearGroup.scalar_commute p'.1, mul_assoc]

/-- The similitude attached to `(s, h)` is `(s h, s²)`. -/
@[simp]
theorem coe_scalarMulPoints (p : Aˣ × QuadraticOrthogonal.pointsSubgroup R n q A) :
    (scalarMulPoints R n q A p : GL (Fin n) A × Aˣ) =
      (GeneralLinearGroup.scalar (Fin n) p.1 * p.2, p.1 ^ 2) := by
  unfold scalarMulPoints
  rfl

variable {R n q A}

/-- **A similitude whose multiplier is a square is a scalar multiple of an isometry.** -/
theorem exists_eq_scalarMulPoints {p : pointsSubgroup R n q A} {s : Aˣ}
    (hs : (p : GL (Fin n) A × Aˣ).2 = s ^ 2) :
    ∃ h : QuadraticOrthogonal.pointsSubgroup R n q A, p = scalarMulPoints R n q A (s, h) := by
  refine ⟨⟨GeneralLinearGroup.scalar (Fin n) s⁻¹ * (p : GL (Fin n) A × Aˣ).1, ?_⟩,
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [QuadraticOrthogonal.mem_pointsSubgroup_iff]
    intro x
    rw [Units.val_mul, ← mulVec_mulVec, scalar_mulVec, QuadraticMap.map_smul,
      (mem_pointsSubgroup_iff R n q _).mp p.property, hs, smul_eq_mul, ← mul_assoc,
      Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    simp [pow_two]
  · rw [coe_scalarMulPoints, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  · rw [coe_scalarMulPoints]
    exact hs

/-- Multiplication by scalars is natural in the value algebra. -/
theorem pointsMulEquiv_mapValue_of_eq_scalarMulPoints {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B)
    {p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n q) (CommAlgCat.of R A)}
    {s : Aˣ} {h : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
      (CommAlgCat.of R A)}
    (hp : pointsMulEquiv R n q (A := A) p =
      scalarMulPoints R n q A (s, QuadraticOrthogonal.pointsMulEquiv R n q A h)) :
    pointsMulEquiv R n q (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R n q) φ p) =
      scalarMulPoints R n q B (Units.map (φ : A →* B) s, QuadraticOrthogonal.pointsMulEquiv R n q B
        (AlgHom.mapValue (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q) φ h)) := by
  rw [pointsMulEquiv_mapValue, hp]
  apply Subtype.ext
  rw [coe_pointsSubgroupMap, coe_scalarMulPoints, coe_scalarMulPoints,
    QuadraticOrthogonal.coe_pointsMulEquiv_mapValue]
  refine Prod.ext ?_ (map_pow _ _ 2)
  rw [Prod.map_fst, map_mul]
  congr 1
  ext i j
  simp [scalar_apply, diagonal_apply, apply_ite φ]

end ScalarMul

/-! ### Independence of the square root -/

section Scalar

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsFlatLocallySplit q) {A : Type w} [CommRing A] [Algebra R A]

/-- An orthogonal automorphism of the split even space which is multiplication by a scalar has
Dickson invariant `0`: it acts trivially on the even Clifford algebra. -/
private theorem splitEvenDickson_eq_zero_of_eq_smul {s : Aˣ} (hs : s ^ 2 = 1)
    (g : QuadraticMap.orthogonalGroup (splitEvenForm A n))
    (hg : ∀ v, (g : SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n) v = (s : A) • v) :
    splitEvenDickson g = 0 := by
  apply splitEvenDickson_eq_of_evenEquivOfIsometry (b := 1)
  rw [← CliffordAlgebra.evenEquivOfSimilitude_one,
    CliffordAlgebra.evenEquivOfSimilitude_eq_refl (s := s) _ hs.symm]
  · simp
  · intro v
    rw [← hg v]
    exact congrFun (QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv _ g) v

/-- **Scalars in `O(q)` have trivial Dickson invariant**: a point of `O(q)` whose matrix is a scalar
`s` with `s² = 1` lies in the kernel of `D_q`. Over a ring in which `2` is not invertible there can
be more such scalars than `1` and `-1`. -/
theorem _root_.TauCeti.QuadraticOrthogonal.mapDomain_dicksonMap_eq_one_of_eq_scalar
    (p : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) {s : Aˣ} (hs : s ^ 2 = 1)
    (hp : (QuadraticOrthogonal.pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) =
      GeneralLinearGroup.scalar (Fin (2 * n)) s) :
    BialgHom.mapDomain (A := A) (QuadraticOrthogonal.dicksonMap hq).hom p = 1 := by
  rw [QuadraticOrthogonal.mapDomain_dicksonMap_eq_one_iff]
  obtain ⟨S, _, _, P₀, _, hP₀⟩ := isFlatLocallySplit_iff.mp hq
  obtain ⟨P, hP⟩ : ∃ P : GL (Fin (2 * n)) (A ⊗[R] S), IsSplitting q P :=
    ⟨_, hP₀.map Algebra.TensorProduct.includeRight⟩
  let ι : A →ₐ[R] A ⊗[R] S := IsScalarTower.toAlgHom R A _
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective A (A ⊗[R] S)
  apply hι
  have h := QuadraticOrthogonal.dicksonMap_delta_eq_splitEvenDickson hq hP
    (AlgHom.mapValue (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) ι p)
  rw [splitEvenDickson_eq_zero_of_eq_smul (s := Units.map (ι : A →* A ⊗[R] S) s)
    (by rw [← map_pow, hs, map_one])] at h
  · rw [AlgHom.mapValue_apply] at h
    exact h.trans (map_zero ι).symm
  · intro v
    have hmap : GeneralLinearGroup.map (ι : A →+* A ⊗[R] S)
        (GeneralLinearGroup.scalar (Fin (2 * n)) s) =
          GeneralLinearGroup.scalar (Fin (2 * n)) (Units.map (ι : A →* A ⊗[R] S) s) := by
      ext i j
      simp [scalar_apply, diagonal_apply, apply_ite ι]
    rw [QuadraticOrthogonal.splitPointsMulEquiv_apply,
      QuadraticOrthogonal.coe_pointsMulEquiv_splitConj,
      QuadraticOrthogonal.coe_pointsMulEquiv_mapValue, hp, hmap,
      ← GeneralLinearGroup.scalar_commute (Units.map (ι : A →* A ⊗[R] S) s) P,
      mul_assoc, mul_inv_cancel, mul_one, scalar_mulVec, map_smul,
      QuadraticMap.IsometryEquiv.apply_symm_apply]

/-- The Dickson invariant of `h` depends only on the similitude `(s h, s²)`. -/
private theorem mapDomain_dicksonMap_congr {s s' : Aˣ}
    {h h' : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A)}
    (hh : scalarMulPoints R (2 * n) q A (s, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q A h) =
      scalarMulPoints R (2 * n) q A (s', QuadraticOrthogonal.pointsMulEquiv R (2 * n) q A h')) :
    BialgHom.mapDomain (A := A) (QuadraticOrthogonal.dicksonMap hq).hom h =
      BialgHom.mapDomain (A := A) (QuadraticOrthogonal.dicksonMap hq).hom h' := by
  have hh' := congrArg Subtype.val hh
  rw [coe_scalarMulPoints, coe_scalarMulPoints, Prod.ext_iff] at hh'
  obtain ⟨h1, h2⟩ := hh'
  dsimp only at h1 h2
  have h3 : BialgHom.mapDomain (A := A) (QuadraticOrthogonal.dicksonMap hq).hom (h * h'⁻¹) = 1 := by
    refine QuadraticOrthogonal.mapDomain_dicksonMap_eq_one_of_eq_scalar hq _ (s := s⁻¹ * s') ?_ ?_
    · rw [mul_pow, inv_pow, h2, inv_mul_cancel]
    · rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_eq_iff_eq_mul, map_mul,
        mul_assoc, ← h1, map_inv, inv_mul_cancel_left]
  rw [← inv_mul_cancel_right h h', map_mul, h3, one_mul]

end Scalar

/-! ### The Dickson invariant of similitudes -/

section Dickson

variable {A : Type w} [CommRing A]

/-- Every unit has a square root over a faithfully flat extension. -/
private theorem exists_sq_eq (R : Type u) [CommRing R] [Algebra R A] (c : Aˣ) :
    ∃ (B : Type w) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra A B) (_ : IsScalarTower R A B)
      (_ : Module.FaithfullyFlat A B) (s : Bˣ), Units.map (algebraMap A B : A →* B) c = s ^ 2 := by
  obtain _ | _ := subsingleton_or_nontrivial A
  · exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1,
      Units.ext (Subsingleton.elim _ _)⟩
  have hf : (Polynomial.X ^ 2 - Polynomial.C (c : A)).Monic :=
    Polynomial.monic_X_pow_sub_C _ two_ne_zero
  set f : Polynomial A := .X ^ 2 - .C (c : A)
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
  have := hf.free_adjoinRoot
  have : Nontrivial (AdjoinRoot f) := (AdjoinRoot.nontrivial_iff_of_monic hf).mpr
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
  have hroot : AdjoinRoot.root f ^ 2 = algebraMap A (AdjoinRoot f) c := by
    have h := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    exact sub_eq_zero.mp h
  have hunit : IsUnit (AdjoinRoot.root f) := by
    rw [← isUnit_pow_iff two_ne_zero, hroot]
    exact c.isUnit.map _
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hunit.unit, Units.ext (by simp [hroot])⟩

variable {R : Type u} [CommRing R] [Algebra R A] {n : ℕ} [NeZero n]
  {q : QuadraticForm R (Fin (2 * n) → R)} (hq : IsFlatLocallySplit q)

/-- After a faithfully flat extension, every similitude is a scalar multiple of an isometry. -/
theorem exists_faithfullyFlat_eq_scalarMulPoints {n : ℕ} {q : QuadraticForm R (Fin n → R)}
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n q) (CommAlgCat.of R A)) :
    ∃ (B : Type w) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra A B) (_ : IsScalarTower R A B)
      (_ : Module.FaithfullyFlat A B) (s : Bˣ)
      (h : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
        (CommAlgCat.of R B)),
      pointsMulEquiv R n q (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R n q)
          (IsScalarTower.toAlgHom R A B) p) =
        scalarMulPoints R n q B (s, QuadraticOrthogonal.pointsMulEquiv R n q B h) := by
  obtain ⟨B, _, _, _, _, _, s, hs⟩ :=
    exists_sq_eq R (pointsMulEquiv R n q (A := A) p : GL (Fin n) A × Aˣ).2
  obtain ⟨h, hh⟩ := exists_eq_scalarMulPoints (s := s)
    (p := pointsMulEquiv R n q (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R n q)
      (IsScalarTower.toAlgHom R A B) p)) (by
        rw [pointsMulEquiv_mapValue, coe_pointsSubgroupMap, ← hs]
        rfl)
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, s,
    (QuadraticOrthogonal.pointsMulEquiv R n q B).symm h, by rw [MulEquiv.apply_symm_apply, hh]⟩

/-- The coordinate Hopf algebra of the constant group `ℤ/2ℤ`. -/
local notation3 "ℤ₂" => ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))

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
  · obtain ⟨B, _, _, _, _, _, s, h, hh⟩ := exists_faithfullyFlat_eq_scalarMulPoints
      (R := R) (q := q) (toConv (AlgHom.id R (coordinateHopfAlgebra R (2 * n) q)))
    refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, s, h,
      ?_, rfl⟩
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id] at hh
    exact hh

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
  let h₀ : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R U) :=
    toConv Algebra.TensorProduct.includeLeft
  let t₀ : WithConv (R[T;T⁻¹] →ₐ[R] U) := toConv Algebra.TensorProduct.includeRight
  let s₀ : Uˣ := MultiplicativeGroup.pointsMulEquiv t₀
  let p₀ := (pointsMulEquiv R (2 * n) q (A := U)).symm
    (scalarMulPoints R (2 * n) q U (s₀, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q U h₀))
  have hp₀ := (pointsMulEquiv R (2 * n) q (A := U)).apply_symm_apply
    (scalarMulPoints R (2 * n) q U (s₀, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q U h₀))
  let t := (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm s
  let φ : U →ₐ[R] A := Algebra.TensorProduct.lift h.ofConv t.ofConv fun _ _ ↦ .all _ _
  have hh : AlgHom.mapValue (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) φ h₀ =
      h := by
    rw [AlgHom.mapValue_apply]
    exact congrArg toConv
      (Algebra.TensorProduct.lift_comp_includeLeft h.ofConv t.ofConv fun _ _ ↦ .all _ _)
  have ht : AlgHom.mapValue (H := R[T;T⁻¹]) φ t₀ = t := by
    rw [AlgHom.mapValue_apply]
    exact congrArg toConv
      (Algebra.TensorProduct.lift_comp_includeRight h.ofConv t.ofConv fun _ _ ↦ .all _ _)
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
  have hD := congrArg (fun k ↦ k.ofConv (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ))
    (mapDomain_dicksonMap_of_eq_scalarMulPoints hq hh)
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply,
    ofConv_toConv, AlgHom.comp_apply] at hD
  have hdet := QuadraticOrthogonal.det_eq_one_sub_two_mul_dicksonMap_delta hq h
  have hh' := congrArg Subtype.val hh
  rw [pointsMulEquiv_mapValue, coe_pointsSubgroupMap, coe_scalarMulPoints, Prod.ext_iff] at hh'
  obtain ⟨h1, h2⟩ := hh'
  have h1' := congrArg (fun g : GL (Fin (2 * n)) B ↦
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) B).det) h1
  have h2' := congrArg (Units.val) h2
  simp only [Prod.map_fst, Prod.map_snd, Units.val_mul, det_mul, GeneralLinearGroup.coe_scalar,
    scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdet,
    Units.coe_map, Units.val_pow_eq_pow_val] at h1' h2'
  rw [map_mul, map_pow, map_sub, map_mul, map_one, map_ofNat, hD]
  refine (AlgHom.map_det ι _).trans (h1'.trans ?_)
  rw [pow_mul]
  exact congrArg (· ^ n * _) h2'.symm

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

variable (R : Type u) [CommRing R]

/-- **The inclusion `O(q) → GO(q)`**, `g ↦ (g, 1)`, on coordinate Hopf algebras: the quotient
morphism onto the coordinate Hopf algebra of the kernel of the multiplier, followed by the
identification of that kernel with `O(q)`. -/
noncomputable def orthogonalCoordinateMap (n : ℕ) (q : QuadraticForm R (Fin n → R)) :
    coordinateHopfAlgebra R n q ⟶ QuadraticOrthogonal.coordinateHopfAlgebra R n q :=
  CommHopfAlgCat.mkQuotient _ (multiplierKernelHopfIdeal R n q) ≫
    (multiplierKernelCoordinateIso R n q).inv

variable {R}

/-- The similitude attached to a point `g` of `O(q)` along the inclusion is `(g, 1)`. -/
theorem coe_pointsMulEquiv_mapDomain_orthogonalCoordinateMap {n : ℕ}
    {q : QuadraticForm R (Fin n → R)} {A : Type w} [CommRing A] [Algebra R A]
    (g : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
      (CommAlgCat.of R A)) :
    (pointsMulEquiv R n q (A := A)
        (BialgHom.mapDomain (A := A) (orthogonalCoordinateMap R n q).hom g) :
          GL (Fin n) A × Aˣ) =
      ((QuadraticOrthogonal.pointsMulEquiv R n q A g : GL (Fin n) A), 1) := by
  -- it is enough to consider the generic point
  let H := QuadraticOrthogonal.coordinateHopfAlgebra R n q
  let g₀ : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R H) := toConv (AlgHom.id R H)
  have hg : AlgHom.mapValue (H := H) g.ofConv g₀ = g := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  have hinv : BialgHom.mapDomain (A := H) (multiplierKernelCoordinateIso R n q).inv.hom g₀ =
      (multiplierKernelPointsIso R n q).inv.app (CommAlgCat.of R H) g₀ :=
    congrArg (fun α ↦ α.app (CommAlgCat.of R H) g₀)
      (mapPointsFunctor_multiplierKernelCoordinateIso_inv R n q)
  have h₀ : BialgHom.mapDomain (A := H) (orthogonalCoordinateMap R n q).hom g₀ =
      CommHopfAlgCat.quotientPointsHom _ (multiplierKernelHopfIdeal R n q) (CommAlgCat.of R H)
        ((multiplierKernelPointsIso R n q).inv.app (CommAlgCat.of R H) g₀) := by
    rw [← hinv, orthogonalCoordinateMap, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply]
    rfl
  have key := coe_pointsMulEquiv_quotientPointsHom_multiplierKernelPointsIso_inv_app_apply R n q
    (CommAlgCat.of R H) g₀
  rw [← hg, BialgHom.mapDomain_mapValue_apply, pointsMulEquiv_mapValue, coe_pointsSubgroupMap, h₀]
  refine (congrArg _ key).trans ?_
  rw [QuadraticOrthogonal.coe_pointsMulEquiv_mapValue]
  exact Prod.ext rfl (map_one _)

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
  refine CommHopfAlgCat.eq_of_forall_mapDomain_eq_of_local
    (r := fun A _ _ p _ ↦ ∃ (s : Aˣ) (h : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A)),
        pointsMulEquiv R (2 * n) q (A := A) p =
          scalarMulPoints R (2 * n) q A (s, QuadraticOrthogonal.pointsMulEquiv R (2 * n) q A h))
    ?_ ?_
  · obtain ⟨B, _, _, _, _, _, s, h, hh⟩ := exists_faithfullyFlat_eq_scalarMulPoints
      (R := R) (q := q) (toConv (AlgHom.id R (coordinateHopfAlgebra R (2 * n) q)))
    refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, s, h,
      ?_⟩
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id] at hh
    exact hh
  · rintro A _ _ p _ ⟨s, h, hp⟩
    let p₁ := (pointsMulEquiv R (2 * n) q (A := A)).symm (scalarMulPoints R (2 * n) q A (s, 1))
    let p₂ := BialgHom.mapDomain (A := A) (orthogonalCoordinateMap R (2 * n) q).hom h
    have hp₁ : (pointsMulEquiv R (2 * n) q (A := A) p₁ : GL (Fin (2 * n)) A × Aˣ) =
        (GeneralLinearGroup.scalar (Fin (2 * n)) s, s ^ 2) := by
      rw [MulEquiv.apply_symm_apply, coe_scalarMulPoints, Subgroup.coe_one, mul_one]
    have hpp : p = p₁ * p₂ := by
      apply (pointsMulEquiv R (2 * n) q (A := A)).injective
      apply Subtype.ext
      rw [hp, map_mul, Subgroup.coe_mul, hp₁,
        coe_pointsMulEquiv_mapDomain_orthogonalCoordinateMap, coe_scalarMulPoints, Prod.mk_mul_mk,
        mul_one]
    rw [mapDomain_dicksonMap_of_eq_scalarMulPoints hq hp, hpp, map_mul, hs A p₁ s hp₁, one_mul,
      ← hf, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

end Orthogonal

end TauCeti.QuadraticSimilitude
