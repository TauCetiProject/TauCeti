/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Cluster.ElementaryTransformation.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ReesAlgebra
public import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

import Mathlib.AlgebraicGeometry.Gluing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
/-!
# The contraction morphism of an elementary transformation

Let `v` be a primitive vector in an integral lattice `i : N →+ V`, let `m : N →+ ℤ` satisfy
`m v = 0`, and let `c : Rˣ` be a unit of a commutative ring `R`. From
`TauCeti/AlgebraicGeometry/Cluster/ElementaryTransformation/Basic.lean`, `P = X_{Φ,R}` is the
toric scheme of `oppositeRays hi hv = {0, ℝ≥0 v, ℝ≥0 (-v)}`, with boundary divisors `D_v` and
`D_{-v}`, binomial subscheme `H = V(1 + c z^m)`, and opposite blowup centers `Z = D_v ∩ H` and
`Z' = D_{-v} ∩ H`.

Given a splitting `e : N →+ ℤ` with `e v = 1`, this file glues the three explicit chart ring
homomorphisms (`contractionChartHRingHom`, `contractionChartXRingHom`,
`contractionChartNegRingHom`) on the affine open cover `elemTransCover` into the **contraction
morphism** `TauCeti.ElementaryTransformation.contraction : Bl_Z P ⟶ P`. When `m ≠ 0`, the pullback
of `Z' = D_{-v} ∩ H` along `contraction` is an effective Cartier divisor
(`isEffectiveCartier_comap_contraction`), so the universal property of the blowup yields the
unique lift for this splitting `e`,
`TauCeti.ElementaryTransformation.elemTransHom : Bl_Z P ⟶ Bl_{Z'} P`.

## Main declarations

* `TauCeti.ElementaryTransformation.posShift`, `TauCeti.ElementaryTransformation.negShift`:
  the `v`-orthogonal shifts of characters on the positive and negative ray cones.
* `TauCeti.ElementaryTransformation.chartHRing`: coordinate ring of the `h`-chart of `Bl_Z P`.
* `TauCeti.ElementaryTransformation.chartU`, `TauCeti.ElementaryTransformation.chartS`:
  the blowup generators `x / h_+` and `h_+ / x` on the `h`-chart and `x`-chart.
* `TauCeti.ElementaryTransformation.contractionChartHRingHom`,
  `TauCeti.ElementaryTransformation.contractionChartXRingHom`,
  `TauCeti.ElementaryTransformation.contractionChartNegRingHom`: chart ring homomorphisms defining
  the contraction morphism.
* `TauCeti.ElementaryTransformation.contraction`: the glued contraction morphism `Bl_Z P ⟶ P`.
* `TauCeti.ElementaryTransformation.isEffectiveCartier_comap_contraction`: for `m ≠ 0`, the
  pullback of `Z'` along `contraction` is an effective Cartier divisor.
* `TauCeti.ElementaryTransformation.elemTransHom`: for `m ≠ 0`, the induced morphism
  `Bl_Z P ⟶ Bl_{Z'} P` over `P` via `contraction`.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, §3.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra TauCeti.AlgebraicGeometry
open scoped AlgebraMonoidAlgebra TauCeti.Toric

namespace TauCeti.ElementaryTransformation

open Toric Toric.Fan

universe u

section Shifts

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (hi : IsIntegralLattice i) {v : N} {e : N →+ ℤ}

private theorem eval_sub_toNat_smul (he : e v = 1) (a : N →+ ℤ) (ha : 0 ≤ a v) :
    (a - (a v).toNat • e) v = 0 := by
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, he, mul_one,
    Int.toNat_of_nonneg ha, sub_self]

private theorem eval_add_neg_toNat_smul (he : e v = 1) (a : N →+ ℤ) (ha : a v ≤ 0) :
    (a + (-a v).toNat • e) v = 0 := by
  simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, he, mul_one,
    Int.toNat_of_nonneg (show 0 ≤ -a v by omega)]
  omega

/-- The `v`-orthogonal shift `a - (a v) e` on `dualSemigroup hi (rayCone i v)`. -/
def posShift (he : e v = 1) (a : dualSemigroup hi (rayCone i v)) :
    dualSemigroup hi (rayCone i v) :=
  ⟨a.val - (a.val v).toNat • e, (mem_dualSemigroup_rayCone_iff hi v _).mpr <| by
    have := eval_sub_toNat_smul he a.val ((mem_dualSemigroup_rayCone_iff hi v _).mp a.property)
    omega⟩

/-- The `v`-orthogonal shift `a + (-a v) e` on `dualSemigroup hi (rayCone i (-v))`. -/
def negShift (he : e v = 1) (a : dualSemigroup hi (rayCone i (-v))) :
    dualSemigroup hi (rayCone i v) :=
  ⟨a.val + (-a.val v).toNat • e, (mem_dualSemigroup_rayCone_iff hi v _).mpr <| by
    have := eval_add_neg_toNat_smul he a.val
      ((mem_dualSemigroup_rayCone_neg_iff hi v _).mp a.property)
    omega⟩

@[simp] theorem posShift_val (he : e v = 1) (a : dualSemigroup hi (rayCone i v)) :
    (posShift hi he a).val = a.val - (a.val v).toNat • e := by
  unfold posShift; rfl

@[simp] theorem negShift_val (he : e v = 1) (a : dualSemigroup hi (rayCone i (-v))) :
    (negShift hi he a).val = a.val + (-a.val v).toNat • e := by
  unfold negShift; rfl

theorem posShift_eq_of_zero (he : e v = 1) {a : dualSemigroup hi (rayCone i v)}
    (ha : a.val v = 0) : posShift hi he a = a := by
  ext x; simp [ha]

theorem negShift_eq_of_zero (he : e v = 1) {a : dualSemigroup hi (rayCone i (-v))}
    (ha : a.val v = 0) : (negShift hi he a).val = a.val := by
  simp [ha]

theorem posShift_add (he : e v = 1) (a b : dualSemigroup hi (rayCone i v)) :
    posShift hi he (a + b) = posShift hi he a + posShift hi he b := by
  have ha := (mem_dualSemigroup_rayCone_iff hi v _).mp a.property
  have hb := (mem_dualSemigroup_rayCone_iff hi v _).mp b.property
  ext x
  simp only [posShift_val, AddSubmonoid.coe_add, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
    AddMonoidHom.nsmul_apply, Int.toNat_add ha hb, add_nsmul]
  ring

theorem negShift_add (he : e v = 1) (a b : dualSemigroup hi (rayCone i (-v))) :
    negShift hi he (a + b) = negShift hi he a + negShift hi he b := by
  have ha := (mem_dualSemigroup_rayCone_neg_iff hi v _).mp a.property
  have hb := (mem_dualSemigroup_rayCone_neg_iff hi v _).mp b.property
  have ha' : 0 ≤ -a.val v := by omega
  have hb' : 0 ≤ -b.val v := by omega
  have hneg : -(a.val v + b.val v) = -a.val v + -b.val v := by ring
  ext x
  simp only [negShift_val, AddSubmonoid.coe_add, AddMonoidHom.add_apply,
    AddMonoidHom.nsmul_apply, hneg, Int.toNat_add ha' hb', add_nsmul]
  ring

@[simp] theorem posShift_zero (he : e v = 1) : posShift hi he 0 = 0 :=
  posShift_eq_of_zero hi he rfl

@[simp] theorem negShift_zero (he : e v = 1) : negShift hi he 0 = 0 := by
  ext x; simp

end Shifts

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)
  {v : N} (hv : IsPrimitive v)

/-! ### Chart coordinate rings and contraction homomorphisms -/

private noncomputable def shiftedMonomial {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [CommRing C] (φ : AddMonoidAlgebra R B →+* C) (k : A → B) (d : A → ℕ) (u : C)
    (hk : k 0 = 0) (hk' : ∀ a b, k (a + b) = k a + k b)
    (hd : d 0 = 0) (hd' : ∀ a b, d (a + b) = d a + d b) :
    Multiplicative A →* C where
  toFun a := φ (single (k a.toAdd) 1) * u ^ d a.toAdd
  map_one' := by simp [toAdd_one, hk, hd, ← AddMonoidAlgebra.one_def]
  map_mul' a b := by
    rw [toAdd_mul, hk', hd', pow_add, mul_mul_mul_comm, ← map_mul, single_mul_single, one_mul]

private theorem negDegree_add (a b : dualSemigroup hi (rayCone i (-v))) :
    (-((a + b).val v)).toNat = (-a.val v).toNat + (-b.val v).toNat := by
  have ha := (mem_dualSemigroup_rayCone_neg_iff hi v _).mp a.property
  have hb := (mem_dualSemigroup_rayCone_neg_iff hi v _).mp b.property
  rw [AddSubmonoid.coe_add, AddMonoidHom.add_apply, neg_add, Int.toNat_add (by omega) (by omega)]

section NegChartHom

variable (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)

private theorem single_eq_smul_one {M : Type*} (a : M) (r : R) :
    single a r = r • single a (1 : R) := by
  rw [smul_single, smul_eq_mul, mul_one]

/-- Contraction ring homomorphism on the negative-ray chart: `z^a ↦ z^a · h_-^{-a v}`. -/
noncomputable def contractionChartNegRingHom :
    affineChartRing R hi (rayCone i (-v)) →ₐ[R] affineChartRing R hi (rayCone i (-v)) :=
  AddMonoidAlgebra.lift R _ _
    (shiftedMonomial R (RingHom.id _) id (fun a ↦ (-a.val v).toNat)
      (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)
      rfl (fun _ _ ↦ rfl) (by simp) (negDegree_add hi))

@[simp] theorem contractionChartNegRingHom_single
    (a : dualSemigroup hi (rayCone i (-v))) (r : R) :
    contractionChartNegRingHom R hi hv m hmv c (single a r) =
      r • (single a (1 : R) *
        binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ ^
          (-a.val v).toNat) := by
  simp [contractionChartNegRingHom, lift_single, shiftedMonomial]

theorem contractionChartNegRingHom_rayMonomial_neg (e : N →+ ℤ) (he : e v = 1) :
    contractionChartNegRingHom R hi hv m hmv c (rayMonomial R hi (v := -v) (-e) (by simp [he])) =
      rayMonomial R hi (v := -v) (-e) (by simp [he]) *
        binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
  simp [rayMonomial, he]

@[simp] theorem contractionChartNegRingHom_binomial :
    contractionChartNegRingHom R hi hv m hmv c
      (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) =
      binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
  have hb := binomial_def R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩
  rw [hb, map_add, map_one, single_eq_smul_one, map_smul, contractionChartNegRingHom_single,
    one_smul, hmv, neg_zero, Int.toNat_zero, pow_zero, mul_one, ← single_eq_smul_one]

end NegChartHom

section ChartHoms

variable (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1)

/-- The affine coordinate ring of the `h`-chart of `Bl_Z P`, inside `A_+[1/h_+]`. -/
noncomputable abbrev chartHRing :
    Subalgebra (affineChartRing R hi (rayCone i v))
      (Localization.Away (binomial R hi hv m hmv c
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)) :=
  (centerChartIdeal R hi hv m hmv c e he).affineBlowup
    (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
    (Localization.Away (binomial R hi hv m hmv c
      ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩))

/-- The blowup coordinate `u = x / h_+` on the `h`-chart of `Bl_Z P`. -/
noncomputable def chartU : chartHRing R hi hv m hmv c e he :=
  ⟨TauCeti.Localization.divBy (rayMonomial R hi e he)
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩),
    Ideal.divBy_mem_affineBlowup (Ideal.subset_span (Set.mem_insert _ _))⟩

/-- The blowup coordinate `s = h_+ / x` on the `x`-chart of `Bl_Z P`. -/
noncomputable def chartS : chartXRing R hi hv m hmv c e he :=
  ⟨TauCeti.Localization.divBy
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
      (rayMonomial R hi e he),
    Ideal.divBy_mem_affineBlowup (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

@[simp] theorem coe_chartU :
    (chartU R hi hv m hmv c e he).val = TauCeti.Localization.divBy (rayMonomial R hi e he)
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) := (rfl)

@[simp] theorem coe_chartS :
    (chartS R hi hv m hmv c e he).val = TauCeti.Localization.divBy
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
      (rayMonomial R hi e he) := (rfl)

/-- Defining relation `h_+ · u = x` on the `h`-chart. -/
theorem binomial_mul_chartU :
    algebraMap (affineChartRing R hi (rayCone i v)) (chartHRing R hi hv m hmv c e he)
        (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) *
      chartU R hi hv m hmv c e he =
    algebraMap (affineChartRing R hi (rayCone i v)) (chartHRing R hi hv m hmv c e he)
      (rayMonomial R hi e he) :=
  Subtype.ext (TauCeti.Localization.algebraMap_mul_divBy _ _)

/-- Defining relation `x · s = h_+` on the `x`-chart. -/
theorem rayMonomial_mul_chartS :
    algebraMap (affineChartRing R hi (rayCone i v)) (chartXRing R hi hv m hmv c e he)
        (rayMonomial R hi e he) *
      chartS R hi hv m hmv c e he =
    algebraMap (affineChartRing R hi (rayCone i v)) (chartXRing R hi hv m hmv c e he)
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) :=
  Subtype.ext (TauCeti.Localization.algebraMap_mul_divBy _ _)

/-- Contraction ring homomorphism on the `h`-chart: `z^a ↦ z^{a - (a v) e} (x / h_+)^{a v}`. -/
noncomputable def contractionChartHRingHom :
    affineChartRing R hi (rayCone i v) →ₐ[R] chartHRing R hi hv m hmv c e he :=
  AddMonoidAlgebra.lift R _ _
    (shiftedMonomial R (algebraMap (affineChartRing R hi (rayCone i v)) _)
      (posShift hi he) (fun a ↦ (a.val v).toNat) (chartU R hi hv m hmv c e he)
      (posShift_zero hi he) (posShift_add hi he) (by simp) (fun a b ↦ by
        rw [AddSubmonoid.coe_add, AddMonoidHom.add_apply, Int.toNat_add
          ((mem_dualSemigroup_rayCone_iff hi v _).mp a.property)
          ((mem_dualSemigroup_rayCone_iff hi v _).mp b.property)]))

@[simp] theorem contractionChartHRingHom_single (a : dualSemigroup hi (rayCone i v)) (r : R) :
    contractionChartHRingHom R hi hv m hmv c e he (single a r) =
      r • (algebraMap (affineChartRing R hi (rayCone i v)) (chartHRing R hi hv m hmv c e he)
        (single (posShift hi he a) (1 : R)) * chartU R hi hv m hmv c e he ^ (a.val v).toNat) := by
  simp [contractionChartHRingHom, lift_single, shiftedMonomial]

@[simp] theorem contractionChartHRingHom_rayMonomial :
    contractionChartHRingHom R hi hv m hmv c e he (rayMonomial R hi e he) =
      chartU R hi hv m hmv c e he := by
  have heq : posShift hi he (rayCharacter hi e he) = 0 := by ext x; simp [he]
  change contractionChartHRingHom R hi hv m hmv c e he (single (rayCharacter hi e he) 1) = _
  rw [contractionChartHRingHom_single, one_smul, heq, ← AddMonoidAlgebra.one_def, map_one,
    one_mul, rayCharacter_val, he, Int.toNat_one, pow_one]

@[simp] theorem contractionChartHRingHom_binomial :
    contractionChartHRingHom R hi hv m hmv c e he
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) =
      algebraMap (affineChartRing R hi (rayCone i v)) _
        (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) := by
  have hb := binomial_def R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩
  conv_lhs => arg 2; rw [hb]
  conv_rhs => arg 2; rw [hb]
  rw [map_add, map_one, contractionChartHRingHom_single, posShift_eq_of_zero hi he hmv,
    hmv, Int.toNat_zero, pow_zero, mul_one, map_add, map_one,
    ← algebraMap.smul, AddMonoidAlgebra.smul_single', mul_one]

/-- Contraction ring homomorphism on the `x`-chart: `z^a ↦ z^{a + (-a v) e} (h_+ / x)^{-a v}`. -/
noncomputable def contractionChartXRingHom :
    affineChartRing R hi (rayCone i (-v)) →ₐ[R] chartXRing R hi hv m hmv c e he :=
  AddMonoidAlgebra.lift R _ _
    (shiftedMonomial R (algebraMap (affineChartRing R hi (rayCone i v)) _)
      (negShift hi he) (fun a ↦ (-a.val v).toNat) (chartS R hi hv m hmv c e he)
      (negShift_zero hi he) (negShift_add hi he) (by simp) (negDegree_add hi))

@[simp] theorem contractionChartXRingHom_single (a : dualSemigroup hi (rayCone i (-v))) (r : R) :
    contractionChartXRingHom R hi hv m hmv c e he (single a r) =
      r • (algebraMap (affineChartRing R hi (rayCone i v)) (chartXRing R hi hv m hmv c e he)
        (single (negShift hi he a) (1 : R)) * chartS R hi hv m hmv c e he ^ (-a.val v).toNat) := by
  simp [contractionChartXRingHom, lift_single, shiftedMonomial]

@[simp↓] theorem contractionChartXRingHom_rayMonomial_neg :
    contractionChartXRingHom R hi hv m hmv c e he
      (rayMonomial R hi (v := -v) (-e) (by simp [he])) =
      chartS R hi hv m hmv c e he := by
  have heq : negShift hi he (rayCharacter hi (v := -v) (-e) (by simp [he])) = 0 := by
    ext x; simp [he]
  change contractionChartXRingHom R hi hv m hmv c e he
    (single (rayCharacter hi (v := -v) (-e) (by simp [he])) 1) = _
  rw [contractionChartXRingHom_single, one_smul, heq, ← AddMonoidAlgebra.one_def, map_one,
    one_mul, rayCharacter_val]
  simp [he]

@[simp] theorem contractionChartXRingHom_binomial :
    contractionChartXRingHom R hi hv m hmv c e he
      (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) =
      algebraMap (affineChartRing R hi (rayCone i v)) _
        (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) := by
  have hsub : negShift hi he
      ⟨m, mem_dualSemigroup_oppositeRays_of_eval_eq_zero hi hv
        (rayCone_neg_mem_oppositeRays hi hv) hmv⟩ =
      ⟨m, mem_dualSemigroup_oppositeRays_of_eval_eq_zero hi hv
        (rayCone_mem_oppositeRays hi hv) hmv⟩ := Subtype.ext (negShift_eq_of_zero hi he hmv)
  have hb₁ := binomial_def R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩
  have hb₂ := binomial_def R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩
  rw [hb₁, hb₂, map_add, map_one, contractionChartXRingHom_single,
    hsub, hmv, neg_zero, Int.toNat_zero, pow_zero, mul_one, map_add, map_one,
    ← algebraMap.smul, AddMonoidAlgebra.smul_single', mul_one]

end ChartHoms

/-! ### Gluing helpers -/

section Helpers

private theorem isPullback_affineChartι_pos_neg :
    IsPullback
      (faceAffineChartMap R hi (bot_isFaceOf_rayCone i v))
      (faceAffineChartMap R hi (bot_isFaceOf_rayCone i (-v)))
      ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
      ((oppositeRays hi hv).affineChartι R
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) := by
  exact (oppositeRays hi hv).isPullback_faceAffineChartMap_of_eq_inf R
    ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩
    ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩
    (bot_isFaceOf_rayCone i v) (bot_isFaceOf_rayCone i (-v)) (rayCone_inf_rayCone_neg i v).symm

private theorem bot_monomial_mul_neg {B : Type*} [CommRing B] (β : affineChartRing R hi ⊥ →+* B)
    (e : N →+ ℤ) :
    β (single ⟨e, by simp⟩ (1 : R)) * β (single ⟨-e, by simp⟩ (1 : R)) = 1 := by
  rw [← map_mul, single_mul_single, one_mul,
    show (⟨e, by simp⟩ : dualSemigroup hi ⊥) + ⟨-e, by simp⟩ = 0 by ext x; simp,
    ← AddMonoidAlgebra.one_def, map_one]

private theorem bot_hom_eq_of_common_and_inv
    {B : Type*} [CommRing B] {e : N →+ ℤ} (he : e v = 1)
    {β₀ β₁ : affineChartRing R hi ⊥ →+* B}
    (hR : ∀ r : R, β₀ (algebraMap R _ r) = β₁ (algebraMap R _ r))
    (hcommon : ∀ (a₀ : N →+ ℤ), a₀ v = 0 →
      β₀ (single ⟨a₀, by simp⟩ 1) = β₁ (single ⟨a₀, by simp⟩ 1))
    (hinv : β₀ (single ⟨e, by simp⟩ 1) * β₁ (single ⟨-e, by simp⟩ 1) = 1) :
    β₀ = β₁ := by
  have heq_e : β₁ (single ⟨e, by simp⟩ (1 : R)) = β₀ (single ⟨e, by simp⟩ (1 : R)) :=
    (IsUnit.of_mul_eq_one_right _ hinv).mul_right_cancel <|
      (bot_monomial_mul_neg R hi β₁ e).trans hinv.symm
  have heq_nege : β₀ (single ⟨-e, by simp⟩ (1 : R)) = β₁ (single ⟨-e, by simp⟩ (1 : R)) :=
    (IsUnit.of_mul_eq_one _ hinv).mul_left_cancel <|
      (bot_monomial_mul_neg R hi β₀ e).trans hinv.symm
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ hR r) (fun a ↦ ?_)
  rcases le_total 0 (a.val v) with h | h
  · let k := (a.val v).toNat
    have hsp : single a (1 : R) =
        single ⟨a.val - k • e, by simp⟩ 1 * (single ⟨e, by simp⟩ 1) ^ k := by
      rw [single_pow, one_pow, single_mul_single, one_mul]; congr 1; ext x; simp
    rw [hsp, map_mul, map_mul, map_pow, map_pow,
      hcommon _ (eval_sub_toNat_smul he a.val h), heq_e]
  · let k := (-a.val v).toNat
    have hsp : single a (1 : R) =
        single ⟨a.val + k • e, by simp⟩ 1 * (single ⟨-e, by simp⟩ 1) ^ k := by
      rw [single_pow, one_pow, single_mul_single, one_mul]
      congr 1; ext x; simp
    rw [hsp, map_mul, map_mul, map_pow, map_pow,
      hcommon _ (eval_add_neg_toNat_smul he a.val h), heq_nege]

private theorem specHomRingHom_botChartLift {P : Scheme.{u}}
    (β : affineChartRing R hi ⊥ →+* Γ(P, ⊤)) (w : N) :
      specHomRingHom (P.toSpecΓ ≫ Spec.map (CommRingCat.ofHom β) ≫
        faceAffineChartMap R hi (bot_isFaceOf_rayCone i w)) =
        β.comp (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i w)).toRingHom := by
    rw [← Category.assoc, specHomRingHom_comp_faceAffineChartMap]
    have hb : specHomRingHom (P.toSpecΓ ≫ Spec.map (CommRingCat.ofHom β)) = β :=
      congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
        (X := P) (CommRingCat.ofHom β))
    rw [hb]

private theorem factor_through_bot_of_lift
    {e : N →+ ℤ} (he : e v = 1) {P : Scheme.{u}}
    (f₀ : P ⟶ affineChart R hi (rayCone i v))
    (f₁ : P ⟶ affineChart R hi (rayCone i (-v)))
    (hR : ∀ r : R, specHomRingHom f₀ (algebraMap R _ r) = specHomRingHom f₁ (algebraMap R _ r))
    (hcommon : ∀ (a₀ : N →+ ℤ) (ha₀ : a₀ v = 0),
      specHomRingHom f₀ (single ⟨a₀, (mem_dualSemigroup_rayCone_iff hi v _).mpr (by omega)⟩ 1) =
      specHomRingHom f₁ (single ⟨a₀, (mem_dualSemigroup_rayCone_neg_iff hi v _).mpr (by omega)⟩ 1))
    (hinv : specHomRingHom f₀ (rayMonomial R hi e he) *
      specHomRingHom f₁ (rayMonomial R hi (v := -v) (-e) (by simp [he])) = 1) :
    f₀ ≫ (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ =
    f₁ ≫ (oppositeRays hi hv).affineChartι R
      ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
  have he' : (-e) (-v) = 1 := by simp [he]
  let := rayToBotAlgebra R hi v; let := rayToBotAlgebra R hi (-v)
  have := instIsLocalizationAwayRayMonomial R hi e he
  have := instIsLocalizationAwayRayMonomial R hi (v := -v) (-e) he'
  let u₀ := IsUnit.of_mul_eq_one _ hinv; let u₁ := IsUnit.of_mul_eq_one_right _ hinv
  let β₀ := IsLocalization.Away.lift (S := affineChartRing R hi ⊥) (rayMonomial R hi e he) u₀
  let β₁ := IsLocalization.Away.lift (S := affineChartRing R hi ⊥)
    (rayMonomial R hi (v := -v) (-e) he') u₁
  have hβ₀ (x) := IsLocalization.Away.lift_eq (S := affineChartRing R hi ⊥)
    (rayMonomial R hi e he) u₀ x
  have hβ₁ (x) := IsLocalization.Away.lift_eq (S := affineChartRing R hi ⊥)
    (rayMonomial R hi (v := -v) (-e) he') u₁ x
  have hβ : β₀ = β₁ := bot_hom_eq_of_common_and_inv R hi he
    (fun r ↦ by
      have h0 := hβ₀ (algebraMap R _ r); have h1 := hβ₁ (algebraMap R _ r)
      rw [algebraMap_rayToBot] at h0 h1
      rw [AlgHom.commutes] at h0 h1; exact h0.trans ((hR r).trans h1.symm))
    (fun a₀ ha₀ ↦ by
      have h0 := hβ₀ (single ⟨a₀, (mem_dualSemigroup_rayCone_iff hi v _).mpr (by omega)⟩ 1)
      have h1 := hβ₁ (single ⟨a₀, (mem_dualSemigroup_rayCone_neg_iff hi v _).mpr (by omega)⟩ 1)
      rw [algebraMap_rayToBot, faceAffineChartRingMap_single] at h0 h1
      exact h0.trans ((hcommon a₀ ha₀).trans h1.symm))
    (by
      have h0 := hβ₀ (rayMonomial R hi e he); have h1 := hβ₁ (rayMonomial R hi (v := -v) (-e) he')
      rw [algebraMap_rayToBot] at h0 h1
      rw [faceAffineChartRingMap_rayMonomial] at h0 h1; exact (congrArg₂ (· * ·) h0 h1).trans hinv)
  have hf₀ : f₀ = P.toSpecΓ ≫ Spec.map (CommRingCat.ofHom β₀) ≫
      faceAffineChartMap R hi (bot_isFaceOf_rayCone i v) := by
    refine ext_to_Spec (CommRingCat.hom_ext ?_)
    exact (RingHom.ext hβ₀).symm.trans (specHomRingHom_botChartLift R hi β₀ v).symm
  have hf₁ : f₁ = P.toSpecΓ ≫ Spec.map (CommRingCat.ofHom β₁) ≫
      faceAffineChartMap R hi (bot_isFaceOf_rayCone i (-v)) := by
    refine ext_to_Spec (CommRingCat.hom_ext ?_)
    exact (RingHom.ext hβ₁).symm.trans (specHomRingHom_botChartLift R hi β₁ (-v)).symm
  rw [hf₀, hf₁, hβ, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    (isPullback_affineChartι_pos_neg R hi hv).w]

private theorem pullback_chart_neg_data
    (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    {B : Type u} [CommRing B] [Algebra (affineChartRing R hi (rayCone i v)) B]
    {f : Spec (.of B) ⟶ (centerIdealPos R hi hv m hmv c).blowup}
    (hf : f ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap (affineChartRing R hi (rayCone i v)) B)) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) :
    let p₁ := pullback.fst f (chartNeg R hi hv m hmv c)
    let p₂ := pullback.snd f (chartNeg R hi hv m hmv c)
    ∃ q : pullback f (chartNeg R hi hv m hmv c) ⟶ affineChart R hi ⊥,
      (∀ x, specHomRingHom p₁ (algebraMap (affineChartRing R hi (rayCone i v)) B x) =
        specHomRingHom q (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) x)) ∧
      (∀ x, specHomRingHom p₂ x =
        specHomRingHom q (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i (-v)) x)) ∧
      specHomRingHom p₁ (algebraMap _ B
          (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)) =
        specHomRingHom p₂ (binomial R hi hv m hmv c
          ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) := by
  let p₁ := pullback.fst f (chartNeg R hi hv m hmv c)
  let p₂ := pullback.snd f (chartNeg R hi hv m hmv c)
  have hbase : (p₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap _ B))) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ =
      p₂ ≫ (oppositeRays hi hv).affineChartι R
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
    simpa only [Category.assoc, hf, chartNeg_blowupToBase] using
      congrArg (· ≫ (centerIdealPos R hi hv m hmv c).blowupToBase)
        (pullback.condition (f := f) (g := chartNeg R hi hv m hmv c))
  let q := (isPullback_affineChartι_pos_neg R hi hv).lift _ _ hbase
  have hpos (x : affineChartRing R hi (rayCone i v)) :
      specHomRingHom p₁ (algebraMap _ B x) =
        specHomRingHom q (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) x) := by
    have h := congrArg (fun g ↦ specHomRingHom g x)
      ((isPullback_affineChartι_pos_neg R hi hv).lift_fst _ _ hbase)
    rw [specHomRingHom_comp_faceAffineChartMap, specHomRingHom_comp_SpecMap] at h; exact h.symm
  have hneg (x : affineChartRing R hi (rayCone i (-v))) :
      specHomRingHom p₂ x =
        specHomRingHom q (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i (-v)) x) := by
    have h := congrArg (fun g ↦ specHomRingHom g x)
      ((isPullback_affineChartι_pos_neg R hi hv).lift_snd _ _ hbase)
    rw [specHomRingHom_comp_faceAffineChartMap] at h; exact h.symm
  refine ⟨q, hpos, hneg, ?_⟩
  rw [hpos, hneg,
    faceAffineChartRingMap_binomial R hi hv m hmv c (τ := ⟨⊥, bot_mem_oppositeRays hi hv⟩)
      (σ :=
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) (show (⊥ : PointedCone ℝ V) ≤ _ from bot_le),
    faceAffineChartRingMap_binomial R hi hv m hmv c (τ := ⟨⊥, bot_mem_oppositeRays hi hv⟩)
      (σ :=
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)
        (show (⊥ : PointedCone ℝ V) ≤ _ from bot_le)]

end Helpers

/-! ### The glued contraction morphism `Bl_Z P ⟶ P` -/

section Contraction

variable (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1)

private noncomputable def contractionPiece :
    ∀ k : Fin 3, (elemTransCover R hi hv m hmv c e he).X k ⟶
      (oppositeRays hi hv).finiteFanScheme R
  | 0 => Spec.map (CommRingCat.ofHom (contractionChartHRingHom R hi hv m hmv c e he).toRingHom) ≫
      (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩
  | 1 => Spec.map (CommRingCat.ofHom (contractionChartXRingHom R hi hv m hmv c e he).toRingHom) ≫
      (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩
  | 2 => Spec.map (CommRingCat.ofHom (contractionChartNegRingHom R hi hv m hmv c).toRingHom) ≫
      (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩

private theorem chartHX_agree_on_base {P : Scheme.{u}}
    (p₀ : P ⟶ Spec (.of (chartHRing R hi hv m hmv c e he)))
    (p₁ : P ⟶ Spec (.of (chartXRing R hi hv m hmv c e he)))
    (hcond : p₀ ≫ chartH R hi hv m hmv c e he = p₁ ≫ chartX R hi hv m hmv c e he)
    (x : affineChartRing R hi (rayCone i v)) :
      specHomRingHom p₀ (algebraMap (affineChartRing R hi (rayCone i v))
        (chartHRing R hi hv m hmv c e he) x) =
      specHomRingHom p₁ (algebraMap (affineChartRing R hi (rayCone i v))
        (chartXRing R hi hv m hmv c e he) x) := by
    have h := congrArg (· ≫ (centerIdealPos R hi hv m hmv c).blowupToBase) hcond
    simp only [Category.assoc, chartH_blowupToBase, chartX_blowupToBase] at h
    rw [← Category.assoc, ← Category.assoc] at h
    simpa only [specHomRingHom_comp_SpecMap, RingHom.comp_apply] using congrArg
      (fun g ↦ specHomRingHom g x)
      ((cancel_mono ((oppositeRays hi hv).affineChartι R
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)).mp h)

private theorem contraction_compat_01 :
    pullback.fst (chartH R hi hv m hmv c e he) (chartX R hi hv m hmv c e he) ≫
        contractionPiece R hi hv m hmv c e he 0 =
      pullback.snd (chartH R hi hv m hmv c e he) (chartX R hi hv m hmv c e he) ≫
        contractionPiece R hi hv m hmv c e he 1 := by
  let p₀ := pullback.fst (chartH R hi hv m hmv c e he) (chartX R hi hv m hmv c e he)
  let p₁ := pullback.snd (chartH R hi hv m hmv c e he) (chartX R hi hv m hmv c e he)
  have hcond : p₀ ≫ chartH R hi hv m hmv c e he = p₁ ≫ chartX R hi hv m hmv c e he :=
    pullback.condition
  have hproj :
      p₀ ≫ affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (Localization.Away (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) =
      p₁ ≫ affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (affineChartRing R hi (⊥ : PointedCone ℝ V))
        (Ideal.subset_span (Set.mem_insert (rayMonomial R hi e he) _)) :=
    (cancel_mono ((centerIdealPos R hi hv m hmv c).blowupChartSpec
      ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
      (comap_centerIdealPos_pos R hi hv m hmv c e he))).mp <| by
      simpa only [chartH_def, chartX_def, Category.assoc] using hcond
  have hbase := chartHX_agree_on_base R hi hv m hmv c e he p₀ p₁ hcond
  simp only [contractionPiece]
  erw [← Category.assoc, ← Category.assoc]
  refine factor_through_bot_of_lift R hi hv he _ _ (fun r ↦ by
      rw [specHomRingHom_comp_SpecMap_algHom, specHomRingHom_comp_SpecMap_algHom, AlgHom.commutes,
        AlgHom.commutes, IsScalarTower.algebraMap_apply R (affineChartRing R hi (rayCone i v))
          (chartHRing ..), IsScalarTower.algebraMap_apply R (affineChartRing R hi (rayCone i v))
          (chartXRing ..)]
      exact hbase (algebraMap R _ r)) (fun a₀ ha₀ ↦ by
      have hpos := posShift_eq_of_zero hi he (a := ⟨a₀,
        (mem_dualSemigroup_rayCone_iff hi v _).mpr (by omega)⟩) ha₀
      have hneg : negShift hi he ⟨a₀, (mem_dualSemigroup_rayCone_neg_iff hi v _).mpr (by omega)⟩ =
          ⟨a₀, (mem_dualSemigroup_rayCone_iff hi v _).mpr (by omega)⟩ :=
        Subtype.ext (negShift_eq_of_zero hi he ha₀)
      rw [specHomRingHom_comp_SpecMap_algHom, specHomRingHom_comp_SpecMap_algHom,
        contractionChartHRingHom_single, contractionChartXRingHom_single,
          one_smul, one_smul, hpos, hneg]
      simp only [ha₀, neg_zero, Int.toNat_zero, pow_zero, mul_one]; exact hbase _) (by
      rw [specHomRingHom_comp_SpecMap_algHom, specHomRingHom_comp_SpecMap_algHom,
        contractionChartHRingHom_rayMonomial, contractionChartXRingHom_rayMonomial_neg]
      exact mul_divBy_eq_one_of_comp_affineBlowupι_eq _ _ _ _ p₀ p₁ hproj)

private theorem contraction_compat_02 :
    pullback.fst (chartH R hi hv m hmv c e he) (chartNeg R hi hv m hmv c) ≫
        contractionPiece R hi hv m hmv c e he 0 =
      pullback.snd (chartH R hi hv m hmv c e he) (chartNeg R hi hv m hmv c) ≫
        contractionPiece R hi hv m hmv c e he 2 := by
  let p₀ := pullback.fst (chartH R hi hv m hmv c e he) (chartNeg R hi hv m hmv c)
  let p₂ := pullback.snd (chartH R hi hv m hmv c e he) (chartNeg R hi hv m hmv c)
  obtain ⟨q, hq_pos, hq_neg, hq_bin⟩ := pullback_chart_neg_data R hi hv m hmv c
    (chartH_blowupToBase R hi hv m hmv c e he)
  have hhu := congrArg (specHomRingHom p₀) (binomial_mul_chartU R hi hv m hmv c e he)
  rw [map_mul, hq_bin, hq_pos, faceAffineChartRingMap_rayMonomial] at hhu
  simp only [contractionPiece]
  erw [← Category.assoc, ← Category.assoc]
  refine factor_through_bot_of_lift R hi hv he _ _
    (fun r ↦ by
      rw [specHomRingHom_comp_SpecMap_algHom, specHomRingHom_comp_SpecMap_algHom,
        AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply R (affineChartRing R hi (rayCone i v)) (chartHRing ..),
        hq_pos, hq_neg, AlgHom.commutes, AlgHom.commutes])
    (fun a₀ ha₀ ↦ by
      have hpos := posShift_eq_of_zero hi he
        (a := ⟨a₀, (mem_dualSemigroup_rayCone_iff hi v _).mpr (by omega)⟩) ha₀
      rw [specHomRingHom_comp_SpecMap_algHom, specHomRingHom_comp_SpecMap_algHom,
        contractionChartHRingHom_single, contractionChartNegRingHom_single, one_smul, one_smul,
        hpos]
      simp only [ha₀, neg_zero, Int.toNat_zero, pow_zero, mul_one]
      rw [hq_pos, hq_neg, faceAffineChartRingMap_single, faceAffineChartRingMap_single]; rfl)
    (by
      rw [specHomRingHom_comp_SpecMap_algHom, specHomRingHom_comp_SpecMap_algHom,
        contractionChartHRingHom_rayMonomial, contractionChartNegRingHom_rayMonomial_neg
          R hi hv m hmv c e he,
        map_mul, hq_neg, faceAffineChartRingMap_rayMonomial R hi (-e) (by simp [he])]
      calc specHomRingHom p₀ (chartU R hi hv m hmv c e he) *
              (specHomRingHom q (single ⟨-e, by simp⟩ 1) * specHomRingHom p₂
                (binomial R hi hv m hmv c
                ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩))
          = specHomRingHom q (single ⟨-e, by simp⟩ 1) * (specHomRingHom p₂ (binomial R hi hv m hmv c
              ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) *
              specHomRingHom p₀ (chartU R hi hv m hmv c e he)) := by ring
        _ = 1 := by rw [hhu, mul_comm, bot_monomial_mul_neg R hi (specHomRingHom q) e])

private theorem contraction_compat_12 :
    pullback.fst (chartX R hi hv m hmv c e he) (chartNeg R hi hv m hmv c) ≫
        contractionPiece R hi hv m hmv c e he 1 =
      pullback.snd (chartX R hi hv m hmv c e he) (chartNeg R hi hv m hmv c) ≫
        contractionPiece R hi hv m hmv c e he 2 := by
  let p₁ := pullback.fst (chartX R hi hv m hmv c e he) (chartNeg R hi hv m hmv c)
  let p₂ := pullback.snd (chartX R hi hv m hmv c e he) (chartNeg R hi hv m hmv c)
  obtain ⟨q, hq_pos, hq_neg, hq_bin⟩ := pullback_chart_neg_data R hi hv m hmv c
    (chartX_blowupToBase R hi hv m hmv c e he)
  have hxs := congrArg (specHomRingHom p₁) (rayMonomial_mul_chartS R hi hv m hmv c e he)
  rw [map_mul, hq_bin, hq_pos, faceAffineChartRingMap_rayMonomial] at hxs
  have hS : specHomRingHom p₁ (chartS R hi hv m hmv c e he) =
      specHomRingHom q (single ⟨-e, by simp⟩ (1 : R)) *
        specHomRingHom p₂ (binomial R hi hv m hmv c
          ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) := by
    calc specHomRingHom p₁ (chartS R hi hv m hmv c e he)
        = specHomRingHom p₁ (chartS R hi hv m hmv c e he) *
            (specHomRingHom q (single ⟨e, by simp⟩ (1 : R)) *
              specHomRingHom q (single ⟨-e, by simp⟩ (1 : R))) := by
          rw [bot_monomial_mul_neg R hi (specHomRingHom q) e, mul_one]
      _ = specHomRingHom q (single ⟨-e, by simp⟩ (1 : R)) *
            (specHomRingHom q (single ⟨e, by simp⟩ (1 : R)) *
              specHomRingHom p₁ (chartS R hi hv m hmv c e he)) := by ring
      _ = _ := by rw [hxs]
  simp only [contractionPiece]
  erw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (oppositeRays hi hv).affineChartι R
    ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) (ext_to_Spec (CommRingCat.hom_ext ?_))
  -- ext_to_Spec compares the induced pullbacks on global sections.
  change specHomRingHom (p₁ ≫ Spec.map (CommRingCat.ofHom
    (contractionChartXRingHom R hi hv m hmv c e he).toRingHom)) =
    specHomRingHom (p₂ ≫ Spec.map (CommRingCat.ofHom
      (contractionChartNegRingHom R hi hv m hmv c).toRingHom))
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ by
    rw [specHomRingHom_comp_SpecMap_algHom, specHomRingHom_comp_SpecMap_algHom,
      show (single (0 : dualSemigroup hi (rayCone i (-v))) r :
        affineChartRing R hi (rayCone i (-v))) = algebraMap R _ r by
          rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, single_eq_smul_one],
      AlgHom.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply R (affineChartRing R hi (rayCone i v)) (chartXRing ..),
      hq_pos, hq_neg, AlgHom.commutes, AlgHom.commutes]) (fun a ↦ ?_)
  rw [specHomRingHom_comp_SpecMap_algHom, specHomRingHom_comp_SpecMap_algHom,
    contractionChartXRingHom_single, contractionChartNegRingHom_single, one_smul, one_smul,
    map_mul, map_mul, map_pow, map_pow, hq_pos, hq_neg (single a 1), hS, mul_pow, ← mul_assoc,
    ← map_pow, faceAffineChartRingMap_single, faceAffineChartRingMap_single, single_pow, one_pow,
    ← map_mul, single_mul_single, one_mul]
  congr 1; congr 1; congr 1; ext x; simp [negShift_val]

/-- The **contraction morphism** `Bl_Z P ⟶ P`, glued on `elemTransCover` from the three chart
homomorphisms `contractionChartHRingHom`, `contractionChartXRingHom`, and
`contractionChartNegRingHom`. This map depends on `e` and contracts the strict transform
of the binomial hypersurface onto `Z'`. The blowup projection contracts the exceptional divisor. -/
noncomputable def contraction :
    (centerIdealPos R hi hv m hmv c).blowup ⟶ (oppositeRays hi hv).finiteFanScheme R :=
  (elemTransCover R hi hv m hmv c e he).glueMorphisms
    (contractionPiece R hi hv m hmv c e he) fun j k ↦ by
      have sym {X Y Z W : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {p : X ⟶ W} {q : Y ⟶ W}
          (h : pullback.fst f g ≫ p = pullback.snd f g ≫ q) :
          pullback.fst g f ≫ q = pullback.snd g f ≫ p := by
        have := congrArg ((pullbackSymmetry g f).hom ≫ ·) h
        simpa [Category.assoc] using this.symm
      have diag {X Z W : Scheme.{u}} (f : X ⟶ Z) [Mono f] (p : X ⟶ W) :
          pullback.fst f f ≫ p = pullback.snd f f ≫ p :=
        congrArg (· ≫ p) ((cancel_mono f).mp pullback.condition)
      match j, k with
      | (0 : Fin 3), (0 : Fin 3) => exact diag (chartH R hi hv m hmv c e he) _
      | (0 : Fin 3), (1 : Fin 3) => exact contraction_compat_01 R hi hv m hmv c e he
      | (0 : Fin 3), (2 : Fin 3) => exact contraction_compat_02 R hi hv m hmv c e he
      | (1 : Fin 3), (0 : Fin 3) => exact sym (contraction_compat_01 R hi hv m hmv c e he)
      | (1 : Fin 3), (1 : Fin 3) => exact diag (chartX R hi hv m hmv c e he) _
      | (1 : Fin 3), (2 : Fin 3) => exact contraction_compat_12 R hi hv m hmv c e he
      | (2 : Fin 3), (0 : Fin 3) => exact sym (contraction_compat_02 R hi hv m hmv c e he)
      | (2 : Fin 3), (1 : Fin 3) => exact sym (contraction_compat_12 R hi hv m hmv c e he)
      | (2 : Fin 3), (2 : Fin 3) => exact diag (chartNeg R hi hv m hmv c) _

@[reassoc (attr := simp)] theorem chartH_contraction :
    chartH R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he =
      Spec.map (CommRingCat.ofHom (contractionChartHRingHom R hi hv m hmv c e he).toRingHom) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ :=
  (elemTransCover R hi hv m hmv c e he).ι_glueMorphisms _ _ (0 : Fin 3)

@[reassoc (attr := simp)] theorem chartX_contraction :
    chartX R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he =
      Spec.map (CommRingCat.ofHom (contractionChartXRingHom R hi hv m hmv c e he).toRingHom) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ :=
  (elemTransCover R hi hv m hmv c e he).ι_glueMorphisms _ _ (1 : Fin 3)

@[reassoc (attr := simp)] theorem chartNeg_contraction :
    chartNeg R hi hv m hmv c ≫ contraction R hi hv m hmv c e he =
      Spec.map (CommRingCat.ofHom (contractionChartNegRingHom R hi hv m hmv c).toRingHom) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ :=
  (elemTransCover R hi hv m hmv c e he).ι_glueMorphisms _ _ (2 : Fin 3)

/-! ### Effective Cartier pullback of `Z'` and lift to `Bl_{Z'} P` -/

private theorem isSMulRegular_chartS (hm : m ≠ 0) :
    IsSMulRegular (chartXRing R hi hv m hmv c e he) (chartS R hi hv m hmv c e he) := by
  let := rayToBotAlgebra R hi v
  have h := Ideal.isSMulRegular_algebraMap_affineBlowup
    (I := centerChartIdeal R hi hv m hmv c e he) (a := rayMonomial R hi e he)
    (S := affineChartRing R hi (⊥ : PointedCone ℝ V))
    (isSMulRegular_binomial R hi hv m hmv hm c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
  rw [← rayMonomial_mul_chartS] at h
  exact h.of_mul

private theorem comap_centerIdealNeg_chartH :
    (centerIdealNeg R hi hv m hmv c).comap
      (chartH R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he) = ⊤ := by
  rw [chartH_contraction, Scheme.IdealSheafData.comap_comp, comap_centerIdealNeg_pos,
    Scheme.IdealSheafData.comap_top]

private theorem binomial_opposite :
    binomial R hi hv.neg m (by simp [hmv]) c
      ⟨rayCone i (-v), rayCone_mem_oppositeRays hi hv.neg⟩ =
      binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
  simp [binomial_def]

private theorem comap_centerIdealNeg_specMap {B : Type u} [CommRing B] [Algebra R B]
    (φ : affineChartRing R hi (rayCone i (-v)) →ₐ[R] B) :
    (centerIdealNeg R hi hv m hmv c).comap
      (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (oppositeRays hi hv).affineChartι R
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of B)
        (Ideal.span {φ (rayMonomial R hi (v := -v) (-e) (by simp [he])),
          φ (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)}) := by
  rw [Scheme.IdealSheafData.comap_comp,
    comap_centerIdealNeg_neg R hi hv m hmv c (-e) (by simp [he]),
    Scheme.IdealSheafData.comap_ofIdealSpec, CommRingCat.hom_ofHom, centerChartIdeal,
    Ideal.map_span, Set.image_pair, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    binomial_opposite R hi hv m hmv c]

private theorem comap_centerIdealNeg_chartX :
    (centerIdealNeg R hi hv m hmv c).comap
      (chartX R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (chartXRing R hi hv m hmv c e he))
        (Ideal.span {chartS R hi hv m hmv c e he}) := by
  rw [chartX_contraction, comap_centerIdealNeg_specMap R hi hv m hmv c e he,
    contractionChartXRingHom_rayMonomial_neg,
    contractionChartXRingHom_binomial, ← rayMonomial_mul_chartS]
  congr 1
  exact Ideal.span_pair_eq_span_left_iff_dvd.mpr (dvd_mul_left _ _)

private theorem comap_centerIdealNeg_chartNeg :
    (centerIdealNeg R hi hv m hmv c).comap
      (chartNeg R hi hv m hmv c ≫ contraction R hi hv m hmv c e he) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (rayCone i (-v))))
        (Ideal.span
          {binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩}) := by
  rw [chartNeg_contraction, comap_centerIdealNeg_specMap R hi hv m hmv c e he,
    contractionChartNegRingHom_rayMonomial_neg R hi hv m hmv c e he,
    contractionChartNegRingHom_binomial]
  congr 1
  exact Ideal.span_pair_eq_span_right_iff_dvd.mpr (dvd_mul_left _ _)

/-- When `m ≠ 0`, the pullback of the opposite center `Z' = D_{-v} ∩ H` along `contraction` is an
effective Cartier divisor on `Bl_Z P`. -/
theorem isEffectiveCartier_comap_contraction (hm : m ≠ 0) :
    ((centerIdealNeg R hi hv m hmv c).comap
      (contraction R hi hv m hmv c e he)).IsEffectiveCartier := by
  refine Scheme.IdealSheafData.isEffectiveCartier_of_forall_exists_isOpenImmersion _ fun x ↦ ?_
  obtain ⟨k, y, hy⟩ := (elemTransCover R hi hv m hmv c e he).exists_eq x
  refine ⟨_, (elemTransCover R hi hv m hmv c e he).f k, inferInstance, ⟨y, hy⟩, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp]
  match k with
  | (0 : Fin 3) =>
    rw [elemTransCover_f_zero]
    erw [comap_centerIdealNeg_chartH]
    exact Scheme.IdealSheafData.isEffectiveCartier_top _
  | (1 : Fin 3) =>
    rw [elemTransCover_f_one]
    erw [comap_centerIdealNeg_chartX, Scheme.IdealSheafData.ofIdealSpec, Ideal.map_span,
      Set.image_singleton]
    exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
      (isSMulRegular_chartS R hi hv m hmv c e he hm)
  | (2 : Fin 3) =>
    rw [elemTransCover_f_two]
    erw [comap_centerIdealNeg_chartNeg, Scheme.IdealSheafData.ofIdealSpec, Ideal.map_span,
      Set.image_singleton]
    exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
      (isSMulRegular_binomial R hi hv m hmv hm c
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)

/-- The morphism `Bl_Z P ⟶ Bl_{Z'} P` lifting `contraction` via the universal property of the
blowup when `m ≠ 0`. -/
noncomputable def elemTransHom (hm : m ≠ 0) :
    (centerIdealPos R hi hv m hmv c).blowup ⟶ (centerIdealNeg R hi hv m hmv c).blowup :=
  (centerIdealNeg R hi hv m hmv c).blowupLift
    (contraction R hi hv m hmv c e he)
    (isEffectiveCartier_comap_contraction R hi hv m hmv c e he hm)

/-- The lift `elemTransHom` lies over `contraction`. -/
@[reassoc (attr := simp)] theorem elemTransHom_blowupToBase (hm : m ≠ 0) :
    elemTransHom R hi hv m hmv c e he hm ≫ (centerIdealNeg R hi hv m hmv c).blowupToBase =
      contraction R hi hv m hmv c e he :=
  (centerIdealNeg R hi hv m hmv c).blowupLift_blowupToBase _ _

end Contraction

end TauCeti.ElementaryTransformation
