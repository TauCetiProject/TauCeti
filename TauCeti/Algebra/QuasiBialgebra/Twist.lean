/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import TauCeti.Algebra.QuasiBialgebra.Basic

import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.RingTheory.TensorProduct.MapMul
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.SecondFactor

/-!
# Twisting quasi-bialgebras

Let `J ∈ H ⊗ H` be a unit. Conjugating the coproduct of a quasi-bialgebra by `J` destroys
coassociativity in general, but the failure can be absorbed in the associator. With
`Δᴶ(h) = J⁻¹ Δ(h) J` and `Φᴶ = (1 ⊗ J)⁻¹ (id ⊗ Δ)(J)⁻¹ Φ (Δ ⊗ id)(J) (J ⊗ 1)`,
the same algebra and counit form a quasi-bialgebra again, as soon as both counit images of `J`
are one. No cocycle condition on `J` is needed, and this is why quasi-bialgebras, unlike
bialgebras, are closed under twisting.

The conventions are those of Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*,
Definition 5.12.6. The gauge element `F` of Kassel, *Quantum Groups*, §XV.3 is `J⁻¹` here, and
the main theorem is his Proposition XV.3.2.

## Main definitions

* `QuasiData.twist`: the twisted coproduct and associator.
* `QuasiData.IsNormalizedTwist`: both counit images of the twisting element are one.
* `QuasiData.gaugeTwist`: the gauge transform `Δ(t) J (t⁻¹ ⊗ t⁻¹)` of `J` by a unit `t`.

## Main results

* `IsQuasiBialgebra.twist`: a normalized twist of a quasi-bialgebra is a quasi-bialgebra.
* `QuasiData.twist_mul`, `QuasiData.twist_twist_inv`: twists compose and can be undone.
* `QuasiData.IsHom.twist`: a strict morphism stays strict after twisting its source by `J` and
  its target by the image of `J`.
* `QuasiData.twist_Φ_eq_one_iff`: when `Φ = 1`, the twisted associator is one exactly when `J`
  satisfies the Drinfeld twist equation.
* `IsQuasiBialgebra.isHom_twist_gaugeTwist`: conjugation by `t⁻¹` is a strict isomorphism of
  quasi-bialgebra data from the twist by the gauge transform of `J` to the twist by `J`.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

open Algebra.TensorProduct

variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H]

namespace QuasiData

/-- Twist quasi-bialgebra data by a unit `J` of `H ⊗ H`. The coproduct becomes `J⁻¹ Δ(h) J`, the
counit is unchanged, and the associator becomes
`(1 ⊗ J)⁻¹ (id ⊗ Δ)(J)⁻¹ Φ (Δ ⊗ id)(J) (J ⊗ 1)`, with right-associated parentheses. -/
def twist (q : QuasiData k H) (J : (H ⊗[k] H)ˣ) : QuasiData k H where
  comul := (MulSemiringAction.toAlgHom k (H ⊗[k] H) (ConjAct.toConjAct J⁻¹)).comp q.comul
  counit := q.counit
  Φ := (Units.map (includeRight : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)).toMonoidHom J)⁻¹ *
    (Units.map (map (AlgHom.id k H) q.comul).toMonoidHom J)⁻¹ * q.Φ *
    Units.map ((Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
      (map q.comul (AlgHom.id k H))).toMonoidHom J *
    Units.map (map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H)).toMonoidHom J

/-- A unit of `H ⊗ H` is a normalized twist when applying the counit to either leg gives one.
No cocycle condition is imposed. -/
structure IsNormalizedTwist (q : QuasiData k H) (J : (H ⊗[k] H)ˣ) : Prop where
  /-- Applying the counit to the first leg gives one. -/
  counit_left : map q.counit (AlgHom.id k H) ↑J = 1
  /-- Applying the counit to the second leg gives one. -/
  counit_right : map (AlgHom.id k H) q.counit ↑J = 1

private theorem one_tmul_mul_one_tmul_inv_mul {A B : Type*} [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] (u : Aˣ) (x : B ⊗[k] A) :
    ((1 : B) ⊗ₜ[k] (u : A)) * ((1 ⊗ₜ (↑u⁻¹ : A)) * x) = x :=
  Units.map_val_mul_map_val_inv_mul (includeRight : A →ₐ[k] B ⊗[k] A) u x

namespace IsNormalizedTwist

variable {q : QuasiData k H} {J K : (H ⊗[k] H)ˣ}

/-- The trivial twist is normalized. -/
@[simp] theorem one (q : QuasiData k H) : q.IsNormalizedTwist 1 := ⟨by simp, by simp⟩

/-- A product of normalized twists is normalized. -/
theorem mul (hJ : q.IsNormalizedTwist J) (hK : q.IsNormalizedTwist K) :
    q.IsNormalizedTwist (J * K) where
  counit_left := by simp [hJ.counit_left, hK.counit_left]
  counit_right := by simp [hJ.counit_right, hK.counit_right]

/-- The inverse of a normalized twist is normalized. -/
theorem inv (hJ : q.IsNormalizedTwist J) : q.IsNormalizedTwist J⁻¹ :=
  ⟨Units.map_val_inv_eq_one_iff.mpr hJ.counit_left,
    Units.map_val_inv_eq_one_iff.mpr hJ.counit_right⟩

end IsNormalizedTwist

/-- A twist is normalized exactly when its inverse is. -/
@[simp] theorem isNormalizedTwist_inv_iff {q : QuasiData k H} {J : (H ⊗[k] H)ˣ} :
    q.IsNormalizedTwist J⁻¹ ↔ q.IsNormalizedTwist J :=
  ⟨fun h => by simpa using h.inv, fun h => h.inv⟩

section Twist

variable (q : QuasiData k H) (J K : (H ⊗[k] H)ˣ)

/-- The twisted coproduct is the coproduct conjugated by `J⁻¹`. -/
@[simp] theorem twist_comul_apply (h : H) :
    (q.twist J).comul h = ↑J⁻¹ * q.comul h * ↑J := by
  simp [twist, ConjAct.units_smul_def]

@[simp] theorem twist_counit : (q.twist J).counit = q.counit := (rfl)

/-- The twisted associator is `(1 ⊗ J)⁻¹ (id ⊗ Δ)(J)⁻¹ Φ (Δ ⊗ id)(J) (J ⊗ 1)`. -/
theorem twist_Φ : (q.twist J).Φ =
    (Units.map (includeRight : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)).toMonoidHom J)⁻¹ *
    (Units.map (map (AlgHom.id k H) q.comul).toMonoidHom J)⁻¹ * q.Φ *
    Units.map ((Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
      (map q.comul (AlgHom.id k H))).toMonoidHom J *
    Units.map (map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H)).toMonoidHom J := (rfl)

section Legs

variable {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]

/-- Applying the twisted coproduct to the first leg conjugates by `J⁻¹ ⊗ 1`. -/
theorem map_twist_comul_left (g : A →ₐ[k] B) (x : H ⊗[k] A) :
    map (q.twist J).comul g x = ((↑J⁻¹ : H ⊗[k] H) ⊗ₜ[k] (1 : B)) * map q.comul g x *
      ((J : H ⊗[k] H) ⊗ₜ[k] (1 : B)) :=
  map_apply_of_forall_eq_mul_mul_left (q.twist_comul_apply J) g x

/-- Applying the twisted coproduct to the last leg conjugates by `1 ⊗ J⁻¹`. -/
theorem map_twist_comul_right (g : A →ₐ[k] B) (x : A ⊗[k] H) :
    map g (q.twist J).comul x = ((1 : B) ⊗ₜ[k] (↑J⁻¹ : H ⊗[k] H)) * map g q.comul x *
      ((1 : B) ⊗ₜ[k] (J : H ⊗[k] H)) :=
  map_apply_of_forall_eq_mul_mul_right g (q.twist_comul_apply J) x

end Legs

/-- Twisting by one changes nothing. -/
@[simp] theorem twist_one : q.twist 1 = q := by
  refine QuasiData.ext (AlgHom.ext fun h => by simp) (q.twist_counit 1) ?_
  simp [twist_Φ]

/-- Twisting by a product is successive twisting, first by the left factor. -/
theorem twist_mul : q.twist (J * K) = (q.twist J).twist K := by
  refine QuasiData.ext (AlgHom.ext fun h => by simp [mul_assoc]) (by simp) ?_
  ext
  simp only [twist_Φ, Units.val_mul, Units.coe_map, map_mul, ← map_inv, mul_inv_rev]
  simp [-tmul_mul_tmul, map_twist_comul_left, map_twist_comul_right, mul_assoc,
    assoc_tmul_one, Units.map_val_mul_map_val_inv_mul, one_tmul_mul_one_tmul_inv_mul]

/-- Twisting by the inverse undoes a twist. -/
@[simp] theorem twist_twist_inv : (q.twist J).twist J⁻¹ = q := by
  rw [← twist_mul, mul_inv_cancel, twist_one]

/-- A twist undoes twisting by the inverse. -/
@[simp] theorem twist_inv_twist : (q.twist J⁻¹).twist J = q := by
  rw [← twist_mul, inv_mul_cancel, twist_one]

variable {q J K}

/-- Normalization depends only on the counit, which twisting does not change. -/
@[simp] theorem isNormalizedTwist_twist_iff :
    (q.twist J).IsNormalizedTwist K ↔ q.IsNormalizedTwist K :=
  ⟨fun h => ⟨by simpa using h.counit_left, by simpa using h.counit_right⟩,
    fun h => ⟨by simpa using h.counit_left, by simpa using h.counit_right⟩⟩

/-- Starting from a trivial associator, the twisted associator is trivial exactly when `J`
satisfies the Drinfeld twist equation `(id ⊗ Δ)(J) (1 ⊗ J) = (Δ ⊗ id)(J) (J ⊗ 1)`. -/
theorem twist_Φ_eq_one_iff (hΦ : q.Φ = 1) : (q.twist J).Φ = 1 ↔
    map (AlgHom.id k H) q.comul ↑J * (1 ⊗ₜ (J : H ⊗[k] H)) =
      Algebra.TensorProduct.assoc k k k H H H (map q.comul (AlgHom.id k H) ↑J) *
        map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H) ↑J := by
  rw [twist_Φ, hΦ, mul_one, mul_assoc, ← mul_inv_rev, inv_mul_eq_one, Units.ext_iff]
  simp

namespace IsHom

variable {L : Type*} [Semiring L] [Algebra k L] {r : QuasiData k L} {f : H →ₐ[k] L}

/-- The image of a normalized twist under a strict morphism is normalized. -/
theorem isNormalizedTwist (hf : q.IsHom r f) (hJ : q.IsNormalizedTwist J) :
    r.IsNormalizedTwist (Units.map (map f f).toMonoidHom J) where
  counit_left := by
    have h : (map r.counit (AlgHom.id k L)).comp (map f f) =
        (map (AlgHom.id k k) f).comp (map q.counit (AlgHom.id k H)) := by
      simp [← map_comp, hf.counit_comp]
    simpa [hJ.counit_left] using DFunLike.congr_fun h ↑J
  counit_right := by
    have h : (map (AlgHom.id k L) r.counit).comp (map f f) =
        (map f (AlgHom.id k k)).comp (map (AlgHom.id k H) q.counit) := by
      simp [← map_comp, hf.counit_comp]
    simpa [hJ.counit_right] using DFunLike.congr_fun h ↑J

/-- A strict morphism stays strict after twisting its source by `J` and its target by the image
of `J`. -/
theorem twist (hf : q.IsHom r f) :
    (q.twist J).IsHom (r.twist (Units.map (map f f).toMonoidHom J)) f where
  map_comp_comul := by
    ext h
    have hc := DFunLike.congr_fun hf.map_comp_comul h
    simp only [AlgHom.comp_apply] at hc
    simp [hc, ← map_inv]
  counit_comp := by simpa using hf.counit_comp
  map_Φ := by
    have h₂ : (map f (map f f)).comp (map (AlgHom.id k H) q.comul) =
        (map (AlgHom.id k L) r.comul).comp (map f f) := by
      simp [← map_comp, hf.map_comp_comul]
    have h₃ : (map f (map f f)).comp (map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H)) =
        (map (AlgHom.id k L) (includeLeft : L →ₐ[k] L ⊗[k] L)).comp (map f f) := by
      simp [← map_comp, map_comp_includeLeft]
    have h₁ := DFunLike.congr_fun (hf.map_map_comp_assoc_comp_map_comul f) ↑J
    have h₂ := DFunLike.congr_fun h₂ ↑J⁻¹
    have h₃ := DFunLike.congr_fun h₃ ↑J
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h₁ h₂ h₃
    simp [twist_Φ, ← map_inv, hf.map_Φ, h₁, h₂, h₃]

end IsHom

end Twist

section Gauge

variable (q : QuasiData k H) (s t : Hˣ) (J : (H ⊗[k] H)ˣ)

/-- The gauge transform `Δ(t) J (t⁻¹ ⊗ t⁻¹)` of a twist `J` by a unit `t`. -/
def gaugeTwist : (H ⊗[k] H)ˣ :=
  Units.map q.comul.toMonoidHom t * J *
    (Units.map (includeLeft : H →ₐ[k] H ⊗[k] H).toMonoidHom t *
      Units.map (includeRight : H →ₐ[k] H ⊗[k] H).toMonoidHom t)⁻¹

@[simp] theorem val_gaugeTwist : (q.gaugeTwist t J : H ⊗[k] H) =
    q.comul t * (J : H ⊗[k] H) * ((↑t⁻¹ : H) ⊗ₜ[k] (↑t⁻¹ : H)) := by
  simp [gaugeTwist, ← map_inv]

@[simp] theorem val_inv_gaugeTwist : (↑(q.gaugeTwist t J)⁻¹ : H ⊗[k] H) =
    ((t : H) ⊗ₜ[k] (t : H)) * (↑J⁻¹ : H ⊗[k] H) * q.comul ↑t⁻¹ := by
  simp [gaugeTwist, ← map_inv, ← mul_assoc]

/-- The gauge transform by one is trivial. -/
@[simp] theorem gaugeTwist_one : q.gaugeTwist 1 J = J := by
  simp [gaugeTwist]

/-- Gauge transforms compose: units act on twists from the left. -/
theorem gaugeTwist_mul : q.gaugeTwist (s * t) J = q.gaugeTwist s (q.gaugeTwist t J) := by
  ext
  simp [mul_assoc]

variable {q t J}

/-- The gauge transform of a normalized twist by a unit of counit one is normalized. -/
theorem IsNormalizedTwist.gaugeTwist (hJ : q.IsNormalizedTwist J) (hq : IsQuasiBialgebra q)
    (ht : q.counit t = 1) : q.IsNormalizedTwist (q.gaugeTwist t J) where
  counit_left := by
    have h := DFunLike.congr_fun hq.counit_left ↑t
    simp only [AlgHom.comp_apply] at h
    simp [hJ.counit_left, h, Units.map_val_inv_eq_one_iff.mpr ht, ← Algebra.TensorProduct.one_def]
  counit_right := by
    have h := DFunLike.congr_fun hq.counit_right ↑t
    simp only [AlgHom.comp_apply] at h
    simp [hJ.counit_right, h, Units.map_val_inv_eq_one_iff.mpr ht, ← Algebra.TensorProduct.one_def]

end Gauge

end QuasiData

namespace IsQuasiBialgebra

open QuasiData

/-! ### Identities in the units of the third and fourth tensor powers

The associator of a twist is a product of units, so both the pentagon and the gauge comparison
are identities in a group of units. The private lemmas below compute the images of its factors
under the maps that split or insert a leg. -/

section Faces

variable {A B C D : Type*} [Semiring A] [Semiring B] [Semiring C] [Semiring D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]

/-- The homomorphism on units induced by an algebra map. -/
private abbrev unitsMap (f : A →ₐ[k] B) : Aˣ →* Bˣ := Units.map f.toMonoidHom

/-- Split the first leg by the coproduct, keeping right parentheses. -/
private abbrev splitFirst (q : QuasiData k H) (A : Type*) [Semiring A] [Algebra k A] :
    H ⊗[k] A →ₐ[k] H ⊗[k] (H ⊗[k] A) :=
  (Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp (map q.comul (AlgHom.id k A))

variable (k H) in
/-- Insert a unit after the second leg. -/
private abbrev insertThird (A : Type*) [Semiring A] [Algebra k A] :
    H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] A) :=
  map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] A)

variable (k H) in
/-- Insert a unit after the third leg. -/
private abbrev insertFourth : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] (H ⊗[k] (H ⊗[k] H)) :=
  map (AlgHom.id k H) (insertThird k H H)

private theorem unitsMap_unitsMap_eq {f : B →ₐ[k] D} {g : A →ₐ[k] B} {f' : C →ₐ[k] D}
    {g' : A →ₐ[k] C} (h : f.comp g = f'.comp g') (u : Aˣ) :
    unitsMap f (unitsMap g u) = unitsMap f' (unitsMap g' u) :=
  Units.ext (DFunLike.congr_fun h (u : A))

private theorem assoc_tmul_eq_mul (z : H ⊗[k] H) (w : A) :
    Algebra.TensorProduct.assoc k k k H H A (z ⊗ₜ w) = (1 ⊗ₜ (1 ⊗ₜ w)) * insertThird k H A z := by
  have h := map_mul (Algebra.TensorProduct.assoc k k k H H A) ((1 ⊗ₜ 1) ⊗ₜ w) (z ⊗ₜ 1)
  rwa [tmul_mul_tmul, ← Algebra.TensorProduct.one_def, one_mul, mul_one,
    Algebra.TensorProduct.one_def, assoc_tmul, assoc_tmul_one] at h

private theorem insertFourth_insertThird (v : H ⊗[k] H) :
    insertFourth k H (insertThird k H H v) = insertThird k H (H ⊗[k] H) v :=
  DFunLike.congr_fun (f := (insertFourth k H).comp (insertThird k H H))
    (by ext <;> simp [Algebra.TensorProduct.one_def]) v

private theorem commute_insertThird (v : H ⊗[k] H) (w : A) :
    Commute (insertThird k H A v) (1 ⊗ₜ (1 ⊗ₜ w)) :=
  (commute_one_tmul_map (AlgHom.id k H) (fun x => by simp [commute_iff_eq]) v).symm

variable (q : QuasiData k H) (J : (H ⊗[k] H)ˣ)

private theorem unitsMap_twist_last (u : (H ⊗[k] (H ⊗[k] H))ˣ) :
    unitsMap (map (AlgHom.id k H) (map (AlgHom.id k H) (q.twist J).comul)) u =
      (unitsMap includeRight (unitsMap includeRight J))⁻¹ *
        unitsMap (map (AlgHom.id k H) (map (AlgHom.id k H) q.comul)) u *
        unitsMap includeRight (unitsMap includeRight J) := by
  ext
  simpa using map_apply_of_forall_eq_mul_mul_right (AlgHom.id k H)
    (q.map_twist_comul_right J (AlgHom.id k H)) u.val

private theorem unitsMap_twist_middle (u : (H ⊗[k] (H ⊗[k] H))ˣ) :
    unitsMap (map (AlgHom.id k H) (splitFirst (q.twist J) H)) u =
      (unitsMap includeRight (unitsMap (insertThird k H H) J))⁻¹ *
        unitsMap (map (AlgHom.id k H) (splitFirst q H)) u *
        unitsMap includeRight (unitsMap (insertThird k H H) J) := by
  ext
  simpa using map_apply_of_forall_eq_mul_mul_right (AlgHom.id k H) (g := splitFirst q H)
    (g' := splitFirst (q.twist J) H) (u := insertThird k H H ↑J⁻¹) (v := insertThird k H H ↑J)
    (fun b => by simp [map_twist_comul_left, assoc_tmul_one]) u.val

private theorem unitsMap_twist_first (u : (H ⊗[k] (H ⊗[k] H))ˣ) :
    unitsMap (splitFirst (q.twist J) (H ⊗[k] H)) u =
      (unitsMap (insertFourth k H) (unitsMap (insertThird k H H) J))⁻¹ *
        unitsMap (splitFirst q (H ⊗[k] H)) u *
        unitsMap (insertFourth k H) (unitsMap (insertThird k H H) J) := by
  ext
  simp [map_twist_comul_left, assoc_tmul_one, insertFourth_insertThird]

private theorem splitLast_comp_insertThird :
    (map (AlgHom.id k H) (map (AlgHom.id k H) q.comul)).comp (insertThird k H H) =
      (insertFourth k H).comp (insertThird k H H) := by
  ext <;> simp [← Algebra.TensorProduct.one_def]

private theorem splitFirst_comp_includeRight :
    (splitFirst q A).comp includeRight =
      (includeRight : _ →ₐ[k] H ⊗[k] (H ⊗[k] A)).comp includeRight := by
  ext
  simp [Algebra.TensorProduct.one_def]

private theorem splitLast_comp_splitFirst :
    (map (AlgHom.id k H) (map (AlgHom.id k H) q.comul)).comp (splitFirst q H) =
      (splitFirst q (H ⊗[k] H)).comp (map (AlgHom.id k H) q.comul) := by
  rw [splitFirst, splitFirst, AlgHom.map_map_comp_assoc_comp_map, AlgHom.comp_assoc, ← map_comp]
  simp [map_id]

private theorem splitMiddle_comp_insertThird :
    (map (AlgHom.id k H) (splitFirst q H)).comp (insertThird k H H) =
      (insertFourth k H).comp (map (AlgHom.id k H) q.comul) := by
  rw [← map_comp, ← map_comp]
  congr 1
  ext x
  simp [assoc_tmul_one]

private theorem splitFirst_comp_insertThird :
    (splitFirst q (H ⊗[k] H)).comp (insertThird k H H) =
      (insertFourth k H).comp (splitFirst q H) := by
  rw [splitFirst, splitFirst, AlgHom.map_map_comp_assoc_comp_map, AlgHom.comp_assoc, ← map_comp]
  simp [map_id]

variable {q}

/-- Quasi-coassociativity applied to the second leg of a twist. -/
private theorem coassoc_second (hq : IsQuasiBialgebra q) :
    unitsMap (map (AlgHom.id k H) (map (AlgHom.id k H) q.comul))
        (unitsMap (map (AlgHom.id k H) q.comul) J) =
      unitsMap includeRight q.Φ *
        unitsMap (map (AlgHom.id k H) (splitFirst q H))
          (unitsMap (map (AlgHom.id k H) q.comul) J) *
        (unitsMap includeRight q.Φ)⁻¹ := by
  ext
  simpa [← map_inv, ← AlgHom.comp_apply, ← map_comp] using
    map_apply_of_forall_eq_mul_mul_right (AlgHom.id k H) (g := (splitFirst q H).comp q.comul)
    (g' := (map (AlgHom.id k H) q.comul).comp q.comul) hq.quasi_coassoc J.val

/-- Quasi-coassociativity applied to the first leg of a twist. -/
private theorem coassoc_first (hq : IsQuasiBialgebra q) :
    unitsMap (map (AlgHom.id k H) (splitFirst q H)) (unitsMap (splitFirst q H) J) =
      unitsMap (insertFourth k H) q.Φ *
        unitsMap (splitFirst q (H ⊗[k] H)) (unitsMap (splitFirst q H) J) *
        (unitsMap (insertFourth k H) q.Φ)⁻¹ := by
  -- Reassociate `(a ⊗ (b ⊗ c)) ⊗ d` to `a ⊗ (b ⊗ (c ⊗ d))`.
  let S := (map (AlgHom.id k H) (Algebra.TensorProduct.assoc k k k H H H).toAlgHom).comp
    (Algebra.TensorProduct.assoc k k k H (H ⊗[k] H) H).toAlgHom
  have hS (x : H ⊗[k] (H ⊗[k] H)) : S (x ⊗ₜ 1) = insertFourth k H x := by
    simp only [S, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, assoc_tmul_one]
    rw [← AlgHom.comp_apply, ← map_comp]
    congr 2
    ext <;> simp [Algebra.TensorProduct.one_def]
  have h₂ : (map (AlgHom.id k H) (splitFirst q H)).comp (splitFirst q H) =
      S.comp (map ((map (AlgHom.id k H) q.comul).comp q.comul) (AlgHom.id k H)) := by
    rw [splitFirst, map_id_comp, AlgHom.comp_assoc, AlgHom.map_map_comp_assoc_comp_map,
      AlgHom.comp_assoc]
  have h : (splitFirst q (H ⊗[k] H)).comp (Algebra.TensorProduct.assoc k k k H H H).toAlgHom =
      S.comp (map (splitFirst q H) (AlgHom.id k H)) := by
    refine Algebra.TensorProduct.ext' fun z d => ?_
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [S, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, assoc_tmul, map_tmul,
        AlgHom.id_apply]
      induction q.comul a using TensorProduct.inductionOn with
      | tmul x y => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  have h₁ : (splitFirst q (H ⊗[k] H)).comp (splitFirst q H) =
      S.comp (map ((splitFirst q H).comp q.comul) (AlgHom.id k H)) := by
    rw [splitFirst, ← AlgHom.comp_assoc, h, AlgHom.comp_assoc, ← map_comp, AlgHom.id_comp]
  rw [unitsMap_unitsMap_eq h₂, unitsMap_unitsMap_eq h₁]
  ext
  simpa [hS, ← map_inv] using congrArg S (map_apply_of_forall_eq_mul_mul_left
    (f := (splitFirst q H).comp q.comul) (f' := (map (AlgHom.id k H) q.comul).comp q.comul)
    hq.quasi_coassoc (AlgHom.id k H) J.val)

end Faces

/-- The group identity behind the pentagon for a twist. The `Pᵢ` are the images of the associator
under the five maps from the third to the fourth tensor power, and `J₁₂`, `J₂₃`, `J₃₄` are the
three copies of the twist on adjacent legs. -/
private theorem pentagon_group {G : Type*} [Group G]
    {J₁₂ J₂₃ J₃₄ d e e' f g g' h m s P₀ P₁ P₂ P₃ P₄ : G} (hc : Commute J₁₂ J₃₄)
    (he : e = P₀ * e' * P₀⁻¹) (hg : g' = P₄ * g * P₄⁻¹) (hp : P₃ * P₁ = P₀ * P₂ * P₄) :
    J₃₄⁻¹ * (d⁻¹ * e⁻¹ * P₃ * f * J₁₂) * J₃₄ *
        (J₁₂⁻¹ * (J₃₄⁻¹ * f⁻¹ * P₁ * g * h) * J₁₂) =
      J₃₄⁻¹ * d⁻¹ * P₀ * m * J₂₃ * (J₂₃⁻¹ * (m⁻¹ * e'⁻¹ * P₂ * g' * s) * J₂₃) *
        (J₂₃⁻¹ * s⁻¹ * P₄ * h * J₁₂) := by
  subst he hg
  calc
    _ = J₃₄⁻¹ * d⁻¹ * (P₀ * e' * P₀⁻¹)⁻¹ * P₃ * f * (J₁₂ * J₃₄) * (J₃₄ * J₁₂)⁻¹ * f⁻¹ * P₁ *
        g * h * J₁₂ := by group
    _ = J₃₄⁻¹ * d⁻¹ * (P₀ * e' * P₀⁻¹)⁻¹ * (P₃ * P₁) * g * h * J₁₂ := by rw [hc.eq]; group
    _ = _ := by rw [hp]; group

variable {q : QuasiData k H}

/-- The pentagon for a twisted associator needs no normalization of the twist. -/
private theorem twist_pentagon (hq : IsQuasiBialgebra q) (J : (H ⊗[k] H)ˣ) :
    unitsMap (map (AlgHom.id k H) (map (AlgHom.id k H) (q.twist J).comul)) (q.twist J).Φ *
      unitsMap (splitFirst (q.twist J) (H ⊗[k] H)) (q.twist J).Φ =
    unitsMap includeRight (q.twist J).Φ *
      unitsMap (map (AlgHom.id k H) (splitFirst (q.twist J) H)) (q.twist J).Φ *
      unitsMap (insertFourth k H) (q.twist J).Φ := by
  rw [unitsMap_twist_last, unitsMap_twist_middle, unitsMap_twist_first, twist_Φ]
  simp only [map_mul, map_inv]
  rw [unitsMap_unitsMap_eq (splitLast_comp_insertThird q),
    unitsMap_unitsMap_eq (splitFirst_comp_includeRight q),
    unitsMap_unitsMap_eq (splitLast_comp_splitFirst q),
    unitsMap_unitsMap_eq (splitMiddle_comp_insertThird q),
    unitsMap_unitsMap_eq (splitFirst_comp_insertThird q),
    unitsMap_unitsMap_eq (map_comp_includeRight (AlgHom.id k H) (map (AlgHom.id k H) q.comul)),
    unitsMap_unitsMap_eq (map_comp_includeRight (AlgHom.id k H) (splitFirst q H)),
    unitsMap_unitsMap_eq (map_comp_includeRight (AlgHom.id k H) (insertThird k H H))]
  refine pentagon_group (Commute.units_of_val ?_) (coassoc_second J hq) (coassoc_first J hq)
    (Units.ext hq.pentagon)
  simpa [insertFourth_insertThird] using commute_insertThird J.val J.val

/-- Twisting a quasi-bialgebra by a normalized twist gives a quasi-bialgebra. -/
theorem twist {J : (H ⊗[k] H)ˣ} (hq : IsQuasiBialgebra q) (hJ : q.IsNormalizedTwist J) :
    IsQuasiBialgebra (q.twist J) where
  quasi_coassoc h := by
    have h₁ (u : (H ⊗[k] H)ˣ) (x) := Units.map_val_mul_map_val_inv_mul (splitFirst q H) u x
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h₁
    simp only [map_twist_comul_right, map_twist_comul_left, twist_comul_apply, map_mul,
      hq.quasi_coassoc, twist_Φ, assoc_tmul_one, mul_inv_rev, inv_inv, Units.val_mul]
    simp [mul_assoc, Units.map_val_mul_map_val_inv_mul, one_tmul_mul_one_tmul_inv_mul, h₁]
  counit_left := by
    ext h
    have h' := DFunLike.congr_fun hq.counit_left h
    simp only [AlgHom.comp_apply] at h'
    simp [hJ.counit_left, hJ.inv.counit_left, h']
  counit_right := by
    ext h
    have h' := DFunLike.congr_fun hq.counit_right h
    simp only [AlgHom.comp_apply] at h'
    simp [hJ.counit_right, hJ.inv.counit_right, h']
  counit_middle_Φ := by
    let p := map (AlgHom.id k H) (map q.counit (AlgHom.id k H))
    -- The outer factors of the twisted associator become one and the inner two cancel.
    have h₀ : p (1 ⊗ₜ (↑J⁻¹ : H ⊗[k] H)) = 1 := by
      simp [p, hJ.inv.counit_left, ← Algebra.TensorProduct.one_def]
    have h₃ : p (insertThird k H H ↑J) = 1 := by
      have h : p.comp (insertThird k H H) =
          (map (AlgHom.id k H) (includeLeft : k →ₐ[k] k ⊗[k] H)).comp
            (map (AlgHom.id k H) q.counit) := by
        ext <;> simp [p]
      simpa [hJ.counit_right] using DFunLike.congr_fun h ↑J
    have h₂ : p.comp (map (AlgHom.id k H) q.comul) =
        map (AlgHom.id k H) (includeRight : H →ₐ[k] k ⊗[k] H) := by
      rw [← map_comp, AlgHom.id_comp, hq.counit_left]
    have h₂ := DFunLike.congr_fun h₂ ↑J⁻¹
    have h₁ : p (splitFirst q H ↑J) = _ :=
      DFunLike.congr_fun (hq.map_map_counit_comp_assoc_comp_map_comul (A := H)) ↑J
    have hΦ : p ↑q.Φ = 1 := hq.counit_middle_Φ
    have h : p ↑(q.twist J).Φ = 1 := by
      simp only [twist_Φ, Units.val_mul, map_mul, ← map_inv, Units.coe_map]
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h₁ h₂
      simp [h₀, h₃, h₁, h₂, hΦ, ← map_mul]
    exact h
  pentagon := by simpa [assoc_tmul_one] using congrArg Units.val (hq.twist_pentagon J)

/-- A normalized twist of `q` satisfies the quasi-bialgebra laws exactly when `q` does. -/
theorem _root_.TauCeti.QuasiData.IsNormalizedTwist.isQuasiBialgebra_twist_iff
    {J : (H ⊗[k] H)ˣ} (hJ : q.IsNormalizedTwist J) :
    IsQuasiBialgebra (q.twist J) ↔ IsQuasiBialgebra q :=
  ⟨fun h => by simpa using h.twist (isNormalizedTwist_twist_iff.mpr hJ.inv),
    fun h => h.twist hJ⟩

/-- The group identity behind the gauge comparison. The `tᵢ` are the copies of the gauge unit on
the three legs of the third tensor power. -/
private theorem gauge_group {G : Type*} [Group G] {a b c d P x y y' z t₁ t₂ t₃ : G}
    (hy : y' = P * y * P⁻¹) (hx : Commute t₁ x) (ha : Commute t₁ a) (hd : Commute t₃ d)
    (h₂ : Commute t₁ t₂) (h₃ : Commute t₁ t₃) :
    (x * a * (t₂ * t₃)⁻¹)⁻¹ * (y' * b * (t₁ * x)⁻¹)⁻¹ * P * (y * c * (z * t₃)⁻¹) *
        (z * d * (t₁ * t₂)⁻¹) =
      t₁ * (t₂ * t₃) * (a⁻¹ * b⁻¹ * P * c * d) * (t₁ * (t₂ * t₃))⁻¹ := by
  subst hy
  calc
    _ = t₂ * t₃ * a⁻¹ * (x⁻¹ * (t₁ * x)) * b⁻¹ * P * c * (t₃⁻¹ * d) * (t₁ * t₂)⁻¹ := by group
    _ = t₂ * t₃ * (a⁻¹ * t₁) * b⁻¹ * P * c * (t₃⁻¹ * d) * (t₁ * t₂)⁻¹ := by rw [hx.eq]; group
    _ = t₂ * t₃ * t₁ * a⁻¹ * b⁻¹ * P * c * d * (t₁ * (t₂ * t₃))⁻¹ := by
      rw [← ha.inv_right.eq, hd.inv_left.eq]; group
    _ = _ := by rw [← (h₂.mul_right h₃).eq]; group

/-- The associator of the twist by a gauge transform of `J` is conjugate to that of the twist by
`J`, by the third tensor power of the gauge unit. -/
private theorem val_twist_gaugeTwist_Φ (hq : IsQuasiBialgebra q) (t : Hˣ) (J : (H ⊗[k] H)ˣ) :
    ((q.twist (q.gaugeTwist t J)).Φ : H ⊗[k] (H ⊗[k] H)) =
      ((t : H) ⊗ₜ[k] ((t : H) ⊗ₜ[k] (t : H))) * (q.twist J).Φ *
        ((↑t⁻¹ : H) ⊗ₜ[k] ((↑t⁻¹ : H) ⊗ₜ[k] (↑t⁻¹ : H))) := by
  -- The copies of `t` on the three legs.
  let t₁ := unitsMap (includeLeft : H →ₐ[k] H ⊗[k] (H ⊗[k] H)) t
  let t₂ := unitsMap ((includeRight : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)).comp includeLeft) t
  let t₃ := unitsMap ((includeRight : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)).comp includeRight) t
  -- The images of the gauge transform under the four maps occurring in the associator.
  have h₀ : unitsMap includeRight (q.gaugeTwist t J) =
      unitsMap (includeRight.comp q.comul) t * unitsMap includeRight J * (t₂ * t₃)⁻¹ := by
    ext
    simp [t₂, t₃, ← map_inv]
  have h₁ : unitsMap (splitFirst q H) (q.gaugeTwist t J) =
      unitsMap ((splitFirst q H).comp q.comul) t * unitsMap (splitFirst q H) J *
        (unitsMap ((insertThird k H H).comp q.comul) t * t₃)⁻¹ := by
    ext
    simp [t₃, ← map_inv, assoc_tmul_eq_mul]
  have h₂ : unitsMap (map (AlgHom.id k H) q.comul) (q.gaugeTwist t J) =
      unitsMap ((map (AlgHom.id k H) q.comul).comp q.comul) t *
        unitsMap (map (AlgHom.id k H) q.comul) J *
        (t₁ * unitsMap (includeRight.comp q.comul) t)⁻¹ := by
    ext
    simp [t₁, ← map_inv]
  have h₃ : unitsMap (insertThird k H H) (q.gaugeTwist t J) =
      unitsMap ((insertThird k H H).comp q.comul) t * unitsMap (insertThird k H H) J *
        (t₁ * t₂)⁻¹ := by
    ext
    simp [t₁, t₂, ← map_inv]
  have hc (f : H →ₐ[k] H ⊗[k] H) : Commute t₁ (unitsMap (includeRight.comp f) t) :=
    Commute.units_of_val (by simp [t₁, commute_iff_eq])
  have hJ : Commute t₁ (unitsMap includeRight J) :=
    Commute.units_of_val (by simp [t₁, commute_iff_eq])
  have hd : Commute t₃ (unitsMap (insertThird k H H) J) :=
    Commute.units_of_val (by simpa [t₃] using (commute_insertThird J.val t.val).symm)
  have hy : unitsMap ((map (AlgHom.id k H) q.comul).comp q.comul) t =
      q.Φ * unitsMap ((splitFirst q H).comp q.comul) t * q.Φ⁻¹ :=
    Units.ext (hq.quasi_coassoc t)
  have h := gauge_group (b := unitsMap (map (AlgHom.id k H) q.comul) J)
    (c := unitsMap (splitFirst q H) J) (z := unitsMap ((insertThird k H H).comp q.comul) t)
    hy (hc q.comul) hJ hd (hc includeLeft) (hc includeRight)
  rw [← h₀, ← h₁, ← h₂, ← h₃] at h
  have hT : ((t : H) ⊗ₜ[k] ((t : H) ⊗ₜ[k] (t : H))) = ↑(t₁ * (t₂ * t₃)) := by
    simp [t₁, t₂, t₃]
  have hT' : ((↑t⁻¹ : H) ⊗ₜ[k] ((↑t⁻¹ : H) ⊗ₜ[k] (↑t⁻¹ : H))) = ↑(t₁ * (t₂ * t₃))⁻¹ := by
    simp [t₁, t₂, t₃, ← map_inv]
  rw [hT, hT', twist_Φ, twist_Φ, ← Units.val_mul, ← Units.val_mul]
  exact congrArg Units.val h

/-- An algebra map given by `h ↦ t⁻¹ h t` is strict from the twist by the gauge transform of `J`
to the twist by `J`. -/
private theorem isHom_of_forall_eq_conj (hq : IsQuasiBialgebra q) {t : Hˣ} (J : (H ⊗[k] H)ˣ)
    {f : H →ₐ[k] H} (hf : ∀ h, f h = ↑t⁻¹ * AlgHom.id k H h * ↑t) :
    (q.twist (q.gaugeTwist t J)).IsHom (q.twist J) f := by
  have hf₂ (x : H ⊗[k] H) : map f f x = ((↑t⁻¹ : H) ⊗ₜ[k] (↑t⁻¹ : H)) * AlgHom.id k _ x *
      ((t : H) ⊗ₜ[k] (t : H)) := by
    rw [map_apply_of_forall_eq_mul_mul_left hf, map_apply_of_forall_eq_mul_mul_right _ hf, map_id]
    simp only [← mul_assoc, tmul_mul_tmul, mul_one, one_mul]
    simp only [mul_assoc, tmul_mul_tmul, mul_one, one_mul]
  have hf₃ (x : H ⊗[k] (H ⊗[k] H)) : map f (map f f) x =
      ((↑t⁻¹ : H) ⊗ₜ[k] ((↑t⁻¹ : H) ⊗ₜ[k] (↑t⁻¹ : H))) * x *
        ((t : H) ⊗ₜ[k] ((t : H) ⊗ₜ[k] (t : H))) := by
    rw [map_apply_of_forall_eq_mul_mul_left hf, map_apply_of_forall_eq_mul_mul_right _ hf₂, map_id]
    simp only [← mul_assoc, tmul_mul_tmul, mul_one, one_mul, AlgHom.id_apply]
    simp only [mul_assoc, tmul_mul_tmul, mul_one, one_mul]
  have ht₂ (x : H ⊗[k] H) : ((↑t⁻¹ : H) ⊗ₜ[k] (↑t⁻¹ : H)) * (((t : H) ⊗ₜ[k] (t : H)) * x) = x := by
    simp [← mul_assoc, ← Algebra.TensorProduct.one_def]
  have ht₃ (x : H ⊗[k] (H ⊗[k] H)) : ((↑t⁻¹ : H) ⊗ₜ[k] ((↑t⁻¹ : H) ⊗ₜ[k] (↑t⁻¹ : H))) *
      (((t : H) ⊗ₜ[k] ((t : H) ⊗ₜ[k] (t : H))) * x) = x := by
    simp [← mul_assoc, ← Algebra.TensorProduct.one_def]
  refine ⟨?_, ?_, ?_⟩
  · ext h
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf₂, hf]
    simp [mul_assoc, ht₂, ← Algebra.TensorProduct.one_def]
  · ext h
    have ht : q.counit ↑t⁻¹ * q.counit ↑t = 1 := by rw [← map_mul, t.inv_mul, map_one]
    rw [AlgHom.comp_apply, twist_counit, twist_counit, hf, map_mul, map_mul, mul_right_comm, ht,
      one_mul, AlgHom.id_apply]
  · rw [hf₃, hq.val_twist_gaugeTwist_Φ t J]
    simp [mul_assoc, ht₃, ← Algebra.TensorProduct.one_def]

/-- Conjugation `h ↦ t⁻¹ h t` is a strict isomorphism of quasi-bialgebra data from the twist by the
gauge transform of `J` to the twist by `J`. Neither `J` nor `t` has to be normalized. -/
theorem isHom_twist_gaugeTwist (hq : IsQuasiBialgebra q) (t : Hˣ) (J : (H ⊗[k] H)ˣ) :
    (q.twist (q.gaugeTwist t J)).IsHom (q.twist J)
      (MulSemiringAction.toAlgEquiv k H (ConjAct.toConjAct t⁻¹)).toAlgHom :=
  hq.isHom_of_forall_eq_conj J fun h => by simp [ConjAct.units_smul_def]

end IsQuasiBialgebra

end TauCeti
