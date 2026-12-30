/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom

import TauCeti.Algebra.Group.Units.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Normalized quasi-bialgebras

A coproduct can act on tensor products of modules even when its two iterates
differ by conjugation. The unit implementing that conjugation acts as the
associator from left to right parentheses. We use right-associated tensor
powers throughout, with the convention of Etingof, Gelaki, Nikshych and Ostrik,
*Tensor Categories*, Definition 5.12.5, and Kassel, *Quantum Groups*, §XV.1.

`QuasiData` separates the algebra maps and unit from the laws `IsQuasiBialgebra`.
Only the middle counit normalization is an axiom. The two outer normalizations
follow by applying a counit to the pentagon.

`QuasiData.IsHom` expresses strictness on existing algebra maps. The laws
descend along surjective strict morphisms, in particular along the canonical
isomorphism to `QuasiData.transport`. For trivial associators,
`IsQuasiBialgebra.toBialgebra` and `QuasiData.ofBialgebra` compare the
structures, and `AlgHom.isHom_ofBialgebra_iff` compares the morphisms.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

open Algebra.TensorProduct

/-- A coproduct, counit and invertible associator on a fixed algebra. -/
@[ext]
structure QuasiData (k H : Type*) [CommSemiring k] [Semiring H] [Algebra k H] where
  /-- The algebra map defining the tensor product action. -/
  comul : H →ₐ[k] H ⊗[k] H
  /-- The character defining the unit action. -/
  counit : H →ₐ[k] k
  /-- The associator, expressed with right parentheses. -/
  Φ : (H ⊗[k] (H ⊗[k] H))ˣ

variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H]

/-- The quasi-bialgebra laws with normalized unitors. In the pentagon the
last factor inserts a unit after the third leg. -/
structure IsQuasiBialgebra (q : QuasiData k H) : Prop where
  /-- The right iterate of the coproduct is conjugate to the left iterate. -/
  quasi_coassoc (h : H) :
    map (AlgHom.id k H) q.comul (q.comul h) =
      q.Φ * Algebra.TensorProduct.assoc k k k H H H
        (map q.comul (AlgHom.id k H) (q.comul h)) * ↑q.Φ⁻¹
  /-- Left counit law. -/
  counit_left : (map q.counit (AlgHom.id k H)).comp q.comul = includeRight
  /-- Right counit law. -/
  counit_right : (map (AlgHom.id k H) q.counit).comp q.comul = includeLeft
  /-- Applying the counit to the middle leg trivializes the associator. -/
  counit_middle_Φ : map (AlgHom.id k H) (map q.counit (AlgHom.id k H)) ↑q.Φ = 1
  /-- The two paths around the associativity pentagon coincide. -/
  pentagon :
    map (AlgHom.id k H) (map (AlgHom.id k H) q.comul) ↑q.Φ *
      Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H)
        (map q.comul (AlgHom.id k (H ⊗[k] H)) ↑q.Φ) =
    (includeRight : _ →ₐ[k] H ⊗[k] (H ⊗[k] (H ⊗[k] H))) ↑q.Φ *
      map (AlgHom.id k H) ((Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
        (map q.comul (AlgHom.id k H))) ↑q.Φ *
      map (AlgHom.id k H) (map (AlgHom.id k H)
        (includeLeft : H →ₐ[k] H ⊗[k] H)) ↑q.Φ

namespace IsQuasiBialgebra

variable {q : QuasiData k H}

variable {A : Type*} [Semiring A] [Algebra k A]

/-- Splitting the first leg by the coproduct and then applying the counit to the second factor
undoes the splitting, up to a unit of `k` in the middle. -/
theorem map_map_counit_comp_assoc_comp_map_comul (hq : IsQuasiBialgebra q) :
    (map (AlgHom.id k H) (map q.counit (AlgHom.id k A))).comp
      ((Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
        (map q.comul (AlgHom.id k A))) =
      map (AlgHom.id k H) (includeRight : A →ₐ[k] k ⊗[k] A) := by
  rw [AlgHom.map_map_comp_assoc_comp_map, hq.counit_right]
  refine Algebra.TensorProduct.ext' fun x y => ?_
  simp

private theorem split_left (hq : IsQuasiBialgebra q) :
    (map q.counit (AlgHom.id k (H ⊗[k] A))).comp
      ((Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
        (map q.comul (AlgHom.id k A))) =
      (includeRight : _ →ₐ[k] k ⊗[k] (H ⊗[k] A)) := by
  have e := q.comul.map_map_comp_assoc_comp_map q.counit (AlgHom.id k H) (AlgHom.id k A)
  rw [map_id, hq.counit_left] at e
  rw [e]
  refine Algebra.TensorProduct.ext' fun x y => ?_
  simp

/-- The first leg of the associator is counit-normalized. -/
theorem counit_left_Φ (hq : IsQuasiBialgebra q) :
    map q.counit (AlgHom.id k (H ⊗[k] H)) ↑q.Φ = 1 := by
  let i := AlgHom.id k H
  let j := AlgHom.id k (H ⊗[k] H)
  let p := map i (map q.counit j)
  let s := map i (includeRight : _ →ₐ[k] k ⊗[k] (H ⊗[k] H))
  have vanish (f : H →ₐ[k] H ⊗[k] H) :
      p (map i (map i f) ↑q.Φ) = 1 := by
    have e := congrArg (map i (map (AlgHom.id k k) f)) hq.counit_middle_Φ
    simp only [p, i, j, ← AlgHom.comp_apply, ← map_comp, AlgHom.id_comp, AlgHom.comp_id,
      map_one] at e ⊢
    exact e
  have mid : p.comp (map i ((Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
      (map q.comul i))) = s := by
    rw [← map_comp, AlgHom.id_comp, hq.split_left]
  -- After projection the two surviving coproduct terms are both s(Φ).
  have h := congrArg p hq.pentagon
  have first := DFunLike.congr_fun
    (hq.map_map_counit_comp_assoc_comp_map_comul (A := H ⊗[k] H)) ↑q.Φ
  have second := DFunLike.congr_fun mid ↑q.Φ
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, i, j, p] at first second vanish
  simp only [p, i, j, map_mul, vanish, one_mul, mul_one, first, second] at h
  have he := (q.Φ.isUnit.map s).mul_eq_right.mp h.symm
  have e := congrArg ((Algebra.TensorProduct.lid k _).toAlgHom.comp
    (map q.counit (AlgHom.id k (k ⊗[k] (H ⊗[k] H))))) he
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, includeRight_apply, map_tmul,
    AlgHom.id_apply, map_one, lid_tmul, one_smul] using e

/-- The last leg of the associator is counit-normalized. -/
theorem counit_right_Φ (hq : IsQuasiBialgebra q) :
    map (AlgHom.id k H) (map (AlgHom.id k H) q.counit) ↑q.Φ = 1 := by
  let i := AlgHom.id k H
  let c := map q.counit i
  let p := map i (map i c)
  let s := map i (map i (includeRight : H →ₐ[k] k ⊗[k] H))
  have first : p.comp (map i (map i q.comul)) = s := by
    simp only [p, i, c, s, ← map_comp, AlgHom.id_comp, hq.counit_left]
  have mid : p.comp (map i ((Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
      (map q.comul i))) = s := by
    rw [← map_comp, AlgHom.id_comp, hq.map_map_counit_comp_assoc_comp_map_comul]
  have vanish : p ((Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H))
      (map q.comul (AlgHom.id k (H ⊗[k] H)) ↑q.Φ)) = 1 := by
    have e := DFunLike.congr_fun (q.comul.map_map_comp_assoc_comp_map i i c) ↑q.Φ
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, i, map_id, AlgHom.id_comp] at e
    rw [e]
    have hn := congrArg (map q.comul (AlgHom.id k (k ⊗[k] H))) hq.counit_middle_Φ
    simp only [← AlgHom.comp_apply, ← map_comp, AlgHom.id_comp, AlgHom.comp_id, map_one] at hn
    rw [hn, map_one]
  -- After projection the two surviving coproduct terms are both s(Φ).
  have h := congrArg p hq.pentagon
  have a := DFunLike.congr_fun first ↑q.Φ
  have b := DFunLike.congr_fun mid ↑q.Φ
  simp only [AlgHom.comp_apply, i, p, c] at a b vanish
  simp only [p, i, c, map_mul, vanish, a, b, includeRight_apply, map_tmul,
    hq.counit_middle_Φ, AlgHom.id_apply, ← Algebra.TensorProduct.one_def, mul_one, one_mul] at h
  have he := (q.Φ.isUnit.map s).mul_eq_left.mp h.symm
  let r := (Algebra.TensorProduct.rid k k k).toAlgHom.comp (map (AlgHom.id k k) q.counit)
  have retract : r.comp ((map q.counit (AlgHom.id k H)).comp
      (includeLeft : H →ₐ[k] H ⊗[k] H)) = q.counit := by
    ext x
    simp [r]
  have e := congrArg (map i (map i r)) he
  simp only [← AlgHom.comp_apply, ← map_comp, AlgHom.id_comp, map_one, i, retract] at e
  exact e

/-- A trivial associator makes the coproduct coassociative. -/
theorem coassoc (hq : IsQuasiBialgebra q) (hΦ : q.Φ = 1) :
    (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
      ((map q.comul (AlgHom.id k H)).comp q.comul) =
    (map (AlgHom.id k H) q.comul).comp q.comul := by
  ext x
  simpa [hΦ] using (hq.quasi_coassoc x).symm

/-- Recover the ordinary bialgebra on the original algebra when the associator is one. -/
abbrev toBialgebra (hq : IsQuasiBialgebra q) (hΦ : q.Φ = 1) : Bialgebra k H :=
  Bialgebra.ofAlgHom q.comul q.counit (hq.coassoc hΦ)
    (hq.counit_left.trans (by ext; simp)) (hq.counit_right.trans (by ext; simp))

end IsQuasiBialgebra

namespace QuasiData

section
variable (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]

/-- View an ordinary bialgebra as quasi-bialgebra data with trivial associator. -/
def ofBialgebra : QuasiData k H where
  comul := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  Φ := 1

@[simp] theorem ofBialgebra_comul : (ofBialgebra k H).comul = Bialgebra.comulAlgHom k H := (rfl)

@[simp] theorem ofBialgebra_counit : (ofBialgebra k H).counit = Bialgebra.counitAlgHom k H := (rfl)

@[simp] theorem ofBialgebra_Φ : (ofBialgebra k H).Φ = 1 := (rfl)

/-- The normalized quasi-bialgebra laws specialize to the ordinary bialgebra laws. -/
@[simp] theorem isQuasiBialgebra_ofBialgebra : IsQuasiBialgebra (ofBialgebra k H) where
  quasi_coassoc h := by
    simp only [ofBialgebra_Φ, inv_one, Units.val_one, one_mul, mul_one, ofBialgebra_comul]
    rw [← AlgHom.lTensor_toLinearMap_apply, ← AlgHom.rTensor_toLinearMap_apply,
      ← AlgHom.toLinearMap_apply, Bialgebra.toLinearMap_comulAlgHom,
      ← AlgEquiv.coe_toLinearEquiv, assoc_toLinearEquiv]
    exact (Coalgebra.coassoc_apply (R := k) h).symm
  counit_left := by
    ext x
    rw [AlgHom.comp_apply, includeRight_apply, ofBialgebra_counit, ofBialgebra_comul,
      ← AlgHom.rTensor_toLinearMap_apply, ← AlgHom.toLinearMap_apply,
      Bialgebra.toLinearMap_comulAlgHom, Bialgebra.toLinearMap_counitAlgHom]
    exact Coalgebra.rTensor_counit_comul x
  counit_right := by
    ext x
    rw [AlgHom.comp_apply, includeLeft_apply, ofBialgebra_counit, ofBialgebra_comul,
      ← AlgHom.lTensor_toLinearMap_apply, ← AlgHom.toLinearMap_apply,
      Bialgebra.toLinearMap_comulAlgHom, Bialgebra.toLinearMap_counitAlgHom]
    exact Coalgebra.lTensor_counit_comul x
  counit_middle_Φ := by simp
  pentagon := by simp [← Algebra.TensorProduct.one_def]

/-- Reconstructing an ordinary bialgebra from its quasi-data recovers the original instance. -/
@[simp] theorem toBialgebra_ofBialgebra :
    (isQuasiBialgebra_ofBialgebra k H).toBialgebra (ofBialgebra_Φ k H) =
      (inferInstance : Bialgebra k H) := by
  -- Bialgebra.ofAlgHom retains the algebra, coproduct and counit definitionally.
  rfl

end

/-- Passing through the ordinary bialgebra recovers all three pieces of data. -/
@[simp] theorem ofBialgebra_toBialgebra {q : QuasiData k H} (hq : IsQuasiBialgebra q)
    (hΦ : q.Φ = 1) :
    letI := hq.toBialgebra hΦ
    ofBialgebra k H = q := by
  let := hq.toBialgebra hΦ
  -- Bialgebra.ofAlgHom retains both supplied algebra maps definitionally.
  exact QuasiData.ext rfl rfl hΦ.symm

variable {K L : Type*} [Semiring K] [Algebra k K] [Semiring L] [Algebra k L]

/-- A strict morphism preserves both structure maps and the specified associator.
An isomorphism is an algebra equivalence whose forward map satisfies these conditions. -/
structure IsHom (q : QuasiData k H) (r : QuasiData k K) (f : H →ₐ[k] K) : Prop where
  /-- Compatibility with the coproduct. -/
  map_comp_comul : (map f f).comp q.comul = r.comul.comp f
  /-- Compatibility with the counit. -/
  counit_comp : r.counit.comp f = q.counit
  /-- Applying the map to all three legs preserves the associator. -/
  map_Φ : map f (map f f) ↑q.Φ = ↑r.Φ

namespace IsHom

variable {q : QuasiData k H} {r : QuasiData k K} {s : QuasiData k L}
  {f : H →ₐ[k] K} {g : K →ₐ[k] L}

/-- Identity strict morphism. -/
@[simp] theorem id (q : QuasiData k H) : q.IsHom q (AlgHom.id k H) where
  map_comp_comul := by simp [map_id]
  counit_comp := AlgHom.comp_id _
  map_Φ := by simp [map_id]

/-- Strict morphisms compose as algebra maps. -/
theorem comp (hg : r.IsHom s g) (hf : q.IsHom r f) : q.IsHom s (g.comp f) where
  map_comp_comul := by
    rw [map_comp, AlgHom.comp_assoc, hf.map_comp_comul, ← AlgHom.comp_assoc,
      hg.map_comp_comul, AlgHom.comp_assoc]
  counit_comp := by rw [← AlgHom.comp_assoc, hg.counit_comp, hf.counit_comp]
  map_Φ := by rw [map_comp g f g f, map_comp, AlgHom.comp_apply, hf.map_Φ, hg.map_Φ]

/-- The inverse of a strict isomorphism is strict. -/
theorem symm {e : H ≃ₐ[k] K} (he : q.IsHom r e.toAlgHom) : r.IsHom q e.symm.toAlgHom where
  map_comp_comul := by
    have h := congrArg (fun u => (map e.symm.toAlgHom e.symm.toAlgHom).comp
      (u.comp e.symm.toAlgHom)) he.map_comp_comul
    simp only [AlgHom.comp_assoc, e.comp_symm, AlgHom.comp_id] at h
    simpa only [← AlgHom.comp_assoc, ← map_comp, e.symm_comp, map_id,
      AlgHom.id_comp] using h.symm
  counit_comp := by rw [← he.counit_comp, AlgHom.comp_assoc, e.comp_symm, AlgHom.comp_id]
  map_Φ := by
    rw [← he.map_Φ, ← AlgHom.comp_apply]
    simp only [← map_comp, e.symm_comp, map_id, AlgHom.id_apply]

/-- A strict morphism preserves the inverse associator as well. -/
theorem map_inv_Φ (hf : q.IsHom r f) : map f (map f f) ↑q.Φ⁻¹ = ↑r.Φ⁻¹ := by
  simpa only [zpow_neg_one] using Units.map_val_zpow hf.map_Φ (-1)

end IsHom

section
variable {k H K : Type*} [CommSemiring k] [Semiring H] [Semiring K]
  [Bialgebra k H] [Bialgebra k K]

/-- Between ordinary bialgebras strict morphisms are exactly bialgebra maps. -/
theorem _root_.AlgHom.isHom_ofBialgebra_iff (f : H →ₐ[k] K) :
    (ofBialgebra k H).IsHom (ofBialgebra k K) f ↔ ∃ g : H →ₐc[k] K, g.toAlgHom = f := by
  constructor
  · intro hf
    have hc := hf.counit_comp
    have hm := hf.map_comp_comul
    simp only [ofBialgebra_counit, ofBialgebra_comul] at hc hm
    exact ⟨BialgHom.ofAlgHom f hc hm, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨by simp, by simp, by simp⟩

end

namespace IsHom

variable {q : QuasiData k H} {r : QuasiData k K} {f : H →ₐ[k] K}
  {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]

/-- A strict morphism commutes with splitting the first leg by the coproduct, including
reassociation. The remaining legs can carry any algebra map. -/
theorem map_map_comp_assoc_comp_map_comul (hf : q.IsHom r f) (g : A →ₐ[k] B) :
    (map f (map f g)).comp ((Algebra.TensorProduct.assoc k k k H H A).toAlgHom.comp
      (map q.comul (AlgHom.id k A))) =
    ((Algebra.TensorProduct.assoc k k k K K B).toAlgHom.comp
      (map r.comul (AlgHom.id k B))).comp (map f g) := by
  rw [AlgHom.map_map_comp_assoc_comp_map, hf.map_comp_comul, AlgHom.comp_assoc,
    ← map_comp, AlgHom.id_comp]

private theorem quasi_coassoc (hf : q.IsHom r f) (hq : IsQuasiBialgebra q) (x : H) :
    map (AlgHom.id k K) r.comul (r.comul (f x)) =
      r.Φ * Algebra.TensorProduct.assoc k k k K K K
        (map r.comul (AlgHom.id k K) (r.comul (f x))) * ↑r.Φ⁻¹ := by
  have a := AlgHom.congr_fun (map_comp_map_of_comp_eq_right f hf.map_comp_comul) (q.comul x)
  have b := AlgHom.congr_fun (hf.map_map_comp_assoc_comp_map_comul f) (q.comul x)
  have c := AlgHom.congr_fun hf.map_comp_comul x
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at a b c
  rw [← c, a, hq.quasi_coassoc]
  simp only [map_mul, hf.map_Φ, hf.map_inv_Φ, b]

/-- The normalized laws descend along any surjective strict morphism. -/
theorem isQuasiBialgebra (hf : q.IsHom r f) (hs : Function.Surjective f)
    (hq : IsQuasiBialgebra q) : IsQuasiBialgebra r where
  quasi_coassoc y := by
    obtain ⟨x, rfl⟩ := hs y
    exact hf.quasi_coassoc hq x
  counit_left := by
    apply (AlgHom.cancel_right hs).mp
    have hc : (AlgHom.id k k).comp q.counit = r.counit.comp f := hf.counit_comp.symm
    rw [AlgHom.comp_assoc, ← hf.map_comp_comul, ← AlgHom.comp_assoc,
      map_comp_map_of_comp_eq_left f hc, AlgHom.comp_assoc, hq.counit_left,
      map_comp_includeRight]
  counit_right := by
    apply (AlgHom.cancel_right hs).mp
    have hc : (AlgHom.id k k).comp q.counit = r.counit.comp f := hf.counit_comp.symm
    rw [AlgHom.comp_assoc, ← hf.map_comp_comul, ← AlgHom.comp_assoc,
      map_comp_map_of_comp_eq_right f hc, AlgHom.comp_assoc, hq.counit_right,
      map_comp_includeLeft]
  counit_middle_Φ := by
    rw [← hf.map_Φ]
    have e := congrArg (map f (map (AlgHom.id k k) f)) hq.counit_middle_Φ
    simp only [← AlgHom.comp_apply, ← map_comp, AlgHom.id_comp, AlgHom.comp_id,
      hf.counit_comp, map_one] at e ⊢
    exact e
  pentagon := by
    -- Transport each of the five factors along the fourth tensor power.
    have last := map_comp_map_of_comp_eq_right f
      (map_comp_map_of_comp_eq_right f hf.map_comp_comul).symm
    have first := hf.map_map_comp_assoc_comp_map_comul (map f f)
    have middle := map_comp_map_of_comp_eq_right f (hf.map_map_comp_assoc_comp_map_comul f)
    have left := map_comp_includeRight f (map f (map f f))
    have right := map_comp_map_of_comp_eq_right f
      (map_comp_map_of_comp_eq_right f (map_comp_includeLeft f f)).symm
    have a := AlgHom.congr_fun last.symm ↑q.Φ
    have b := AlgHom.congr_fun first ↑q.Φ
    have c := AlgHom.congr_fun middle.symm ↑q.Φ
    have d := AlgHom.congr_fun left ↑q.Φ
    have e := AlgHom.congr_fun right.symm ↑q.Φ
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hf.map_Φ] at a b c d e
    have h := congrArg (map f (map f (map f f))) hq.pentagon
    simpa only [map_mul, a, b, c, d, e] using h

end IsHom

/-- Transport the algebra maps and the associator along an algebra equivalence. -/
def transport (q : QuasiData k H) (e : H ≃ₐ[k] K) : QuasiData k K where
  comul := (map e.toAlgHom e.toAlgHom).comp (q.comul.comp e.symm.toAlgHom)
  counit := q.counit.comp e.symm.toAlgHom
  Φ := Units.map (map e.toAlgHom (map e.toAlgHom e.toAlgHom)).toMonoidHom q.Φ

variable (q : QuasiData k H) (e : H ≃ₐ[k] K)

@[simp] theorem transport_comul : (q.transport e).comul =
    (map e.toAlgHom e.toAlgHom).comp (q.comul.comp e.symm.toAlgHom) := (rfl)

@[simp] theorem transport_counit :
    (q.transport e).counit = q.counit.comp e.symm.toAlgHom := (rfl)

@[simp] theorem transport_Φ : (q.transport e).Φ =
    Units.map (map e.toAlgHom (map e.toAlgHom e.toAlgHom)).toMonoidHom q.Φ := (rfl)

/-- Transport makes the given equivalence a strict isomorphism. -/
@[simp] theorem isHom_transport : q.IsHom (q.transport e) e.toAlgHom where
  map_comp_comul := by simp [AlgHom.comp_assoc]
  counit_comp := by simp [AlgHom.comp_assoc]
  map_Φ := by simp

/-- Transport is uniquely characterized by strictness of the equivalence. -/
theorem transport_eq_iff {r : QuasiData k K} :
    q.transport e = r ↔ q.IsHom r e.toAlgHom := by
  constructor
  · rintro rfl
    exact q.isHom_transport e
  · intro h
    refine QuasiData.ext ?_ ?_ ?_
    · rw [transport_comul, ← AlgHom.comp_assoc, h.map_comp_comul, AlgHom.comp_assoc,
        e.comp_symm, AlgHom.comp_id]
    · rw [transport_counit, ← h.counit_comp, AlgHom.comp_assoc, e.comp_symm, AlgHom.comp_id]
    · rw [transport_Φ]
      exact Units.map_eq_of_val_eq (g := map e.toAlgHom (map e.toAlgHom e.toAlgHom)) h.map_Φ

@[simp] theorem transport_refl : q.transport AlgEquiv.refl = q :=
  (q.transport_eq_iff _).mpr (IsHom.id q)

/-- Successive transports agree with transport along the composite equivalence. -/
theorem transport_trans (d : K ≃ₐ[k] L) :
    q.transport (e.trans d) = (q.transport e).transport d :=
  (q.transport_eq_iff _).mpr (((q.transport e).isHom_transport d).comp (q.isHom_transport e))

@[simp] theorem transport_transport_symm : (q.transport e).transport e.symm = q :=
  ((q.transport e).transport_eq_iff _).mpr (q.isHom_transport e).symm

@[simp] theorem transport_symm_transport (r : QuasiData k K) (e : H ≃ₐ[k] K) :
    (r.transport e.symm).transport e = r := by
  simpa only [AlgEquiv.symm_symm] using r.transport_transport_symm e.symm

/-- The normalized quasi-bialgebra laws are invariant under transport. -/
@[simp] theorem isQuasiBialgebra_transport_iff :
    IsQuasiBialgebra (q.transport e) ↔ IsQuasiBialgebra q :=
  ⟨(q.isHom_transport e).symm.isQuasiBialgebra e.symm.surjective,
    (q.isHom_transport e).isQuasiBialgebra e.surjective⟩

end QuasiData

end TauCeti
