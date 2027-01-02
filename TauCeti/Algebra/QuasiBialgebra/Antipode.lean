/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Basic
public import TauCeti.Algebra.QuasiBialgebra.Basic
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Quasi-antipodes

A quasi-antipode supplies the action on a dual module and the two elements used
in evaluation and coevaluation. The four identities are tensor contractions,
so they require neither a choice of decomposition nor invertibility of either
element. We keep the laws on the coproduct and associator separate.

`QuasiAntipode.transport` carries all four laws across an algebra equivalence
and respects identities, composition and inverses.
`QuasiAntipode.changeBy` changes the dual action by conjugation and commutes
with transport. The mixed dual triangle recovers its parameter. For a trivial
associator the two elements are mutual inverses and normalization is invariant
under unit changes. If the data also satisfy `IsQuasiBialgebra`, normalization
gives an ordinary Hopf algebra. `QuasiAntipode.ofHopfAlgebra_toHopfAlgebra`
recovers the normalization, which is independent of the chosen quasi-antipode
by `QuasiAntipode.normalize_eq`. Then `QuasiAntipode.existsUnique_changeBy`
gives a unique unit relating any two quasi-antipodes. On ordinary Hopf algebra data,
`QuasiAntipode.toHopfAlgebra_ofBialgebra` recovers the original Hopf algebra and
`QuasiAntipode.existsUnique_changeBy_ofHopfAlgebra` classifies the quasi-antipodes
on an ordinary Hopf algebra by its units.

We follow Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, Definition
5.13.2, equations (5.27)–(5.28) and Exercise 5.13.4, and Kassel, *Quantum Groups*,
§XV.5. The associator acts from left to right parentheses.
-/

public noncomputable section

open scoped TensorProduct
open MulOpposite

variable {k H K : Type*} [CommSemiring k] [Semiring H] [Algebra k H]
  [Semiring K] [Algebra k K]

namespace AlgHom

variable (S T : H →ₐ[k] Hᵐᵒᵖ) (α β : H)

/-- Evaluation contraction, also used to transform the evaluation element under twists. -/
def evalContract : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map
    ((opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap) (LinearMap.mulLeft k α)

/-- Coevaluation contraction, also used on the inverse twist. -/
def coevalContract : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k β)
    ((opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)

@[simp] theorem evalContract_tmul (x y : H) :
    evalContract S α (x ⊗ₜ[k] y) = (S x).unop * (α * y) := by
  simp [evalContract]

@[simp] theorem coevalContract_tmul (x y : H) :
    coevalContract S β (x ⊗ₜ[k] y) = x * β * (S y).unop := by
  simp [coevalContract]

/-- Contraction of the associator for the triangle on the original module. -/
def triangle : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k β) (evalContract S α)

/-- Contraction of the inverse associator. Allowing different antipodes on
the outside legs compares two dual structures. -/
def dualTriangle : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
  evalContract S α ∘ₗ (coevalContract T β).lTensor H

@[simp] theorem triangle_tmul (x y z : H) :
    triangle S α β (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = x * β * ((S y).unop * (α * z)) := by
  simp [triangle]

@[simp] theorem dualTriangle_tmul (x y z : H) :
    dualTriangle S T α β (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      (S x).unop * (α * (y * β * (T z).unop)) := by
  simp [dualTriangle]

/-- At evaluation element one the left contraction is ordinary antipode multiplication. -/
theorem evalContract_one :
    evalContract S 1 = LinearMap.mul' k H ∘ₗ
      ((opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap).rTensor H := by
  ext x y
  simp

/-- At coevaluation element one the right contraction is ordinary antipode multiplication. -/
theorem coevalContract_one :
    coevalContract S 1 = LinearMap.mul' k H ∘ₗ
      ((opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap).lTensor H := by
  ext x y
  simp

end AlgHom

namespace TauCeti

open AlgHom (evalContract coevalContract triangle dualTriangle evalContract_one coevalContract_one)

/-- A quasi-antipode on fixed quasi-bialgebra data. Bijectivity of the
antihomomorphism is a separate condition. -/
@[ext]
structure QuasiAntipode (q : QuasiData k H) where
  /-- The antihomomorphism defining the dual action. -/
  S : H →ₐ[k] Hᵐᵒᵖ
  /-- Evaluation element. -/
  α : H
  /-- Coevaluation element. -/
  β : H
  /-- Equivariance of evaluation. -/
  eval_comul (h : H) : evalContract S α (q.comul h) = q.counit h • α
  /-- Equivariance of coevaluation. -/
  coeval_comul (h : H) : coevalContract S β (q.comul h) = q.counit h • β
  /-- Triangle on the module. -/
  triangle_Φ : triangle S α β ↑q.Φ = 1
  /-- Triangle on its dual. -/
  dualTriangle_inv_Φ : dualTriangle S S α β ↑q.Φ⁻¹ = 1

namespace QuasiAntipode

-- Contract before simplifying the projections of a changed, transported or normalized antipode.
attribute [simp↓] eval_comul coeval_comul triangle_Φ dualTriangle_inv_Φ

variable {q : QuasiData k H} (a : QuasiAntipode q) (t u : Hˣ)

private def conjugate : H →ₐ[k] Hᵐᵒᵖ :=
  (AlgEquiv.op (MulSemiringAction.toAlgEquiv k H (ConjAct.toConjAct t))).toAlgHom.comp a.S

private theorem unop_conjugate (x : H) :
    (a.conjugate t x).unop = t * (a.S x).unop * ↑t⁻¹ := by
  simp [conjugate, ConjAct.units_smul_def]

/-- Change the dual structure by a unit acting on the module. -/
def changeBy : QuasiAntipode q where
  S := a.conjugate t
  α := t * a.α
  β := a.β * ↑t⁻¹
  eval_comul h := by
    have e : evalContract (a.conjugate t) (t * a.α) =
        LinearMap.mulLeft k (t : H) ∘ₗ evalContract a.S a.α := by
      ext x y
      simp [unop_conjugate, mul_assoc]
    rw [e, LinearMap.comp_apply, a.eval_comul, map_smul, LinearMap.mulLeft_apply]
  coeval_comul h := by
    have e : coevalContract (a.conjugate t) (a.β * ↑t⁻¹) =
        LinearMap.mulRight k (↑t⁻¹ : H) ∘ₗ coevalContract a.S a.β := by
      ext x y
      simp [unop_conjugate, mul_assoc]
    rw [e, LinearMap.comp_apply, a.coeval_comul, map_smul, LinearMap.mulRight_apply]
  triangle_Φ := by
    have e : triangle (a.conjugate t) (t * a.α) (a.β * ↑t⁻¹) = triangle a.S a.α a.β := by
      ext x y z
      simp [unop_conjugate, mul_assoc]
    rw [e, a.triangle_Φ]
  dualTriangle_inv_Φ := by
    have e : dualTriangle (a.conjugate t) (a.conjugate t) (t * a.α) (a.β * ↑t⁻¹) =
        LinearMap.mulLeft k (t : H) ∘ₗ LinearMap.mulRight k (↑t⁻¹ : H) ∘ₗ
          dualTriangle a.S a.S a.α a.β := by
      ext x y z
      simp [unop_conjugate, mul_assoc]
    simp [e]

@[simp] theorem changeBy_S_apply (x : H) :
    (a.changeBy t).S x = op (t * (a.S x).unop * ↑t⁻¹) :=
  unop_injective (a.unop_conjugate t x)

@[simp] theorem changeBy_α : (a.changeBy t).α = t * a.α := (rfl)

@[simp] theorem changeBy_β : (a.changeBy t).β = a.β * ↑t⁻¹ := (rfl)

@[simp] theorem changeBy_one : a.changeBy 1 = a := by
  ext <;> simp

/-- The later change multiplies the earlier parameter on the left. -/
theorem changeBy_mul : a.changeBy (u * t) = (a.changeBy t).changeBy u := by
  ext <;> simp [mul_assoc]

/-- The mixed dual triangle recovers the change of quasi-antipode. -/
@[simp↓] theorem dualTriangle_changeBy :
    dualTriangle (a.changeBy t).S a.S (a.changeBy t).α a.β ↑q.Φ⁻¹ = t := by
  have e : dualTriangle (a.changeBy t).S a.S (a.changeBy t).α a.β =
      LinearMap.mulLeft k (t : H) ∘ₗ dualTriangle a.S a.S a.α a.β := by
    ext x y z
    simp [mul_assoc]
  rw [e]
  simp

/-- A change between fixed quasi-antipodes has a unique parameter. -/
theorem changeBy_injective : Function.Injective a.changeBy := by
  intro t u h
  apply Units.ext
  rw [← a.dualTriangle_changeBy t, h, a.dualTriangle_changeBy]

@[simp] theorem changeBy_inj : a.changeBy t = a.changeBy u ↔ t = u :=
  a.changeBy_injective.eq_iff

@[simp] theorem changeBy_changeBy_inv : (a.changeBy t).changeBy t⁻¹ = a := by
  rw [← changeBy_mul, inv_mul_cancel, changeBy_one]

@[simp] theorem changeBy_inv_changeBy : (a.changeBy t⁻¹).changeBy t = a := by
  rw [← changeBy_mul, mul_inv_cancel, changeBy_one]

open Algebra.TensorProduct

variable (e : H ≃ₐ[k] K)

private def transportS : K →ₐ[k] Kᵐᵒᵖ :=
  (AlgEquiv.op e).toAlgHom.comp (a.S.comp e.symm.toAlgHom)

private theorem transportS_apply (x : K) :
    a.transportS e x = op (e (a.S (e.symm x)).unop) := by
  simp [transportS]

/-- Transport along an algebra equivalence, together with the underlying
coproduct, counit and associator. -/
def transport : QuasiAntipode (q.transport e) where
  S := a.transportS e
  α := e a.α
  β := e a.β
  eval_comul h := by
    have E : evalContract (a.transportS e) (e a.α) ∘ₗ
        (map e.toAlgHom e.toAlgHom).toLinearMap = e.toLinearMap ∘ₗ evalContract a.S a.α := by
      ext x y
      simp [transportS_apply]
    simpa [-toLinearMap_map, AlgHom.toLinearMap_apply] using
      LinearMap.congr_fun E (q.comul (e.symm h))
  coeval_comul h := by
    have E : coevalContract (a.transportS e) (e a.β) ∘ₗ
        (map e.toAlgHom e.toAlgHom).toLinearMap = e.toLinearMap ∘ₗ coevalContract a.S a.β := by
      ext x y
      simp [transportS_apply]
    simpa [-toLinearMap_map, AlgHom.toLinearMap_apply] using
      LinearMap.congr_fun E (q.comul (e.symm h))
  triangle_Φ := by
    have E : triangle (a.transportS e) (e a.α) (e a.β) ∘ₗ
        (map e.toAlgHom (map e.toAlgHom e.toAlgHom)).toLinearMap =
        e.toLinearMap ∘ₗ triangle a.S a.α a.β := by
      ext x y z
      simp [transportS_apply]
    simpa [-toLinearMap_map, AlgHom.toLinearMap_apply] using
      LinearMap.congr_fun E ↑q.Φ
  dualTriangle_inv_Φ := by
    have E : dualTriangle (a.transportS e) (a.transportS e) (e a.α) (e a.β) ∘ₗ
        (map e.toAlgHom (map e.toAlgHom e.toAlgHom)).toLinearMap =
        e.toLinearMap ∘ₗ dualTriangle a.S a.S a.α a.β := by
      ext x y z
      simp [transportS_apply]
    simpa [-toLinearMap_map, AlgHom.toLinearMap_apply] using
      LinearMap.congr_fun E ↑q.Φ⁻¹

@[simp] theorem transport_S_apply (x : K) :
    (a.transport e).S x = op (e (a.S (e.symm x)).unop) :=
  a.transportS_apply e x

@[simp] theorem transport_α : (a.transport e).α = e a.α := (rfl)

@[simp] theorem transport_β : (a.transport e).β = e a.β := (rfl)

/-- Transport carries a unit change to the change by the image of the unit. -/
theorem transport_changeBy :
    (a.changeBy t).transport e = (a.transport e).changeBy (Units.map e.toAlgHom.toMonoidHom t) := by
  ext <;> simp

/-- Quasi-antipodes over equal data agree after casting if their three components agree. -/
theorem ext_of_eq {r : QuasiData k H} {a : QuasiAntipode q} {b : QuasiAntipode r}
    (h : q = r) (hS : a.S = b.S) (hα : a.α = b.α) (hβ : a.β = b.β) :
    (h ▸ a : QuasiAntipode r) = b := by
  subst r
  exact QuasiAntipode.ext hS hα hβ

@[simp] theorem transport_refl :
    (q.transport_refl ▸ a.transport AlgEquiv.refl : QuasiAntipode q) = a := by
  refine ext_of_eq _ ?_ (by simp) (by simp)
  ext x
  simp

/-- Transport along a composite agrees with the two successive transports. -/
theorem transport_trans {L : Type*} [Semiring L] [Algebra k L] (d : K ≃ₐ[k] L) :
    (q.transport_trans e d ▸ a.transport (e.trans d) :
      QuasiAntipode ((q.transport e).transport d)) = (a.transport e).transport d := by
  refine ext_of_eq _ ?_ (by simp) (by simp)
  ext x
  simp

@[simp] theorem transport_transport_symm :
    (q.transport_transport_symm e ▸ (a.transport e).transport e.symm : QuasiAntipode q) = a := by
  refine ext_of_eq _ ?_ (by simp) (by simp)
  ext x
  simp

@[simp] theorem transport_symm_transport {r : QuasiData k K} (b : QuasiAntipode r)
    (e : H ≃ₐ[k] K) :
    (r.transport_symm_transport e ▸ (b.transport e.symm).transport e : QuasiAntipode r) = b := by
  simpa only [AlgEquiv.symm_symm] using b.transport_transport_symm e.symm

/-- When the associator is trivial, evaluation and coevaluation are inverse units. -/
def evalUnit (hΦ : q.Φ = 1) : Hˣ where
  val := a.α
  inv := a.β
  val_inv := by
    simpa [hΦ, Algebra.TensorProduct.one_def, -dualTriangle_inv_Φ] using a.dualTriangle_inv_Φ
  inv_val := by
    simpa [hΦ, Algebra.TensorProduct.one_def, -triangle_Φ] using a.triangle_Φ

@[simp] theorem val_evalUnit (hΦ : q.Φ = 1) : (a.evalUnit hΦ : H) = a.α := (rfl)

@[simp] theorem val_inv_evalUnit (hΦ : q.Φ = 1) : (↑(a.evalUnit hΦ)⁻¹ : H) = a.β := (rfl)

/-- A unit change multiplies the evaluation unit on the left. -/
@[simp] theorem evalUnit_changeBy (hΦ : q.Φ = 1) :
    (a.changeBy t).evalUnit hΦ = t * a.evalUnit hΦ := by
  apply Units.ext
  simp

/-- Normalize a quasi-antipode when the associator is trivial. -/
def normalize (hΦ : q.Φ = 1) : QuasiAntipode q := a.changeBy (a.evalUnit hΦ)⁻¹

/-- Changing a quasi-antipode by a unit leaves its normalization unchanged. -/
@[simp] theorem normalize_changeBy (hΦ : q.Φ = 1) :
    (a.changeBy t).normalize hΦ = a.normalize hΦ := by
  simp only [normalize, evalUnit_changeBy, ← changeBy_mul, mul_inv_rev, inv_mul_cancel_right]

@[simp] theorem normalize_S_apply (hΦ : q.Φ = 1) (x : H) :
    (a.normalize hΦ).S x = op (a.β * (a.S x).unop * a.α) := by
  simp [normalize]

@[simp] theorem normalize_α (hΦ : q.Φ = 1) : (a.normalize hΦ).α = 1 := by
  rw [normalize, changeBy_α, ← a.val_evalUnit hΦ, Units.inv_mul]

@[simp] theorem normalize_β (hΦ : q.Φ = 1) : (a.normalize hΦ).β = 1 := by
  rw [normalize, changeBy_β, inv_inv, ← a.val_inv_evalUnit hΦ, Units.inv_mul]

@[simp↓] theorem changeBy_evalUnit_normalize (hΦ : q.Φ = 1) :
    (a.normalize hΦ).changeBy (a.evalUnit hΦ) = a := by
  rw [normalize, changeBy_inv_changeBy]

/-- When the data satisfy `IsQuasiBialgebra` and the associator is trivial, normalizing the
quasi-antipode gives an ordinary Hopf algebra. Its antipode is the original conjugated by β. -/
abbrev toHopfAlgebra (hq : IsQuasiBialgebra q) (hΦ : q.Φ = 1) : HopfAlgebra k H where
  toBialgebra := hq.toBialgebra hΦ
  antipode := (opLinearEquiv k).symm.toLinearMap ∘ₗ (a.normalize hΦ).S.toLinearMap
  mul_antipode_rTensor_comul := by
    ext x
    -- The coalgebra projections of toBialgebra reduce to the original algebra maps.
    simpa only [normalize_α, evalContract_one, LinearMap.comp_apply, Algebra.smul_def,
      mul_one, Algebra.linearMap_apply] using! (a.normalize hΦ).eval_comul x
  mul_antipode_lTensor_comul := by
    ext x
    simpa only [normalize_β, coevalContract_one, LinearMap.comp_apply, Algebra.smul_def,
      mul_one, Algebra.linearMap_apply] using! (a.normalize hΦ).coeval_comul x

@[simp] theorem toHopfAlgebra_antipode_apply (hq : IsQuasiBialgebra q) (hΦ : q.Φ = 1) (x : H) :
    @HopfAlgebra.antipode k H _ _ (a.toHopfAlgebra hq hΦ).toHopfAlgebraStruct x =
      a.β * (a.S x).unop * a.α :=
  congrArg unop (a.normalize_S_apply hΦ x)

/-- On a quasi-bialgebra with trivial associator all quasi-antipodes normalize to the same one. -/
theorem normalize_eq (b : QuasiAntipode q) (hq : IsQuasiBialgebra q) (hΦ : q.Φ = 1) :
    a.normalize hΦ = b.normalize hΦ := by
  have h : a.toHopfAlgebra hq hΦ = b.toHopfAlgebra hq hΦ :=
    HopfAlgebra.toBialgebra_injective rfl
  ext x
  · have hx := congrArg (fun p : HopfAlgebra k H =>
      @HopfAlgebra.antipode k H _ _ p.toHopfAlgebraStruct x) h
    simpa using congrArg op hx
  · simp
  · simp

/-- For a trivial associator the ratio of evaluation units gives the change from `a` to `b`. -/
theorem changeBy_evalUnit_mul_inv (b : QuasiAntipode q) (hq : IsQuasiBialgebra q)
    (hΦ : q.Φ = 1) : a.changeBy (b.evalUnit hΦ * (a.evalUnit hΦ)⁻¹) = b := by
  rw [changeBy_mul, ← normalize, a.normalize_eq b hq hΦ, changeBy_evalUnit_normalize]

/-- Any two quasi-antipodes on a quasi-bialgebra with trivial associator differ by a unique unit. -/
theorem existsUnique_changeBy (b : QuasiAntipode q) (hq : IsQuasiBialgebra q) (hΦ : q.Φ = 1) :
    ∃! t : Hˣ, a.changeBy t = b := by
  have h := a.changeBy_evalUnit_mul_inv b hq hΦ
  exact ⟨_, h, fun _ hu => a.changeBy_injective (hu.trans h.symm)⟩

section Ordinary

open HopfAlgebra

variable (k H : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- The ordinary antipode with both distinguished elements equal to one. -/
def ofHopfAlgebra : QuasiAntipode (QuasiData.ofBialgebra k H) where
  S := antipodeAlgHomOp k H
  α := 1
  β := 1
  eval_comul h := by
    rw [evalContract_one, QuasiData.ofBialgebra_comul, QuasiData.ofBialgebra_counit]
    -- The opposite-valued antipode postcomposed with unop is the linear antipode.
    simpa only [LinearMap.comp_apply, Algebra.smul_def, mul_one] using!
      mul_antipode_rTensor_comul_apply (R := k) h
  coeval_comul h := by
    rw [coevalContract_one, QuasiData.ofBialgebra_comul, QuasiData.ofBialgebra_counit]
    simpa only [LinearMap.comp_apply, Algebra.smul_def, mul_one] using!
      mul_antipode_lTensor_comul_apply (R := k) h
  triangle_Φ := by simp [Algebra.TensorProduct.one_def]
  dualTriangle_inv_Φ := by simp [Algebra.TensorProduct.one_def]

@[simp] theorem ofHopfAlgebra_S : (ofHopfAlgebra k H).S = antipodeAlgHomOp k H := (rfl)

@[simp] theorem ofHopfAlgebra_α : (ofHopfAlgebra k H).α = 1 := (rfl)

@[simp] theorem ofHopfAlgebra_β : (ofHopfAlgebra k H).β = 1 := (rfl)

variable {k H} (b : QuasiAntipode (QuasiData.ofBialgebra k H))

/-- On ordinary Hopf algebra data, every quasi-antipode gives back the original Hopf algebra. -/
@[simp] theorem toHopfAlgebra_ofBialgebra :
    b.toHopfAlgebra (QuasiData.isQuasiBialgebra_ofBialgebra k H)
      (QuasiData.ofBialgebra_Φ k H) = ‹HopfAlgebra k H› :=
  HopfAlgebra.toBialgebra_injective (QuasiData.toBialgebra_ofBialgebra k H)

/-- Normalization on an ordinary Hopf algebra recovers its given antipode. -/
@[simp] theorem normalize_eq_ofHopfAlgebra :
    b.normalize (QuasiData.ofBialgebra_Φ k H) = ofHopfAlgebra k H := by
  rw [b.normalize_eq (ofHopfAlgebra k H) (QuasiData.isQuasiBialgebra_ofBialgebra k H)]
  ext x <;> simp

/-- All quasi-antipodes on an ordinary Hopf algebra arise by a unique change of unit. -/
theorem existsUnique_changeBy_ofHopfAlgebra :
    ∃! t : Hˣ, (ofHopfAlgebra k H).changeBy t = b :=
  (ofHopfAlgebra k H).existsUnique_changeBy b (QuasiData.isQuasiBialgebra_ofBialgebra k H)
    (QuasiData.ofBialgebra_Φ k H)

end Ordinary

/-- The ordinary antipode of the constructed Hopf algebra recovers the normalized
quasi-antipode after identifying its underlying data with `q`. -/
@[simp] theorem ofHopfAlgebra_toHopfAlgebra (hq : IsQuasiBialgebra q) (hΦ : q.Φ = 1) :
    letI := a.toHopfAlgebra hq hΦ
    (QuasiData.ofBialgebra_toBialgebra hq hΦ ▸ ofHopfAlgebra k H : QuasiAntipode q) =
      a.normalize hΦ := by
  refine ext_of_eq _ ?_ (by simp) (by simp)
  ext x
  simp

end QuasiAntipode

end TauCeti
