/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.FirstOrderArrow
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.KoszulBracket

/-!
# The arrows of `PGL₂`-opers given by continuous differentials

Let `ξ` be a continuous differential on the space of `PGL₂`-opers over `k`, with the Poisson
bracket `r {·, ·}`, let `S` be a commutative `k`-algebra and `e ∈ S` a scalar of square zero. At an
oper over `S` with coordinate `p`, the value of `ξ` gives the label `v = r ξ(p)`, and hence an arrow

`1 - e x_v : p ⟶ p + e P_p(v)`, `P_p(v) = v p' + 2 v' p - (1/2) v'''`,

of the isomonodromy groupoid of opers. Its target is the flow of `p` along the Hamiltonian vector
field of `ξ`. The flows of `ξ` and `η` for the same scalar `e` compose to the flow of `ξ + η`.

**The bracket.** Let `f ∈ S` be a second scalar of square zero. The arrows of `ξ` for `e`, of `η`
for `f`, of `-ξ` for `e` and of `-η` for `f` are composable, each starting at the target of the
preceding one. Their composite is the arrow of the bracket `[ξ, η]` for the scalar `e f`:

`p ⟶ p + e f P_p(r [ξ, η](p))`.

The sign is that of the bracket with `[df, dg] = r d{f, g}`. The labels of the second and third step
are values at opers which have already moved, and this accounts for the derivatives of the values in
`TauCeti.ProjectiveGeneralLinear.valueAt_completedKoszulBracket`.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operLabel r ξ p`: the label `r ξ(p)`.
* `TauCeti.ProjectiveGeneralLinear.operFlow r e ξ p`: the target `p + e P_p(r ξ(p))`.
* `TauCeti.ProjectiveGeneralLinear.cotangentOperArrow r ξ p he`: the arrow.

## Main results

* `TauCeti.ProjectiveGeneralLinear.gauge_cotangentOperArrow_commutator`: the commutator path of the
  arrows of `ξ` and `η` has the gauge transformation of the arrow of `[ξ, η]`.
* `TauCeti.ProjectiveGeneralLinear.operFlow_commutator`: the same statement for the flows.
* `TauCeti.ProjectiveGeneralLinear.gauge_cotangentOperArrow_comp`: the arrow of `ξ` followed by that
  of `η`, for the same scalar, has the gauge transformation of the arrow of `ξ + η`.
* `TauCeti.ProjectiveGeneralLinear.gauge_cotangentOperArrow_eq_iff`: if `r` is a unit, the gauge
  transformation of the arrow of `ξ` determines `e ξ(p)`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2–4.3, for the
  identification of the Lie algebroid of the isomonodromy groupoid with the cotangent sheaf of the
  space of opers.
-/

public section

noncomputable section

open CategoryTheory Derivation TauCeti.HopfAlgebra TauCeti.LaurentCoordinateAlgebra
open scoped LaurentSeries

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.ProjectiveGeneralLinear

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] (r : k) {e f : S}
  (ξ η : CompletedDifferential Unit k) (p : S⸨X⸩)

/-! ### The label of a differential -/

/-- **The label** `r ξ(p)` of a continuous differential `ξ` at the oper with coordinate `p`. The
Hamiltonian vector field of `ξ`, for the bracket `r {·, ·}`, is `P_p(v)` at `p` for this label
`v`. -/
def operLabel : S⸨X⸩ :=
  algebraMap k S r • ξ.valueAt (fun _ ↦ p) (exists_isPoleBound _) ()

/-- The label is a multiple of the value of the differential. -/
theorem operLabel_def :
    operLabel r ξ p = algebraMap k S r • ξ.valueAt (fun _ ↦ p) (exists_isPoleBound _) () :=
  (rfl)

@[simp]
theorem operLabel_zero : operLabel r (0 : CompletedDifferential Unit k) p = 0 := by
  simp [operLabel_def]

@[simp]
theorem operLabel_add : operLabel r (ξ + η) p = operLabel r ξ p + operLabel r η p := by
  simp [operLabel_def]

@[simp]
theorem operLabel_neg : operLabel r (-ξ) p = -operLabel r ξ p := by
  simp [operLabel_def]

@[simp]
theorem operLabel_sub : operLabel r (ξ - η) p = operLabel r ξ p - operLabel r η p := by
  rw [operLabel_def, map_sub, Pi.sub_apply, smul_sub, operLabel_def, operLabel_def]

/-- The label is semilinear over the functions on opers. -/
@[simp]
theorem operLabel_smul (g : LaurentCoordinateAlgebra Unit k) :
    operLabel r (g • ξ) p = eval (fun _ ↦ p) (exists_isPoleBound _) g • operLabel r ξ p := by
  rw [operLabel_def, map_smulₛₗ, Pi.smul_apply, smul_comm, operLabel_def, RingHom.coe_coe]

/-- The label is natural in the coefficient ring. -/
theorem mapRingHom_operLabel {S' : Type*} [CommRing S'] [Algebra k S'] (φ : S →ₐ[k] S') :
    HahnSeries.mapRingHom (φ : S →+* S') (operLabel r ξ p) =
      operLabel r ξ (HahnSeries.mapRingHom (φ : S →+* S') p) := by
  have h : (fun _ : Unit ↦ HahnSeries.mapRingHom (φ : S →+* S') p) = fun _ ↦ p.map φ := by
    ext; simp
  rw [operLabel_def, operLabel_def,
    CompletedDifferential.valueAt_congr _ _ (exists_isPoleBound _) h,
    CompletedDifferential.valueAt_map _ (exists_isPoleBound _)]
  ext n
  simp

variable {p} in
/-- Opers which agree up to the scalar `e` have labels which agree up to `e`. -/
theorem C_mul_operLabel_congr {p' : S⸨X⸩} (h : HahnSeries.C e * p = HahnSeries.C e * p') :
    HahnSeries.C e * operLabel r ξ p = HahnSeries.C e * operLabel r ξ p' := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul] at h ⊢
  rw [operLabel_def, operLabel_def, smul_comm, smul_comm e,
    CompletedDifferential.smul_valueAt_congr _ _ (exists_isPoleBound _) fun _ ↦ h]

variable [Invertible (2 : S)]

/-- **The label of the bracket** `[ξ, η]`, for the labels `v` and `w` of `ξ` and `η`, is
`v' w - v w'` plus the derivative of the label of `η` along `P_p(v)` minus the derivative of the
label of `ξ` along `P_p(w)`. -/
theorem operLabel_completedKoszulBracket [Invertible (2 : k)] {r : k}
    (hρ : Continuous fun y : LaurentCoordinateAlgebra Unit k × LaurentCoordinateAlgebra Unit k ↦
      (r • completedOperPoisson k) y.1 y.2) :
    operLabel r ((r • completedOperPoisson k).completedKoszulBracket hρ ξ η) p =
      LaurentSeries.derivative S (operLabel r ξ p) * operLabel r η p -
          operLabel r ξ p * LaurentSeries.derivative S (operLabel r η p) +
        algebraMap k S r • η.valueDeriv (fun _ ↦ p) (exists_isPoleBound _)
          (fun _ ↦ operLieDeriv (operLabel r ξ p) p) (exists_isPoleBound _) () -
        algebraMap k S r • ξ.valueDeriv (fun _ ↦ p) (exists_isPoleBound _)
          (fun _ ↦ operLieDeriv (operLabel r η p) p) (exists_isPoleBound _) () := by
  rw [operLabel_def, valueAt_completedKoszulBracket]
  simp only [operLabel_def, _root_.map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]

/-! ### The first-order flow of a differential -/

variable (e) in
/-- **The first-order flow** of a continuous differential `ξ`, for the bracket `r {·, ·}`: it
carries the oper with coordinate `p` to the oper with coordinate `p + e P_p(r ξ(p))`. -/
def operFlow : S⸨X⸩ :=
  p + HahnSeries.C e * operLieDeriv (operLabel r ξ p) p

variable (e) in
/-- The flow of `ξ` moves `p` along the vector `P_p(v)` for the label `v` of `ξ` at `p`. -/
theorem operFlow_def :
    operFlow r e ξ p = p + HahnSeries.C e * operLieDeriv (operLabel r ξ p) p :=
  (rfl)

/-- The flow is natural in the coefficient ring. -/
theorem mapRingHom_operFlow {S' : Type*} [CommRing S'] [Algebra k S'] [Invertible (2 : S')]
    (φ : S →ₐ[k] S') :
    HahnSeries.mapRingHom (φ : S →+* S') (operFlow r e ξ p) =
      operFlow r (φ e) ξ (HahnSeries.mapRingHom (φ : S →+* S') p) := by
  rw [operFlow_def, operFlow_def, map_add, map_mul, mapRingHom_operLieDeriv, mapRingHom_operLabel]
  simp

/-- **The label of `ξ` along the flow of `η`** changes by the derivative of the value of `ξ`. -/
theorem operLabel_operFlow (hf : f * f = 0) :
    operLabel r ξ (operFlow r f η p) = operLabel r ξ p + HahnSeries.C f *
      (algebraMap k S r • ξ.valueDeriv (fun _ ↦ p) (exists_isPoleBound _)
        (fun _ ↦ operLieDeriv (operLabel r η p) p) (exists_isPoleBound _) ()) := by
  simp only [operLabel_def, operFlow_def]
  rw [CompletedDifferential.valueAt_add_C_mul (fun _ ↦ p) (exists_isPoleBound _) _
      (exists_isPoleBound _) hf, smul_add, mul_smul_comm]

/-- The flow for the scalar `e` does not move an oper up to `e`. -/
theorem C_mul_operFlow (he : e * e = 0) :
    HahnSeries.C e * operFlow r e ξ p = HahnSeries.C e * p := by
  rw [operFlow_def, mul_add, ← mul_assoc, ← map_mul, he, map_zero, zero_mul, add_zero]

variable (f) {p} in
/-- Flows preserve the agreement of opers up to a scalar `e`. -/
theorem C_mul_operFlow_congr {p' : S⸨X⸩} (h : HahnSeries.C e * p = HahnSeries.C e * p') :
    HahnSeries.C e * operFlow r f ξ p = HahnSeries.C e * operFlow r f ξ p' := by
  rw [operFlow_def, operFlow_def, mul_add, mul_add, h, mul_left_comm,
    C_mul_operLieDeriv_congr (C_mul_operLabel_congr r ξ h) h, mul_left_comm]

variable (e) in
@[simp]
theorem operFlow_zero : operFlow r e (0 : CompletedDifferential Unit k) p = p := by
  simp [operFlow_def]

/-- **Flows add**: the flow of `ξ + η` is the flow of `ξ` followed by the flow of `η`. -/
theorem operFlow_add (he : e * e = 0) :
    operFlow r e (ξ + η) p = operFlow r e η (operFlow r e ξ p) := by
  have h := C_mul_operFlow r ξ p he
  rw [operFlow_def r e η, C_mul_operLieDeriv_congr (C_mul_operLabel_congr r η h) h, operFlow_def,
    operFlow_def, operLabel_add, operLieDeriv_add, mul_add, add_assoc]

/-- The flow of `-ξ` undoes the flow of `ξ`. -/
@[simp]
theorem operFlow_neg_operFlow (he : e * e = 0) :
    operFlow r e (-ξ) (operFlow r e ξ p) = p := by
  rw [← operFlow_add _ _ _ _ he, add_neg_cancel, operFlow_zero]

/-- The flow of `ξ` undoes the flow of `-ξ`. -/
@[simp]
theorem operFlow_operFlow_neg (he : e * e = 0) :
    operFlow r e ξ (operFlow r e (-ξ) p) = p := by
  rw [← operFlow_add _ _ _ _ he, neg_add_cancel, operFlow_zero]

/-! ### The arrow of a differential -/

variable (he : e * e = 0) (hf : f * f = 0)

/-- **The arrow of a continuous differential** `ξ` at the oper with coordinate `p`, for the bracket
`r {·, ·}` and a scalar `e` of square zero: the gauge transformation `1 - e x_v` from `p` to
`p + e P_p(v)`, for the label `v = r ξ(p)`. -/
def cotangentOperArrow :
    IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) (operTangent k) p ⟶
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) (operTangent k)
        (operFlow r e ξ p) :=
  firstOrderOperArrow k he p (operLabel r ξ p)

-- `no_index` is needed because `simp` indexes the carrier of `coordinateHopfAlgebra 2 k`, which
-- occurs in the types of arrows, differently in a lemma and in a goal.

/-- The gauge transformation of the arrow of `ξ` is `1 - e x_v` for the label `v` of `ξ`. -/
@[simp]
theorem gauge_cotangentOperArrow :
    IsomonodromyGroupoid.gauge (H := no_index _) (cotangentOperArrow r ξ p he) =
      firstOrderOperPoint (relativeLaurentSeriesDerivation k S) (HahnSeries.C e)
        (by rw [← map_mul, he, map_zero]) p (operLabel r ξ p) :=
  gauge_firstOrderOperArrow k he p _

/-- **Composition adds the differentials**: the arrow of `ξ` followed by the arrow of `η`, for the
same scalar, has the gauge transformation of the arrow of `ξ + η`. -/
theorem gauge_cotangentOperArrow_comp :
    IsomonodromyGroupoid.gauge (cotangentOperArrow r ξ p he ≫ cotangentOperArrow r η _ he) =
      IsomonodromyGroupoid.gauge (cotangentOperArrow r (ξ + η) p he) := by
  have h := C_mul_operFlow r ξ p he
  rw [IsomonodromyGroupoid.gauge_comp, gauge_cotangentOperArrow, gauge_cotangentOperArrow,
    gauge_cotangentOperArrow, firstOrderOperPoint_congr _ _ _ (by simp) h
      (C_mul_operLabel_congr r η h), ← firstOrderOperPoint_add, operLabel_add, add_comm]

variable {r ξ η p} in
/-- If `r` is a unit, the gauge transformation of the arrow of `ξ` at `p` determines `e ξ(p)`. -/
theorem gauge_cotangentOperArrow_eq_iff (hr : IsUnit r) :
    IsomonodromyGroupoid.gauge (cotangentOperArrow r ξ p he) =
        IsomonodromyGroupoid.gauge (cotangentOperArrow r η p he) ↔
      e • ξ.valueAt (fun _ ↦ p) (exists_isPoleBound _) () =
        e • η.valueAt (fun _ ↦ p) (exists_isPoleBound _) () := by
  rw [gauge_cotangentOperArrow, gauge_cotangentOperArrow,
    firstOrderOperPoint_eq_iff _ _ _ (by simp), operLabel_def, operLabel_def,
    HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, smul_comm e, smul_comm e,
    (hr.map (algebraMap k S)).smul_left_cancel]

/-! ### The bracket as a commutator -/

variable {r} [Invertible (2 : k)]
  (hρ : Continuous fun y : LaurentCoordinateAlgebra Unit k × LaurentCoordinateAlgebra Unit k ↦
    (r • completedOperPoisson k) y.1 y.2)

/-- **The commutator path of the arrows of two differentials.** Follow the arrow of `ξ` for the
scalar `e`, the arrow of `η` for `f`, and then the arrows of `-ξ` and `-η`, each at the target of
the preceding one. The composite gauge transformation is that of the arrow of `[ξ, η]` for the
scalar `e f`. -/
theorem gauge_cotangentOperArrow_commutator :
    IsomonodromyGroupoid.gauge (cotangentOperArrow r ξ p he ≫ cotangentOperArrow r η _ hf ≫
        cotangentOperArrow r (-ξ) _ he ≫ cotangentOperArrow r (-η) _ hf) =
      IsomonodromyGroupoid.gauge (cotangentOperArrow r
        ((r • completedOperPoisson k).completedKoszulBracket hρ ξ η) p (e := e * f)
          (by rw [mul_mul_mul_comm, he, zero_mul])) := by
  -- up to `e` only the second step moves the oper, and up to `f` the first and third steps cancel
  have h₂ := C_mul_operFlow_congr r f η (C_mul_operFlow r ξ p he)
  have h₃ := (C_mul_operFlow_congr r e (-ξ) (C_mul_operFlow r η (operFlow r e ξ p) hf)).trans
    (by rw [operFlow_neg_operFlow r ξ p he])
  have hξ := C_mul_operLabel_congr r ξ h₂
  rw [operLabel_operFlow r ξ η p hf] at hξ
  simp only [IsomonodromyGroupoid.gauge_comp, gauge_cotangentOperArrow, operLabel_neg,
    firstOrderOperPoint_neg]
  rw [firstOrderOperPoint_congr _ _ _ (by simp) rfl (C_mul_operLabel_congr r η h₃),
    firstOrderOperPoint_congr _ _ _ (by simp) rfl hξ, operLabel_operFlow r η ξ p he,
    firstOrderOperPoint_commutator _ (by rw [← map_mul, he, map_zero])
      (by rw [← map_mul, hf, map_zero]) (by simp) (by simp)
      (by rw [← operLieDeriv_eq_relativeLaurentSeriesDerivation, operFlow_def])
      (by rw [← operLieDeriv_eq_relativeLaurentSeriesDerivation, ← operFlow_def, h₂]) h₃,
    operLabel_completedKoszulBracket]
  simp only [map_mul, relativeLaurentSeriesDerivation_apply]

include he hf in
/-- **The commutator of the flows** of `ξ` for `e` and of `η` for `f` is the flow of the bracket
`[ξ, η]` for `e f`. -/
theorem operFlow_commutator :
    operFlow r f (-η) (operFlow r e (-ξ) (operFlow r f η (operFlow r e ξ p))) =
      operFlow r (e * f) ((r • completedOperPoisson k).completedKoszulBracket hρ ξ η) p :=
  IsomonodromyGroupoid.eq_of_gauge_eq (operTangent_injective (R := k))
    (gauge_cotangentOperArrow_commutator ξ η p he hf hρ)

end TauCeti.ProjectiveGeneralLinear
