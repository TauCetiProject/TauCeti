/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction

/-!
# Conjugacy of points of the normal factor of a finite semidirect product

Let `J = Spec H ⋊ Γ_R` be the semidirect product of an affine group with a finite group. A function
in `H`, extended by zero to the other components of `J`, is invariant under conjugation by
`Spec H` if the points of `Spec H` commute. A function on `J` that is invariant under conjugation
by the whole of `J` takes the same value on a point of `Spec H` and on its translate by an element
of `Γ`.

The main example is a diagonalizable group `D(G)` with an element of `Γ` that inverts `G`. Let `χ`
be a point of `D(G)` with `χ g ≠ (χ g)⁻¹`. Then the coordinate `g` separates `χ` from `χ⁻¹`, so
`D(G)` does not conjugate one to the other, but the invariant functions on `D(G) ⋊ Γ` take the same
value on both. For `G = ℤ` the group `D(G)` is the multiplicative group, the identity component of
`D(G) ⋊ Γ` over a field.

## Main results

* `TauCeti.ConstantGroup.ofConv_conj_mapDomain_coordinateInl_symm_single`: invariance of the
  functions extended by zero.
* `TauCeti.ConstantGroup.ofConv_mapDomain_coordinateInl_pointsAction`: invariant functions on `J`
  do not see the action of `Γ` on the normal factor.
* `TauCeti.ConstantGroup.ofConv_mapDomain_coordinateInl_symm_single_ne`: the coordinate `g`
  separates `χ` from `χ⁻¹`.
* `TauCeti.ConstantGroup.conj_mapDomain_coordinateInl_ne_inv`: `D(G)` does not conjugate `χ` to
  `χ⁻¹`.
* `TauCeti.ConstantGroup.ofConv_mapDomain_coordinateInl_inv`: invariant functions on `D(G) ⋊ Γ`
  take the same value on `χ` and `χ⁻¹`.
-/

public section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup

namespace TauCeti.ConstantGroup

universe u

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ] [Group Γ]
variable {A : Type u} [CommRing A] [Algebra R A]

section Hopf

variable {H : _root_.CommHopfAlgCat.{u} R} (ρ : Γ →* Aut H)

/-- Conjugation by a point of the normal factor does not change a point of `J` after restriction to
the part of `Spec A` where this point lies in the identity component of `Γ_R`. -/
private theorem mul_ofConv_conj_mapDomain_coordinateInl [DecidableEq Γ] [Coalgebra.IsCocomm R H]
    (h : WithConv (H →ₐ[R] A)) (y : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A))
    (a : (action ρ).coordinateHopfAlgebra) :
    let e := y.ofConv ((semidirectProductAlgEquiv ρ).symm (Pi.single 1 1))
    e * (BialgHom.mapDomain (action ρ).coordinateInl.hom h * y *
        (BialgHom.mapDomain (action ρ).coordinateInl.hom h)⁻¹).ofConv a = e * y.ofConv a := by
  intro e
  have he : IsIdempotentElem e :=
    ((show IsIdempotentElem (Pi.single 1 1 : Γ → H) by
      rw [IsIdempotentElem, ← Pi.single_mul, one_mul]).map _).map _
  let q := Ideal.Quotient.mkₐ R (Ideal.span {1 - e})
  have hqe : q e = 1 := by
    have h0 : q (1 - e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0.symm
  -- Over the quotient, `y` is a point of the normal factor.
  obtain ⟨m, hm⟩ := exists_mapDomain_coordinateInl_eq ρ (p := AlgHom.mapValue q y) fun c _ hc ↦ by
    have h0 : c * (semidirectProductAlgEquiv ρ).symm (Pi.single 1 1) = 0 := by
      apply (semidirectProductAlgEquiv ρ).injective
      rw [map_mul, AlgEquiv.apply_symm_apply, map_zero]
      rw [coordinateInl_apply] at hc
      ext γ : 1
      obtain rfl | hγ := eq_or_ne γ 1
      · simp [hc]
      · simp [hγ]
    have h1 := congrArg (fun z ↦ q (y.ofConv z)) h0
    simp only [map_mul, map_zero, show q (y.ofConv ((semidirectProductAlgEquiv ρ).symm
      (Pi.single 1 1))) = 1 from hqe, mul_one] at h1
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
    exact h1
  have hconj : AlgHom.mapValue q (BialgHom.mapDomain (action ρ).coordinateInl.hom h * y *
      (BialgHom.mapDomain (action ρ).coordinateInl.hom h)⁻¹) = AlgHom.mapValue q y := by
    rw [map_mul, map_mul, map_inv, ← BialgHom.mapDomain_mapValue_apply, ← hm,
      ← map_inv, ← map_mul, ← map_mul,
      mul_inv_cancel_comm]
  have hq := congrArg (fun z ↦ z.ofConv a) hconj
  simp only [AlgHom.mapValue_apply _ (_ * _ * _), AlgHom.mapValue_apply _ y, ofConv_toConv,
    AlgHom.comp_apply] at hq
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hq)
  rw [← sub_eq_zero, ← mul_sub]
  calc _ = e * (c * (1 - e)) := congrArg (e * ·) hc.symm
    _ = 0 := by rw [mul_left_comm, he.mul_one_sub_self, mul_zero]

/-- A function `f` on the normal factor, extended by zero to the other components, is invariant
under conjugation by the normal factor, if the coordinate ring of the latter is cocommutative. -/
theorem ofConv_conj_mapDomain_coordinateInl_symm_single [DecidableEq Γ] [Coalgebra.IsCocomm R H]
    (h : WithConv (H →ₐ[R] A)) (y : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A))
    (f : H) :
    (BialgHom.mapDomain (action ρ).coordinateInl.hom h * y *
        (BialgHom.mapDomain (action ρ).coordinateInl.hom h)⁻¹).ofConv
          ((semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)) =
      y.ofConv ((semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)) := by
  set i := BialgHom.mapDomain (action ρ).coordinateInl.hom h
  set y' := i * y * i⁻¹ with hy'
  set x := (semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)
  set x₁ := (semidirectProductAlgEquiv ρ).symm (Pi.single 1 1) with hx₁
  have hx : x * x₁ = x := by
    rw [← map_mul, ← Pi.single_mul, mul_one]
  have hid : IsIdempotentElem x₁ :=
    (show IsIdempotentElem (Pi.single 1 1 : Γ → H) by
      rw [IsIdempotentElem, ← Pi.single_mul, one_mul]).map _
  have key := mul_ofConv_conj_mapDomain_coordinateInl ρ h y
  have key' := mul_ofConv_conj_mapDomain_coordinateInl ρ h⁻¹ y'
  have hback : BialgHom.mapDomain (action ρ).coordinateInl.hom h⁻¹ * y' *
      (BialgHom.mapDomain (action ρ).coordinateInl.hom h⁻¹)⁻¹ = y := by
    rw [map_inv, inv_inv, hy']
    simp only [i, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  rw [hback] at key'
  have hee : y'.ofConv x₁ = y.ofConv x₁ := by
    have h1 := key x₁
    have h2 := key' x₁
    simp only [← hx₁, (hid.map y.ofConv).eq, (hid.map y'.ofConv).eq] at h1 h2
    rw [← h2, mul_comm, h1]
  calc y'.ofConv x = y'.ofConv x₁ * y'.ofConv x := by rw [← map_mul, mul_comm, hx]
    _ = y.ofConv x₁ * y.ofConv x := by rw [hee]; exact key x
    _ = y.ofConv x := by rw [← map_mul, mul_comm, hx]

/-- A conjugation-invariant function on the semidirect product takes the same value on a point of
the normal factor and on its translate by an element of the acting group. -/
theorem ofConv_mapDomain_coordinateInl_pointsAction {F : (action ρ).coordinateHopfAlgebra}
    (hF : F ∈ HopfAlgebra.conjugationInvariants R (action ρ).coordinateHopfAlgebra)
    (γ : Γ) (n : WithConv (H →ₐ[R] A)) :
    (BialgHom.mapDomain (action ρ).coordinateInl.hom (pointsAction ρ A γ n)).ofConv F =
      (BialgHom.mapDomain (action ρ).coordinateInl.hom n).ofConv F := by
  rw [← semidirectPoint_inl, ← semidirectPoint_inl, SemidirectProduct.inl_aut, map_mul, map_mul,
    map_inv SemidirectProduct.inr, map_inv (semidirectPoint ρ A)]
  exact HopfAlgebra.conjugationInvariants_apply_conj hF _ _

end Hopf

section Diagonalizable

variable {G : Type u} [CommGroup G] (β : Γ →* MulAut G)

/-- The coordinate `g` of `D(G)`, extended by zero, takes different values on the points `χ` and
`χ⁻¹` if `χ g` differs from its inverse. -/
theorem ofConv_mapDomain_coordinateInl_symm_single_ne [DecidableEq Γ] (χ : G →* Aˣ) {g : G}
    (hg : χ g ≠ (χ g)⁻¹) :
    let ρ := β.diagonalizableAction R
    let n := (pointsMulEquiv (R := R)).symm χ
    let x := (semidirectProductAlgEquiv ρ).symm (Pi.single 1 (MonoidAlgebra.single g 1))
    (BialgHom.mapDomain (action ρ).coordinateInl.hom n).ofConv x ≠
      (BialgHom.mapDomain (action ρ).coordinateInl.hom n⁻¹).ofConv x := by
  intro ρ n x h
  have value (ψ : G →* Aˣ) :
      (BialgHom.mapDomain (action ρ).coordinateInl.hom
        ((pointsMulEquiv (R := R)).symm ψ)).ofConv x = ψ g := by
    have hx : (action ρ).coordinateInl.hom x = MonoidAlgebra.single g 1 := by
      rw [coordinateInl_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
    rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom, hx,
      ← charOfPoint_apply_coe, ← pointsMulEquiv_apply, MulEquiv.apply_symm_apply]
  have hn : n⁻¹ = (pointsMulEquiv (R := R)).symm χ⁻¹ :=
    (map_inv (pointsMulEquiv (R := R)).symm χ).symm
  rw [hn, value χ, value χ⁻¹] at h
  exact hg (Units.ext h)

/-- No point of `D(G)` conjugates the point `χ` to the point `χ⁻¹` in `D(G) ⋊ Γ`, if `χ g` differs
from its inverse for some `g`. -/
theorem conj_mapDomain_coordinateInl_ne_inv (χ : G →* Aˣ) {g : G} (hg : χ g ≠ (χ g)⁻¹)
    (h : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    let ρ := β.diagonalizableAction R
    let i := BialgHom.mapDomain (A := A) (action ρ).coordinateInl.hom
    let n := (pointsMulEquiv (R := R)).symm χ
    i h * i n * (i h)⁻¹ ≠ i n⁻¹ := by
  classical
  intro ρ i n hconj
  refine ofConv_mapDomain_coordinateInl_symm_single_ne (R := R) β χ hg ?_
  exact (ofConv_conj_mapDomain_coordinateInl_symm_single ρ h (i n) _).symm.trans
    (congrArg (fun y ↦ y.ofConv
      ((semidirectProductAlgEquiv ρ).symm (Pi.single 1 (MonoidAlgebra.single g 1)))) hconj)

/-- If an element of `Γ` inverts `G`, then each conjugation-invariant function on `D(G) ⋊ Γ` takes
the same value on a point of `D(G)` and on its inverse. -/
theorem ofConv_mapDomain_coordinateInl_inv {γ : Γ} (hγ : β γ = MulEquiv.inv G)
    (n : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    let ρ := β.diagonalizableAction R
    ∀ F ∈ HopfAlgebra.conjugationInvariants R (action ρ).coordinateHopfAlgebra,
      (BialgHom.mapDomain (action ρ).coordinateInl.hom n⁻¹).ofConv F =
        (BialgHom.mapDomain (action ρ).coordinateInl.hom n).ofConv F := by
  intro ρ F hF
  have hinv : pointsAction ρ A γ n = n⁻¹ := by
    apply (pointsMulEquiv (R := R)).injective
    rw [MonoidHom.pointsMulEquiv_pointsAction_diagonalizableAction, map_inv]
    ext a
    simp [hγ]
  rw [← hinv]
  exact ofConv_mapDomain_coordinateInl_pointsAction ρ hF γ n

end Diagonalizable

/- The case of the multiplicative group with `C₂` acting by inversion, at the value `2`. -/
example :
    let β : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ) :=
      AddMonoidHom.toMultiplicativeLeft (ZMod.lift 2
        ⟨zmultiplesHom _ (Additive.ofMul (MulEquiv.inv (Multiplicative ℤ))), by
          refine Additive.toMul.injective (MulEquiv.ext fun a ↦ ?_)
          simp [pow_two]⟩)
    let ρ := β.diagonalizableAction ℚ
    let i := BialgHom.mapDomain (A := ℚ) (action ρ).coordinateInl.hom
    let n := (pointsMulEquiv (R := ℚ)).symm (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))
    (∀ h, i h * i n * (i h)⁻¹ ≠ i n⁻¹) ∧
      ∀ F ∈ HopfAlgebra.conjugationInvariants ℚ (action ρ).coordinateHopfAlgebra,
        (i n⁻¹).ofConv F = (i n).ofConv F := by
  intro β ρ i n
  have hβ : β (Multiplicative.ofAdd 1) = MulEquiv.inv (Multiplicative ℤ) := by
    change Additive.toMul (ZMod.lift 2 _ ((1 : ℤ) : ZMod 2)) = _
    rw [ZMod.lift_coe]
    simp
  refine ⟨fun h ↦ ?_, ofConv_mapDomain_coordinateInl_inv β hβ n⟩
  refine conj_mapDomain_coordinateInl_ne_inv β _ (g := Multiplicative.ofAdd 1) (fun h2 ↦ ?_) h
  have := congrArg Units.val h2
  norm_num at this

end TauCeti.ConstantGroup
