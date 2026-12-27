/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.InvariantDifferential.Weierstrass
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.InvariantDifferential
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.Weierstrass
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Sections of `ω^{⊗k}` on the elliptic curve of an equation

Let `W` be an elliptic Weierstrass equation over an `R`-algebra `A`. Its invariant differential
`ω_W` generates the line bundle `ω` of its elliptic curve, so the global sections of `ω^{⊗k}` are
the multiples `a ω_W^{⊗k}` with `a ∈ A` (`WeierstrassCurve.differentialPowerEquiv`).

Let `V` be an equation over an `R`-algebra `A'`. An arrow of `Ell/R` from the curve of `V` to that
of `W` is given by a homomorphism `φ : A →ₐ[R] A'` and a change of variables `C = (u, r, s, t)` with
`C • W.map φ = V`. It pulls `ω_W` back to `u⁻¹ ω_V`, hence `a ω_W^{⊗k}` to `u⁻ᵏ φ(a) ω_V^{⊗k}`
(`EllObj.pullbackDifferentialPower_equationArrow`). This is the weight law for the coefficients
of a modular form of weight `k`.

## Main definitions

* `WeierstrassCurve.differentialPowerEquiv`: the isomorphism `a ↦ a ω_W^{⊗k}`.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.smul_pullbackDifferential_equationArrow`: the pullback of `ω_W`.
* `TauCeti.AlgebraicGeometry.EllObj.pullbackDifferentialPower_equationArrow`: the pullback of
  `a ω_W^{⊗k}`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.1.
-/

public section

open CategoryTheory AlgebraicGeometry WeierstrassCurve

universe u

noncomputable section

namespace WeierstrassCurve

variable (R : Type u) {A : Type u} [CommRing R] [CommRing A] [Algebra R A] (W : WeierstrassCurve A)
  [W.IsElliptic]

/-- **Trivialization of `ω^{⊗k}` by an equation.** For an elliptic equation `W` over an `R`-algebra
`A`, the map `a ↦ a ω_W^{⊗k}` is an `R`-linear isomorphism from `A` to the global sections of
`ω^{⊗k}` on the elliptic curve of `W`. -/
def differentialPowerEquiv (k : ℕ) : A ≃ₗ[R] Γ((W.toEllObjOver R).differentialPower k, ⊤) where
  toFun a := (Scheme.ΓSpecIso (.of A)).inv a •
    Scheme.Modules.tensorPowSection W.invariantDifferential k
  invFun s := (Scheme.ΓSpecIso (.of A)).hom ((Scheme.Modules.smulTensorPowSectionEquiv
    W.nonvanishingLocus_invariantDifferential k).symm s)
  map_add' a b := by rw [map_add, add_smul]
  map_smul' r a := by
    have h : (Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop
        ((Scheme.ΓSpecIso (.of R)).inv r) = (Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r) :=
      congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))) r).symm
    rw [RingHom.id_apply, Algebra.smul_def, map_mul, mul_smul, ← h]
    -- the base ring `R` acts through the pullback of functions along the structure morphism
    exact ((Scheme.Modules.base_smul_globalSections R _ _ r _).trans
      (congrArg (· • _) (Scheme.Modules.baseRingToGlobalSections_apply R _ r))).symm
  left_inv a := by
    beta_reduce
    rw [← Scheme.Modules.smulTensorPowSectionEquiv_apply
      W.nonvanishingLocus_invariantDifferential k, LinearEquiv.symm_apply_apply,
      Iso.inv_hom_id_apply]
  right_inv s := by
    beta_reduce
    rw [Iso.hom_inv_id_apply, ← Scheme.Modules.smulTensorPowSectionEquiv_apply
      W.nonvanishingLocus_invariantDifferential k, LinearEquiv.apply_symm_apply]

/-- The section with coefficient `a` is `a ω_W^{⊗k}`. -/
theorem differentialPowerEquiv_apply (k : ℕ) (a : A) :
    W.differentialPowerEquiv R k a = (Scheme.ΓSpecIso (.of A)).inv a •
      Scheme.Modules.tensorPowSection W.invariantDifferential k :=
  (rfl)

/-- The coefficient of a section of `ω^{⊗k}` with respect to `ω_W^{⊗k}`, as an element of `A`. -/
theorem differentialPowerEquiv_symm_apply (k : ℕ)
    (s : Γ((W.toEllObjOver R).differentialPower k, ⊤)) :
    (W.differentialPowerEquiv R k).symm s = (Scheme.ΓSpecIso (.of A)).hom
      ((Scheme.Modules.smulTensorPowSectionEquiv
        W.nonvanishingLocus_invariantDifferential k).symm s) :=
  (rfl)

end WeierstrassCurve

namespace TauCeti.AlgebraicGeometry.EllObj

variable {A A' : Type u} [CommRing A] [CommRing A'] {W : WeierstrassCurve A} [W.IsElliptic]
  {V : WeierstrassCurve A'} [V.IsElliptic]

section Differential

variable {R : Type u} [CommRing R] {φ : A →+* A'} {C : VariableChange A'} (hC : C • W.map φ = V)
  {b : Spec (.of A) ⟶ Spec (.of R)} {b' : Spec (.of A') ⟶ Spec (.of R)}
  (hb : Spec.map (CommRingCat.ofHom φ) ≫ b = b')

/-- The pullback of `ω_W` along the arrow given by a change of variables `C = (u, r, s, t)`,
multiplied by `u`, is `ω_V`. -/
theorem smul_pullbackDifferential_equationArrow :
    (Scheme.ΓSpecIso (.of A')).inv (C.u : A') •
        (equationArrow φ C hC hb).pullbackDifferential W.invariantDifferential =
      V.invariantDifferential := by
  rw [Hom.pullbackDifferential_apply]
  -- the morphism of bases of `equationArrow` is `Spec φ` by definition; it occurs in the types of
  -- the cartesian square and of the sections, so it cannot be rewritten with `equationArrow_base`
  exact smul_baseChange_invariantDifferential hC (equationArrow φ C hC hb).isPullback
    (equationArrow φ C hC hb).zero_total (by simp)

end Differential

/-- **The weight law.** The pullback of `a ω_W^{⊗k}` along the arrow given by `φ` and a change of
variables `C = (u, r, s, t)` is `u⁻ᵏ φ(a) ω_V^{⊗k}`. -/
theorem pullbackDifferentialPower_equationArrow {R : Type u} [CommRing R] [Algebra R A]
    [Algebra R A'] {φ : A →ₐ[R] A'} {C : VariableChange A'}
    (hC : C • W.map (φ : A →+* A') = V) (k : ℕ) (a : A) :
    (equationArrow (φ : A →+* A') C hC
      (Spec.map_algHom_comp_map_algebraMap φ)).pullbackDifferentialPower k
        (W.differentialPowerEquiv R k a) =
      V.differentialPowerEquiv R k (↑(C.u ^ (-(k : ℤ))) * φ a) := by
  rw [differentialPowerEquiv_apply, differentialPowerEquiv_apply,
    Hom.pullbackDifferentialPower_smul, Hom.pullbackDifferentialPower_tensorPowSection,
    ← smul_pullbackDifferential_equationArrow hC (Spec.map_algHom_comp_map_algebraMap φ),
    Scheme.Modules.tensorPowSection_smul, smul_smul]
  congr 1
  have h : (Spec.map (CommRingCat.ofHom (φ : A →+* A'))).appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of A')).inv (φ a) :=
    congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (φ : A →+* A'))) a).symm
  have hu : (↑(C.u ^ (-(k : ℤ))) : A') * (C.u : A') ^ k = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    simp
  rw [equationArrow_base, h, ← map_pow, ← map_mul, mul_right_comm, hu, one_mul]

end TauCeti.AlgebraicGeometry.EllObj

end
