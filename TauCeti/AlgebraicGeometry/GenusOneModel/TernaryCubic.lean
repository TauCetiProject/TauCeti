/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Genus-one models of degree three

A genus-one model of degree three over a commutative ring `R` is a ternary cubic form
`U(x₁, x₂, x₃)`; when it is non-singular over a field, the plane cubic `U = 0` is a curve of genus
one with a divisor of degree three, its hyperplane section. The group `𝒢₃(R) = Rˣ × GL₃(R)` acts
on ternary cubics: `[μ, M]` multiplies by `μ` and substitutes `xⱼ ← ∑ᵢ mᵢⱼ xᵢ`, that is
`U ↦ μ U(Mᵀx)`. The determinant of `[μ, M]` is `μ det M`; it is the character for which the
invariants `c₄`, `c₆` and `Δ` of a ternary cubic are relative invariants of weights four, six and
twelve (Fisher, §4).

The central torus `t ↦ [t⁻³, t I₃]` lies in the kernel of the determinant and acts trivially on
ternary cubics, since substituting `t x` multiplies a cubic by `t³`.

The action is a representation `TernaryCubic.rep` of `𝒢₃(R)` on all polynomials in three
variables, and the ternary cubics form the subrepresentation `TernaryCubic.models`.

## Main definitions

* `TauCeti.GenusOneModel.TernaryCubic.rep`: the representation `[μ, M] ↦ (U ↦ μ U(Mᵀx))` of
  `Rˣ × GL₃(R)`.
* `TauCeti.GenusOneModel.TernaryCubic.models`: the subrepresentation of ternary cubic forms.
* `TauCeti.GenusOneModel.TernaryCubic.det`: the determinant character `[μ, M] ↦ μ det M`.
* `TauCeti.GenusOneModel.TernaryCubic.scalar`: the central torus `t ↦ [t⁻³, t I₃]`.

## Main results

* `TauCeti.GenusOneModel.TernaryCubic.det_scalar`: the central torus has determinant one.
* `TauCeti.GenusOneModel.TernaryCubic.rep_scalar_apply`: the central torus fixes every ternary
  cubic.
* `TauCeti.GenusOneModel.TernaryCubic.scalar_mem_center`,
  `TauCeti.GenusOneModel.TernaryCubic.scalar_injective`: it is a central copy of `Rˣ`.
* `TauCeti.GenusOneModel.TernaryCubic.map_rep`, `TauCeti.GenusOneModel.TernaryCubic.det_map`,
  `TauCeti.GenusOneModel.TernaryCubic.map_mem_models`: the action, the determinant and the
  models commute with base change along a ring homomorphism.

## References

* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, §§3–4.
* J. E. Cremona, T. A. Fisher, M. Stoll, *Minimisation and reduction of 2-, 3- and 4-coverings
  of elliptic curves*, Algebra Number Theory 4 (2010), 763–820, Definitions 2.1–2.4.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.GenusOneModel.TernaryCubic

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The action of `𝒢₃(R) = Rˣ × GL₃(R)` on polynomials in three variables: `[μ, M]` multiplies
by `μ` after substituting `xⱼ ← ∑ᵢ mᵢⱼ xᵢ`, so a cubic `U` goes to `μ U(Mᵀx)`. -/
noncomputable def rep : Representation R (Rˣ × GL (Fin 3) R) (MvPolynomial (Fin 3) R) where
  toFun g := (g.1 : R) • (polynomialAction (g.2 : Matrix (Fin 3) (Fin 3) R)).toLinearMap
  map_one' := LinearMap.ext fun p ↦ by simp
  map_mul' g h := LinearMap.ext fun p ↦ by
    simpa [polynomialAction_mul_apply, mul_smul] using smul_comm _ _ _

variable {R}

@[simp]
theorem rep_apply (g : Rˣ × GL (Fin 3) R) (p : MvPolynomial (Fin 3) R) :
    rep R g p = (g.1 : R) • polynomialAction (g.2 : Matrix (Fin 3) (Fin 3) R) p :=
  (rfl)

variable (R) in
/-- The **genus-one models of degree three**, the ternary cubic forms, as a subrepresentation of
`TernaryCubic.rep`. -/
noncomputable def models : Subrepresentation (rep R) where
  toSubmodule := homogeneousSubmodule (Fin 3) R 3
  apply_mem_toSubmodule g p hp := by
    rw [mem_homogeneousSubmodule] at hp ⊢
    simpa [smul_eq_C_mul] using (isHomogeneous_C (Fin 3) (g.1 : R)).mul
      (hp.polynomialAction (g.2 : Matrix (Fin 3) (Fin 3) R))

@[simp]
theorem mem_models_iff {p : MvPolynomial (Fin 3) R} : p ∈ models R ↔ p.IsHomogeneous 3 :=
  mem_homogeneousSubmodule 3 p

variable (R) in
/-- The **central torus** `t ↦ [t⁻³, t I₃]` of `𝒢₃(R)`. It fixes every ternary cubic
(`TernaryCubic.rep_scalar_apply`). -/
noncomputable def scalar : Rˣ →* Rˣ × GL (Fin 3) R :=
  ((powMonoidHom 3).comp (MonoidHom.id Rˣ)⁻¹).prod (GeneralLinearGroup.scalar (Fin 3))

@[simp]
theorem scalar_apply (t : Rˣ) : scalar R t = (t⁻¹ ^ 3, GeneralLinearGroup.scalar (Fin 3) t) :=
  (rfl)

/-- The central torus `[t⁻³, t I₃]` fixes every ternary cubic. -/
theorem rep_scalar_apply (t : Rˣ) {p : MvPolynomial (Fin 3) R} (hp : p ∈ models R) :
    rep R (scalar R t) p = p := by
  rw [mem_models_iff] at hp
  simp only [rep_apply, scalar_apply, GeneralLinearGroup.coe_scalar, hp.polynomialAction_scalar]
  simp [smul_smul, ← mul_pow]

/-- The central torus is a copy of `Rˣ` in `𝒢₃(R)`. -/
theorem scalar_injective : Function.Injective (scalar R) := fun s t h ↦ by
  have h := congrArg (fun g : Rˣ × GL (Fin 3) R ↦ (g.2 : Matrix (Fin 3) (Fin 3) R) 0 0) h
  simpa [Units.ext_iff] using h

/-- Base change along a ring homomorphism sends ternary cubics to ternary cubics. -/
theorem map_mem_models {S : Type*} [CommSemiring S] (φ : R →+* S) {p : MvPolynomial (Fin 3) R}
    (hp : p ∈ models R) : MvPolynomial.map φ p ∈ models S := by
  rw [mem_models_iff] at hp ⊢
  exact hp.map φ

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- The **determinant character** `[μ, M] ↦ μ det M` of `𝒢₃(R)`. -/
noncomputable def det : Rˣ × GL (Fin 3) R →* Rˣ :=
  MonoidHom.fst Rˣ (GL (Fin 3) R) * GeneralLinearGroup.det.comp (MonoidHom.snd Rˣ (GL (Fin 3) R))

variable {R}

@[simp]
theorem det_apply (g : Rˣ × GL (Fin 3) R) : det R g = g.1 * GeneralLinearGroup.det g.2 :=
  (rfl)

/-- The central torus has determinant one: `t⁻³ det(t I₃) = 1`. -/
theorem det_scalar (t : Rˣ) : det R (scalar R t) = 1 := by
  simp

/-- The central torus is central in `𝒢₃(R)`. -/
theorem scalar_mem_center (t : Rˣ) : scalar R t ∈ Subgroup.center (Rˣ × GL (Fin 3) R) :=
  Subgroup.mem_center_iff.mpr fun g ↦
    Prod.ext (mul_comm _ _) (GeneralLinearGroup.scalar_commute t g.2).symm

/-- Base change along a ring homomorphism commutes with the action of `𝒢₃`. -/
theorem map_rep {S : Type*} [CommRing S] (φ : R →+* S) (g : Rˣ × GL (Fin 3) R)
    (p : MvPolynomial (Fin 3) R) :
    MvPolynomial.map φ (rep R g p) =
      rep S (Units.map (φ : R →* S) g.1, GeneralLinearGroup.map φ g.2) (MvPolynomial.map φ p) := by
  simp [map_polynomialAction, smul_eq_C_mul]

/-- Base change along a ring homomorphism commutes with the determinant character. -/
theorem det_map {S : Type*} [CommRing S] (φ : R →+* S) (g : Rˣ × GL (Fin 3) R) :
    det S (Units.map (φ : R →* S) g.1, GeneralLinearGroup.map φ g.2) =
      Units.map (φ : R →* S) (det R g) := by
  ext
  simp [RingHom.map_det]

end CommRing

end TauCeti.GenusOneModel.TernaryCubic
