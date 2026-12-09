/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Modular forms on the smooth locus

An element `f` of `ℤ[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]` (`WeierstrassCurve.Universal.EllipticRing`) is a
*weakly holomorphic modular form of weight `k`*
(`WeierstrassCurve.IsWeaklyHolomorphicModularForm`), for an integer `k`, when
`f(C • W) = u⁻ᵏ f(W)` for every elliptic Weierstrass curve `W` and every change of variables
`C = (u, r, s, t)` over every commutative ring. Here `f(W)` is the value of `f` under the
classifying homomorphism `W.specializeElliptic` of `W`. These are the weight-`k` invariants of the
Weierstrass Hopf algebroid with the discriminant inverted, the Hopf-algebroid form of the sections
of the `k`-th power of the Hodge line over the stack of smooth elliptic curves; in Katz's
terminology they are the modular forms of level one that need not be holomorphic at the cusp. As
over `ℂ`, where the weakly holomorphic modular forms are those holomorphic on the upper half-plane
with a possible pole at the cusp, only the discriminant is inverted. Unlike the integral modular
forms (`WeierstrassCurve.IsIntegralModularForm`), which live on the stack of stable curves, they
may have negative weight: `Δ⁻¹` has weight `-12`.

Every weakly holomorphic modular form is an integral modular form divided by a power of `Δ`
(`WeierstrassCurve.isWeaklyHolomorphicModularForm_iff`): `f` has weight `k` exactly when
`f = p Δ⁻ⁿ` for an integral modular form `p` of weight `m` with `k = m - 12n`. A polynomial `p` is
a weakly holomorphic modular form of a natural weight `k` exactly when it is an integral modular
form of weight `k` (`WeierstrassCurve.isWeaklyHolomorphicModularForm_algebraMap_iff`), because the
transformation law of an integral modular form may be tested on elliptic curves alone
(`WeierstrassCurve.isIntegralModularForm_iff_forall_isElliptic`). With Deligne's theorem
(`WeierstrassCurve.isIntegralModularForm_iff`) this computes the ring of weakly holomorphic modular
forms as the localization `ℤ[c₄, c₆, Δ][Δ⁻¹]` of the ring of integral modular forms, weight by
weight; in particular every weakly holomorphic modular form lies in the subring
`ℤ[c₄, c₆, Δ, Δ⁻¹]` (`WeierstrassCurve.IsWeaklyHolomorphicModularForm.mem_adjoin`).

## Main definitions

* `WeierstrassCurve.IsWeaklyHolomorphicModularForm`: the predicate of being a weakly holomorphic
  modular form of weight `k`.
* `TauCeti.WeierstrassCurve.weaklyHolomorphicModularFormSubmodule`: the `ℤ`-submodule of weakly
  holomorphic modular forms of weight `k`, forming a graded monoid across weights.

## Main results

* `WeierstrassCurve.IsWeaklyHolomorphicModularForm.add`, `.smul`, `.mul`, `.pow`: weakly
  holomorphic modular forms of a fixed weight form a `ℤ`-module, and weights add under
  multiplication.
* `WeierstrassCurve.isWeaklyHolomorphicModularForm_algebraMap_iff`: on polynomials, weakly
  holomorphic modular forms of weight `k ≥ 0` are the integral modular forms of weight `k`.
* `WeierstrassCurve.isWeaklyHolomorphicModularForm_invSelf`: `Δ⁻¹` has weight `-12`.
* `WeierstrassCurve.isWeaklyHolomorphicModularForm_iff`: the weakly holomorphic modular forms of
  weight `k` are the quotients `p Δ⁻ⁿ` of integral modular forms `p` of weight `k + 12n`.
* `WeierstrassCurve.IsWeaklyHolomorphicModularForm.mem_adjoin`: every weakly holomorphic modular
  form lies in `ℤ[c₄, c₆, Δ, Δ⁻¹]`.
* `WeierstrassCurve.IsWeaklyHolomorphicModularForm.inj_right`: a nonzero weakly holomorphic
  modular form has a unique weight.

## References

* P. Deligne, *Courbes elliptiques : formulaire d'après J. Tate*, in *Modular functions of one
  variable IV*, Lecture Notes in Math. 476, Springer, 1975.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* T. Bauer, *Computation of the homotopy of the spectrum tmf*, in *Groups, homotopy and
  configuration spaces*, Geom. Topol. Monogr. 13 (2008), §3.
-/

public section

namespace WeierstrassCurve

open MvPolynomial Universal IsLocalization.Away

/-- An element `f` of `ℤ[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]` is a *weakly holomorphic modular form of
weight `k`* if `f(C • W) = u⁻ᵏ f(W)` for every elliptic Weierstrass curve `W` and every change of
variables `C = (u, r, s, t)` over every commutative ring `R` (in `Type`). Here `f(W)` is the value
`W.specializeElliptic f` of `f` under the classifying homomorphism of `W`. They are the
Hopf-algebroid form of the sections of the `k`-th power of the Hodge line over the stack of smooth
elliptic curves: the weight `k` is an arbitrary integer, and no condition at the cusp is imposed. -/
def IsWeaklyHolomorphicModularForm (k : ℤ) (f : EllipticRing) : Prop :=
  ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic] (C : VariableChange R),
    (C • W).specializeElliptic f = ↑(C.u⁻¹ ^ k) * W.specializeElliptic f

variable {k l : ℤ} {f g : EllipticRing}

theorem isWeaklyHolomorphicModularForm_def : IsWeaklyHolomorphicModularForm k f ↔
    ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic] (C : VariableChange R),
      (C • W).specializeElliptic f = ↑(C.u⁻¹ ^ k) * W.specializeElliptic f :=
  Iff.rfl

namespace IsWeaklyHolomorphicModularForm

/-- The transformation law of a weakly holomorphic modular form of weight `k` under a change of
variables. -/
theorem specializeElliptic_smul (hf : IsWeaklyHolomorphicModularForm k f) {R : Type} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] (C : VariableChange R) :
    (C • W).specializeElliptic f = ↑(C.u⁻¹ ^ k) * W.specializeElliptic f :=
  hf R W C

theorem add (hf : IsWeaklyHolomorphicModularForm k f) (hg : IsWeaklyHolomorphicModularForm k g) :
    IsWeaklyHolomorphicModularForm k (f + g) := fun R _ W _ C ↦ by
  rw [map_add, map_add, hf.specializeElliptic_smul, hg.specializeElliptic_smul, mul_add]

theorem neg (hf : IsWeaklyHolomorphicModularForm k f) : IsWeaklyHolomorphicModularForm k (-f) :=
  fun R _ W _ C ↦ by rw [map_neg, map_neg, hf.specializeElliptic_smul, mul_neg]

theorem sub (hf : IsWeaklyHolomorphicModularForm k f) (hg : IsWeaklyHolomorphicModularForm k g) :
    IsWeaklyHolomorphicModularForm k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul (hf : IsWeaklyHolomorphicModularForm k f) (n : ℤ) :
    IsWeaklyHolomorphicModularForm k (n • f) := fun R _ W _ C ↦ by
  rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast, hf.specializeElliptic_smul]
  ring

/-- The product of weakly holomorphic modular forms of weights `k` and `l` has weight `k + l`. -/
theorem mul (hf : IsWeaklyHolomorphicModularForm k f) (hg : IsWeaklyHolomorphicModularForm l g) :
    IsWeaklyHolomorphicModularForm (k + l) (f * g) := fun R _ W _ C ↦ by
  rw [map_mul, map_mul, hf.specializeElliptic_smul, hg.specializeElliptic_smul, zpow_add,
    Units.val_mul]
  ring

/-- The `n`-th power of a weakly holomorphic modular form of weight `k` has weight `k * n`. -/
theorem pow (hf : IsWeaklyHolomorphicModularForm k f) (n : ℕ) :
    IsWeaklyHolomorphicModularForm (k * n) (f ^ n) := fun R _ W _ C ↦ by
  rw [map_pow, map_pow, hf.specializeElliptic_smul, mul_pow, zpow_mul, zpow_natCast,
    Units.val_pow_eq_pow_val]

end IsWeaklyHolomorphicModularForm

variable (k) in
@[simp]
theorem isWeaklyHolomorphicModularForm_zero : IsWeaklyHolomorphicModularForm k 0 :=
  fun R _ W _ C ↦ by rw [map_zero, map_zero, mul_zero]

/-- Every integer is a weakly holomorphic modular form of weight `0`. -/
@[simp]
theorem isWeaklyHolomorphicModularForm_intCast (n : ℤ) :
    IsWeaklyHolomorphicModularForm 0 (n : EllipticRing) :=
  fun R _ W _ C ↦ by rw [map_intCast, map_intCast, zpow_zero, Units.val_one, one_mul]

@[simp]
theorem isWeaklyHolomorphicModularForm_one : IsWeaklyHolomorphicModularForm 0 1 :=
  fun R _ W _ C ↦ by rw [map_one, map_one, zpow_zero, Units.val_one, mul_one]

/-- **Integral modular forms on the smooth locus.** A polynomial in the Weierstrass coefficients
is a weakly holomorphic modular form of a natural weight `k` exactly when it is an integral modular
form of weight `k`: the transformation law of an integral modular form may be tested on elliptic
curves alone. -/
@[simp]
theorem isWeaklyHolomorphicModularForm_algebraMap_iff {k : ℕ} {p : MvPolynomial Coeff ℤ} :
    IsWeaklyHolomorphicModularForm k (algebraMap _ _ p) ↔ IsIntegralModularForm k p := by
  simp only [isIntegralModularForm_iff_forall_isElliptic, IsWeaklyHolomorphicModularForm,
    specializeElliptic_algebraMap, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The inverse `Δ⁻¹` of the discriminant is a weakly holomorphic modular form of weight `-12`; it
is not the image of an integral modular form, since those have nonnegative weight. -/
theorem isWeaklyHolomorphicModularForm_invSelf :
    IsWeaklyHolomorphicModularForm (-12) (invSelf curve.Δ) := fun R _ W _ C ↦ by
  simp [coe_inv_variableChange_Δ']

/-- **Weakly holomorphic modular forms are quotients of integral modular forms by powers of `Δ`.**
An element `f` of `ℤ[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]` is a weakly holomorphic modular form of weight `k`
exactly when `f = p Δ⁻ⁿ` for an integral modular form `p` of some weight `m` with `k = m - 12n`. -/
theorem isWeaklyHolomorphicModularForm_iff : IsWeaklyHolomorphicModularForm k f ↔
    ∃ (m n : ℕ) (p : MvPolynomial Coeff ℤ), k = m - 12 * n ∧ IsIntegralModularForm m p ∧
      f = algebraMap _ _ p * invSelf curve.Δ ^ n := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · -- Write `f Δⁿ = p`, enlarging `n` until `k + 12n ≥ 0`.
    obtain ⟨n₀, p₀, hp₀⟩ := surj (S := EllipticRing) curve.Δ f
    set n := n₀ + k.natAbs
    have hp : f * algebraMap _ EllipticRing curve.Δ ^ n =
        algebraMap _ _ (p₀ * curve.Δ ^ k.natAbs) := by
      rw [map_mul, map_pow, ← hp₀, pow_add, mul_assoc]
    have hΔ : IsWeaklyHolomorphicModularForm 12 (algebraMap _ EllipticRing curve.Δ) :=
      isWeaklyHolomorphicModularForm_algebraMap_iff.mpr isIntegralModularForm_Δ
    have hk : k + 12 * n = (k + 12 * n).toNat := by omega
    refine ⟨(k + 12 * n).toNat, n, p₀ * curve.Δ ^ k.natAbs, by omega,
      isWeaklyHolomorphicModularForm_algebraMap_iff.mp ?_, ?_⟩
    · rw [← hk, ← hp]
      exact hf.mul (hΔ.pow n)
    · exact eq_mul_invSelf_pow_iff.mpr hp
  · rintro ⟨m, n, p, rfl, hp, rfl⟩
    convert (isWeaklyHolomorphicModularForm_algebraMap_iff.mpr hp).mul
      (isWeaklyHolomorphicModularForm_invSelf.pow n) using 1
    ring

/-- **The ring `ℤ[c₄, c₆, Δ, Δ⁻¹]`.** Every weakly holomorphic modular form lies in the subring of
`ℤ[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]` generated by `c₄`, `c₆`, `Δ` and `Δ⁻¹`. -/
theorem IsWeaklyHolomorphicModularForm.mem_adjoin (hf : IsWeaklyHolomorphicModularForm k f) :
    f ∈ Algebra.adjoin ℤ {algebraMap _ EllipticRing curve.c₄, algebraMap _ EllipticRing curve.c₆,
      algebraMap _ EllipticRing curve.Δ, invSelf curve.Δ} := by
  obtain ⟨m, n, p, -, hp, rfl⟩ := isWeaklyHolomorphicModularForm_iff.mp hf
  refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) n)
  have h := Algebra.adjoin_image ℤ (IsScalarTower.toAlgHom ℤ (MvPolynomial Coeff ℤ) EllipticRing)
    {curve.c₄, curve.c₆, curve.Δ}
  simp only [Set.image_insert_eq, Set.image_singleton, IsScalarTower.coe_toAlgHom'] at h
  refine Algebra.adjoin_mono (by grind) (h ▸ Subalgebra.mem_map.mpr ⟨p, hp.mem_adjoin, rfl⟩)

/-- A nonzero weakly holomorphic modular form has a unique weight. -/
theorem IsWeaklyHolomorphicModularForm.inj_right (hf : f ≠ 0)
    (hk : IsWeaklyHolomorphicModularForm k f) (hl : IsWeaklyHolomorphicModularForm l f) :
    k = l := by
  obtain ⟨m, n, p, rfl, hp, hfp⟩ := isWeaklyHolomorphicModularForm_iff.mp hk
  obtain ⟨m', n', p', rfl, hp', hfp'⟩ := isWeaklyHolomorphicModularForm_iff.mp hl
  -- Clearing denominators, `p Δⁿ'` and `p' Δⁿ` are integral modular forms with the same image.
  have heq : p * curve.Δ ^ n' = p' * curve.Δ ^ n := algebraMap_ellipticRing_injective <| by
    rw [map_mul, map_mul, map_pow, map_pow, ← eq_mul_invSelf_pow_iff.mp hfp,
      ← eq_mul_invSelf_pow_iff.mp hfp']
    ring
  have hne : p * curve.Δ ^ n' ≠ 0 :=
    mul_ne_zero (by rintro rfl; simp [hfp] at hf) (pow_ne_zero _ curve_Δ_ne_zero)
  have := (hp.mul (isIntegralModularForm_Δ.pow n')).inj_right hne
    (heq ▸ hp'.mul (isIntegralModularForm_Δ.pow n))
  omega

end WeierstrassCurve

namespace TauCeti.WeierstrassCurve

open _root_.WeierstrassCurve

/-- The `ℤ`-submodule of `ℤ[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]` consisting of weakly holomorphic modular
forms of weight `k` for the Weierstrass coordinate-change action. -/
noncomputable def weaklyHolomorphicModularFormSubmodule (k : ℤ) :
    Submodule ℤ Universal.EllipticRing where
  carrier := {f | IsWeaklyHolomorphicModularForm k f}
  add_mem' hf hg := hf.add hg
  zero_mem' := isWeaklyHolomorphicModularForm_zero k
  smul_mem' n _ hf := hf.smul n

@[simp]
theorem mem_weaklyHolomorphicModularFormSubmodule {k : ℤ} {f : Universal.EllipticRing} :
    f ∈ weaklyHolomorphicModularFormSubmodule k ↔ IsWeaklyHolomorphicModularForm k f :=
  (Iff.rfl)

instance : SetLike.GradedMonoid weaklyHolomorphicModularFormSubmodule where
  one_mem := mem_weaklyHolomorphicModularFormSubmodule.mpr isWeaklyHolomorphicModularForm_one
  mul_mem _ _ _ _ hf hg := mem_weaklyHolomorphicModularFormSubmodule.mpr
    ((mem_weaklyHolomorphicModularFormSubmodule.mp hf).mul
      (mem_weaklyHolomorphicModularFormSubmodule.mp hg))

end TauCeti.WeierstrassCurve
