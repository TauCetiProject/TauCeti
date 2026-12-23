/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Adelization.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Splitting.GL

/-!
# The inverse of the adelization

Let `J` be a subgroup of `GL₂(𝔸_f)` over `ℚ` with a character `η`, and let `k` be a weight. If `J`
is open and `Ô^× ⊆ det J`, then an adelic lift `φ` of a function on the upper half-plane has two
properties at the real place besides its defining ones: it is multiplied by `e^{ikθ}` under right
translation by the rotation `r_θ = (cos θ, sin θ; -sin θ, cos θ)`, and it is invariant under
positive real scalars. For every `J`, the functions on `GL₂(𝔸)` with these two properties that are
left `GL₂(ℚ)`-invariant and transform by `η` under `J` form the space
`TauCeti.AdelicGL2.adelicFunctions J η k`.

A function `φ` in this space is an adelic lift of exactly one function on `ℍ`, its
**deadelization** `z ↦ y^{-k/2} φ(s(z))`, where `s(z) = UpperHalfPlane.toSL2R z` carries `i` to
`z = x + iy`. So for `J` open with `Ô^× ⊆ det J`, adelization is a linear isomorphism from the
functions of level `J` and character `η` onto `adelicFunctions J η k`
(`TauCeti.AdelicGL2.adelizeEquiv`).

No regularity is imposed here: holomorphy, growth and cuspidality are conditions on the two sides
that this isomorphism has to be compared with separately.

## Main definitions

* `TauCeti.AdelicGL2.adelicFunctions J η k`: the functions on `GL₂(𝔸)` described above.
* `TauCeti.AdelicGL2.deadelize k φ`: the function on `ℍ` attached to `φ`.
* `TauCeti.AdelicGL2.adelizeEquiv`: adelization as a linear isomorphism.

## Main results

* `TauCeti.AdelicGL2.IsAdelicLift.rotationType`, `TauCeti.AdelicGL2.IsAdelicLift.mul_ofReal_scalar`:
  the behaviour of an adelic lift under rotations and positive real scalars, for `J` open with
  `Ô^× ⊆ det J`.
* `TauCeti.AdelicGL2.IsAdelicLift.deadelize_eq`: the deadelization of an adelic lift of `f` is `f`.
* `TauCeti.AdelicGL2.isAdelicLift_deadelize`: a function in `adelicFunctions J η k` is an adelic
  lift of its deadelization.
* `TauCeti.AdelicGL2.deadelize_adelize`, `TauCeti.AdelicGL2.adelize_deadelize`: the two maps are
  inverse to each other; the second result is for `J` open with `Ô^× ⊆ det J`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Matrix.SpecialLinearGroup NumberField
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicGL2

variable (J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) (η : J →* ℂˣ) (k : ℤ)

/-- The functions on `GL₂(𝔸)` that are left `GL₂(ℚ)`-invariant, transform by `η` under right
translation by `J` and by `e^{ikθ}` under right translation by the rotation of angle `θ`, and are
invariant under positive real scalars. -/
def adelicFunctions : Submodule ℂ (GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) where
  carrier := {φ | (∀ γ x, φ (ofRat γ * x) = φ x) ∧ (∀ x (u : J), φ (x * ofFinite u) = η u * φ x) ∧
    (∀ x (θ : ℝ), φ (x * ofReal (mapGL ℝ (rotation θ))) = Complex.exp (k * θ * Complex.I) * φ x) ∧
    ∀ x (t : ℝˣ), 0 < (t : ℝ) → φ (x * ofReal (GeneralLinearGroup.scalar (Fin 2) t)) = φ x}
  zero_mem' := by simp
  add_mem' := by
    rintro φ φ' ⟨h₁, h₂, h₃, h₄⟩ ⟨h₁', h₂', h₃', h₄'⟩
    refine ⟨fun γ x ↦ ?_, fun x u ↦ ?_, fun x θ ↦ ?_, fun x t ht ↦ ?_⟩
    · simp only [Pi.add_apply, h₁, h₁']
    · simp only [Pi.add_apply, h₂, h₂', mul_add]
    · simp only [Pi.add_apply, h₃, h₃', mul_add]
    · simp only [Pi.add_apply, h₄ x t ht, h₄' x t ht]
  smul_mem' := by
    rintro c φ ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨fun γ x ↦ ?_, fun x u ↦ ?_, fun x θ ↦ ?_, fun x t ht ↦ ?_⟩
    · simp only [Pi.smul_apply, h₁]
    · simp only [Pi.smul_apply, h₂, smul_eq_mul, mul_left_comm]
    · simp only [Pi.smul_apply, h₃, smul_eq_mul, mul_left_comm]
    · simp only [Pi.smul_apply, h₄ x t ht]

variable {J η k} {f : ℍ → ℂ} {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

/-- Membership in `adelicFunctions J η k`: the four transformation laws. -/
theorem mem_adelicFunctions_iff :
    φ ∈ adelicFunctions J η k ↔
      (∀ γ x, φ (ofRat γ * x) = φ x) ∧ (∀ x (u : J), φ (x * ofFinite u) = η u * φ x) ∧
      (∀ x (θ : ℝ),
        φ (x * ofReal (mapGL ℝ (rotation θ))) = Complex.exp (k * θ * Complex.I) * φ x) ∧
      ∀ x (t : ℝˣ), 0 < (t : ℝ) → φ (x * ofReal (GeneralLinearGroup.scalar (Fin 2) t)) = φ x :=
  Iff.rfl

/-- Right translation of `γ g u` by a real matrix changes the real factor only. -/
private theorem mul_ofReal (γ : GL (Fin 2) ℚ) (g h : GL (Fin 2) ℝ)
    (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    ofRat γ * ofReal g * ofFinite u * ofReal h = ofRat γ * ofReal (g * h) * ofFinite u := by
  rw [mul_assoc, ← (commute_ofReal_ofFinite h u).eq, map_mul]
  simp only [mul_assoc]

/-- **The rotation type of an adelic lift is its weight**: if `J` is open and `det J` contains the
everywhere-integral units, then right translation by the rotation `(cos θ, sin θ; -sin θ, cos θ)`
multiplies an adelic lift of weight `k` by `e^{ikθ}`. -/
theorem IsAdelicLift.rotationType (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (h : IsAdelicLift J η k f φ)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (θ : ℝ) :
    φ (x * ofReal (mapGL ℝ (rotation θ))) = Complex.exp (k * θ * Complex.I) * φ x := by
  obtain ⟨γ, g, u, hg, rfl⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq hJ hdet x
  rw [mul_ofReal, h.apply_mul γ (by simpa using hg), h.apply_mul γ hg,
    unitarySlash_mul_rotation_apply_I, mul_left_comm]

/-- If `J` is open and `det J` contains the everywhere-integral units, then an adelic lift is
invariant under positive real scalars. -/
theorem IsAdelicLift.mul_ofReal_scalar (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (h : IsAdelicLift J η k f φ)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) {t : ℝˣ} (ht : 0 < (t : ℝ)) :
    φ (x * ofReal (GeneralLinearGroup.scalar (Fin 2) t)) = φ x := by
  obtain ⟨γ, g, u, hg, rfl⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq hJ hdet x
  have hgt : 0 < (g * GeneralLinearGroup.scalar (Fin 2) t).det.val := by
    rw [map_mul, GeneralLinearGroup.det_scalar, Units.val_mul, Units.val_pow_eq_pow_val]
    positivity
  rw [mul_ofReal, h.apply_mul γ hgt, h.apply_mul γ hg, unitarySlash_mul, unitarySlash_scalar k ht]

/-- If `J` is open and `det J` contains the everywhere-integral units, then an adelic lift lies in
`adelicFunctions J η k`. -/
theorem IsAdelicLift.mem_adelicFunctions
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (h : IsAdelicLift J η k f φ) :
    φ ∈ adelicFunctions J η k :=
  ⟨h.ofRat_mul, h.mul_ofFinite, h.rotationType hJ hdet,
    fun x _ ht ↦ h.mul_ofReal_scalar hJ hdet x ht⟩

/-- The **deadelization** in weight `k` of a function `φ` on `GL₂(𝔸)`: the function
`z = x + iy ↦ y^{-k/2} φ(s(z))` on `ℍ`, where `s(z) ∈ SL(2, ℝ)` is the standard element
`UpperHalfPlane.toSL2R z` carrying `i` to `z`. The factor `y^{-k/2}` is written as an integral power
of `√y`. -/
def deadelize (k : ℤ) (φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) (z : ℍ) : ℂ :=
  ((√z.im : ℝ) : ℂ) ^ (-k) * φ (ofReal (mapGL ℝ z.toSL2R))

/-- The definition of the deadelization. -/
theorem deadelize_apply (k : ℤ) (φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) (z : ℍ) :
    deadelize k φ z = ((√z.im : ℝ) : ℂ) ^ (-k) * φ (ofReal (mapGL ℝ z.toSL2R)) :=
  (rfl)

private theorem ofReal_sqrt_im_ne_zero (z : ℍ) : ((√z.im : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr z.im_pos)

/-- The deadelization of an adelic lift of `f` is `f`. -/
theorem IsAdelicLift.deadelize_eq (h : IsAdelicLift J η k f φ) : deadelize k φ = f := by
  funext z
  rw [deadelize_apply, h.apply_ofReal_eq_unitarySlash (by simp), unitarySlash_toSL2R_apply_I,
    ← mul_assoc, ← zpow_add₀ (ofReal_sqrt_im_ne_zero z), neg_add_cancel, zpow_zero, one_mul]

/-- **A function in `adelicFunctions J η k` is an adelic lift of its deadelization.** -/
theorem isAdelicLift_deadelize (hφ : φ ∈ adelicFunctions J η k) :
    IsAdelicLift J η k (deadelize k φ) φ := by
  obtain ⟨hrat, hfin, hrot, hscal⟩ := mem_adelicFunctions_iff.mp hφ
  refine ⟨hrat, hfin, fun g hg ↦ ?_⟩
  rw [← unitarySlash_apply_of_det_pos k hg]
  -- Write `g = s(g • i) · t · r_θ`; both sides change in the same way under `t` and `r_θ`.
  obtain ⟨t, ht, θ, h⟩ := UpperHalfPlane.exists_toSL2R_mul_scalar_mul_rotation_eq hg
  generalize g • UpperHalfPlane.I = z at h
  subst h
  rw [map_mul, map_mul, hrot, hscal _ t ht, unitarySlash_mul_rotation_apply_I, unitarySlash_mul,
    unitarySlash_scalar k ht, unitarySlash_toSL2R_apply_I, deadelize_apply,
    ← mul_assoc (_ ^ k), ← zpow_add₀ (ofReal_sqrt_im_ne_zero _), add_neg_cancel, zpow_zero, one_mul]

/-- **Deadelization inverts adelization**: for `f` of level `J` and character `η`,
`deadelize k (adelize J η k f) = f`. -/
theorem deadelize_adelize (hf : f ∈ levelFunctions J η k) :
    deadelize k (adelize J η k f) = f :=
  (adelize_isAdelicLift hf).deadelize_eq

/-- **Adelization inverts deadelization**: if `J` is open and `det J` contains the
everywhere-integral units, then `adelize J η k (deadelize k φ) = φ` for `φ` in
`adelicFunctions J η k`. -/
theorem adelize_deadelize (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det)
    (hφ : φ ∈ adelicFunctions J η k) : adelize J η k (deadelize k φ) = φ :=
  ((isAdelicLift_deadelize hφ).eq_adelize hJ hdet).symm

variable (η k) in
/-- **Adelization is a linear isomorphism** from the functions on `ℍ` of level `J` and character `η`
in weight `k` onto the functions on `GL₂(𝔸)` in `adelicFunctions J η k`, for `J` open with `det J`
containing the everywhere-integral units. The inverse is `deadelize k`. -/
def adelizeEquiv (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) :
    levelFunctions J η k ≃ₗ[ℂ] adelicFunctions J η k where
  toFun f := ⟨adelize J η k f,
    (adelize_isAdelicLift f.property).mem_adelicFunctions hJ hdet⟩
  map_add' f f' := Subtype.ext <| (((adelize_isAdelicLift f.property).add
    (adelize_isAdelicLift f'.property)).eq_adelize hJ hdet).symm
  map_smul' c f := Subtype.ext <|
    (((adelize_isAdelicLift f.property).smul c).eq_adelize hJ hdet).symm
  invFun φ := ⟨deadelize k φ, (isAdelicLift_deadelize φ.property).mem_levelFunctions⟩
  left_inv f := Subtype.ext (deadelize_adelize f.property)
  right_inv φ := Subtype.ext (adelize_deadelize hJ hdet φ.property)

/-- The function underlying `adelizeEquiv η k hJ hdet f` is the adelization of `f`. -/
@[simp]
theorem coe_adelizeEquiv_apply (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (f : levelFunctions J η k) :
    (adelizeEquiv η k hJ hdet f : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) = adelize J η k f :=
  (rfl)

/-- The function underlying `(adelizeEquiv η k hJ hdet).symm φ` is the deadelization of `φ`. -/
@[simp]
theorem coe_adelizeEquiv_symm_apply (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (φ : adelicFunctions J η k) :
    ((adelizeEquiv η k hJ hdet).symm φ : ℍ → ℂ) = deadelize k φ :=
  (rfl)

end AdelicGL2

end TauCeti
